#!/usr/bin/env bash
set -eo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH="$PWD/src${PYTHONPATH:+:$PYTHONPATH}"

model=${1:-}
if [ "$model" = opus ]; then
  export PLBENCH_MODEL=claude-opus-5-5
elif [ "$model" = sonnet ]; then
  export PLBENCH_MODEL=claude-sonnet-5-5
else
  echo "Usage: $0 {sonnet|opus} [--prepare [ID] | PARALLEL SECONDS [IDs...]]" >&2
  exit 2
fi
export CLAUDE_CODE_EFFORT_LEVEL=high
# By default, run 10 tasks concurrently for up to 18000 seconds (5 hours) each.
parallel=${2:-10}
budget=${3:-18000}
if [[ $parallel == --prepare && $# -le 3 ]]; then
  ids=("${3:-006}")
elif [[ $parallel =~ ^[1-9][0-9]*$ && $budget =~ ^[1-9][0-9]*$ ]]; then
  ids=("${@:4}")
  if (( ${#ids[@]} == 0 )); then ids=({001..100}); fi
else
  echo "Parallelism and seconds must be positive integers." >&2
  exit 2
fi
declare -A seen
for id in "${ids[@]}"; do
  cards=(Benchmarks/rocq/"$id"__*/card.md)
  if [[ ! $id =~ ^[0-9]{3}$ || ! -f ${cards[0]} || -v seen[$id] ]]; then
    echo "Unknown or repeated case ID: $id" >&2
    exit 2
  fi
  seen[$id]=1
done

# Set up the tools, check the sandbox and sign in with a Claude subscription.
source ./setup.sh
probe=${ids[0]}
if [[ $parallel != --prepare && $# -lt 4 ]]; then probe=006; fi
python3 -m plbench.runner --benchmark "$probe" --check-sandbox
if [[ $parallel == --prepare ]]; then exit 0; fi
if [ -z "$CLAUDE_CODE_OAUTH_TOKEN" ]; then
  if [[ ! -t 0 ]]; then
    echo "Set CLAUDE_CODE_OAUTH_TOKEN before a non-interactive run." >&2
    exit 1
  fi
  "$PLBENCH_CLAUDE" setup-token
  read -rsp "Paste your subscription token (hidden): " CLAUDE_CODE_OAUTH_TOKEN
  echo
  if [[ -z $CLAUDE_CODE_OAUTH_TOKEN ]]; then
    echo "A Claude subscription token is required." >&2
    exit 1
  fi
fi
export CLAUDE_CODE_OAUTH_TOKEN

tag="${model}55_cc_high_${budget}s"
output="${PLBENCH_RESULTS_DIR:-benchmarkResults}/pl_benchmark/$tag"
mkdir -p "$output/logs"

# Start one background process per task. Wait for a free slot at the limit.
pids=()
for id in "${ids[@]}"; do
  while [ "$(jobs -pr | wc -l)" -ge "$parallel" ]; do
    sleep 1
  done
  echo "[RUN] $id"
  python3 -m plbench.runner --benchmark "$id" --timeout "$budget" --tag "$tag" \
    --output-root "$output" >> "$output/logs/$id.log" 2>&1 &
  pids+=($!)
done

# Wait for every task and report failure if any process failed.
status=0
for pid in "${pids[@]}"; do
  wait "$pid" || status=1
done
echo "Results: $output/results_$tag.json"
exit "$status"
