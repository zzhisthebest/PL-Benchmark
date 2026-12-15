#!/usr/bin/env bash
# Usage: bash running/run_claude.sh sonnet (or opus)
set -e
cd "$(dirname "$0")/.."
export PYTHONPATH="$PWD/src${PYTHONPATH:+:$PYTHONPATH}"

model=$1
if [ "$model" = opus ]; then
  export PLBENCH_MODEL=claude-opus-5-5
elif [ "$model" = sonnet ]; then
  export PLBENCH_MODEL=claude-sonnet-5-5
else
  echo "Choose sonnet or opus."
  exit 1
fi
export CLAUDE_CODE_EFFORT_LEVEL=high
# By default, run 10 tasks concurrently for up to 18000 seconds (5 hours) each.
parallel=${2:-10}
budget=${3:-18000}

# Set up the tools, check the sandbox and sign in with a Claude subscription.
source ./setup.sh
python3 -m plbench.runner --benchmark 006 --check-sandbox
if [ -z "$CLAUDE_CODE_OAUTH_TOKEN" ]; then
  "$PLBENCH_CLAUDE" setup-token
  read -rsp "Paste your subscription token (hidden): " CLAUDE_CODE_OAUTH_TOKEN
  echo
fi
export CLAUDE_CODE_OAUTH_TOKEN

tag="${model}55_cc_high_${budget}s"
output="benchmarkResults/pl_benchmark/$tag"
mkdir -p "$output/logs"

# Start one background process per task. Wait for a free slot at the limit.
pids=()
for dir in Benchmarks/rocq/*__*/; do
  while [ "$(jobs -pr | wc -l)" -ge "$parallel" ]; do
    sleep 1
  done
  name=$(basename "$dir")
  id=$(echo "$name" | cut -c1-3)
  echo "[RUN] $name"
  python3 -m plbench.runner --benchmark "$name" --timeout "$budget" --tag "$tag" \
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
