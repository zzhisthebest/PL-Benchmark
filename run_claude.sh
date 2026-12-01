#!/usr/bin/env bash
# Usage: bash run_claude.sh sonnet|opus [parallel] [seconds per case]
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  sonnet|opus) model=$1 ;;
  *) echo "Usage: bash run_claude.sh sonnet|opus [parallel] [seconds per case]"; exit 2 ;;
esac
parallel=${2:-10}
budget=${3:-18000}
[[ "$parallel" =~ ^[1-9][0-9]*$ && "$budget" =~ ^[1-9][0-9]*$ ]] || exit 2
source runner/setup_linux.sh
export PLBENCH_MODEL="claude-${model}-5-5"
export CLAUDE_CODE_EFFORT_LEVEL=high
tag="${model}55_cc_high_${budget}s"
output="benchmarkResults/pl_benchmark/$tag"
mkdir -p "$output/logs"
python3 runner/test.py --benchmark 006 --check-sandbox

if [[ -z "${CLAUDE_CODE_OAUTH_TOKEN:-}" ]]; then
  "$PLBENCH_CLAUDE" setup-token
  read -rsp "Paste your subscription token (hidden): " CLAUDE_CODE_OAUTH_TOKEN
  echo
fi
export CLAUDE_CODE_OAUTH_TOKEN

export budget tag output
run_case() {
  name=$(basename "$1")
  echo "[RUN] $name"
  python3 runner/test.py --benchmark "$name" --timeout "$budget" --tag "$tag" \
    --output-root "$output" >> "$output/logs/${name%%__*}.log" 2>&1
}
export -f run_case
printf '%s\0' cases/[0-9][0-9][0-9]__* | xargs -0 -n1 -P "$parallel" bash -c 'run_case "$1"' _
echo "Results: $output/results_$tag.json"
