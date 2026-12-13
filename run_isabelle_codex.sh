#!/usr/bin/env bash
# Usage: bash run_isabelle_codex.sh [parallelism] [seconds per case] [case IDs...]
set -e
cd "$(dirname "$0")"
parallel=${1:-10}
budget=${2:-18000}
tag=gpt62sol_codex_high_${budget}s
output=benchmarkResults/pl_benchmark_isabelle/$tag
mkdir -p "$output/logs"

ids=("${@:3}")
if (( ${#ids[@]} == 0 )); then
  for dir in isabelle/cases/[0-9][0-9][0-9]__*/; do
    test -f "${dir}Task.thy"
    name=${dir#isabelle/cases/}
    ids+=("${name%%__*}")
  done
fi
pids=()
for id in "${ids[@]}"; do
  while (( $(jobs -pr | wc -l) >= parallel )); do wait -n || true; done
  echo "[START] $id"
  python -u runner/test_isabelle_codex.py --benchmark "$id" --timeout "$budget" \
    --tag "$tag" --output-root "$output" > "$output/logs/$id.log" 2>&1 &
  pids+=($!)
done
failed=0
for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
echo "结果：$output/results_$tag.json"
exit "$failed"
