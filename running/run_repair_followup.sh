#!/usr/bin/env bash
# Linux: set PLBENCH_CODEX and PLBENCH_ISABELLE, then run this script.
# --list prints the queue; --check verifies the sandboxes without calling Codex.
set -eu
cd "$(dirname "$0")/.."
export PYTHONPATH="$PWD/src${PYTHONPATH:+:$PYTHONPATH}"

mode=${1:-run}
case "$mode" in
  run|--list|--check) ;;
  *) echo "Usage: bash running/run_repair_followup.sh [--list|--check]" >&2; exit 2 ;;
esac
parallel=10
budget=18000
tag=gpt62sol_codex_high_${budget}s
results=${PLBENCH_RESULTS_DIR:-benchmarkResults}
judge=(--model gpt-6.2-sol --reasoning-effort high --timeout "$budget" --tag "$tag")

if [[ "$mode" != --list ]]; then
  : "${PLBENCH_ISABELLE:?Set PLBENCH_ISABELLE to the Isabelle2025 directory}"
  if [[ "$mode" == run ]]; then
    : "${PLBENCH_CODEX:?Set PLBENCH_CODEX to the Codex 0.171.0 directory}"
    if [[ ! -f "${CODEX_HOME:-$HOME/.codex}/auth.json" ]]; then
      echo "Sign in to Codex with ChatGPT first." >&2
      exit 1
    fi
  fi
  export PLBENCH_ROCQ="${PLBENCH_ROCQ:-$HOME/.opam/pl-benchmark-rocq91}"
  PATH="$PLBENCH_ROCQ/bin:$PATH" make -s -C src/plbench/axiom_checker
fi

pids=()
queue() {
  local cases=$1 output=$2 id
  shift 2
  for id in "$@"; do
    if [[ "$mode" == --list ]]; then
      printf '%s\t%s\n' "$cases" "$id"
      continue
    fi
    while (( $(jobs -pr | wc -l) >= parallel )); do sleep 1; done
    echo "[START] $cases/$id"
    if [[ "$mode" == --check ]]; then
      python3 -u -m plbench.codex --benchmark-root "$cases" \
        --benchmark "$id" --check-sandbox &
    else
      mkdir -p "$output/logs"
      python3 -u -m plbench.codex --benchmark-root "$cases" \
        --benchmark "$id" --output-root "$output" "${judge[@]}" \
        >> "$output/logs/$id.log" 2>&1 &
    fi
    pids+=("$!")
  done
}

# Isabelle 051/052/067/068 were repaired; the rest had no completed result.
queue Benchmarks/isabelle "$results/pl_benchmark_isabelle/$tag" \
  022 024 051 052 067 068 070 080 081 082 084 088 089 093 094

# All twelve HOAS and all three Nominal cases were repaired.
queue Benchmarks/binding-encodings/hoas "$results/pl_benchmark_binding_encodings/$tag/hoas" \
  006 009 012 019 049 053 060 061 070 071 073 099
queue Benchmarks/binding-encodings/nominal "$results/pl_benchmark_binding_encodings/$tag/nominal" \
  060 070 071

# Named 060 was repaired; the other seven had no completed result.
queue Benchmarks/binding-encodings/named "$results/pl_benchmark_binding_encodings/$tag/named" \
  028 049 060 070 071 081 084 099

status=0
for pid in "${pids[@]}"; do wait "$pid" || status=1; done
if [[ "$mode" == run ]]; then echo "Results directory: $results"; fi
exit "$status"
