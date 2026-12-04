#!/usr/bin/env bash
set -e
cd "$(dirname "$0")"

model=${1:-}
if [ "$model" = opus ]; then
  export PLBENCH_MODEL=claude-opus-5-5
elif [ "$model" = sonnet ]; then
  export PLBENCH_MODEL=claude-sonnet-5-5
else
  echo "Usage: bash run_claude.sh {sonnet|opus} [--prepare [CASE] | PARALLEL [SECONDS]]" >&2
  exit 1
fi
export CLAUDE_CODE_EFFORT_LEVEL=high

# 默认同时跑 10 题，每题最多 18000 秒（5 小时）。
parallel=${2:-10}
budget=${3:-18000}
preflight_case=006
if [[ $parallel == --prepare && $# -le 3 ]]; then
  preflight_case=${3:-006}
elif [[ $# -gt 3 || ! $parallel =~ ^[1-9][0-9]*$ || ! $budget =~ ^[1-9][0-9]*$ ]]; then
  echo "Parallel cases and timeout must be positive integers." >&2
  exit 2
fi

# 准备工具，检查沙箱，再登录 Claude 订阅。
source runner/setup_linux.sh
printf 'Model=%s, effort=%s, sandbox=%s\n' "$PLBENCH_MODEL" "$CLAUDE_CODE_EFFORT_LEVEL" "$PLBENCH_SANDBOX"
python3 runner/test.py --benchmark="$preflight_case" --check-sandbox
if [[ $parallel == --prepare ]]; then
  exit 0
fi
if [[ -z ${CLAUDE_CODE_OAUTH_TOKEN:-} && ${PLBENCH_USE_CLAUDE_LOGIN:-0} != 1 ]]; then
  if [[ ! -t 0 ]]; then
    echo "Set CLAUDE_CODE_OAUTH_TOKEN from 'claude setup-token' before a non-interactive run." >&2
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
if [[ -n ${CLAUDE_CODE_OAUTH_TOKEN:-} ]]; then
  export CLAUDE_CODE_OAUTH_TOKEN
fi

tag="${model}55_cc_high_${budget}s"
output="benchmarkResults/pl_benchmark/$tag"
mkdir -p "$output/logs"

# 一道题一个后台进程。并行名额满了，就等有题跑完再开下一题。
pids=()
for dir in cases/*__*/; do
  while [ "$(jobs -pr | wc -l)" -ge "$parallel" ]; do
    sleep 1
  done
  name=$(basename "$dir")
  id=$(echo "$name" | cut -c1-3)
  echo "[RUN] $name"
  python3 runner/test.py --benchmark "$name" --timeout "$budget" --tag "$tag" \
    --output-root "$output" >> "$output/logs/$id.log" 2>&1 &
  pids+=($!)
done

# 等最后几题也结束。如果有进程异常退出，脚本也返回失败。
status=0
for pid in "${pids[@]}"; do
  wait "$pid" || status=1
done
echo "Results: $output/results_$tag.json"
exit "$status"
