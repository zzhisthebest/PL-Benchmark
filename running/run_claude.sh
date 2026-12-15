#!/usr/bin/env bash
# 用法：bash running/run_claude.sh sonnet（或 opus）
set -e
cd "$(dirname "$0")/.."
export PYTHONPATH="$PWD/src${PYTHONPATH:+:$PYTHONPATH}"

model=$1
if [ "$model" = opus ]; then
  export PLBENCH_MODEL=claude-opus-5-5
elif [ "$model" = sonnet ]; then
  export PLBENCH_MODEL=claude-sonnet-5-5
else
  echo "请选择 sonnet 或 opus"
  exit 1
fi
export CLAUDE_CODE_EFFORT_LEVEL=high
# 默认同时跑 10 题，每题最多 18000 秒（5 小时）。
parallel=${2:-10}
budget=${3:-18000}

# 准备工具，检查沙箱，再登录 Claude 订阅。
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

# 一道题一个后台进程。并行名额满了，就等有题跑完再开下一题。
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

# 等最后几题也结束。如果有进程异常退出，脚本也返回失败。
status=0
for pid in "${pids[@]}"; do
  wait "$pid" || status=1
done
echo "Results: $output/results_$tag.json"
exit "$status"
