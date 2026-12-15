#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

usage() {
  echo "Usage: $0 {claude-runner|sonnet [ID]|opus [ID]|followups [--traces]}" >&2
  exit 2
}

group=${1:-}
case "$group" in
  claude-runner|sonnet|opus)
    revision=f4645474cf07a7f2e0b36475a1d24ce7eb9c5c13
    branch=eval/opus-5.5-high
    ;;
  followups)
    revision=c5b17987c8a157b2d23d208a2a73d60c66b9343c
    branch=gpt6.2-sol-high
    ;;
  *) usage ;;
esac
if ! git cat-file -e "$revision^{commit}" 2>/dev/null; then
  echo "Missing $revision. Fetch the archive with git fetch origin $branch" >&2
  exit 1
fi

case "$group" in
  claude-runner)
    [[ $# == 1 ]] || usage
    paths=(runner run_claude.sh)
    ;;
  followups)
    if [[ $# == 1 ]]; then
      paths=(experiment-results/README.md ':(glob)experiment-results/*/*/[0-9][0-9][0-9]__*.json')
    elif [[ $# == 2 && $2 == --traces ]]; then
      paths=(experiment-results)
    else
      usage
    fi
    ;;
  sonnet|opus)
    root="eval/$group-5.5-high"
    paths=("$root")
    if (( $# > 1 )); then
      [[ $# == 2 && $2 =~ ^[0-9]{3}$ ]] || usage
      mapfile -t cases < <(git ls-tree --name-only "$revision:$root/cases" | grep "^${2}__")
      [[ ${#cases[@]} == 1 ]] || usage
      paths=("$root/README.md" "$root/results.json" "$root/cases/${cases[0]}")
    fi
    ;;
esac

mkdir -p .tools/archives
dest=$(mktemp -d "$PWD/.tools/archives/$group.XXXXXXXX")
git archive "$revision" "${paths[@]}" | tar -x -C "$dest"
if [[ $group == claude-runner ]]; then
  # The 2026 launcher expects cases/ and runner/ next to one another.
  inputs=b1ae6222bbc6c3490da356611e91b5559c744d1d
  git archive --prefix=cases/ "$inputs:Benchmarks/rocq" | tar -x -C "$dest"
  git archive "$inputs" LICENSE | tar -x -C "$dest"
fi
printf '%s\n' "$dest"
