#!/usr/bin/env bash
set -e
cd "$(dirname "${BASH_SOURCE[0]}")"
mkdir -p .tools/tmp
export TMPDIR="$PWD/.tools/tmp"
if { [[ -z ${PLBENCH_ROCQ:-} ]] && ! command -v opam >/dev/null; } ||
   ! command -v bwrap >/dev/null || ! command -v npm >/dev/null; then
  sudo apt-get update
  sudo apt-get install -y opam bubblewrap npm python3 make build-essential pkg-config libgmp-dev
fi
if [[ -z ${PLBENCH_ROCQ:-} ]]; then
  if [[ ! -f "$(opam var root)/config" ]]; then opam init --bare --no-setup -y; fi
  switch=pl-benchmark-rocq91
  if ! opam switch list --short | grep -Fxq "$switch"; then
    opam switch create "$switch" ocaml-base-compiler.4.14.0 --no-switch -y
  fi
  if ! opam repository list --switch="$switch" --short | grep -Fxq rocq-released; then
    opam repository add --switch="$switch" rocq-released https://rocq-prover.org/opam/released -y
  fi
  opam install --switch="$switch" -y rocq-core.9.1.0 rocq-stdlib.9.0.0 coq-core.9.1.0 rocq-equations.1.3.1+9.1 rocq-stdpp.1.13.0 ocamlfind
  PLBENCH_ROCQ="$(opam var --switch="$switch" prefix)"
fi
PLBENCH_ROCQ="$(realpath -e -- "$PLBENCH_ROCQ")"
export PLBENCH_ROCQ
if [[ $("$PLBENCH_ROCQ/bin/rocq" --print-version) != '9.1.0 '* ]]; then
  echo "PLBENCH_ROCQ must point to Rocq 9.1.0." >&2
  exit 1
fi
(
  flock 9
  checker=src/plbench/axiom_checker
  marker="$checker/build/.rocq-prefix"
  if [[ ! -f $marker || $(< "$marker") != "$PLBENCH_ROCQ" ]]; then
    PATH="$PLBENCH_ROCQ/bin:$PATH" make -Bs -C "$checker"
    printf '%s\n' "$PLBENCH_ROCQ" > "$marker"
  else
    PATH="$PLBENCH_ROCQ/bin:$PATH" make -s -C "$checker"
  fi
) 9>.tools/axiom-checker.lock

export PLBENCH_CLAUDE="$PWD/.tools/node_modules/.bin/claude"
if [[ ! -x "$PLBENCH_CLAUDE" ]]; then
  npm install --prefix .tools --include=optional @anthropic-ai/claude-code@2.1.308
fi
[[ "$("$PLBENCH_CLAUDE" --version)" == "2.1.308 (Claude Code)" ]]
