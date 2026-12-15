#!/usr/bin/env bash
set -e
cd "$(dirname "${BASH_SOURCE[0]}")"
mkdir -p .tools/tmp
export TMPDIR="$PWD/.tools/tmp"
if ! command -v opam >/dev/null || ! command -v bwrap >/dev/null || ! command -v npm >/dev/null; then
  sudo apt-get update
  sudo apt-get install -y opam bubblewrap npm python3 make build-essential pkg-config libgmp-dev
fi
if [[ ! -f "$(opam var root)/config" ]]; then opam init --bare --no-setup -y; fi
switch=pl-benchmark-rocq91
if ! opam switch list --short | grep -Fxq "$switch"; then
  opam switch create "$switch" ocaml-base-compiler.4.14.0 --no-switch -y
fi
if ! opam repository list --switch="$switch" --short | grep -Fxq rocq-released; then
  opam repository add --switch="$switch" rocq-released https://rocq-prover.org/opam/released -y
fi
opam install --switch="$switch" -y rocq-core.9.1.0 rocq-stdlib.9.0.0 coq-core.9.1.0 rocq-equations.1.3.1+9.1 rocq-stdpp.1.13.0 ocamlfind
export PLBENCH_ROCQ="$(opam var --switch="$switch" prefix)"
PATH="$PLBENCH_ROCQ/bin:$PATH" make -s -C src/plbench/axiom_checker

export PLBENCH_CLAUDE="$PWD/.tools/node_modules/.bin/claude"
if [[ ! -x "$PLBENCH_CLAUDE" ]]; then
  npm install --prefix .tools --include=optional @anthropic-ai/claude-code@2.1.308
fi
[[ "$("$PLBENCH_CLAUDE" --version)" == "2.1.308 (Claude Code)" ]]
