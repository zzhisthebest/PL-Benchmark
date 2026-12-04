# Sourced by run_claude.sh. Keep benchmark tools separate from the user's CLI.
benchmark_switch=
if { [[ -z ${PLBENCH_ROCQ:-} ]] && ! command -v opam >/dev/null; } ||
   ! command -v npm >/dev/null || ! command -v make >/dev/null || ! command -v python3 >/dev/null ||
   { ! command -v bwrap >/dev/null && ! command -v docker >/dev/null; }; then
  sudo apt-get update
  sudo apt-get install -y opam bubblewrap npm python3 make build-essential pkg-config libgmp-dev
fi
if [[ -z ${PLBENCH_ROCQ:-} ]]; then
  if [[ ! -f "$(opam var root)/config" ]]; then opam init --bare --no-setup -y; fi
  benchmark_switch=pl-benchmark-rocq91
  if ! opam switch list --short | grep -Fxq "$benchmark_switch"; then
    opam switch create "$benchmark_switch" ocaml-base-compiler.4.14.0 --no-switch -y
  fi
  if ! opam repository list --switch="$benchmark_switch" --short | grep -Fxq rocq-released; then
    opam repository add --switch="$benchmark_switch" rocq-released https://rocq-prover.org/opam/released -y
  fi
  opam install --switch="$benchmark_switch" -y rocq-core.9.1.0 rocq-stdlib.9.0.0 coq-core.9.1.0 \
    rocq-equations.1.3.1+9.1 rocq-stdpp.1.13.0 ocamlfind coq-autosubst.1.10 \
    coq-record-update.0.3.6 coq-tlc.20260120 rocq-ollibs.2.1.1
  PLBENCH_ROCQ="$(opam var --switch="$benchmark_switch" prefix)"
fi
PLBENCH_ROCQ="$(realpath -e -- "$PLBENCH_ROCQ")"
export PLBENCH_ROCQ
if [[ $("$PLBENCH_ROCQ/bin/rocq" --print-version) != '9.1.0 '* ]]; then
  echo "PLBENCH_ROCQ must point to a Rocq 9.1.0 installation." >&2
  exit 1
fi
mkdir -p .tools
if [[ -n $benchmark_switch && -z ${PLBENCH_ROCQ_DEPS:-} ]]; then
  {
    flock 9
    PLBENCH_ROCQ_DEPS=$(python3 runner/rebuild_rocq_deps.py "$PLBENCH_ROCQ")
  } 9>.tools/rocq-deps.lock
  export PLBENCH_ROCQ_DEPS
fi
(
  flock 9
  checker_prefix=runner/axiom_checker/build/.rocq-prefix
  if [[ ! -f $checker_prefix || $(< "$checker_prefix") != "$PLBENCH_ROCQ" ]]; then
    PATH="$PLBENCH_ROCQ/bin:$PATH" make -Bs -C runner/axiom_checker
    printf '%s\n' "$PLBENCH_ROCQ" > "$checker_prefix"
  else
    PATH="$PLBENCH_ROCQ/bin:$PATH" make -s -C runner/axiom_checker
  fi
) 9>.tools/axiom-checker.lock

export PLBENCH_CLAUDE="$PWD/.tools/node_modules/.bin/claude"
if [[ ! -x "$PLBENCH_CLAUDE" || $("$PLBENCH_CLAUDE" --version) != '2.1.308 (Claude Code)' ]]; then
  npm install --prefix .tools --include=optional @anthropic-ai/claude-code@2.1.308
fi
[[ "$("$PLBENCH_CLAUDE" --version)" == "2.1.308 (Claude Code)" ]]

if [[ ${PLBENCH_SANDBOX:-auto} == auto ]]; then
  if bwrap --ro-bind / / --unshare-pid --unshare-ipc --unshare-uts --unshare-cgroup \
      --unshare-net /bin/true 2>/dev/null; then
    PLBENCH_SANDBOX=bwrap
  else
    PLBENCH_SANDBOX=docker
  fi
fi
case "$PLBENCH_SANDBOX" in
  bwrap) ;;
  docker)
    export PLBENCH_DOCKER_IMAGE=pl-benchmark-rocq91:ubuntu24.04
    if ! command -v docker >/dev/null || ! docker info --format '{{.ServerVersion}}' >/dev/null 2>&1; then
      echo "The Docker sandbox requires access to a local Docker daemon. Bubblewrap can be selected with PLBENCH_SANDBOX=bwrap." >&2
      exit 1
    fi
    if ! docker image inspect "$PLBENCH_DOCKER_IMAGE" >/dev/null 2>&1; then
      docker build --tag "$PLBENCH_DOCKER_IMAGE" - < runner/Dockerfile
    fi
    ;;
  *) echo "PLBENCH_SANDBOX must be auto, bwrap, or docker." >&2; exit 2 ;;
esac
export PLBENCH_SANDBOX
