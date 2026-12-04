#!/usr/bin/env python3
"""Rebuild the bundled Rocq libraries for the local toolchain."""

import hashlib
import os
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
from collections import defaultdict
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".tools/rocq-deps"
SOURCES = {
    "Metalib": ("plclub/metalib", "144ddcd0fff6717229140314cf559d85fad6eae0", "Metalib"),
    "FbMeta": ("e45lee/artifact-boolean-algebras", "a6f5d64bb279443afeb13a5b7d2524988eae048c", "proofs"),
    "FmMeta": ("e45lee/simple-fsub-mutability-proofs", "709bb054f0eb4a891c9c54065a255dff0a360800", ""),
    "FqMeta": ("e45lee/qualifying-fsub-proofs", "80b918621e42798a78062e3dba007414dab71ee9", ""),
    "VST": ("PrincetonUniversity/VST", "a18d024633dfc4036247872b3e8650a961ac5891", ""),
    "mathcomp": ("math-comp/math-comp", "f7528eb05b49bca45fb07e274021a8c4a3200efb", "mathcomp"),
}
OPAM_LIBRARIES = {"Autosubst", "OLlibs", "RecordUpdate", "TLC", "stdpp"}
PROOF_CHECKER = ROOT / "runner/compare_rocq_proofs.ml"
IMPORT_UPDATES = {
    "Require Import Coq.Lists.SetoidList.": "From Coq Require Import SetoidList.",
    "Require Import Coq.Arith.Max.": "From Coq Require Import PeanoNat.",
}


def proof_segments(path):
    """Read the opaque-proof and VM segments from the Rocq 9.1 .vo container."""
    data = path.read_bytes()
    magic, version, offset = struct.unpack_from(">4sIQ", data)
    if magic != b"Coq!" or version != 90100:
        raise ValueError(f"Expected a Rocq 9.1 .vo file: {path}")
    count, = struct.unpack_from(">I", data, offset)
    offset += 4
    segments = {}
    for _ in range(count):
        size, = struct.unpack_from(">I", data, offset)
        offset += 4
        name = data[offset:offset + size]
        offset += size
        start, length = struct.unpack_from(">QQ", data, offset)
        offset += 32  # positions and the embedded MD5
        if name in {b"opaques", b"vmlibrary"}:
            segments[name] = hashlib.sha256(data[start:start + length]).digest()
    return segments[b"opaques"], segments[b"vmlibrary"]


def build_sources(recipe, namespace, files, work, env):
    repository, revision, source_dir = SOURCES[recipe]
    remaining = {Path(source_dir) / file.with_suffix(".v"): file.with_suffix(".v") for file in files}
    url = f"https://codeload.github.com/{repository}/tar.gz/{revision}"
    with urllib.request.urlopen(url, timeout=40) as response, tarfile.open(fileobj=response, mode="r|gz") as archive:
        for member in archive:
            path = Path(*Path(member.name).parts[1:])
            if not member.isfile() or path not in remaining:
                continue
            destination = work / remaining.pop(path)
            destination.parent.mkdir(parents=True, exist_ok=True)
            with archive.extractfile(member) as source:
                text = source.read().decode()
            if recipe in {"FmMeta", "FqMeta"}:
                for old, new in IMPORT_UPDATES.items():
                    text = text.replace(old, new)
            if recipe == "mathcomp" and destination.name == "ssrfun.v":
                text = text.replace("Close Scope fun_scope.", "Declare Scope fun_scope.\nClose Scope fun_scope.")
            destination.write_text(text)
            if not remaining:
                break
    if remaining:
        raise RuntimeError(f"{recipe} source archive is missing {', '.join(map(str, remaining))}")
    if recipe == "mathcomp":
        work = work / "ssreflect"
        namespace = "mathcomp.ssreflect"
        files = [file.relative_to("ssreflect") for file in files]
    (work / "_CoqProject").write_text(f"-R . {namespace}\n" + "\n".join(
        str(file.with_suffix(".v")) for file in files
    ) + "\n")
    subprocess.run(["rocq", "makefile", "-f", "_CoqProject", "-o", "Makefile.coq"],
                   cwd=work, env=env, stdout=sys.stderr, check=True)
    jobs = min(8, os.cpu_count() or 1)
    result = subprocess.run(["make", "-j", str(jobs), "-f", "Makefile.coq"],
                            cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(f"Could not rebuild {recipe}\n" + "\n".join(result.stdout.splitlines()[-65:]))


def check_mathcomp(original, rebuilt, files, work, env):
    source = work / PROOF_CHECKER.name
    shutil.copy2(PROOF_CHECKER, source)
    subprocess.run(["ocamlfind", "ocamlopt", "-rectypes", "-thread", "-linkpkg", "-package",
                    "rocq-runtime.kernel", "-o", "compare-proofs", source.name],
                   cwd=work, env=env, stdout=sys.stderr, check=True)
    paths = [directory / file for file in files for directory in (original, rebuilt)]
    subprocess.run([work / "compare-proofs", *paths], env=env, stdout=sys.stderr, check=True)
    modules = [f"mathcomp.ssreflect.{file.stem}" for file in files]
    subprocess.run(["rocq", "check", "-silent", "-R", "ssreflect", "mathcomp.ssreflect", *modules],
                   cwd=rebuilt, env=env, stdout=sys.stderr, check=True)


def rebuild(rocq_root):
    state = rocq_root / ".opam-switch/switch-state"
    prelude = rocq_root / "lib/coq/theories/Init/Prelude.vo"
    fingerprint = hashlib.sha256(Path(__file__).read_bytes() + PROOF_CHECKER.read_bytes() +
                                 prelude.read_bytes() + state.read_bytes())
    fingerprint.update(os.fsencode(rocq_root))
    groups = defaultdict(list)
    for library in sorted((ROOT / "cases").glob("*/input/.rocq-deps/*")):
        files = tuple(sorted(path.relative_to(library) for path in library.rglob("*.vo")))
        signature = hashlib.sha256()
        for file in files:
            signature.update(os.fsencode(file) + b"\0" + hashlib.sha256((library / file).read_bytes()).digest())
        fingerprint.update(os.fsencode(library.relative_to(ROOT)) + b"\0" + signature.digest())
        groups[library.name, signature.hexdigest()].append((library, files))

    target = CACHE / fingerprint.hexdigest()
    if (target / "cases").is_dir():
        return target / "cases"
    CACHE.mkdir(parents=True, exist_ok=True)
    env = os.environ | {"PATH": f"{rocq_root}/bin:/usr/bin:/bin"}
    env.pop("ROCQPATH", None)
    installed = rocq_root / "lib/coq/user-contrib"
    with tempfile.TemporaryDirectory(prefix="build-", dir=CACHE) as temporary:
        work = Path(temporary)
        stage = work / "validated"
        (stage / "cases").mkdir(parents=True)
        for (namespace, version), copies in groups.items():
            original, files = copies[0]
            recipe = namespace
            if namespace == "Fsub":
                recipe = next(name for name in ("FbMeta", "FmMeta", "FqMeta") if (original / name).is_dir())
            print(f"Checking rebuilt Rocq dependency {recipe}", file=sys.stderr, flush=True)
            source = installed / namespace
            if namespace not in OPAM_LIBRARIES:
                source = work / f"{recipe}-{version}"
                source.mkdir()
                build_sources(recipe, namespace, files, source, env)
            if namespace == "mathcomp":
                # Rocq renumbers MathComp's generated universes, including VM relocations.
                check_mathcomp(original, source, files, work, env)
            destination = stage / "libraries" / f"{namespace}-{version}"
            for file in files:
                rebuilt = source / file
                if namespace != "mathcomp" and proof_segments(rebuilt) != proof_segments(original / file):
                    raise RuntimeError(f"Rocq proof or VM segment differs for {recipe}/{file}")
                output = destination / file
                output.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(rebuilt, output)
            for case, _ in copies:
                link = stage / "cases" / case.parents[2].name / namespace
                link.parent.mkdir(parents=True, exist_ok=True)
                link.symlink_to(os.path.relpath(destination, link.parent), target_is_directory=True)
        stage.rename(target)
    return target / "cases"


if __name__ == "__main__":
    try:
        print(rebuild(Path(sys.argv[1]).resolve()))
    except (OSError, RuntimeError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
