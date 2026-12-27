#!/usr/bin/env python3
"""Compile the Cramér proof with the RH repository's original dependency pins.

Run inside 'lake env' as described in VERIFY-CRAMER.md. Supply the separate
Tau Ceti source directory as an argument. No network access or extra Python
packages are needed by this script. All generated files stay in .lake/build.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
MANIFEST = json.loads((ROOT / "cramer-deps.json").read_text(encoding="utf-8"))
BUILD = ROOT / ".lake" / "build" / "cramer"
ORDER = MANIFEST["build_order"]
PREFIX = "TauCeti/"
MOD = re.compile(r"(?m)^(\s*(?:(?:public|private|meta|all)\s+)*import\s+"
                 r"(?:all\s+)?)(TauCeti\.[\w.]+)")


def check(data, digest, name):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected contents for {name}")


def collect(src):
    """Read the declared inputs, including the few newer lemmas used below."""
    sources = {}
    for name, digest in MANIFEST["source_sha256"].items():
        if not re.fullmatch(r"TauCeti/[\w/]+\.lean", name):
            raise ValueError(name)
        data = (src / name).read_bytes().replace(b"\r\n", b"\n")
        check(data, digest, name)
        sources[name] = data.decode("utf-8")
    return sources


def rename(match):
    """Leave the original TauCeti modules untouched, rename only new imports."""
    module = match[2]
    if module.replace(".", "/") + ".lean" in ORDER:
        module = "Bridge." + module[len(PREFIX):]
    return match[1] + module


def prepare(name, sources):
    """Backport selected modules to the exact public API available at the RH pin."""
    text = MOD.sub(rename, sources[name])

    def section(file, first, after):
        raw = sources[PREFIX + file + ".lean"]
        i = raw.index(first)
        return raw[i:raw.index(after, i)].strip() + "\n"

    def before(marker, code):
        return text.replace(marker, code + "\n" + marker, 1)

    if name.endswith(("/CanonicalProduct/Convergence.lean",
                      "/CanonicalProduct/LogDeriv.lean")):
        # At the pin this summability lemma also requests pointwise nonnegativity.
        return text.replace("TauCeti.summable_sigma_fin_iff m",
                            "TauCeti.summable_sigma_fin_iff (a := fun i ↦ ‖a i‖ ^ 2) "
                            "(fun _ ↦ sq_nonneg _) m")

    if name.endswith("/LogDeriv/Local.lean"):
        return before("namespace DirichletCharacter",
            "namespace Real\n" +
            section("Analysis/SpecialFunctions/Log/GrowthScale",
                    "theorem log_mul_add_two_nonneg", "/--") +
            "end Real\n\nnamespace DirichletCharacter\n"
            "variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}\n" +
            section("NumberTheory/DirichletCharacter/LFunction/Entire",
                    "theorem entireLFunction_eq_zero_iff", "open Classical in") +
            "end DirichletCharacter\n")

    if name.endswith("/Theta/UnitFundamentalDomain.lean"):
        norms = section("NumberTheory/NumberField/CanonicalEmbedding/Basic",
                        "theorem normAtPlace_mixedSpaceOfRealSpace_eq_abs",
                        "/-- Reverse tria")
        return before("namespace TauCeti.LFunctions",
            "namespace TauCeti.NumberField.mixedEmbedding\n"
            "variable {K : Type*} [Field K]\n@[simp] " + norms +
            "end TauCeti.NumberField.mixedEmbedding\n"
            "namespace NumberField.InfinitePlace\n"
            "variable (K : Type*) [Field K] [NumberField K]\n" +
            section("NumberTheory/NumberField/InfinitePlace/Mult",
                    "theorem prod_mult_pow_mult", "end NumberField.InfinitePlace") +
            "end NumberField.InfinitePlace\n")

    # The RH pin already has special cases for the integers of Q, with the
    # same names. Keep the general results separate even in private imports.
    if name.endswith("/Global/RayClass/Rat.lean"):
        return text.replace("Rat.HeightOneSpectrum.", "Rat.HeightOneSpectrum.CramerBridge.")
    if name.endswith("/Padics/HeightOneSpectrum/Norm.lean"):
        text = (text.replace("namespace Rat.HeightOneSpectrum\n",
                             "namespace Rat.HeightOneSpectrum.CramerBridge\n")
                    .replace("end Rat.HeightOneSpectrum\n",
                             "end Rat.HeightOneSpectrum.CramerBridge\n")
                    .replace("Rat.HeightOneSpectrum.absNorm_asIdeal",
                             "Rat.HeightOneSpectrum.CramerBridge.absNorm_asIdeal")
                    .replace("tsum_heightOneSpectrum_rat_eq_tsum_primes",
                             "tsum_heightOneSpectrum_rat_eq_tsum_primes_cramerBridge"))
        return before("namespace Rat.IsIntegralClosure",
            "namespace Ideal\nomit [Algebra R ℚ] [IsIntegralClosure R ℤ ℚ] in\n" +
            section("RingTheory/Ideal/Norm/AbsNorm", "theorem span_absNorm_eq_self_of_ringEquiv",
                    "open scoped") + "end Ideal\n")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Tau Ceti at " + MANIFEST["tau_ceti_revision"])
    args = parser.parse_args()
    if not os.environ.get("LEAN_PATH"):
        parser.error("Run this script inside lake env, with the RH toolchain.")
    sources = collect(args.source)
    staged = {}
    for name in ORDER:
        relative = Path("Bridge") / name[len(PREFIX):]
        data = prepare(name, sources).encode("utf-8")
        check(data, MANIFEST["bridge_sha256"][name], relative)
        staged[relative] = data
    print(f"Verified {len(sources)} input files and {len(staged)} generated files.", flush=True)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(BUILD), *paths]))
    lean = ["lean", "--tstack=400000", "-j1", "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false"]
    for i, (relative, data) in enumerate(staged.items(), 1):
        file = BUILD / relative
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(data)
        print(f"[{i}/{len(staged)}] {relative}", flush=True)
        subprocess.run([*lean, "-o", relative.with_suffix(".olean"), relative],
                       env=env, cwd=BUILD, check=True)
    print("Compiling Cramer.lean together with Main", flush=True)
    subprocess.run([*lean, "-o", BUILD / "Cramer.olean", "Cramer.lean"],
                   env=env, cwd=ROOT, check=True)
    print("Checking transitive dependencies with private proof bodies", flush=True)
    result = subprocess.run(["lean", "--tstack=400000", "-j1", "VerifyCramer.lean"],
                            env=env, cwd=ROOT, stdout=subprocess.PIPE)
    report = result.stdout.decode("utf-8")
    print(report, flush=True)
    result.check_returncode()
    for theorem in ("riemannHypothesis", "TauCeti.cramer_primeCounting_of_riemannHypothesis",
                    "cramerPrimeCounting", "cramerPrimeGap", "cramerIntervals"):
        pattern = re.escape(theorem) + r"'? depends on axioms:\s*\[([^\]]*)\]"
        dep = re.search(pattern, report)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if not dep or {x.strip() for x in dep[1].split(",")} != allowed:
            raise RuntimeError(f"Check the axiom report for {theorem}")
    print("All five checks passed.")


if __name__ == "__main__":
    main()
