#!/usr/bin/env python3
"""Build the Erdős 855 results with the pinned RH release.

Use the command in VERIFY-855.md. The input is a checkout of Tau Ceti at
the revision in cramer-deps.json. No source in the checkout is modified.
"""
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / ".lake" / "build" / "cramer"
CHECKS = (
    "riemannHypothesis",
    "TauCeti.LFunctions.norm_mixedRiesz_zeroSeries_le_of_riemannHypothesis",
    "TauCeti.psi_sub_le_of_riemannHypothesis",
    "Chebyshev.eventually_primeCounting_mul_log_lower",
    "Erdos855.eventually_defect_of_riemannHypothesis",
    "Erdos855.strict_of_riemannHypothesis",
    "Erdos855.weakPairs_le_of_riemannHypothesis",
    "Erdos855.threshold_comparison",
    "Erdos855.erdos_855.variants.riemann_hypothesis",
    "Erdos855.erdos_855.variants.riemann_hypothesis_exceptions",
    "Erdos855.single_log_margin",
    "Erdos855.single_log_strict",
    "Erdos855.single_log_bound_including_ties",
    "Erdos855.single_log_exceptions",
)


def main():
    if len(sys.argv) != 2 or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Usage: lake env python3 build_erdos855.py path/to/TauCeti")
    source = Path(sys.argv[1]).resolve()
    subprocess.run([sys.executable, "build_cramer.py", source], cwd=ROOT, check=True)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(BUILD), *paths]))
    lean = ["lean", "--tstack=400000", "-j1", "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false"]
    for name in ("PrimeWindow", "Trapezoid", "UpperInterval", "PrimeLower",
                 "HardyLittlewood", "Exceptions", "Erdos855"):
        print(f"Compiling {name}.lean", flush=True)
        subprocess.run([*lean, "-o", BUILD / (name + ".olean"), name + ".lean"],
                       env=env, cwd=ROOT, check=True)
    print("Reading the proof bodies for all named results.", flush=True)
    result = subprocess.run([*lean, "Verify855.lean"], cwd=ROOT, env=env,
                            stdout=subprocess.PIPE)
    report = result.stdout.decode("utf-8")
    print(report, flush=True)
    result.check_returncode()
    for theorem in CHECKS:
        pattern = re.escape(theorem) + r"'? depends on axioms:\s*\[([^\]]*)\]"
        dep = re.search(pattern, report)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if not dep or {x.strip() for x in dep[1].split(",")} != allowed:
            raise RuntimeError(f"Check the axiom report for {theorem}")
    print(f"All {len(CHECKS)} checks passed.")


if __name__ == "__main__":
    main()
