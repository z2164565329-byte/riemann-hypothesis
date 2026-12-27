#!/usr/bin/env python3
"""Build the near-linear exceptional set for Erdős 855 with the pinned RH release.

Use the command in VERIFY-SPARSE.md. The input is a checkout of Tau Ceti at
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
    "MellinMoment.norm_ramp_integral_le",
    "MellinMoment.integral_energy_le",
    "MellinMoment.pair_sum_le",
    "TauCeti.LFunctions.exists_integral_energy_amplitude_le",
    "TauCeti.LFunctions.exists_approximation_mixed",
    "TauCeti.large_mixed_of_psi",
    "TauCeti.exists_anomaly_majorant",
    "TauCeti.exists_excess_card_le",
    "Erdos855.weakPairs_log_cube_of_riemannHypothesis",
    "Erdos855.exceptions_log_cube_of_riemannHypothesis",
    "Erdos855.near_linear_including_ties",
    "Erdos855.near_linear_exceptions",
    "Erdos855.near_linear_statement",
)


def main():
    if len(sys.argv) != 2 or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Usage: lake env python3 build_sparse.py path/to/TauCeti")
    source = Path(sys.argv[1]).resolve()
    subprocess.run([sys.executable, "build_cramer.py", source], cwd=ROOT, check=True)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(BUILD), *paths]))
    lean = ["lean", "--tstack=400000", "-j1", "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false"]
    for name in ("PrimeWindow", "Trapezoid", "UpperInterval", "PrimeLower",
                 "HardyLittlewood", "Exceptions", "Erdos855",
                 "MellinKernel", "PoissonBands", "RieszSpectrum", "ShortAnomaly", "ShortMeanSquare", "AnomalyCount", "SparsePairs", "Erdos855Sparse"):
        print(f"Compiling {name}.lean", flush=True)
        subprocess.run([*lean, "-o", BUILD / (name + ".olean"), name + ".lean"],
                       env=env, cwd=ROOT, check=True)
    print("Reading the proof bodies for all named results.", flush=True)
    result = subprocess.run([*lean, "VerifySparse.lean"], cwd=ROOT, env=env,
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
