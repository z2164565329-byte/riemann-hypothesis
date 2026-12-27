#!/usr/bin/env python3
"""Build the prime-square theorem with the pinned RH release.

Use the command in VERIFY-FIVE-HALVES.md. The input is a checkout of Tau Ceti at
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
    "Chebyshev.psi_sub_psi_le_theta_sub_theta_add_local",
    "PrimePowers.step_bounds",
    "PrimePowers.mass_of_geometric",
    "PrimePowers.prime_of_mass",
    "TauCeti.exact_main_le_psi_geometric",
    "TauCeti.prime_in_root_window_of_riemannHypothesis",
    "PrimePowers.root_window",
    "PrimePowers.fiveHalves_small",
    "PrimePowers.prime_in_fifth_window",
    "PrimePowers.between_real_powers",
    "PrimePowers.five_halves",
    "PrimePowers.prime_square_between_fifths",
)


def main():
    if len(sys.argv) != 2 or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Usage: lake env python3 build_five_halves.py path/to/TauCeti")
    source = Path(sys.argv[1]).resolve()
    subprocess.run([sys.executable, "build_cramer.py", source], cwd=ROOT, check=True)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(BUILD), *paths]))
    lean = ["lean", "--tstack=400000", "-j1", "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false"]
    for name in ("PrimeWindow", "ConsecutivePowers", "LocalPrimePowers", "ShortRoot",
                 "RootWindow", "FiveHalvesSmall", "FiveHalves"):
        print(f"Compiling {name}.lean", flush=True)
        subprocess.run([*lean, "-o", BUILD / (name + ".olean"), name + ".lean"],
                       env=env, cwd=ROOT, check=True)
    print("Reading the proof bodies for all named results.", flush=True)
    result = subprocess.run([*lean, "VerifyFiveHalves.lean"], cwd=ROOT, env=env,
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
