#!/usr/bin/env python3
"""Build the primes between powers and Mills results with the pinned RH release.

Use the command in VERIFY-MILLS.md. The input is a checkout of Tau Ceti at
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
    "dudek",
    "TauCeti.exists_prime_le_add_three_mul_rpow_of_dudek",
    "TauCeti.exists_prime_between_rpow_of_dudek",
    "TauCeti.exists_prime_between_pow_of_dudek",
    "PrimePowers.interval",
    "PrimePowers.consecutive_real",
    "PrimePowers.consecutive",
    "PrimePowers.between_cubes",
    "Mills.term_succ_add_one_lt",
    "Mills.one_lt_constant",
    "Mills.floor_constant",
    "Mills.isLeast_constant",
    "Mills.mills",
    "Mills.first_30_places",
    "TauCeti.eventually_eq_or_exp_neg_lt_abs_sub_int",
    "TauCeti.eventually_exp_neg_lt_abs_sub_round",
    "Mills.term_lt_power",
    "Mills.eventually_error_le",
    "Mills.irrational_pow",
    "Mills.mills_irrational",
)


def main():
    if len(sys.argv) != 2 or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Usage: lake env python3 build_mills.py path/to/TauCeti")
    source = Path(sys.argv[1]).resolve()
    subprocess.run([sys.executable, "build_cramer.py", source], cwd=ROOT, check=True)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(BUILD), *paths]))
    lean = ["lean", "--tstack=400000", "-j1", "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false"]
    for name in ("PrimeWindow", "ConsecutivePowers", "CubePrimes", "Mills", "MillsDigits",
                 "PrimeProducts", "MahlerPowers", "MillsIrrational"):
        print(f"Compiling {name}.lean", flush=True)
        subprocess.run([*lean, "-o", BUILD / (name + ".olean"), name + ".lean"],
                       env=env, cwd=ROOT, check=True)
    print("Reading the proof bodies for all named results.", flush=True)
    result = subprocess.run([*lean, "VerifyMills.lean"], cwd=ROOT, env=env,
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
