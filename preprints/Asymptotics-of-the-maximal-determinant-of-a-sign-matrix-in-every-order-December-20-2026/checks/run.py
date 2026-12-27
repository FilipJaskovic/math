"""Run from any directory with Python 3.10 or later. No third-party packages."""

import sys
from pathlib import Path

sys.dont_write_bytecode = True
if sys.flags.isolated or getattr(sys.flags, "safe_path", False):
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_additive
import check_band
import check_barba
import check_binary
import check_border
import check_certificates
import check_cyclic
import check_distance
import check_exponents
import check_mixing
import check_packets
import check_planes
import check_primes
import check_seeds
import check_restrictions
import check_reuse
import check_short


def main():
    suites = (check_seeds, check_certificates, check_additive, check_barba, check_band, check_packets, check_binary,
              check_planes, check_mixing, check_reuse, check_restrictions,
              check_cyclic, check_short, check_border, check_primes,
              check_exponents, check_distance)
    for suite in suites:
        print(f"\n{suite.__name__}.py", flush=True)
        suite.main()
    print(f"\nAll {len(suites)} suites passed.")


if __name__ == "__main__":
    main()
