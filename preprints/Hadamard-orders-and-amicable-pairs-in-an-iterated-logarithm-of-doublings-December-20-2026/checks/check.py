"""Run all finite checks with Python 3.10+ and its standard library."""

import arithmetic
import bands
import paley
import least
import names
import packets
import quartic
import quartic_routes
import symmetric
import transfer
import triangular


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    transfer.check()
    triangular.check()
    least.check()
    packets.check()
    arithmetic.check()
    symmetric.check()
    bands.check()
    paley.check()
    quartic_routes.check()
    names.check()
    quartic.check()
    print("All finite checks passed.")
