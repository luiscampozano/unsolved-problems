"""Prueba de humo de Z3 para F0 (determinista)."""

import sys
import z3


def main() -> int:
    print(f"Z3 version: {z3.get_version_string()}")

    a = z3.Bool("a")
    b = z3.Bool("b")

    s_sat = z3.Solver()
    s_sat.add(a, z3.Not(b))
    res_sat = s_sat.check()
    assert res_sat == z3.sat, f"Se esperaba sat, se obtuvo {res_sat}"

    s_unsat = z3.Solver()
    s_unsat.add(a, z3.Not(a))
    res_unsat = s_unsat.check()
    assert res_unsat == z3.unsat, f"Se esperaba unsat, se obtuvo {res_unsat}"

    print("OK: Z3 operativo")
    return 0


if __name__ == "__main__":
    sys.exit(main())
