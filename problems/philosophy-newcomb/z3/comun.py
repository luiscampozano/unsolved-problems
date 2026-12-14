"""Utilidades comunes para los scripts Z3 del problema de Newcomb.
Tabla conjunta 2x2: a=P(y=AB,g=AB), b=P(y=AB,g=B), c=P(y=B,g=AB), d=P(y=B,g=B).
Pagos: Wolpert y Benford, preprint arXiv 0904.2540v3, Tabla 1, p. 19."""
from z3 import Real, Solver, And, Or, Not, sat, unsat

PAGO = {("AB", "AB"): 1000, ("AB", "B"): 1001000, ("B", "AB"): 0, ("B", "B"): 1000000}  # (y, g)


def tabla(prefijo=""):
    a, b, c, d = (Real(prefijo + n) for n in "abcd")
    return a, b, c, d, And(a >= 0, b >= 0, c >= 0, d >= 0, a + b + c + d == 1)


def tabla_alfa(alfa, zAB, zB):
    """Tabla 2 del apéndice de WB (p. 20): exactitud alfa en el soporte."""
    return alfa * zAB, (1 - alfa) * zAB, (1 - alfa) * zB, alfa * zB


def comprobar(nombre, s, esperado):
    r = s.check()
    ok = r == esperado
    print(f"{'OK ' if ok else 'FALLA'} {nombre}: {r} (esperado {esperado})")
    if r == sat:
        print("     modelo:", s.model())
    assert ok, nombre
