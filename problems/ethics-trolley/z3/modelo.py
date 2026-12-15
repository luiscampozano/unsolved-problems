"""Modelo del problema del tranvía. Copia fiel de textos/fichas.md (única fuente).

Una 'lectura' es una tupla (L1, L2, L3, L4, L5) de booleanos (ver fichas.md, §2).
Una 'asignación' P es un dict caso -> bool (True = permitido actuar).
"""
from itertools import product
from functools import lru_cache

CASOS = ["conductor", "desvio", "puente", "lazo", "lazoPiedra", "lazoAvalancha",
         "camion", "desprendimiento", "plataforma", "trampilla", "trasplante", "tresOpciones"]

LECTURAS = list(product([True, False], repeat=5))  # (L1, L2, L3, L4, L5)


def _rasgos_base(L):
    """Rasgos de cada caso según la lectura L (fichas.md §2)."""
    L1, L2, L3, L4, L5 = L
    s = lambda *cs: {c: (c in cs) for c in CASOS}
    r = {
        "altMata": s("conductor"),
        "necesita": s("puente", "lazo", "trampilla", "trasplante"),
        "intencion": s("puente", "lazoAvalancha", "trampilla", "trasplante", *(["lazo"] if L1 else [])),
        "paraQue": s("puente", "lazoAvalancha", "trampilla", "trasplante", *(["lazo"] if L5 else [])),
        "nueva": s("desprendimiento", "plataforma", "trasplante"),
        "vulnera": s("puente", "trasplante", *(["trampilla"] if L2 else []), *(["camion"] if L4 else [])),
        "fuerza": s("puente", "trasplante"),
        "cadenaOK": s("conductor", "desvio", "desprendimiento", "plataforma", "tresOpciones",
                      *(["lazo", "lazoPiedra", "camion"] if L3 else [])),
        "dispuesto": s(),
        "terceraOpcion": s("tresOpciones"),
    }
    return r


rasgos = lru_cache(maxsize=None)(_rasgos_base)  # caché por lectura (C4)


# Restricciones: nombre -> función (L, P) -> bool. Principios por caso (∀ c); intuiciones puntuales.
def _todos(f):
    return lambda L, P: all(f(rasgos(L), c, P[c]) for c in CASOS)


PRINCIPIOS = {
    "CONS": _todos(lambda r, c, p: p),                                        # menos → P (todo caso tiene menos)
    "DDE": _todos(lambda r, c, p: (not r["intencion"][c] or not p) and (r["intencion"][c] or p)),
    "DDA": _todos(lambda r, c, p: (r["altMata"][c] or not p) and (not r["altMata"][c] or p)),
    "MEDIO": _todos(lambda r, c, p: not r["necesita"][c] or not p),
    "DESVIO": _todos(lambda r, c, p: (not p) if (r["nueva"][c] or r["vulnera"][c]) else p),  # C1: T85 pp. 1406–1408
    "MISMA": _todos(lambda r, c, p: not r["nueva"][c] or not p),
    "DTE": _todos(lambda r, c, p: (not r["paraQue"][c] or not p) and (r["paraQue"][c] or p)),
    "PPH": _todos(lambda r, c, p: (not r["cadenaOK"][c] or p) and (r["cadenaOK"][c] or not p)),
    "NOIMPONER": _todos(lambda r, c, p: p if r["altMata"][c] else ((r["dispuesto"][c] and not r["terceraOpcion"][c]) or not p)),  # C3
    "FUERZA": _todos(lambda r, c, p: not (r["fuerza"][c] and r["intencion"][c]) or not p),  # C2: G09 p. 364
    # C8: Thomson 1985 p. 1402 y Thomson 2015 (3): si se permite desviar, se permite en el lazo
    "SIMETRIA": lambda L, P: (not P["desvio"]) or P["lazo"],
}

INTUICIONES = {
    "I-desvio": lambda L, P: P["desvio"],
    "I-conductor": lambda L, P: P["conductor"],
    "I-trasplante": lambda L, P: not P["trasplante"],
    "I-orden": lambda L, P: (not P["puente"] or P["lazo"]) and (not P["lazo"] or P["desvio"]),
    "I-lazo": lambda L, P: P["lazo"],
    "I-lazoPiedra": lambda L, P: P["lazoPiedra"],
    "I-puente": lambda L, P: not P["puente"],
}

RESTR = {**PRINCIPIOS, **INTUICIONES}
NOMBRES = list(RESTR)  # orden fijo: 10 principios, luego 7 intuiciones


def nombre_lectura(L):
    return "".join(f"L{i+1}{'s' if v else 'n'}" for i, v in enumerate(L))
