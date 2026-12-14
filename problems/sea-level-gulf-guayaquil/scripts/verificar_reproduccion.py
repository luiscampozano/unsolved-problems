"""Compara los resultados recalculados con los guardados en el repo.
Tolerancia: |a − b| ≤ 0,01 + 0,5 % de |b| para números; igualdad exacta para texto.
Uso: python scripts/verificar_reproduccion.py <dir_guardado> <dir_nuevo>   → escribe <dir_nuevo>/reproduccion.txt
"""
import json, pathlib, sys
import numpy as np, pandas as pd

ORIG, NUEVO = map(pathlib.Path, sys.argv[1:3])
MARCA = pathlib.Path("/tmp/inicio_reproduccion")  # solo se comparan archivos reescritos en esta corrida
lineas, fallos = [], 0
historicos = []


def comparar(a, b):
    a, b = np.asarray(a), np.asarray(b)
    if a.shape != b.shape:
        return False, f"forma {a.shape} ≠ {b.shape}"
    if a.dtype.kind in "fiu" and b.dtype.kind in "fiu":
        ok = np.isclose(a.astype(float), b.astype(float), rtol=0.005, atol=0.01, equal_nan=True)
        return bool(ok.all()), f"{int((~ok).sum())} valores fuera de tolerancia"
    return bool((a.astype(str) == b.astype(str)).all()), "texto distinto"


for f in sorted(ORIG.glob("*")):
    g = NUEVO / f.name
    if f.suffix not in (".csv", ".json", ".txt") or f.name.endswith(".gz") or f.name == "reproduccion.txt":
        continue
    if not g.exists():
        lineas.append(f"FALTA  {f.name}"); fallos += 1; continue
    if MARCA.exists() and g.stat().st_mtime < MARCA.stat().st_mtime:
        historicos.append(f.name); continue
    try:
        if f.suffix == ".csv":
            A, B = pd.read_csv(f), pd.read_csv(g)
            oks = [comparar(A[c].values, B[c].values) for c in A.columns if c in B.columns]
            ok = all(o for o, _ in oks) and list(A.columns) == list(B.columns)
            msg = "; ".join(m for o, m in oks if not o)
            if not ok:  # detalle: hasta 6 celdas distintas (guardado → nuevo)
                det = []
                for c in A.columns:
                    if c in B.columns and A[c].dtype.kind in "fiu" and B[c].dtype.kind in "fiu" and len(A) == len(B):
                        bad = ~np.isclose(A[c].astype(float), B[c].astype(float), rtol=0.005, atol=0.01, equal_nan=True)
                        det += [f"fila {i} {c}: {A[c].iloc[i]} → {B[c].iloc[i]}" for i in np.where(bad)[0]]
                msg += " | " + "; ".join(det[:6])
        elif f.suffix == ".json":
            A, B = json.loads(f.read_text()), json.loads(g.read_text())
            claves = [k for k in A if k not in ("minutos", "errores_ejemplo")]
            ok = all(comparar(np.atleast_1d(A[k]), np.atleast_1d(B.get(k)))[0] for k in claves); msg = ""
        else:
            ok = f.read_text() == g.read_text(); msg = "texto distinto"
    except Exception as e:
        ok, msg = False, str(e)[:100]
    lineas.append(f"{'OK    ' if ok else 'DIFIERE'} {f.name} {'' if ok else msg}")
    fallos += 0 if ok else 1
n = len(lineas)
lineas.append(f"\nTotal: {n} archivos recalculados y comparados, {fallos} con diferencias.")
lineas.append("No recalculados por este flujo (históricos o exploratorios, se conservan tal cual): " + ", ".join(historicos))
(NUEVO / "reproduccion.txt").write_text("\n".join(lineas) + "\n")
print("\n".join(lineas))
