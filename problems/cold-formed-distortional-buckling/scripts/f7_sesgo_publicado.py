"""F7: escenarios de SESGO de fabricación tomados de mediciones publicadas (escaneo láser de C
reales de EE. UU.; Zhao & Schafer 2016, CCFSS, https://core.ac.uk/download/229107251.pdf, tablas 2a
y 2b; y Zhao & Schafer 2017, SSRC). Se aplican al catálogo G de la NTE INEN 1623 con el mismo modelo
de F2, en compresión (P) y flexión (M).

Escenario A ("tipo 600S137-54"): alas -5,8 %, labios +4 % (media de +5,3 y +2,6), alma 0,
  radios +14 % (media de 28,6, 28,6, 0, 0), ángulo ala-alma -2,1° (cierra; 87,8-88,0°),
  ángulo ala-labio -11° (cierra; 79,0-79,1°).
Escenario B ("tipo 362S162-68"): alma +2,5 %, alas +1,2 % (media de 0 y +2,45), labios +1 %
  (media de +4 y -2), radios +78 % (media de 72-94 %), ángulo ala-alma +2,4° (abre; 92,3-92,5°),
  ángulo ala-labio -8,5° (cierra; 78,1 y 84,9°).
Espesor: no medido en esas fuentes; se mantiene el nominal. Los ángulos θ1-θ2 se interpretan como
ala-labio y θ3-θ4 como ala-alma (la fuente dice que los ángulos ala-labio tienen la mayor variación).
Uso: python f7_sesgo_publicado.py --shard i --nshards n -> results/f7/sesgo_shard{i}.csv
"""
import argparse
import csv
import os
import sys

AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, AQUI)
import f2_sensibilidad as f2  # noqa: E402

ESC = {"A_600S": dict(fh=1.0, fb=0.942, fc=1.04, fR=1.14, aa=-2.1, al=-11.0),
       "B_362S": dict(fh=1.025, fb=1.012, fc=1.01, fR=1.78, aa=2.4, al=-8.5)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard", type=int, default=0)
    ap.add_argument("--nshards", type=int, default=1)
    a = ap.parse_args()
    cat = list(csv.DictReader(open(os.path.join(AQUI, "..", "data", "catalogo_inen1623_G.csv"), encoding="utf-8")))
    os.makedirs(os.path.join(AQUI, "..", "results", "f7"), exist_ok=True)
    campos = ["designacion", "carga", "escenario", "Py_N", "PcrD_Lmano_N", "Pnd_Lmano_N", "Pnd_rel", "Py_rel",
              "PcrD_rel", "minimos"]
    with open(os.path.join(AQUI, "..", "results", "f7", f"sesgo_shard{a.shard}.csv"), "w", newline="",
              encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=campos)
        w.writeheader()
        for r in cat[a.shard::a.nshards]:
            h, b, c, e, R = (float(r[k]) for k in ("h_mm", "b_mm", "c_mm", "e_mm", "R_mm"))
            for carga in ("P", "M"):
                f2.CARGA = carga
                nom = f2.caso(h, b, c, e, R)
                for nombre, s in [("nominal", None)] + list(ESC.items()):
                    res = nom if s is None else f2.caso(h * s["fh"], b * s["fb"], c * s["fc"], e, R * s["fR"],
                                                       s["aa"], s["al"])
                    w.writerow({"designacion": r["designacion"], "carga": carga, "escenario": nombre,
                                "Py_N": f"{res['Py_N']:.6g}", "PcrD_Lmano_N": f"{res['PcrD_Lmano_N']:.6g}",
                                "Pnd_Lmano_N": f"{res['Pnd_Lmano_N']:.6g}",
                                "Pnd_rel": f"{res['Pnd_Lmano_N'] / nom['Pnd_Lmano_N']:.6g}",
                                "Py_rel": f"{res['Py_N'] / nom['Py_N']:.6g}",
                                "PcrD_rel": f"{res['PcrD_Lmano_N'] / nom['PcrD_Lmano_N']:.6g}",
                                "minimos": res.get("minimos", "")})
                    fh.flush()
            print(r["designacion"], "listo", flush=True)


if __name__ == "__main__":
    main()
