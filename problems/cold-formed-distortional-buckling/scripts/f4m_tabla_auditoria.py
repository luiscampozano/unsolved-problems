"""F4 en FLEXIÓN (Mxx; lee results/f2m). Pnd significa Mnd y Py significa My. Tabla de sensibilidades lineales por perfil para auditoría.

Para cada perfil G y cada variable x, pendiente central de Pnd (definición PcrD_Lmano):
  s_x = (Pnd(x+) - Pnd(x-)) / (2 * Δx * Pnd_nom)   [fracción por unidad]
Unidades de Δ: mm para c, b, h; fracción para e (±5 % -> Δ = 0,05); grados para ángulos; R se
reporta como cambio entre R=1e y R=3e. Con eso, un auditor estima el cambio de capacidad de un
lote medido como Σ s_x · (x_medido - x_nominal) (válido si F3 confirma la superposición lineal).
También se reporta, por perfil, la reducción admisible de la pestaña y del espesor para perder
como máximo 5 % de Pnd (actuando sola cada variable, extrapolación lineal).
Salida: results/f4/sensibilidades_auditoria.csv
"""
import csv
import glob
import os

AQUI = os.path.dirname(os.path.abspath(__file__))
f2 = {}
for fn in sorted(glob.glob(os.path.join(AQUI, "..", "results", "f2m", "actions", "sens_shard*.csv"))):
    for r in csv.DictReader(open(fn, encoding="utf-8")):
        f2.setdefault(r["designacion"], {})[r["variante"]] = r
cat = list(csv.DictReader(open(os.path.join(AQUI, "..", "data", "catalogo_inen1623_G.csv"), encoding="utf-8")))
os.makedirs(os.path.join(AQUI, "..", "results", "f4m"), exist_ok=True)
out = os.path.join(AQUI, "..", "results", "f4m", "sensibilidades_auditoria.csv")
campos = ["designacion", "Mnd_nom_kNm", "Mnd_sobre_My", "s_c_por_mm", "s_b_por_mm", "s_h_por_mm", "s_e_por_1pct",
          "s_ala_por_grado", "s_labio_por_grado", "dR_1e_a_3e", "pestana_admisible_mm_5pct", "espesor_admisible_pct_5pct"]
with open(out, "w", newline="", encoding="utf-8") as fh:
    w = csv.DictWriter(fh, fieldnames=campos)
    w.writeheader()
    for r in cat:
        d = f2[r["designacion"]]
        P = lambda v: float(d[v]["Pnd_Lmano_N"])  # noqa: E731
        nom = P("nominal")
        g = lambda v: float(d[v][{"c": "c_mm", "b": "b_mm", "h": "h_mm"}[v[0]]])  # noqa: E731
        s_c = (P("c+") - P("c-")) / ((g("c+") - g("c-")) * nom)
        s_b = (P("b+") - P("b-")) / ((g("b+") - g("b-")) * nom)
        s_h = (P("h+") - P("h-")) / ((g("h+") - g("h-")) * nom)
        s_e = (P("e+5%") - P("e-5%")) / (10 * nom)
        s_a = (P("ala+2") - P("ala-2")) / (4 * nom)
        s_l = (P("labio+2") - P("labio-2")) / (4 * nom)
        dR = (P("R=3e") - P("R=1e")) / nom
        w.writerow({"designacion": r["designacion"], "Mnd_nom_kNm": f"{nom / 1e6:.4g}",
                    "Mnd_sobre_My": f"{nom / float(d['nominal']['Py_N']):.4g}",
                    "s_c_por_mm": f"{s_c:.4g}", "s_b_por_mm": f"{s_b:.4g}", "s_h_por_mm": f"{s_h:.4g}",
                    "s_e_por_1pct": f"{s_e:.4g}", "s_ala_por_grado": f"{s_a:.4g}", "s_labio_por_grado": f"{s_l:.4g}",
                    "dR_1e_a_3e": f"{dR:.4g}",
                    "pestana_admisible_mm_5pct": f"{0.05 / s_c:.3g}" if s_c > 0 else "",
                    "espesor_admisible_pct_5pct": f"{0.05 / s_e:.3g}" if s_e > 0 else ""})
print("escrito", out)
