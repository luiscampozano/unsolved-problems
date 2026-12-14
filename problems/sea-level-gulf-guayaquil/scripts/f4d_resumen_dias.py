"""v14 (respuesta a la auditoría, A11): resumen de días por año con pleamar estimada >= umbral en Guayaquil,
separando años de El Niño fuerte del resto. Lee results/f4b_dias_umbral.csv (serie c = 1).

Años de El Niño fuerte (máximo anual del evento): 1997, 1998, 2015, 2023. 2026 se reporta aparte (año incompleto).
Solo años con cobertura >= 0,9."""
import pathlib
import pandas as pd

R = pathlib.Path(__file__).resolve().parents[1]; OUT = R / "results"
NINO = [1997, 1998, 2015, 2023]


def main():
    d = pd.read_csv(OUT / "f4b_dias_umbral.csv")
    d = d[(d.cobertura >= 0.9) & (d.anio <= 2025)]
    filas = []
    for u in ("4.3", "4.5", "4.7", "4.9"):
        c = f"gye_c1_ge{u}"
        for grupo, s in (("El Niño fuerte", d[d.anio.isin(NINO)]), ("otros años", d[~d.anio.isin(NINO)])):
            filas.append(dict(umbral_m=float(u), grupo=grupo, anios=len(s), minimo=int(s[c].min()),
                              p10=round(s[c].quantile(0.1), 1), mediana=round(s[c].median(), 1),
                              p90=round(s[c].quantile(0.9), 1), maximo=int(s[c].max()),
                              anio_min=int(s.anio[s[c].idxmin()]), anio_max=int(s.anio[s[c].idxmax()])))
    T = pd.DataFrame(filas); T.to_csv(OUT / "f4d_resumen_dias.csv", index=False); print(T.to_string(index=False))


if __name__ == "__main__":
    main()
