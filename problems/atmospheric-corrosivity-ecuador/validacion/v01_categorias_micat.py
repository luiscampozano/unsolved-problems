"""v01: las categorías por velocidad de corrosión que calcula src/iso9223.py
con las medias de un año de la tesis deben coincidir con la Tabla XVIII de
Quito Toro (1994). Comprueba la Tabla 2 transcrita."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import pandas as pd
from iso9223 import categoria
d = pd.read_csv(os.path.join(os.path.dirname(__file__), "..", "data", "micat_ecuador_1993_94.csv"))
ok = True
for _, r in d.iterrows():
    # se clasifica con la media sin redondear de las tres probetas: en Riobamba
    # la tesis redondea el zinc a 0,10 (límite exacto C1/C2), pero la media de
    # 0,13; 0,13; 0,05 es 0,1033 (> 0,1 -> C2)
    ma = (r.acero_p1 + r.acero_p2 + r.acero_p3) / 3
    mz = (r.zinc_p1 + r.zinc_p2 + r.zinc_p3) / 3
    ca, cz = categoria(ma, "acero"), categoria(mz, "zinc")
    bien = (ca == r.cat_acero_tesis) and (cz == r.cat_zinc_tesis)
    ok &= bien
    print(f"{r.estacion:14s} acero {ma:6.2f} -> {ca} (tesis {r.cat_acero_tesis}) | "
          f"zinc {mz:6.4f} -> {cz} (tesis {r.cat_zinc_tesis}) {'OK' if bien else 'DIFERENTE'}")
# medias de probetas
for _, r in d.iterrows():
    for m in ("acero", "zinc"):
        vm = (r[f"{m}_p1"] + r[f"{m}_p2"] + r[f"{m}_p3"]) / 3
        if abs(vm - r[f"{m}_vm"]) > 0.015:
            print("aviso media", r.estacion, m, round(vm, 3), r[f"{m}_vm"]); ok = False
print("v01:", "PASA" if ok else "FALLA")
sys.exit(0 if ok else 1)
