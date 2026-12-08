"""F2 con acero Grado 340 (NTE INEN 1623, tablas 4, 6 y 7: fy mínimo 340 MPa), en compresión.
Mismo cálculo que f2_sensibilidad.py con FY = 340 MPa. Sirve para ver si las conclusiones
dependen del grado del acero.
Uso: python f2_fy340.py --shard i --nshards n -> results/f2_fy340/sens_shard{i}.csv"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import f2_sensibilidad as f2  # noqa: E402

f2.FY = 340.0
f2.SALIDA = "f2_fy340"
if __name__ == "__main__":
    f2.main()
