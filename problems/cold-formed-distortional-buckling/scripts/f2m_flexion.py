"""F2 en FLEXIÓN (eje fuerte; correas): igual que f2_sensibilidad.py pero con momento Mxx.
"Py_N" en la salida significa My (N·mm) y "PcrD"/"Pnd" significan Mcrd/Mnd (N·mm).
Solución a mano y curva DSM de vigas validadas en validacion/v06_viga.py.
Uso: python f2m_flexion.py --shard i --nshards n -> results/f2m/sens_shard{i}.csv"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import f2_sensibilidad as f2  # noqa: E402

f2.CARGA = "M"
f2.SALIDA = "f2m"
if __name__ == "__main__":
    f2.main()
