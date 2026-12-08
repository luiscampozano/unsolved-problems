"""F3 en FLEXIÓN: peor esquina INEN 1623 con momento Mxx (lee results/f2m/actions).
Uso: python f3m_flexion.py --shard i --nshards n -> results/f3m/esquina_shard{i}.csv"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import f2_sensibilidad as f2  # noqa: E402
import f3_peor_esquina as f3  # noqa: E402

f2.CARGA = "M"
f3.ENTRADA, f3.SALIDA = "f2m", "f3m"
if __name__ == "__main__":
    f3.main()
