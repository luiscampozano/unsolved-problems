"""Recorre la familia pre-registrada de variantes (§11.2) y busca Dutch books para los 9 agentes.
Uso: python3 -I generar.py <fragmento> <total_fragmentos>   → resultados/variantes/frag_<i>.json
"""
import importlib.util, itertools, json, os, sys, time, hashlib
from fractions import Fraction as F
AQUI = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('motor', os.path.join(AQUI, 'motor.py'))
M = importlib.util.module_from_spec(spec); spec.loader.exec_module(M)
ETQ = ('a', 'b', 'g')
CHANCES = (F(1, 2), F(1, 3))


def secuencias(max_desp):
    for k in range(1, max_desp + 1):
        yield from itertools.product(ETQ, repeat=k)


def con_info(seq, info):
    desp = [(e,) for e in seq]
    if info:
        desp[0] = desp[0] + ('m',)       # "te digo que es el primer despertar"
    return tuple(desp)


def clave(variante):
    def forma(v):
        return tuple(sorted((str(ch), d) for ch, d in v))
    sw = [(ch, tuple(M.swap_celda(d) for d in desp)) for ch, desp in variante]
    return min(forma(variante), forma(sw))


def familia(nombre='A'):
    if nombre == 'B':
        yield from familia_B(); return
    for info in (False, True):
        for p in CHANCES:                                   # 1 moneda: 2 mundos, 1–3 despertares
            for s1, s2 in itertools.product(list(secuencias(3)), repeat=2):
                yield [(p, con_info(s1, info)), (1 - p, con_info(s2, info))]
        for p, q in itertools.product(CHANCES, repeat=2):   # 2 monedas: 4 mundos, 1–2 despertares
            ch = [p * q, p * (1 - q), (1 - p) * q, (1 - p) * (1 - q)]
            for ss in itertools.product(list(secuencias(2)), repeat=4):
                yield [(ch[i], con_info(ss[i], info)) for i in range(4)]


def familia_B():
    for info in (False, True):
        for p in (F(1, 2), F(1, 3), F(1, 4)):               # 1 moneda: 1–4 despertares
            for s1, s2 in itertools.product(list(secuencias(4)), repeat=2):
                yield [(p, con_info(s1, info)), (1 - p, con_info(s2, info))]
        for p, q in itertools.product(CHANCES, repeat=2):   # 2 monedas: 1–3 despertares
            ch = [p * q, p * (1 - q), (1 - p) * q, (1 - p) * (1 - q)]
            S = list(secuencias(3))
            for ss in itertools.product(S, repeat=4):
                yield [(ch[i], con_info(ss[i], info)) for i in range(4)]


def main(frag, total, familia_nombre='A'):
    vistos, res = set(), {f'{r}+{d}': {'caidas': 0, 'ejemplo': None} for r, d in M.AGENTES}
    nsim = 0
    nvar, t0 = 0, time.time()
    for v in familia(familia_nombre):
        k = clave(v)
        h = int(hashlib.sha256(repr(k).encode()).hexdigest(), 16) % total
        if h != frag or k in vistos:
            continue
        vistos.add(k); nvar += 1
        tam = sum(len(d) for _, d in v)
        simetrica = M.simetria(v) is not None
        nsim += simetrica
        memo = {}
        for a in M.AGENTES:
            nombre = f'{a[0]}+{a[1]}'
            if a[1] == 'EDT-sim' and not simetrica:
                cae = memo[(a[0], 'EDT-celda')]       # sin simetría, EDT-sim = EDT-celda (misma restricción)
            else:
                cae = M.hay_dutch_book(v, a)
            memo[a] = cae
            if cae:
                r = res[nombre]; r['caidas'] += 1
                if r['ejemplo'] is None or tam < r['ejemplo']['tamano']:
                    ok, libro = M.hay_dutch_book(v, a, True)
                    assert M.verificar_libro(v, a, libro), (v, a)
                    r['ejemplo'] = {'tamano': tam, 'variante': [[str(ch), [list(d) for d in desp]] for ch, desp in v], 'libro': libro}
    os.makedirs(os.path.join(AQUI, '..', 'resultados', 'variantes'), exist_ok=True)
    out = {'familia': familia_nombre, 'fragmento': frag, 'total': total, 'variantes': nvar, 'simetricas': nsim, 'segundos': round(time.time() - t0), 'agentes': res}
    json.dump(out, open(os.path.join(AQUI, '..', 'resultados', 'variantes', f'{familia_nombre}_frag_{frag}.json'), 'w'), indent=1, ensure_ascii=False)
    print(json.dumps({k: v['caidas'] for k, v in res.items()}), nvar, 'variantes', out['segundos'], 's')


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else 'A')
