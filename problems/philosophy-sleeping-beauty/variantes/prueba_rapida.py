import importlib.util, os, time
spec = importlib.util.spec_from_file_location('motor', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'motor.py'))
M = importlib.util.module_from_spec(spec); spec.loader.exec_module(M)
for nombre, v in [('original', M.ORIGINAL), ('original+lunes', M.ORIGINAL_LUNES), ('Conitzer', M.CONITZER)]:
    t = time.time()
    r = {f'{a[0]}+{a[1]}': M.hay_dutch_book(v, a) for a in M.AGENTES}
    print(nombre, round(time.time() - t, 3), 's', {k: ('CAE' if b else 'resiste') for k, b in r.items()})
    for a in M.AGENTES:
        ok, libro = M.hay_dutch_book(v, a, True)
        if ok: assert M.verificar_libro(v, a, libro), (nombre, a)
