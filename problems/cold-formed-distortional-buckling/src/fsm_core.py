"""Núcleo de cálculo: pandeo elástico por franjas finitas (pyCUFSM) y curvas DSM.

Unidades consistentes (las que se pasen). Sección C con labios (o G de la INEN),
dimensiones exteriores (out-to-out) como en las tablas de catálogo.
"""
import numpy as np
from pycufsm.fsm import strip_new
from pycufsm.pre.geometry import c_section


def nodos_c(h, b, c, t, r_in, mesh=True):
    """Nodos de la línea media de una C/G con labios (dimensiones exteriores, radio interior r_in).
    NOTA (2026-12-08): pyCUFSM 0.2.0 `c_section` coloca la punta del labio superior en
    d-(l-t/2) con el alma superior en d-t, es decir, el labio superior queda más corto que el
    inferior en t. Por eso se usa nodos_g (simétrica). Los resultados F0 anteriores a este
    cambio usaban c_section y quedan reemplazados."""
    return nodos_g(h, b, c, t, r_in)


def nodos_c_recto(h, b, c, t, n_web=8, n_fl=4, n_lip=2):
    """C con esquinas rectas (modelo de línea media habitual en CUFSM para DSM).
    Línea media: alma h-t, ala b-t, labio c-t/2. Devuelve (nodos, n_nodos_principales=6)."""
    hw, bf, dl = h - t, b - t, c - t / 2
    esquinas = [(bf, dl), (bf, 0), (0, 0), (0, hw), (bf, hw), (bf, hw - dl)]
    subs = [n_lip, n_fl, n_web, n_fl, n_lip]
    pts = [esquinas[0]]
    for (p0, p1, n) in zip(esquinas[:-1], esquinas[1:], subs):
        for k in range(1, n + 1):
            pts.append((p0[0] + (p1[0] - p0[0]) * k / n, p0[1] + (p1[1] - p0[1]) * k / n))
    return np.array(pts)


def longitudes(h, b, n=90):
    return np.logspace(np.log10(0.1 * min(b, h)), np.log10(200 * h), n)


def firma(h, b, c, t, r_in, E, nu, fy, cfsm=None, n=90, esquinas="redondas"):
    """Curva firma (factor de carga Pcr/Py vs media onda) en compresión pura.
    esquinas: "redondas" (radio interior r_in) o "rectas" (necesario para cFSM)."""
    if esquinas == "rectas":
        nodes = nodos_c_recto(h, b, c, t)
    else:
        nodes = np.asarray(nodos_c(h, b, c, t, r_in))
    L = longitudes(h, b, n)
    kw = {}
    if cfsm is not None:
        kw["cfsm_config"] = cfsm
    sig, curve, shapes, ns, L = strip_new(
        props={"acero": {"E": E, "nu": nu}},
        nodes=nodes,
        elements=[{"nodes": "all", "t": t, "mat": "acero"}],
        lengths=L,
        yield_force={"force": "P", "direction": "+", "f_y": fy, "restrain": False, "offset": [0, 0]},
        analysis_config={"B_C": "S-S", "n_eigs": 10},
        **kw,
    )
    return np.asarray(L), np.asarray(sig)


def minimos_locales(L, lf):
    """Índices de mínimos locales interiores de la curva firma."""
    return [i for i in range(1, len(lf) - 1) if lf[i] < lf[i - 1] and lf[i] <= lf[i + 1]]


def cfsm_dist(n_main_nodes=6):
    nd = n_main_nodes - 4
    return {"glob_modes": [0, 0, 0, 0], "dist_modes": [1] * nd, "local_modes": [0] * 1000,
            "other_modes": [0] * 1000, "null_space": "ST", "normalization": "none",
            "coupled": True, "orthogonality": "natural"}


def dsm_dist(Pcrd, Py):
    """AISI S100 / DSM, resistencia nominal distorsional en compresión."""
    lam = np.sqrt(Py / Pcrd)
    if lam <= 0.561:
        return Py
    r = (Pcrd / Py) ** 0.6
    return (1 - 0.25 * r) * r * Py


def dsm_local(Pcrl, Pne):
    lam = np.sqrt(Pne / Pcrl)
    if lam <= 0.776:
        return Pne
    r = (Pcrl / Pne) ** 0.4
    return (1 - 0.15 * r) * r * Pne


# ---------------------------------------------------------------------------
# Clasificación geométrica propia de modos (pyCUFSM 0.2.0: su cFSM falla con
# varias opciones). Criterio: desplazamientos en el plano de los NODOS
# PRINCIPALES (esquinas y extremos de labio).
#   - Local: los nodos principales casi no se mueven frente a los subnodos.
#   - Global: los nodos principales se mueven como cuerpo rígido.
#   - Distorsional: los nodos principales se mueven y la sección cambia de forma.
# ---------------------------------------------------------------------------
def _desplaz_plano(shape, N):
    s = np.real(np.asarray(shape)).ravel()[: 4 * N]
    u = s[0:2 * N:2]
    w = s[2 * N:4 * N:2]
    return u, w


def clasificar_modo(nodes, shape, idx_principales):
    """Devuelve (frac_principal, frac_distorsion):
    frac_principal = |desplaz. de nodos principales| / |desplaz. de todos| (RMS);
    frac_distorsion = residuo tras ajustar movimiento rígido a nodos principales / |nodos principales|."""
    N = len(nodes)
    u, w = _desplaz_plano(shape, N)
    rms_all = np.sqrt(np.mean(u ** 2 + w ** 2)) + 1e-300
    P = np.asarray(idx_principales)
    up, wp = u[P], w[P]
    rms_p = np.sqrt(np.mean(up ** 2 + wp ** 2))
    x, z = nodes[P, 0], nodes[P, 1]
    xc, zc = x.mean(), z.mean()
    # movimiento rígido en el plano: (a, b, giro r): u = a - r (z-zc), w = b + r (x-xc)
    A = np.zeros((2 * len(P), 3))
    A[0::2, 0] = 1
    A[0::2, 2] = -(z - zc)
    A[1::2, 1] = 1
    A[1::2, 2] = (x - xc)
    y = np.empty(2 * len(P))
    y[0::2], y[1::2] = up, wp
    sol, *_ = np.linalg.lstsq(A, y, rcond=None)
    res = y - A @ sol
    frac_dist = np.linalg.norm(res) / (np.linalg.norm(y) + 1e-300)
    return rms_p / rms_all, frac_dist


def analisis_modos(h, b, c, t, E, nu, fy, n=60, n_eigs=10, umbral_local=0.35, umbral_rigido=0.25):
    """Firma + clasificación por longitud. Devuelve dict con L, lf1 (primer modo),
    lfD (menor factor de carga entre modos clasificados distorsionales), lfL, lfG."""
    nodes = nodos_c_recto(h, b, c, t)
    N = len(nodes)
    # índices de nodos principales en nodos_c_recto: extremos de tramos
    subs = [2, 4, 8, 4, 2]
    idx = [0] + list(np.cumsum(subs))
    L = longitudes(h, b, n)
    sig, curve, shapes, ns, L = strip_new(
        props={"acero": {"E": E, "nu": nu}},
        nodes=nodes,
        elements=[{"nodes": "all", "t": t, "mat": "acero"}],
        lengths=L,
        yield_force={"force": "P", "direction": "+", "f_y": fy, "restrain": False, "offset": [0, 0]},
        analysis_config={"B_C": "S-S", "n_eigs": n_eigs},
    )
    L = np.asarray(L)
    out = {"L": L, "lf1": np.asarray(sig), "lfD": np.full(len(L), np.inf),
           "lfL": np.full(len(L), np.inf), "lfG": np.full(len(L), np.inf)}
    for i in range(len(L)):
        lfs = np.atleast_1d(np.asarray(curve[i], dtype=float))
        sh = np.asarray(shapes[i])  # (modos, gdl)
        for j in range(min(len(lfs), sh.shape[0])):
            fp, fd = clasificar_modo(nodes, sh[j], idx)
            if fp < umbral_local:
                k = "lfL"
            elif fd < umbral_rigido:
                k = "lfG"
            else:
                k = "lfD"
            if lfs[j] > 0 and lfs[j] < out[k][i]:
                out[k][i] = lfs[j]
    return out


def props_pared_delgada(nodes, t):
    """Propiedades de sección abierta de pared delgada (polilínea de línea media, espesor t):
    A, centroide, Ixx, Iyy, Ixy, centro de corte (xs, ys), Cw, J. Método sectorial clásico
    (Vlasov / Timoshenko & Gere); implementación propia e independiente de pyCUFSM."""
    p = np.asarray(nodes, float)[:, :2]
    d = np.diff(p, axis=0)
    l = np.hypot(d[:, 0], d[:, 1])
    m = 0.5 * (p[1:] + p[:-1])
    A = np.sum(l * t)
    xc, yc = np.sum(l * t * m[:, 0]) / A, np.sum(l * t * m[:, 1]) / A
    X, Y = p[:, 0] - xc, p[:, 1] - yc

    def seg_int(f0, f1, g0, g1, L):  # ∫ f g ds para f, g lineales
        return L * (2 * f0 * g0 + f0 * g1 + f1 * g0 + 2 * f1 * g1) / 6

    Ixx = sum(seg_int(Y[i], Y[i + 1], Y[i], Y[i + 1], l[i]) for i in range(len(l))) * t
    Iyy = sum(seg_int(X[i], X[i + 1], X[i], X[i + 1], l[i]) for i in range(len(l))) * t
    Ixy = sum(seg_int(X[i], X[i + 1], Y[i], Y[i + 1], l[i]) for i in range(len(l))) * t
    # coordenada sectorial respecto del centroide, polo en el centroide
    w = np.zeros(len(p))
    for i in range(len(l)):
        w[i + 1] = w[i] + (X[i] * Y[i + 1] - X[i + 1] * Y[i])
    Iwx = sum(seg_int(w[i], w[i + 1], X[i], X[i + 1], l[i]) for i in range(len(l))) * t
    Iwy = sum(seg_int(w[i], w[i + 1], Y[i], Y[i + 1], l[i]) for i in range(len(l))) * t
    det = Ixx * Iyy - Ixy ** 2
    xs = (Iyy * Iwy - Ixy * Iwx) / det
    ys = -(Ixx * Iwx - Ixy * Iwy) / det
    # sectorial respecto del centro de corte y normalizada
    ws = w - ys * X + xs * Y
    w0 = sum(l[i] * (ws[i] + ws[i + 1]) / 2 for i in range(len(l))) * t / A
    wn = ws - w0
    Cw = sum(seg_int(wn[i], wn[i + 1], wn[i], wn[i + 1], l[i]) for i in range(len(l))) * t
    J = np.sum(l) * t ** 3 / 3
    return {"A": A, "xc": xc, "yc": yc, "Ixx": Ixx, "Iyy": Iyy, "Ixy": Ixy,
            "xs": xs, "ys": ys, "Cw": Cw, "J": J}


def euler_compresion(pr, E, nu, L):
    """Menor carga de pandeo global (flexión o flexo-torsión) para apoyos simples, media onda L.
    xs, ys = centro de corte relativo al centroide; ejes principales si Ixy = 0."""
    G = E / (2 * (1 + nu))
    Pex = np.pi ** 2 * E * pr["Ixx"] / L ** 2
    Pey = np.pi ** 2 * E * pr["Iyy"] / L ** 2
    xo, yo = pr["xs"], pr["ys"]
    r02 = (pr["Ixx"] + pr["Iyy"]) / pr["A"] + xo ** 2 + yo ** 2
    Pz = (G * pr["J"] + np.pi ** 2 * E * pr["Cw"] / L ** 2) / r02
    # Timoshenko & Gere: r02 (P-Pex)(P-Pey)(P-Pz) - P^2 yo^2 (P-Pex) - P^2 xo^2 (P-Pey) = 0
    # (Pex: flexión alrededor del eje x, Ixx; Pey: alrededor del eje y, Iyy)
    pol = r02 * np.polymul(np.polymul([1, -Pex], [1, -Pey]), [1, -Pz])
    pol = np.polysub(pol, yo ** 2 * np.polymul([1, 0, 0], [1, -Pex]))
    pol = np.polysub(pol, xo ** 2 * np.polymul([1, 0, 0], [1, -Pey]))
    r = np.roots(pol)
    return float(min(x.real for x in r if abs(x.imag) < 1e-9 * abs(x) + 1e-12 and x.real > 0))


def nodos_principales(nodes, tol_grados=1.0):
    """Índices de nodos principales de una polilínea con esquinas redondeadas:
    los dos extremos y el nodo central de cada grupo de nodos de esquina (donde cambia la dirección)."""
    p = np.asarray(nodes, float)[:, :2]
    d = np.diff(p, axis=0)
    ang = np.degrees(np.arctan2(d[:, 1], d[:, 0]))
    giro = np.abs((np.diff(ang) + 180) % 360 - 180)  # giro en los nodos interiores 1..N-2
    en_esquina = np.where(giro > tol_grados)[0] + 1
    grupos, actual = [], []
    for i in en_esquina:
        if actual and i != actual[-1] + 1:
            grupos.append(actual)
            actual = []
        actual.append(i)
    if actual:
        grupos.append(actual)
    return [0] + [g[len(g) // 2] for g in grupos] + [len(p) - 1]


def tipo_modo(nodes, shape, idx, umbral_local=0.35, umbral_rigido=0.25):
    fp, fd = clasificar_modo(nodes, shape, idx)
    if fp < umbral_local:
        return "L", fp, fd
    if fd < umbral_rigido:
        return "G", fp, fd
    return "D", fp, fd


def nodos_g(h, b, c, t, R, d_ala_grados=0.0, d_labio_grados=0.0):
    """C/G con labios, esquinas redondeadas (radio interior R) y desvíos angulares simétricos:
    d_ala_grados > 0 abre las dos alas respecto del alma (ángulo interior 90° + d);
    d_labio_grados > 0 abre además los labios respecto de su ala.
    Dimensiones exteriores; línea media: alma h-t, ala b-t, labio c-t/2 (como pyCUFSM.c_section)."""
    from pycufsm.pre.geometry import mesh_nodes
    hw, bf, dl = h - t, b - t, c - t / 2
    a, be = np.radians(d_ala_grados), np.radians(d_labio_grados)

    def rot(phi, v):
        return np.array([np.cos(phi) * v[0] - np.sin(phi) * v[1], np.sin(phi) * v[0] + np.cos(phi) * v[1]])

    f_inf = bf * rot(-a, (1.0, 0.0))
    lab_inf = f_inf + dl * rot(-a - be, (0.0, 1.0))
    espejo = lambda p: np.array([p[0], hw - p[1]])  # noqa: E731
    coords = [lab_inf, f_inf, np.array([0.0, 0.0]), np.array([0.0, hw]), espejo(f_inf), espejo(lab_inf)]
    return np.asarray(mesh_nodes(centerline_coords=np.array(coords), corner_radius=R + t / 2,
                                 mesh_corner_deg=22.5, mesh_side_len=min(h, b) / 8))


def parche_modos_multiples_m():
    """pyCUFSM 0.2.0: con varios términos longitudinales m (p. ej. extremos C-C), `strip` reserva
    los modos con tamaño 4*N y falla al copiar vectores de tamaño 4*N*M. Se reescribe SOLO esa
    reserva de memoria (mismo cálculo) usando el tamaño real de cada vector."""
    import inspect
    import textwrap
    from pycufsm import fsm as _fsm
    src = textwrap.dedent(inspect.getsource(_fsm.strip))
    viejo = "uniform_shapes = np.full((len(lengths), max_n_modes, 4 * len(nodes)), 0.0)"
    nuevo = "uniform_shapes = np.full((len(lengths), max_n_modes, max(s.shape[0] for s in shapes)), 0.0)"
    assert viejo in src
    src = src.replace(viejo, nuevo).replace("uniform_shapes[i, :max_n_modes, :] = shapes[i].T",
                                            "uniform_shapes[i, :max_n_modes, :shapes[i].shape[0]] = shapes[i].T")
    ns = {}
    exec(compile(src, _fsm.__file__, "exec"), _fsm.__dict__, ns)
    _fsm.strip = ns["strip"]


def dsm_dist_viga(Mcrd, My):
    """AISI S100 / DSM, resistencia nominal distorsional en flexión (verificada en v06 con los
    ejemplos 8.1-1 y 8.2-1 de la DSM Design Guide)."""
    lam = np.sqrt(My / Mcrd)
    if lam <= 0.673:
        return My
    r = (Mcrd / My) ** 0.5
    return (1 - 0.22 * r) * r * My


def parche_resortes():
    """pyCUFSM 0.2.0: `helpers.inputs_new_to_old` convierte cada resorte a 9 columnas, pero `strip`
    espera 10 ([n.º de resorte, nodo_i, nodo_j, ku, kv, kw, kq, tipo, discreto, y]). Se antepone el
    número de resorte; el resto del cálculo no cambia."""
    import inspect
    import textwrap
    from pycufsm import fsm as _fsm
    from pycufsm import helpers as _h
    src = textwrap.dedent(inspect.getsource(_h.inputs_new_to_old))
    viejo = '    for spring in springs:\n        springs_old.append(\n            [\n                spring["node"],'
    nuevo = '    for i_s, spring in enumerate(springs):\n        springs_old.append(\n            [\n                i_s,\n                spring["node"],'
    assert viejo in src
    src = src.replace(viejo, nuevo)
    ns = {}
    exec(compile(src, _h.__file__, "exec"), _h.__dict__, ns)
    _h.inputs_new_to_old = ns["inputs_new_to_old"]
    if hasattr(_fsm, "inputs_new_to_old"):
        _fsm.inputs_new_to_old = ns["inputs_new_to_old"]
