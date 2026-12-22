#!/usr/bin/env python3
"""
Genera y verifica la huella de enunciados (#check) de todos los teoremas de lean/teoremas.txt.

Cierra el sabotaje B de review/claude_review.md §8: si se altera el tipo/enunciado de un
teorema citado (por ejemplo, añadiendo una hipótesis `(hFalso : False)`), `--check` falla
con código 1 mostrando el diff unificado exacto.

Uso (desde problems/philosophy-surprise-exam/ o cualquier directorio):
    python3 -I scripts/generar_enunciados.py --write
    python3 -I scripts/generar_enunciados.py --check
"""

from __future__ import annotations

import argparse
import difflib
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
TEOREMAS_FILE = LEAN_DIR / "teoremas.txt"
ENUNCIADOS_FILE = LEAN_DIR / "enunciados.txt"

HEADER_RE = re.compile(r"^@?(SurpriseExam\.[A-Za-z0-9_'.]+)\s*:\s*(.*)$")


def load_theorems() -> list[str]:
    lines = [ln.strip() for ln in TEOREMAS_FILE.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if len(lines) != len(set(lines)):
        raise AssertionError("Duplicados en lean/teoremas.txt")
    return lines


def run_check(theorems: list[str]) -> list[str]:
    script = "import SurpriseExam\n" + "".join(f"#check @{t}\n" for t in theorems)
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=script,
        text=True,
        capture_output=True,
        cwd=LEAN_DIR,
        env=env,
        check=False,
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        sys.stderr.write(proc.stdout)
        raise RuntimeError(f"lake env lean --stdin falló con rc={proc.returncode}")

    parsed: list[tuple[str, str]] = []
    cur_name: str | None = None
    cur_parts: list[str] = []

    for raw in proc.stdout.splitlines():
        m = HEADER_RE.match(raw)
        if m:
            if cur_name is not None:
                parsed.append((cur_name, " ".join(" ".join(cur_parts).split())))
            cur_name = m.group(1)
            cur_parts = [m.group(2)]
        elif cur_name is not None and raw.strip():
            cur_parts.append(raw.strip())
    if cur_name is not None:
        parsed.append((cur_name, " ".join(" ".join(cur_parts).split())))

    names = [n for n, _ in parsed]
    if len(parsed) != len(theorems) or names != theorems:
        missing = [t for t in theorems if t not in set(names)]
        extra = [n for n in names if n not in set(theorems)]
        raise AssertionError(
            f"Salida #check no coincide con teoremas.txt: "
            f"obtenidos={len(parsed)}, esperados={len(theorems)}, faltan={missing}, sobran={extra}"
        )

    return [f"{n} : {ty}" for n, ty in parsed]


def main() -> int:
    parser = argparse.ArgumentParser(description="Huella de enunciados (#check) de Lean 4.")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true", help="Escribe lean/enunciados.txt.")
    group.add_argument("--check", action="store_true", help="Compara contra lean/enunciados.txt.")
    args = parser.parse_args()

    theorems = load_theorems()
    live = run_check(theorems)

    if args.write:
        ENUNCIADOS_FILE.write_text("\n".join(live) + "\n", encoding="utf-8")
        print(f"OK: escritos {len(live)} enunciados (#check) en {ENUNCIADOS_FILE.relative_to(ROOT)}.")
        return 0

    if not ENUNCIADOS_FILE.exists():
        print(f"ERROR: falta {ENUNCIADOS_FILE.relative_to(ROOT)}; ejecute con --write.", file=sys.stderr)
        return 1

    expected = [ln for ln in ENUNCIADOS_FILE.read_text(encoding="utf-8").splitlines() if ln]
    if live != expected:
        diff = difflib.unified_diff(
            expected,
            live,
            fromfile="lean/enunciados.txt (guardado)",
            tofile="#check en vivo",
            lineterm="",
        )
        print("ERROR: los enunciados Lean (#check) difieren de lean/enunciados.txt:", file=sys.stderr)
        for line in diff:
            print(line, file=sys.stderr)
        return 1

    print(f"OK: {len(live)}/{len(theorems)} enunciados (#check) coinciden exactamente con lean/enunciados.txt.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
