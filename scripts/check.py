"""Сборка одного билета или всей библиотеки и аудит зависимостей через Lean."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "Geometry"


def run(*cmd):
    print("+", *cmd, flush=True)
    t = monotonic()
    p = subprocess.run(cmd, cwd=ROOT)
    if p.returncode:
        sys.exit(p.returncode)
    print(f"Готово за {monotonic() - t:.1f} с", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tickets", nargs="*", type=int, choices=None,
                        help="номера от 1 до 36, без номеров проверяется весь проект")
    parser.add_argument("--quick", action="store_true", help="только сборка для промежуточного шага")
    opt = parser.parse_args()
    files = sorted(LIB.glob("Ticket*.lean")) + sorted(LIB.glob("Ticket*/**/*.lean"))
    groups = {}
    for path in files:
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        m = re.fullmatch(r"Geometry\.Ticket(\d{2})(?:\.[A-Za-z0-9_]+)*", module)
        if not m:
            parser.error(f"Проверьте имя модуля {module}")
        groups.setdefault(int(m[1]), []).append(module)
    selected = list(dict.fromkeys(opt.tickets)) or sorted(groups)
    for n in selected:
        if not 1 <= n <= 36 or n not in groups:
            parser.error(f"Билет {n} ещё не добавлен в Geometry")
    modules = [m for n in selected for m in groups[n]]
    if not modules:
        parser.error("В Geometry нет модулей билетов")
    targets = modules if opt.tickets else ["Geometry"]
    run("lake", "build", *targets)
    if opt.quick:
        return
    imports = "".join(f"import {m}\n" for m in targets)
    audit = Path(__file__).with_name("audit.lean.in").read_text(encoding="utf-8")
    expected = ", ".join(f"`{m}" for m in modules)
    with tempfile.TemporaryDirectory(prefix="geometry-audit-") as directory:
        test = Path(directory) / "Audit.lean"
        test.write_text(imports + "import Lean.Util.CollectAxioms\n" +
                        audit.replace("EXPECTED_MODULES", expected), encoding="utf-8")
        run("lake", "env", "lean", str(test))


if __name__ == "__main__":
    main()
