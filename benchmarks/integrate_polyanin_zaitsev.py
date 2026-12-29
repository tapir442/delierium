"""integrate_ode on the equations of Polyanin-Zaitsev (#216): one forked child
per equation, at most PROCESSES at a time, each with a time and memory limit.
Every returned solution is checked by the residual of the ODE at random points
(tests/test_integration.py), as in tests/test_polyanin_zaitsev.py. Output: one
JSON line per equation.

    python benchmarks/integrate_polyanin_zaitsev.py OUT.jsonl [TIMEOUT] [FIRST:LAST]

Equations already in OUT.jsonl are skipped, so an interrupted run resumes.
"""

import json
import multiprocessing
import os
import resource
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from sympy import ode_order  # noqa: E402

from delierium import integrate_ode  # noqa: E402
from tests.polyanin_zaitsev import equations, x, y  # noqa: E402
from tests.test_by_linear import holds, schwarzian  # noqa: E402
from tests.test_integration import constants, residual  # noqa: E402

# PZ_PROCESSES=1 for a quiet run (#216)
PROCESSES = int(os.environ.get("PZ_PROCESSES", "3"))
MEMORY = 4 << 30


def run(entry, connection):
    os.nice(19)
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    result = {"number": entry.number}
    start = time.time()
    try:
        ode = entry.parsed()
        order = ode_order(ode, y)
        result["order"] = order
        solutions = integrate_ode(ode, y, x)
        root = schwarzian(ode)  # y'**(5/2) on one of the two roots
        checked = []
        for s in solutions:
            try:
                complete = len(constants(s)) == order
                checked.append(complete and (holds(ode, s) if root else residual(ode, s, order)))
            except Exception:  # pylint: disable=broad-exception-caught
                checked.append(False)
        result.update(
            status="verified" if solutions and all(checked) else "unverified",
            solutions=[str(s)[:300] for s in solutions],
        )
    except NotImplementedError as ex:
        result.update(status="unsolved", message=str(ex)[:300])
    except MemoryError:
        result.update(status="memory")
    except Exception as ex:  # pylint: disable=broad-exception-caught
        result.update(status="error", message=f"{type(ex).__name__}: {ex}"[:300])
    result["time"] = round(time.time() - start, 1)
    connection.send(result)


def _finished(number, process, receive, start, timeout):
    """The result of a finished, crashed or timed out child, else None."""
    result = None
    if receive.poll():
        try:
            result = receive.recv()
        except EOFError:
            result = {"number": number, "status": "crash"}
    elif not process.is_alive():
        result = {"number": number, "status": "crash"}
    elif time.time() - start > timeout:
        process.kill()
        result = {"number": number, "status": "timeout"}
    if result is not None:
        process.join()
        result.setdefault("time", round(time.time() - start, 1))
    return result


def main():
    out = Path(sys.argv[1])
    timeout = float(sys.argv[2]) if len(sys.argv) > 2 else 60
    entries = [e for e in equations() if not e.symbolic_order]
    if len(sys.argv) > 3:
        first, last = (int(k) for k in sys.argv[3].split(":"))
        entries = entries[first:last]
    done = set()
    if out.exists():
        done = {json.loads(line)["number"] for line in out.read_text().splitlines()}
    todo = [e for e in entries if e.number not in done]
    context = multiprocessing.get_context("fork")
    running = {}
    with out.open("a") as f:
        while todo or running:
            while todo and len(running) < PROCESSES:
                entry = todo.pop(0)
                receive, send = context.Pipe(duplex=False)
                process = context.Process(target=run, args=(entry, send))
                process.start()
                send.close()
                running[entry.number] = (process, receive, time.time())
            time.sleep(0.05)
            for number, (process, receive, start) in list(running.items()):
                result = _finished(number, process, receive, start, timeout)
                if result is not None:
                    f.write(json.dumps(result) + "\n")
                    f.flush()
                    del running[number]


if __name__ == "__main__":
    main()
