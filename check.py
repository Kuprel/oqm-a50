#!/usr/bin/env python3
"""Independent exact simulation of the A50 witnesses, using the Python standard library."""
import ast
from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
N = 23
G = (0, 2, 4, 5, 6, 10, 11)
CASES = [("Five", 44, [11, 11, 9, 6, 7]), ("Six", 43, [10, 10, 6, 7, 5, 5])]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def lean_data(name):
    """Read only the two literal lists from the Lean definition."""
    text = (ROOT / "A50.lean").read_text(encoding="utf8")
    section = text.split("namespace " + name + "\n")[1].split("\nend " + name)[0]
    def literal(identifier):
        block = section.split("def " + identifier + " ", 1)[1].split("\n\n", 1)[0]
        return ast.literal_eval(block.split(":=", 1)[1].strip())
    return literal("plusWires"), literal("rounds")


def read_qasm(path):
    lines = path.read_text(encoding="ascii").splitlines()
    require(lines[:3] == ["OPENQASM 2.0;", 'include "qelib1.inc";', "qreg q[23];"], "QASM header")
    hs, layers = [], []
    for line in lines[3:]:
        if line == f"// Layer {len(layers)+1}":
            layers.append([])
            continue
        if not layers:
            hit = re.fullmatch(r"h q\[([0-9]+)\];", line)
            require(hit, f"unexpected instruction {line}")
            hs.append(int(hit[1]))
        else:
            hit = re.fullmatch(r"cx q\[([0-9]+)\],q\[([0-9]+)\];", line)
            require(hit, f"unexpected instruction {line}")
            layers[-1].append((int(hit[1]), int(hit[2])))
    return hs, layers


def cyclic_dual():
    """The coefficient of degree 11 is one. The twelve equations fix bits 11 to 22 in order."""
    out = set()
    for low in range(1 << 11):
        word = low
        for j in range(12):
            bit = sum((word >> (j+i)) & 1 for i in G[:-1]) % 2
            word |= bit << (j+11)
        out.add(word)
    return out


def span(rows):
    result = {0}
    for row in rows:
        result = result | {v ^ row for v in result}
    return result


def verify(name, budget, widths):
    depth = len(widths)
    qasm = ROOT / "circuits" / f"golay_{budget}cx_d{depth}.qasm"
    hs, layers = read_qasm(qasm)
    require((hs, layers) == lean_data(name), "QASM and Lean differ")
    require(len(hs) == len(set(hs)) == 11, "eleven distinct Hadamards required")
    wires = set(range(N))
    require(set(hs) <= wires, "Hadamard out of range")
    require([len(layer) for layer in layers] == widths and sum(widths) == budget, "wrong cost")
    # Integer amplitudes in units of 2^(-11/2) after the last H.
    psi = {0: 1}
    for q in hs:
        require(all(not (v >> q & 1) for v in psi), "nonzero input to H")
        psi.update({v | (1 << q): a for v, a in psi.items()})
    # Propagate the positive Z stabilizers of wires initialized to zero.
    z = [1 << i for i in sorted(wires - set(hs))]
    ready = [0] * N
    for layer in layers:
        used = [i for pair in layer for i in pair]
        require(set(used) <= wires and len(used) == len(set(used)), "invalid matching")
        for c, t in layer:
            ready[c] = ready[t] = 1 + max(ready[c], ready[t])
            psi = {v ^ (((v >> c) & 1) << t): a for v, a in psi.items()}
            z = [v ^ (((v >> t) & 1) << c) for v in z]
    require(max(ready) == depth, "unexpected dependency depth")
    require(psi == dict.fromkeys(cyclic_dual(), 1), "amplitudes differ from cyclic dual")
    check_rows = [sum(1 << (j+i) for i in G) for j in range(12)]
    require(span(z) == span(check_rows) and len(span(z)) == 4096, "wrong Z stabilizers")
    weights = Counter(bin(v).count("1") for v in psi)
    print(f"{qasm.name} matches A50.{name} on wires 0 through 22.")
    print(f"11 H, {budget} CNOTs, {depth} layers of widths {widths}.")
    print(f"Exactly {len(psi)} equal positive amplitudes on the cyclic dual.")
    print("Weight distribution", dict(sorted(weights.items())))
    print("The propagated Z checks generate all 4096 words of the cyclic code.")


if __name__ == "__main__":
    for case in CASES:
        verify(*case)
