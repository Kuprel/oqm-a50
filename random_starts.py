"""Produce 18-label starting sets for wander from the 43-gate schedules."""
from pathlib import Path
from random import Random
import re

ROOT = Path(__file__).resolve().parent
definition = (ROOT / 'Bound' / 'Labels.lean').read_text().split('def column ', 1)[1]
columns = list(map(int, re.search(r'\[([\d,\s]+)\]', definition)[1].split(',')))
assert len(columns) == 23
rng = Random(1280104)

for line in (ROOT / 'circuits' / 'starts43.txt').read_text().splitlines():
    values = list(map(int, line.split()))
    assert len(values) == 11 + 2 * 43
    gates = list(zip(values[11::2], values[12::2]))
    current = columns.copy()
    labels = set(columns)
    for control, target in reversed(gates):
        current[target] ^= current[control]
        if current[target]:
            labels.add(current[target])
    assert {i for i, v in enumerate(current) if v} == set(values[:11])
    extra = sorted(labels - set(columns))
    assert len(extra) == 19
    rng.shuffle(extra)
    print(*extra[:-1])
