"""Shape-formula table checked by visiting the projection rows and stream sites."""
from collections import Counter
import json


def count_site(combine):
    n = Counter()
    for outputs, inputs in [(256, 8192), (8192, 256)] + ([(4, 8192)] if combine else []):
        for _ in range(outputs):
            n['mac'] += inputs
    for _ in range(4):
        n.update(norm=1, gate_product=2048, sigmoid=2048)
        if combine:
            n.update(sigmoid=1, branch_product=2048, residual_add=2048)
    n.update(silu=256)
    return n


def check():
    names = ['mac', 'norm', 'silu', 'sigmoid', 'gate_product', 'branch_product', 'residual_add']
    final = [2*8192*256, 4, 256, 8192, 8192, 0, 0]
    extra = [8192*4, 0, 0, 4, 0, 8192, 8192]
    combine = [x+y for x, y in zip(final, extra)]
    numbers = [combine, final, [2*x for x in combine], [80*x+y for x, y in zip(combine, final)]]
    schedule = [[True], [False], [True]*2, [True, True]*40+[False]]
    table = {}
    for label, sequence, row in zip(['combine', 'final', 'layer', 'total'], schedule, numbers):
        visits = sum((count_site(c) for c in sequence), Counter())
        assert [visits[k] for k in names] == row
        table[label] = dict(zip(names, row))
    return table


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
