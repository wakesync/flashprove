"""Independent oracle for experiment 20261202-263-sink-denominator.

Standard library decimal only. Does not import candidate.py; builds its own legal-key list
from the raw mask bits, appends one extra slot (logit = sink, value = 0) and evaluates the
direct weighted mean sum exp(L/256) * (V/4096) / sum exp(L/256) without a maximum shift.
"""
from decimal import Decimal, localcontext


def oracle_row(logits, mask, values, dv, sink, digits):
    with localcontext() as ctx:
        ctx.prec = digits
        ctx.Emin = -999999
        ctx.Emax = 999999
        slots = []
        for j in range(len(logits)):
            if mask[j]:
                slots.append((logits[j], values[j]))
        slots.append((sink, [0] * dv))
        num = [Decimal(0)] * dv
        den = Decimal(0)
        for lg, val in slots:
            e = (Decimal(lg) / Decimal(256)).exp()
            den += e
            for c in range(dv):
                num[c] += e * (Decimal(val[c]) / Decimal(4096))
        return [num[c] / den for c in range(dv)]
