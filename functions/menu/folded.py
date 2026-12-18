# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The causal triangle of S spans, folded into S rows of S / 2 + 1 tiles, so that every token has the same tiles. See FUNCTION.md."""

import numpy as np

from plan.function import axes


def tiles(spans):
    """On (row, fold): the span of the queries, that of the keys, and whether the tile is spare. Row a keeps its
    distances up to S / 2. A row in the first half then holds what row S - 1 - a has past that, and a spare tile of later keys.
    """
    half, (row, fold) = spans // 2, np.indices((spans, spans // 2 + 1))
    own, spare, other = fold <= row, (row < half) & (fold == half), row // 2 * 4 + row % 2
    return (
        np.select([own, spare], [row, other], spans - 1 - row),
        np.select([own, spare], [row - fold, other + 1], half - 1 - fold),
        spare,
    )


class Folded:
    """It serves as functions/super's Triangle."""

    def __init__(self, F, span, pos, keyspan, key, layout=None):
        assert span.size % 2 == 0
        queries, keys, spare = tiles(span.size)
        name = "row" if span.size < 256 else "tile_row"  # Schedules call a table's 256 rows so.
        self.tile = self.row, self.fold = axes(**{name: span.size}, fold=span.size // 2 + 1)
        self.tiles, self.rows = F.map(self.tile, (span, keyspan), queries * span.size + keys), F.map(
            self.tile, span, queries
        )
        diagonal = F.public(self.tile, 1 * (queries == keys)) * F.public((pos, key), np.triu(np.ones((32, 32), int), 1))
        self.later = diagonal + F.public(self.tile, 1 * spare)
        if layout:
            self.later += layout.once(
                (self.tiles * layout.unseen(keyspan)).sum(span, keyspan), (*layout.spans[:2], self.tile)
            )
