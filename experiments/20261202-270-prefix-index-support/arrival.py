"""Score-free notebook of token arrivals. No selector, mask, cache slots or scores."""
from collections import deque


class Arrivals:
    def __init__(self):
        self.window = deque(maxlen=128)
        self.singles = []
        self.pairs = []
        self.open_pair = []
        self.finished_pools = []
        self.open_pool = []

    def arrive(self, token_position):
        self.window.append(token_position)
        self.singles.append(len(self.singles))
        self.open_pair.append(token_position)
        if len(self.open_pair) == 2:
            self.pairs.append(len(self.pairs))
            self.open_pair = []
        self.open_pool.append(token_position)
        if len(self.open_pool) == 4:
            self.finished_pools.extend(self.open_pool)
            self.open_pool = []

    def glm_positions(self):
        return self.finished_pools + self.open_pool
