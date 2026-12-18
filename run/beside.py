# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""vLLM's workers load this just ahead of their GPUs, which they share with a prover that leaves or waits."""

import ctypes
import mmap
import os
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import torch
from vllm.device_allocator import cumem
from vllm.distributed import parallel_state

from third_party.vllm.park import park

used = [
    "nvidia-smi",
    "--query-gpu=memory.used",
    "--format=csv,noheader,nounits",
    *filter(None, [(cards := os.environ.get("CUDA_VISIBLE_DEVICES")) and f"--id={cards}"]),
]
end = time.time() + 120
while max(map(int, subprocess.check_output(used).split())) > 60000 and time.time() < end:
    time.sleep(0.5)


def pinned(size, pool):
    """Host memory in ordinary pages."""
    began, room = time.time(), mmap.mmap(-1, size, flags=mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS)
    room.madvise(mmap.MADV_NOHUGEPAGE), room.madvise(mmap.MADV_DONTDUMP), room.madvise(mmap.MADV_DONTFORK)
    room = torch.frombuffer(room, dtype=torch.uint8)
    [*pool.map(lambda piece: ctypes.memset(piece.data_ptr(), 0, len(piece)), room.split(1 << 26))]
    torch.cuda.check_error(torch.cuda.cudart().cudaHostRegister(room.data_ptr(), size, 0))
    if time.time() - began > 15 + size / 1e9:
        raise RuntimeError("the host finds memory for vLLM's sleep too slowly")
    return room


def near():
    card = torch.cuda.get_device_properties()
    cpus = Path(
        f"/sys/bus/pci/devices/{card.pci_domain_id:04x}:{card.pci_bus_id:02x}:{card.pci_device_id:02x}.0/local_cpus"
    ).read_text()
    if own := {cpu for cpu in os.sched_getaffinity(0) if int(cpus.replace(",", ""), 16) >> cpu & 1}:
        os.sched_setaffinity(0, own)


def in_use():
    torch.cuda.synchronize()
    free, total = torch.cuda.mem_get_info()
    return round((total - free) / 1e9, 2)


class Beside:
    rooms, copied = {}, set()

    def pin(self):
        with ThreadPoolExecutor(8, initializer=near) as pool:
            for key in {
                (at, x.handle[1]) for at, x in cumem.CuMemAllocator.get_instance().pointer_to_data.items()
            } - self.rooms.keys():
                self.rooms[key] = pinned(key[1], pool)

    def park(self):
        park(self)
        return in_use()

    def unpark(self):
        self.sleep_mode_backend.resume()
        parallel_state.resume_device_comms()
        return in_use()

    def unpin(self):
        """Ahead of the exit."""
        for room in self.rooms.values():
            torch.cuda.cudart().cudaHostUnregister(room.data_ptr())

    def spare_memory(self):
        """Torch's cache would fill the card while the batch grows."""
        free, total = torch.cuda.mem_get_info()
        torch.cuda.set_per_process_memory_fraction(min((torch.cuda.memory_reserved() + free - 2.5e9) / total, 1.0))
