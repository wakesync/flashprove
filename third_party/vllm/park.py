# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: Copyright contributors to the vLLM project

# Adapted from vLLM 0.32.0, device_allocator/cumem.py. Licence: Apache-2.0, see LICENSE.
# Modified by Anthropic PBC, December 2026, under the licence above: replies under way are kept, and weights are copied once.
# For run/beside.py.

import torch
from vllm.device_allocator import cumem
from vllm.distributed import parallel_state


def park(worker):
    """vLLM's sleep, but replies under way are kept, and weights are copied once."""
    torch.cuda.synchronize()
    for at, x in cumem.CuMemAllocator.get_instance().pointer_to_data.items():
        x.cpu_backup_tensor = worker.rooms[key := (at, x.handle[1])]
        if key not in worker.copied:
            cumem.libcudart.cudaMemcpy(x.cpu_backup_tensor.data_ptr(), *key)
        cumem.unmap_and_release(x.handle)
        x.is_asleep = True
    worker.copied |= {
        (x.data_ptr(), -(-x.nbytes() >> 21) << 21)
        for x in (p.untyped_storage() for p in worker.model_runner.get_model().parameters())
        if x.nbytes() >> 25
    }
    torch.cuda.empty_cache()
    parallel_state.suspend_device_comms()
