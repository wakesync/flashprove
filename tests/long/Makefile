# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# From the root: make -f tests/long/Makefile build/far_push
include Makefile

# Benches of the chain's rounds.
$(BUILD)/far_push: $(BUILD)/tests/long/far_push.cu.o
	$(NVCC) -o $@ $^
-include $(BUILD)/tests/long/far_push.cu.d

$(BUILD)/far_rounds $(BUILD)/far_climb: $(BUILD)/%: $(BUILD)/tests/long/%.cu.o $(patsubst %,$(BUILD)/%.o,functions/far/rounds.cu prover/json.cpp)
	$(NVCC) -o $@ $^ -L$(CUDA)/lib64/stubs -lcuda
-include $(BUILD)/tests/long/far_push.cu.d $(BUILD)/tests/long/far_rounds.cu.d $(BUILD)/tests/long/far_climb.cu.d
