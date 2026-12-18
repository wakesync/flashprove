# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# make -j builds the GPU prover, build/prove. SKIP="file ..." leaves sources out.
# TESTING=1 opens the test options for real keys. Give it a BUILD folder of its own, and never serve with it.
# CHECKED=1 puts the host's code under the compiler's checks of memory and arithmetic, for build/dry in a BUILD folder of its own.
# The supported host compiler is g++ 13.
CUDA ?= /usr/local/cuda
CUTLASS ?= $(HOME)/cutlass
BUILD ?= build

ifeq ($(origin TESTING),environment)
$(error Give TESTING on make's line)
endif
ifeq ($(if $(TESTING)$(CHECKED),$(abspath $(BUILD))),$(abspath build))
$(error Give TESTING or CHECKED a BUILD folder of its own)
endif
ifneq ($(filter-out 13.4 13.5 13.6 13.7 13.8 13.9,$(shell nvcc --version 2> /dev/null | sed -n 's/.*release \([0-9.]*\),.*/\1/p'))$(filter-out 13,$(shell $(CXX) -dumpversion)),)
$(error This needs CUDA 13.4 or a newer 13, and g++ 13)
endif
ifneq ($(filter environment,$(origin FLAGS) $(origin SKIP) $(origin CXX) $(origin CHECKED)),)
$(error Give FLAGS, SKIP, CXX and CHECKED on make's line)
endif
unexport CPATH C_INCLUDE_PATH CPLUS_INCLUDE_PATH LIBRARY_PATH COMPILER_PATH GCC_EXEC_PREFIX NVCC_PREPEND_FLAGS NVCC_APPEND_FLAGS NVCC_CCBIN

override SOURCES := $(filter-out $(SKIP),$(wildcard prover/*.cu prover/*.cpp prover/*/*.cu prover/*/*.cpp functions/*/*.cu))
# Folders that a tree may lack. The names keep their other uses.
override PARTS := $(if $(wildcard prover/long),-DLONG=LONG) $(if $(wildcard prover/chain),-DCHAIN=CHAIN)
# These also serve the lines that work modulo the drawn prime (prover/field.h).
override TWICE := arrays.cu bundle.cu folds.cpp inner.cu outer.cu rounds.cu sum.cu sumcheck.cu
# And these a third field.
override THRICE := $(if $(wildcard prover/chain),arrays.cu bundle.cu rounds.cu sum.cu)
# And these more kinds of layers (functions/exact/numbers.cuh).
override HYBRID := $(if $(wildcard functions/hybrid),$(filter-out %/norm.cu %/levels.cu,$(filter functions/exact/%,$(SOURCES))))
override OBJECTS := $(SOURCES:%=$(BUILD)/%.o) $(HYBRID:%=$(BUILD)/hybrid/%.o) $(TWICE:%=$(BUILD)/modq/%.o) $(THRICE:%=$(BUILD)/modg/%.o)

override HOST := -march=x86-64-v3 -fno-strict-aliasing -fno-ipa-modref -fno-unswitch-loops $(if $(CHECKED),-g -fsanitize=address -fsanitize=undefined -fno-sanitize=null -fno-sanitize=pointer-overflow -fno-sanitize-recover=all)
override COMMON := -std=c++20 -O3 -DNDEBUG -Iprover -MMD -MP $(PARTS)
override NVCC := nvcc -gencode arch=compute_90a,code=sm_90a

# prover/secrets.cpp lists all that is allocated, to wipe it.
override LINK := -lcublasLt -lcupti -L$(CUDA)/lib64/stubs -lcuda -Xlinker -rpath=$(CUDA)/lib64 \
	  $(patsubst %,-Xlinker --wrap=cuda%,Malloc MallocManaged Free MallocHost HostAlloc FreeHost)

$(BUILD)/prove: $(OBJECTS)
	$(NVCC) -o $@ $^ $(LINK)

# The prover without cards, for run/long/fit.py.
$(BUILD)/dry: $(OBJECTS) run/long/no_card.cpp
	$(CXX) -std=c++20 $(HOST) -I$(CUDA)/include -o $@ $^ $(patsubst %,-Xlinker --wrap=cuda%,Malloc MallocManaged Free MallocHost HostAlloc FreeHost) \
	  $$(nm -uj $(OBJECTS) | sed s/^__real_// | sort -u | grep -E '^_*cu(da|blas|pti|[A-Z])' | \
	  while read name; do grep -q " $$name(" run/long/no_card.cpp || echo -Wl,--defsym=$$name=nothing; done)

# The writer (writer/README.md) adds its own files.
override WRITER := $(patsubst %,$(BUILD)/%.o,$(wildcard writer/*.cu))
$(BUILD)/write: $(OBJECTS) $(WRITER)
	$(NVCC) -o $@ $^ $(LINK)

# These tests call none of the runtime that they lack.
$(BUILD)/exact_product: $(patsubst %,$(BUILD)/%product.cu.o,tests/exact_ functions/exact/ functions/shared/odd_)
$(BUILD)/hybrid_product: $(patsubst %,$(BUILD)/%product.cu.o,hybrid/tests/exact_ hybrid/functions/exact/ functions/shared/odd_)
$(BUILD)/exact_product $(BUILD)/hybrid_product:
	$(NVCC) -o $@ $^ -Xlinker --unresolved-symbols=ignore-in-object-files -Xcompiler -no-pie

override compile.cpp = $(CXX) $(COMMON) $(if $(filter 1,$(TESTING)),-DTESTING) $(HOST) -Wall -I$(CUDA)/include
override compile.cu = $(NVCC) $(COMMON) -lineinfo -diag-suppress 20012 --expt-relaxed-constexpr --extended-lambda $(HOST:%=-Xcompiler %) \
	  -I$(CUTLASS)/include -I$(CUTLASS)/tools/util/include $(FLAGS)

$(BUILD)/prover/main.cpp.o: VERSION
$(BUILD)/prover/main.cpp.o: override COMMON += -DVERSION='"$(file <VERSION)"'

$(BUILD)/%.o: %
	@mkdir -p $(@D)
	$(compile$(suffix $<)) -c $< -o $@

$(BUILD)/hybrid/% $(BUILD)/functions/hybrid/% $(BUILD)/writer/hybrid.%: override COMMON += -DHYBRID -Dexact=hybrid

$(BUILD)/hybrid/%.o: %
	@mkdir -p $(@D)
	$(compile.cu) -c $< -o $@

$(BUILD)/modq/%.o: prover/%
	@mkdir -p $(@D)
	$(compile$(suffix $<)) -DMOD_Q -c $< -o $@

$(BUILD)/modg/%.o: prover/%
	@mkdir -p $(@D)
	$(compile$(suffix $<)) -DMOD_G -c $< -o $@

-include $(OBJECTS:.o=.d) $(WRITER:.o=.d) $(BUILD)/tests/exact_product.cu.d $(BUILD)/hybrid/tests/exact_product.cu.d
