# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The supported compiler is g++ 13.
CXXFLAGS = -std=c++20 -O2 -g -march=x86-64-v3 -mpclmul -fno-strict-aliasing -fno-ipa-modref -fopenmp -Wall -Wno-sign-compare
CPPFLAGS = $(if $(wildcard ../prover/long),-DLONG=LONG) $(if $(wildcard chain),-DCHAIN=CHAIN)
OBJECTS = $(patsubst %.cpp,%.o,$(wildcard *.cpp chain/*.cpp))

prove: $(OBJECTS)
	$(CXX) $(CXXFLAGS) -o $@ $^

# The same under the compiler's checks of memory and arithmetic: make CHECKED=FILE FILE
$(CHECKED): $(OBJECTS:.o=.cpp)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -DVERSION='""' -o $@ $^

$(OBJECTS): $(wildcard *.h chain/*.h ../third_party/*/*.h)
main.o: ../VERSION
main.o: CXXFLAGS += -DVERSION='"$(file <../VERSION)"'
