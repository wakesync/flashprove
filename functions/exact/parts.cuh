// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Parts: the residues of a site's numbers. The prover holds none, but reads the codes in their place.
#pragma once
#include <optional>

#include "codes.cuh"

namespace exact {

struct Part {
  enum Which { PSI, DISTANCE, D, B, B1, B2, E, E1, E2, EDGE, LINE, SIZE, RATE, MANTISSA, VALUE, HIGHEST, MASKED, SUM, IF_HYBRID(F2 = SUM + 2) } which;
  AnyCodes codes;

  static Which named(std::string_view name);
  // The view's offset isn't applied.
  static std::optional<Part> of(Card &c, const View &v);
};

// The parts from E to MASKED, and F2.
HD Number<2> partOf(Part::Which which, Kind kind, Cell cell) {
  const Numbers x(kind, cell);
  switch (which) {
    case Part::E: return x.E().resized<2>();
    case Part::E1: return x.E1.resized<2>();
    case Part::E2: return numberOf<2>(x.E2, 0);
    case Part::EDGE: return numberOf<2>(x.edge, 0);
    case Part::LINE: return numberOf<2>(x.line, 0);
    case Part::SIZE: return numberOf<2>(x.size, 0);
    case Part::RATE: return numberOf<2>(x.rate, 0);
    case Part::MANTISSA: return numberOf<2>((i64)x.size * x.rate, 0);
    case Part::HIGHEST: return numberOf<2>(IF_HYBRID(kind == WHOLE ? cell.key % 3 == 0 :) cell.key < 8, 0);
    case Part::MASKED: return numberOf<2>(cell.key > EXP_DEAD, 0);
    IF_HYBRID(case Part::F2: return numberOf<2>(1, 8 * cell.key);)
    default: return valueOf(kind, cell);
  }
}

#ifdef MOD_Q
DEVICE Fe residueOf(const Number<2> &x) { return fromSigned(i64((u64)x.m.w[1] << 32 | x.m.w[0])) * twoTo(x.e); }

DEVICE Fe phiOf(const AnyCodes &codes, u32 i) {
  Fe x(0);
#pragma unroll 1
  for (int j = 0; j < codes.size(i); j++) x = reduceShort(wide(x) << 32 | (codes.word(i, j) & (j ? ~0u : PHI)), x.hi >> 32);
  return x * twoTo(10 - 32 * codes.size(i));
}

// Any entry of any part, slowly.
DEVICE Fe residueOf(const Part &part, i64 i) {
  const AnyCodes &codes = part.codes;
  i = codes.source(i);
  auto ofCell = [&](Part::Which which) { return residueOf(partOf(which, codes.site.kind, codes.cell(i))); };
  IF_HYBRID(if (part.which == Part::VALUE && codes.site.kind == SIGMOID) return ofCell(Part::MANTISSA) * ofCell(Part::E);)
  if (part.which >= Part::E && part.which != Part::SUM) return ofCell(part.which);
  const int level = codes.level(i), scale = codes.site.first + 4 * level;
  if (part.which == Part::B) return twoTo(scale);
  if (part.which == Part::B1) return twoTo(scale - 4 * (level & 7));
  if (part.which == Part::B2) return twoTo(4 * (level & 7));
  const int top = codes.word(i, 0), count = codes.size(i);
  if (part.which == Part::D) return fromSigned(top >> 22);
  Fe x = fromSigned(part.which == Part::PSI ? (top & 0x3fffff) - 0x200000 : top);
  for (int j = 1; j < count; j++) x = reduceShort(wide(x) << 32 | codes.word(i, j), x.hi >> 32);
  x = x * twoTo(10 - 32 * count - (part.which == Part::PSI ? 0 : scale));
  if (part.which != Part::SUM) return codes.span ? x * codes.factor(i) : x;
  return x + ofCell(Part::EDGE) * ofCell(Part::E) * twoTo(edgeUnitOf(codes.site.kind)) + ofCell(Part::LINE) * twoTo(lineUnitOf(codes.site.kind));
}
#endif

}  // namespace exact
