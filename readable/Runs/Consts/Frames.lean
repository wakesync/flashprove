-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.Lineup
/- The frames of the published sets in bf16, and their line-ups. -/
open KL KL.Bf16 KL.Ends
def Floats.turning : List ℕ := [1, 500000, 0, 128, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 1, 0, 0, 0, 0, 0, 0]
def Floats.three : List ℕ := Floats.turning ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 1, 0, 0, 0, 0, 0, 0] ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 1, 0, 1, 1, 1, 8192, 1]
def Floats.alone : Frame := { layers := 51, width := 6144, heads := 48, sources := 16, neurons := 9216, experts := 152, turns := 8192, fixes := Floats.three, strict := (true, true, true) }
def Floats.frame : Frame := { Floats.alone with bound := true, fixes := Floats.turning, far := [3, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47], warm := [1, 1] }
def Blend.frame : Frame := { Floats.alone with layers := 48, width := 5120, sources := 8, neurons := 8192, experts := 128 }
def Blend.sizes : Mix.Sizes := ⟨512, 22, 1024, 2688, 5376, 128, 8⟩
/-- n is the number of slots in a turn of the head. -/
def Floats.short (n : ℕ) : Lineup := .exact Floats.frame 64 16 n
def Floats.single (n : ℕ) : Lineup := .exact Floats.alone 64 16 n
def Floats.long (n : ℕ) (K : Far.Setting) : Lineup := .far Floats.frame 64 16 n K
def Blend.lineup (n : ℕ) : Lineup := .hybrid Blend.frame Blend.sizes 64 16 n
def Floats.terms (length : ℕ) (prompted : Option ℕ := none) : Terms :=
  ⟨{ question := 23, marked := true, strict := true, anchored := true, prompted }, 262144, (length + 31) / 32 * 32, if length % 32 = 0 then 0 else length⟩
def Blend.terms (length : ℕ) : Terms := { Floats.terms length with question := 28, start := some 262143 }
/-- Line-up, terms, slots and spans of the keys. -/
def Floats.keys : List (Lineup × Terms × ℕ × ℕ) := let four := [(7, 1024, 104), (6, 2048, 48), (4, 4096, 16)]
  (four ++ [(8, 8191, 8)]).map (fun (n, l, s) => (short n, terms l, s, 1)) ++ (four ++ [(8, 8192, 8)]).map (fun (n, l, s) => (single n, terms l, s, 1)) ++
  [(7, 1024, 104, 32), (7, 2304, 40, 72), (4, 4096, 16, 128), (8, 8191, 8, 256)].map (fun (n, l, s, k) => (short n, terms l, s * k, k)) ++
  [(7, 1024, 96), (6, 2048, 48), (4, 4096, 16)].map (fun (n, l, s) => (short n, terms l (some 96), s, 0)) ++
  [(256, 16384, 8), (256, 32768, 4), (512, 65536, 2), (512, 131072, 1)].flatMap fun (g, l, s) => [(long 4096 { g, offset := 20480 }, terms l, s, 1), (long 4096 ⟨256, true, 47616, 16896, 2304⟩, terms l, s, 1)]
def Blend.keys : List (Lineup × Terms × ℕ × ℕ) := [(7, 1024, 104), (6, 2048, 48), (4, 4096, 16), (8, 8192, 8)].map fun (n, l, s) => (lineup n, terms l, s, 1)
