-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridF.lean: Super's blocks at any size that a class has room for (functions/menu/hybrid.py). After Super*. -/
import KL.SuperF
import KL.SuperMambaF
namespace KL.Super.Hybrid
open Finset
open Nemotron (Layer near line)
/-- The last live entry of each axis with a room, and the epsilon of a group's norm. -/
class Shape where
  (d group head query keyHead pick expert neuron shared : ℕ) (least : ℤ)
  fits : d ≤ 8191 ∧ group ≤ 15 ∧ head ≤ 15 ∧ query ≤ 15 ∧ keyHead ≤ 31 ∧ pick ≤ 31 ∧ expert ≤ 63 ∧ neuron ≤ 16383 ∧ shared ≤ 16383 ∧ 2 ^ 20 ≤ least ∧ least ≤ 2 ^ 40
/-- The last of the latent row's features. -/
class Bytes where
  top : ℕ
@[simps name] def piece [Bytes] : Var := ⟨Bytes.top, 37⟩
variable [Shape]
@[simps name] def d : Var := ⟨Shape.d, 6⟩
@[simps name] def group : Var := ⟨Shape.group, 8⟩
@[simps name] def head : Var := ⟨Shape.head, 9⟩
@[simps name] def query : Var := ⟨Shape.query, 17⟩
@[simps name] def keyHead : Var := ⟨Shape.keyHead, 16⟩
@[simps name] def pick : Var := ⟨Shape.pick, 23⟩
@[simps name] def expert : Var := ⟨Shape.expert, 22⟩
@[simps name] def neuron : Var := ⟨Shape.neuron, 24⟩
@[simps name] def shared : Var := ⟨Shape.shared, 25⟩
abbrev width : ℕ := d.top + 1
def across (C : Cut) : Cut := { C with width := width }
def add (C : Cut) (w : Layer) (key : String) (old : Row) (update : ℕ → ℤ) : Row :=
  (across C).row streamBox (2 ^ C.point * ∑ k ∈ range 8, w (key ++ "_least") [k]) fun c => w (key ++ "_keep") [0] * (old.step * old.x c) + update c
def onStream (r : Row) (w : List ℕ → ℤ) (l : List ℕ) : ℤ := coded 3 width (r.feature streamCode) w l

namespace Attention
open Super.Attention (falling)
variable (w : Layer) (r : ℕ → Row)
def query (t g h c : ℕ) : ℤ := clamp 9 11 (onStream (r t) (w "q") [h, g, c])
def key (t g c : ℕ) : ℤ := clamp 18 12 (line width (r t).x (w "k") [g, c])
def value (t g c : ℕ) : ℤ := clamp 18 14 (line width (r t).x (w "v") [g, c])
def score (t g h j : ℕ) : ℤ := ∑ c ∈ range 128, query w r t g h c * key w r j g c
def weight (t g h j : ℕ) : ℤ := falling ((range (t + 1)).sup' nonempty_range_add_one (score w r t g h) - score w r t g h j)
def out (t g h c : ℕ) : ℤ := near ((2 ^ 41 / ∑ j ∈ range (t + 1), weight w r t g h j) * ∑ j ∈ range (t + 1), weight w r t g h j * value w r j g c) 41
def update (t k : ℕ) : ℤ := ∑ h ∈ range (Hybrid.query.top + 1), ∑ g ∈ range (keyHead.top + 1), line 128 (out w r t g h) (w "o") [k, h, g]
end Attention

namespace Experts
open Super.Experts (latentCut latentBox latentCode bytes braid)
/-- Experts are numbered as in the room. -/
def live : Finset ℕ := (range 512).filter (· % 64 ≤ expert.top)
variable (finer : Bool) (w : Layer) (r : Row)
def latent : Row := latentCut.row latentBox 0 fun l => line width r.x (w "latent") [l]
def score (e : ℕ) : ℤ := sigmoid.value (w "router_scale" [e / 64, e % 64] * line width r.x (w "router") [e / 64, e % 64])
def rank (e : ℕ) : ℤ := 512 * (score w r e + 256 * w "bonus" [e / 64, e % 64]) - e
/-- Those that fewer others than there are picks outrank. -/
def chosen : Finset ℕ := live.filter fun e => (live.filter fun e' => rank w r e < rank w r e').card ≤ pick.top
def share (e : ℕ) : ℤ := near (score w r e * w "expert_scale" [e / 64, e % 64] * (2 ^ 24 * ((latent w r).step * (latent w r).step) / ∑ e' ∈ chosen w r, score w r e')) 43
def neuron (e n : ℕ) : ℤ := rectify 12 5 (coded (bytes finer) 1024 ((latent w r).feature (latentCode finer)) (w "up") [e / 64, e % 64, n])
def down (strand l : ℕ) : ℤ := ∑ e ∈ chosen w r, share w r e * line (Hybrid.neuron.top + 1) (fun n => neuron finer w r e n * w "grade" [e / 64, e % 64, n]) (w "down") [e / 64, e % 64, strand, l]
def gathered (l : ℕ) : ℤ := clamp 25 22 (∑ strand ∈ range 5, braid (l / 256) strand * down finer w r strand (l % 256))
def shared (s : ℕ) : ℤ := rectify 13 6 (onStream r (w "shared_up") [s])
def update (k : ℕ) : ℤ :=
  line 1024 (gathered finer w r) (w "routed_out") [k] + w "shared_down_scale" [k] * line (Hybrid.shared.top + 1) (shared w r) (w "shared_down") [k]
end Experts

namespace Gate
open Super.Gate (length unit cut)
variable (finer : Bool) (G : ℕ → ℤ) (g : ℕ → ℕ → ℤ)
def whole : ℤ := root 0 (∑ h ∈ range (head.top + 1), length G g h * length G g h + Shape.least)
def multiplier (h : ℕ) : ℤ := if finer then unit finer / whole G g * G h / 2 ^ 45 else unit finer / whole G g * G h / 2 ^ 47 + 1
def out (h c : ℕ) : ℤ := near (g h c * multiplier finer G g h) (cut finer)
end Gate

/-! ## The block: the row t, group g, head h, channel c, side s (0 for B, 1 for C) and state k. -/
namespace Mamba
variable (finer : Bool) (w : Layer) (r : ℕ → Row)
def conv (key : String) (l : List ℕ) (t : ℕ) : ℤ :=
  ∑ a ∈ range 4, w (key ++ "_taps") (l ++ [a]) * (if 3 ≤ t + a then onStream (r (t + a - 3)) (w key) l else 0) + 2 ^ 12 * w (key ++ "_bias") l
def x (t g h c : ℕ) : ℤ := (xSilu finer).value (conv w r "x" [g, h, c] t)
def long (t g s k : ℕ) : ℤ := bcSilu.value (conv w r "bc" [g, s, k] t)
def choice (t g s : ℕ) : ℕ := Shorter.choice ((if s = 0 then 16 else 1) * ∑ k ∈ range 128, long w r t g s k * long w r t g s k)
def bc (t g s k : ℕ) : ℤ := near (long w r t g s k * Shorter.factor (choice w r t g s)) 15
def log (g h t : ℕ) : ℤ := logStep.value (w "step_scale" [g, h] * onStream (r t) (w "step") [g, h] + w "step_bias" [g, h])
def token (g h t : ℕ) : Token :=
  ⟨log w r g h t + (Shorter.exponent (choice w r t g 0) + 2 ^ 22 * 44), decaying.value (log w r g h t + 16 * w "rate" [g, h]), Shorter.exponent (choice w r t g 1) - 2 ^ 22 * 22⟩
def words (g h t : ℕ) : Words := walk (w "floor" [g, h]) (token w r g h) t
def gain (t g h : ℕ) : ℤ := gaining.value ((words w r g h t).depth / 16 + (token w r g h t).lift)
def scanned (t g h c : ℕ) : ℤ := ∑ j ∈ range (t + 1), (words w r g h t).reads (words w r g h j) * ((∑ k ∈ range 128, bc w r t g 1 k * bc w r j g 0 k) * x finer w r j g h c)
def y (t g h c : ℕ) : ℤ := near (scanned finer w r t g h c + 2 ^ 41 * w "skip" [g, h] / gain w r t g h * x finer w r t g h c) 30
def gated (t g h c : ℕ) : ℤ := y finer w r t g h c * (zSilu finer).value (w "z_scale" [g, h, c] * onStream (r t) (w "z") [g, h, c])
def out (t g h c : ℕ) : ℤ := Gate.out finer (gain w r t g) (gated finer w r t g) h c
def update (t k : ℕ) : ℤ := ∑ g ∈ range (group.top + 1), ∑ h ∈ range (head.top + 1), line 64 (out finer w r t g h) (w (Super.Mamba.last finer)) [k, g, h]
end Mamba
end KL.Super.Hybrid
