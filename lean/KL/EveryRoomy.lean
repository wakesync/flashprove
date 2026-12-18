-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryRoomy.lean: the check that a plan's tables have planes enough, and the lengths of the stream under it. -/
import KL.EveryValid
import KL.EveryFront
import KL.EveryJoinFill
import KL.EveryLogits
import KL.TenBlank
namespace KL.Every
open Finset Function Spec Ends Ten
open Ints hiding Norm Input sixteenths Heads
section
variable (S : Settings) (P : Plan) (B : Batch) (x : ℤ) (i : ℕ)
def peak : ℤ := 2 ^ ((S.block i).v.bits - 1)
/-- As on short requests, but o may reach further. -/
def sizes : Sizes := let L := laid S P i; let Z := L.sizes x; { Z with peak := max Z.peak ((device S P i).reach (siteAt S B i) (L.scale.foldl max 0) (peak S i)) }
def roomyAt : Bool := let L := laid S P (i + 1); let Z := sizes S P B x (i + 1); let D := device S P (i + 1)
  L.fits S (last S P i) Z ∧ keeps S (longer S) L Z D.soft.bound ∧ D.full (siteAt S B (i + 1)) ∧
  ∀ g < Dims.queries, ∀ h < Dims.heads, D.suits (siteAt S B (i + 1)) (L.scale.getD (Dims.heads * g + h) 0) (peak S (i + 1)) ∧ D.reach (siteAt S B (i + 1)) (L.scale.getD (Dims.heads * g + h) 0) (peak S (i + 1)) ≤ Z.peak
def roomyBy : Bool := spins S x ∧ S.start.closes (S.code.bits + 3) (Dims.root * 2 ^ (S.embedding - 1)) ∧ ∀ i < S.layers.size, roomyAt S P B x i
/-- **Every table has planes enough for any text.** -/
def roomy : Bool := roomyBy S P B (spin S)
/-- **The native check for completeness, as far as it needs no plan.** -/
def full : Bool := S.ok && S.full
def blank : Blank := Ten.blank S
variable (T : Tensors) (u : ℕ → ℕ → ℤ)
/-- The middle of layer i, and the input of the norm that ends it. -/
def mid (t : ℕ) : ℕ → ℤ := middle S (longer S) (laid S P i) ((longer S).join i) (T i) (chunked S (longer S) T u (i - 1)) t
def entering (t : ℕ) : ℕ → ℤ := if i = 0 then u t else ending (laid S P i) (T i) (mid S P i T u t)
end
variable {W : World} {B : Batch} {i : ℕ} {S : Settings} {P : Plan} {T : Tensors} {x : ℤ}
theorem of_full (f : full S) : S.ok ∧ S.full := Bool.and_eq_true_iff.1 f
theorem chunked_eq (P : Plan) (u i t) : chunked S (longer S) T u i t = (last S P i).row (S.code.bits + 3) (entering S P i T u t) := by cases i <;> rfl
theorem attended_eq {t} (k : ok S P B) (hi : i < S.layers.size) (ht : t < 32 * B.spans) (w X g h p c) : let L := laid S P (i + 1); attended S (longer S) L ((longer S).join (i + 1)) w X t g h p c =
    (device S P (i + 1)).attend (siteAt S B (i + 1)).skip (32 * (site S B).spans) t (L.scale.getD (Dims.heads * g + h) 0) (score S (longer S) L w X t g h) (value S L w X · h p c) := (device_attend k hi ht ..).symm
attribute [local irreducible] Settings.full Block.sizes Capped rotated Device.reach
variable (k : ok S P B) (f : full S) (r : roomyBy S P B x) (F : (body S P).Format T)
include k f r F
theorem sound (hi : i < S.layers.size) : Sound S (longer S) (laid S P (i + 1)) (sizes S P B x (i + 1)) (last S P i) (device S P (i + 1)).soft.bound (T (i + 1)) := by
  obtain ⟨_, K⟩ := Ten.sound (of_full f).1 (of_full f).2 (S.fits_short (of_full f).2) F hi
  obtain ⟨tn, -, r⟩ := of_decide_eq_true r; have r := of_decide_eq_true (r i hi)
  have t (t c) (_ : c < 64) (y) := turned_of (L := laid S P (i + 1)) tn t c y
  refine ⟨⟨K.all, ((of_decide_eq_true k).2 i hi).1, last_ok k hi.le, ?_, K.narrow, r.1, laid_facts K.facts, fun _ _ => t _, ?_, ?_, ?_⟩, t, r.2.1⟩
  exacts [by cases i <;> exact K.less, by cases i <;> exact K.short, by cases i <;> exact K.finer, by cases i <;> exact K.reach]
theorem mid_le (hi : i < S.layers.size) {u t} (ht : t < 32 * B.spans) (G : Good S (last S P i) (chunked S (longer S) T u i t)) : let A := (laid S P (i + 1)).first (last S P i) (sizes S P B x (i + 1))
    0 ≤ A ∧ ∑ c ∈ range Dims.width, mid S P (i + 1) T u t c ^ 2 ≤ A ^ 2 := by
  have K := sound k f r F hi
  have o := (of_decide_eq_true k).2; obtain ⟨-, -, fu, su⟩ := of_decide_eq_true ((of_decide_eq_true r).2.2 i hi)
  exact K.middle G fun g hg h hh p c => attended_eq k hi ht .. ▸ (Device.attend_le (o i hi).2.2.1 fu (cover k hi) ht (of_decide_eq_true (su g hg h hh).1).1 fun _ =>
    (Value.abs_of (of_decide_eq_true K.ten.ok).1.2.2.2.1 _).1).trans (su g hg h hh).2
theorem rows_le (i) (hi : i ≤ S.layers.size) : ∃ A, (last S P i).closes (S.code.bits + 3) A ∧ ∀ u, (∀ t c, |u t c| ≤ ((body S P).most : ℤ)) → ∀ t < 32 * B.spans,
    ∑ c ∈ range Dims.width, entering S P i T u t c ^ 2 ≤ A ^ 2 ∧ Good S (last S P i) (chunked S (longer S) T u i t) := by
  have good {i A u t} (hi : i ≤ S.layers.size) (c : (last S P i).closes (S.code.bits + 3) A) (h : ∑ c ∈ range Dims.width, entering S P i T u t c ^ 2 ≤ A ^ 2) : Good S (last S P i) (chunked S (longer S) T u i t) :=
    chunked_eq P .. ▸ (Norm.closes_of (last_ok k hi) c h).2.2
  induction i with
  | zero => exact have c := (of_decide_eq_true r).2.1; ⟨_, c, fun u hu t _ => have h := entries_short (fun c _ => (hu t c).trans_eq (by simp [body, flat, Ten.body])) Dims.roots.1; ⟨h, good hi c h⟩⟩
  | succ i ih => exact have K := (sound k f r F hi).ten; have c := (of_decide_eq_true K.fits).2.2.2.2.2
    ⟨_, c, fun u hu t ht => have h := K.ending (mid_le k f r F hi ht ((ih (by omega)).choose_spec.2 u hu t ht).2); ⟨h, good hi c h⟩⟩
end KL.Every
