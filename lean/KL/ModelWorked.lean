-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelWorked.lean: a model whose rules force other values than its function from the shut row on. -/
import KL.ModelPackedTotal
namespace KL.Ends.Model
open Finset Function Spec
def doing (S : Model) (X : Working) : Model := { S with body := { S.body with out := X.out, probed := X.probed, capped := X.capped }, limits := { S.limits with held := X.held } }
/-- **The model with the values that its rules force** on all rows. -/
def worked (S : Model) : Model := S.doing ((if S.shut = 0 then none else S.real).getD ⟨S.body.out, S.body.probed, S.body.capped, S.limits.held⟩)
def Alike (S : Model) (X : Working) (n : ℕ) : Prop := ∀ w u, ∀ t < n, X.out w u t = S.body.out w u t ∧
  (∀ i < S.body.probes, X.probed w u i t = S.body.probed w u i t ∧ X.capped w u i t = S.body.capped w u i t) ∧ ∀ k < S.limits.ticks, X.held w u k t = S.limits.held w u k t
/-- Ahead of the shut row they are the function's. -/
def Agrees (S : Model) : Prop := ∀ X ∈ S.real, S.Alike X S.shut
variable {S : Model} {X : Working} {n : ℕ} {w g : Tensors} {l : List ℕ}
theorem worked_eq (h : S.shut = 0 ∨ S.real = none) : S.worked = S := by unfold worked; rcases h with h | h <;> simp only [h, ite_self, if_true] <;> rfl
theorem worked_of (z : S.shut ≠ 0) (h : S.real = some X) : S.worked = S.doing X := by rw [worked, if_neg z, h]; rfl
theorem worked_cases (S : Model) : S.worked = S ∨ S.shut ≠ 0 ∧ ∃ X ∈ S.real, S.worked = S.doing X := by
  by_cases z : S.shut = 0; · exact .inl (worked_eq (.inl z))
  cases h : S.real; exacts [.inl (worked_eq (.inr h)), .inr ⟨z, _, rfl, worked_of z h⟩]
namespace Alike
variable (h : S.Alike X n) (z : n ≠ 0)
include h z
theorem headSum (k : l.length ≤ n) : (S.doing X).headSum w l = S.headSum w l := by
  funext v; exact congrArg (fun x : ℕ → ℤ => S.gain w * S.bend w (∑ c ∈ range S.inputs, x c * w 0 "head/lines" [v, c]) - S.loss w v) (h w (S.embed w l) (l.length - 1) (by omega)).1
theorem logits (k : l.length ≤ n) : (S.doing X).logits w l = S.logits w l := by
  funext v; exact congrArg (· / 2 ^ S.low) (congrFun (h.headSum z k) v)
theorem gap (k : l.length ≤ n) : ((S.doing X).sampler w).gap l = (S.sampler w).gap l := by
  have a : (S.doing X).lifted w l = S.lifted w l := by funext v; exact congrArg (· + _) (congrFun (h.headSum z k) v)
  unfold sampler; rw [show (S.doing X).toTerms = S.toTerms from rfl]; split
  · simp only [Sampler.plain, h.logits z k]
  · simp only [Sampler.raced, a]; rfl
theorem level (k : l.length ≤ n) (j) : (S.doing X).level w g l j = S.level w g l j :=
  sum_congr rfl fun i m => sum_congr rfl fun c _ => congrArg (· * _) (congrFun ((h w (S.embed w l) (l.length - 1) (by omega)).2.1 i (mem_range.1 m)).1 c)
theorem acts (k : l.length ≤ n) : ((S.doing X).Capped w l ∨ (S.doing X).Clamped w l) ↔ (S.Capped w l ∨ S.Clamped w l) := have y := h w (S.embed w l) (l.length - 1) (by omega)
  or_congr (exists_congr fun i => and_congr_right fun m => (congrArg (· ≠ 0) (y.2.1 i m).2).to_iff) (and_congr_right' (exists_congr fun i => and_congr_right fun m => (congrArg (· ≠ 0) (y.2.2 i (m.trans_le ticks_le))).to_iff))
omit h z in
theorem fires {j k all} {f f' : List ℕ → ℚ} (e : ∀ l, l.length ≤ List.length all → f l = f' l) : S.Fires g j f all k ↔ S.Fires g j f' all k := by
  have p (c n) (l : List ℕ) (m : l.length ≤ all.length) : S.Passes g j c n f l ↔ S.Passes g j c n f' l := by
    unfold Passes; rw [show (fun k => f (l.take (l.length - k)) + S.bias g j) = fun k => f' (l.take (l.length - k)) + S.bias g j from funext fun _ => by rw [e _ ((List.length_take_le' ..).trans m)]]
  refine (if_congr .rfl (propext (p _ _ _ (List.length_take_le' ..))) (congrArg (_ ≤ ·) ?_)).to_iff
  exact if_congr .rfl (if_congr (p _ _ _ le_rfl) rfl rfl) (sum_congr rfl fun t _ => if_congr (and_congr_right' (p _ _ _ (List.length_take_le' ..))) rfl rfl)
theorem flag {r : Request} (k : r.length + S.question ≤ n) (b) : (S.doing X).Flag w g r b ↔ S.Flag w g r b := by
  have len : (S.withQuestion g r.text).length ≤ n := by simpa [withQuestion, Request.length] using k
  have few (t) : (r.text.take t).length ≤ n := (List.length_take_le' ..).trans (Nat.le_of_add_right_le k)
  refine (if_congr .rfl (if_congr .rfl (propext (fires (S := S) fun l m => congrArg _ (h.level z (m.trans len) b))) (propext (exists_congr fun j => and_congr_right' ?_)))
    (if_congr .rfl (propext ?_) (if_congr .rfl (propext (exists_congr fun t => and_congr_right' (h.acts z ((List.length_take_le' ..).trans len)))) rfl))).to_iff
  · dsimp only; rw [h.logits z (few _)]; rfl
  · rw [show (S.doing X).logits w ((S.doing X).withQuestion g r.text) = _ from h.logits z len]; rfl
end Alike
namespace Agrees
variable (h : S.Agrees)
include h
theorem logits (k : S.shut ≠ 0 → l.length ≤ S.shut) : S.worked.logits w l = S.logits w l := by
  obtain e | ⟨z, X, m, e⟩ := S.worked_cases <;> rw [e]; exact (h X m).logits z (k z)
theorem claim : S.worked.claim = S.claim := by
  obtain e | ⟨z, X, m, e⟩ := S.worked_cases <;> rw [e]
  refine funext₃ fun w p r => propext (and_congr_right fun v => (congrArg _ (funext fun t => ?_)).to_iff)
  exact congrFun₃ ((h X m).gap z ((List.length_take_le' ..).trans (Nat.le_of_add_right_le (v.2.2.2.2.2.2 z)))) ..
theorem right {p r} (k : S.shut ≠ 0 → (request p r).length + S.question ≤ S.shut) : S.worked.IsRight w g p r = S.IsRight w g p r := by
  obtain e | ⟨z, X, m, e⟩ := S.worked_cases <;> rw [e]
  funext v; unfold IsRight; rw [show ((S.doing X).hearing (request p r)).Flag w g (request p r) = (S.hearing (request p r)).Flag w g (request p r) from funext fun b => propext (Alike.flag (S := S.hearing (request p r)) (h X m) z (k z) b)]; rfl
theorem valid {p r Z} (v : (request p r).Valid Z) (e : Z.shut = S.shut ∧ Z.question = S.question := by exact ⟨rfl, rfl⟩) : S.worked.IsRight w g p r = S.IsRight w g p r :=
  h.right fun z => by have := v.2.2.2.2.2.2 (e.1 ▸ z); unfold Manner.added at this; omega
theorem branch : S.worked.branch = { S.branch with IsRight := S.worked.IsRight } := (show _ = { S.branch with claim := S.worked.claim, IsRight := S.worked.IsRight } from rfl).trans (by rw [h.claim]; rfl)
theorem forced (ok : S.ok) (f : S.worked.body.ForcedOn S.toBatch S.Lined) (all : S.spans ≤ 32 ∨ 48 < S.spans) (lim : S.worked.Limited) : S.branch.Forced S.toTerms (S.cards * S.slots) (2 ^ S.flags) := by
  have k := S.worked.forced ok f all lim; rw [h.branch] at k
  exact ⟨k.format, k.one, k.claim, fun W W' i p r x a b v c d e f j m n o => (congrFun (h.valid v) x).mp (k.right W W' i p r x a b v c d e f j m n o)⟩
theorem packs (ok : S.shares) (f : S.worked.body.Packs S.toBatch) (lim : S.worked.Limited) : S.branch.Packs S.toBatch S.toTerms (2 ^ S.flags) := by
  have k := S.worked.packs ok f lim; rw [h.branch] at k
  exact ⟨k.format, k.one, k.claim, fun L W W' i p r x y a b v c d e f j m n o => (congrFun (h.valid v) x).mp (k.right L W W' i p r x y a b v c d e f j m n o)⟩
variable {H : Body.Honest} {most : ℕ}
theorem total (ok : S.ok) (F : S.fits H most) (f : S.worked.body.ForcedOn S.toBatch S.Lined) (T : S.worked.body.TotalOn H S.toBatch S.Lined) (reach : S.worked.Reaches H most ∧ (S.gauged → S.bears S.rows)) (lim : S.worked.Limited) :
    S.branch.Total (S.worked.honest H) S.toTerms (S.cards * S.slots) (2 ^ S.flags) := by
  have k := Model.total (S := S.worked) ok F f T reach lim; rw [h.branch] at k
  exact ⟨k.format, k.once, by have := k.batch; unfold Branch.Asks at this ⊢; exact this, k.verdict⟩
theorem packsTotal (ok : S.shares) (F : S.fits H most) (P : S.worked.body.Packs S.toBatch) (T : S.worked.body.PacksTotal H S.toBatch) (reach : S.worked.Reaches H most ∧ (S.gauged → S.bears (32 * S.toBatch.longest))) (lim : S.worked.Limited) :
    S.branch.PacksTotal (S.worked.honest H) (S.worked.said H) S.toBatch S.toTerms (2 ^ S.flags) := by
  have k := Model.packsTotal (S := S.worked) ok F P T reach lim; rw [h.branch] at k
  exact ⟨k.format, k.once, k.batch, k.verdict⟩
end Agrees
end KL.Ends.Model
