-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysEveryMarks.lean: the marks of clamps are told at every length. -/
import KL.SaysEvery
import KL.SaysClaim
namespace KL.Says
open Spec KL.Ends KL.Ten
/-- Marks, with the clamps on texts up to a length. -/
def MarksTo (rows : ℕ) (m : Meant) (S : Model) (w : Tensors) : Prop := ∃ C, Means m S w C ∧ ∀ l : List ℕ, l.length ≤ rows → (C l ↔ S.Capped w l ∨ S.Clamped w l)
theorem Marks.upTo {m S w} (h : Marks m S w) (rows) : MarksTo rows m S w := ⟨_, h, fun _ _ => .rfl⟩
theorem flagOf_congr {S : Model} {g Λ Hit Cap Cap' r b own} [DecidablePred Hit] (h : ∀ l : List ℕ, l.length ≤ r.length + S.question → (Cap l ↔ Cap' l)) : S.FlagOf g Λ Hit Cap r b own = S.FlagOf g Λ Hit Cap' r b own := by
  have : (∃ t < r.length + S.heeded, Cap ((S.withQuestion g r.text).take (t + 1))) ↔ ∃ t < r.length + S.heeded, Cap' ((S.withQuestion g r.text).take (t + 1)) :=
    exists_congr fun _ => and_congr_right fun _ => h _ ((List.length_take_le' ..).trans_eq (by simp [Model.withQuestion, Request.length]))
  simp only [Model.FlagOf, this]
namespace Joined
variable {S : Settings} {G : Longer} {w : Tensors} (e : S.longer = some G)
include e
/-- After KL/SaysHalved. -/
theorem marks_iff (ok : S.ok) (h : S.marking) (F : (body S).Format w) {ticks word} (all : ∀ q ∈ sites S, word q < ticks ∧ (site S q.1 q.2).digits.Nodup) (u t) :
    (∃ k < ticks, (Every.limitsBy S ticks word).held w u k t ≠ 0) ↔ ∃ i < S.layers.size, Marked S G w u t i := by
  obtain ⟨full, h⟩ := Bool.and_eq_true_iff.1 h; replace h := of_decide_eq_true h
  have s : Every.stream S = Every.chunked S G := by rw [Every.stream, e]; rfl
  have m (i) : Every.midst S i = Every.middle S G (S.block i) (G.join i) := by funext w X; rw [Every.midst, e]; rfl
  have norm {N : KL.Ten.Norm} {b V x y} (ok : N.ok b) (h : N.ample b) : (∃ e, Ok e ∧ N.count b V ((vals e (onChannels x y).ixs).headD 0) ≠ 0) ↔ N.Halved b V :=
    ⟨fun ⟨e, o, k⟩ => ⟨_, channels_lt o, (KL.Ten.Norm.count_iff ok h (channels_lt o)).1 k⟩,
      fun ⟨c, m, k⟩ => let ⟨e, o, r⟩ := channels_onto m; ⟨e, o, by subst r; exact (KL.Ten.Norm.count_iff ok h m).2 k⟩⟩
  have fit : S.fits := by rw [Settings.full, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at full; exact full.1.2.1
  have shut (i) (hi : i ≤ S.layers.size) := (KL.Ten.rows ok full fit F i hi).imp fun _ k => of_decide_eq_true (of_decide_eq_true k.1).1
  have outer (i) (hi : i ≤ S.layers.size) : (∃ e, Ok e ∧ Every.counts S i w u 0 t (vals e (site S i 0).ixs) ≠ 0) ↔ (S.outer i).Halved (S.code.bits + 3) (last S G w u i t) :=
    (shut i hi).elim fun _ k => by cases i <;> simp only [Every.counts, s, m] <;> exact norm (S.outer_ok ok hi) k.1
  have rest (i) (hi : i < S.layers.size) : let L := S.block (i + 1); let X := Every.chunked S G w u i
      ((∃ e, Ok e ∧ Every.counts S (i + 1) w u 1 t (vals e (site S (i + 1) 1).ixs) ≠ 0) ↔ ∃ n < Dims.heads, ∃ e < 128, L.v.halves (KL.Ten.valueSum S L (w (i + 1)) X t [n, e / 64, e % 64])) ∧
      ((∃ e, Ok e ∧ Every.counts S (i + 1) w u 2 t (vals e (site S (i + 1) 2).ixs) ≠ 0) ↔ L.inner.Halved (L.code.bits + 3) (middle S G w u i t)) := by
    obtain ⟨Z, K⟩ := sound ok full fit F hi; obtain ⟨_, k⟩ := shut i hi.le; have f := of_decide_eq_true K.fits
    simp only [Every.counts, s, m, Nat.add_sub_cancel]
    refine ⟨?_, norm (of_decide_eq_true K.ok).2.1.1 (of_decide_eq_true f.2.2.1).1⟩
    have l := KL.Ten.Norm.lengths (V := last S G w u i t) K.before k.2.2.2
    have G : Good S (S.outer i) (Every.chunked S G w u i t) := chunked_eq .. ▸ ⟨l.1, l.2, by
      have := of_decide_eq_true K.before; have := mul_nonneg (show 0 ≤ (S.outer i).gain by omega) (KL.Ten.Norm.length_pos (N := S.outer i) (V := last S G w u i t)).le; have := two_pow_pos (24 - (S.outer i).lower)
      simp only [KL.Ten.Norm.row, Ints.round, abs_le]; omega⟩
    have v {n p c} (a : n < Dims.heads) (b : p < 2) (d : c < 64) := Value.count_iff (h.2 i hi) f.1.2.2.2.2.2.1 (K.sums (g := 0) G Dims.sizes.2.1.1 a b d).2.2
    have ix (e) : vals e (site S (i + 1) 1).ixs = [(radix (entries.take 3)).val e, e Llama.pA, (radix [⟨1, 129⟩, KL.Ten.lane]).val e] := by simp [site, onEntries, Tally.ixs, Ix.val_on]
    simp only [ix]
    refine ⟨fun ⟨e, o, z⟩ => ?_, fun ⟨n, a, x, b, z⟩ => ?_⟩
    · have p : e Llama.pA ≤ 1 := o _; have c : (radix [⟨1, 129⟩, KL.Ten.lane]).val e < 64 := radix_lt o _
      exact ⟨_, entries_lt o, 64 * e Llama.pA + (radix [⟨1, 129⟩, KL.Ten.lane]).val e, by omega, by rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; exact (v (entries_lt o) (by omega) c).1 z⟩
    obtain ⟨e, o, r⟩ := entries_onto a b
    refine ⟨e, o, ?_⟩
    rw [r.1, r.2.1, r.2.2]
    exact (v a (by omega) (by omega)).2 z
  rw [Every.clamped_iff all]; simp only [sites, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, rfl | ⟨i, hi, rfl | rfl | rfl⟩, z⟩
    exacts [⟨0, h.1, .inl (.inl ((outer 0 h.1.le).1 z))⟩, if c : i = S.layers.size - 1 then ⟨i, hi, .inr (.inr ⟨c, (outer _ hi).1 z⟩)⟩ else ⟨i + 1, by omega, .inl (.inl ((outer _ hi).1 z))⟩,
      ⟨i, hi, .inl (.inr ((rest i hi).1.1 z))⟩, ⟨i, hi, .inr (.inl ((rest i hi).2.1 z))⟩]
  rintro ⟨i, hi, (z | z) | z | ⟨-, z⟩⟩
  exacts [⟨(i, 0), by cases i; exacts [.inl rfl, .inr ⟨_, by omega, .inl rfl⟩], (outer i hi.le).2 z⟩, ⟨_, .inr ⟨i, hi, .inr (.inl rfl)⟩, (rest i hi).1.2 z⟩, ⟨_, .inr ⟨i, hi, .inr (.inr rfl)⟩, (rest i hi).2.2 z⟩, ⟨_, .inr ⟨i, hi, .inl rfl⟩, (outer _ hi).2 z⟩]
theorem marks {M : Model} {base rows} (ok : S.ok) (pos : ∀ i < S.layers.size, Whole S G (i + 1)) (F : (body S).Format w) (same : Lineup.meant M.body = Lineup.meant (Every.flat S)) (plain : M.bent = false) (y : ∀ u t, M.limits.Acts w u t ↔ (tenLimits S).Acts w u t)
    (marks : M.clamps → S.marking ∧ (tenLimits S).ticks ≠ 0) : MarksTo rows (rules.meaning (program S G base M) (numbers S G w M)) M w := by
  have s : Every.stream S w = Every.chunked S G w := by rw [Every.stream, e]; rfl
  refine ⟨_, means pos (fun i m => ((of_decide_eq_true ok).2.2.2.2.2.2 i m).2) plain ((congrArg (fun y => (y.1, y.2.1, y.2.2.1)) same).trans rfl) (fun u t j => s ▸ (congrArg (·.2.2.2.2.2.1 w u t j) same).trans rfl)
    (fun u i t j => s ▸ (congrArg (·.2.2.2.2.2.2.1 w u i t j) same).trans rfl) fun u i t => s ▸ (congrArg (·.2.2.2.2.2.2.2 w u i t) same).trans rfl, fun l _ => or_congr_right ?_⟩
  rw [Model.Clamped, Model.ticks]; split_ifs with c; swap; · simp [c]
  obtain ⟨_, _, k, all⟩ := ten_marks (marks c).2
  rw [show (∃ k < M.limits.ticks, M.limits.held w (M.embed w l) k (l.length - 1) ≠ 0) ↔ _ from k ▸ y _ _, show 1 < l.length ↔ 1 ≤ l.length - 1 by omega]
  exact .trans ⟨fun ⟨i, a, b, c⟩ => ⟨b.2, i, a, c⟩, fun ⟨b, i, a, d⟩ => ⟨i, a, ⟨c, b⟩, d⟩⟩ (and_congr_right' (marks_iff e ok (marks c).1 F all ..).symm)
end Joined
end KL.Says
