-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The jobs' data agree, and their rules read own arrays inside their shapes, also with a classifier or bits that aren't shown. -/
import Floats.DoorValid
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bridge KL.Klv KL.Says StatementLanguage
variable {S : Ends.Model} {own : Shapes} {T : Ends.Terms} {R : Spec.Rules} {place : String → ℕ}
theorem Nears.parted (h : Nears T own R) : All (Near T own) R.zero ∧ All (·.1.table.kind ≠ .own) R.bits ∧
    All (·.1.kind ≠ .own) R.within := by
  have := h.1
  simp only [ownInside, Bool.and_eq_true, List.all_eq_true, List.forall_mem_append, List.forall_mem_map,
    decide_eq_true_eq] at this
  exact ⟨⟨fun a m => ⟨this.1 a m⟩⟩, ⟨this.2.1⟩, ⟨this.2.2⟩⟩
theorem All.filtered {β} {P : β → Prop} {l p} (h : All P l) : All P (l.filter p) := ⟨fun a m => h.1 a (List.mem_of_mem_filter m)⟩
def Calm (T : Ends.Terms) (own : Shapes) (x : Says.Sum) : Prop := (∀ r, Near T own (x.sum r)) ∧ Nears T own x.rules
theorem Calm.table {x n} : Calm T own x → Calm T own (x.table S n) := fun ⟨_, _⟩ => by
    unfold Sum.table; constructor <;> dsimp only <;> near
theorem Calm.close {x p} (h : Calm T own x) : Calm T own (x.close S p) := both_cases (fun _ => h.table) fun _ => h
theorem Calm.add {x y} (h : Calm T own x) (g : Calm T own y) : Calm T own (x.add y) :=
    ⟨fun r => (h.1 r).add (g.1 r), h.2.append g.2⟩
theorem calm_summed : ∀ p n, Calm T own (summed S place p n)
  | .constant _, _ | .bit _, _ => by unfold Says.summed; constructor <;> dsimp only <;> near
  | .not a, n => have := (calm_summed a n).close (S := S) (p := a); ⟨fun r => Near.num.sub (this.1 r), this.2⟩
  | .and a b, n | .or a b, n => .add (both_cases (fun _ => calm_summed a n) fun _ => (calm_summed a n).close)
    (calm_summed b _).close
theorem calm_parts : ∀ l n, All (Calm T own) (partsFrom S place l n)
  | [], _ => .nil
  | x :: l, n => .cons (by cases x; exacts [calm_summed .., both_cases (fun _ => (calm_summed ..).table) fun _ =>
    (calm_summed ..).close]) (calm_parts l _)
theorem near_spelt {r} : ∀ {l : List Says.Sum}, All (Calm T own) l → Near T own (spelt (l.map (·.sum)) r)
  | [], _ => .num
  | _ :: _, h => ((h.1 _ (.head _)).1 r).add (Near.num.mul (near_spelt ⟨fun a m => h.1 a (.tail _ m)⟩))
variable (cut : Cut S own) (some : 0 < S.cards ∧ 0 < S.slots ∧ 0 < S.spans) (asks : S.question ≠ 0)
include cut some asks
theorem near_unveilBy {x} (h : ∀ r, Near S.toTerms own (x r)) : Near S.toTerms own (unveilBy S x) := by
  (near)
  all_goals
    refine ⟨decide_eq_true fun _ => (cut _ (by rw [Terms.keys, if_neg asks]; decide +kernel)).imp fun q =>
      .imp_right (.imp_right fun e => ?_)⟩
    simp [ownShape, topOf, KL.volume, KL.tops, Nat.sub_add_cancel, Nat.succ_le_iff, mul_comm, mul_left_comm, *]
theorem near_told {K : Telling} {b : Branch} (h : Nears S.toTerms own b.rules) : Nears S.toTerms own (K.on S place b).rules :=
  have c := calm_parts K.items 0
  .all (.cons (.mk' (.cons (near_unveilBy cut some asks fun r => by have := near_spelt (r := r) c; off) h.parted.1.filtered)
    h.parted.2.1 h.parted.2.2)
    (.each ⟨(c.1 · · |>.2)⟩))
theorem near_behind {K : Behind.Setting} (h : Nears S.toTerms own R) (x : Near S.toTerms own K.excess) (c : ∀ j,
    All (Near S.toTerms own) (K.calm j)) :
    Nears S.toTerms own (Behind.rules S K R) := by
  refine .all (.cons (.mk' h.parted.1.filtered h.parted.2.1.filtered h.parted.2.2) (.cons ?_
    (.cons (.mk' (.cons (near_unveilBy cut some asks ?_)
    (.append ?_ (.flatMap fun j => .each ⟨fun a m => .mul ?_ ((c j).1 a m)⟩))) .nil .nil) .nil))) <;> near
omit some in
theorem near_honestly {K H} (flat : S.packed = false) (h : Nears S.toTerms own H.promised) :
    Nears S.toTerms own (Behind.honestly S K H).promised := by
  have : S.cards * Behind.half S ≤ S.cards * S.slots := Nat.mul_le_mul_left _ (Nat.div_le_self ..)
  refine h.append ?_; (near)
  all_goals
    refine ⟨decide_eq_true fun _ => (cut _ (by rw [Terms.keys, if_neg asks]; decide +kernel)).imp fun q =>
      .imp_right (.imp_right fun e => ?_)⟩
    simp [e, flat, ownShape, topOf, KL.volume, KL.tops]; try omega
end Readable.Roll
namespace Readable.Key
open KL KL.Klv KL.Bridge KL.Says Direct Roll
variable {K : Key} {N : Labels} {L : Bridge.Setup} {W : Bf16.Whole} {T : Papers}
theorem Measured.ok (m : K.Measured N L W T) (e : T.terms = K.terms ∧ T.slots = K.slots ∧ T.spans = (K.slim N).spans) :
    W.B = K.sizesOf N L ∧ W.ok ∧ W.ends.toTerms = K.terms := by
  obtain ⟨-, ⟨k, -⟩, -, fit, -⟩ := m; unfold sizesOf at *
  have a : unshared (K.slim N).unfed L = unshared T L ∧ packedBatch (K.slim N).unfed = packedBatch T := by
    simp only [unshared, packedBatch, Bridge.reach, e]; exact ⟨rfl, rfl⟩
  replace k := (congrArg (L.lineup.whole _ ·.toManner) e.1).trans k
  simp only [a] at k ⊢; split_ifs at fit k ⊢
  exacts [have := whole_sized T L (flat_facts T L fit).1.2.1 k; ⟨this.1, this.2.1, this.2.2.1.trans e.1⟩,
    have := whole_sized T L (packed_sizes T L fit).1.2.2.2.2.1 k; ⟨this.1, this.2.1, this.2.2.1.trans e.1⟩]
/-- **All that Kept asks but the promises.** -/
theorem floats_kept (ok : W.B = K.sizesOf N L ∧ W.ok ∧ W.ends.toTerms = K.terms) {own} (cut : Cut W.ends own) (asks :
    K.terms.question ≠ 0) :
    let Fine (J : Roll.Job) := (∀ m, Coherent (J.b.data ++ J.E m)) ∧ ownInside K.terms own (J.b.rules ++ J.H.promised)
    Fine (K.floatJob N W) ∧ ∀ X, Fine ((K.floatJob N W).told (K.slim N).unfed X W.ends) := by
  obtain ⟨e, ok, x⟩ := ok; rw [← x] at asks ⊢
  have some : 0 < W.B.cards ∧ 0 < W.B.slots ∧ 0 < W.B.spans := let b := ok.2.2.1; ⟨b.1, b.2.2.1, b.2.2.2.1⟩
  have own := floats_inside some cut; have data := coherent_floats_behind ok; have no :=
    Nears.mk' (T := W.ends.toTerms) (own := ‹_›) .nil .nil .nil
  suffices h : let J := K.floatJob N W; (∀ m, Coherent (J.b.data ++ J.E m)) ∧ Nears _ _ J.b.rules ∧ Nears _ _ J.H.promised from
    ⟨⟨h.1, (h.2.1.append h.2.2).1⟩, fun _ => ⟨h.1, ((near_told cut some asks h.2.1).append h.2.2).1⟩⟩
  by_cases none : K.batch.lists = [] <;> simp only [sizesOf, none, if_true, if_false] at e <;> rw [floatJob] <;>
    [rw [if_pos none]; rw [if_neg none]]
  · cases K.terms.prompted
    · exact ⟨fun _ => (data (Behind.floats W 0) 0).mono (by simp [flatLate]), own, no⟩
    refine ⟨fun _ => (data (Behind.floats W ‹ℕ›) 0).mono ?_, near_behind cut some asks own (by near) fun _ => ?_,
      near_honestly cut asks (congrArg (·.packed) e) no⟩
    · exact fun _ m => List.mem_append_left _ ((List.mem_append.1 m).resolve_right nofun)
    · near
  · exact ⟨fun m => (data (Behind.floats W 0) (Bridge.starts (K.slim N).unfed m.1)).mono (by
      rw [e]; intro; simp only [packedLate, List.mem_append]; tauto), own, no⟩
end Readable.Key
