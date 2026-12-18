-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TaggedTroupe.lean: the honest side where each batch hashes a tag of its index. After KL/PublicKeys. -/
import KL.GlueRooms
import KL.GlueRuns
import KL.GlueAdopt
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]
def someTag : Tag := ⟨.replicate 64 0, List.length_replicate⟩
namespace Guarded
variable (S : Guarded p) {M : Type} (f : M → S.Mode) (d : M → Bytes) (D : M → Leaves (ZMod p))
/-- Other modes, with other first bytes and data. -/
abbrev through : Guarded p := { S with Mode := M, describe := d, batchData := D, inputs m := S.inputs (f m), claim m := S.claim (f m), unveil m := S.unveil (f m), IsRight m := S.IsRight (f m) }
variable {S f d D} (free : S.toPair.unkeyed) (same : ∀ m, ∀ i ∉ keyLeaves, D m i = S.batchData (f m) i)
include free same
theorem Firm.through (c : S.Firm) (none : ∀ m, D m indexErrors = 0 ∧ D m indexNought = 0) : (S.through f d D).Firm := by
  obtain ⟨own, tables, laws, rules, facts⟩ := of_decide_eq_true free
  obtain ⟨yes, ⟨⟨a, b⟩, e⟩, fed, h⟩ := c
  have mine q (m : q ∈ S.batch.own) : q.1 ∉ keyLeaves := fun k => own _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem m))) (List.mem_cons_of_mem _ k)
  refine ⟨yes, ⟨⟨a, fun m σ k => ?_⟩, e⟩, ⟨fun m g k => ?_⟩, fun m s x y z v σ σ' l l' u k k' o F sh ⟨R, r, H⟩ ⟨R', r', H'⟩ => ?_⟩
  · obtain ⟨x, y⟩ := b (f m) _ (rekeyed_base (same m) k)
    refine ⟨fun t j r u u' i lt v v' => x t j ((Props.avoids_iff (tables t j).1 rekeyed_off).2 r) u u' i lt ?_ ?_,
      fun L j r => (Props.avoids_iff (laws L j).2 rekeyed_off).1 (y L j ((Props.avoids_iff (laws L j).1 rekeyed_off).2 r))⟩ <;>
      exact Table.meets_congr (fun i n => (rekeyed_off i ((tables t j).2 i n)).symm) ‹_›
  · have old (u : ∀ i ∈ g.ids, i ∉ keyLeaves) : g.Says S.toGround (D m) 0 := (g.congr (fun i n => same m i (u i n)) fun _ _ => rfl).2 (fed.1 (f m) g k)
    rcases List.mem_append.1 k with k | k
    · obtain ⟨q, u, v⟩ := List.mem_filterMap.1 k
      split at v <;> cases v
      exact old (List.forall_mem_singleton.2 fun n => own _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem u))) (List.mem_cons_of_mem _ n))
    · exact (facts g k).elim (Public.holds_plain · (none m).2 (none m).1) old
  · replace k := rekeyed_base (same m) k
    exact h (f m) s x y z v (rekeyed _ σ) (rekeyed _ σ') l l' u k (fun i n => by unfold rekeyed; rw [k' i n]) (fun q n => ⟨(rekeyed_off _ (mine q n)).trans (o q n).1, (rekeyed_off _ (mine q n)).trans (o q n).2⟩) F sh
      ⟨R, r, (Props.avoids_iff (rules R r) rekeyed_off).2 H⟩ ⟨R', r', (Props.avoids_iff (rules R' r') rekeyed_off).2 H'⟩
theorem met_through {H : PairPlans} (free' : H.unkeyed) {W : S.Witnesses} {W' : (S.through f d D).Witnesses} {x : S.Secrets} {m requests} (branch : W'.model.branch x.1 = W.model.branch x.1)
    (batch : W'.batch m x = W.batch (f m) x) (verdict : W'.verdict m x = W.verdict (f m) x) : (S.through f d D).Met H W' x m requests ↔ S.Met H W x (f m) requests := by
  have avoids : ∀ i ∈ (H.owed S.toPrograms true (W.model.branch x.1)).ids, i ∉ keyLeaves := by
    have one {l : List Props} (k : ∀ P ∈ l, P.avoids) (d) : ∀ i ∈ (l.getD d {}).ids, i ∉ keyLeaves := by
      rw [List.getD_eq_getElem?_getD]; cases e : l[d]?; exacts [nofun, of_decide_eq_true (k _ (List.mem_of_getElem? e))]
    intro i n
    have : i ∈ (S.batch.rules.getD (W.model.branch x.1) {}).ids ∨ i ∈ (H.promised.getD (W.model.branch x.1) {}).ids := by
      simp only [Plans.owed, Props.ids, Props.add, List.flatMap_append, List.mem_append] at n ⊢; tauto
    exact this.elim (one (of_decide_eq_true free).2.2.2.1 _ i) (one (of_decide_eq_true free') _ i)
  unfold Met tables verdictAt; erw [branch, batch, verdict]
  refine and_congr_right fun _ => ?_
  extract_lets texts ω owed ω'
  have off i (n : i ∉ keyLeaves) : ω i = ω' i := ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => same m i n) fun _ => rfl
  have with' mine : owed.Holds S.toGround (withOwn S.config ω mine) 0 0 ↔ owed.Holds S.toGround (withOwn S.config ω' mine) 0 0 := owed.congr fun i n => ite_congr rfl (fun _ => rfl) fun _ => off i (avoids i n)
  exact and_congr (forall₃_congr fun P sub _ => P.congr fun i n => off i (avoids i (sub.ids n)))
    (and_congr (forall₄_congr fun _ _ _ _ => forall₂_congr fun _ _ => with' _) (forall₂_congr fun _ _ => and_congr_right fun _ => with' _))
end Guarded
namespace Spun
variable {S : Spun p} {H : PairPlans} {front : ℕ}
def Witnesses.tagged (W : S.Witnesses) (front : ℕ) : Spun.Witnesses (S.tagged front) := W.pointed _ _
theorem MeetsAt.tagged {W : S.Witnesses} {a x} (h : S.MeetsAt H a W x) (free : S.toPair.unkeyed) (free' : H.unkeyed) : Spun.MeetsAt (S.tagged front) H (a ·.1) (W.tagged front) x :=
  ⟨h.1, fun s m l y => (Guarded.met_through (S := S.at s) (f := Prod.fst) free (fun _ => S.feed_off fun _ h => update_of_ne (off_points h) ..) free' rfl rfl rfl).2 (h.2 s m.1 l y)⟩
theorem Planned.tagged {W : S.Witnesses} {c t} (k : S.Planned H W c t) (free : S.toPair.unkeyed) (free' : H.unkeyed) : Spun.Planned (S := S.tagged front) (H := H) (W := W.tagged front) c t := k.pointed free free'
theorem vouched_tagged {a b} (c : S.Vouched a b) (free : S.toPair.unkeyed) (none : S.Unfilled) : (S.tagged front).Vouched a b := c.pointed free none
end Spun
namespace Troupe
variable {I : Type} (C : Troupe p I) (front : I → ℕ)
/-- **The programs with tags.** Tables and verdicts don't read them. -/
abbrev tagged : Troupe p I := ⟨⟨C.S, fun i => let B := C.shift i
    { B with Mode := B.Mode × Tag, describe m := (B.describe m.1).take (front i) ++ m.2.1 ++ (B.describe m.1).drop (front i), batchData m := update (B.batchData m.1) indexZ (readLeaf [1] (m.2.1.drop 32))
             inputs m := B.inputs m.1, claim m := B.claim m.1, unveil m := B.unveil m.1, IsRight m := B.IsRight m.1 }⟩,
  C.H, C.W, C.plans, fun s m => C.tables s ⟨m.1, m.2.1⟩, fun m => C.verdict ⟨m.1, m.2.1⟩, C.seats⟩
variable {C front} (free : ∀ i, (C.room i).toPair.unkeyed)
include free
theorem Steady.tagged {w b n g ε} (k : C.Steady w b n g ε) (none : ∀ i, (C.room i).Unfilled) (t) : Steady { C.tagged front with tables := t } w b n g ε := by
  refine ⟨fun s x => ⟨(k.1 s x).base, fun i => ?_, (k.1 s x).plans, (k.1 s x).small⟩, fun i rows y => ⟨(k.2 i rows y).1, fun m => (k.2 i rows y).2 m.1⟩⟩
  have old j (m : j ∈ indexNought :: keyLeaves) D : (C.room i).feed s D j = D j := make_old fun u => (of_decide_eq_true (free i)).1 j (List.mem_append_left _ (List.mem_append_left _ u)) m
  exact Guarded.Firm.through (S := (C.crew s x).at i) (f := Prod.fst) (D := fun m : _ × Tag => (C.room i).feed s (update ((C.room i).batchData m.1) indexZ (readLeaf [1] (m.2.1.drop 32)))) (free i) (fun _ => (C.room i).feed_off fun _ h => update_of_ne (off_points h) ..) ((k.1 s x).each i) fun m =>
    ⟨(old _ (by decide) _).trans ((update_of_ne (by decide) ..).trans (none i m.1).1), (old _ (by decide) _).trans ((update_of_ne (by decide) ..).trans (none i m.1).2)⟩
theorem best_tagged {w b n g ε J K} (k : C.best.Steady w b n g ε ∧ (C.best.atLink J K).Steady w b n g ε) (none : ∀ i, (C.room i).Unfilled) :
    (C.tagged front).best.Steady w b n g ε ∧ ((C.tagged front).best.atLink J K).Steady w b n g ε :=
  ⟨Steady.tagged (C := C.best) free k.1 none _, Steady.tagged (C := C.best.atLink J K) (front := front) free k.2 none (C.tagged front).best.tables⟩
theorem fits_tagged (free' : ∀ i, (C.plans i).unkeyed) (x i m tag l) : (C.tagged front).Fits x ⟨i, m, tag⟩ l ↔ C.Fits x ⟨i, m⟩ l :=
  exists_congr fun ω => forall_congr' fun s => Guarded.met_through (S := (Troupe.crew { C with tables := fun s _ _ _ => ω s } s x).at i) (f := Prod.fst) (free i)
    (fun _ => (C.room i).feed_off fun _ h => update_of_ne (off_points h) ..) (free' i) rfl rfl rfl
omit free
theorem tells_tagged (x i m tag l) : (C.tagged front).best.tells x ⟨⟨i, m, tag⟩, l⟩ = C.best.tells x ⟨⟨i, m⟩, l⟩ := rfl
end Troupe
end KL
