-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Bounds as numbers, and sets of keys on one commitment. -/
import Direct.Kin
import Direct.Tested
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Final Statements KL.Klp.Rooms
/-- Batches for each copy, and links. -/
def boundOf (most : ℕ) (p : Bool → ℕ × ℕ × ℕ) : ProofBound := let a := p false; let b := p true
  ⟨min a.1 b.1 / most, min (min (a.1 - a.2.1) (b.1 - b.2.1) / max a.2.2 b.2.2) (2 ^ 15)⟩
namespace Suite
variable (s s' : Suite)
/-- The first key's numbers. -/
structure Numbered (most : ℕ) (places : Bool → ℕ × ℕ × ℕ) : Prop where
  (budget : s.first.key.Budgeted s.first.picks) (sparing : Key.Sparing (s.plans 0)) (places : ∀ g, s.first.key.places g = places g)
  most : let b := s.first.key.batch.counts; b.first = most ∧ b.second ≤ most
def sizes (g : Bool) : KL.Code × ℕ × ℕ × List (List UInt8 × ℕ) × ℕ := let K := s.first.key; let C := K.side g; (C.code C.symbols, C.rows + C.spare, C.tails, K.strings, K.safeguard.spare)
variable {s s'}
theorem Numbered.asked {most places} (h : s.Numbered most places) (g) : let S := s.first.files.schedules.pair.side g; let p := places g
    S.code.reach S.tail = p.1 + 2 ∧ (asked (S.offline false).moves KL.given, asked (S.link false).moves KL.given) = p.2 ∧ asked (S.offline false).moves copy + asked (S.link false).moves copy = 0 := by
  obtain ⟨o, -⟩ := h.budget.measured (N := s.first.labels) (A := s.first.asides); have a := (o g false).2.sums.2.2.2; have b := (o g true).2.sums.2.2.2
  have y := (of_decide_eq_true h.budget.small).2.2.2.2.2.2.2.2 (s.first.key.side g) (by cases g; exacts [.head _, .tail _ (.head _)])
  have z : (s.first.key.side g).skipped ≠ 0 := by omega
  have : KL.asked (s.first.key.onceMoves s.first.labels s.first.picks s.first.asides g false) copy + KL.asked (s.first.key.onceMoves s.first.labels s.first.picks s.first.asides g true) copy = 0 := by
    have := y.1; simp only [Committed.program, if_true, Bool.false_eq_true, if_false] at a b; omega
  rw [← h.places]; cases g <;> exact ⟨if_neg z, Prod.ext a.1 b.1, this⟩
/-- **The bound.** -/
theorem Numbered.bound {most places} (h : s.Numbered most places) (b) : (s.papered b).bound = boundOf most places := by
  let S := s.first.files.schedules.pair; let X := s.plans 0
  have e : (s.papered b).bound = ⟨X.serves S, min (X.spare S / Scrolls.reads S) (2 ^ 15)⟩ := by unfold Proofs.Closed.bound Proofs.Front.used; split <;> rfl
  have m := (h.budget.measured (N := s.first.labels) (A := s.first.asides)).2.2.sums.2.2.2; have k := h.most
  have o : Scrolls.opens S = most := (max_eq_left (max_le (((Nat.le_add_left ..).trans_eq m.2).trans (k.2.trans_eq (m.1.trans k.1).symm)) (Nat.zero_le _))).trans (m.1.trans k.1)
  have pts (v : KL.View) ms f : v.points (queried ms) f = v.points [] f + KL.asked ms f := rfl
  have r : Scrolls.reads S = max (KL.asked (S.link false).moves KL.given) (max (KL.asked (S.guard.link false).moves KL.given) 0) := rfl
  have u : S.code.reach S.tail = _ ∧ (KL.asked (S.offline false).moves _, KL.asked (S.link false).moves _) = _ ∧ KL.asked (S.offline false).moves _ + KL.asked (S.link false).moves _ = 0 := h.asked false
  have w : S.guard.code.reach S.guard.tail = _ ∧ (KL.asked (S.guard.offline false).moves _, KL.asked (S.guard.link false).moves _) = _ ∧
    KL.asked (S.guard.offline false).moves _ + KL.asked (S.guard.link false).moves _ = 0 := h.asked true
  have few : Key.Sparing X := h.sparing
  simp only [Key.Sparing, List.forall_mem_cons, Prod.ext_iff, Nat.add_eq_zero_iff] at few u w
  simp only [e, boundOf, Scrolls.serves, Scrolls.spare, Scrolls.room, o, pts, r, few, u, w, Nat.max_zero, add_zero, Nat.add_sub_cancel, min_self, Nat.add_comm 2, Nat.add_sub_add_right]
/-- **One commitment.** -/
theorem forms {g} (a : s.sizes g = s'.sizes g) (label : s.first.labels.label g = s'.first.labels.label g) : let v := s.first; let v' := s'.first
    Statements.commitmentForm v.files.schedules g = Statements.commitmentForm v'.files.schedules g ∧ ((∀ C r t x, v.layout.reading g C r t 1 v.key.terms.toManner x = v'.layout.reading g C r t 1 v'.key.terms.toManner x) →
      writtenForm v.files.toFiles g = writtenForm v'.files.toFiles g) := by
  let f (x : KL.Code × ℕ × ℕ × List (List UInt8 × ℕ) × ℕ) (l : List UInt8) := ((x.1, x.2.1, x.2.2.1, l), bif g then some (x.2.2.2.1, ({} : Index).carried, x.2.2.2.2) else none)
  refine ⟨by have := congrArg₂ f a label; cases g <;> exact this, fun e => ?_⟩
  have := congrArg (fun x => s'.first.layout.reading g x.1 x.2.1 x.2.2.1 1 s'.first.key.terms.toManner x.2.2.2.2) a
  rw [← e] at this; cases g <;> exact this
/-- **Their tails cover all that they open.** -/
theorem beside {n} {s : Fin n → Suite} {most : Fin n → ℕ} {places : Fin n → Bool → ℕ × ℕ × ℕ} {links} (h : ∀ i, (s i).Numbered (most i) (places i)) (b : ∀ i, Fin ((s i).last + 1) → ByteArray) (a : ∀ i j, (∀ g, (s i).sizes g = (s j).sizes g) ∧ (s i).first.labels.label false = (s j).first.labels.label false)
    (few : n * (links + 1) ≤ 2 ^ 16 ∧ links ≤ 2 ^ 15 ∧ ∀ i g, ∑ j, ((places j g).2.1 + links * (places j g).2.2) ≤ (places i g).1) :
    Klp.Rooms.beside (List.ofFn fun i => (((s i).papered (b i)).line, links)) := by
  have side i g : ((s i).papered (b i)).line.side g = stack (s i).first.files.schedules (wide ((s i).plans 0)) g := by cases g <;> rfl
  refine decide_eq_true ⟨by simpa [List.map_ofFn, List.sum_ofFn] using few.1, List.forall_mem_ofFn_iff.2 fun i => ⟨le_min few.2.1 few.2.1, fun g => ⟨?_, ?_, List.forall_mem_ofFn_iff.2 fun j e => ?_⟩⟩⟩
  · rw [side]; exact decide_eq_true ((h i).sparing _ (by cases g; exacts [.head _, .tail _ (.head _)])).2
  · refine (Nat.add_le_add_right (.trans ?_ (few.2.2 i g)) 2).trans_eq (((h i).asked g).1.symm.trans (by cases g <;> rfl))
    rw [List.map_ofFn, List.sum_ofFn]; refine Finset.sum_le_sum fun j _ => ?_
    rw [← ((h j).asked g).2.1, Function.comp, side]; split; exacts [le_rfl, Nat.zero_le _]
  · let f (x : KL.Code × ℕ × ℕ × List (List UInt8 × ℕ) × ℕ) (l : List UInt8) := ((x.1, x.2.1, x.2.2.1, l), bif g then ({ labels := x.2.2.2.1, spare := x.2.2.2.2 } : Index) else {})
    have := congrArg₂ f ((a j i).1 g) (show (s j).first.labels.label g = (s i).first.labels.label g by cases g; exacts [(a j i).2, (of_decide_eq_true e rfl).symm])
    cases g <;> exact this
theorem separated_label (b) : (s.papered b).separated.iop.weights.label = s.first.labels.label false := rfl
end Suite
end Readable
