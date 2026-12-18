-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SlotAsk.lean: an ask gets a batch's whole bit check or the report of one slot, at any time. The simulator opens a slot when it is asked, and is told only what the ask shows. After KL/KeyedSlotHand. -/
import KL.SlotAskGame
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Function
variable {α A Report : Type}
/-- All entries, or that of one slot. -/
def cutTo (ask : Option ℕ) (l : List α) : List α := ask.elim l (l[·]?.toList)
def slotPart (ask : Option ℕ) (part : ProofFiles × List Bytes × List Report) : ProofFiles × List Bytes × List Report := (part.1, cutTo ask part.2.1, cutTo ask part.2.2)
/-- **The leak**: an ask tells the reports that it shows. -/
def slotLeak {Mode : Type} (leak : VerifiableInference.Batch Mode → PMF (A × Option (List Report))) (batch : VerifiableInference.Batch Mode) : PMF (A × (Option ℕ → Option (List Report))) :=
  (leak batch).map fun told => (told.1, fun ask => told.2.map (cutTo ask))
variable {T : ServiceTypes} {G V Secrets : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V} (honest : Honest protocol Secrets Tape Report)
  (later : LinkStrategies protocol Secrets Tape) (table : VerifiableInference.Table) (budget : LinkBudget)
/-- **Honest.linkingSimulator, which opens each slot at its first ask** and keeps its file. -/
def Honest.slotsSimulator : ServiceSimulator (((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles)).asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List Report)) :=
  let all := (honest.linkingSimulator later table).within budget
  { State := all.State × (ℕ → ℕ → Option Bytes)
    start n := (all.start n).map fun x => (x.1, x.2.1, x.2.2, fun _ _ => none)
    query σ y := (all.query σ.1 y).map fun x => (x.1, x.2, σ.2)
    batch σ move requests told := (all.batch σ.1 move requests told).bind fun (file, package, turns, table, kept, drafts) => match file, drafts.getLast? with
      | some (.inl _), some (draft, _) => ((honest.drafter.salts draft).answeredBy Table.answer table).map fun ((_, points), table) => (file, package, (turns, programAll table points, kept, drafts), σ.2)
      | _, _ => .pure (file, package, (turns, table, kept, drafts), σ.2)
    part := fun ((turns, table, kept, drafts), files) turn ask told => match (batchAt turns turn).bind (drafts[·]?), told with
      | some (draft, _), some reports => ((honest.drafter.salts draft).answeredBy Table.answer table).map fun ((salt, _), table) =>
        let slots := cutTo ask (List.range (protocol draft.outcome.1).slots); let opened slot := honest.drafter.open draft (salt slot) slot (reports[ask.elim slot fun _ => 0]?.bind honest.verdictOf)
        let file slot := (files turn slot).getD (opened slot).1
        (some (draft.files, slots.map file, reports), (turns, programAll table ((slots.filter (files turn · = none)).map (opened · |>.2)), kept, drafts), update files turn fun slot => if slot ∈ slots then some (file slot) else files turn slot)
      | _, _ => .pure (none, (turns, table, kept, drafts), files) }
namespace OwnSlot
open Prob Later Star
local notation "Table" => VerifiableInference.Table
local notation "bits" => HashCore.bitsOfBytes
/-- The first table is the second with the hidden points set. -/
structure Lies {ι : Type} (H : ι → Prop) (pt : ι → Bytes × Digest) (L L' : Table) : Prop where
  off : ∀ y, (∀ i, H i → y ≠ bits (pt i).1) → L y = L' y
  set : ∀ i, H i → HasUse [24] (bits (pt i).1) ∧ L (bits (pt i).1) = (L' (bits (pt i).1)).or (some (pt i).2)
  apart : ∀ i j, H i → H j → bits (pt i).1 = bits (pt j).1 → i = j
theorem program_at {ι : Type} {pt : ι → Bytes × Digest} {i} : ∀ (l : List ι) (T : Table), i ∈ l → (∀ j ∈ l, bits (pt j).1 = bits (pt i).1 → j = i) → programAll T (l.map pt) (bits (pt i).1) = (T (bits (pt i).1)).or (some (pt i).2)
  | j :: l, T, m, u => by
    rw [List.map_cons]; show programAll (T.program (bits (pt j).1, (pt j).2)) _ _ = _
    by_cases e : j = i
    · subst e; rw [program_eq, onTop, Table.program, if_pos rfl, Option.or_assoc]; rfl
    · rw [program_at l _ ((List.mem_cons.1 m).resolve_left (e ·.symm)) fun k a => u k (.tail _ a), Table.program, if_neg fun c => e (u j (.head _) c.symm), Option.or_none]
theorem program_off {p y} (T : Table) (n : y ∉ ins p) : programAll T p y = T y := by rw [program_eq, onTop, program_none n, Option.or_none]
namespace Lies
variable {ι : Type} {H H' : ι → Prop} {pt pt' : ι → Bytes × Digest} {L L' : Table} (k : Lies H pt L L')
include k
theorem both {q} (n : ∀ y ∈ ins q, ∀ i, H i → y ≠ bits (pt i).1) : Lies H pt (programAll L q) (programAll L' q) :=
  ⟨fun y u => by rw [program_eq, program_eq L', onTop, onTop, k.off y u], fun i m => by rw [program_off _ (n _ · i m rfl), program_off _ (n _ · i m rfl)]; exact k.set i m, k.apart⟩
theorem other {q l} (n : ∀ y ∈ ins q, HasUse l y) (no : ∀ u ∈ [24], ∀ v ∈ l, u < 128 ∧ v < 128 ∧ u ≠ v := by decide) : Lies H pt (programAll L q) (programAll L' q) := k.both fun y m i h e => uses (k.set i h).1 (e ▸ n y m) no
theorem answer {y} (n : ∀ i, H i → y ≠ bits (pt i).1) : Over (L.answer y) (L'.answer y) fun a b => a.1 = b.1 ∧ Lies H pt a.2 b.2 := (Over.refl _).map fun d _ e => e ▸ ⟨by rw [k.off y n],
  fun x u => congrArg (Option.or · _) (k.off x u), fun i m => by simpa only [Table.program, if_neg (n i m).symm, Option.or_none] using k.set i m, k.apart⟩
theorem blind {a : RandomizedOracleAlgorithm α} (u : a.AsksOnly (¬ HasUse [6, 23, 24, 26] ·)) : Over (a.answeredBy Table.answer L) (a.answeredBy Table.answer L') fun a b => a.1 = b.1 ∧ Lies H pt a.2 b.2 :=
  answered (fun _ _ y r n => r.answer fun i m e => let ⟨u, c, d⟩ := (r.set i m).1; n ⟨u, by simp_all, e ▸ d⟩) a _ _ u k
theorem more {l : List ι} (e : ∀ i, H' i ↔ H i ∨ i ∈ l) (same : ∀ i, H i → pt' i = pt i ∧ i ∉ l) (use : ∀ i ∈ l, HasUse [24] (bits (pt' i).1)) (apart : ∀ i ∈ l, ∀ j, H' j → bits (pt' j).1 = bits (pt' i).1 → j = i) :
    Lies H' pt' (programAll L (l.map pt')) L' := by
  have old y : (∀ j, H j → y ≠ bits (pt' j).1) → L y = L' y := fun u => k.off y fun j h => (same j h).1 ▸ u j h
  refine ⟨fun y u => ?_, fun i m => ?_, fun i j a b c => ?_⟩
  · rw [program_off _ (by simp only [ins, List.map_map, List.mem_map]; rintro ⟨j, m, rfl⟩; exact u j ((e j).2 (.inr m)) rfl), old y fun j h => u j ((e j).2 (.inl h))]
  · obtain h | h := (e i).1 m
    · rw [program_off _ (by simp only [ins, List.map_map, List.mem_map]; rintro ⟨j, a, c⟩; exact (same i h).2 (apart j a i m c.symm ▸ a)), (same i h).1]; exact k.set i h
    · exact ⟨use i h, by rw [program_at l _ h fun j a => apart i h j ((e j).2 (.inr a)), old _ fun j a c => (same j a).2 (apart i h j ((e j).2 (.inl a)) c.symm ▸ h)]⟩
  · obtain u | u := (e i).1 a; swap; · exact (apart i u j b c.symm).symm
    obtain v | v := (e j).1 b; swap; · exact apart j v i a c
    exact k.apart i j u v ((same i u).1 ▸ (same j v).1 ▸ c)
theorem lay {l : List ι} (e : ∀ i, H' i ↔ H i ∧ i ∉ l) (sub : ∀ i ∈ l, H i) : Lies H' pt L (programAll L' (l.map pt)) := by
  refine ⟨fun y u => ?_, fun i m => ?_, fun i j a b => k.apart i j ((e i).1 a).1 ((e j).1 b).1⟩
  · by_cases c : ∃ i ∈ l, y = bits (pt i).1
    · obtain ⟨i, m, rfl⟩ := c; rw [program_at l _ m fun j a => k.apart j i (sub j a) (sub i m)]; exact (k.set i (sub i m)).2
    · rw [program_off _ (by simp only [ins, List.map_map, List.mem_map]; rintro ⟨j, m, rfl⟩; exact c ⟨j, m, rfl⟩)]
      exact k.off y fun i h z => by_cases (fun m : i ∈ l => c ⟨i, m, z⟩) fun m => u i ((e i).2 ⟨h, m⟩) z
  · obtain ⟨h, no⟩ := (e i).1 m
    rw [program_off _ (by simp only [ins, List.map_map, List.mem_map]; rintro ⟨j, a, c⟩; exact no (k.apart j i (sub j a) h c ▸ a))]; exact k.set i h
end Lies
theorem batchAt_lt {t i j} (e : batchAt t i = some j) : i < t.length ∧ j < t.count .batch := by
  unfold batchAt at e; split at e <;> cases e
  obtain ⟨lt, u⟩ := List.getElem?_eq_some_iff.1 ‹_›
  refine ⟨lt, ?_⟩
  conv_rhs => rw [← List.take_append_drop i t, List.drop_eq_getElem_cons lt, u]
  simp
theorem batchAt_more (t : List Served) (x) {i} (ne : i ≠ t.length) : batchAt (t ++ [x]) i = batchAt t i := by
  obtain lt | lt := ne.lt_or_gt
  · simp only [batchAt, List.getElem?_append_left lt, List.take_append_of_le_length lt.le]
  · rw [batchAt, batchAt, List.getElem?_eq_none (by simpa using lt), List.getElem?_eq_none lt.le]; rfl
theorem draws_mem {p : PMF α} : ∀ {n z}, z ∈ (draws (List.replicate n p)).support → ∀ x ∈ z, x ∈ p.support
  | 0, _, m => by cases (PMF.mem_support_pure_iff ..).1 m; nofun
  | n + 1, _, m => by
    obtain ⟨_, a, u⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨_, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    exact List.forall_mem_cons.2 ⟨a, draws_mem v⟩
theorem draws_block {β : Type} (p : PMF α) {m a n b : ℕ} (e : m = a + (n + b)) (f : List α → β) : (draws (List.replicate n p)).map f = (draws (List.replicate m p)).map fun y => f ((y.drop a).take n) := by
  simp only [e, List.replicate_add, draws_append, PMF.map_bind, PMF.map_comp, comp_def]
  have each {γ δ : Type} {μ : PMF γ} {k k' : γ → PMF δ} (e : ∀ x ∈ μ.support, k x = k' x) : μ.bind k = μ.bind k' := ProofService.bind_congr_support _ e
  refine Eq.symm ((each (k' := fun _ => (draws (List.replicate n p)).map f) fun u m => each (k' := PMF.pure ∘ f) fun v m' => ?_).trans (PMF.bind_const ..))
  have := draws_length m; have := draws_length m'
  rw [show (fun x => f (((u ++ (v ++ x)).drop a).take n)) = fun _ => f v from funext fun x => by simp_all]; exact PMF.map_const ..
theorem mem_cutTo {ask n s} : s ∈ cutTo ask (List.range n) ↔ s < n ∧ ∀ x ∈ ask, x = s := by
  obtain _ | x := ask <;> simp [cutTo]
  by_cases c : x < n <;> simp [c] <;> omega
theorem cutTo_map {β : Type} (ask) (f : α → β) (l : List α) : cutTo ask (l.map f) = (cutTo ask l).map f := by obtain _ | x := ask <;> simp [cutTo, Option.toList_map]
/-- Where a batch is told, so is its bit check. -/
def Paired {Mode B : Type} (leak : VerifiableInference.Batch Mode → PMF (Option A × Option B)) : Prop := ∀ batch, ∀ told ∈ (leak batch).support, told.1.isSome → told.2.isSome
theorem Paired.withLinks {Mode B : Type} (leak : VerifiableInference.Batch Mode → PMF (A × B)) : Paired (leakWithLinks leak) := by
  rintro ⟨_ | m, l⟩ t s
  · cases (PMF.mem_support_pure_iff ..).1 s; exact id
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 s; exact id
variable (most : ℕ) (small : ∀ mode, (protocol mode).slots ≤ most)
def Behind (count n : ℕ) (z : List Bytes) (t : List Served) (kept : List (Option (List Report))) (a b : List (Draft (Σ mode, (protocol mode).Outcome) × Option (List Bytes))) (files : ℕ → ℕ → Option Bytes) (L L' : Table) : Prop :=
  (kept.length = t.length ∧ a.length = t.count .batch ∧ b.map (·.1) = a.map (·.1) ∧ z.length = t.length * most ∧ t.length + n = count) ∧ ∃ (live : ℕ → ℕ) (g : ℕ × ℕ → Bytes × Bytes × Digest),
    Lies (fun x => x.2 < live x.1 ∧ files x.1 x.2 = none) (g · |>.2) L L' ∧ (∀ i s, ∀ f ∈ files i s, s < live i ∧ f = (g (i, s)).1) ∧ (∀ i, batchAt t i = none → live i = 0) ∧
    ∀ i, ∀ j ∈ batchAt t i, ∃ d reports, a[j]? = some (d, some ((List.range (live i)).map fun s => (g (i, s)).1)) ∧ live i = (protocol d.outcome.1).slots ∧ kept[i]? = some (some reports) ∧
      ∀ s < live i, files i s = none → (z.getD (i * most + s) []).length = 32 ∧ g (i, s) = honest.drafter.open d (z.getD (i * most + s) []) s (reports[s]?.bind honest.verdictOf)
variable {honest most} {count n : ℕ} {z : List Bytes} {t : List Served} {kept : List (Option (List Report))} {a b : List (Draft (Σ mode, (protocol mode).Outcome) × Option (List Bytes))} {files : ℕ → ℕ → Option Bytes} {L L' : Table}
include small in
theorem Behind.hidden {live : ℕ → ℕ} {g : ℕ × ℕ → Bytes × Bytes × Digest} (long : z.length = t.length * most) (none' : ∀ i, batchAt t i = none → live i = 0)
    (some' : ∀ i, ∀ j ∈ batchAt t i, ∃ d reports, a[j]? = some (d, some ((List.range (live i)).map fun s => (g (i, s)).1)) ∧ live i = (protocol d.outcome.1).slots ∧ kept[i]? = some (some reports) ∧
      ∀ s < live i, files i s = none → (z.getD (i * most + s) []).length = 32 ∧ g (i, s) = honest.drafter.open d (z.getD (i * most + s) []) s (reports[s]?.bind honest.verdictOf))
    (x : ℕ × ℕ) (m : x.2 < live x.1 ∧ files x.1 x.2 = none) : x.1 < t.length ∧ ∃ salt ∈ z, salt.length = 32 ∧ salt ∈ Hit (bits (g x).2.1) := by
  cases e : batchAt t x.1; · exact absurd (none' _ e ▸ m.1) (Nat.not_lt_zero _)
  obtain ⟨d, r, -, u, -, v⟩ := some' _ _ e; obtain ⟨w, w'⟩ := v _ m.1 m.2; have lt := (batchAt_lt e).1
  have : x.1 * most + x.2 < z.length := by have := small d.outcome.1; have := Nat.mul_le_mul_right most (Nat.succ_le_of_lt lt); rw [Nat.succ_mul] at this; omega
  exact ⟨lt, _, by rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem _, w, by rw [show g x = _ from w']; exact ⟨⟨24, .head _, _, rfl⟩, 24, _, rfl⟩⟩
theorem Behind.idle (k : Behind honest most count (n + 1) z t kept a b files L L') {x} (no : x ≠ .batch) (told) {y : List Bytes} (l : y.length = most) (small : ∀ mode, (protocol mode).slots ≤ most) :
    Behind honest most count n (z ++ y) (t ++ [x]) (kept ++ [told]) a b files L L' := by
  obtain ⟨⟨c₁, c₂, c₃, c₄, c₅⟩, live, g, lies, seen, none', some'⟩ := k
  have last : batchAt (t ++ [x]) t.length = none := by simp [batchAt, no]
  refine ⟨⟨by simp [c₁], by simp [c₂, List.count_singleton, no], c₃, by simp [c₄, l, add_mul], by simp; omega⟩, live, g, lies, seen, fun i e => none' i ?_, fun i j e => ?_⟩
  · by_cases c : i = t.length
    · rw [c, batchAt, List.getElem?_eq_none le_rfl]; rfl
    · rwa [batchAt_more _ _ c] at e
  · have c : i ≠ t.length := by rintro rfl; rw [last] at e; cases e
    rw [batchAt_more _ _ c] at e; obtain ⟨d, r, u, v, w, s⟩ := some' i j e; have lt := (batchAt_lt e).1
    refine ⟨d, r, u, v, (List.getElem?_append_left (c₁ ▸ lt)).trans w, fun slot m f => ?_⟩
    have : i * most + slot < z.length := by have := small d.outcome.1; have := Nat.mul_le_mul_right most (Nat.succ_le_of_lt lt); rw [Nat.succ_mul] at this; omega
    rw [List.getD_append _ _ _ _ this]; exact s slot m f
include small in
theorem Behind.batch (k : Behind honest most count (n + 1) z t kept a b files L L') (d reports x') {y : List Bytes} (l : y.length = most) (new : New z y) (long : ∀ s ∈ y, s.length = 32) :
    let o slot := honest.drafter.open d (y.getD slot []) slot (reports[slot]?.bind honest.verdictOf); let all := List.range (protocol d.outcome.1).slots
    Behind honest most count n (z ++ y) (t ++ [.batch]) (kept ++ [some reports]) (a ++ [(d, some (all.map (o · |>.1)))]) (b ++ [(d, x')]) files (programAll L (all.map (o · |>.2))) L' := by
  intro o all
  obtain ⟨⟨c₁, c₂, c₃, c₄, c₅⟩, live, g, lies, seen, none', some'⟩ := k
  have dead : live t.length = 0 := none' _ (by rw [batchAt, List.getElem?_eq_none le_rfl]; rfl)
  have shut s : files t.length s = none := Option.eq_none_iff_forall_ne_some.2 fun f e => absurd (dead ▸ (seen _ _ f e).1) (Nat.not_lt_zero _)
  let live' := update live t.length (protocol d.outcome.1).slots; let g' (x : ℕ × ℕ) := if x.1 = t.length then o x.2 else g x
  have old := Behind.hidden small c₄ none' some'
  have few := small d.outcome.1
  have salt s (lt : s < (protocol d.outcome.1).slots) : y.getD s [] ∈ y ∧ y.getD s [] ∈ Hit (bits (g' (t.length, s)).2.1) :=
    ⟨by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _, by simp only [g', if_true]; exact ⟨⟨24, .head _, _, rfl⟩, 24, _, rfl⟩⟩
  refine ⟨⟨by simp [c₁], by simp [c₂], by simp [c₃], by simp [c₄, l, add_mul], by simp; omega⟩, live', g', ?_, fun i s f e => ?_, fun i e => ?_, fun i j e => ?_⟩
  · rw [show all.map (o · |>.2) = (all.map (t.length, ·)).map (g' · |>.2) by simp [g']]
    refine lies.more (fun x => ?_) (fun x m => ⟨by simp [g', (old x m).1.ne], by simp; exact fun _ _ e => (old x m).1.ne (e ▸ rfl)⟩) (List.forall_mem_map.2 fun s m => (salt s (List.mem_range.1 m)).2.1) (List.forall_mem_map.2 fun s m ⟨i, s'⟩ h e => ?_)
    · obtain ⟨i, s⟩ := x; by_cases c : i = t.length
      · subst c; simp [live', dead, shut, all]
      · simp [live', c, Ne.symm c]
    have u := salt s (List.mem_range.1 m)
    by_cases c : i = t.length
    · subst c; have lt : s' < (protocol d.outcome.1).slots := by simpa [live'] using h.1
      have v := salt s' lt; have := Heads.one v.2.2 (e ▸ u.2.2) ((long _ v.1).trans (long _ u.1).symm)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by have := List.mem_range.1 m; omega)] at this
      exact congrArg _ ((List.Nodup.getElem_inj_iff new.1).1 this)
    · obtain ⟨-, w, m', len, hit⟩ := old (i, s') (by simpa [live', c] using h)
      simp only [g', if_neg c] at e
      exact absurd (Heads.one hit.2 (by rw [e]; simpa only [g'] using u.2.2) (len.trans (long _ u.1).symm) ▸ m') (new.2 _ u.1)
  · have c : i ≠ t.length := by rintro rfl; rw [shut] at e; cases e
    simpa [live', g', c] using seen i s f e
  · have c : i ≠ t.length := by rintro rfl; simp [batchAt] at e
    rw [batchAt_more _ _ c] at e; simpa [live', c] using none' i e
  by_cases c : i = t.length
  · subst c; obtain rfl : a.length = j := by simpa [batchAt, c₂] using e
    refine ⟨d, reports, by simp [live', g', all], by simp [live'], by simp [← c₁], fun s m _ => ?_⟩
    have lt : s < (protocol d.outcome.1).slots := by simpa [live'] using m
    rw [← c₄, List.getD_append_right _ _ _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    exact ⟨long _ (salt s lt).1, if_pos rfl⟩
  · rw [batchAt_more _ _ c] at e; obtain ⟨d', r, u, v, w, s⟩ := some' i j e; have lt := batchAt_lt e
    refine ⟨d', r, by simpa [live', g', c, List.getElem?_append_left (c₂ ▸ lt.2)] using u, by simpa [live', c] using v, (List.getElem?_append_left (c₁ ▸ lt.1)).trans w, fun slot m f => ?_⟩
    replace m : slot < live i := by simpa [live', c] using m
    have : i * most + slot < z.length := by have := small d'.outcome.1; have := Nat.mul_le_mul_right most (Nat.succ_le_of_lt lt.1); rw [Nat.succ_mul] at this; omega
    rw [List.getD_append _ _ _ _ this]; simpa only [g', if_neg c] using s slot m f
theorem Behind.tables {M M'} (k : Behind honest most count n z t kept a b files L L') (e : ∀ H pt, Lies (ι := ℕ × ℕ) H pt L L' → (∀ x, H x → ∃ salt ∈ z, salt ∈ Hit (bits (pt x).1)) → Lies H pt M M') (small : ∀ mode, (protocol mode).slots ≤ most) :
    Behind honest most count n z t kept a b files M M' :=
  let ⟨c, live, g, lies, seen, none', some'⟩ := k; ⟨c, live, g, e _ _ lies fun x m => let ⟨_, s, u, _, v⟩ := Behind.hidden small c.2.2.2.1 none' some' x m; ⟨s, u, v⟩, seen, none', some'⟩
include small in
theorem Behind.part (k : Behind honest most count n z t kept a b files L L') {i j ask} {y w : List Bytes} (e : batchAt t i = some j) (lw : w.length = z.length) : ∃ d reports whole x', a[j]? = some (d, some whole) ∧ b[j]? = some (d, x') ∧ kept[i]? = some (some reports) ∧
    let slots := cutTo ask (List.range (protocol d.outcome.1).slots); let opened slot := honest.drafter.open d (((y.drop (i * most)).take (protocol d.outcome.1).slots).getD slot []) slot ((cutTo ask reports)[ask.elim slot fun _ => 0]?.bind honest.verdictOf)
    let file slot := (files i slot).getD (opened slot).1
    (∀ p, z.getD p [] = if ∃ s ∈ slots, files i s = none ∧ p = i * most + s then y.getD p [] else w.getD p []) → cutTo ask whole = slots.map file ∧
      Behind honest most count n w t kept a b (update files i fun slot => if slot ∈ slots then some (file slot) else files i slot) L (programAll L' ((slots.filter (files i · = none)).map (opened · |>.2))) := by
  obtain ⟨⟨c₁, c₂, c₃, c₄, c₅⟩, live, g, lies, seen, none', some'⟩ := k
  obtain ⟨d, r, u, v, kk, hid⟩ := some' i j e
  obtain ⟨⟨_, x'⟩, u', ⟨⟩⟩ : ∃ q, b[j]? = some q ∧ q.1 = d := by simpa [u] using congrArg (·[j]?) c₃
  refine ⟨_, r, _, x', u, u', kk, ?_⟩
  intro slots opened file mix
  have same s (m : s ∈ slots) (f : files i s = none) : opened s = g (i, s) := by
    obtain ⟨lt, one⟩ := mem_cutTo.1 m
    rw [(hid s (v ▸ lt) f).2, mix, if_pos ⟨s, m, f, rfl⟩]
    refine congrArg₂ (honest.drafter.open _ · s <| Option.bind · _) (by simp [List.getD_eq_getElem?_getD, lt]) ?_
    obtain _ | x := ask; · rfl
    obtain rfl := one x rfl; simp only [cutTo, Option.elim]; cases r[x]? <;> rfl
  have got s (m : s ∈ slots) : file s = (g (i, s)).1 := by
    cases f : files i s; · simp only [file, f, same s m f, Option.getD_none]
    · simp only [file, f, (seen _ _ _ f).2, Option.getD_some]
  have now k s : update files i (fun slot => if slot ∈ slots then some (file slot) else files i slot) k s = none ↔ files k s = none ∧ ¬(k = i ∧ s ∈ slots) := by
    by_cases c : k = i; · subst c; by_cases m : s ∈ slots <;> simp [m]
    · simp [c]
  refine ⟨by rw [cutTo_map, v]; exact List.map_congr_left fun s m => (got s m).symm, ⟨c₁, c₂, c₃, lw.trans c₄, c₅⟩, live, g, ?_, fun k s f m => ?_, none', fun k j' e' => ?_⟩
  · rw [show (slots.filter (files i · = none)).map (opened · |>.2) = ((slots.filter (files i · = none)).map (i, ·)).map (g · |>.2) from
      (List.map_congr_left fun s m => by rw [same s (List.mem_filter.1 m).1 (by simpa using (List.mem_filter.1 m).2)]; rfl).trans List.map_map.symm]
    refine lies.lay (fun ⟨k, s⟩ => ?_) (List.forall_mem_map.2 fun s m => ⟨v ▸ (mem_cutTo.1 (List.mem_filter.1 m).1).1, by simpa using (List.mem_filter.1 m).2⟩)
    simp only [now, List.mem_map, List.mem_filter, Prod.mk.injEq, decide_eq_true_eq]
    exact ⟨fun ⟨x, y, z⟩ => ⟨⟨x, y⟩, fun ⟨_, m, p, q⟩ => z ⟨p.symm, q ▸ m.1⟩⟩, fun ⟨⟨x, y⟩, z⟩ => ⟨x, y, fun ⟨p, q⟩ => z ⟨s, ⟨q, p ▸ y⟩, p.symm, rfl⟩⟩⟩
  · by_cases c : k = i ∧ s ∈ slots
    · obtain ⟨rfl, c⟩ := c; simp only [update_self, if_pos c, Option.mem_def, Option.some.injEq] at m; exact ⟨v ▸ (mem_cutTo.1 c).1, m ▸ got s c⟩
    refine seen k s f ?_
    by_cases c' : k = i; · subst c'; simpa only [update_self, if_neg fun x => c ⟨rfl, x⟩] using m
    · simpa only [update_of_ne c'] using m
  obtain ⟨d', r', p, q, kk', hid'⟩ := some' k j' e'
  refine ⟨d', r', p, q, kk', fun s lt f => ?_⟩
  obtain ⟨f, no⟩ := (now k s).1 f
  rw [← show z.getD (k * most + s) [] = w.getD (k * most + s) [] from (mix _).trans (if_neg ?_)]; · exact hid' s lt f
  rintro ⟨s', m, -, c⟩
  have l₁ : s < most := (q ▸ lt).trans_le (small _); have l₂ : s' < most := (mem_cutTo.1 m).1.trans_le (small _)
  obtain rfl : k = i := by have := congrArg (· / most) c; simpa [Nat.add_div_left, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt l₁), Nat.div_eq_of_lt l₁, Nat.div_eq_of_lt l₂] using this
  exact no ⟨rfl, (Nat.add_left_cancel c) ▸ m⟩
variable (honest most)
set_option maxHeartbeats 800000 in
noncomputable def ajar (leak count) (paired : Paired leak) : Ajar (eagerWorld (I := (proofsOnly T.Mode (List ProofFiles) Report).withLinks _) () slotPart (((honest.linkingSimulator later table).within budget).world leak count))
    ((honest.slotsSimulator later table budget).perAsk.world (slotLeak leak) count) (lawOf (drawBytes 32)) [] Hit count most where
  Ahead n z σ τ := τ.1.1.1 = σ.1.1.1 ∧ τ.1.1.2.2.1 = σ.1.1.2.2.1 ∧ τ.2 = σ.1.2.map (fun told ask => told.map (cutTo ask)) ∧ σ.2 = σ.1.1.1.length ∧
    Behind honest most count n z σ.1.1.1 σ.1.2 σ.1.1.2.2.2 τ.1.1.2.2.2 τ.1.2 σ.1.1.2.1 τ.1.1.2.1
  made τ := τ.1.1.1.length * most
  long n z σ τ r := by obtain ⟨⟨-, -, -, c, d⟩, -⟩ := r.2.2.2.2; exact ⟨r.1 ▸ c, by rw [c, ← d, add_mul]⟩
  start := .of (.map (R := fun a b => a = b ∧ a.2.2.1 = [] ∧ a.2.2.2.2.2 = []) (.map (R := fun a b => a = b ∧ a.2.2.2.2 = []) (.both fun _ => .pure ⟨rfl, rfl⟩) fun _ _ r => r.1 ▸ ⟨rfl, rfl, r.2⟩) <| by
    rintro ⟨_, _, _, _, _, _⟩ _ ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, (Nat.zero_mul _).symm, Nat.zero_add _⟩, fun _ => 0, fun _ => ([], [], default), ⟨fun _ _ => rfl, nofun, nofun⟩, nofun, fun _ _ => rfl, nofun⟩) (PMF.map_comp ..) (PMF.map_comp ..)
  draw := rfl
  query n z σ τ y r u := by
    obtain ⟨c, live, g, lies, seen, none', some'⟩ := r.2.2.2.2
    refine .of ((lies.answer (y := y) fun x m e => ?_).map fun _ _ e => by exact ⟨e.1, r.1, r.2.1, r.2.2.1, r.2.2.2.1, c, live, g, e.2, seen, none', some'⟩)
      ((congrArg (PMF.map _) ((PMF.map_comp ..).trans (PMF.map_comp ..))).trans (PMF.map_comp ..)) ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..)))
    obtain ⟨-, s, a, -, b⟩ := Behind.hidden small c.2.2.2.1 none' some' x m; exact u s a (e ▸ b)
  part := by
    rintro ⟨⟨⟨t, L', k, b⟩, files⟩, kept'⟩ i ask
    by_cases yes : ∃ j d x f r', batchAt t i = some j ∧ b[j]? = some (d, x) ∧ kept'[i]? = some f ∧ f ask = some r'
    · obtain ⟨j, d, x, f, r', e, e₁, e₂, e₃⟩ := yes
      let n' := (protocol d.outcome.1).slots; let slots := cutTo ask (List.range n')
      let opened (y : List Bytes) slot := honest.drafter.open d (y.getD slot []) slot (r'[ask.elim slot fun _ => 0]?.bind honest.verdictOf); let file y slot := (files i slot).getD (opened y slot).1
      obtain ⟨rest, room⟩ : ∃ rest, t.length * most = i * most + (n' + rest) := by
        have := small d.outcome.1; have := Nat.mul_le_mul_right most (Nat.succ_le_of_lt (batchAt_lt e).1); rw [Nat.succ_mul] at this; exact ⟨t.length * most - (i * most + n'), by omega⟩
      refine ⟨fun p => ∃ s ∈ slots, files i s = none ∧ p = i * most + s, _, .trans ?_ (draws_block _ room fun y => (some (d.files, slots.map (file y), r'),
        ((t, programAll L' ((slots.filter (files i · = none)).map (opened y · |>.2)), k, b), update files i fun slot => if slot ∈ slots then some (file y slot) else files i slot), kept')), ?_⟩
      · simp only [ServiceSimulator.world, ServiceSimulator.perAsk, Honest.slotsSimulator, e, e₂, e₃, Option.bind_some, e₁]
        erw [salts_law honest d L']
        simp only [PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]; rfl
      rintro n z ⟨⟨⟨_, L, _, a⟩, kept⟩, s⟩ y w ⟨⟨⟩, ⟨⟩, ⟨⟩, v₀, u⟩ lw mix
      obtain ⟨d', reports, whole, x', f₁, f₂, f₃, k'⟩ := u.part small (ask := ask) (y := y) e lw
      cases e₁.symm.trans f₂
      obtain rfl : cutTo ask reports = r' := by
        simp only [List.getElem?_map, show kept[i]? = _ from f₃, Option.map_some, Option.some.injEq] at e₂; subst e₂; exact Option.some.inj e₃
      obtain ⟨cuts, k'⟩ := k' fun p => by convert mix p
      refine ⟨(((t, L, k, a), kept), s), ?_, rfl, rfl, rfl, v₀, k'⟩
      simp only [eagerWorld, ServiceSimulator.world, LinkingSimulator.within, show kept[i]? = _ from f₃, e, Honest.linkingSimulator, LinkingDrafter.simulator, Drafter.simulatorFrom, Drafter.simulator, show a[j]? = _ from f₁, pure, PMF.pure_map]
      exact congrArg (fun l => PMF.pure (some (d.files, l, _), _)) cuts
    refine ⟨fun _ => False, fun _ => (none, ((t, L', k, b), files), kept'), .trans ?_ (PMF.map_const ..).symm, ?_⟩
    · simp only [ServiceSimulator.world, ServiceSimulator.perAsk, Honest.slotsSimulator]
      split; · rfl
      split; swap; · exact PMF.pure_map ..
      obtain ⟨j, e, e'⟩ := Option.bind_eq_some_iff.1 ‹Option.bind _ _ = _›
      exact absurd ⟨j, _, _, _, _, e, e', ‹_›, ‹_›⟩ yes
    rintro n z ⟨⟨⟨_, L, _, a⟩, kept⟩, s⟩ y w ⟨⟨⟩, ⟨⟩, ⟨⟩, v₀, u⟩ lw mix
    obtain rfl : z = w := List.ext_getElem lw.symm fun j p q => by simpa [p, q] using mix j
    refine ⟨(((t, L, k, a), kept), s), ?_, rfl, rfl, rfl, v₀, u⟩
    cases e : batchAt t i
    · simp only [eagerWorld, ServiceSimulator.world, LinkingSimulator.within, e]
      split <;> simp only [pure, PMF.pure_map] <;> rfl
    obtain ⟨d', reports, whole, x', f₁, f₂, f₃, -⟩ := u.part small (ask := ask) (y := y) e lw
    exact absurd ⟨_, _, _, _, _, e, f₂, List.getElem?_map.trans (congrArg _ f₃), rfl⟩ yes
  batch := by
    rintro ⟨⟨⟨t, L', ⟨c, r⟩, b⟩, files⟩, kept'⟩ ⟨move, members⟩ n z ⟨⟨⟨_, L, _, a⟩, kept⟩, s⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, v₀, u⟩
    dsimp only at u v₀; subst v₀
    simp only [eagerWorld, ServiceSimulator.world, ServiceSimulator.perAsk, Honest.slotsSimulator, slotLeak, LinkingSimulator.within, bind, pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, comp_def]
    refine (supported _).bind ?_
    rintro ⟨now, told⟩ _ ⟨rfl, leaked⟩
    replace leaked := paired _ _ leaked
    obtain ⟨c₀, live, g, lies, rest⟩ := id u
    refine Over.bind (R := fun x y => (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2.2.1 = y.2.2.2.2.1) ∧ Lies (fun x => x.2 < live x.1 ∧ files x.1 x.2 = none) (g · |>.2) x.2.2.2.1 y.2.2.2.1 ∧
      (((∃ f, x.1 = some (.inl f)) ∧ x.2.2.1 = t ++ [.batch] ∧ (∃ d, x.2.2.2.2.2 = a ++ [(d, none)] ∧ y.2.2.2.2.2 = b ++ [(d, none)]) ∧ now.isSome) ∨
        (∀ f, x.1 ≠ some (.inl f)) ∧ (∃ e ≠ .batch, x.2.2.1 = t ++ [e]) ∧ x.2.2.2.2.2 = a ∧ y.2.2.2.2.2 = b)) ?_ ?_
    · split; swap; · exact .pure ⟨⟨rfl, rfl, rfl, rfl⟩, lies, .inr ⟨nofun, ⟨.refused, nofun, rfl⟩, rfl, rfl⟩⟩
      split
      · refine .of ((lies.blind (a := (honest.linkingDrafter later).draft (c, r) _) (by cases c <;> exact asks_unasked _)).bind ?_) (PMF.bind_bind ..) (PMF.bind_bind ..)
        rintro ⟨d, _⟩ ⟨_, _⟩ ⟨⟨⟩, w⟩
        refine .of (.pure ?_) (PMF.pure_bind ..) (PMF.pure_bind ..)
        refine ⟨⟨rfl, rfl, rfl, rfl⟩, w.other (l := [6, 23]) fun y m => ?_, .inl ⟨⟨_, rfl⟩, rfl, ⟨d, rfl, rfl⟩, by rw [‹now = some _›]; rfl⟩⟩
        obtain ⟨_, m', rfl⟩ := List.mem_map.1 m; clear m; obtain ⟨slot, -, m⟩ := List.mem_flatMap.1 m'
        generalize e : List.lookup slot _ = o at m
        obtain _ | _ | o := o; iterate 2 cases m
        obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
        obtain ⟨⟨⟨q, p⟩, s⟩, -, e⟩ := List.mem_map.1 (e ▸ List.mem_append_right _ (.head _) :)
        have k := (seat_points (honest.linkingDrafter later).toDrafter ‹T.Mode› (s.1 + 1) d s (q, p)).2
        simp only [seatAt, if_pos (Nat.lt_succ_self _), (Prod.mk.inj e).2] at k
        exact (k _ (List.mem_map_of_mem m)).1
      · refine .of ((lies.blind (a := (honest.linkingDrafter later).link (c, r) _) (asks_map _ (asks_unasked _))).bind ?_) (PMF.bind_map ..) (PMF.bind_map ..)
        rintro ⟨d, _⟩ ⟨_, _⟩ ⟨⟨⟩, w⟩
        exact .pure ⟨⟨rfl, rfl, rfl, rfl⟩, w, .inr ⟨nofun, ⟨.link, nofun, rfl⟩, rfl, rfl⟩⟩
    rintro ⟨file, package, t', M, k, a'⟩ ⟨_, _, _, M', _, b'⟩ ⟨⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, w, cases⟩
    dsimp only at *
    replace u : Behind honest most count (n + 1) z t kept a b files M M' := ⟨c₀, live, g, w, rest⟩
    rw [← c₀.1, List.getElem?_concat_length, c₀.1]
    obtain ⟨⟨f, rfl⟩, rfl, ⟨d, rfl, rfl⟩, yes⟩ | ⟨no, ⟨e, ne, rfl⟩, rfl, rfl⟩ := cases; swap
    · rw [show batchAt (t ++ [e]) t.length = none by simp [batchAt, ne]]; simp only [PMF.pure_map]
      split; · exact absurd rfl (no _)
      rw [PMF.pure_bind]
      exact .of ((supported _).bind fun x _ ⟨e, m⟩ => e ▸ .pure fun _ => ⟨rfl, rfl, rfl, by simp, by simp, u.idle ne _ (by simpa using draws_length m) small⟩) (PMF.bind_const ..).symm rfl
    rw [show batchAt (t ++ [.batch]) t.length = some a.length by simp [batchAt, c₀.2.1]]
    obtain _ | reports := told; · cases leaked yes
    simp only [List.getLast?_concat, Honest.linkingSimulator, LinkingDrafter.simulator, Drafter.simulatorFrom, Drafter.simulator, List.getElem?_concat_length]
    erw [salts_law honest d M, salts_law honest d M']
    simp only [bind, pure, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def, PMF.pure_bind, PMF.pure_map]
    refine .both fun names => ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (small d.outcome.1)
    refine unused fun _ => ?_
    conv => enter [2]; rw [hj, List.replicate_add, draws_append, PMF.map_bind]
    refine (supported _).bind ?_
    rintro x _ ⟨rfl, mx⟩
    rw [PMF.map_comp]
    refine .of ((supported _).bind fun y _ ⟨e, my⟩ => e ▸ .pure fun new => ?_) (PMF.bind_const ..).symm rfl
    have lx := draws_length mx; have ly := draws_length my; rw [List.length_replicate] at lx ly
    have k' := u.batch small d reports none (y := x ++ y) (by rw [List.length_append]; omega) new (List.forall_mem_append.2 ⟨fun s m => Twin.drawBytes_length (draws_mem mx s m), fun s m => Twin.drawBytes_length (draws_mem my s m)⟩)
    have e {β} (f : Bytes × Bytes × Digest → β) : (List.range (protocol d.outcome.1).slots).map (fun slot => f (honest.drafter.open d ((x ++ y).getD slot []) slot (reports[slot]?.bind honest.verdictOf))) =
        ((List.range (protocol d.outcome.1).slots).map fun slot => honest.drafter.open d (x.getD slot []) slot (reports[slot]?.bind honest.verdictOf)).map f :=
      (List.map_congr_left fun s m => by rw [List.getD_append _ _ _ _ (lx ▸ List.mem_range.1 m)]; rfl).trans List.map_map.symm
    dsimp only at k'; rw [e (·.1), e (·.2)] at k'
    have app T p q : programAll T (p ++ q) = programAll (programAll T p) q := List.foldl_append
    refine ⟨rfl, rfl, rfl, by simp, by simp, ?_⟩
    dsimp only [comp]; rw [app, List.set_append_right _ _ le_rfl, Nat.sub_self]
    exact k'.tables (fun _ _ l _ => l.other (l := [26]) (by simp only [ins, List.forall_mem_map]; exact fun _ _ => ⟨26, .head _, _, rfl⟩)) small
omit small in
def steadySlots : Consistent (honest.slotsSimulator later table budget) := by
  let all := Consistent.within (simulator := honest.linkingSimulator later table) (Twin2.consistentAt (honest.linkingDrafter later).toDrafter table (fun mode => (protocol mode).slots) (protocol honest.first).slots)
    (fun state number made mem => let ⟨x, hx, e⟩ := (PMF.mem_support_map_iff _ _ _).mp mem; e ▸ answeredBy_within Table.answer id Table.answer_within _ _ x hx) budget
  refine ⟨fun σ => all.known σ.1, fun σ x d e => (congrArg (PMF.map _) (all.again _ _ _ e)).trans (PMF.pure_map ..), fun σ x r u => ?_, fun σ x r u => ?_, fun s m l now r u => ?_, ?_⟩
  · obtain ⟨y, w, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact all.learns _ _ _ w
  · obtain ⟨y, w, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact all.query _ _ _ w
  · obtain ⟨⟨_, _, _, _, _, _⟩, v, u⟩ := (PMF.mem_support_bind_iff ..).1 u
    refine (all.batch _ _ _ _ _ v).trans ?_
    dsimp only at u; split at u
    · obtain ⟨y, w, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
      exact (answeredBy_within Table.answer id Table.answer_within _ _ y w).trans (within_programAll _ _)
    · exact (PMF.mem_support_pure_iff ..).1 u ▸ .refl _
  rintro ⟨⟨_, _, _, _⟩, _⟩ _ _ _ r u
  simp only [Honest.slotsSimulator] at u; split at u
  · obtain ⟨y, w, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    exact (answeredBy_within Table.answer id Table.answer_within _ _ y w).trans (within_programAll _ _)
  · exact (PMF.mem_support_pure_iff ..).1 u ▸ .refl _
include small in
/-- **An ask tells the reports that it shows alone**, at any time and beside whole bit checks. -/
theorem hides_bySlot {values s leak parts} {limits : Limits (Option T.Mode)} {ε} (still : Service.Still s) (paired : Paired leak)
    (zk : ZeroKnowledgeAtValuesBy values ((honest.linkingSimulator later table).within budget) s leak { limits with parts := parts + limits.batches } ε) :
    ZeroKnowledgeAtValuesBy values (honest.slotsSimulator later table budget).perAsk (s.asking () slotPart) (slotLeak leak) { limits with parts }
      (ε + (limits.queries + limits.batches * most : ℕ) * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) :=
  let k := steadySlots honest later table budget; asked hit_rare (fun a => Twin.drawBytes_le fun s u s' v _ _ => u.trans v.symm) _ _ still zk (fun n _ => ajar honest later table budget most small leak n paired) { k with part _ _ _ _ := k.part _ _ _ _ }
omit small in
theorem still (x) : ((honest.linkingService later x).within budget).Still := by
  rintro ⟨t, σ⟩ i ⟨⟩
  simp only [LinkingService.within]; cases batchAt t i; exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
end OwnSlot
end FlashProve.Compiler
