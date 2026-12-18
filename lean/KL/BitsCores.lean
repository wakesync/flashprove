-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BitsCores.lean: the compiler's simulators can open slot by slot: on one copy, with links, as programs, and for copies on common masters. After KL/LaterCompiled and KL/AskKits. -/
import KL.BitsLifts
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Prob Later OwnSlot Function Star
variable {Report : Type}
/-- The opening of a slot, with the bits that it shows. -/
def openingAt (all : ProofFiles × List Bytes × List Report) (slot : ℕ) : Option (Bytes × Option Report) := all.2.1[slot]?.map (·, all.2.2[slot]?)
/-- The slot of a client that has a proof. -/
def seatOf (package : ℕ × Option Bytes) : Option ℕ := package.2.map fun _ => package.1
abbrev seatInTurn (package : Option (ℕ × Option Bytes)) : Option ℕ := package.bind seatOf
abbrev bitsAt (all : List Report) (slot : ℕ) : Option Report := all[slot]?
abbrev bitsInTurn (all : Option (List Report)) (slot : ℕ) : Option (Option Report) := all.map (·[slot]?)
namespace Bits
local notation "RA" => RandomizedOracleAlgorithm
local notation "Table" => VerifiableInference.Table
local notation "bits" => HashCore.bitsOfBytes
abbrev InOrder (told : Option (List Bool × List ℕ)) : Prop := ∀ now ∈ told, now.2.Pairwise (· ≤ ·)
theorem program_at {ι : Type} {pt : ι → Bytes × Digest} {i} : ∀ (l : List ι) (T : Table), i ∈ l → (∀ j ∈ l, bits (pt j).1 = bits (pt i).1 → j = i) → programAll T (l.map pt) (bits (pt i).1) = (T (bits (pt i).1)).or (some (pt i).2)
  | j :: l, T, m, u => by
    rw [List.map_cons]; show programAll (T.program (bits (pt j).1, (pt j).2)) _ _ = _
    by_cases e : j = i
    · subst e; rw [program_eq, onTop, Table.program, if_pos rfl, Option.or_assoc]; rfl
    · rw [program_at l _ ((List.mem_cons.1 m).resolve_left (e ·.symm)) fun k a => u k (.tail _ a), Table.program, if_neg fun c => e (u j (.head _) c.symm), Option.or_none]
theorem program_off {p y} (T : Table) (n : y ∉ ins p) : programAll T p y = T y := by rw [program_eq, onTop, program_none n, Option.or_none]
/-- The tables differ under the salts Z alone; the first has the points H. -/
structure Under (Z : Set Bytes) (H : Set (Bytes × Bytes × Digest)) (L L' : Table) : Prop where
  off : ∀ y, L y ≠ L' y → ∃ x ∈ Z, x.length = 32 ∧ x ∈ Hit y ∧ ∀ p, (x, p) ∈ H → bits p.1 = y
  set : ∀ e ∈ H, e.1 ∈ Hit (bits e.2.1) ∧ L (bits e.2.1) = (L' (bits e.2.1)).or (some e.2.2)
namespace Under
variable {Z Z' : Set Bytes} {H H' : Set (Bytes × Bytes × Digest)} {L L' : Table}
theorem refl : Under ∅ ∅ L L := ⟨fun _ n => absurd rfl n, nofun⟩
variable (k : Under Z H L L')
include k
theorem mono (a : Z ⊆ Z') (b : H' ⊆ H) : Under Z' H' L L' := ⟨fun y n => let ⟨x, m, u, v, w⟩ := k.off y n; ⟨x, a m, u, v, fun p e => w p (b e)⟩, fun e m => k.set e (b m)⟩
theorem at' {y} (n : ∀ x ∈ Z, x ∉ Hit y) : L y = L' y := by_contra fun c => let ⟨x, m, _, v, _⟩ := k.off y c; n x m v
theorem program {p : BitString × Digest} (e : L p.1 = L' p.1) : Under Z H (L.program p) (L'.program p) := by
  refine ⟨fun y n => k.off y fun c => n (congrArg (Option.or · _) c), fun x m => ⟨(k.set x m).1, ?_⟩⟩
  have := (k.set x m).2; simp only [Table.program]
  split
  · rw [‹bits _ = _›] at this ⊢; rw [← e] at this ⊢; revert this; cases L p.1 <;> intro this; exacts [(nomatch this), rfl]
  · simpa using this
theorem answer {y} (n : ∀ x ∈ Z, x ∉ Hit y) : Over (L.answer y) (L'.answer y) fun a b => a.1 = b.1 ∧ Under Z H a.2 b.2 := (Over.refl _).map fun d _ e => e ▸ ⟨by rw [k.at' n], k.program (p := (y, d)) (k.at' n)⟩
theorem blind {α} {a : RA α} (u : a.AsksOnly (¬ HasUse [6, 23, 24, 26] ·)) : Over (a.answeredBy Table.answer L) (a.answeredBy Table.answer L') fun a b => a.1 = b.1 ∧ Under Z H a.2 b.2 :=
  answered (fun _ _ y r n => r.answer (miss_of n)) a _ _ u k
theorem other {q} (u : ∀ y ∈ ins q, HasUse [6, 23] y) : Under Z H (programAll L q) (programAll L' q) := by
  induction q generalizing L L' with
  | nil => exact k
  | cons p q ih => exact ih (k.program (p := (bits p.1, p.2)) (k.at' fun x _ h => uses h.1 (u _ (.head _)))) fun y m => u y (.tail _ m)
theorem lay {x p} (m : (x, p) ∈ H) : Under (Z \ {x}) H L (programAll L' [p]) := by
  have e : programAll L' [p] = L'.program (bits p.1, p.2) := rfl
  have own := (k.set _ m).2
  refine ⟨fun y n => ?_, fun z u => ⟨(k.set z u).1, ?_⟩⟩
  · have ne : y ≠ bits p.1 := by rintro rfl; exact n (by rw [own, e, Table.program, if_pos rfl])
    obtain ⟨x', a, b, c, d⟩ := k.off y (by rwa [e, Table.program, if_neg ne, Option.or_none] at n)
    exact ⟨x', ⟨a, by rintro rfl; exact ne (d p m).symm⟩, b, c, d⟩
  have := (k.set z u).2; rw [e, Table.program]
  split
  · rw [‹bits _ = _›] at this ⊢; dsimp only at own ⊢; rw [← own, this]; cases L' (bits p.1) <;> rfl
  · simpa using this
theorem more {x : List Bytes} {l : List ℕ} {pt : ℕ → Bytes × Digest} (nodup : x.Nodup) (new : ∀ a ∈ x, a ∉ Z) (long : ∀ a ∈ x, a.length = 32) (hit : ∀ j ∈ l, j < x.length ∧ x.getD j [] ∈ Hit (bits (pt j).1)) :
    Under (Z ∪ {a | a ∈ x}) ({e ∈ H | e.1 ∉ x} ∪ {e | ∃ j ∈ l, e = (x.getD j [], pt j)}) (programAll L (l.map pt)) L' := by
  have mem j (m : j ∈ l) : x.getD j [] ∈ x := by rw [List.getD_eq_getElem _ _ (hit j m).1]; exact List.getElem_mem _
  have one i (a : i ∈ l) j (b : j ∈ l) (e : x.getD j [] = x.getD i []) : j = i := by
    rw [List.getD_eq_getElem _ _ (hit j b).1, List.getD_eq_getElem _ _ (hit i a).1] at e; exact (List.Nodup.getElem_inj_iff nodup).1 e
  refine ⟨fun y n => ?_, ?_⟩
  · by_cases c : y ∈ ins (l.map pt)
    · obtain ⟨_, m', rfl⟩ := List.mem_map.1 c; obtain ⟨j, m, rfl⟩ := List.mem_map.1 m'
      refine ⟨_, .inr (mem j m), long _ (mem j m), (hit j m).2, ?_⟩
      rintro p (u | ⟨i, u, e⟩); exacts [absurd (mem j m) u.2, by rw [(Prod.mk.inj e).2, one i u j m (Prod.mk.inj e).1]]
    obtain ⟨a, m, u, v, w⟩ := k.off y (by rwa [program_off _ c] at n)
    refine ⟨a, .inl m, u, v, ?_⟩
    rintro p (z | ⟨i, z, e⟩); exacts [w p z.1, absurd m (new _ ((Prod.mk.inj e).1 ▸ mem i z))]
  rintro e (m | ⟨j, m, rfl⟩)
  · refine ⟨(k.set e m.1).1, ?_⟩
    have := (k.set e m.1).2; rw [program_eq, onTop, this]; cases L' (bits e.2.1) <;> rfl
  refine ⟨(hit j m).2, ?_⟩
  rw [program_at l _ m fun i a c => one j m i a (Heads.one (c ▸ (hit i a).2.2) (hit j m).2.2 ((long _ (mem i a)).trans (long _ (mem j m)).symm))]
  exact congrArg (Option.or · _) (by_contra fun c => let ⟨a, u, v, w, _⟩ := k.off _ c; new _ (mem j m) (Heads.one w.2 (hit j m).2.2 (v.trans (long _ (mem j m)).symm) ▸ u))
end Under
section
variable {T : ServiceTypes} {G V Secrets : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V} (honest : Honest protocol Secrets Tape Report) {most : ℕ} (small : ∀ mode, (protocol mode).slots ≤ most)
abbrev Drafts := List (Draft (Σ mode, (protocol mode).Outcome) × Option (List Bytes))
/-- One slot of a draft: the opening with its bits, and the point to set. -/
def slotOf (d : Draft (Σ mode, (protocol mode).Outcome)) (slot : ℕ) (told : Option Report) : Option (Bytes → (Bytes × Option Report) × Bytes × Digest) :=
  if slot < (protocol d.outcome.1).slots then some fun x => let o := honest.drafter.open d x slot (told.bind honest.verdictOf); ((o.1, told), o.2) else none
def setting {σ : Type} (set : Bytes × Digest → σ → σ) (f : Option (Bytes → (Bytes × Option Report) × Bytes × Digest)) : Option (Bytes → (Bytes × Option Report) × (σ → σ)) := f.map fun f x => ((f x).1, set (f x).2)
def Sets {σ : Type} (set : Bytes × Digest → σ → σ) (H : Set (Bytes × (σ → σ))) (H₀ : Set (Bytes × Bytes × Digest)) : Prop := ∀ e ∈ H, ∃ p, (e.1, p) ∈ H₀ ∧ e.2 = set p
include small in
theorem opened {σ : Type} {set : Bytes × Digest → σ → σ} (d reports) (U : Table) : let n := (protocol d.outcome.1).slots; let all (z : ℕ → Bytes) := (List.range n).map fun slot => honest.drafter.open d (z slot) slot (reports[slot]?.bind honest.verdictOf)
    Over ((honest.drafter.salts d).answeredBy Table.answer U) (draws (List.replicate (most + most) salt)) fun u x => u.2 = U ∧ ∀ Z H H₀ L L', Under Z H₀ L L' → Sets set H H₀ → Unused most Z x →
      (∀ s, openingAt (d.files, (all u.1.1).map (·.1), reports) s = (setting set (slotOf honest d s reports[s]?)).map (· (x.getD s []) |>.1)) ∧ ∃ H₁, Under (Z ∪ {a | a ∈ x}) H₁ (programAll L ((all u.1.1).map (·.2) ++ u.1.2)) L' ∧
        Sets set ({e ∈ H | e.1 ∉ x} ∪ {e | ∃ s, ∃ f ∈ setting set (slotOf honest d s reports[s]?), e = (x.getD s [], (f (x.getD s [])).2)}) H₁ := by
  intro n all
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (small d.outcome.1)
  have cut : draws (List.replicate n salt) = (draws (List.replicate most salt)).map (·.take n) := (PMF.map_id _).symm.trans (draws_block salt (m := most) (a := 0) (n := n) (b := j) (by omega) id)
  rw [salts_law, List.replicate_add, draws_append]
  simp only [drawList_law, PMF.bind_map, comp_def]
  erw [cut]
  simp only [PMF.bind_map, PMF.map_comp, comp_def]
  refine .of (a := (draws (List.replicate most salt)).bind fun a => (draws (List.replicate most salt)).map fun b => _) ((supported _).bind ?_) (PMF.bind_comm ..) rfl
  rintro a _ ⟨rfl, ma⟩
  refine (Over.refl _).map ?_
  rintro b _ rfl
  have la : a.length = most := (draws_length ma).trans List.length_replicate
  refine ⟨rfl, fun Z H H₀ L L' k sets new => ?_⟩
  have low s (lt : s < n) : (a.take n).getD s [] = (a ++ b).getD s [] := by rw [List.getD_append _ _ _ _ (by omega)]; simp [List.getD_eq_getElem?_getD, lt]
  have high s (lt : s < n) : (b.take n).getD s [] = (a ++ b).getD (most + s) [] := by rw [List.getD_append_right _ _ _ _ (by omega), la, Nat.add_sub_cancel_left]; simp [List.getD_eq_getElem?_getD, lt]
  let pt i := if i < most then (honest.drafter.open d ((a ++ b).getD i []) i (reports[i]?.bind honest.verdictOf)).2 else (tagged 26 ((a ++ b).getD i [] ++ littleEndian 32 0), (d.slot (i - most)).nameSeal)
  refine ⟨fun s => ?_, _, Eq.mp (congrArg (fun l => Under _ _ (programAll L l) L') ?_) (k.more (l := List.range n ++ (List.range n).map (most + ·)) (pt := pt) new.2.1 new.2.2.1 new.2.2.2 fun i m => ?_), ?_⟩
  · by_cases lt : s < n
    · simp only [openingAt, all, setting, slotOf, List.getElem?_map, List.getElem?_range lt, Option.map_some, low s lt]; rw [if_pos lt]; rfl
    · simp only [openingAt, all, setting, slotOf, List.getElem?_map, List.getElem?_eq_none (List.length_range.trans_le (not_lt.1 lt)), Option.map_none]; rw [if_neg lt]; rfl
  · simp only [all, List.map_append, List.map_map]
    exact congrArg₂ _ (List.map_congr_left fun s m => by have := List.mem_range.1 m; simp only [pt, comp, low s this, if_pos (show s < most by omega)])
      (List.map_congr_left fun s m => by simp only [pt, comp, high s (List.mem_range.1 m), if_neg (show ¬ most + s < most by omega), Nat.add_sub_cancel_left])
  · refine ⟨by have := new.1; simp only [List.mem_append, List.mem_map, List.mem_range] at m; omega, ?_⟩
    simp only [pt]; split; exacts [⟨⟨24, by decide, _, rfl⟩, 24, _, rfl⟩, ⟨⟨26, by decide, _, rfl⟩, 26, _, rfl⟩]
  rintro e (m | ⟨s, f, m, rfl⟩)
  · exact let ⟨p, u, v⟩ := sets e m.1; ⟨p, .inl ⟨u, m.2⟩, v⟩
  obtain ⟨f, m', rfl⟩ := Option.map_eq_some_iff.1 m; clear m
  simp only [slotOf] at m'; split at m' <;> cases m'
  exact ⟨_, .inr ⟨s, List.mem_append_left _ (List.mem_range.2 ‹_›), by simp only [pt, if_pos (show s < most by omega)]⟩, rfl⟩
theorem slot_few {σ : Type} {set : Bytes × Digest → σ → σ} (small : ∀ mode, (protocol mode).slots ≤ most) {d s c} (u : (setting set (slotOf honest d s c)).isSome) : s < most := by
  simp only [setting, slotOf] at u; split at u; exacts [Nat.lt_of_lt_of_le ‹_› (small _), nomatch u]
theorem fitted_points {M P O} (D : Drafter M P O V Report honest.verdictOf) (m d n) (l : List ((ClientRequest × Bool) × Fin n)) : ∀ y ∈ ins ((List.range n).flatMap fun slot =>
    (((l.map fun ((request, passes), slot) => (slot.val, if passes then D.fit m d slot request.prompt request.output else none)).lookup slot).join.map (·.2)).getD []), HasUse [6, 23] y := fun y m' => by
  obtain ⟨_, m₀, rfl⟩ := List.mem_map.1 m'; clear m'; obtain ⟨slot, -, m'⟩ := List.mem_flatMap.1 m₀
  generalize e : List.lookup slot _ = o at m'
  obtain _ | _ | o := o; iterate 2 cases m'
  obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
  obtain ⟨⟨⟨q, p⟩, s⟩, -, e⟩ := List.mem_map.1 (e ▸ List.mem_append_right _ (.head _) :)
  have k := (seat_points D m (s.1 + 1) d s (q, p)).2
  simp only [seatAt, if_pos (Nat.lt_succ_self _), (Prod.mk.inj e).2] at k
  exact (k _ (List.mem_map_of_mem m')).1
theorem fitted_seats {M P O} (D : Drafter M P O V Report honest.verdictOf) (m d n) (R : List ClientRequest) {told : List Bool × List ℕ} (up : told.2.Pairwise (· ≤ ·)) (i : ℕ) : ∀ s ∈ seatOf (((((R.zip told.1).zip (told.2.filterMap fun slot => if lt : slot < n then some (⟨slot, lt⟩ : Fin n) else none)).map
    fun (((request, passes), slot) : (ClientRequest × Bool) × Fin n) => (slot.val, if passes then D.fit m d slot request.prompt request.output else none)).getD i default).map id (Option.map Prod.fst)), s ∈ servedSlots (some told) := fun s e => by
  simp only [List.getD_eq_getElem?_getD] at e
  generalize k : (List.map _ _)[i]? = o at e
  obtain _ | o := o; · cases e
  obtain ⟨⟨⟨_, p⟩, s'⟩, m, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? k)
  obtain _ | _ := p; · cases e
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨seated up m, rfl⟩, rfl⟩
/-- The same drafts; those that are open have their numbers in K. -/
def Shut {α β : Type} (K : Set ℕ) (a b : List (α × Option β)) : Prop := b.map (·.1) = a.map (·.1) ∧ ∀ j, ∀ e ∈ a[j]?, e.2.isSome → j ∈ K
theorem Shut.more {α β : Type} {K} {a b : List (α × Option β)} (k : Shut K a b) (d) : Shut K (a ++ [(d, none)]) (b ++ [(d, none)]) := ⟨by simp [k.1], fun j e m u => by
  by_cases lt : j < a.length; · exact k.2 j e ((List.getElem?_append_left lt).symm.trans m) u
  rw [Option.mem_def, List.getElem?_append_right (not_lt.1 lt)] at m; cases List.mem_singleton.1 (List.mem_of_getElem? m); cases u⟩
theorem Shut.at {α β : Type} {K} {a b : List (α × Option β)} (k : Shut K a b) {j} (n : j ∉ K) : (a[j]? = none ∧ b[j]? = none) ∨ ∃ d x, a[j]? = some (d, none) ∧ b[j]? = some (d, x) ∧ ∀ f, Shut (insert j K) (a.set j (d, some f)) b := by
  have := congrArg (·[j]?) k.1
  simp only [List.getElem?_map] at this
  rcases e : a[j]? with _ | ⟨d, _ | x⟩; rotate_right; · exact absurd (k.2 j _ e rfl) n
  · exact .inl ⟨rfl, by simpa [e] using this⟩
  obtain ⟨⟨_, x⟩, e', ⟨⟩⟩ := Option.map_eq_some_iff.1 (this.trans (by rw [e]; rfl))
  refine .inr ⟨_, x, rfl, e', fun f => ⟨k.1.trans ?_, fun i y m u => ?_⟩⟩
  · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e; rw [List.map_set, show d = (a.map (·.1))[j]'(by simpa using lt) by simp [e], List.set_getElem_self]
  · by_cases c : j = i; exacts [.inl c.symm, .inr (k.2 i y ((List.getElem?_set_ne c).symm.trans m) u)]
/-- **On one copy.** -/
def alone (table : Table) : Sealed (honest.simulator table) () openingAt seatOf (·.2.Pairwise (· ≤ ·)) (servedSlots <| some ·) bitsAt most :=
  let set (p : Bytes × Digest) (σ : (honest.simulator table).State) : (honest.simulator table).State := (programAll σ.1 [p], σ.2)
  { opens τ k s c := τ.2.2[k]?.bind fun d => setting set (slotOf honest d.1 s c)
    Ahead K Z H σ τ := σ.2.1 = τ.2.1 ∧ Shut K σ.2.2 τ.2.2 ∧ ∃ H₀, Sets set H H₀ ∧ Under Z H₀ σ.1 τ.1
    mono := fun ⟨a, b, H₀, c, d⟩ x y z => ⟨a, ⟨b.1, fun j e m u => x (b.2 j e m u)⟩, H₀, fun e m => c e (z m), d.mono y .rfl⟩
    start n := .both fun _ => .pure ⟨rfl, rfl, rfl, ⟨rfl, nofun⟩, ∅, fun _ m => m.elim, .refl⟩
    query := fun y ⟨a, b, H₀, c, d⟩ n => (d.answer n).map fun _ _ k => ⟨k.1, a, b, H₀, c, k.2⟩
    batch := by
      rintro K Z H ⟨L, r, a⟩ ⟨L', _, b⟩ m l told ⟨⟨⟩, v, H₀, c, u⟩
      refine (u.blind (asks_unasked _)).bind ?_
      rintro ⟨d, _⟩ ⟨_, _⟩ ⟨⟨⟩, w⟩
      exact .pure ⟨rfl, rfl, rfl, v.more d, H₀, c, w.other (fitted_points honest _ _ _ _ _)⟩
    seats τ m l told up v u := by
      obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; cases (PMF.mem_support_pure_iff ..).1 u
      exact fitted_seats honest honest.drafter m _ _ l up
    part := by
      rintro K Z H ⟨L, r, a⟩ ⟨L', _, b⟩ k reports ⟨⟨⟩, v, H₀, c, u⟩ n
      simp only [Honest.simulator, Drafter.simulatorFrom, Drafter.simulator]
      obtain ⟨e, e'⟩ | ⟨d, x, e, e', v'⟩ := v.at n <;> simp only [e, e']
      · exact idle fun x _ => ⟨fun _ => rfl, rfl, ⟨v.1, fun j e m u => .inr (v.2 j e m u)⟩, H₀, by rintro x (m | ⟨_, _, ⟨⟩, _⟩); exact c x m.1, u.mono Set.subset_union_left .rfl⟩
      refine .of ((opened honest small (set := set) d reports L).bind (k' := PMF.pure) ?_) rfl (PMF.bind_pure _).symm
      rintro ⟨⟨_, _⟩, _⟩ x ⟨⟨⟩, w⟩
      exact .pure fun new => let ⟨p, H₁, q, t⟩ := w Z H H₀ _ L' u c new; ⟨p, rfl, v' _, H₁, t, q⟩
    few τ k s c u := by obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 u; obtain ⟨d, -, u⟩ := Option.bind_eq_some_iff.1 u; exact slot_few honest small (Option.isSome_of_mem u)
    lay := by rintro K Z H σ τ x _ ⟨a, b, H₀, c, d⟩ m; obtain ⟨p, u, ⟨⟩⟩ := c _ m; exact ⟨a, b, H₀, c, d.lay u⟩ }
end

/-! ## With links -/
section
variable (A : Node Report) {most : ℕ} (small : ∀ mode, (A.protocol mode).slots ≤ most)
def Near (K : Set ℕ) (σ τ : A.Own) : Prop := σ.1 = τ.1 ∧ σ.2.1 = τ.2.1 ∧ σ.2.2.length = σ.1.count .batch ∧ Shut (Laid.Turns σ.1 .batch K) σ.2.2 τ.2.2
def turnOf {σ : Type} (set : Bytes × Digest → σ → σ) (τ : A.Own) (k s : ℕ) (c : Option (Option Report)) := (batchAt τ.1 k).bind fun j => c.bind fun c => τ.2.2[j]?.bind fun d => setting set (slotOf A.honest d.1 s c)
variable {A}
theorem Near.mono {K K' σ τ} (k : Near A K σ τ) (le : K ⊆ K') : Near A K' σ τ := ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, fun j e m u => Laid.Turns.mono le (k.2.2.2.2 j e m u)⟩
theorem Near.rest {K σ τ} (k : Near A K σ τ) {x} (no : x ≠ .batch) (r) : Near A K (σ.1 ++ [x], r, σ.2.2) (τ.1 ++ [x], r, τ.2.2) :=
  ⟨congrArg (· ++ _) k.1, rfl, by simp [k.2.2.1, List.count_singleton, no], k.2.2.2.1, fun j e m u => Laid.Turns.more (k.2.2.2.2 j e m u)⟩
theorem Near.batch {K σ τ} (k : Near A K σ τ) (d) : Near A K (σ.1 ++ [.batch], σ.2.1, σ.2.2 ++ [(d, none)]) (τ.1 ++ [.batch], τ.2.1, τ.2.2 ++ [(d, none)]) :=
  ⟨congrArg (· ++ _) k.1, k.2.1, by simp [k.2.2.1], (k.2.2.2.more d).1, fun j e m u => Laid.Turns.more ((k.2.2.2.more d).2 j e m u)⟩
include small in
theorem turn_few {σ : Type} {set : Bytes × Digest → σ → σ} {τ k s c} (u : (turnOf A set τ k s c).isSome) : s < most := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 u; simp only [turnOf, Option.bind_eq_some_iff] at u; obtain ⟨_, -, _, -, _, -, u⟩ := u; exact slot_few A.honest small (Option.isSome_of_mem u)
include small in
theorem Near.part {S : Type} {set : Bytes × Digest → S → S} {K σ τ} (k : Near A K σ τ) {t} (n : t ∉ K) (told) (U : Table) : Over (lazily (A.bitCheck σ t told) U) (draws (List.replicate (most + most) salt)) fun u x => u.2 = U ∧
    ∀ Z H H₀ L L', Under Z H₀ L L' → Sets set H H₀ → Unused most Z x → (∀ s, u.1.1.1.bind (openingAt · s) = (turnOf A set τ t s (bitsInTurn told s)).map (· (x.getD s []) |>.1)) ∧ Near A (insert t K) u.1.1.2 τ ∧
      ∃ H₁, Under (Z ∪ {a | a ∈ x}) H₁ (programAll L u.1.2) L' ∧ Sets set ({e ∈ H | e.1 ∉ x} ∪ {e | ∃ s, ∃ f ∈ turnOf A set τ t s (bitsInTurn told s), e = (x.getD s [], (f (x.getD s [])).2)}) H₁ := by
  have none' (e : ∀ s, turnOf A set τ t s (bitsInTurn told s) = none) : Over (lazily (.done ((none, σ), []) : RA ((Option A.face.Part × A.Own) × Points)) U) (draws (List.replicate (most + most) salt)) fun u x => u.2 = U ∧
    ∀ Z H H₀ L L', Under Z H₀ L L' → Sets set H H₀ → Unused most Z x → (∀ s, u.1.1.1.bind (openingAt · s) = (turnOf A set τ t s (bitsInTurn told s)).map (· (x.getD s []) |>.1)) ∧ Near A (insert t K) u.1.1.2 τ ∧
      ∃ H₁, Under (Z ∪ {a | a ∈ x}) H₁ (programAll L u.1.2) L' ∧ Sets set ({e ∈ H | e.1 ∉ x} ∪ {e | ∃ s, ∃ f ∈ turnOf A set τ t s (bitsInTurn told s), e = (x.getD s [], (f (x.getD s [])).2)}) H₁ :=
    idle fun x => ⟨rfl, fun Z H H₀ L L' u c _ => ⟨fun s => by rw [e]; rfl, k.mono (Set.subset_insert ..), H₀, u.mono Set.subset_union_left .rfl, by rintro x (m | ⟨s, _, m, _⟩); exacts [c x m.1, by rw [e] at m; cases m]⟩⟩
  unfold Node.bitCheck
  rcases e : batchAt σ.1 t with _ | j
  · exact none' fun s => by rw [turnOf, ← k.1, e]; rfl
  obtain _ | reports := told; · exact none' fun s => by rw [turnOf, ← k.1, e]; rfl
  obtain ⟨at', rfl⟩ : σ.1[t]? = some .batch ∧ (σ.1.take t).count .batch = j := by unfold batchAt at e; split at e <;> cases e; exact ⟨‹_›, rfl⟩
  obtain ⟨p, p'⟩ | ⟨d, x, p, p', v⟩ := k.2.2.2.at (Laid.Turns.new at' n).1 <;> simp only [p]
  · exact none' fun s => by rw [turnOf, ← k.1, e]; simp only [Option.bind_some, p', Option.map_some]; rfl
  simp only [lazily, answeredBy_map']
  refine .of ((opened A.honest small (set := set) d reports U).map (g := id) fun u x w => ⟨w.1, fun Z H H₀ L L' a b c => ?_⟩) rfl (PMF.map_id _).symm
  obtain ⟨q, H₁, q'⟩ := w.2 Z H H₀ L L' a b c
  simp only [turnOf, ← k.1, e, Option.bind_some, p', Option.map_some]
  exact ⟨q, ⟨k.1, k.2.1, by simp [k.2.2.1], (v _).1, fun j e m u => (Laid.Turns.new at' n).2 ((v _).2 j e m u)⟩, H₁, q'⟩
theorem turn_seats (τ m l told) (up : InOrder told) : (A.turn τ m l told).Always fun v => ∀ i, ∀ s ∈ seatInTurn (v.1.2.1 i), s ∈ servedSlots told := by
  unfold Node.turn
  split; swap; · exact fun _ => nofun
  split; exacts [always_then _ fun d => by exact fitted_seats A.honest A.core.toDrafter _ d _ l (up _ rfl), always_then _ fun _ _ => nofun]
theorem Near.turn {K σ τ} (k : Near A K σ τ) (m l told) : ∃ (α : Type) (a : RA α) (f g : α → _), a.AsksOnly (¬ HasUse [6, 23, 24, 26] ·) ∧ A.turn σ m l told = (a.bind fun x => .done (f x)) ∧ A.turn τ m l told = (a.bind fun x => .done (g x)) ∧
    ∀ x, (f x).1.1 = (g x).1.1 ∧ (f x).1.2.1 = (g x).1.2.1 ∧ (f x).2 = (g x).2 ∧ Near A K (f x).1.2.2 (g x).1.2.2 ∧ ∀ y ∈ ins (g x).2, HasUse [6, 23] y := by
  obtain ⟨t, ⟨c, r⟩, a⟩ := σ; obtain ⟨_, _, b⟩ := τ; obtain ⟨⟨⟩, ⟨⟩, v⟩ := id k
  unfold Node.turn
  split; swap; · exact ⟨Unit, .done (), fun _ => ((none, fun _ => none, t ++ [.refused], (c, r), a), []), fun _ => ((none, fun _ => none, t ++ [.refused], (c, r), b), []), trivial, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, k.rest (x := .refused) nofun _, nofun⟩⟩
  split
  · exact ⟨_, _, _, _, by cases c <;> exact asks_unasked _, rfl, rfl, fun d => ⟨rfl, rfl, rfl, k.batch d, fitted_points A.honest _ _ _ _ _⟩⟩
  · exact ⟨_, _, _, _, asks_map _ (asks_unasked _), rfl, rfl, fun d => ⟨rfl, rfl, rfl, k.rest (x := .link) nofun _, nofun⟩⟩
variable (A)
def node : Laid A.program () openingAt seatInTurn InOrder servedSlots bitsInTurn most :=
  let set (p : Bytes × Digest) (σ : A.program.State) : A.program.State := (programAll σ.1 [p], σ.2)
  { opens τ := turnOf A set τ.2
    Ahead K Z H σ τ := Near A K σ.2 τ.2 ∧ ∃ H₀, Sets set H H₀ ∧ Under Z H₀ σ.1 τ.1
    mono := fun ⟨a, H₀, c, d⟩ x y z => ⟨a.mono x, H₀, fun e m => c e (z m), d.mono y .rfl⟩
    laid := fun y ⟨_, _, _, d⟩ n => d.at' n
    batch := by
      rintro K Z H σ τ m l told T ⟨a, H₀, c, d⟩
      obtain ⟨_, x, f, g, -, e, e', k⟩ := a.turn m l told
      simp only [Node.program, lazily, e, e', answeredBy_map', PMF.map_comp]
      exact (Over.refl _).map fun x _ e => e ▸ let k := k x.1; ⟨k.1, k.2.1, rfl, k.2.2.2.1, H₀, c, by dsimp only [comp]; rw [k.2.2.1]; exact d.other k.2.2.2.2⟩
    seats τ m l told up := always_bind (fun _ k => by exact k) (turn_seats τ.2 m l told up)
    part := by
      rintro K Z H σ τ k told T ⟨a, H₀, c, d⟩ n
      simp only [Node.program, lazily, answeredBy_map']
      exact .of ((a.part small (set := set) n told T).map (g := id) fun u x w => by exact ⟨w.1, fun new => let ⟨p, q, H₁, r⟩ := w.2 Z H H₀ _ _ d c new; ⟨p, q, H₁, r.2, r.1⟩⟩) rfl (PMF.map_id _).symm
    few τ k s c := turn_few small
    lay := by rintro K Z H σ τ x _ ⟨a, H₀, c, d⟩ m; obtain ⟨p, u, ⟨⟩⟩ := c _ m; exact ⟨a, H₀, c, d.lay u⟩ }
theorem Near.start (r) : Near A ∅ ([], r, []) ([], r, []) := ⟨rfl, rfl, rfl, rfl, nofun⟩
theorem node_starts : (node A small).Starts := always_then _ fun _ => ⟨.start .., ∅, fun _ m => m.elim, .refl⟩
end
/-- **With links.** -/
def linked {T : ServiceTypes} {G V Secrets : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V} (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape) (table : Table) (budget : LinkBudget)
    {most : ℕ} (small : ∀ mode, (protocol mode).slots ≤ most) : Sealed ((honest.linkingSimulator later table).within budget) () openingAt seatInTurn InOrder servedSlots bitsInTurn most :=
  let A : Node Report := ⟨T, G, V, Secrets, Tape, protocol, honest, later, budget, fun _ _ => default, fun _ _ => True⟩
  let set (p : Bytes × Digest) (σ : A.simulator.State) : A.simulator.State := (σ.1, programAll σ.2.1 [p], σ.2.2)
  { opens τ := turnOf A set (τ.1, τ.2.2)
    Ahead K Z H σ τ := Near A K (σ.1, σ.2.2) (τ.1, τ.2.2) ∧ ∃ H₀, Sets set H H₀ ∧ Under Z H₀ σ.2.1 τ.2.1
    mono := fun ⟨a, H₀, c, d⟩ x y z => ⟨a.mono x, H₀, fun e m => c e (z m), d.mono y .rfl⟩
    start n := .map (R := fun a b => a = b ∧ a.2.2.2.2 = []) (.both fun _ => .pure ⟨rfl, rfl⟩) (by rintro ⟨_, _, _, _, _⟩ _ ⟨rfl, ⟨⟩⟩; exact ⟨rfl, rfl, .start .., ∅, fun _ m => m.elim, .refl⟩)
    query := fun y ⟨a, H₀, c, d⟩ n => .of ((d.answer n).map fun _ _ k => by exact ⟨k.1, a, H₀, c, k.2⟩) (PMF.map_comp ..) (PMF.map_comp ..)
    batch := by
      rintro K Z H σ τ m l told ⟨a, H₀, c, d⟩
      obtain ⟨_, x, f, g, blind, e, e', k⟩ := a.turn m l told
      refine .of ?_ (A.turn_eq (σ.1, σ.2.2) ..) (A.turn_eq (τ.1, τ.2.2) ..)
      simp only [e, e', answeredBy_map', PMF.map_comp]
      refine (d.blind blind).map ?_
      rintro ⟨x, _⟩ ⟨_, _⟩ ⟨⟨⟩, w⟩
      exact let k := k x; ⟨k.1, k.2.1, k.2.2.2.1, H₀, c, by dsimp only [comp]; rw [k.2.2.1]; exact w.other k.2.2.2.2⟩
    seats τ m l told up v u := by
      erw [A.turn_eq (τ.1, τ.2.2)] at u; obtain ⟨y, u₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
      exact always_answered (turn_seats _ m l told up) y u₀
    part := by
      rintro K Z H σ τ k told ⟨a, H₀, c, d⟩ n
      refine .of ((a.part small (set := set) n told σ.2.1).map (g := id) ?_) (A.bitCheck_eq (σ.1, σ.2.2) ..) (PMF.map_id _).symm
      rintro ⟨u, _⟩ x ⟨⟨⟩, w⟩ new
      exact let ⟨p, q, H₁, r⟩ := w Z H H₀ _ _ d c new; ⟨p, q, H₁, r.2, r.1⟩
    few τ k s c := turn_few (A := A) small
    lay := by rintro K Z H σ τ x _ ⟨a, H₀, c, d⟩ m; obtain ⟨p, u, ⟨⟩⟩ := c _ m; exact ⟨a, H₀, c, d.lay u⟩ }

/-! ## Copies on common masters -/
variable {Tail : Type} {most : ℕ}
def life (A : Kits.Life Report Tail) (y : A.Begun) (small : ∀ m, (A.Q m).slots ≤ most) : Laid (A.program y) () openingAt seatInTurn InOrder servedSlots bitsInTurn most :=
  let g := node A.node small; let up (m : A.node.program.State → A.node.program.State) (σ : (A.program y).State) : (A.program y).State := (σ.1, m σ.2)
  { opens τ k s c := raise up (g.opens τ.2 k s c)
    Ahead K Z H σ τ := σ.1 = τ.1 ∧ ∃ H₀, Above up H H₀ ∧ g.Ahead K Z H₀ σ.2 τ.2
    mono := fun ⟨a, H₀, v, r⟩ x y z => ⟨a, H₀, fun e m => v e (z m), g.mono r x y .rfl⟩
    laid := fun y ⟨_, _, _, r⟩ n => g.laid y r n
    batch := by
      rintro K Z H ⟨kept, L, t, r, a⟩ ⟨_, L', _, _, b⟩ m l told T ⟨⟨⟩, H₀, v, k, H₁, c, d⟩
      obtain ⟨⟨⟩, ⟨⟩, -⟩ := id k
      simp only [Kits.Life.program]
      split; split
      · simp only [lazily, answeredBy_map']
        exact (Over.refl _).map fun x _ e => e ▸ ⟨rfl, rfl, rfl, rfl, H₀, v, k.batch _, H₁, c, d.other (fitted_points A.node.honest _ _ _ _ _)⟩
      all_goals exact .pure ⟨rfl, rfl, rfl, rfl, H₀, v, k.rest (x := .refused) nofun _, H₁, c, d⟩
    seats := by
      rintro ⟨kept, L, t, r, a⟩ m l told up
      simp only [Kits.Life.program]
      split; split; exacts [always_then _ fun d => by exact fitted_seats A.node.honest A.node.core.toDrafter _ d _ l (up _ rfl), fun _ => nofun, fun _ => nofun]
    part := by
      rintro K Z H ⟨kept, σ⟩ ⟨_, τ⟩ k b T ⟨⟨⟩, H₀, v, r⟩ n
      simp only [Kits.Life.program, lazily, answeredBy_map']
      refine .of ((g.part k b T r n).map (g := id) fun _ x k => ⟨k.1, fun a => ?_⟩) rfl (PMF.map_id _).symm
      exact ⟨fun s => ((k.2 a).1 s).trans (raise_fst ..).symm, rfl, _, v.more fun _ => .inl rfl, (k.2 a).2⟩
    few τ k s c v := g.few τ.2 k s c (by simpa using v)
    lay := by rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ x m ⟨⟨⟩, H₀, v, r⟩ e; obtain ⟨m₀, w, ⟨⟩⟩ := v _ e; exact ⟨rfl, H₀, v, g.lay r w⟩ }
theorem life_fresh (A : Kits.Life Report Tail) (y : A.Begun) (small : ∀ m, (A.Q m).slots ≤ most) (kept L r) : (life A y small).Ahead ∅ ∅ ∅ (kept, L, [], r, []) (kept, L, [], r, []) := ⟨rfl, ∅, nofun, .start .., ∅, fun _ m => m.elim, .refl⟩
/-- A program that serves no request. -/
def board (Note A B C : Type) {ok served} {bit : B → ℕ → C} : Laid (Joint.boardProgram Note Report A B) () openingAt seatInTurn ok served bit most where
  opens _ _ _ _ := none
  Ahead _ _ H _ _ := H = ∅
  mono r _ _ z := Set.subset_empty_iff.1 (r ▸ z)
  laid _ _ _ := rfl
  batch _ _ _ _ r := .pure ⟨rfl, rfl, rfl, r⟩
  seats _ _ _ _ _ _ := nofun
  part _ _ _ r _ := idle fun x => ⟨rfl, fun _ => ⟨fun _ => rfl, by simp [r]⟩⟩
  few := nofun
  lay r _ := r
variable [Fintype Tail] [Nonempty Tail] (S : Kits.Sites Report Tail) (small : ∀ e m, ((S.life e).Q m).slots ≤ most)
omit small in
def turnLogs : Logs S.turns := ⟨(·.2.2), fun _ => rfl, fun _ _ => rfl⟩
omit small in
theorem turnsNone (s m) : ∀ no ∈ (S.turns.pass s m).getRight?, no.2 = none := by
  simp only [Kits.Sites.turns]; split; swap; · rintro _ ⟨⟩; rfl
  obtain ⟨_, _ | _⟩ := m <;> rintro _ ⟨⟩; rfl
def copies {X} (start) := (Laid.all (I := Ride.Linked Unit Report) fun e => life (S.life e) (S.life e).any (small e)).begun (Y := X) start
def sites : Laid S.program () openingAt seatInTurn InOrder servedSlots bitsInTurn most := (copies S small _).before (turnLogs S) fun s m no e => by rw [turnsNone S s m no e]; rfl
theorem copies_start {X} {start} (k : RandomizedOracleAlgorithm.Always (fun x => x.2.2.2 = [] ∧ ∀ e, (x.2.2.1 e).2.2.1 = [] ∧ (x.2.2.1 e).2.2.2.2 = []) start) : (copies S small (X := X) start).Starts := by
  have := always_bind (f := .done) (Q := fun x => (copies S small start).Ahead ∅ ∅ ∅ x.2.2 x.2.2) (fun x k => by
    refine Laid.all_fresh (I := Ride.Linked Unit Report) (fun e => life (S.life e) (S.life e).any (small e)) (σ := x.2.2) k.1 fun e => ?_
    have := k.2 e; generalize x.2.2.1 e = y at this; obtain ⟨_, _, _, _, _⟩ := y; obtain ⟨⟨⟩, ⟨⟩⟩ := this; exact life_fresh _ _ (small e) ..) k
  have e {α} : ∀ a : RA α, a.bind .done = a := fun a => by induction a <;> simp_all [RandomizedOracleAlgorithm.bind]
  rwa [e] at this
theorem sites_start : (sites S small).Starts := Laid.before_starts _ _ _ (fun _ => rfl) (copies_start S small (always_then _ fun μ =>
  always_bind (fun _ k => by exact ⟨rfl, k⟩) (always_each (α := fun e => Commitment × List ProofFiles × ((S.life e).program (S.life e).any).State) (Q := fun e y => y.2.2.2.2.1 = [] ∧ y.2.2.2.2.2.2 = []) fun e => always_then _ fun _ => by exact ⟨rfl, rfl⟩)))
variable {X : Type} (first : ∀ e, (S.life e).types.Randomness → (S.node (S.site e)).T.Randomness) (more : (∀ i, (S.node i).T.Randomness) → RA X)
omit small in
def jointLogs : Logs (Joint.turns S X) := ⟨(·.2.2), fun _ => rfl, fun _ _ => rfl⟩
def joint : Laid (Joint.program S first more) () openingAt seatInTurn InOrder servedSlots bitsInTurn most := (copies S small _).before (jointLogs S) fun s m no e => by rw [turnsNone S s m no e]; rfl
theorem joint_start : (joint S small first more).Starts := Laid.before_starts _ _ _ (fun _ => rfl) (copies_start S small (always_then _ fun _ => always_then _ fun _ => by exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩))
end Bits
end FlashProve.Compiler
