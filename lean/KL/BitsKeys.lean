-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BitsKeys.lean: the programs for one copy under several safeguards, and for sites that join, can open slot by slot. After KL/BitsCores. -/
import KL.BitsCores
import KL.BitsSkip
import KL.KeyedManySlot
import KL.KeysLateLinked
import KL.Yards
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Bits
open VerifiableInference Prob Later OwnSlot Function Star
local notation "Table" => VerifiableInference.Table
variable {V Report : Type} {most : ℕ}
section
variable (K : Keys V Report) {σ : Type} (set : Bytes × Digest → σ → σ)
/-- One slot of a draft in the list. -/
def slotIn (l : List (Draft K.Outcome × Option (List Bytes))) (j slot : ℕ) (told : Option Report) : Option (Bytes → (Bytes × Option Report) × (σ → σ)) := l[j]?.bind fun d =>
  if slot < (K.protocol d.1.outcome.1).slots then some fun x => let o := K.core.open d.1 x slot (told.bind K.verdictOf); ((o.1, told), set o.2) else none
variable {K set} (small : ∀ m, (K.protocol m).slots ≤ most)
include small
theorem slotIn_few {l j s c} (u : (slotIn K set l j s c).isSome) : s < most := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 u; obtain ⟨d, -, u⟩ := Option.bind_eq_some_iff.1 u; split at u; exacts [Nat.lt_of_lt_of_le ‹_› (small _), nomatch u]
theorem opening_over {N a b j} (v : Shut N a b) (no : j ∉ N) (L reports) (U : Table) : Over (lazily (K.opening (L, a) j reports) U) (draws (List.replicate (most + most) salt)) fun u x =>
    u.2 = U ∧ Shut (insert j N) u.1.2.2 b ∧ u.1.2.2.length = a.length ∧ ∀ Z H H₀ L', Under Z H₀ L L' → Sets set H H₀ → Unused most Z x → (∀ s, u.1.1.bind (openingAt · s) = (slotIn K set b j s reports[s]?).map (· (x.getD s []) |>.1)) ∧
      ∃ H₁, Under (Z ∪ {a | a ∈ x}) H₁ u.1.2.1 L' ∧ Sets set ({e ∈ H | e.1 ∉ x} ∪ {e | ∃ s, ∃ f ∈ slotIn K set b j s reports[s]?, e = (x.getD s [], (f (x.getD s [])).2)}) H₁ := by
  obtain ⟨e, e'⟩ | ⟨d, _, e, e', v'⟩ := v.at no <;> simp only [Keys.opening, slotIn, e, e', Option.bind_some]
  · exact idle fun x => ⟨rfl, ⟨v.1, fun j e m u => .inr (v.2 j e m u)⟩, rfl, fun Z H H₀ L' u c _ => ⟨fun _ => rfl, H₀, u.mono Set.subset_union_left .rfl, by rintro x (m | ⟨_, _, ⟨⟩, _⟩); exact c x m.1⟩⟩
  let n := (K.protocol d.outcome.1).slots
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (small d.outcome.1)
  have cut : draws (List.replicate n salt) = (draws (List.replicate most salt)).map (·.take n) := (PMF.map_id _).symm.trans (draws_block salt (m := most) (a := 0) (n := n) (b := r) (by omega) id)
  simp only [OwnSlot.lazily, answeredBy_map']
  erw [Keys.salts_law d U]; rw [List.replicate_add, draws_append]
  simp only [drawList_law, PMF.bind_map, PMF.map_bind, comp_def]
  erw [cut]
  simp only [PMF.bind_map, PMF.map_comp, comp_def]
  refine .of (a := (draws (List.replicate most salt)).bind fun a => (draws (List.replicate most salt)).map fun b => _) ((supported _).bind ?_) (PMF.bind_comm ..) rfl
  rintro p _ ⟨rfl, ma⟩
  refine (Over.refl _).map ?_
  rintro q _ rfl
  have la : p.length = most := (draws_length ma).trans List.length_replicate
  refine ⟨rfl, v' _, List.length_set, fun Z H H₀ L' k sets new => ?_⟩
  have low s (lt : s < n) : (p.take n).getD s [] = (p ++ q).getD s [] := by rw [List.getD_append _ _ _ _ (by omega)]; simp [List.getD_eq_getElem?_getD, lt]
  have high s (lt : s < n) : (q.take n).getD s [] = (p ++ q).getD (most + s) [] := by rw [List.getD_append_right _ _ _ _ (by omega), la, Nat.add_sub_cancel_left]; simp [List.getD_eq_getElem?_getD, lt]
  let pt i := if i < most then (K.core.open d ((p ++ q).getD i []) i (reports[i]?.bind K.verdictOf)).2 else (tagged 26 ((p ++ q).getD i [] ++ littleEndian 32 0), (d.slot (i - most)).nameSeal)
  have count : K.core.bitChecked d.outcome = n := rfl
  refine ⟨fun s => ?_, _, Eq.mp (congrArg (fun l => Under _ _ (programAll L l) L') ?_) (k.more (l := List.range n ++ (List.range n).map (most + ·)) (pt := pt) new.2.1 new.2.2.1 new.2.2.2 fun i m => ?_), ?_⟩
  · by_cases lt : s < n
    · simp only [Option.bind_some, openingAt, count, List.getElem?_map, List.getElem?_range lt, Option.map_some, low s lt]; rw [if_pos lt]; rfl
    · simp only [Option.bind_some, openingAt, count, List.getElem?_map, List.getElem?_eq_none (List.length_range.trans_le (not_lt.1 lt)), Option.map_none]; rw [if_neg lt]; rfl
  · simp only [count, List.map_append, List.map_map]
    exact congrArg₂ _ (List.map_congr_left fun s m => by have := List.mem_range.1 m; simp only [pt, comp, low s this, if_pos (show s < most by omega)])
      (List.map_congr_left fun s m => by simp only [pt, comp, high s (List.mem_range.1 m), if_neg (show ¬ most + s < most by omega), Nat.add_sub_cancel_left])
  · refine ⟨by have := new.1; simp only [List.mem_append, List.mem_map, List.mem_range] at m; omega, ?_⟩
    simp only [pt]; split; exacts [⟨⟨24, by decide, _, rfl⟩, 24, _, rfl⟩, ⟨⟨26, by decide, _, rfl⟩, 26, _, rfl⟩]
  rintro e (m | ⟨s, f, m, rfl⟩)
  · exact let ⟨p, u, v⟩ := sets e m.1; ⟨p, .inl ⟨u, m.2⟩, v⟩
  split at m <;> cases m
  exact ⟨_, .inr ⟨s, List.mem_append_left _ (List.mem_range.2 ‹_›), by simp only [pt, if_pos (show s < most from Nat.lt_of_lt_of_le ‹_› (small d.outcome.1))]⟩, rfl⟩
omit small
theorem fitting_under {Z H L L'} (u : Under Z H L L') (a b m d l told) : Under Z H (K.fitting (L, a) m d l told).2.2.1 (K.fitting (L', b) m d l told).2.2.1 := u.other fun y m' => by
  obtain ⟨_, m₀, rfl⟩ := List.mem_map.1 m'; clear m'; obtain ⟨slot, -, m'⟩ := List.mem_flatMap.1 m₀
  generalize e : List.lookup slot _ = o at m'
  obtain _ | _ | o := o; iterate 2 cases m'
  obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
  obtain ⟨⟨⟨q, p⟩, s⟩, -, e⟩ := List.mem_map.1 (e ▸ List.mem_append_right _ (.head _) :)
  have k := (seat_points K.core m (s + 1) d s (q, p)).2
  simp only [seatAt, if_pos (Nat.lt_succ_self _), (Prod.mk.inj e).2] at k
  exact (k _ (List.mem_map_of_mem m')).1
theorem fitting_seats (τ m d l) {told : List Bool × List ℕ} (up : told.2.Pairwise (· ≤ ·)) (i) : ∀ s ∈ seatOf ((K.fitting τ m d l told).2.1 i), s ∈ servedSlots (some told) := fun s e => by
  simp only [Keys.fitting, List.getD_eq_getElem?_getD] at e
  generalize k : (List.map _ _)[i]? = o at e
  obtain _ | o := o; · cases e
  obtain ⟨⟨⟨_, p⟩, s'⟩, u, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? k)
  obtain _ | _ := p; · cases e
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
  have c n : ∀ l : List ℕ, l.filter (· < n) = (l.filterMap fun slot => if h : slot < n then some (⟨slot, h⟩ : Fin n) else none).map (·.1) := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => by_cases c : x < n <;> simp [c, ih]
  rw [c, List.zip_map_right] at u; obtain ⟨⟨_, _⟩, v, ⟨⟩⟩ := List.mem_map.1 u
  exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨seated up v, rfl⟩, rfl⟩
variable (K) in
/-- The drafts alone: a turn brings its draft. -/
def desk : Program (proofsOnly (K.Mode × Draft K.Outcome) Unit Report) (List Bool × List ℕ) (List Report) :=
  ⟨K.Drafts, (·.1), .done (default, (), fun _ => none, []), fun σ m l told => .done (K.fitting σ m.1 m.2 l told), fun σ t _ => K.opening σ t⟩
def drafts : Laid (desk K) () openingAt seatOf (·.2.Pairwise (· ≤ ·)) (servedSlots <| some ·) bitsAt most :=
  let set (p : Bytes × Digest) (σ : K.Drafts) : K.Drafts := (programAll σ.1 [p], σ.2)
  { opens τ := slotIn K set τ.2
    Ahead N Z H σ τ := Shut N σ.2 τ.2 ∧ ∃ H₀, Sets set H H₀ ∧ Under Z H₀ σ.1 τ.1
    mono := fun ⟨b, H₀, c, d⟩ x y z => ⟨⟨b.1, fun j e m u => x (b.2 j e m u)⟩, H₀, fun e m => c e (z m), d.mono y .rfl⟩
    laid := fun y ⟨_, _, _, d⟩ n => d.at' n
    batch := fun m l told T ⟨v, H₀, c, u⟩ => .pure ⟨rfl, rfl, rfl, v.more _, H₀, c, fitting_under u ..⟩
    seats τ m l told up := fitting_seats τ m.1 m.2 l up
    part := fun k b T ⟨v, H₀, c, u⟩ n => (opening_over small (set := set) v n _ b T).mono fun _ x w => ⟨w.1, fun new => let ⟨p, H₁, q, t⟩ := w.2.2.2 _ _ H₀ _ u c new; ⟨p, w.2.1, H₁, t, q⟩⟩
    few τ k s c := slotIn_few small
    lay := by rintro N Z H σ τ x _ ⟨b, H₀, c, d⟩ m; obtain ⟨p, u, ⟨⟩⟩ := c _ m; exact ⟨b, H₀, c, d.lay u⟩ }
include small
theorem drafts_fresh (L) : (drafts small).Ahead ∅ ∅ ∅ (L, []) (L, []) := ⟨⟨rfl, nofun⟩, ∅, fun _ m => m.elim, .refl⟩
variable (z : K.Secrets) (R : K.Links) (budget : LinkBudget)
def keysAround : (drafts small).Around (K.program z) seatOf (·.2.Pairwise (· ≤ ·)) (servedSlots <| some ·) bitsAt K.Kept Unit :=
  ⟨.same _, .refl _, fun _ => (), fun _ => rfl, some, some, fun _ _ => rfl, fun _ _ => rfl,
    fun e m l a => .inl ⟨_, K.draft z e m, (m, ·), a, fun _ _ _ y => .done (y, e), id, fun _ => rfl, fun _ _ _ _ => Book.same_next, fun _ => rfl, fun k => ⟨k, List.Subset.refl _⟩⟩, fun _ _ _ _ => rfl⟩
def lateAround : (drafts small).Around (K.lateProgram z) seatOf (·.2.Pairwise (· ≤ ·)) (servedSlots <| some ·) bitsAt K.Late Unit :=
  ⟨.same _, .refl _, fun _ => (), fun _ => rfl, some, some, fun _ _ => rfl, fun _ _ => rfl,
    fun e m l a => .inl ⟨_, (K.called z e m.1).bind fun u => (K.draft z u.1 m).bind fun d => .done (u.2, d), (m, ·.2), a, fun c _ _ y => .done (y, c.1), id, fun _ => by simp only [Keys.lateProgram, Keys.program, Ride.assoc]; rfl,
      fun _ _ _ _ => Book.same_next, fun _ => rfl, fun k => ⟨k, List.Subset.refl _⟩⟩, fun _ _ _ _ => rfl⟩
def linkedAround : (drafts small).Around (R.program budget z) seatInTurn InOrder servedSlots bitsInTurn (List Served × K.Kept × K.Kept) Unit :=
  ⟨.log .batch (·.1), ⟨fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2), fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun _ => rfl, fun _ => rfl⟩, fun _ => (), fun _ => rfl, id, id, fun _ _ => rfl, fun _ _ => rfl,
    fun e m l a => if c : budget.Allows e.1 m then match m, a, c with
      | some m, some a, c => .inl ⟨_, K.draft z e.2.2 m, (m, ·), a, fun _ _ _ y => .done (some (.inl y), e.1 ++ [Served.batch], e.2), some, fun _ => (if_pos c).trans (Ride.assoc ..), fun _ _ _ _ => Book.log_next rfl, fun _ => rfl, fun k => ⟨k _ rfl, List.Subset.refl _⟩⟩
      | none, _, c | some _, none, c => .inr ⟨(R.relink z e.2.1).bind fun y => .done (some (.inr y.shown.2), e.1 ++ [Served.link], e.2.1, y), none, fun _ => (if_pos c).trans (by rw [Ride.assoc]; rfl), always_then _ fun _ => by exact Book.log_next rfl, rfl⟩
      else .inr ⟨.done (none, e.1 ++ [Served.refused], e.2), none, fun _ => if_neg c, Book.log_next rfl, rfl⟩,
    fun e σ k b => by
      show (match batchAt e.1 k, b with | some _, some _ => _ | _, _ => _) = (batchAt e.1 k).elim _ _; cases batchAt e.1 k <;> cases b
      exacts [rfl, rfl, rfl, Ride.assoc ..]⟩
def lateLinkedAround : (drafts small).Around (R.lateProgram budget z) seatInTurn InOrder servedSlots bitsInTurn (List Served × K.Both) Unit :=
  ⟨.log .batch (·.1), Equiv.prodAssoc .., fun _ => (), fun _ => rfl, id, id, fun _ _ => rfl, fun _ _ => rfl,
    fun e m l a => if c : budget.Allows e.1 m then match m, a, c with
      | some m, some a, c => .inl ⟨_, (R.called z e.2 m.1).bind fun u => (K.draft z u.2.1 m).bind fun d => .done (u, d), (m, ·.2), a, fun u _ _ y => .done (some (.inl (u.1.1, y)), e.1 ++ [Served.batch], u.1.2.2), some,
        fun _ => (if_pos c).trans (by simp only [Keys.program, Ride.assoc]; rfl), fun _ _ _ _ => Book.log_next rfl, fun _ => rfl, fun k => ⟨k _ rfl, List.Subset.refl _⟩⟩
      | none, _, c | some _, none, c => .inr ⟨(R.renewAll z e.2).bind fun y => .done (some (.inr y.shown), e.1 ++ [Served.link], y), none, fun _ => (if_pos c).trans (by rw [Ride.assoc]; rfl), always_then _ fun _ => by exact Book.log_next rfl, rfl⟩
      else .inr ⟨.done (none, e.1 ++ [Served.refused], e.2), none, fun _ => if_neg c, Book.log_next rfl, rfl⟩,
    fun e σ k b => by show (match batchAt e.1 k, b with | some _, some _ => _ | _, _ => _) = (batchAt e.1 k).elim _ _; cases batchAt e.1 k <;> cases b <;> rfl⟩
/-- **One copy under several safeguards**: all at the start or each at its first batch, and with links. -/
def keys : Sealed K.simulator () openingAt seatOf (·.2.Pairwise (· ≤ ·)) (servedSlots <| some ·) bitsAt most :=
  (keysAround small _).above.sealed (always_then _ fun y => by exact (keysAround small _).fresh y _ trivial (drafts_fresh small _))
def keysLate : Sealed K.lateSimulator () openingAt seatOf (·.2.Pairwise (· ≤ ·)) (servedSlots <| some ·) bitsAt most :=
  (lateAround small _).above.sealed (always_then _ fun y => by exact (lateAround small _).fresh y _ trivial (drafts_fresh small _))
def keysLinked : Sealed (R.simulator budget) () openingAt seatInTurn InOrder servedSlots bitsInTurn most :=
  (linkedAround small _ R budget).above.sealed (always_then _ fun y => by exact (linkedAround small _ R budget).fresh ([], y, y) _ trivial (drafts_fresh small _))
def keysLateLinked : Sealed (R.lateSimulator budget) () openingAt seatInTurn InOrder servedSlots bitsInTurn most :=
  (lateLinkedAround small _ R budget).above.sealed (always_then _ fun y => by exact (lateLinkedAround small _ R budget).fresh ([], y) _ trivial (drafts_fresh small _))
end
end FlashProve.Compiler.Bits
