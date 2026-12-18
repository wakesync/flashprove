-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Reading.lean: the moves of a regular play tell the contents of the leaves that it opens, so what a tree shows is a function of moves, salts and labels.
-/
import Hide.Twin2.Fair
import Hide.Twin2.TreeLab

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference HashCore.Hide.Twin2

variable {Name α : Type} [DecidableEq Name]

/-- What one move tells of a leaf. -/
def toldBy (name : Name) (place : ℕ) : Move Name → Option Bytes
  | .answer names places _ found => if name ∈ names ∧ place ∈ places then some ((found.getD (names.idxOf name) []).getD (places.idxOf place) []) else none
  | _ => none

/-- The content of an opened leaf, read off the moves. -/
def contentAt (moves : List (Move Name)) (name : Name) (place : ℕ) : Bytes := (moves.findSome? (toldBy name place)).getD []

/-- Every answer so far tells the contents of the oracle of its name. -/
def Truthful (oracles : Oracles Name) (moves : List (Move Name)) : Prop :=
  ∀ move ∈ moves, ∀ name place, ∀ x ∈ toldBy name place move, ∃ o ∈ oracles.lookup name, x = (o.2 place).2

theorem lookup_shape (oracles : Oracles Name) (name : Name) : (oracles.map fun o => (o.1, o.2.1)).lookup name = (oracles.lookup name).map (·.1) := by
  induction oracles with
  | nil => rfl
  | cons o rest ih => rw [List.map_cons, List.lookup_cons, List.lookup_cons, ih]; cases name == o.1 <;> rfl

theorem found_at (oracles : Oracles Name) (places : List ℕ) {place : ℕ} (inside : place ∈ places) : ∀ (names : List Name), (∀ n ∈ names, (oracles.lookup n).isSome) → ∀ name ∈ names,
    ∃ o ∈ oracles.lookup name, ((((names.filterMap (oracles.lookup ·)).map fun oracle => places.map fun place => (oracle.2 place).2).getD (names.idxOf name) []).getD
      (places.idxOf place) []) = (o.2 place).2
  | n :: rest, all, name, mem => by
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (all n List.mem_cons_self)
    rw [List.filterMap_cons_some (f := fun x => oracles.lookup x) ho, List.map_cons]
    by_cases e : n = name
    · subst e
      refine ⟨o, ho, ?_⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_idxOf inside]
    · rw [List.idxOf_cons_ne _ e, List.getD_cons_succ]
      exact found_at oracles places inside rest (fun m h => all m (List.mem_cons_of_mem _ h)) name ((List.mem_cons.1 mem).resolve_left (Ne.symm e))

theorem truthful_play (τ : Tosses) (given : Oracles Name) (s : Strategy Name α) : ∀ moves sent taken,
    s.Regular ((sent.reverse ++ given).map fun o => (o.1, o.2.1)) taken → Truthful (sent.reverse ++ given) moves →
      Truthful ((s.play τ given moves sent).sent.reverse ++ given) (s.play τ given moves sent).moves := by
  have more {oracles : Oracles Name} {moves} (h : Truthful oracles moves) {move} (new : ∀ name place, ∀ x ∈ toldBy name place move, ∃ o ∈ oracles.lookup name, x = (o.2 place).2) :
      Truthful oracles (moves ++ [move]) := fun m mem => by
    rcases List.mem_append.1 mem with old | last
    exacts [h m old, List.mem_singleton.1 last ▸ new]
  have coins (moves : List (Move Name)) (count) : Coins count (Strategy.play.values τ moves count) :=
    ⟨by simp [Strategy.play.values], fun coin mem => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 mem; simp [digestBytes, littleEndian]⟩
  induction s with
  | done => exact fun _ _ _ _ h => h
  | message _ _ ih => exact fun _ _ _ regular h => ih _ _ _ regular (more h nofun)
  | work _ _ ih => exact fun _ _ _ regular h => ih _ _ _ _ regular.2 (more h nofun)
  | coins _ _ ih => exact fun _ _ _ regular h => ih _ _ _ _ (regular.2 _ (coins _ _)) (more h nofun)
  | draw _ _ ih => exact fun _ _ _ regular h => ih _ _ _ _ (regular.2.2 _ (coins _ _)) (more h nofun)
  | oracle name shape leaves next ih =>
    intro moves sent _ regular h
    refine ih _ _ _ (by simpa using regular.2.2) (more (fun m mem n place x hx => ?_) nofun)
    obtain ⟨o, ho, e⟩ := h m mem n place x hx
    have other : n ≠ name := fun same => by
      have := regular.1
      rw [lookup_shape, ← same, Option.mem_def.1 ho] at this
      cases this
    exact ⟨o, by simpa [List.lookup_cons, beq_false_of_ne other] using ho, e⟩
  | answer names places marked next ih =>
    intro moves sent _ regular h
    refine ih _ _ _ regular.2 (more h fun n place x hx => ?_)
    simp only [toldBy, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hx
    obtain ⟨⟨named, inside⟩, rfl⟩ := hx
    refine found_at _ places inside names (fun m mem => ?_) n named
    obtain ⟨shape, found, -⟩ := regular.1 m mem
    rw [Option.mem_def, lookup_shape] at found
    exact Option.isSome_map.symm.trans (by rw [found]; rfl)

/-- **The moves tell the opened leaves.** -/
theorem contentAt_play {τ : Tosses} {given : Oracles Name} {s : Strategy Name α} (regular : s.Regular (given.map fun o => (o.1, o.2.1)) 0) {name : Name} {o : TreeShape × Leaves}
    (found : ((s.play τ given [] []).sent.reverse ++ given).lookup name = some o) {place : ℕ} (open_ : place ∈ opened (s.play τ given [] []).moves name) :
    contentAt (s.play τ given [] []).moves name place = (o.2 place).2 := by
  have truthful := truthful_play τ given s [] [] 0 regular nofun
  obtain ⟨move, mem, shown⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 open_)
  have some : (toldBy name place move).isSome := by
    cases move <;> simp_all [toldBy]
  unfold contentAt
  cases e : (s.play τ given [] []).moves.findSome? (toldBy name place) with
  | none => simpa [List.findSome?_eq_none_iff.1 e move mem] using some
  | some x =>
    obtain ⟨m, mem', told⟩ := List.exists_of_findSome?_eq_some e
    obtain ⟨o', ho', rfl⟩ := truthful m mem' name place x told
    rw [Option.mem_def, found] at ho'
    cases ho'
    rfl

/-- Names are new, so each oracle of a regular play is the one that its name finds. -/
theorem names_nodup (τ : Tosses) (given : Oracles Name) (s : Strategy Name α) : ∀ moves sent taken,
    s.Regular ((sent.reverse ++ given).map fun o => (o.1, o.2.1)) taken → (∀ o ∈ sent, (sent.reverse ++ given).lookup o.1 = some o.2) →
      (∀ o ∈ (s.play τ given moves sent).sent, ((s.play τ given moves sent).sent.reverse ++ given).lookup o.1 = some o.2) ∧
      ∀ name o, (sent.reverse ++ given).lookup name = some o → ((s.play τ given moves sent).sent.reverse ++ given).lookup name = some o := by
  have coins (moves : List (Move Name)) (count) : Coins count (Strategy.play.values τ moves count) :=
    ⟨by simp [Strategy.play.values], fun coin mem => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 mem; simp [digestBytes, littleEndian]⟩
  induction s with
  | done => exact fun _ _ _ _ h => ⟨h, fun _ _ e => e⟩
  | message _ _ ih => exact fun _ _ _ regular h => ih _ _ _ regular h
  | answer _ _ _ _ ih => exact fun _ _ _ regular h => ih _ _ _ regular.2 h
  | work _ _ ih => exact fun _ _ _ regular h => ih _ _ _ _ regular.2 h
  | coins _ _ ih => exact fun _ _ _ regular h => ih _ _ _ _ (regular.2 _ (coins _ _)) h
  | draw _ _ ih => exact fun _ _ _ regular h => ih _ _ _ _ (regular.2.2 _ (coins _ _)) h
  | oracle name shape leaves next ih =>
    intro moves sent _ regular h
    have keep (n o) (e : (sent.reverse ++ given).lookup n = some o) : ((sent ++ [(name, shape, leaves)]).reverse ++ given).lookup n = some o := by
      have other : n ≠ name := fun same => by
        have := regular.1
        rw [lookup_shape, ← same, e] at this
        cases this
      simpa [List.lookup_cons, beq_false_of_ne other] using e
    have := ih (moves ++ [.oracle name shape]) (sent ++ [(name, shape, leaves)]) 0 (by simpa using regular.2.2) fun o mem => by
      rcases List.mem_append.1 mem with old | last
      · exact keep _ _ (h o old)
      · rw [List.mem_singleton.1 last]; simp
    exact ⟨this.1, fun n o e => this.2 n o (keep n o e)⟩

/-- The leaves as the moves and given salts show them. -/
def leavesAt (moves : List (Move Name)) (name : Name) (salt : ℕ → Bytes) : Leaves := fun place => (salt place, contentAt moves name place)

/-- **What a tree shows**, for an oracle that was sent or is found among the given ones. -/
theorem now_leavesAt {τ : Tosses} {given : Oracles Name} {s : Strategy Name α} (regular : s.Regular (given.map fun o => (o.1, o.2.1)) 0) (t : TL) {name : Name} {o : TreeShape × Leaves}
    (found : (name, o) ∈ (s.play τ given [] []).sent ∨ given.lookup name = some o) :
    t.now o.1 o.2 (opened (s.play τ given [] []).moves name) =
      t.now o.1 (leavesAt (s.play τ given [] []).moves name fun place => (o.2 place).1) (opened (s.play τ given [] []).moves name) := by
  have both := names_nodup τ given s [] [] 0 regular nofun
  exact t.now_congr _ fun p mem => Prod.ext rfl (contentAt_play regular (found.elim (both.1 _) (both.2 _ _)) mem).symm

end FlashProve.Compiler.Twin
