-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CompileKit.lean: the verifier of a schedule has the form that the compiler asks, and its compiled rounds make few queries. -/
import KL.Cost
import KL.Law
import FaceProof.IopSound
import FaceProof.CodeToyQueries
import FaceProof.LinkQueries
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler Counted
open scoped ENNReal NNRat
open VerifiableInference
variable {α : Type}

/-! ## Any verifier under a layout with salts and places -/

/-- Small trees and tosses, no place twice, and at most so many queries. -/
def Costs : Iop.Verifier ℕ α → ℕ → Prop
  | .accept _, _ | .reject, _ => True
  | .message _ next, n => ∀ m, Costs (next m) n
  | .oracle _ size next, n => size.symbols ≤ 2 ^ 35 ∧ 2 ≤ n ∧ Costs next (n - 2)
  | .toss count next, n => count ≤ 2 ^ 64 ∧ count + 5 ≤ n ∧ ∀ c, Costs (next c) (n - (count + 5))
  | .query names places next, n => places.Nodup ∧ names.length * (places.length * 46) + 1 ≤ n ∧
      ∀ c, Costs (next c) (n - (names.length * (places.length * 46) + 1))

theorem Costs.mono {v : Iop.Verifier ℕ α} : ∀ {a n}, Costs v a → a ≤ n → Costs v n := by
  induction v with
  | accept | reject => exact fun _ _ => trivial
  | message _ _ ih => exact fun h le m => ih m (h m) le
  | oracle _ _ _ ih => exact fun h le => ⟨h.1, h.2.1.trans le, ih h.2.2 (by omega)⟩
  | toss _ _ ih | query _ _ _ ih => exact fun h le => ⟨h.1, h.2.1.trans le, fun c => ih c (h.2.2 c) (by omega)⟩

def plain (work : ℕ → ℕ) : Iop.Layout := ⟨fun _ => (.salted 3 false, false), work, fun _ => some .place, fun _ => false⟩

theorem Costs.regular {work : ℕ → ℕ} (low : ∀ j, work j ≤ 256) {bound : ℝ≥0∞} {v : Iop.Verifier ℕ α} :
    ∀ {n i j k errors}, Costs v n → (∀ e ∈ errors, e ≤ bound) → (v.dress (plain work) i j k).Regular bound errors 0 0 := by
  induction v with
  | accept | reject => exact fun _ _ => trivial
  | message _ _ ih => exact fun h le m => by split <;> exact ih m (h m) le
  | oracle _ _ _ ih => exact fun h le => ⟨trivial, ih h.2.2 le⟩
  | query _ _ _ ih => exact fun h le => ⟨h.1, fun c => ih c (h.2.2 c) le⟩
  | toss count next ih =>
    intro n i j k errors h le
    have toss : (Rounds.draw ((List.range count).map .place) fun coins => (next coins).dress (plain work) i (j + 1) k).Regular bound errors 0 0 := by
      refine ⟨fun cell m => ?_, ?_, fun c => ih c (h.2.2 c) fun e m => le e (List.mem_of_mem_tail m)⟩
      · obtain ⟨a, m', rfl⟩ := List.mem_map.1 m
        exact (List.mem_range.1 m').trans_le h.1
      · cases errors
        exacts [by simp, by simpa using le _ List.mem_cons_self]
    unfold Iop.Verifier.dress
    dsimp only
    split
    exacts [toss, ⟨low j, trivial, toss⟩]

/-- The same with the trees' own rules. -/
def treed (cards work : ℕ → ℕ) : Iop.Layout := { plain work with tree := fun i => treeOf (cards i) }
theorem ruleOf_parts {c k : ℕ} (h : ruleOf c = .parts k) : 2 ≤ k ∧ k ≤ 8 := by
  unfold ruleOf at h
  split at h <;> cases h <;> omega
theorem ruleOf_regular (c n : ℕ) {length : ℕ} (h : 8 ∣ length) : (Iop.Size.tree ⟨n, length⟩ (treeOf c)).Regular := by
  unfold treeOf ruleOf
  split <;> simp only [TreeShape.Regular, Iop.Size.tree, Nat.even_iff] <;> omega
theorem small_rule {n length c : ℕ} (le : n ≤ 2 ^ 35) : Small 35 (Iop.Size.tree ⟨n, length⟩ (treeOf c)) :=
  ⟨(Nat.clog_le_iff_le_pow one_lt_two).2 le, fun _ h => (ruleOf_parts h).2⟩
def Wide : Iop.Verifier ℕ α → Prop
  | .accept _ | .reject => True
  | .message _ next | .toss _ next | .query _ _ next => ∀ m, Wide (next m)
  | .oracle _ size next => (∀ c, (size.tree (treeOf c)).Regular) ∧ Wide next

theorem Costs.regular' {cards work : ℕ → ℕ} (low : ∀ j, work j ≤ 256) {bound : ℝ≥0∞} {v : Iop.Verifier ℕ α} :
    ∀ {n i j k errors}, Costs v n → Wide v → (∀ e ∈ errors, e ≤ bound) → (v.dress (treed cards work) i j k).Regular bound errors 0 0 := by
  induction v with
  | accept | reject => exact fun _ _ _ => trivial
  | message _ _ ih => exact fun h w le m => by split <;> exact ih m (h m) (w m) le
  | oracle _ _ _ ih => exact fun h w le => ⟨w.1 _, ih h.2.2 w.2 le⟩
  | query _ _ _ ih => exact fun h w le => ⟨h.1, fun c => ih c (h.2.2 c) (w c) le⟩
  | toss count next ih =>
    intro n i j k errors h w le
    have toss : (Rounds.draw ((List.range count).map .place) fun coins => (next coins).dress (treed cards work) i (j + 1) k).Regular bound errors 0 0 := by
      refine ⟨fun cell m => ?_, ?_, fun c => ih c (h.2.2 c) (w c) fun e m => le e (List.mem_of_mem_tail m)⟩
      · obtain ⟨a, m', rfl⟩ := List.mem_map.1 m
        exact (List.mem_range.1 m').trans_le h.1
      · cases errors
        exacts [by simp, by simpa using le _ List.mem_cons_self]
    unfold Iop.Verifier.dress
    dsimp only
    split
    exacts [toss, ⟨low j, trivial, toss⟩]

theorem small_salted {n length tree : ℕ} (le : n ≤ 2 ^ 35) : Small 35 (Iop.Size.tree ⟨n, length⟩ (.salted tree false, false)) :=
  ⟨(Nat.clog_le_iff_le_pow one_lt_two).2 le, nofun⟩

theorem level_few : ∀ level : List Bytes, Few (levelAbove level) (level.length / 2) fun above => above.length ≤ (level.length + 1) / 2
  | [] | [_] => done (by simp)
  | _ :: _ :: rest => Counted.step (few_hash _) (fun _ _ => Counted.step (level_few rest) (fun _ h => done (by simp only [List.length_cons]; omega))
      (by simp only [List.length_cons]; omega)) (by simp only [List.length_cons]; omega)
theorem levels_few : ∀ (height : ℕ) (level : List Bytes), Few (levelsAbove height level) level.length Any ∧ Few (rootAbove height level) level.length Any
  | 0, _ => ⟨done trivial, done trivial⟩
  | height + 1, level => ⟨Counted.step (level_few level) (fun above _ => Counted.step (levels_few height above).1 (fun _ _ => done trivial) (by omega)) (by omega),
      Counted.step (level_few level) (fun above _ => few_le (levels_few height above).2 (by omega)) (by omega)⟩
theorem digests_few (one : TreeShape) (small : Small 35 one) (leaf : Compiler.Leaves) :
    Few ((List.range one.leaves).mapM fun place => one.rule.hash place (leaf place).1 (leaf place).2) (one.leaves * 9) fun digests => digests.length = one.leaves := by
  simpa only [List.length_range] using few_mapM (l := List.range one.leaves) fun place _ => few_leaf _ small.2 place _ _
theorem build_few {one : TreeShape} (small : Small 35 one) (plain : one.fours = false) (leaf) : Few (one.build leaf) (one.leaves * 41) Any := by
  unfold TreeShape.build
  refine Counted.step (digests_few one small leaf) (fun digests long => ?_) (by omega)
  rw [if_neg fun h => by simp [h.1] at plain]
  exact Counted.step (levels_few _ _).1 (fun _ _ => done trivial) (by omega)
theorem root_few {one : TreeShape} (small : Small 35 one) (plain : one.fours = false) (leaf) : Few (one.root leaf) (one.leaves * 41) Any := by
  unfold TreeShape.root
  refine Counted.step (digests_few one small leaf) (fun digests long => ?_) (by omega)
  rw [if_neg fun h => by simp [h.1] at plain]
  exact few_le (levels_few _ _).2 (by omega)
theorem few_query {names asked next t} {roots : List (ℕ × TreeShape × Bytes)} {n : ℕ} (small : ∀ e ∈ roots, Small 35 e.2.1)
    (h : ∀ found t, Few ((next found).run t roots) n Any) :
    Few ((Rounds.query (α := α) names asked false next).run t roots) (names.length * (asked.length * 46) + 1 + n) Any := by
  unfold Rounds.run
  refine Counted.step (few_mapM (c := asked.length * 46) fun name _ => ?_) (fun _ _ => Counted.step (liftR (few_flush t)) (fun _ _ => few_le (h _ _) (by omega)) (by omega)) (by omega)
  split
  · rename_i shape root known
    obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 known
    exact few_opening (small (name, shape, root) (by simp)) _ _
  · exact failR

theorem Costs.few' {cards work : ℕ → ℕ} {v : Iop.Verifier ℕ α} : ∀ {n i j k t roots}, Costs v n → (∀ e ∈ roots, Small 35 e.2.1) →
    Few ((v.dress (treed cards work) i j k).run t roots) n Any := by
  induction v with
  | accept => exact fun _ _ => done trivial
  | reject => exact fun _ _ => failR
  | message _ _ ih => exact fun h small => Counted.step (few_read _) (fun _ _ => ih _ (h _) small) (Nat.zero_le _)
  | oracle _ _ _ ih =>
    exact fun h small => Counted.step (few_read _) (fun _ _ => Counted.step (liftR (few_absorb _ _ _)) (fun _ _ =>
      ih h.2.2 (List.forall_mem_cons.2 ⟨small_rule h.1, small⟩)) h.2.1) (Nat.zero_le _)
  | query _ _ _ ih => exact fun h small => few_le (few_query small fun c _ => ih c (h.2.2 c) small) (by have := h.2.1; omega)
  | toss count next ih =>
    intro n i j k t roots h small
    have le := h.2.1
    have toss (t) : Few ((Rounds.draw ((List.range count).map .place) fun coins => (next coins).dress (treed cards work) i (j + 1) k).run t roots) (n - 3) Any := by
      unfold Rounds.run
      refine Counted.step (liftR (few_flush t)) (fun t e => Counted.step (few_mapM (c := 1) fun _ _ => liftR (few_cell _ _)) (fun c _ =>
        Counted.step (liftR (few_absorb_flushed t e _ _)) (fun _ _ => few_le (ih c (h.2.2 c) small) ?_) ?_) ?_) ?_ <;>
        (try simp only [List.length_map, List.length_range]) <;> omega
    unfold Iop.Verifier.dress
    dsimp only
    split
    · exact few_le (toss t) (by omega)
    · unfold Rounds.run
      exact Counted.step (liftR (few_flush t)) (fun t e => Counted.step (few_read _) (fun _ _ => Counted.step (liftR (few_hash _))
        (fun _ _ => Counted.step (guardR _) (fun _ _ => Counted.step (liftR (few_absorb_flushed t e _ _)) (fun _ _ => few_le (toss _) (by omega))
          (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
theorem Costs.few {work : ℕ → ℕ} {v : Iop.Verifier ℕ α} : ∀ {n i j k t roots}, Costs v n → (∀ e ∈ roots, Small 35 e.2.1) →
    Few ((v.dress (plain work) i j k).run t roots) n Any := Costs.few' (cards := fun _ => 0)

/-! ## The verifier of a schedule -/

variable {p : ℕ} [Big p] (cfg : Config) (G : Ground p) (out : Leaves (ZMod p) → Coins (ZMod p) → α)

theorem step_draw {z z' work counts made watch} (h : step cfg z (.draw work counts made watch) = some z') : work ≤ 55 ∧ counts.sum ≤ 2 ^ 60 := by
  simp only [step] at h
  split at h
  exacts [(fun c : _ ∧ _ ∧ _ => ⟨c.1, c.2.1⟩) ‹_›, nomatch h]

theorem verifier_costs : ∀ ms z σ ρ, Costs (verifier cfg G out ms z σ ρ) (ms.map Move.queries).sum
  | [], z, σ, ρ => by unfold verifier; split <;> trivial
  | m :: ms, z, σ, ρ => by
    unfold verifier
    split
    · trivial
    rename_i z' h
    have ih := verifier_costs ms z'
    rw [List.map_cons, List.sum_cons]
    cases m with
    | draw work counts made watch =>
      exact ⟨(step_draw cfg h).2.trans (by norm_num), Nat.le_add_right _ _, fun _ => (ih _ _).mono (by simp [Move.queries])⟩
    | send => exact fun _ => (ih _ _).mono (Nat.le_add_left _ _)
    | commit id n rows =>
      simp only [step] at h
      split at h
      · rename_i c
        exact ⟨c.2.1, Nat.le_add_right _ _, (ih _ _).mono (by simp [Move.queries])⟩
      · cases h
    | query id f M s i r =>
      have : (placesOf (σ M) (s.top + 1) (i.top + 1)).length ≤ s.top + 1 := (List.dedup_sublist _).length_le.trans (by simp)
      refine ⟨List.nodup_dedup _, ?_, fun _ => (ih _ _).mono ?_⟩ <;> simp only [Move.queries, List.length_singleton] <;> omega
    | _ => exact (ih _ _).mono (Nat.le_add_left _ _)

theorem verifier_wide : ∀ ms z σ ρ, Wide (verifier cfg G out ms z σ ρ)
  | [], z, σ, ρ => by unfold verifier; split <;> trivial
  | m :: ms, z, σ, ρ => by
    unfold verifier
    split
    · trivial
    have ih := verifier_wide ms ‹_›
    cases m with
    | draw | send | query => exact fun _ => ih _ _
    | commit => exact ⟨fun _ => ruleOf_regular _ _ (by unfold width; split <;> omega), ih _ _⟩
    | _ => exact ih _ _

theorem tosses_work : ∀ ms z, ∀ q ∈ tosses cfg ms z, q.1 ≤ 55
  | [], _ => nofun
  | m :: ms, z => by
    unfold tosses
    split
    · nofun
    rename_i z' h
    refine List.forall_mem_append.2 ⟨?_, tosses_work ms z'⟩
    split
    exacts [List.forall_mem_singleton.2 (step_draw cfg h).1, nofun]

/-- The domain's name is taken, and no oracle has it. -/
def Apart (z : State) : Prop := dom ∈ z.ids ∧ dom ∉ z.oracles

theorem fix_apart {z z' : State} {id shape shown} (h : z.fix id shape shown = some z') (a : Apart z) : Apart z' ∧ id ≠ dom ∧ z'.oracles = z.oracles := by
  unfold State.fix at h
  split at h
  · cases h
  · cases h
    exact ⟨⟨List.mem_cons_of_mem _ a.1, a.2⟩, fun e => ‹¬ _› (e ▸ a.1), rfl⟩

theorem onSide_apart {z z' : State} {d f} (h : z.onSide d f = some z') (a : Apart z) : Apart z' := by
  obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> cases h
  exact a

theorem step_apart {z z' : State} {m} (h : step cfg z m = some z') (a : Apart z) : Apart z' := by
  cases m <;> simp only [step] at h
  case draw =>
    split at h <;> cases h
    exact ⟨by simp only [State.ids, List.map_append]; exact List.mem_append_right _ a.1, a.2⟩
  case send => exact (fix_apart h a).1
  case commit =>
    split at h
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      have := fix_apart hy a
      exact ⟨this.1.1, fun m => (List.mem_cons.1 m).elim this.2.1.symm a.2⟩
    · cases h
  case query | define =>
    split at h
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (fix_apart hy a).1
    · cases h
  case ghost =>
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (fix_apart hy a).1
    · cases h
  case assert | claim | merge | trust => exact onSide_apart h a
  case pay =>
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact onSide_apart h a
  case learn =>
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> cases h
    exact a
  case choose => split_ifs at h <;> cases h <;> exact a
  case prove | born | invert =>
    split at h <;> cases h
    exact a
  case forget => cases h; exact a
  case live =>
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; exact a
    · obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
      split at h <;> cases h
      exact a

theorem verifier_avoids : ∀ ms z σ ρ, Apart z → (verifier cfg G out ms z σ ρ).Avoids dom
  | [], z, σ, ρ, _ => by unfold verifier; split <;> trivial
  | m :: ms, z, σ, ρ, a => by
    unfold verifier
    split
    · trivial
    rename_i z' h
    have a' := step_apart cfg h a
    have ih σ ρ := verifier_avoids ms z' σ ρ a'
    cases m with
    | draw | send => exact fun _ => ih _ _
    | commit id n rows =>
      simp only [step] at h
      split at h
      · obtain ⟨y, h, -⟩ := Option.map_eq_some_iff.1 h
        exact ⟨(fix_apart h a).2.1, ih _ _⟩
      · cases h
    | query id f M s i r =>
      simp only [step] at h
      split at h
      · rename_i c
        exact ⟨fun m => a.2 (List.mem_singleton.1 m ▸ c.1), fun _ => ih _ _⟩
      · cases h
    | _ => exact ih _ _

/-! ## Credit for work -/

theorem up_sum (l : List ℚ≥0) : (l.map up).sum = up l.sum := by
  induction l with
  | nil => simp [up]
  | cons a l ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, up_add]

theorem credit_plain (l : List (ℕ × ℚ≥0)) :
    (plain fun j => (l.map (·.1)).getD j 0).credit (l.map (up ·.2)) = (l.map fun q => q.2 / 2 ^ q.1).map up := by
  refine List.ext_getElem (by simp [Iop.Layout.credit]) fun i h _ => ?_
  have : i < l.length := by simpa [Iop.Layout.credit] using h
  simp [Iop.Layout.credit, plain, this, up, ENNReal.coe_div]
end KL
