-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/HitsOne.lean: the shut entries of one proof against a guess from all that it shows.
About definitions, not programs.
-/
import Hide.Twin2.HitsRender
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr
variable {Name α A V View R : Type} [DecidableEq Name]

/-- The trees that the moves name have at most N entries, all at listed addresses. -/
def Room (i : Ad → A) (S : Finset A) (O N : ℕ) (moves : List (Move Name)) : Prop :=
  ∑ k ∈ Finset.range O, ((pubOf moves k).elim 0 fun s => (addrs s.1).length) ≤ N ∧ ∀ k, ∀ s ∈ pubOf moves k, ∀ a ∈ addrs s.1, i (a.ad k) ∈ S

theorem Loc.ad_inj {k k' : ℕ} {a b : Loc} (e : a.ad k = b.ad k') : k = k' ∧ a = b := by cases a <;> cases b <;> cases e <;> exact ⟨rfl, rfl⟩

theorem tosses_update {i : Ad → A} (inj : Function.Injective i) (ω : A → Digest) (k : ℕ) (l : Loc) (d : Digest) : tossesAt (Function.update ω (i (l.ad k)) d) i = tossesAt ω i :=
  funext₂ fun _ _ => Function.update_of_ne (fun e => by cases l <;> cases inj e) ..

theorem proof_guess (p : PMF V) {i : Ad → A} (inj : Function.Injective i) (S : Finset A) {O N : ℕ} {δ : ℝ≥0∞} (strat : V → Strategy Name α) (given : V → Oracles Name)
    (view : V → Tosses → View) (kept : V → Tosses → Prop) (mv : View → List (Move Name)) (hmv : ∀ v τ, mv (view v τ) = ((strat v).play τ (given v) [] []).moves)
    (reg : ∀ v, p v ≠ 0 → (strat v).Regular ((given v).map fun o => (o.1, o.2.1)) 0 ∧ ∀ τ, ((strat v).play τ (given v) [] []).sent.length ≤ O)
    (shut : ∀ τ y (g : View → Bytes), eventProbability p {v | kept v τ ∧ ¬ ((strat v).play τ (given v) [] []).Opens y ∧ ((strat v).play τ (given v) [] []).part y = some (g (view v τ))} ≤ δ)
    (label : String) (statement : View → (A → Digest) → Bytes) (seen : View → List (Name × Shown)) (rest : View → (A → Digest) → R)
    (off : ∀ o ω k (l : Loc) d, statement o (Function.update ω (i (l.ad k)) d) = statement o ω ∧ rest o (Function.update ω (i (l.ad k)) d) = rest o ω)
    (guess : R × Bytes × List (BitString × Digest) → BitString) :
    eventProbability (drawn p (treeKeys O) S) {z | let τ := tossesAt z.2.2 i; let o := view z.1 τ; let play := (strat z.1).play τ (given z.1) [] []
      kept z.1 τ ∧ Room i S O N play.moves ∧ ∃ k, ∃ t ∈ play.sent[k]?, ∃ e ∈ (TL.of z.2.2 i k).shut t.2.1 (fun q => (z.2.1 (k, q), (t.2.2 q).2)) (opened play.moves t.1),
        e.2.1 = guess (rest o z.2.2, proofOf z.2.2 i (fun k q => z.2.1 (k, q)) label (statement o z.2.2) play.moves (seen o))} ≤ O / 2 ^ 256 + N / 2 ^ 512 + 3 * O * N * δ := by
  let F : Forest V ℕ A View (R × Bytes × List (BitString × Digest)) :=
    ⟨fun k l => i (l.ad k), fun v ω => view v (tossesAt ω i), fun v ω => kept v (tossesAt ω i) ∧ Room i S O N (mv (view v (tossesAt ω i))),
      fun v ω => contentOf ((strat v).play (tossesAt ω i) (given v) [] []), fun o => pubOf (mv o),
      fun z => let o := view z.1 (tossesAt z.2.2 i); (rest o z.2.2, proofOf z.2.2 i (fun k q => z.2.1 (k, q)) label (statement o z.2.2) (mv o) (seen o))⟩
  have tree : ∀ v τ, p v ≠ 0 → ∀ k, ∀ s ∈ pubOf (mv (view v τ)) k, k < O ∧ ∃ o ∈ ((strat v).play τ (given v) [] []).sent[k]?,
      s = (o.2.1, opened ((strat v).play τ (given v) [] []).moves o.1) ∧ o.2.1.Carries o.2.2 := fun v τ z k s hs => by
    obtain ⟨o, a, b⟩ := pubOf_play (hmv v τ ▸ hs)
    exact ⟨(List.getElem?_eq_some_iff.1 a).1.trans_le ((reg v z).2 τ), o, a, b, regular_sent τ _ _ _ _ [] [] (reg v z).1 nofun o (List.mem_of_getElem? a)⟩
  have ok : F.Ok p (treeKeys O) S (Finset.range O) (Finset.range O ×ˢ spots N) N δ :=
    { inj := fun _ _ _ e => (Loc.ad_inj (inj e)).2
      apart := fun v ω a d k un => by
        obtain ⟨t, -, -, l, -, rfl, -⟩ := not_not.1 un
        simp only [F, tosses_update inj]; exact ⟨k, trivial⟩
      salt := fun v σ ω κ s _ un => congrArg (_, ·) (proofOf_congr _ _ (fun _ _ => rfl) (sameAt_refl ..) fun k y hy => ⟨fun _ _ => rfl, fun _ q hq => by
        have ne : (k, q) ≠ κ := fun e => un fun y' hy' => by subst e; cases Option.mem_unique hy hy'; exact .inl hq
        simp [ne]⟩)
      label := fun v σ ω a d _ un => by
        obtain ⟨t, s, hs, l, -, rfl, no⟩ := not_not.1 un
        simp only [F, tosses_update inj, (off ..).1, (off ..).2]
        refine congrArg (_, ·) (proofOf_congr _ _ (fun a h => (Function.update_of_ne (fun e => h _ _ (inj e)) ..).symm) (sameAt_refl ..) fun k y hy =>
          ⟨fun l' z => Function.update_of_ne (fun e => ?_) .., fun _ _ _ => rfl⟩)
        obtain ⟨rfl, rfl⟩ := Loc.ad_inj (inj e)
        cases Option.mem_unique hy hs; exact no z
      reads := fun v v' σ ω _ _ e => by simp only [F] at e ⊢; rw [e]
      few := fun v ω _ k => k.2.1
      form := fun v ω z k t s hs => by
        obtain ⟨lt, o, -, rfl, c⟩ := tree v _ z t s hs
        refine ⟨⟨c.2.1, c.2.2.1⟩, fun q a _ => mem_treeKeys lt (a.trans_le c.2.1), k.2.2 t _ hs, fun q j part b => Finset.mem_product.2 ⟨Finset.mem_range.2 lt, bare_spots c.1 ?_ b⟩⟩
        refine le_trans ?_ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 lt)).trans k.2.1)
        rw [show pubOf _ t = _ from hs]; rfl
      shut := fun ω t q k g => by
        refine le_trans ?_ (shut (tossesAt ω i) (t, q, k) g)
        rw [event_eq, event_eq]
        refine ENNReal.tsum_le_tsum fun v => ?_
        by_cases z : p v = 0
        · simp [z]
        refine mul_le_mul' le_rfl (Set.indicator_apply_le' (fun ⟨a, s, hs, b⟩ => ?_) fun _ => zero_le)
        obtain ⟨-, o, ho, rfl, c⟩ := tree v _ z t s hs
        exact (Set.indicator_of_mem (by exact ⟨a.1, (bare_part ho c b).2, (bare_part ho c b).1⟩) (1 : V → ℝ≥0∞)).ge }
  refine le_trans ?_ ((ok.guess guess).trans ?_)
  · rw [event_eq, event_eq]
    refine ENNReal.tsum_le_tsum fun z => ?_
    by_cases d : drawn p (treeKeys O) S z = 0
    · simp [d]
    refine mul_le_mul' le_rfl (Set.indicator_apply_le' (fun ⟨a, room, k, t, ht, e, he, x⟩ => ?_) fun _ => zero_le)
    have hp : pubOf (mv (view z.1 (tossesAt z.2.2 i))) k = some (t.2.1, opened ((strat z.1).play (tossesAt z.2.2 i) (given z.1) [] []).moves t.1) := by
      rw [hmv, pubOf, ← play_sent _ _ _ [] [] rfl, List.getElem?_map, Option.mem_def.1 ht]; rfl
    refine le_of_eq (Set.indicator_of_mem ?_ _).symm
    refine ⟨⟨a, hmv .. ▸ room⟩, k, Finset.mem_range.2 (tree _ _ (both_ne d).1 k _ hp).1, _, hp, e, ?_, by simpa only [F, hmv] using x⟩
    simp only [shutOf, F, contentOf, Option.mem_def.1 ht, Option.map_some, Option.getD_some]; exact he
  · rw [Finset.card_range, Finset.card_product, Finset.card_range]
    gcongr
    exact_mod_cast (Nat.mul_le_mul_left O (card_spots N)).trans_eq (by ring)

end FlashProve.Compiler.Twin
