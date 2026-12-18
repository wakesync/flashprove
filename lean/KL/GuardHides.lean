-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardHides.lean: with a safeguard, kept first attempts show nothing but what clients are told and the verdicts. -/
import KL.GuardCore
import KL.Hides
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]

theorem uniform_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    PMF.uniformOfFintype (A × B) = (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).map (a, ·) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a fun a' ha => by simp [PMF.map_apply, ha.symm], PMF.map_apply, tsum_eq_single b fun b' hb => by simp [hb.symm]]
  simp [PMF.uniformOfFintype_apply, ENNReal.mul_inv]
/-- A kept one-time proof shows what its simulator does. -/
theorem System.once_view {S : System p} {H : Plans} (W : Witness S) (yes : S.accepts) (plans : H.accepts S.toPrograms) (w : S.Weights) (branch : W.branch w < S.batch.rules.length)
    (name string) (coins : Iop.SetupCoins) (places : ℕ → Finset ℕ) (few : ∀ number, #(places number) ≤ if number = 0 then H.spare else H.opens * H.serves) :
    ∃ sim : S.Drawn H → Iop.Offline ℕ, S.simulateOnce H.viewOnce H.size coins = (PMF.uniformOfFintype _).map ([sim ·]) ∧ ∀ t,
      let held := Iop.Scheme.Prover.held (scheme := { S.scheme with copy := (name, S.scheme.copy.2) })
        ⟨w, S.tailOf H t 0, fun _ _ => column S.rows (S.wordOf (S.tailOf H t 1) w.1), fun _ => S.attemptOnce H W false w t⟩ string coins.1
      (held.play coins.2).kept → (sim t).at places = (held.offline coins.2).at places := by
  obtain ⟨seeds, even, core⟩ := S.once_core H W yes plans w branch coins.2 (digestBytes coins.1) places few
  have fixed : H.determined S.toPrograms false := ((of_decide_eq_true plans).2.2.2.2.2.2.2.2.2 false).1
  refine ⟨_, (congrArg (PMF.map _) even.symm).trans (PMF.map_comp ..), fun t => ?_⟩
  intro held kept
  obtain ⟨σ, c, moves, result, answer, table⟩ := core t kept
  have e := S.solved_eq H fixed c
  change S.solved false H.viewOnce _ _ _ _ = _ at e
  simp only [e, answer]
  refine Iop.Offline.mk.injEq .. ▸ ⟨rfl, moves.symm, (congrArg Prod.fst result).symm, (congrArg (fun r => [r.2 1]) result).symm, ?_⟩
  funext number place
  dsimp only
  split
  swap; · rfl
  rename_i mem
  rcases number with _ | _ | number
  · exact ite_congr rfl (fun g => (table 0 g.1 place mem g.2).symm) fun _ => rfl
  · exact ite_congr rfl (fun g => (table 1 g.1 place mem g.2).symm) fun _ => rfl
  · rfl

namespace Guarded
variable (S : Guarded p) (H : PairPlans) (W : S.Witnesses) (T : ServiceTypes) (proof : T.Package → ProofFiles) (safeguard : T.Provider → S.safe.Weights)
  (first : S.Mode) {ε : ℝ≥0∞}
theorem openedOf_le (tosses : Tosses) (g) : #(S.openedOf tosses g) ≤ asked (S.online false) g := by
  refine (List.toFinset_card_le _).trans (le_of_eq ?_)
  generalize (S.toss true tosses).leaves = π
  generalize S.online false = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    cases m <;> simp [asked, queried, List.filter_cons]
    split <;> simp
/-- A mask that passes its check is the one that the check gives. -/
theorem unsealed_eq (yes : S.passes) (plans : H.passes S.toPair) {σ ρ mine} {b : List ℕ → ZMod p} (h : S.ownPass (false, σ, ρ) mine (writeLeaf S.maskShape b)) :
    S.unsealed H (false, σ, ρ) mine = writeLeaf S.maskShape b :=
  View.mask_eq (of_decide_eq_true plans).2.2.2.1 (Pair.ran yes false).2.1 List.mem_cons_self h
theorem batch_view (yes : S.passes) (plans : H.passes S.toPair) (before : Iop.Before (S.honestKinds H T proof) S.Secrets)
    (branch : W.model.branch before.secrets.1 < S.batch.rules.length) (tosses : Tosses) :
    let honest := (S.customs H W T proof safeguard first false).honest
    let shown := (honest.offline before.batch.mode before.secrets before.string before.coins before.randomness).zipIdx.map fun (one, i) =>
      one.at fun _ => S.openedOf tosses (if i = 0 then given else guardWord)
    ∃ seeds : S.Reel H → Tape p H.view.items.length H.size, (PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧ ∀ t, (honest.play before t tosses).kept →
      let σ := S.fitted H.view tosses (S.seenBoth before.batch.mode ((shown.map (·.data 1)).getD 0 ([], [])).1 ((shown.map (·.data 1)).getD 1 ([], [])).1)
        (fun f => (shown.map (·.table 1)).getD (if f = given then 0 else 1) fun _ => []) (seeds t)
      (honest.play before t tosses).moves = movesOf σ (S.online false) ∧ (honest.play before t tosses).result = (false, σ, (S.toss true tosses).coins) ∧
      S.Served H W before.batch.mode before.secrets t (before.batch.members.map fun member => (member.1.prompt, member.1.output)) (false, σ, (S.toss true tosses).coins) := by
  intro honest shown
  have fixed := (of_decide_eq_true plans).2.2.2.2.2.1
  obtain ⟨seeds, even, core⟩ := both_view yes plans branch tosses before.batch.mode before.randomness (before.batch.members.map fun member => (member.1.prompt, member.1.output))
    ((shown.map (·.data 1)).getD 0 ([], [])).1 ((shown.map (·.data 1)).getD 1 ([], [])).1 (fun f => (shown.map (·.table 1)).getD (if f = given then 0 else 1) fun _ => [])
    (fun _ _ => ∅) (fun _ _ _ _ hi => of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true fixed).2.2 _ hi))
    (by exact List.forall_mem_cons.2 ⟨fun place mem lt => (if_pos mem).trans (if_pos (And.intro le_rfl lt)),
      List.forall_mem_singleton.2 fun place mem lt => (if_pos mem).trans (if_pos (And.intro le_rfl lt))⟩)
  refine ⟨seeds, even, fun t kept => ?_⟩
  intro σ
  obtain ⟨σ', c, moves, result, served, -⟩ := core t kept
  have e : σ = _ := fitted_eq fixed c
  rw [result] at served
  rw [e]
  exact ⟨moves, result, served⟩
end Guarded
end KL
