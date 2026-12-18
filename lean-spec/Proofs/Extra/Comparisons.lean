-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Argument.Theorems
import Proofs.Extra.Stored
import Proofs.FirstVersion.Main
import Proofs.Goals.ExtraComparisons
import Proofs.Single.Theorem
import Proofs.Tie.Next

/-! The comparisons with earlier notions, over checked descriptions. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
namespace Proofs.Compare
open Statements Proofs.Front Proofs.Core Proofs.Single Proofs.Argument

attribute [local irreducible] drawSalts withWorkFallback HonestProvers.proveAlone decides HolographicProtocol.commit in
theorem first_eq {D} (I : KeyedIOP D) (s : SpecOnTensors) (H c g)
    (bits : ∀ p w x y, I.iop.WellFormed (0 :: x) y → I.iop.bits p w g (c :: x) y = s.bits (I.weights w) (I.safeguard g) ⟨x, y, c, 0⟩)
    (valid : ∀ p w r, s.IsValid (I.weights w) (I.safeguard g) r ∧ I.iop.WellFormed (0 :: r.prompt) r.output ↔ I.iop.Holds p w g r) :
    I.firstVersion s H c g = (compile ⟨I.iop, H, c, g⟩).copy := by
  simp only [KeyedIOP.firstVersion, ArgumentSystem.copy, compile, HonestProvers.system, List.tail_cons, List.headD_cons, ← valid]
  congr 1; funext w ρ x y
  by_cases h : I.iop.WellFormed (0 :: x) y
  · simp only [bits _ _ _ _ h]
  · simp only [h, and_false, if_false]

theorem _root_.Proved.exactScoresInFirstVersionNotion [KL.Final.Intake] : delta% Statements.Goal.exactScoresInFirstVersionNotion := by
  intro pp c listed exact
  obtain ⟨V, chose, tells, e⟩ := stored_reads pp
  unfold SeparatedParameters.iop
  rw [e]
  intro g H I S IsEmpty
  have small : c < 42 := tells.small c listed
  let setup : PublicSetup := ⟨V, c, small, exact⟩
  have eS : S = (compile (oldFlashProve setup ⟨H, g⟩)).copy :=
    first_eq I pp.onTensors H c g (fun p w x y => tells.bits p w g ⟨x, y, c, 0⟩ small) fun p w r => tells.valid p w g r
  have agree := Proved.definitionsAgree (compile (oldFlashProve setup ⟨H, g⟩))
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := agree
  have serves alone x y : setup.Serves alone x y ↔ pp.onTensors.Permits ⟨x, y, c, 0⟩ ∧ V.iop.WellFormed (0 :: x) y :=
    and_comm.trans (and_congr (tells.lists _ ⟨x, y, c, 0⟩) ⟨fun k => ⟨Nat.succ_pos _, k.2⟩, fun k => ⟨small, k.2⟩⟩)
  refine ⟨fun w x y f r k j lt => (Tie.carries_iff.1 k).2 ▸ Tie.next_token pp.passes chose.is w c x y f lt, ⟨eS ▸ a₂ (Proved.sound ..), eS ▸ a₃ (Proved.soundAndBinding ..), eS ▸ (a₁ _).2.1 (Proved.soundAndBinding ..), fun h C x y π empty => ?_⟩, ?_⟩
  · have := (Proved.noProofIfMalformedOrWrong setup).2 ⟨H, g⟩ h C x y π empty
    refine .trans ?_ (congrArg PMF.pure this)
    rw [← DeterministicAlgorithm.run_toRandomized, ← FirstVersion.R_run, FirstVersion.R_step]
    rfl
  rintro data join A passes ⟨plans, same, ⟨⟩⟩ Served IsProved
  have served : Served = setup.Serves plans.alone := funext₂ fun x y => propext (serves _ x y).symm
  let S₀ := compile (oldFlashProve setup ⟨plans.provers, g⟩)
  have out (w : V.iop.Weights) (x y) : S.IsModelOutput w x y ↔ S₀.IsModelOutput w x y := Iff.rfl
  have proved (w : V.iop.Weights) (x y) : IsProved w x y ↔ setup.Serves plans.alone x y ∧ S₀.IsModelOutput w x y := and_congr (serves _ x y).symm (out w x y)
  have count : min A.batches (2 ^ 15) = finalReplyCount plans.provers := congrArg (min · _) (runs_eq chose.is passes plans same).symm
  have move {p : (T : FlashProve0160.ArgumentSystem) → T.Weights = V.iop.Weights → T.Proof = S₀.Proof → Prop} (k : p S₀.copy rfl rfl) : p S rfl rfl := by
    have : ∀ T (e : T = S₀.copy) a b, p T a b := by rintro _ rfl _ _; exact k
    exact this S eS _ _
  obtain ⟨sim, zk⟩ := Proved.zeroKnowledge setup plans.description plans.alone
  replace zk := zk plans g rfl rfl
  refine ⟨eS ▸ served ▸ (a₄ ..).1 (Proved.complete setup plans g), ?_, eS ▸ (a₆ _).1 (Proved.repliesFit setup plans g).2, ?_⟩
  · exact move (p := fun T a b => FlashProve0160.HandsOutNoProof T (fun w r => ¬ IsProved (cast a w) r.1 r.2) fun π => IsEmpty (Layout := V.iop.BatchLayout) (cast b π))
      ((a₅ ..).1 fun w ρ r h π no => (Proved.noProofIfMalformedOrWrong setup).1 plans g w ρ r h π (mt (proved w r.1 r.2).2 no))
  intro ζ bits
  have told : (fun (w : V.iop.Weights) x y => if setup.Serves plans.alone x y ∧ S₀.IsModelOutput w x y then some (V.iop.bits (plans.alone (c :: x, y)) w g (c :: x) y) else none) =
      fun w x y => if IsProved w x y then some (bits w x y) else none :=
    funext₃ fun w x y => if_ctx_congr (proved w x y).symm (fun a => congrArg some (tells.bits _ w g ⟨x, y, c, 0⟩ small a.1.2)) fun _ => rfl
  replace zk : ZeroKnowledge S₀ sim (fun w x y => if IsProved w x y then some (bits w x y) else none) (min A.batches (2 ^ 15)) zeroKnowledgeErrorAt := by
    rw [count]; exact told ▸ zk
  have z := (a₇ (min A.batches (2 ^ 15)) zeroKnowledgeErrorAt _ fun (w : V.iop.Weights) x y => if IsProved w x y then some (bits w x y) else none).1.1 ⟨sim, zk⟩
  refine ⟨?_, fun fixed => ?_⟩
  · exact move (p := fun T a _ => FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere T (fun _ => True) (fun w r => if IsProved (cast a w) r.1 r.2 then some (bits (cast a w) r.1 r.2) else none) ζ)
      z
  · refine (congrArg (fun T => FlashProve0160.ZeroKnowledgeOn T (fun _ => Served) ζ) eS).mpr ?_
    refine (a₇ (min A.batches (2 ^ 15)) zeroKnowledgeErrorAt _ _).2 Served (fun x y => if k : ∃ w, IsProved w x y then some (bits k.choose x y) else none) sim (fun w x y a b => ?_) zk
    have yes : IsProved w x y := ⟨a, (out w x y).2 b⟩
    have ex : ∃ w, IsProved w x y := ⟨w, yes⟩
    rw [dif_pos ex]
    exact (if_pos yes).trans (congrArg some (fixed _ _ x y yes ex.choose_spec))

theorem reword {X Y K Pf : Type} {h h' : X → Y → Unit → Prop} (e : h = h') {PK c p v v' a b St s q m α ε ε' ζ} (e' : v = v') (le : ∀ n n', ε n n' ≤ ε' n n')
    (k : IsCommitAndProve (R := ⟨X, Y, Unit, Unit, h, fun _ => ()⟩) (Key := K) (Proof := Pf) ⟨PK, c, p, v⟩ ⟨a, b⟩ ⟨St, s, q, m⟩ α ε ζ) :
    IsCommitAndProve (R := ⟨X, Y, Unit, Unit, h', fun _ => ()⟩) (Key := K) (Proof := Pf) ⟨PK, c, p, v'⟩ ⟨a, b⟩ ⟨St, s, q, m⟩ α ε' ζ := by
  subst e e'
  exact ⟨k.1, fun n n' St c p a b => (k.2.1 n n' St c p a b).trans (le n n'), k.2.2⟩

abbrev Alone (P : HolographicProtocol) (p : P.BatchLayout) (r : ProofRequest) : Prop := P.WellFormed (0 :: r.prompt) r.output ∧ P.Admitted p [⟨r.prompt, r.output, 0⟩]

theorem argued {D} (I : KeyedIOP D) (s : SpecOnTensors) (H) {a b S α ε ε' ζ} (k : IsCommitAndProve (I.iop.argument (Alone I.iop) H) ⟨a, b⟩ S α ε ζ) (le : ∀ n n', ε n n' ≤ ε' n n')
    (holds : ∀ w g p r, Alone I.iop p r → (I.iop.Holds p w g r ↔ SpecOnTensors.Holds s (I.weights w) (I.safeguard g) r)) :
    IsCommitAndProve (I.commitAndProve s H) ⟨a, b⟩ ⟨S.1, S.2, S.3, S.4⟩ α ε' ζ := by
  refine reword (h := (I.iop.relation (Alone I.iop)).Holds) (v := (I.iop.argument (Alone I.iop) H).verify) ?_ ?_ le k
  · exact funext₃ fun ⟨w, g⟩ ⟨p, r⟩ _ => propext (and_congr_right (holds w g p r))
  funext ⟨C, C'⟩ ⟨p, r⟩ ⟨π, o⟩
  exact congrArg (fun d : Decidable (Alone I.iop p r) => (decides (α := Unit) do @guard _ _ (Alone I.iop p r) d; I.iop.checkAll C C' r (p, π) o).toRandomized) (Subsingleton.elim (Classical.propDecidable _) instDecidableAnd)

theorem one_le_final (small : Prop) [Decidable small] (n) : (if small then reducedError else soundnessErrorForMany) n 1 ≤ finalSoundnessError n := by
  have : soundnessErrorForMany n 1 ≤ finalSoundnessError n := by
    simp only [soundnessErrorForMany, finalSoundnessError, Nat.cast_one, mul_one]; push_cast; gcongr <;> norm_num
  split; swap; · exact this
  refine le_trans ?_ this
  simp only [soundnessErrorForMany, reducedError]; gcongr; norm_num

theorem _root_.Proved.flashProveIsCommitAndProve [KL.Final.Intake] : delta% Statements.Goal.flashProveIsCommitAndProve := by
  intro pp
  obtain ⟨V, chose, tells, e⟩ := stored_reads pp
  rw [e]
  intro I ε
  let Takes := Alone V.iop
  obtain ⟨E, E', sound, binds, binds'⟩ := Proved.soundWithSmallerError V
  have sound := iopFor_univ V (sound _ (.inl rfl)).2
  have le n : fixedBindingError n ≤ ε n := by simp only [ε, fixedBindingError, bindingErrorForAnyProtocol]; gcongr; norm_num
  refine ⟨E, E', Games.bindsWith_weaken binds le, Games.bindsWith_weaken binds' le, fun data A checked => ?_⟩
  let contents : ParsedProverDescription V := used pp.description data V
  obtain ⟨sim, zk⟩ := single_first (files := V) contents fun _ => false
  let S := steady (oneSim Takes sim)
  refine ⟨fun s => ?_, ⟨S.1, S.2, S.3, S.4⟩, fun H m => ?_⟩
  · obtain ⟨passes, unfixed, -⟩ := plans_give chose.is checked
    obtain ⟨-, -, -, setup⟩ := Proved.witnessesExist V _ passes
    obtain ⟨setup, described⟩ := setup ⟨s.1⟩
    exact ⟨_, { setup with areWitnesses := fun x _ => setup.areWitnesses x trivial }, congrFun described, rfl⟩
  have own s : H s ∈ V.singleProvers contents (fun _ => false) s ∧ (H s).onlineRunsPerCopy = A.batches := by
    obtain ⟨_, plans, same, k⟩ := m s
    have k : H s = plans.provers := congrArg Sigma.fst k
    exact ⟨.inl ⟨plans, funext same, k⟩, k ▸ runs_eq chose.is checked plans same⟩
  have k : IsCommitAndProve (V.iop.argument Takes H) _ S 0 _ _ := ⟨Single.complete H (fun s => single_pass (own s).1) fun _ _ _ t => ⟨rfl, t.2⟩, binding H sound,
    hides H (sim := sim) (N := min A.batches (2 ^ 15)) (ζ' := zeroKnowledgeErrorAt) (fun s n k few => zk s _ (own s).1 n k ((own s).2 ▸ few.trans (min_le_left ..)))
      (fun s p r c t ok => have := faithful_of (own s).1; ⟨⟨rfl, Steps.admitted_nonce V _ _ _ _ t.2⟩, right_of t.2 ok⟩)
      fun n k few => Steps.firstBound_le n (few.trans (min_le_right ..)) (by unfold Prover.most; split <;> norm_num)⟩
  refine argued I pp.onTensors H k (fun n n' => one_le_final _ _) fun w g p r t => ?_
  exact ⟨fun a => ⟨tells.model w, tells.constraints g, ((tells.valid p w g r).2 a).1⟩, fun a => (tells.valid p w g r).1 ⟨a.2.2, t.1⟩⟩

end Proofs.Compare
