-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Proofs.Extra.Comparisons
import Proofs.Family.Published
import Proofs.Stated.PublishedCompare

/-! The comparisons with earlier notions, for the published protocols. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Family
open Statements Proofs.Pair Proofs.Front Proofs.Core Proofs.Single Proofs.Argument Proofs.Compare KL.Final

theorem final_le (n) : finalSoundnessError n ≤ soundnessErrorForOne n := by
  simp only [finalSoundnessError, soundnessErrorForOne]; gcongr; norm_num

def Commits {claim} (P : ExplicitProtocol claim) : Prop :=
    ∃ E E', BindsTo P.iop.commit id E fixedBindingError ∧
      BindsTo P.iop.commitSafeguard id E' fixedBindingError ∧
    ∃ simulator, ∀ x ∈ P.provers,
      IsCommitAndProve (P.iop.commitAndProve P.IsValid x.provers)
        ⟨fun (C, C') Q => do pure (← E C Q, ← E' C' Q),
          fun _ _ _ _ _ => ()⟩ simulator 0
        (soundnessErrorForOne <| · + ·)
        fun n k => if k ≤ claim.bound.batches
          then zeroKnowledgeErrorAt n k else 1

attribute [local irreducible] drawSalts withWorkFallback HonestProvers.proveAlone decides HolographicProtocol.commit HolographicProtocol.commitSafeguard in
/-- One prover for all secrets needs no dependent key. -/
theorem one_prover {D} (I : KeyedIOP D) (s : SpecOnTensors) (H : HonestProvers I.iop) {Ok : I.iop.Secrets → ProofRequest → Prop}
    (ok : ∀ w g r, SpecOnTensors.Holds s (I.weights w) (I.safeguard g) r ↔ Ok (w, g) r) {a b St st q m α ε ε' ζ} (le : ∀ n n', ε n n' ≤ ε' n n')
    (k : IsCommitAndProve (I.commitAndProve s fun _ => H) ⟨a, b⟩ ⟨St, st, q, m⟩ α ε ζ) : IsCommitAndProve (I.iop.commitAndProve Ok H) ⟨a, b⟩ ⟨St, st, q, m⟩ α ε' ζ := by
  have c x : (I.commitAndProve s fun _ => H).commit x = (fun y => (y.1, ⟨y.2.1, y.2.2⟩)) <$> (I.iop.commitAndProve Ok H).commit x := by
    simp only [KeyedIOP.commitAndProve, HolographicProtocol.commitAndProve, map_bind, map_pure]
  have e : (fun (x : I.iop.Secrets) (y : I.iop.BatchLayout × ProofRequest) (_ : Unit) => Alone I.iop y.1 y.2 ∧ s.Holds (I.weights x.1) (I.safeguard x.2) y.2) =
      fun x y _ => Alone I.iop y.1 y.2 ∧ Ok x y.2 := funext₃ fun x y _ => propext (and_congr_right' (ok ..))
  refine reword e rfl le (?_ : IsCommitAndProve _ _ _ α ε ζ)
  obtain ⟨k₁, k₂, k₃⟩ := k
  refine ⟨fun i x u h => ?_, k₂, fun i env fair n j v few => ?_⟩
  · have := k₁ i x u h
    rw [c, bind_map_left] at this; exact this
  · have := k₃ i env fair n j v few
    simp only [c, bind_map_left] at this; exact this

theorem commits_old [Intake] (pp : Given) : let I := pp.published.translated
    ∃ E E', BindsWith I.iop.commit E fixedBindingError ∧ BindsWith I.iop.commitSafeguard E' fixedBindingError ∧
    ∀ d, ∀ bound ∈ flashProveChecker.checkProverDescription pp.description d, ∃ simulator, ∀ x ∈ I.provers d .univ,
      IsCommitAndProve (I.commitAndProve pp.onTensors fun _ => x.1) ⟨fun (C, C') Q => do pure (← E C Q, ← E' C' Q), fun _ _ _ _ _ => ()⟩ simulator 0 (finalSoundnessError <| · + ·)
        fun n k => if k ≤ min bound.batches (2 ^ 15) then zeroKnowledgeErrorAt n k else 1 := by
  obtain ⟨V, chose, tells, e⟩ := stored_reads pp
  rw [e]
  intro I
  let Takes := Alone V.iop
  obtain ⟨E, E', sound, binds, binds'⟩ := Proved.soundWithSmallerError V
  have sound := iopFor_univ V (sound _ (.inl rfl)).2
  refine ⟨E, E', binds, binds', fun data A checked => ?_⟩
  let contents : ParsedProverDescription V := used pp.description data V
  obtain ⟨sim, zk⟩ := single_first (files := V) contents fun _ => false
  let S := steady (oneSim Takes sim)
  refine ⟨⟨S.1, S.2, S.3, S.4⟩, ?_⟩
  rintro _ ⟨plans, same, rfl⟩
  let H (_ : V.iop.Secrets) := plans.provers
  have own s : H s ∈ V.singleProvers contents (fun _ => false) s ∧ (H s).onlineRunsPerCopy = A.batches :=
    ⟨.inl ⟨{ plans with areWitnesses := fun x _ => plans.areWitnesses x trivial }, funext same, rfl⟩, runs_eq chose.is checked plans same⟩
  have k : IsCommitAndProve (V.iop.argument Takes H) _ S 0 _ _ := ⟨Single.complete H (fun s => single_pass (own s).1) fun _ _ _ t => ⟨rfl, t.2⟩, Single.binding H sound,
    Single.hides H (sim := sim) (N := min A.batches (2 ^ 15)) (ζ' := zeroKnowledgeErrorAt) (fun s n k few => zk s _ (own s).1 n k ((own s).2 ▸ few.trans (min_le_left ..)))
      (fun s p r c t ok => have := faithful_of (own s).1; ⟨⟨rfl, Steps.admitted_nonce V _ _ _ _ t.2⟩, right_of t.2 ok⟩)
      fun n k few => Steps.firstBound_le n (few.trans (min_le_right ..)) (by unfold Prover.most; split <;> norm_num)⟩
  refine argued I pp.onTensors H k (fun n n' => one_le_final _ _) fun w g p r t => ?_
  exact ⟨fun a => ⟨tells.model w, tells.constraints g, ((tells.valid p w g r).2 a).1⟩, fun a => (tells.valid p w g r).1 ⟨a.2.2, t.1⟩⟩

/-- The same description under its published separators. -/
abbrev own [Intake] (pp : Proving) : Proving := ⟨pp.toSeparatedParameters.published, pp.proverDescription, pp.bound, pp.proverPasses⟩

attribute [local irreducible] IsCommitAndProve BindsTo BindsWith in
theorem commits [Intake] (pp : Proving) (l u) (few : pp.bound.batches ≤ 2 ^ 15) : Commits (plain (own pp) l pp.bound u) := by
  obtain ⟨E, E', a, b, all⟩ := commits_old pp.toSeparatedParameters
  obtain ⟨⟨St, st, q, m⟩, k⟩ := all _ _ pp.proverPasses
  rw [min_eq_left few] at k
  refine ⟨E, E', binds_to a fun _ _ _ => id, binds_to b fun _ _ _ => id, ⟨St, st, q, m⟩, fun x mem => ?_⟩
  refine one_prover (own pp).translated pp.onTensors x.1 (fun w g r => ?_) (fun _ _ => final_le _) (k x mem)
  rw [isValid_eq]
  exact ⟨fun z => z.2.2, fun z => ⟨(members (own pp).toSeparatedParameters).1 w, (members (own pp).toSeparatedParameters).2 g, z⟩⟩

theorem bits_any (s : SpecOnTensors) (W G x y c n) : s.bits W G ⟨x, y, c, n⟩ = s.bits W G ⟨x, y, c, 0⟩ :=
  congrArg sInf (Set.ext fun _ => exists_congr fun _ => and_congr_left' (Tie.carries_iff.trans (Tie.carries_iff (r := ⟨x, y, c, 0⟩)).symm))

theorem carried {r : ProofRequest} {x} (k : r.Carries x) : x.score.number = some r.score ∧ r.prompt.getD 8 0 = x.temperature := by
  obtain ⟨some, e⟩ := k
  have some' : (encode { families := [] } { x with bits := [] }).output ≠ [] := fun z => some ((congrArg (·.output) e).trans z)
  have z : x.score.number = .some r.score := (Tie.decoded_encode some').2.trans (congrArg (fun y : ProofRequest => Option.some y.score) e).symm
  refine ⟨z, ?_⟩
  rw [show r.prompt = (KL.Eval.toWire { families := [] } x []).1.1.tail from congrArg (·.prompt) e]
  replace some' : (KL.Eval.toWire { families := [] } x []).1.2 ≠ [] := some'
  revert some'; unfold KL.Eval.toWire; rw [z]; split
  · split
    · exact fun _ => rfl
    · exact (absurd rfl ·)
  · exact (absurd rfl ·)

theorem scope_iff {s : SpecOnTensors} {x y c r₀} (small : c < 42) (exact : 7 ∣ c) (some : s.Permits r₀) (e : r₀.score = c) {n} (well : s.WellFormed ⟨x, y, c, 0⟩ n) :
    s.Permits ⟨x, y, c, 0⟩ ↔ ∃ r, ProofRequest.Carries ⟨x, y, c, 0⟩ r ∧ ∀ B ∈ s.text.blocks, ∀ label (D : KL.Eval.Scored), (label, D.written) ∈ B.items → D.Permits r := by
  have rule : ∃ D, s.IsRule D := by_contra fun no => by
    obtain ⟨score, a, -, b⟩ := some
    have := congrArg (·.sum_level) ((b no).1.symm.trans (KL.Eval.Score.number_some a).2)
    rw [e, Nat.mod_eq_zero_of_dvd exact] at this; cases this
  refine ⟨fun ⟨score, a, b, _⟩ => ?_, fun ⟨r, k, b⟩ => ?_⟩
  · obtain ⟨_, k, -⟩ := well
    obtain ⟨⟨u, -, v⟩, -⟩ := Tie.carries_iff.1 k
    have k : ProofRequest.Carries ⟨x, y, c, 0⟩ _ := Tie.carries_iff.2 ⟨⟨u, small, v⟩, rfl⟩
    obtain ⟨z, hot⟩ := carried k
    have same := (KL.Eval.Score.number_some a).2.trans (KL.Eval.Score.number_some z).2.symm
    refine ⟨_, k, fun B m name D o => ?_⟩
    have p := b D ⟨B, m, name, o⟩
    exact ⟨same ▸ p.1, same ▸ p.2.1, hot ▸ p.2.2⟩
  · obtain ⟨z, hot⟩ := carried k
    exact ⟨r.score, z, fun D ⟨B, m, name, o⟩ => have p := b B m name D o; ⟨p.1, p.2.1, hot ▸ p.2.2⟩, (absurd rule ·)⟩

theorem generated [Intake] (pp : Given) (c) (small : c < 42) (exact : 7 ∣ c) : let I := pp.published.translated
    ∀ g H w x y, pp.onTensors.Permits ⟨x, y, c, 0⟩ ∧ I.iop.WellFormed (0 :: x) y → (I.firstVersion pp.onTensors H c g).IsModelOutput w x y →
      pp.onTensors.IsValid (I.weights w) (I.safeguard g) ⟨x, y, c, pp.onTensors.bits (I.weights w) (I.safeguard g) ⟨x, y, c, 0⟩⟩ := by
  obtain ⟨V, chose, tells, e⟩ := stored_reads pp
  rw [e]
  intro I g H w x y k out
  let setup : PublicSetup := ⟨V, c, small, exact⟩
  have t := (told_exact setup H.alone H w g x y).trans (if_pos ⟨⟨⟨small, k.2.2⟩, (tells.lists _ ⟨x, y, c, 0⟩).2 k.1⟩, out⟩)
  have ok := (Option.ite_none_right_eq_some.1 t).1
  have z := ((tells.valid _ w g ⟨x, y, c, V.iop.bits (H.alone (c :: x, y)) w g (c :: x) y⟩).2 ok).1
  exact (congrArg (fun n => pp.onTensors.IsValid (weightsOf V w) (safeguardOf V g) ⟨x, y, c, n⟩) (tells.bits (H.alone (c :: x, y)) w g ⟨x, y, c, 0⟩ small k.2)).mp z

/-- What the page says of an argument system of the first version. -/
def FirstSays {W L : Type} (base : FlashProve0160.ArgumentSystem) (a : base.Weights = W) (b : base.Proof = ((L × IndexKey × ProofStrings) × ℕ × Bytes)) (ε : ℕ → ℝ≥0∞)
    (Covered : List ℕ → List ℕ → Prop) (bits : W → List ℕ → List ℕ → ℕ) (N : ℕ)
    (pr : base.Weights → base.CommitmentRandomness → List ℕ → List ℕ → FlashProve0160.RandomizedAlgorithm base.Proof) : Prop :=
    let S : FlashProve0160.ArgumentSystem := { base with prove := pr }
    let IsEmpty (π : base.Proof) := let ((_, sent), rest) := cast b π; sent = ({}, ProofStrings.empty) ∧ rest = (0, [])
    (FlashProve0160.Sound S FlashProve0160.finalSoundnessError ∧
      FlashProve0160.SoundAndBinding S FlashProve0160.finalBindingError ∧
      FlashProve0160.SoundAndBinding S ε ∧
      ∀ hash C x y π, IsEmpty π → (S.verify C x y π).toRandomized.run hash = PMF.pure false) ∧
    let Proved w x y := Covered x y ∧ S.IsModelOutput w x y
    FlashProve0160.CompleteOn S (fun _ => Covered) 0 ∧
    FlashProve0160.HandsOutNoProof S (fun w (x, y) => ¬ Proved w x y) IsEmpty ∧
    FlashProve0160.AtEveryRequest.WithinBudget S (2 ^ 56) ∧
    let ζ n k := if k ≤ N then zeroKnowledgeErrorAt n k else 1
    FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere S (fun _ => True) (fun w (x, y) => if Proved w x y then some (bits (cast a w) x y) else none) ζ ∧
    ((∀ w w' x y, Proved w x y → Proved w' x y → bits (cast a w) x y = bits (cast a w') x y) → FlashProve0160.ZeroKnowledgeOn S (fun _ => Covered) ζ)

theorem FirstSays.move {W L : Type} {base a b Covered Covered' bits bits' N pr pr'} (k : FirstSays (W := W) (L := L) base a b finalSoundnessError Covered bits N pr) (e : pr = pr') (c : Covered = Covered')
    (same : ∀ w x y, Covered x y → base.IsModelOutput w x y → bits' (cast a w) x y = bits (cast a w) x y) : FirstSays base a b soundnessErrorForOne Covered' bits' N pr' := by
  subst e c
  obtain ⟨⟨k₁, k₂, ⟨E, k₃⟩, k₄⟩, k₅, k₆, k₇, k₈, k₉⟩ := k
  refine ⟨⟨k₁, k₂, ⟨E, fun n n' St d q => ⟨fun p z => ((k₃ n n' St d q).1 p z).trans (final_le _), fun p z => ((k₃ n n' St d q).2 p z).trans (final_le _)⟩⟩, k₄⟩, k₅, k₆, k₇, ?_,
    fun z => k₉ fun w w' x y u v => (same w x y u.1 u.2).symm.trans ((z w w' x y u v).trans (same w' x y v.1 v.2))⟩
  convert k₈ using 1
  funext w ⟨x, y⟩
  exact if_ctx_congr .rfl (fun u => congrArg some (same w x y u.1 u.2)) fun _ => rfl

def Firsts {claim} (P : ExplicitProtocol claim) : Prop :=
    let s := claim.spec
    ∀ score, 7 ∣ score → (∃ x r, P.IsValid x r ∧ r.score = score) → ∀ g, ∀ provers ∈ P.provers,
    let S := P.iop.firstVersion P.IsValid provers.provers score g
    (∀ w x y, P.iop.WellFormed (0 :: x) y → ∀ r, ProofRequest.Carries ⟨x, y, score, 0⟩ r → ∀ j < y.length,
      S.nextToken w (x ++ y.take j) = some (sampledToken (KL.Eval.eval s (P.model w)) r.seed r.temperature (r.prompt ++ r.reply.take j))) ∧
    FirstSays S rfl rfl soundnessErrorForOne (fun x y => P.iop.WellFormed (0 :: x) y ∧ ∃ r, ProofRequest.Carries ⟨x, y, score, 0⟩ r ∧
        ∀ B ∈ s.blocks, ∀ label (D : KL.Eval.Scored), (label, D.written) ∈ B.items → D.Permits r)
      (fun w x y => sInf {n | P.IsValid (w, g) ⟨x, y, score, n⟩}) claim.bound.batches S.prove

attribute [local irreducible] drawSalts withWorkFallback HonestProvers.proveAlone decides HolographicProtocol.commit in
theorem prove_eq {D} (I : KeyedIOP D) (s : SpecOnTensors) (H c g) (only : ∀ w x y n, s.IsValid (I.weights w) (I.safeguard g) ⟨x, y, c, n⟩ → n = s.bits (I.weights w) (I.safeguard g) ⟨x, y, c, 0⟩) :
    (I.firstVersion s H c g).prove = (I.iop.firstVersion (fun x => s.IsValid (I.weights x.weights) (I.safeguard x.safeguard)) H c g).prove := by
  funext w ρ x y
  simp only [KeyedIOP.firstVersion, HolographicProtocol.firstVersion]
  by_cases k : s.IsValid (I.weights w) (I.safeguard g) ⟨x, y, c, s.bits (I.weights w) (I.safeguard g) ⟨x, y, c, 0⟩⟩
  · rw [← only w x y _ (Nat.sInf_mem (s := {n | s.IsValid (I.weights w) (I.safeguard g) ⟨x, y, c, n⟩}) ⟨_, k⟩)]
  · rw [if_neg (mt And.left k), if_neg (mt And.left fun z => k (only _ _ _ _ z ▸ z))]

attribute [local irreducible] drawSalts withWorkFallback HonestProvers.proveAlone decides HolographicProtocol.commit FlashProve0160.Sound FlashProve0160.SoundAndBinding FlashProve0160.CompleteOn
  FlashProve0160.HandsOutNoProof FlashProve0160.AtEveryRequest.WithinBudget FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere FlashProve0160.ZeroKnowledgeOn in
set_option smartUnfolding false in
theorem firsts [Intake] (pp : Proving) (l u) (few : pp.bound.batches ≤ 2 ^ 15) : Firsts (plain (own pp) l pp.bound u) := by
  unfold Firsts
  rw [isValid_eq]
  rintro s c exact ⟨⟨w₀, g₀⟩, r₀, v₀, e₀⟩ g ⟨H, join⟩ mem
  obtain ⟨⟨-, fit⟩, -, -, -, -, iff, -⟩ := Proved.iopMatchesSpec (own pp).toSeparatedParameters
  obtain ⟨V, -, tells⟩ := Core.reads pp.toSeparatedParameters
  have some := ((iff w₀ g₀ r₀).1 v₀).1.1
  have listed : c ∈ pp.onTensors.scores := e₀ ▸ tells.listed _ some
  have small := tells.small c listed
  obtain ⟨a, b, k⟩ := Proved.exactScoresInFirstVersionNotion pp.toSeparatedParameters c listed exact g H
  replace k := k _ join _ pp.proverPasses mem
  rw [min_eq_left few] at k
  have only w x y n (z : pp.onTensors.IsValid ((own pp).translated.weights w) ((own pp).translated.safeguard g) ⟨x, y, c, n⟩) := ((iff w g _).1 z).2.trans (bits_any ..)
  refine ⟨a, ?_⟩
  refine id (α := FirstSays ((own pp).translated.firstVersion pp.onTensors H c g) rfl rfl soundnessErrorForOne (fun x y => (own pp).iop.WellFormed (0 :: x) y ∧ ∃ r, ProofRequest.Carries ⟨x, y, c, 0⟩ r ∧
      ∀ B ∈ s.blocks, ∀ label (D : KL.Eval.Scored), (label, D.written) ∈ B.items → D.Permits r) (fun w x y => sInf {n | pp.onTensors.IsValid ((own pp).translated.weights w) ((own pp).translated.safeguard g) ⟨x, y, c, n⟩}) pp.bound.batches
    ((own pp).iop.firstVersion (fun x => pp.onTensors.IsValid ((own pp).translated.weights x.weights) ((own pp).translated.safeguard x.safeguard)) H c g).prove) (FirstSays.move (base := (own pp).translated.firstVersion pp.onTensors H c g) (a := rfl) (b := rfl)
    (Covered := fun x y => pp.onTensors.Permits ⟨x, y, c, 0⟩ ∧ (own pp).iop.WellFormed (0 :: x) y) (pr := ((own pp).translated.firstVersion pp.onTensors H c g).prove)
    (bits := fun w x y => pp.onTensors.bits ((own pp).translated.weights w) ((own pp).translated.safeguard g) ⟨x, y, c, 0⟩) ⟨b, k.1, k.2.1, k.2.2.1, ?_, k.2.2.2.2⟩ (prove_eq _ _ H c g only) (funext₂ fun x y => propext ?_) fun w x y z out => ?_)
  · exact cast (congrArg (FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere _ _ · _) (funext₂ fun w ⟨x, y⟩ => congrArg (@ite _ _ · _ _) (Subsingleton.elim _ _))) k.2.2.2.1
  · exact and_comm.trans (and_congr_right fun well => let ⟨_, _, well⟩ := (fit ⟨x, y, c, 0⟩).1 well; scope_iff small exact some e₀ well)
  · exact only w x y _ (Nat.sInf_mem (s := {n | pp.onTensors.IsValid _ _ ⟨x, y, c, n⟩}) ⟨_, generated pp.toSeparatedParameters c small exact g H w x y z out⟩)

end Proofs.Family

namespace Proofs.Realized
open Statements Proofs.Family KL.Final
variable [Statements.Aux] (r : Realized)
include r
/-- A property of one protocol, from accepted descriptions under their published separators. -/
theorem atOwn {φ : ∀ {claim}, ExplicitProtocol claim → Prop} (n : Published) [n.Expands]
    (k : ∀ [Intake] (pp : Pair.Proving) l u, pp.bound.batches ≤ 2 ^ 15 → φ (plain (own pp) l pp.bound u))
    (k' : ∀ [Intake] (pp : Pair.Given) l b u, φ (bareOf pp.published none l b u)) : φ ((publishedProtocols Aux.files).protocol n) :=
  r.each n (fun c _ u few => by rw [Closed.explicit_eq (fun _ => c) 0]; exact @k (Closed.intake fun _ => c) (Closed.behind (fun _ => c) 0) _ u few) fun _ c u _ => by
    rw [Closed.explicit_eq (fun _ => c) 0]; exact @k' (Closed.intake fun _ => c) (Closed.before (fun _ => c) 0) _ _ u
end Proofs.Realized

open Proofs
theorem Bridged.publishedProtocolsAreCommitAndProve : delta% Statements.Stated.publishedProtocolsAreCommitAndProve := fun files => letI : Statements.Aux := ⟨files⟩; fun n =>
  realized.net (φ := Family.Commits) n ⟨default, default, Rejects.binds, Rejects.binds, ⟨Unit, fun _ _ => .pure default, fun _ _ => .pure default, fun _ y => y.1.elim⟩, nofun⟩ <| realized.atOwn (φ := Family.Commits) n Family.commits fun pp _ _ _ =>
    let ⟨E, E', a, b, _⟩ := Family.commits_old pp; ⟨E, E', Family.binds_to a fun _ _ _ => id, Family.binds_to b fun _ _ _ => id, ⟨Unit, fun _ _ => .pure default, fun _ _ => .pure default, fun _ _ => .pure ((({}, .empty), []), ())⟩, nofun⟩
attribute [local irreducible] Statements.publishedProtocols FlashProve0160.Sound FlashProve0160.SoundAndBinding FlashProve0160.CompleteOn
  FlashProve0160.HandsOutNoProof FlashProve0160.AtEveryRequest.WithinBudget FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere FlashProve0160.ZeroKnowledgeOn in
set_option smartUnfolding false in
theorem Bridged.publishedExactScoresMeetFirstVersion : delta% Statements.Stated.publishedExactScoresMeetFirstVersion := fun files => letI : Statements.Aux := ⟨files⟩; fun n c exact some g x m =>
  let ⟨a, b, k⟩ := realized.net (φ := Family.Firsts) n (fun _ _ _ => nofun) (realized.atOwn (φ := Family.Firsts) n Family.firsts fun _ _ _ _ _ _ _ _ => nofun) c exact some g x m
  ⟨a, b, k.1, k.2.1, k.2.2.1, cast (congrArg (FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere _ _ · _) (funext₂ fun w ⟨x, y⟩ => congrArg (@ite _ _ · _ _) (Subsingleton.elim _ _))) k.2.2.2.1, k.2.2.2.2⟩
