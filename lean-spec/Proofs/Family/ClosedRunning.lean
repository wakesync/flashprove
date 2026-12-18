-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LaterServe
import Proofs.Extra.LiftCounting
import Proofs.Extra.ShowServices
import Proofs.Family.Published
import Proofs.Further.BitsBf16
import Proofs.Further.SystemsLate
import Proofs.Pair.Families
import Proofs.Stated.PublishedRunning

/-! The further theorems on provers of the published protocols, from those on accepted descriptions. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Family
open Statements Proofs.Pair Proofs.Core KL.Final

section Fewer
variable {K Pub I Pf : Type} {Z : StatefulProver K Pub I Pf} {A : Z.Secrets → List I → I → Z.Witness → Prop} (less : ∀ x e i u, A x e i u → Z.Admits x e i u)
include less
def wider {n k} (s : StatefulProver.Session { Z with Admits := A } n k) : Z.Session n k := { s with fair := fun v x u e => less _ _ _ _ (s.fair v x u e) }
set_option smartUnfolding false in
theorem hides_fewer {index S N ζ} (h : Z.Hides index S N ζ) : StatefulProver.Hides { Z with Admits := A } index S N ζ := fun n n' m c => by
  let back (y : K × Z.Session n' (min m N) × InstanceView Pub I Pf) : Option (K × StatefulProver.Session { Z with Admits := A } n' (min m N) × InstanceView Pub I Pf) :=
    if f : ∀ view x u, y.2.1.environment view = some (x, u) → A y.2.1.secrets (view.proofs.map fun (earlier, _) => earlier) x u then some (y.1, { y.2.1 with fair := f }, y.2.2) else none
  have b k (s : StatefulProver.Session { Z with Admits := A } n' (min m N)) v : back (k, wider less s, v) = some (k, s, v) := dif_pos s.fair
  refine le_trans (le_of_eq ?_) ((distance_map (Option.bind · back) _ _).trans (h n n' m fun k => mapped (wider less) (c k)))
  congr 2 <;> erw [after_map (up := id) (down := id) (index := index) (fun _ => rfl) (by simp) (wider less) c] <;> rw [bind_map_left, map_bind] <;> congr 1 <;> funext x <;> rcases x with _ | ⟨keys, session⟩ <;>
    simp only [Option.map_some, Option.map_none, map_bind, map_pure, Option.bind_some, id, b] <;> rfl
theorem runs_fewer {h k x} : StatefulProver.possibleRuns { Z with Admits := A } h k x ⊆ Z.possibleRuns h k x := fun _ ⟨n, m, s, e, v⟩ => ⟨n, m, wider less s, e, v⟩
end Fewer

theorem enforcing_fewer {P : HolographicProtocol} {V V' : P.Secrets → ProofRequest → Prop} (less : ∀ x r, P.WellFormed (0 :: r.prompt) r.output → V' x r → V x r) (H b s t) :
    ∀ x e i u, (P.boundEnforcingProver V' H b s t).Admits x e i u → (P.boundEnforcingProver V H b s t).Admits x e i u := by
  have one x e step u (k : (P.batchProver V' H ⟨1, 1⟩ s).Admits x e step u) : (P.batchProver V H ⟨1, 1⟩ s).Admits x e step u :=
    ⟨k.1, k.2.1, fun p d z => let ⟨a, b, c⟩ := k.2.2 p d z; ⟨a, fun r m => by
      have := b r m
      split <;> rename_i f
      · exact less _ _ f ((if_pos f).mp this)
      · exact (if_neg f).mp this, c⟩⟩
  rintro ⟨x, named⟩ e (step | ⟨n, p, slot, r⟩) u k
  · exact ⟨k.1, one _ _ _ _ k.2⟩
  · exact k.imp fun _ => .imp_right (one _ _ _ _)

section Says
variable {claim : ProtocolClaim} (P : ExplicitProtocol claim)
def Blocks : Prop := let s := claim.spec
    ∃ g key r, P.argument.Serves key r ∧ ∀ block ∈ s.families, ∃ w,
      (match P.model w with
        | .transformer N | .hybrid N | .general N | .bf16 N =>
          N.Instantiates block) ∧
      classRelation.IsValid s (P.model w) (P.constraints g) r
def Kinds : Prop := let s := claim.spec
    open KL.Eval in
    ∃ g key r, P.argument.Serves key r ∧ ∀ N, IsMember s (.bf16 N) →
      ∃ w N', P.model w = .bf16 N' ∧
        (let ends : Bf16.Ends := N.ends
        let head := mat ends.vocab ends.d_model fun _ _ => 0
        (eval s (.bf16 N')).Equivalent
          (eval s (.bf16 { N with ends := { ends with head } }))) ∧
        (let block (N : Network Bf16.scheme) (i k : ℕ) : Option Bf16.Block :=
          N.layers[i]?.bind (·[k]?)
        let kind : Bf16.Sublayer → String
          | .attention _ => "attention" | .mamba2 _ => "mamba2"
          | .latentMoE _ => "latent" | .mlp _ | .moe _ => "gated"
        ∀ i k, ∀ b ∈ block N i k, ∃ b' ∈ block N' i k,
          kind b'.sublayer = kind b.sublayer) ∧
        classRelation.IsValid s (.bf16 N') (P.constraints g) r
def Enforces : Prop :=
    ∀ chosen, claim.bound.Covers chosen →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ x ∈ P.provers,
      let Z := P.iop.boundEnforcingProver P.IsCorrectlyScored x.provers chosen
        .univ
      (∀ t, (Z t).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ own batches published instructions, (published, instructions) ∈
            (Z t).possibleRuns hash keys (own, batches) →
          P.iop.InstructionsPass chosen own.val hash keys published
            instructions) ∧
      let Hides (t : ℕ) (ε : ℝ≥0∞) := ∀ instructions,
        (Z t).Hides P.iop.generateKeys simulator instructions
          fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      (chosen.links = 0 → Hides (2 ^ 15) (1 / 2 ^ 146))
def AnyQueries : Prop :=
    ∀ chosen, claim.bound.Covers chosen →
    ∃ simulator, ∀ x ∈ P.provers, ∀ steps,
      (P.iop.batchProver P.IsValid x.provers chosen .univ).Hides
        P.iop.generateKeys simulator steps fun n k =>
          generalZeroKnowledgeError (2 ^ 51) chosen.links k (n + k + 2 ^ 54) +
            k * (3 * n + 21 * 2 ^ 46 * k + 2 ^ 56) / 2 ^ 231
def Ready (s : KL.Dsl.Spec) : Prop := testModelBlocks s ∧ ∀ other ∈ s.families, ∀ v ∈ other.value.parts, v.field "residual_gain" ∈ [.secret, .word "none"]
end Says

variable [intake : KL.Final.Intake] (pp : Proving) (l : List ℕ) (b : ProofBound) (u : ForBoth ℕ)

theorem blocks (k : Ready pp.spec.resolvedText) : Blocks (plain pp l b u) := by
  obtain ⟨P, y, m, rfl⟩ := (Proved.flashProveIsComplete pp.unseparated).2.1
  obtain ⟨g, key, r, first, _, all⟩ := Proved.blocksHaveSecrets pp.unseparated k.1 _ ⟨y, m, rfl⟩
  by_cases some : ∃ block, block ∈ pp.spec.resolvedText.families
  · obtain ⟨block, o⟩ := some
    exact ⟨g, key, { r with bits := first }, ((all block o).2.2 k.2).1, fun block o => let ⟨_, w, _, a, v⟩ := (all block o).2.2 k.2; ⟨w, a, (valid_iff pp.passes (sets pp g)).1 v⟩⟩
  · obtain ⟨-, -, ⟨w, g⟩, z⟩ := members' pp l b u (whole := True)
    obtain ⟨⟨key, r, a, -⟩, -⟩ := z trivial w g
    exact ⟨g, key, r, a, fun block o => absurd ⟨block, o⟩ some⟩

theorem kinds : Kinds (plain pp l b u) := by
  obtain ⟨P, y, m, rfl⟩ := (Proved.flashProveIsComplete pp.unseparated).2.1
  obtain ⟨g, key, r, a, all⟩ := Proved.sublayerKindsHaveSecrets pp.unseparated _ ⟨y, m, rfl⟩
  refine ⟨g, key, r, a, fun N k => ?_⟩
  obtain ⟨w, N', -, c, d, e, v⟩ := all N ((Tie.served_model _).2 k)
  rw [Tie.served_text] at d
  exact ⟨w, N', c, d, e, (valid_iff pp.passes (sets pp g)).1 v⟩

theorem scored (x r) (f : pp.iop.WellFormed (0 :: r.prompt) r.output) (k : (plain pp l b u).IsCorrectlyScored x r) : pp.onTensors.IsCorrectlyScored (pp.translated.weights x.weights) (pp.translated.safeguard x.safeguard) r := by
  obtain ⟨y, rfl, well, met, bare, bits⟩ := k
  obtain ⟨_, -, _, ⟨some, -⟩, -⟩ := ((Proved.iopMatchesSpec pp.toSeparatedParameters).1.2 _).1 f
  let s := pp.spec.resolvedText; let G := pp.translated.safeguard x.safeguard
  change (encode s y).output ≠ [] at some
  obtain ⟨⟨_, _, _, _, h⟩, -⟩ := Tie.seat pp.passes
  have one := Tie.one_set pp.passes
  have c : (encode s y).Carries y.toRequest := ⟨some, by
    revert some; simp only [encode]; unfold KL.Eval.toWire; simp only [KL.Eval.wireBits, if_true]
    cases y.score.number; · exact (absurd rfl ·)
    cases KL.Eval.wireBits _ s.blocks y.bits; · exact (absurd rfl ·)
    dsimp only; split
    · exact fun _ => rfl
    · exact (absurd rfl ·)⟩
  obtain ⟨t, e, i, -⟩ := sets pp x.safeguard
  have start : s.start = (tensorReaders.constraints s G).start_token := by
    have k {B : KL.Eval.ConstraintSet} (i : B.Instantiates t) : s.start = B.start_token := by
      rw [KL.Dsl.Spec.start, e, List.head?_cons, Option.bind_some, i.2.2.2.2]; cases B.start_token <;> simp
    exact k i
  have added : (tensorReaders.constraints s G).addedTokens = (tensorReaders.constraints s 0).addedTokens := by
    have := (KL.Eval.blocks_zero (spec := s) (g := G)).1
    rw [one, one] at this; exact List.head_eq_of_cons_eq this
  have rule {D} : pp.onTensors.IsRule D ↔ ∃ n, (n, .scored D) ∈ (tensorReaders.constraints s G).items := (Tie.rule_iff h (g := G)).trans (by rw [one]; simp; rfl)
  have d := (Tie.carries_iff.1 c).2
  refine ⟨⟨_, c, by erw [start, ← added]; exact well, fun D k => let ⟨n, o⟩ := rule.1 k; met n D o, fun no => bare fun n D o => no ⟨D, rule.2 ⟨n, o⟩⟩⟩, ?_⟩
  refine Eq.trans ?_ (Tie.bits_at (d ▸ c)).symm
  erw [← d]
  exact congrArg (fun z => (encode s ⟨y.toRequest, z⟩).bits) bits

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides StatefulProver.QueryBound StatefulProver.possibleRuns HolographicProtocol.InstructionsPass in
set_option smartUnfolding false in
theorem enforces (few : b.batches ≤ 2 ^ 15) (e : b = pp.bound) : Enforces (plain pp l b u) := fun chosen k => by
  obtain ⟨S, same, all⟩ := Proved.boundEnforcingProversHide
  let z := batching pp b few e chosen k
  refine ⟨S z, same z, fun x m => ?_⟩
  have less := enforcing_fewer (scored pp l b u) x.provers chosen .univ
  obtain ⟨a, c⟩ := all Unit (fun _ => z) (fun _ => .univ) (fun _ => x) fun _ => m
  refine ⟨fun t => ?_, fun t n => hides_fewer (less t) (hides_one (a t fun _ => n)), fun o n => hides_fewer (less _) (hides_one (c (fun _ => o) fun _ => n))⟩
  obtain ⟨q, d⟩ := Proved.boundEnforcingProversAreComplete z .univ x m t
  refine ⟨?_, fun h keys o own named p i r => d h keys o own named p i (runs_fewer (less t) r)⟩
  unfold StatefulProver.QueryBound at q ⊢; exact q

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides in
theorem anyQueries (few : b.batches ≤ 2 ^ 15) (e : b = pp.bound) : AnyQueries (plain pp l b u) := fun chosen k => by
  obtain ⟨count, ⟨S, all⟩, -⟩ := Proved.batchProversHideAtAnyQueries
  refine ⟨S (batching pp b few e chosen k), fun x m steps => ?_⟩
  rw [isValid_eq]; erw [batch_eq]
  exact hides_one (all Unit (fun _ => batching pp b few e chosen k) (fun _ => _) _ _ steps fun _ => ⟨count _, le_rfl, .univ, x, m, rfl⟩)

attribute [local irreducible] drawSalts withWorkFallback RandomizedAlgorithm.QueryBound in
set_option smartUnfolding false in
theorem batchQueries : ∀ x ∈ (plain pp l b u).provers, ∀ IsValid chosen secrets, ((plain pp l b u).iop.batchProver IsValid x.provers chosen secrets).QueryBound (2 ^ 66) (2 ^ 55) := fun x m _ _ _ =>
  let ⟨⟨a, c⟩, _⟩ := Proved.specifiedProversCanPrecompute.2.1 ⟨pp, ⟨0, 0⟩, ⟨Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩ .univ _ ⟨x, m, rfl⟩
  ⟨fun k s => a k ⟨s.1, trivial⟩, c⟩

theorem represents {w M} (g₀ : pp.iop.Safeguard) (k : pp.toSeparatedParameters.Represents w M) : (plain pp l b u).Represents w M := by
  have e M B (k : classRelation.AreConstraints pp.spec.resolvedText B) : specRelation.IsValid pp.spec.served M ⟨B, []⟩ = classRelation.IsValid pp.spec.resolvedText M B := funext fun _ => propext (valid_iff pp.passes k)
  refine ⟨k.1, ?_, fun B o => ?_⟩
  · obtain ⟨_, z, -⟩ := k.2 _ (sets_iff.2 (sets pp g₀))
    rw [Tie.served_text] at z; exact z
  · obtain ⟨g, -, z⟩ := k.2 ⟨B, []⟩ (sets_iff.2 o)
    exact ⟨g, (e M B o).symm.trans (z.trans (e _ _ (sets pp g)))⟩
end Proofs.Family

namespace Proofs
open Statements Proofs.Family Proofs.Pair

variable [Statements.Aux]
/-- What the further theorems on provers ask of the lists. -/
structure RealizedRunning : Prop where
  blocks : ∀ n ∈ Published.withSeveralBlocks, (2 ≤ n.claim.spec.families.length ∧ n ∉ Published.restricted) ∧ Ready n.claim.spec

omit [Aux] in
theorem several (n : Published) {t p} (e : n.family.spec.resolvedText = t) (k : 2 ≤ t.families.length ∧ Ready t) (h : p) :
    (2 ≤ n.claim.spec.families.length ∧ p) ∧ Ready n.claim.spec := by rw [n.claimed.1]; subst e; exact k.imp_left (⟨·, h⟩)
attribute [local irreducible] KL.Eval.resolve KL.Dsl.Spec.inner Published.claim in
theorem realizedRunning : RealizedRunning := ⟨List.forall_mem_cons.2 ⟨several _ ((KL.Eval.resolved_eq Sets.Hidden.turns).symm.trans Sets.Hidden.read_eq) Sets.Hidden.several (by simp [Published.restricted]), List.forall_mem_cons.2 ⟨several _ ((KL.Eval.resolved_eq Sets.Hidden8K.turns).symm.trans Sets.Hidden8K.read_eq) Sets.Hidden8K.several (by simp [Published.restricted]), List.forall_mem_cons.2 ⟨several _ ((KL.Eval.resolved_eq Sets.Hidden128K.turns).symm.trans Sets.Hidden128K.read_eq) Sets.Hidden128K.several (by simp [Published.restricted]), nofun⟩⟩⟩⟩

def noStrings : ProofStrings := ⟨⟨[], [], none, {}⟩, ⟨[], [], none, {}⟩, fun _ => false, [], []⟩

namespace Realized
variable (r : Realized)
include r
theorem blocks (s : RealizedRunning) [∀ n : Statements.Published, n.Expands] : atFiles% Stated.publishedBlocksHaveSecrets := fun n m =>
  ⟨(s.blocks n m).1.1, r.checked (φ := fun {claim} P => Ready claim.spec → Blocks P) n (fun pp u _ => Family.blocks pp _ _ u) (absurd · (s.blocks n m).1.2) (s.blocks n m).2⟩
theorem kinds [∀ n : Statements.Published, n.Expands] : atFiles% Stated.publishedSublayerKindsHaveSecrets := fun n m =>
  r.checked (φ := Kinds) n (fun pp u _ => Family.kinds pp _ _ u) (absurd · m)
theorem enforces : atFiles% Stated.publishedBoundEnforcingProversAreCompleteAndHide := fun n => r.net (φ := Enforces) n (fun _ _ => ⟨Rejects.idle Rejects.nothing none, fun _ _ _ _ => rfl, nofun⟩) <|
  r.checked (φ := Enforces) n (fun pp u few => Family.enforces pp _ _ u few rfl) fun _ _ _ _ _ _ _ _ =>
  ⟨⟨Unit, fun _ => pure (((fun _ => false), noStrings), ()), fun _ _ => none, fun _ _ => pure (none, ())⟩, fun _ _ _ _ => rfl, fun _ m => m.elim⟩
theorem anyQueries : atFiles% Stated.publishedBatchProversHideAtAnyQueries := fun n => r.net (φ := AnyQueries) n (fun _ _ => ⟨Rejects.idle Rejects.nothing (.empty, []), nofun⟩) <|
  r.checked (φ := AnyQueries) n (fun pp u few => Family.anyQueries pp _ _ u few rfl) fun _ _ _ _ _ _ _ _ =>
  ⟨⟨Unit, fun _ => pure (((fun _ => false), noStrings), ()), fun _ _ => none, fun _ _ => pure ((noStrings, []), ())⟩, fun _ m => m.elim⟩

attribute [local irreducible] drawSalts withWorkFallback RandomizedAlgorithm.QueryBound in
set_option smartUnfolding false in
theorem fewQueries [∀ n : Statements.Published, n.Expands] : atFiles% Stated.publishedBatchProversMakeFewQueries :=
  ⟨fun n => r.checked (φ := fun P => ∀ x ∈ P.provers, ∀ IsValid chosen secrets, (P.iop.batchProver IsValid x.provers chosen secrets).QueryBound (2 ^ 66) (2 ^ 55)) n (fun pp u _ => batchQueries pp _ _ u) fun _ _ _ _ _ _ _ m => m.elim,
    fun _ n chosen ⟨_, m, allowed⟩ => r.jointly (ψ := fun X joint => let P i := (X i).iop; (allIndexers fun i => (P i).generateKeys).toRandomized.QueryBound (2 ^ 71) ∧ ∀ secrets, ∀ J ∈ joint secrets, ∀ IsValid,
        (jointProver P IsValid chosen J secrets).QueryBound (2 ^ 66) (2 ^ 55) ∧ (staggeredProver P IsValid chosen J secrets).QueryBound 0 (2 ^ 56)) n chosen m (fun i => (allowed i).symm) fun _ _ _ _ _ _ => by
      intro z
      obtain ⟨a, c⟩ := Proved.specifiedProversCanPrecompute.2.2.2 z
      exact ⟨a, fun s J m _ => ⟨(c s J m).1.1, (Proved.staggeredBatchProversAreCompleteAndHide.1 z s J m).1⟩⟩⟩

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides StatefulProver.disclosingLater in
set_option smartUnfolding false in
theorem discloseLater : atFiles% Stated.publishedJointProversDiscloseLater := fun n chosen ⟨_, m, allowed⟩ => if x : ¬∀ i, (n i).Expands then
  ⟨Rejects.idle (fun _ => Rejects.nothing) (none, []), fun _ _ _ _ => rfl, fun _ _ m => (by rw [r.idles n x] at m; cases m)⟩ else have := not_not.1 x
  r.jointly (ψ := fun P joint => let ProvingStep := Σ i, DisclosedStep (P i).iop
    ∃ simulator : StatefulSimulator _ _ (ProvingStep × ℕ ⊕ ℕ × ℕ × ProofRequest) _,
      (∀ state step number number', let S := simulator.simulateProof state
        S (.inl (step, number)) = S (.inl (step, number'))) ∧
      ∀ secrets, ∀ J ∈ joint secrets,
      let Z := jointProver (P · |>.iop) (P · |>.IsValid) chosen J secrets
      let read : ProvingStep → Divided ProvingStep (ℕ × ProofRequest) := fun ⟨i, step⟩ => (⟨i, step.read.common⟩, step.read.items)
      let N := ∑ i, ((chosen i).links + 1)
      ∀ (t : StepCount) instructions, (Z.disclosingLater read id t).Hides (allIndexers fun i => (P i).iop.generateKeys) simulator instructions
        fun n _ => if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1) n chosen m (fun i => (allowed i).symm) fun member _ _ _ u _ => by
    intro z
    obtain ⟨-, -, S, same, all⟩ := Proved.batchProversDiscloseLater
    refine ⟨S z, same z, fun s J m => ?_⟩
    rw [show (fun i => (plain (member i) (member i).parameters.lengths (member i).bound (u i)).IsValid) = _ from funext fun i => isValid_eq ..]
    exact fun t n => hides_one (all Unit (fun _ => z) (fun _ => J) (fun _ => s) _ (fun _ => ⟨m, le_rfl⟩) t fun _ => n)

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides InstanceVerifier.steps HolographicProtocol.DisclosedPass HolographicProtocol.checkPublished in
set_option smartUnfolding false in
theorem staggered : atFiles% Stated.publishedStaggeredProversAreCompleteAndHide := fun n chosen ⟨_, m, allowed⟩ => if x : ¬∀ i, (n i).Expands then
  ⟨Rejects.idle () (Rejects.nothing, .empty, []), fun _ _ m => (by rw [r.idles n x] at m; cases m)⟩ else have := not_not.1 x
  r.jointly (ψ := fun P joint => ∃ simulator, ∀ secrets, ∀ J ∈ joint secrets,
      let Z := staggeredProver (P · |>.iop) (P · |>.IsValid) chosen J secrets
      let index := allIndexers fun i => (P i).iop.generateKeys
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∃ published : _ → Publication, ∀ i, let (C, strings) := published i
        C = (published 0).commitment ∧
        (strings.weights.key, strings.safeguard.key) = (keys i).commitKeys ∧
        ((P i).iop.checkPublished (C, strings.safeguardCommitment)
          strings).evaluate hash = true ∧
        (∀ a, (.inl i, a) ∈ view.proofs → a = (published i, strings, [])) ∧
        (∀ step shown answer, (.inr ⟨i, step⟩, shown, answer) ∈ view.proofs →
          shown = published i) ∧
        (P i).iop.DisclosedPass (session.secrets.val i) hash
          (keys i).commitKeys (keys i).indexKey
          { key := published i
            proofs := view.proofs.filterMap fun (step, _, answer) =>
              step.getRight?.bind fun ⟨j, step⟩ =>
                if h : j = i then some (h ▸ step, answer) else none }) ∧
      let N := ∑ i, ((chosen i).links + 1)
      ∀ t : StepCount, Z.Hides index simulator t fun n _ =>
        if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1) n chosen m (fun i => (allowed i).symm) fun member _ _ _ u _ => by
    intro z
    obtain ⟨a, S, all⟩ := Proved.staggeredBatchProversAreCompleteAndHide
    refine ⟨S z, fun s J m => ?_⟩
    rw [show (fun i => (plain (member i) (member i).parameters.lengths (member i).bound (u i)).IsValid) = _ from funext fun i => isValid_eq ..]
    exact ⟨(a z s J m).2, fun t => hides_one (all Unit (fun _ => z) (fun _ => J) (fun _ => s) _ (fun _ => ⟨m, le_rfl⟩) t)⟩

theorem represent [∀ n : Statements.Published, n.Expands] : atFiles% Stated.publishedSharedWeightsRepresentMembers := fun {last} n chosen ⟨_, m, allowed⟩ =>
  r.jointly (ψ := fun {claim} P joint => let variant i := (claim i).definition.proves
    ∀ i M, KL.Eval.IsMember (claim i).spec M →
    ∃ weights : ∀ j, (P j).iop.Weights, (joint {x | ∀ j, (x j).weights = weights j}).Nonempty ∧ ∀ j,
      (variant j = variant i → (P j).Represents (weights j) M) ∧
      (∀ N, M = .bf16 N → variant i ≠ some 1 → ∃ context softmax, (P j).Represents (weights j) (.bf16 (KL.Eval.Bf16.variant N context softmax))) ∧
      ∃ M', KL.Eval.IsMember (claim j).spec M' ∧ (P j).Represents (weights j) M') n chosen m (fun i => (allowed i).symm) fun member _ _ _ u parts => by
    intro z variant i M k
    obtain ⟨weights, some, all⟩ := Further.commitAllMembers.2.1 z i M ((Tie.served_model _).2 k)
    refine ⟨weights, some, fun j => ?_⟩
    obtain ⟨-, -, ⟨_, g⟩, -⟩ := members' (member j) [] ⟨0, 0⟩ (0, 0) (whole := True)
    obtain ⟨carry, M', a, b⟩ := all j
    obtain ⟨c, d⟩ := carry (parts j i)
    exact ⟨fun e => represents _ _ _ _ g (c e), fun N e v => let ⟨x, y, z⟩ := d N e v; ⟨x, y, represents _ _ _ _ g z⟩, M', (Tie.served_model _).1 a, represents _ _ _ _ g b⟩
end Realized
end Proofs

open Proofs
theorem Bridged.publishedBlocksHaveSecrets [∀ n : Statements.Published, n.Expands] : delta% Statements.Stated.publishedBlocksHaveSecrets := fun files => letI : Statements.Aux := ⟨files⟩; realized.blocks realizedRunning
theorem Bridged.publishedSublayerKindsHaveSecrets [∀ n : Statements.Published, n.Expands] : delta% Statements.Stated.publishedSublayerKindsHaveSecrets := fun files => letI : Statements.Aux := ⟨files⟩; realized.kinds
theorem Bridged.publishedBatchProversMakeFewQueries [∀ n : Statements.Published, n.Expands] : delta% Statements.Stated.publishedBatchProversMakeFewQueries := fun files => letI : Statements.Aux := ⟨files⟩; realized.fewQueries
theorem Bridged.publishedBoundEnforcingProversAreCompleteAndHide : delta% Statements.Stated.publishedBoundEnforcingProversAreCompleteAndHide := fun files => letI : Statements.Aux := ⟨files⟩; realized.enforces
theorem Bridged.publishedJointProversDiscloseLater : delta% Statements.Stated.publishedJointProversDiscloseLater := fun files => letI : Statements.Aux := ⟨files⟩; realized.discloseLater
theorem Bridged.publishedBatchProversHideAtAnyQueries : delta% Statements.Stated.publishedBatchProversHideAtAnyQueries := fun files => letI : Statements.Aux := ⟨files⟩; realized.anyQueries
theorem Bridged.publishedStaggeredProversAreCompleteAndHide : delta% Statements.Stated.publishedStaggeredProversAreCompleteAndHide := fun files => letI : Statements.Aux := ⟨files⟩; realized.staggered
theorem Bridged.publishedSharedWeightsRepresentMembers [∀ n : Statements.Published, n.Expands] : delta% Statements.Stated.publishedSharedWeightsRepresentMembers := fun files => letI : Statements.Aux := ⟨files⟩; realized.represent
