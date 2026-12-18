-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedProver.lean: other steps for the prover of an argument with links by key, under the same keys and verifiers, and what carries over. After KL/KeyedGRunKitsKeys and KeyedGRunKitsKeysWrap. -/
import KL.KeyedGRunKitsKeysWrap
import KL.KeyedRootByKitWrap
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request}
/-- The prover's steps, on any state. -/
structure Prover (M : LinkingByKey A Group) where
  (ModelState State : Type)
  commitModel : A.ModelKey → Model → OracleAlgorithm 256 (A.Commitment × A.CommitProof × ModelState)
  commitSafeguards : A.SafeguardsKey → ModelState → Safeguards → OracleAlgorithm 256 (A.Commitment × A.CommitProof × State)
  modelCoins : ModelState → A.ModelCoins
  safeguardsCoins : State → A.SafeguardsCoins
  prove : A.ProverKey → State → Request → OracleAlgorithm 256 (A.Proof × State)
  renew : A.ModelKey × A.SafeguardsKey → Group → ℕ → State → OracleAlgorithm 256 (M.Link × M.LinkProof × State)
namespace Prover
variable {M : LinkingByKey A Group} (T : Prover M)
def argument : Argument 256 Key Model Safeguards Request :=
  { A with ModelState := T.ModelState, State := T.State, commitModel := T.commitModel, commitSafeguards := T.commitSafeguards, modelCoins := T.modelCoins, safeguardsCoins := T.safeguardsCoins, prove := T.prove }
def linking : LinkingByKey T.argument Group := ⟨M.Link, M.LinkProof, T.renew, M.verifyLink, M.verifyOn⟩
def simulator (S : M.Simulator Shown) : T.linking.Simulator Shown := ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩
end Prover
/-- **Keys, verifiers, extractor and simulator stay**; the prover's steps are these. -/
def NamedByKey.provedBy (X : NamedByKey 256 Key Model Safeguards Request Shown Group) (T : Prover X.linking) : NamedByKey 256 Key Model Safeguards Request Shown Group :=
  ⟨T.argument, T.linking, ⟨X.extractor.model, X.extractor.safeguards⟩, T.simulator X.simulator⟩

/-! ## Proofs -/

namespace Prover
open KL.Keyed.Proof.Serving (mem_then mem_done)
variable {M : LinkingByKey A Group} {T : Prover M} {group : Key → Group}
theorem sameVerify : (T.linking.argument group).verify = (M.argument group).verify := by funext vk cm cm' r π; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl
theorem sameAccepts : (T.linking.argument group).acceptsAll = (M.argument group).acceptsAll := by funext keys cm cm' ⟨k, c, r, π⟩; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl
theorem cheats {E : Extractor A} {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε} (k : CheatsAtMost (M.argument group) (M.extractor group E) judge Wrong ε) :
    CheatsAtMost (T.linking.argument group) (T.linking.extractor group ⟨E.model, E.safeguards⟩) judge Wrong ε := fun a b St c p x y => by
  refine le_of_eq_of_le (congrArg (Pr · _) ?_) (k a b St c p x y)
  exact congrArg (OracleAlgorithm.bind _) (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl)
theorem sound {E : Extractor A} {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {β ε} (a : Binding (M.argument group) (M.extractor group E) β) (b : Soundness R (M.argument group) (M.extractor group E) ε) :
    let B := T.linking.argument group; let E' := T.linking.extractor group ⟨E.model, E.safeguards⟩; Binding B E' β ∧ Soundness R B E' ε :=
  ⟨⟨(cheats a.1 :), (cheats a.2 :), (cheats a.3 :), (cheats a.4 :)⟩, by unfold Soundness; rw [sameAccepts]; exact cheats b⟩
theorem sameIdeal {R : Relation Key Model Safeguards (Option Request) (Option Shown)} (S : M.Simulator Shown) (w s V Z) : idealExp R (T.linking.argument group) ((T.simulator S).linked group) w s V Z = idealExp R (M.argument group) (S.linked group) w s V Z := by
  simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
variable (T) in
/-- At each hash function the steps give only what the steps of the argument can give. -/
structure Within where
  Begun : T.ModelState → A.ModelState → Prop
  Rel : T.State → A.State → Prop
  model : ∀ f ck w, ∀ a ∈ ((T.commitModel ck w).run f).support, ∃ st, (a.1, a.2.1, st) ∈ ((A.commitModel ck w).run f).support ∧ Begun a.2.2 st ∧ T.modelCoins a.2.2 = A.modelCoins st
  safeguards : ∀ f ck s' st s, Begun s' st → ∀ a ∈ ((T.commitSafeguards ck s' s).run f).support, ∃ σ, (a.1, a.2.1, σ) ∈ ((A.commitSafeguards ck st s).run f).support ∧ Rel a.2.2 σ ∧ T.safeguardsCoins a.2.2 = A.safeguardsCoins σ
  prove : ∀ f pk s' σ x, Rel s' σ → ∀ a ∈ ((T.prove pk s' x).run f).support, ∃ τ, (a.1, τ) ∈ ((A.prove pk σ x).run f).support ∧ Rel a.2 τ
  renew : ∀ f ck g n s' σ, Rel s' σ → ∀ a ∈ ((T.renew ck g n s').run f).support, ∃ τ, (a.1, a.2.1, τ) ∈ ((M.renew ck g n σ).run f).support ∧ Rel a.2.2 τ
theorem completeness (within : T.Within) (steady : ∀ f, ∃ keys, A.index.run f = .pure (some keys)) (opens : ∀ f ck w s, false ∉ ((A.opens ck w s).run f).support)
    {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget} (k : Completeness R (M.argument group) budget 0) : Completeness R (T.linking.argument group) budget 0 := by
  let B := M.argument group; let B' := T.linking.argument group
  have runs f : ∃ keys : A.Keys, B.index.run f = .pure (some (keys.withGroups group)) := let ⟨keys, e⟩ := steady f; ⟨keys, by simp only [B, LinkingByKey.argument, run_bind, e, PMF.pure_bind]; rfl⟩
  refine ⟨fun w s => KL.Keyed.Proof.Serving.never fun f out m₀ bad => ?_, fun w s V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun u m₀ ⟨v, e, bad⟩ => ?_))⟩
  · obtain ⟨keys, e⟩ := runs f
    rw [KL.Keyed.Once.Proof.open_run (A := B') e] at m₀
    obtain ⟨yes, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₀
    obtain ⟨⟨cm, π, s'⟩, m₂, m₃⟩ := mem_then.1 m₁; obtain ⟨_, m₄, m₅⟩ := mem_then.1 m₃; obtain ⟨⟨cm', π', σ'⟩, m₆, e'⟩ := mem_then.1 m₄; clear m₄; obtain rfl := mem_done.1 e'
    obtain ⟨st, x, r, c⟩ := within.model f _ w _ m₂; obtain ⟨σ, y, -, c'⟩ := within.safeguards f _ _ st s r _ m₆
    obtain rfl : yes = false := Option.some.inj bad
    refine opens f keys.1 w s (mem_then.2 ⟨_, x, mem_then.2 ⟨_, y, ?_⟩⟩)
    dsimp only at c c' ⊢; rw [← c, ← c']; exact m₅
  refine Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 (le_antisymm (k.serves w s V Z fair f) zero_le)) (show u ∈ ((realExp B w s V Z).run f).support from ?_) ⟨v, e, fun yes => bad ⟨yes.1, fun x m => by rw [sameVerify]; exact yes.2 x m⟩⟩
  clear bad e v
  obtain ⟨keys, ran⟩ := runs f
  rw [Wraps.real_run (A := B') ran] at m₀; erw [Wraps.real_run ran]
  obtain ⟨o, m₁, u₁⟩ := (PMF.mem_support_bind_iff ..).1 m₀; obtain ⟨v, u₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 u₁
  obtain ⟨⟨cm, π, s'⟩, m₂, m₃⟩ := mem_then.1 m₁; obtain ⟨_, m₄, e⟩ := mem_then.1 m₃; obtain ⟨b, m₅, e'⟩ := mem_then.1 m₄
  clear m₀ m₁ m₃ m₄ u₁; obtain rfl := mem_done.1 e'; obtain rfl := mem_done.1 e
  obtain ⟨st, x, r, -⟩ := within.model f _ w _ m₂; obtain ⟨σ, y, r', -⟩ := within.safeguards f _ _ st s r b m₅
  refine (PMF.mem_support_bind_iff ..).2 ⟨(_, fun _ => [], σ), mem_then.2 ⟨_, x, mem_then.2 ⟨_, mem_then.2 ⟨_, y, mem_done.2 rfl⟩, mem_done.2 rfl⟩⟩, (PMF.mem_support_map_iff ..).2 ⟨v,
    Wrap.loop_within (W := Wraps.honest B _ f) (W' := Wraps.honest B' _ f) (fun s' σ => s'.1 = σ.1 ∧ within.Rel s'.2 σ.2) ?_ ?_ _ _ _ _ ⟨rfl, r'⟩ v u₂, rfl⟩⟩
  · intro s' σ q r o m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl, r⟩
  rintro ⟨L, s'⟩ ⟨_, σ⟩ ⟨name, _ | x⟩ ⟨⟨⟩, r⟩ o m <;> obtain ⟨c, m', e⟩ := mem_then.1 m <;> obtain rfl := mem_done.1 e
  · obtain ⟨τ, v, r⟩ := within.renew f _ _ _ _ _ r c m'; exact ⟨_, mem_then.2 ⟨_, v, mem_done.2 rfl⟩, rfl, rfl, r⟩
  · obtain ⟨τ, v, r⟩ := within.prove f _ _ _ _ r c m'; exact ⟨_, mem_then.2 ⟨_, v, mem_done.2 rfl⟩, rfl, rfl, r⟩
end Prover
end CommitAndProve.Preprocessing
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted CommitAndProve.Preprocessing
open CommitAndProve (OracleAlgorithm)
open Keyed.Proof.Serving (mem_then mem_done)
open Indexed (reading)
variable {Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} {M : LinkingByKey A Group} (T : Prover M) {group : Key → Group}
  {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget : Budget Key (Option Request)}
namespace CommitKeys
variable (O : CommitKeys L) (check : O.ModelKey × O.SafeguardsKey → Group → A.Commitment → A.Commitment → M.Link → M.LinkProof → Check Unit)
/-- The steps under commit keys, as CommitKeys.argument adds them. -/
def prover : Prover (O.byKey M check) :=
  { T with
    commitModel := fun key model => (T.commitModel key.1 model).bind fun out => (reading endRule (O.pasteModel key.2 out.1 out.2.1)).bind fun proof => .pure (out.1, proof, out.2.2)
    commitSafeguards := fun key st guard => (T.commitSafeguards key.1 st guard).bind fun out => (reading endRule (O.pasteSafeguards key.2 out.1 out.2.1)).bind fun proof => .pure (out.1, proof, out.2.2)
    renew := fun keys => T.renew (keys.1.1, keys.2.1) }
variable {T}
def proverWithin (k : T.Within) : (O.prover T check).Within where
  Begun := k.Begun
  Rel := k.Rel
  model f ck w a m := by
    obtain ⟨b, m₁, u⟩ := mem_then.1 m; obtain ⟨π, m₂, e⟩ := mem_then.1 u; obtain rfl := mem_done.1 e; obtain ⟨st, v, r⟩ := k.model f _ w b m₁
    exact ⟨st, mem_then.2 ⟨_, v, mem_then.2 ⟨π, m₂, mem_done.2 rfl⟩⟩, r⟩
  safeguards f ck s' st s r a m := by
    obtain ⟨b, m₁, u⟩ := mem_then.1 m; obtain ⟨π, m₂, e⟩ := mem_then.1 u; obtain rfl := mem_done.1 e; obtain ⟨σ, v, r⟩ := k.safeguards f _ _ _ s r b m₁
    exact ⟨σ, mem_then.2 ⟨_, v, mem_then.2 ⟨π, m₂, mem_done.2 rfl⟩⟩, r⟩
  prove := k.prove
  renew f _ := k.renew f _
theorem proverHides (steady : ∀ f, ∃ names, A.index.run f = .pure (some names)) {first each : ℕ} (short : FewAlg O.index first fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) each Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) each Any)
    {S : M.Simulator Shown} {ζ} (below : ZeroKnowledge R (T.linking.argument group) budget ((T.simulator S).linked group) ζ) : let U := O.prover T check
    ZeroKnowledge R (U.linking.argument group) budget ((U.simulator (O.simulatorByKey check S)).linked group) fun t => ζ (t + (first + 2 * each)) + 1 / 2 ^ 250 := by
  intro U
  let old := ByKey.lifts O M check group Indexed.Proof.plainly; let X : Lifts (T.linking.argument group) (U.linking.argument group) := ⟨old.opening, id, id⟩; let m := ByKey.simulates (O := O) (check := check) (group := group) S
  refine Lifts.zeroKnowledge (X := X) (S := (T.simulator S).linked group) (Good := fun h => endRule.on h = h) (fun _ _ => Indexed.Proof.rarely) (fun f e => ?_) (fun start => Indexed.Proof.few_of (Q := Any) ?_)
    ⟨id, m.start, m.answer, fun _ x shown => Eq.trans (by obtain ⟨_, _ | _⟩ := x <;> cases shown <;> rfl) (PMF.map_id _).symm⟩ below
  · obtain ⟨names, k⟩ := steady f; have r := ByKey.runs (O := O) (M := M) (check := check) (group := group) (rule := Indexed.Proof.plainly) e.symm k
    refine ⟨_, _, r.1, r.2, r.3, fun model guard => ?_, fun s key request => Eq.trans (by cases request <;> rfl) (PMF.map_id _).symm⟩
    have k s : (X.opening s).evaluate f = _ := ByKey.opening_eq (O := O) (M := M) (check := check) (group := group) Indexed.Proof.plainly s
    simp only [k, show Indexed.Proof.plainly.on f = endRule.on f from e.symm]
    simp only [U, Argument.commits, LinkingByKey.argument, Prover.argument, prover, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, Indexed.Proof.run_reading]
    rfl
  simp only [X, old, ByKey.lifts, Indexed.Proof.plainly_eq]
  exact FewAlg.bind (P := Any) (FewAlg.bind short (fun _ k => FewAlg.bind (k.1 ..) (fun _ _ => FewAlg.bind (k.2 ..) (fun _ _ => trivial) (by omega)) (by omega)) le_self_add) (fun _ _ => trivial) le_rfl
end CommitKeys
namespace Pins
variable (P : Pins L) (read : M.Link × M.LinkProof → P.Link)
/-- The steps on pinned commitments, as Pins.argument adds them. -/
def prover : Prover (P.byKey M read) where
  ModelState := (A.Commitment × A.CommitProof) × T.ModelState
  State := A.Published × T.State
  commitModel key model := (T.commitModel key model).bind fun out => .pure (P.ofModel out.1, P.showModel (out.1, out.2.1), (out.1, out.2.1), out.2.2)
  commitSafeguards key st safeguards := (T.commitSafeguards key st.2 safeguards).bind fun out => .pure (P.ofSafeguards out.1, P.showSafeguards (out.1, out.2.1), (st.1, out.1, out.2.1), out.2.2)
  modelCoins st := T.modelCoins st.2
  safeguardsCoins st := T.safeguardsCoins st.2
  prove key st request := (T.prove key.2 st.2 request).bind fun out => .pure ((P.brought key.1 st.1, out.1), st.1, out.2)
  renew keys group earlier st := (T.renew keys group earlier st.2).bind fun out => .pure ((out.1, out.2.1), (), st.1, out.2.2)
variable {T}
def proverWithin (k : T.Within) : (P.prover T read).Within where
  Begun a b := a.1 = b.1 ∧ k.Begun a.2 b.2
  Rel a b := a.1 = b.1 ∧ k.Rel a.2 b.2
  model f ck w a m := by
    obtain ⟨b, m₁, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e; obtain ⟨st, v, r, c⟩ := k.model f _ w b m₁
    exact ⟨(_, st), mem_then.2 ⟨_, v, mem_done.2 rfl⟩, ⟨rfl, r⟩, c⟩
  safeguards := by
    rintro f ck ⟨p, s'⟩ ⟨_, st⟩ s ⟨⟨⟩, r⟩ a m
    obtain ⟨b, m₁, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e; obtain ⟨σ, v, r, c⟩ := k.safeguards f _ _ _ s r b m₁
    exact ⟨(_, σ), mem_then.2 ⟨_, v, mem_done.2 rfl⟩, ⟨rfl, r⟩, c⟩
  prove := by
    rintro f pk ⟨p, s'⟩ ⟨_, σ⟩ x ⟨⟨⟩, r⟩ a m
    obtain ⟨b, m₁, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e; obtain ⟨τ, v, r⟩ := k.prove f _ _ _ x r b m₁
    exact ⟨(_, τ), mem_then.2 ⟨_, v, mem_done.2 rfl⟩, rfl, r⟩
  renew := by
    rintro f ck g n ⟨p, s'⟩ ⟨_, σ⟩ ⟨⟨⟩, r⟩ a m
    obtain ⟨b, m₁, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e; obtain ⟨τ, v, r⟩ := k.renew f _ _ _ _ _ r b m₁
    exact ⟨(_, τ), mem_then.2 ⟨_, v, mem_done.2 rfl⟩, rfl, r⟩
theorem proverHides (g : Group) (steady : ∀ f, ∃ names, A.index.run f = .pure (some names)) {S : M.Simulator Shown} {ζ} (below : ZeroKnowledge R (T.linking.argument group) budget ((T.simulator S).linked group) ζ) : let U := P.prover T read
    ZeroKnowledge R (U.linking.argument group) budget ((U.simulator (P.simulatorByKey read S)).linked group) ζ :=
  let P' : Pins (A := T.argument) ⟨M.Link, M.LinkProof, fun keys => T.renew keys g 0, fun _ _ _ _ _ => .pure false, fun _ _ _ _ _ _ => .pure false⟩ :=
    ⟨P.Pinned, P.CommitProof, P.VerifierKey, P.Brought, P.Link, P.ofModel, P.ofSafeguards, P.asModel, P.asSafeguards, P.showModel, P.showSafeguards, P.checkModel, P.checkSafeguards, P.key, P.brought, fun _ => read, P.check⟩
  (Relays.zeroKnowledge (X := ByKey.relays P' T.linking read group) (fun f => let ⟨_, k⟩ := steady f; ⟨_, ByKey.runs k⟩) (ByKey.simulates (T.simulator S)) below :)
end Pins
end KL.Keyed
