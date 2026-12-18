-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGJoined.lean: the steps of InOrder.OwnByKit (KL/KeyedInOrderOwn) over any provider for kits: digests for commitments, a verifier of one kit's files, each kit's own N and links, and first programs tried in a public order.
Definitions, and all four properties from completeness and zero knowledge below. -/
import KL.KeyedInOrderOwn
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Joined
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open Keyed.OwnCounts (PublicParameters)
open InOrder.OwnCounts (Order)
open Keyed.Kits.Outers (Own.linksBelow Own.namedByKit)
variable [Lifetime] {copies : ℕ}
/-- The indexer of the batch programs. -/
abbrev index {pp : PublicParameters} (passes : pp.Passes copies) := Beside.index passes.beside (Beside.roomOf (J := passes.beside) pp.key)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **What proves under a key**, with its simulator. Keys, verifier and extractor don't follow it. -/
structure Below {pp : PublicParameters} (passes : pp.Passes copies) where
  provider : (Beside.outers passes.beside).Made → (Beside.tagged passes.beside).Provider
  simulator : (Own.linksBelow (Beside.outers passes.beside) provider pp.key (index passes)).Simulator Unit
namespace Below
variable {pp : PublicParameters} {passes : pp.Passes copies}
/-- The steps of KL/KeyedGOwnByKit over it. -/
def own (below : Below passes) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Unit pp.Kit := let J := passes.beside
  Own.namedByKit (Beside.outers J) below.provider pp.key (index passes) (Sets.extractor J.sets) (Beside.someSafeguards J) below.simulator
/-- The same, where the key that the order names is tried first. -/
def keyed (below : Below passes) (order : Order) {R} (attempt : Try R below.own.argument) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Bool pp.Kit := below.own.inOrder attempt order.key
variable (passes) in
/-- The provider that fills its tables by a rule, with the simulator of KL/KeyedGKits. -/
def ofRule (rule : Beside.Rule passes.beside) : Below passes := ⟨rule.onceProvider, (passes.keyed rule).simulator⟩
end Below
variable {order : Order}

/-! ## Proofs -/

omit [Lifetime] in
theorem Proof.narrow {Key Model Safeguards Rq : Type} {R R' : Relation Key Model Safeguards Rq Unit} {A : Argument 256 Key Model Safeguards (Option Rq)} {budget S α ζ}
    (less : ∀ key w s r, R.holds key w s r → R.takes key r → R'.holds key w s r ∧ R'.takes key r) :
    Completeness R'.withLinks A budget α ∧ ZeroKnowledge R'.withLinks A budget S ζ → Completeness R.withLinks A budget α ∧ ZeroKnowledge R.withLinks A budget S ζ := by
  intro ⟨a, b⟩
  have fair {w s Z} (k : CommitAndProve.Preprocessing.Fair R.withLinks A budget w s Z) : CommitAndProve.Preprocessing.Fair R'.withLinks A budget w s Z := fun v x e =>
    ⟨fun r y => (less _ _ _ _ ((k v x e).1 r y) ((k v x e).2.1 r y)).1, fun r y => (less _ _ _ _ ((k v x e).1 r y) ((k v x e).2.1 r y)).2, (k v x e).2.2⟩
  refine ⟨⟨a.opens, fun w s V Z k => a.serves w s V Z (fair k)⟩, fun w s t V Z k bound => ?_⟩
  replace b := b w s t V Z (fair k) bound
  obtain ⟨_, _, x⟩ := R; obtain ⟨_, _, y⟩ := R'; cases Subsingleton.elim x y; exact b
omit [Lifetime] in
open CommitAndProve CommitAndProve.Preprocessing.Wrap CommitAndProve.Preprocessing.Proof CommitAndProve.Preprocessing.Wraps in
/-- As Relays.cheats, which reads the keys alone. -/
theorem Proof.via {K M G Rq : Type} {B B' : Argument 256 K M G Rq} (keys : B.Keys → B'.Keys) (index : B'.index = B.index.bind fun o => .pure (o.map keys)) (plain : B'.Commitment → B.Commitment) {E : Extractor B} {E' : Extractor B'} {A : Type} {judge judge' Wrong ε}
    (h : CheatsAtMost B E (Answer := A) judge Wrong ε) (judges : ∀ k c c' a, judge' (keys k) c c' a = judge k (plain c) (plain c') a)
    (same : ∀ k c tr, E'.model (keys k).1.1 c tr = E.model k.1.1 (plain c) tr ∧ E'.safeguards (keys k).1.2 c tr = E.safeguards k.1.2 (plain c) tr) : CheatsAtMost B' E' judge' Wrong ε := by
  intro a b St committer prover x y
  refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (h a b St (fun k => (committer (keys k)).bind fun o => .pure (plain o.1, plain o.2.1, o.2.2)) prover (fun _ => queryBound_map _ _ _ (x _)) y)
  simp only [Argument.withKeysAndTrace, index, withTrace_map, bind, pure]
  refine (Proof.bind_assoc ..).trans (congrArg B.index.withTrace.bind (funext fun o => ?_))
  rcases o with ⟨_ | k, first⟩; · rfl
  simp only [Option.map_some, Proof.bind_assoc, Proof.pure_bind, judges, (same ..).1, (same ..).2]
omit [Lifetime] in
open Keyed.Kits.Outers.Own in
theorem Proof.anyProvider {K : Keyed.Kits} {Y : K.Outers} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index model safeguards} {one other : Y.Made → K.Provider} (S S') {R β ε} :
    let X := namedByKit Y one key index model safeguards S; let X' := namedByKit Y other key index model safeguards S'; let kit name := (key name).1.1
    Binding (X.linking.argument kit) (X.linking.extractor kit X.extractor) β ∧ Soundness (Shown := Option Unit) R (X.linking.argument kit) (X.linking.extractor kit X.extractor) ε →
      Binding (X'.linking.argument kit) (X'.linking.extractor kit X'.extractor) β ∧ Soundness R (X'.linking.argument kit) (X'.linking.extractor kit X'.extractor) ε := by
  intro _ _ _ ⟨⟨a, b, c, d⟩, e⟩
  let A P := ByKit.linked Y P key index
  have made : (A other).index = (A one).index.bind fun o => .pure (o.map fun k => k) := by
    dsimp only [A]; rw [ByKit.index_eq, ByKit.index_eq]; exact .symm (.trans (CommitAndProve.Preprocessing.Proof.bind_assoc ..) rfl)
  refine ⟨⟨via (B := A one) _ made (·) a (fun _ _ _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩, via (B := A one) _ made (·) b (fun _ _ _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩, via (B := A one) _ made (·) c (fun _ _ _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩,
    via (B := A one) _ made (·) d (fun _ _ _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩⟩, via (B := A one) _ made (·) e (fun _ _ _ x => ?_) fun _ _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨_, _, _ | _, _ | ⟨_ | _, _⟩⟩ := x <;> rfl
section
variable {pp : PublicParameters} {R R' : Relation pp.Key pp.Model pp.Safeguards Request Unit} {bit : pp.Key → pp.Model → pp.Safeguards → Request → Bool} {ζ : ℕ → ℝ≥0∞}
variable (pp) in
/-- Each kit's N between its links, and the turns of all. -/
abbrev budget : Budget pp.Key (Option Request) := byGroup pp.kitOf pp.par.turns fun kit => renewing (pp.kit kit).par.links (pp.kit kit).par.requests pp.par.turns
variable (order R R' bit) in
/-- R has the kits' claims and takes total keys alone. What runs is in R': under the key asked, and under the first key tried where the try is kept. -/
structure Covers : Prop where
  same : R.holds = pp.relation.holds
  runs : ∀ key w s r, R.holds key w s r → R.takes key r → ¬(pp.kit key.1.1).first key.1.2.1 ∧ (R'.holds key w s r ∧ R'.takes key r) ∧
    (bit key w s r → (pp.kit key.1.1).first (order pp key.1.1 key.1.2).1 ∧ R'.holds (order.key key) w s r ∧ R'.takes (order.key key) r)
/-- Tries over any argument that serves and hides what runs, binds, and is sound. -/
theorem tried_secure (passes : InOrder.OwnCounts.Passes copies order pp) (X : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Unit pp.Kit) (attempt : Try (R.showing bit) X.argument) {β ε} (runs : Covers order R R' bit) :
    let A := X.linking.argument pp.kitOf; let E := X.linking.extractor pp.kitOf X.extractor
    Completeness R'.withLinks A (budget pp) 0 ∧ ZeroKnowledge R'.withLinks A (budget pp) (X.simulator.linked pp.kitOf) ζ → Binding A E β ∧ Soundness pp.relation.withLinks A E ε →
    (X.inOrder attempt order.key).Secure (R.showing bit) pp.kitOf (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns 0 β ε ζ := by
  intro A E ⟨a, b⟩ ⟨bound, sound⟩; obtain ⟨same, runs⟩ := runs
  obtain ⟨a', b'⟩ := Proof.narrow (fun key w s r x y => (runs key w s r x y).2.1) ⟨a, b⟩
  choose asked back using fun kit => (passes.ordered kit).back
  refine NamedByKey.inOrder_secure (R' := R') _ (fun _ => rfl) (.of_linked ⟨a', bound, ?_, b'⟩) a b (fun _ _ _ _ => same ▸ (passes.claims ..).mp)
    (fun key => ((⟨key.1.1, (asked _ key.1.2).1⟩, key.2), (asked _ key.1.2).2)) (fun _ => rfl) fun key w s r right takes => ?_
  · obtain ⟨_, _, _⟩ := R; cases same; exact sound
  obtain ⟨total, plain, first⟩ := runs key w s r right takes; have back := back _ key.1.2 total
  revert first; cases bit key w s r <;> intro first
  · exact ⟨plain, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.Key), a.2)) back.1⟩
  · exact ⟨(first rfl).2, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.Key), a.2)) (back.2 (first rfl).1)⟩
namespace Below
open Keyed.Kits.Outers
variable {passes : pp.Passes copies} (below : Below passes)
/-- Its steps with the files of KL/KeyedGKits, where step 5 reads all kits' files. -/
abbrev plain := ByKit.linked (Beside.outers passes.beside) below.provider pp.key (index passes)
theorem serves : Completeness R'.withLinks below.plain (budget pp) 0 ∧ ZeroKnowledge R'.withLinks below.plain (budget pp) (below.simulator.linked pp.kitOf) ζ → let A := below.own.linking.argument pp.kitOf
    Completeness R'.withLinks A (budget pp) 0 ∧ ZeroKnowledge R'.withLinks A (budget pp) (below.own.simulator.linked pp.kitOf) ζ := fun k =>
  ⟨Own.ByKit.completeness (Y := Beside.outers passes.beside) passes.beside.keeps k.1, Relays.zeroKnowledge (fun f => ⟨_, Own.ByKit.runs (Y := Beside.outers passes.beside) f⟩) (Own.ByKit.simulates below.simulator) k.2⟩
attribute [local irreducible] Own.namedByKit Soundness in
theorem sound : let A := below.own.linking.argument pp.kitOf; let E := below.own.linking.extractor pp.kitOf below.own.extractor
    Binding A E (fun a b => indexedError (a + b)) ∧ Soundness pp.relation.withLinks A E fun a b => indexedError (a + b) := by
  obtain ⟨rule⟩ := Keyed.OwnCounts.Proof.rulesExist (copies := copies)
  have old := (Keyed.Own.ByKit.Proof.secure passes (rule pp passes)).linked
  exact Proof.anyProvider (Y := Beside.outers passes.beside) (key := pp.key) (index := index passes) (model := Sets.extractor passes.beside.sets) (safeguards := Beside.someSafeguards passes.beside) (R := pp.relation.withLinks) (passes.keyed (rule pp passes)).simulator below.simulator ⟨old.binding, old.soundness⟩
end Below
/-- **All four, for any provider below** that serves and hides what runs. -/
theorem Below.secure (passes : InOrder.OwnCounts.Passes copies order pp) (below : Below passes.once) (attempt : Try (R.showing bit) below.own.argument) (runs : Covers order R R' bit)
    (k : Completeness R'.withLinks below.plain (budget pp) 0 ∧ ZeroKnowledge R'.withLinks below.plain (budget pp) (below.simulator.linked pp.kitOf) ζ) :
    (below.keyed order attempt).Secure (R.showing bit) pp.kitOf (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) ζ :=
  tried_secure passes below.own attempt runs (below.serves k) below.sound
end
end KL.Keyed.Joined
