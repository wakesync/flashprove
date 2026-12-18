-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Caches
import Proofs.Family.ClosedSlots
import Proofs.Stated.PublishedCached

/-! The calls on cache files accept only what the explicit verifiers accept. -/

noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Picked Proofs.Steps Proofs.Calls KL.Entry
open KL.Klv hiding fits checked
open KL.Hash (blake)
open Quick.Run (L)

namespace Closed
/-- The three keys in the string. -/
def keysIn (K : Kept) (s : Bytes) : IndexKey × IndexKey × IndexKey := let own := s.take K.ownLength; let at' g : IndexKey := ⟨(K.stamp g s).take 32, (K.stamp g s).drop 64⟩
  (⟨sealId K.papers.indexFrame own, own⟩, at' false, at' true)

attribute [local irreducible] sealsPass Kept.sealedAll decides sealId in
theorem answers_in (c : Closed) (i : Fin (c.V.last + 1)) {R k} (ready : R ∈ (c.V.variant i).ahead ()) (keys : Bytes)
    (u : k ∈ (keptOf (c.V.contents i).schedules R).sealedAll keys) (bytes C proof requests bySlot) :
    let c' : Closed := { c with indexCommitments _ := keys.toByteArray }; let x := keysIn (keptOf (c.V.contents i).schedules R) keys
    let π : ProofStrings := { proof with weights.key := x.2.1, safeguard.key := x.2.2 }
    c'.separated.answerWithSlots i bytes C proof requests bySlot =
      KeyedIOP.answerWithSlots { c.separated with key _ := x.1, commitKey _ g := bif g then π.safeguard.key else π.weights.key } i bytes C π requests bySlot := by
  intro c' x π
  have back : L (c'.files.raw i).indexCommitments = keys := Quick.Run.L_toByteArray _
  have own : ∀ p ∈ c.separated.batchLayout i bytes, p.1 = i := fun p m => Fin.ext ((placements c.V).1 i bytes p m)
  have one (σ : ProofStrings) (check) : c'.separated.passes i bytes σ check = KeyedIOP.passes { c.separated with key _ := x.1, commitKey _ g := bif g then x.2.2 else x.2.1 } i bytes
      { σ with weights.key := x.2.1, safeguard.key := x.2.2 } check := by
    unfold KeyedIOP.passes
    show Option.any _ (c.separated.batchLayout i bytes) = Option.any _ (c.separated.batchLayout i bytes)
    rcases m : c.separated.batchLayout i bytes with _ | p; · rfl
    obtain rfl := own p m
    have e : parts x.1 x.2.1 x.2.2 = _ := back ▸ cut_eq (raw := c'.files.raw p.1) p ready (back.symm ▸ u)
    obtain ⟨a, b, d⟩ := parts_inj e
    rw [a, b, d]; rfl
  exact Prod.ext (List.map_congr_left fun ⟨r, client, o⟩ _ => one { proof with slotString := client } (c.separated.iop.checkAll C proof.safeguardCommitment r · o))
    (List.map_congr_left fun y _ => one { proof with slotString := [] } (c.separated.iop.checkWithoutMessages C proof.safeguardCommitment y))
end Closed

variable [Statements.Aux] [∀ n : Statements.Published, n.Expands]
/-- What the theorem on cache files asks beside: the first file holds the programs of the protocol. -/
structure RealizedCompare extends RealizedSlots where
  first : ∀ n i, ∀ a ∈ firstFile Aux.files n i, ∃ few : i < (closed n).V.last + 1, Holds (closed n).V ⟨i, few⟩ a

def realizedCompare : RealizedCompare := { realizedSlots with
  first n i a m := by
    unfold firstFile at m; rw [n.rooms_eq] at m
    obtain ⟨_, u, m⟩ := Option.bind_eq_some_iff.1 m; obtain ⟨⟨_, _⟩, z, rfl⟩ := Option.map_eq_some_iff.1 m
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 u; rw [List.getElem_ofFn] at z
    exact ⟨_, (((n.built Aux.files).holds _).filed (KL.Dsl.ok_of z)).1⟩ }

attribute [local irreducible] noteOf blake readKept fits sealingAll verifyHeld held holding leanVerifier Closed.keysIn in
theorem RealizedCompare.cached (r : RealizedCompare) : atFiles% Statements.Stated.cachedVerifierAcceptsOnlyWhatPasses := fun keys n i => by
  obtain ⟨K, kept, e⟩ := r.slotVerifier n
  let c := r.closed n; let x := Closed.keysIn (K i) keys
  refine ⟨x.1, x.2.1, x.2.2, fun written read layout C π requests bySlot ⟨build, t, t', log, log', first, m, sealed, seals, w, yes⟩ => ?_⟩
  refine or_iff_not_imp_right.2 fun apart => ?_
  have apart : Set.InjOn concreteHash {read, written} := by
    rintro _ (rfl | rfl) _ (rfl | rfl) z <;> first | rfl | exact by_contra fun ne => apart (by first | exact ⟨ne, z⟩ | exact ⟨Ne.symm ne, z.symm⟩)
  obtain ⟨few, holds⟩ := r.first n i first m
  let j : Fin (c.V.last + 1) := ⟨i, few⟩
  let c' : Closed := { c with indexCommitments _ := keys.toByteArray }
  obtain ⟨-, K', r', _, u, -, -, -, -, here⟩ := sealingAll_some seals
  obtain ⟨⟨R, ready, eK⟩, -⟩ := kept j
  have same : K' = K i := by
    obtain ⟨R', ready', z⟩ := holds
    cases Option.some.inj (ready.symm.trans ready')
    exact (Option.some.inj (r'.symm.trans z)).trans eK.symm
  rw [same, eK, Quick.Run.L_toByteArray] at u
  have k := (calls (build := build) (slots := bySlot) (o := ⟨log', t'⟩) (layout := layout) (C := C) (π := π) c.V j (raw := c'.files.raw j) (c.kind j) (first := first.toList) (stored := sealed.toList)
    (by rw [forth]; exact holds) (by rw [forth, forth]; exact seals) (by rw [forth]; exact here)).2.1 C π.safeguardCommitment π.batch π.slotString written
    (.inl (.inl ⟨⟨log, t⟩, Option.map_eq_some_iff.2 ⟨_, by dsimp only; rw [forth]; exact w, back _⟩⟩)) read apart
  replace yes := (congrFun (congrFun k _) _).symm.trans yes
  rw [c.checksAll kept e]
  split at yes
  · refine .trans ?_ yes
    refine .trans ?_ (lean_eq (version := "") (raw := c'.files.raw) (data := []) "" j layout C π requests bySlot).symm
    erw [← c'.separated_eq]
    have := c.answers_in j ready keys u layout C π requests bySlot
    rw [← eK] at this
    exact this.symm
  · obtain ⟨a, b⟩ := Prod.mk.inj yes
    cases requests; swap; · cases a
    cases bySlot; swap; · cases b
    rfl
end Proofs

theorem Bridged.cachedVerifierAcceptsOnlyWhatPasses [∀ n : Statements.Published, n.Expands] : delta% Statements.Stated.cachedVerifierAcceptsOnlyWhatPasses := fun files => letI : Statements.Aux := ⟨files⟩; Proofs.realizedCompare.cached
