-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.OneReference
import Proofs.Bridge.Verifiers
import Proofs.Bridge.JointSame
import Proofs.Bridge.TwinsLemmas
import Proofs.Extra.PublicRuns
import Proofs.Bridge.Stated.Linked
import Proofs.Stated.PublishedGamesRestricted
/-! The theorems on linked and restricted provers say the same in both forms. -/
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge
attribute [local irreducible] Statements.publishedProtocols Statements.sameWeightsProtocols Statements.linkedProvers Statements.restrictedProvers drawSalts withWorkFallback
open Surface (ProtocolName)

theorem over_linked {φ : AuxiliaryFiles → ∀ last, (Fin (last + 1) → ProtocolName) → (Fin (last + 1) → Surface.ProofBound) → (Fin (last + 1) → ForBoth ℕ) → Prop}
    {ψ : AuxiliaryFiles → ∀ last, (Fin (last + 1) → PublishedSameWeights) → (Fin (last + 1) → ChosenProofBound) → (Fin (last + 1) → ForBoth ℕ) → Prop}
    (k : ∀ files last name b n, φ files last name b n ↔ ψ files last (fun i => (name i).old) (fun i => (b i).chosen) n) :
    (∀ files last name b n, φ files last name b n) ↔ ∀ files last name b n, ψ files last name b n :=
  over_names (φ := fun f l a b => ∀ n, φ f l a b n) (ψ := fun f l a b => ∀ n, ψ f l a b n) fun _ _ _ _ => forall_congr' fun _ => k ..

theorem bound_map_iff {α β} (f : α → β) {a : RandomizedAlgorithm α} {t} : (f <$> a).QueryBound t ↔ a.QueryBound t := ⟨Proofs.bound_unmap' f, Proofs.bound_map' f⟩
theorem linked_bound {n} {P T : Fin (n + 1) → HolographicProtocol} {V b} {H : LinkedProvers P T} (r : Reads H) {x run t t'} :
    (Surface.linkedProver (fun i => (P i).slim) (fun i => (T i).slim) V b H.slim x run).QueryBound t t' ↔ (linkedProver P T V (fun i => (b i).chosen) H x run).QueryBound t t' :=
  sim_bound (linkedSim V b H r x run) newAll (fun _ => rfl) (fun _ => rfl) (linked_like V b H r x run)
theorem left_pass {n} {P : Fin n → HolographicProtocol} {β i x h keys p} {l : List ((_ ⊕ β) × _)} {g} (a : ∀ y c, g (.inl y, c) = ownOld P i (y, c)) (b : ∀ y c, g (.inr y, c) = none) :
    OldPass P i x h keys p (leftEntries l) ((leftEntries l).filterMap (ownOld P i)) ↔ (p.2.weights.key, p.2.safeguard.key) = keys.commitKeys ∧ ((P i).checkPublished (p.1, p.2.safeguardCommitment) p.2).evaluate h = true ∧
    (∀ a, (.inl (.inl i), a) ∈ l → a = (p, p.2, [])) ∧ (∀ step shown response, (.inl (.inr ⟨i, step⟩), shown, response) ∈ l → shown = p) ∧
    (P i).DisclosedPass x h keys.commitKeys keys.indexKey { key := p, proofs := l.filterMap g } := by
  simp only [OldPass, left_mem, left_pick _ g a b]
theorem twin_new {T : ExplicitSameWeights} {C M h p r} {s : ProofStrings} {c o} (w : (T.accepts C M (p, r, { s with slotString := c }, o)).evaluate h = true) :
    s.safeguardCommitment = M ∧ (T.slim.accepts C M ⟨p, r, s.new, (c, o)⟩).evaluate h = true := by
  have e := (accepts₁_eq (T := T) C M ⟨p, r, { s with slotString := c }, o⟩).symm.trans (Surface.accepts_new ..)
  by_cases u : s.safeguardCommitment = M
  · exact ⟨u, (congrArg (·.evaluate h) (e.trans (if_pos u))).symm.trans w⟩
  · exact absurd ((congrArg (·.evaluate h) (e.trans (if_neg u))).symm.trans w) nofun
theorem oneReference_of (k : Surface.New.linkedProversAreCompleteAndZeroKnowledge) : OneReference :=
  (over_linked fun _ _ _ _ _ => .rfl).1 fun files last name b number r i w => ((k files name b number (linked_iff.2 r)).2.2.1 i w).imp fun _ k g s => (k g s).imp fun _ a => ⟨some_iff.1 a.1, a.2⟩
theorem same_linked (one : OneReference) : Surface.New.linkedProversAreCompleteAndZeroKnowledge ↔ Stated.linkedProversAreCompleteAndZeroKnowledge := by
  refine over_linked fun files last name b number => ?_
  rw [← linked_iff]; refine imp_congr_right fun r => ?_
  dsimp only; rw [valids_eq]
  refine and_congr (and_congr (index_bound index_eq).symm (forall_congr' fun _ => all_iff.trans (forall₂_congr fun H u => and_congr_right' (and_congr (forall_congr' fun _ => bound_map_iff _)
      (forall_congr' fun i => and_congr_right' ⟨fun k m => reads_box H u i m ▸ k _ _, fun k _ _ => k _⟩)))))
    (and_congr (forall₂_congr fun _ _ => exists_congr fun _ => some_iff) (and_congr (forall₂_congr fun i w => ⟨fun ⟨m, k⟩ g s => let ⟨x, a, c⟩ := k g s; ⟨x, m, some_iff.1 a, c⟩,
      fun _ => (one files last _ _ number (linked_iff.1 r) i w).imp fun _ k g s => (k g s).imp fun _ a => ⟨some_iff.2 a.1, a.2⟩⟩) ?_))
  refine recast_iff oldAll newAll id id bothOld bothNew (fun S k x J u => ?_) fun S k x => all_iff.2 fun J u => ?_
  · obtain ⟨q, c, z⟩ := k x _ ⟨J, u, rfl⟩
    have rd := reads_box J u
    refine ⟨(linked_bound rd).1 q, fun h keys m t j s v o y ref e => ?_, fun s => sim_old (linkedSim _ _ J rd _ _) all_back index_eq (z s) le_rfl⟩
    cases (keys_mem index_eq).1 m
    obtain ⟨_, l, m, -, d⟩ := of_session (linkedSim _ _ J rd _ _) o ⟨(y, ref), e ▸ s.secrets.2⟩ (Subtype.ext e)
    obtain ⟨p, C, C', ρ, c⟩ := c h y ref _ l m
    rw [d]
    refine ⟨allOld p, C, C', ρ, fun i => ?_⟩
    obtain ⟨a, f, g⟩ := c i
    have f := staggered_iff.1 f; erw [← Surface.left_mapped] at f
    have f' := fun g a b => (left_pass (g := g) a b).1 f
    have ⟨f1, f2, f3, f4, _⟩ := f' (fun | (.inl y, c) => ownOld _ i (y, c) | (.inr _, _) => none) (fun _ _ => rfl) fun _ _ => rfl
    refine ⟨Prod.ext a.1 a.2, f1, f2, f3, f4, (f' _ (by exact fun _ _ => rfl) (by exact fun _ _ => rfl)).2.2.2.2, fun y m => ?_⟩
    obtain ⟨y', m', rfl⟩ := mem_old.1 m
    obtain ⟨s, part, rfl, w⟩ := g y' m'
    exact ⟨_, part.1, part.2, rfl, (congrArg (·.evaluate h) (accepts_eq ..)).symm.trans w⟩
  · obtain ⟨q, c, z⟩ := k x J u
    have rd := reads_box J u
    refine ⟨(linked_bound rd).2 q, fun h y ref held l m => ?_, fun s => sim_new (linkedSim _ _ J rd _ _) all_back index_eq (z s)⟩
    obtain ⟨t, j, s, a, v, o, -, d⟩ := to_session (linkedSim _ _ J rd _ _) m
    obtain ⟨p, C, C', ρ, c⟩ := c h _ ((keys_mem index_eq).2 rfl) t j s v o y ref (congrArg Subtype.val a)
    rw [d] at c
    refine ⟨allNew p, C, C', ρ, fun i => ?_⟩
    obtain ⟨a, f1, f2, f3, f4, f5, g⟩ := c i
    have f := (left_pass (fun _ _ => rfl) fun _ _ => rfl).2 ⟨f1, f2, f3, f4, f5⟩
    erw [Surface.left_mapped] at f
    refine ⟨Prod.ext_iff.1 a, staggered_iff.2 f.bare, fun y m => ?_⟩
    obtain ⟨s, c, o, e, w⟩ := g _ (mem_old.2 ⟨y, m, rfl⟩)
    obtain ⟨u, w⟩ := twin_new w
    exact ⟨s.new, (c, o), (congrArg bothNew e).trans (congrArg (fun z => (_, (z, _), _)) u), w⟩

abbrev shownOld (x : Surface.Publication × Commitment × Surface.SharedProof) : Publication × ProofStrings := (x.1.old, commonOld x.2)
abbrev shownNew (x : Publication × ProofStrings) : Surface.Publication × Commitment × Surface.SharedProof := (Surface.Publication.new x.1, commonNew x.2)
section
variable {K K₀ P P' X Y Y' C D D' : Type} {Z : Surface.StatefulProver K P' X Y'} {Z₀ : StatefulProver K₀ P X Y} {f : K → K₀} (c : Surface.Sim (Z₀.pull f) Z)
  {read read' : X → Divided C (ℕ × ProofRequest)} {split : Y → Divided D (Bytes × Bytes)} {split' : Y' → Divided D' (Bytes × Bytes)} (g : D' → D) (g' : D → D') (fg : ∀ x, g' (g x) = x)
  (e : ∀ y, split (c.gY y) = Prod.map g id (split' y)) {t : ℕ}
def bitsSim : Surface.Sim ((Z₀.pull f).disclosingBitsLater read split t) (Z.disclosingBitsLater read split' t) :=
  simLater c (fun y => ((read y).1, (read y).2.flatMap fun z : ℕ × ProofRequest => [((z.1, Sum.inl z.2) : ℕ × (ProofRequest ⊕ ℕ)), (z.1, Sum.inr z.2.bits)]))
    (fun y => ((split y).1, (split y).2.flatMap fun z : Bytes × Bytes => [(z.1, z.2), ([], z.2)])) (fun y => ((split' y).1, (split' y).2.flatMap fun z : Bytes × Bytes => [(z.1, z.2), ([], z.2)])) g g' fg (fun y => by rw [e]; rfl) t
include c fg e
variable (r : read = read') {index : DeterministicAlgorithm K} {index₀ : DeterministicAlgorithm (Option K₀)} {b : K₀ → K}
include r
theorem later_all (gf : ∀ k, b (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {ε} (h : ∀ N, (Z₀.disclosingBitsLater read' split t).IsZeroKnowledge index₀ S N (upTo64 ε)) :
    (Z.disclosingBitsLater read split' t).IsZeroKnowledge index ((S.pull f).recast c.fP (Prod.map (Option.map g') id)) (Surface.errorUpTo ⊤ ε) :=
  via_all (bitsSim c g g' fg e) (r ▸ disclosingBitsLater_pull ..) gf i h
theorem later_old (gf : ∀ k, b (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {N : ℕ} {ε} (h : (Z.disclosingBitsLater read split' t).IsZeroKnowledge index S (Surface.errorUpTo ⊤ ε)) :
    (Z₀.disclosingBitsLater read' split t).IsZeroKnowledge index₀ ((S.recast c.gP (Prod.map (Option.map g) id)).pull b) N (upTo64 ε) :=
  via_old (bitsSim c g g' fg e) (r ▸ disclosingBitsLater_pull ..) gf i h le_top
theorem later_of {h keys t' k} {s : (Z₀.disclosingBitsLater read' split t).Session t' k} {v} (o : v ∈ ((s.real (f keys)).run h).support) :
    ∃ x p l, (p, l) ∈ (Z.disclosingBitsLater read split' t).possibleRuns h keys x ∧ v.proofs = l.map (Prod.map id (Prod.map (Option.map g) id)) :=
  via_of (bitsSim c g g' fg e) (r ▸ disclosingBitsLater_pull ..) o
theorem later_to {h keys x p l} (m : (p, l) ∈ (Z.disclosingBitsLater read split' t).possibleRuns h keys x) :
    ∃ t' k, ∃ s : (Z₀.disclosingBitsLater read' split t).Session t' k, ∃ v ∈ ((s.real (f keys)).run h).support, v.proofs = l.map (Prod.map id (Prod.map (Option.map g) id)) :=
  via_to (bitsSim c g g' fg e) (r ▸ disclosingBitsLater_pull ..) m
end
macro "same_read" : tactic => `(tactic| (funext y; rcases y with (_ | ⟨_, _ | ⟨_, _⟩⟩) | _ <;> rfl))
macro "same_step" : tactic => `(tactic| (rintro ⟨⟨_, _⟩ | _, _, _⟩ <;> rfl))
theorem bits_iff (P : HolographicProtocol) {h C C' x p k} {s : ProofStrings} : (decides (P.slim.checkWithoutMessages C C' x ⟨p, k, s.new⟩)).evaluate h = true ↔ (decides (P.checkWithoutMessages C C' x (p, k, s))).evaluate h = true := by
  rw [← checkWithoutMessages_eq (P := P) C C' x ⟨p, k, s⟩]; rfl
theorem moved_run {K P X Y C D} {Z : Surface.StatefulProver K P X Y} {read read' : X → Divided C _} {split : Y → Divided D _} {t h keys p} {φ : List _ → Prop} (e : read = read')
    (k : ∀ y l, (p, l) ∈ (Z.disclosingBitsLater read split t).possibleRuns h keys y → φ l) : ∀ y l, (p, l) ∈ (Z.disclosingBitsLater read' split t).possibleRuns h keys y → φ l := e ▸ k
theorem moved_session {K P X Y C D} {Z : StatefulProver K P X Y} {read read' : X → Divided C _} {split : Y → Divided D _} {t h keys a b v} {φ : _ → Prop} (e : read = read')
    (s : (Z.disclosingBitsLater read split t).Session a b) (o : v ∈ ((s.real keys).run h).support) (k : ∀ s : (Z.disclosingBitsLater read' split t).Session a b, ∀ v ∈ ((s.real keys).run h).support, φ v) : True ∧ φ v := by
  subst e; exact ⟨trivial, k s v o⟩
theorem picked_at {α α' β β'} {a : α' → α} {b : β' → β} {f : α → Option β} {f' : α' → Option β'} {l : List α'} {n : ℕ} {x} (c : (l.filterMap f')[n]? = some x) (e : ∀ x, f (a x) = (f' x).map b) :
    ((l.map a).filterMap f)[n]? = some (b x) := by rw [pick e, List.getElem?_map, c]; rfl
theorem picked_from {α α' β β'} {a : α' → α} {b : β' → β} (g : β → β') (gb : ∀ x, g (b x) = x) {f : α → Option β} {f' : α' → Option β'} {l : List α'} {n : ℕ} {y} (c : ((l.map a).filterMap f)[n]? = some y) (e : ∀ x, f (a x) = (f' x).map b) :
    (l.filterMap f')[n]? = some (g y) := by
  rw [pick e, List.getElem?_map] at c; obtain ⟨x, u, rfl⟩ := Option.map_eq_some_iff.1 c; rw [gb, u]
theorem same_linkedLater : Surface.New.linkedProversMayDiscloseLater ↔ Stated.linkedProversMayDiscloseLater := by
  refine over_linked fun files last name b number => ?_
  rw [← linked_iff]; refine imp_congr_right fun r => ?_
  dsimp only; rw [valids_eq]
  refine recast_iff oldAll newAll id id (Prod.map (Option.map shownOld) id) (Prod.map (Option.map shownNew) id)
    (fun S k => ⟨fun _ _ _ _ => same_sim (k.1 ..), fun x J u st => ?_⟩) fun S k => ⟨fun _ _ _ _ => same_sim (k.1 ..), fun x => all_iff.2 fun J u st => ?_⟩
  · obtain ⟨c, z⟩ := k.2 x _ ⟨J, u, rfl⟩ st
    have rd := reads_box J u
    refine ⟨fun h keys m t j s v o a slot bits common own w => ?_, fun N => later_old (linkedSim _ b J rd x id) shownOld shownNew (fun _ => rfl) (by exact fun _ => rfl) (by same_read) all_back index_eq z⟩
    cases (keys_mem index_eq).1 m
    have one := fun R S' (e : ∀ _, _) (r : R = _) => later_of (read := R) (split' := S') (linkedSim _ b J rd x id) shownOld shownNew (fun _ => rfl) e r o
    have two := fun y l m => c h y l m a slot bits
    obtain ⟨y, _, l, m, d⟩ := one _ (fun | (shown, common, own) => ((shown, common), own)) (fun _ => rfl) rfl
    rw [d] at w ⊢
    obtain ⟨⟨_, common', _⟩, w', e⟩ := List.mem_map.1 w
    cases e
    obtain ⟨i, p, shown, C', strings, opening, c, d, e⟩ := moved_run (by same_read) two y l m common' _ w'
    refine ⟨i, p, shown.old, strings.old C', opening, ?_, d, (bits_iff _).1 e⟩
    exact picked_at (b := Prod.map id (Option.map shownOld)) c (by same_step)
  · obtain ⟨c, z⟩ := k.2 x J u st
    have rd := reads_box J u
    refine ⟨fun h y l m a slot bits common own w => ?_, later_all (linkedSim _ b J rd x id) shownOld shownNew (fun _ => rfl) (by exact fun _ => rfl) (by same_read) all_back index_eq z⟩
    obtain ⟨t, j, s, v, o, d⟩ := later_to (read' := _) (split := fun | (shown, strings, own) => ((shown, strings), own)) (linkedSim _ b J rd x id) shownOld shownNew (fun _ => rfl) (fun _ => rfl) rfl m
    obtain ⟨s, o⟩ := moved_session (by same_read) s o (c h _ ((keys_mem index_eq).2 rfl) t j)
    have c := o a slot bits (common.map shownOld) own
    rw [d] at c
    obtain ⟨i, p, shown, strings, opening, c, d, e⟩ := c (List.mem_map.2 ⟨_, w, rfl⟩)
    refine ⟨i, p, .new shown, strings.safeguardCommitment, strings.new, opening, ?_, d, (bits_iff _).2 e⟩
    refine picked_from (b := Prod.map id (Option.map shownOld)) (Prod.map id (Option.map shownNew)) (fun (_, z) => by cases z <;> rfl) c ?_
    same_step
theorem over_coins {α} {φ : AuxiliaryFiles → ∀ last, (Fin (last + 1) → ProtocolName) → (Fin (last + 1) → Surface.ProofBound) → (Fin (last + 1) → ForBoth ℕ) → α → Prop}
    {ψ : AuxiliaryFiles → ∀ last, (Fin (last + 1) → PublishedSameWeights) → (Fin (last + 1) → ChosenProofBound) → (Fin (last + 1) → ForBoth ℕ) → α → Prop}
    (k : ∀ files last name b n c, φ files last name b n c ↔ ψ files last (fun i => (name i).old) (fun i => (b i).chosen) n c) :
    (∀ files last name b n c, φ files last name b n c) ↔ ∀ files last name b n c, ψ files last name b n c :=
  over_linked (φ := fun f l a b n => ∀ c, φ f l a b n c) (ψ := fun f l a b n => ∀ c, ψ f l a b n c) fun _ _ _ _ _ => forall_congr' fun _ => k ..
theorem committer_iff {n} {P T : Fin (n + 1) → HolographicProtocol} {H H' : LinkedProvers P T} (e : H.Tape = H'.Tape) : H.slim.committer ≍ H'.slim.committer ↔ H.committer ≍ H'.committer := by
  cases H; cases H'; cases e
  refine ⟨fun k => heq_of_eq (funext fun m => ?_), fun k => by cases k; rfl⟩
  have := congrArg (Prod.map Surface.Committer.old id <$> ·) (congrFun (eq_of_heq k) m)
  simp only [Functor.map_map] at this
  exact (id_map _).symm.trans (this.trans (id_map _))
theorem reference_hides {files last} {name : Fin (last + 1) → ProtocolName} {b number} {coins : PublishedRandomness} :
    let P i := (publishedProtocols files).protocol (name i).old; let T i := (sameWeightsProtocols files (name i).old).iop
    let e (steps : ℕ) : ℝ≥0∞ := ((∑ i, ((b i).links + 1) : ℕ) + 1) * steps / 2 ^ 156
    (∀ given, ∀ H₀ ∈ (Surface.linkedProvers files name number).on given, ∀ reference, ∃ simulator, ∀ own : Set _,
      (((Surface.linkedProvers files name number).on (own ×ˢ {reference})).Nonempty → {H ∈ (Surface.linkedProvers files name number).on (own ×ˢ {reference}) | H.committer ≍ H₀.committer}.Nonempty) ∧
      ∀ H ∈ {H ∈ (Surface.linkedProvers files name number).on (own ×ˢ {reference}) | H.committer ≍ H₀.committer}, ∀ steps : StepCount,
        (Surface.linkedProver (fun i => (P i).iop.slim) (fun i => (T i).slim) (fun i => (P i).IsValid) b H (own ×ˢ {reference}) coins.run).IsZeroKnowledge (Surface.allKeys fun i => (P i).iop.slim) simulator (Surface.errorUpTo (steps : ℕ) (e steps))) ↔
    ∀ given, ∀ H₀ ∈ (linkedProvers files (fun i => (name i).old) number).on given, ∀ reference, ∃ simulator, ∀ own : Set _,
      (((linkedProvers files (fun i => (name i).old) number).on (own ×ˢ {reference})).Nonempty → {H ∈ (linkedProvers files (fun i => (name i).old) number).on (own ×ˢ {reference}) | H.committer ≍ H₀.committer}.Nonempty) ∧
      ∀ H ∈ {H ∈ (linkedProvers files (fun i => (name i).old) number).on (own ×ˢ {reference}) | H.committer ≍ H₀.committer}, ∀ steps : StepCount,
        (linkedProver (fun i => (P i).iop) T (fun i => (P i).IsValid) (fun i => (b i).chosen) H (own ×ˢ {reference}) coins.run).IsZeroKnowledge (allIndexers fun i => (P i).iop.generateKeys) simulator steps (upTo64 (e steps)) := by
  refine forall_congr' fun _ => all_iff.trans (forall₃_congr fun H₀ u₀ ref => recast_iff oldAll newAll id id bothOld bothNew (fun S k own => ⟨fun u => ?_, fun H u s => ?_⟩) fun S k own => ⟨fun u => ?_, ?_⟩)
  · obtain ⟨_, ⟨H, u, rfl⟩, v⟩ := (k own).1 (some_iff.2 u); exact ⟨H, u, (committer_iff ((tape_box H u).trans (tape_box H₀ u₀).symm)).1 v⟩
  · exact sim_old (linkedSim _ _ H (reads_box H u.1) _ _) all_back index_eq ((k own).2 _ ⟨⟨H, u.1, rfl⟩, (committer_iff ((tape_box H u.1).trans (tape_box H₀ u₀).symm)).2 u.2⟩ s) le_rfl
  · obtain ⟨H, u, v⟩ := (k own).1 (some_iff.1 u); exact ⟨_, ⟨H, u, rfl⟩, (committer_iff ((tape_box H u).trans (tape_box H₀ u₀).symm)).2 v⟩
  · rintro _ ⟨⟨H, u, rfl⟩, v⟩ s; exact sim_new (linkedSim _ _ H (reads_box H u) _ _) all_back index_eq ((k own).2 H ⟨u, (committer_iff ((tape_box H u).trans (tape_box H₀ u₀).symm)).1 v⟩ s)
open Proofs Proofs.Extra.Public in
/-- The row on executions is for any provers, also for those that read what the page's type has dropped from their memory: it is read off the definition. -/
theorem executions_old {n} {P T : Fin (n + 1) → HolographicProtocol} {V b} (H : LinkedProvers P T) (x) (coins : PublishedRandomness) :
    (∀ h keys y, (linkedProver P T V b H x coins.run).possibleRuns h keys y ⊆ (linkedProver P T V b H x id).possibleRuns h keys y) ∧
    ∀ t t', (linkedProver P T V b H x id).QueryBound t t' → (linkedProver P T V b H x coins.run).QueryBound t (t' + 2 ^ 45) := by
  refine ⟨fun h keys y => ?_, fun t t' k => ⟨k.1, fun keys ⟨⟨x, s, f, c⟩, m, d⟩ st u => ?_⟩⟩
  · refine (possibleRuns_pull (linkedProver P T V b H x coins.run) id h keys y).superset.trans (subset_trans ?_ (possibleRuns_pull (linkedProver P T V b H x id) id h keys y).subset)
    rintro ⟨p, l⟩ ⟨s, r⟩; refine ⟨s, ?_⟩
    induction r with
    | start s a => exact .start (Z := (linkedProver P T V b H x id).pull id) s a
    | step _ s st u _ _ _ a o ih =>
      refine .step (Z := (linkedProver P T V b H x id).pull id) _ s st u _ _ ih a ?_
      obtain ⟨⟨_, _, _, _⟩, _, d⟩ := s
      obtain _ | e := st; · exact o
      refine mem_then (fun _ => id) (fun _ => mem_then ?_ fun _ _ => id) _ o
      cases d; exacts [mem_run _ _ _, fun _ => id]
  · have := k.2 keys ((x, s, f, c), m, d) st u
    obtain _ | e := st; · exact Keys.bound_mono this (Nat.le_add_right ..)
    refine bound_then (fun _ n => ?_) _ _ this
    cases d; exacts [bound_run _, (Keys.bound_mono · (Nat.le_add_right ..))]
theorem reference_old (k : Surface.New.linkedProversHideUnderPublishedReference) : Stated.linkedProversHideUnderPublishedReference := by
  intro files last name b number coins r
  obtain ⟨name, rfl⟩ : ∃ m : _ → ProtocolName, name = fun i => (m i).old := ⟨fun i => Published.new (name i), funext fun i => (Published.old_new _).symm⟩
  have k := k files name (fun i => (b i).new) number coins (linked_iff.2 r)
  dsimp only at k; rw [valids_eq] at k
  exact ⟨fun H x => executions_old H x coins, reference_hides.1 k.2⟩

open Proofs Proofs.Extra.Public in
theorem executions {n} {P T : Fin (n + 1) → Surface.HolographicIOP} {V b} (H : Surface.LinkedProvers P T) (x) (coins : PublishedRandomness) :
    (∀ h keys y, (Surface.linkedProver P T V b H x coins.run).possibleRuns h keys y ⊆ (Surface.linkedProver P T V b H x id).possibleRuns h keys y) ∧
    ∀ t t', (Surface.linkedProver P T V b H x id).QueryBound t t' → (Surface.linkedProver P T V b H x coins.run).QueryBound t (t' + 2 ^ 45) := by
  refine ⟨fun h keys y => ?_, fun t t' k => ⟨k.1, fun keys ⟨⟨x, s, f, c⟩, m, d⟩ st u => ?_⟩⟩
  · rintro ⟨p, l⟩ ⟨s, r⟩; refine ⟨s, ?_⟩
    induction r with
    | start s a => exact .start (Z := Surface.linkedProver P T V b H x id) s a
    | step _ s st u _ _ _ a o ih =>
      refine .step (Z := Surface.linkedProver P T V b H x id) _ s st u _ _ ih a ?_
      obtain ⟨⟨_, _, _, _⟩, _, d⟩ := s
      obtain _ | e := st; · exact o
      refine mem_then (fun _ => id) (fun _ => mem_then ?_ fun _ _ => id) _ o
      cases d; exacts [mem_run _ _ _, fun _ => id]
  · have := k.2 keys ((x, s, f, c), m, d) st u
    obtain _ | e := st; · exact Keys.bound_mono this (Nat.le_add_right ..)
    refine bound_then (fun _ n => ?_) _ _ this
    cases d; exacts [bound_run _, (Keys.bound_mono · (Nat.le_add_right ..))]
theorem reference_new (k : Stated.linkedProversHideUnderPublishedReference) : Surface.New.linkedProversHideUnderPublishedReference := by
  intro files last name b number coins r
  have k := k files (fun i => (name i).old) (fun i => (b i).chosen) number coins (linked_iff.1 r)
  dsimp only; rw [valids_eq]
  exact ⟨fun H x => executions H x coins, reference_hides.2 k.2⟩

section
variable {P : HolographicProtocol} (V) (H : HonestProvers P) (Q : P.Provability) (b : Surface.ProofBound)
def restrictedSim : Surface.Sim (((P.batchProver V H b.chosen .univ).restrictedTo fun x _ step l => ∀ p d, step = some (p, d) → Q x.val p l).pull oldKeys)
    ((P.slim.batchProver V H.trim b).restrictedTo fun x _ step l => ∀ p d, step = some (p, d) → Q x p l) :=
  let c := batchSim H (fun ρ _ => ρ) V b .univ
  { gP := c.gP, fP := c.fP, gY := c.gY, fY := c.fY, hP := c.hP, hY := c.hY, s := (Equiv.Set.univ _).symm, w := .refl _, σ := c.σ
    start k x := c.start k ⟨x, trivial⟩, prove := c.prove, admits x l y u := and_congr_left' (c.admits ⟨x, trivial⟩ l y u) }
theorem restricted_iff {A} : (∃ S, ∀ x ∈ (A : Set (HonestProvers P × P.Provability)),
      let Z := (P.slim.batchProver V x.1.trim b).restrictedTo fun y _ step l => ∀ p d, step = some (p, d) → x.2 y p l
      (Z.QueryBound (2 ^ 66) (2 ^ 55) ∧ ∀ h y p l, (p, l) ∈ Z.possibleRuns h (P.slim.generateKeys.evaluate h) y → P.slim.DisclosedPass y h (P.slim.generateKeys.evaluate h) p l) ∧
      Surface.HoldsWithBatchErrors (fun s e => Z.IsZeroKnowledge P.slim.generateKeys S (Surface.errorUpTo s e)) b.links) ↔
    ∃ S, ∀ H Q, (H, Q) ∈ A →
      let Z := (P.batchProver V H b.chosen .univ).restrictedTo fun y _ step l => ∀ p d, step = some (p, d) → Q y.val p l
      (Z.QueryBound (2 ^ 66) (2 ^ 55) ∧ ∀ h, ∀ keys ∈ P.generateKeys.evaluate h, ∀ t k (s : Z.Session t k), ∀ v ∈ ((s.real keys).run h).support, P.DisclosedPass s.secrets.val h keys.commitKeys keys.indexKey v) ∧
      HoldsWithBatchErrors (Z.IsZeroKnowledge P.generateKeys S) b.links := by
  refine recast_iff oldKeys newKeys Surface.Publication.old Surface.Publication.new Surface.StepAnswer.old Surface.StepAnswer.new (fun S k H Q u => ?_) fun S k (H, Q) u => ?_ <;>
    have bound := fun t t' => sim_bound (t := t) (t' := t') (restrictedSim V H Q b) newKeys (fun _ => rfl) (fun _ => rfl) fun k st x u => ⟨newMemory H _ st, batch_like H (fun ρ _ => ρ) V b.chosen .univ k st x u⟩
  · obtain ⟨⟨q, c⟩, z⟩ := k _ u
    refine ⟨⟨(bound ..).1 q, fun h keys m t j s v o => ?_⟩,
      fun s => sim_old (restrictedSim V H Q b) new_old generateKeys_eq (z.1 s) le_rfl, fun u => sim_old (restrictedSim V H Q b) new_old generateKeys_eq (z.2 u) le_rfl⟩
    cases (keys_mem generateKeys_eq).1 m
    obtain ⟨p, l, m, a, d⟩ := of_session (restrictedSim V H Q b) o s.secrets.1 rfl
    have := (passes_iff d).1 (c h _ p l m)
    rwa [show Surface.Publication.old p = v.key from a.symm] at this
  · obtain ⟨⟨q, c⟩, z⟩ := k H Q u
    refine ⟨⟨(bound ..).2 q, fun h y p l m => ?_⟩,
      fun s => sim_new (restrictedSim V H Q b) new_old generateKeys_eq (z.1 s), fun u => sim_new (restrictedSim V H Q b) new_old generateKeys_eq (z.2 u)⟩
    obtain ⟨t, j, s, e, v, o, a, d⟩ := to_session (restrictedSim V H Q b) m
    have := c h _ ((keys_mem generateKeys_eq).2 rfl) t j s v o
    rw [e] at this
    refine (passes_iff d).2 ?_
    rwa [show Surface.Publication.old p = v.key from a.symm]
end
/-- Nonces are gone from the page's types: back, this wants protocols that don't read them. -/
def Blind : Prop := ∀ files n, let P := ((publishedProtocols files).protocol n).iop; ∀ p l, P.Admitted p l ↔ P.Admitted p (clients (texts l))
theorem marked_all {P : HolographicProtocol} {A : Set (HonestProvers P × P.Provability)} {φ : Surface.RestrictedProvers P.slim → Prop} :
    (∀ H ∈ {H | ∃ x ∈ A, H = (⟨x.1.trim, x.2⟩ : Surface.RestrictedProvers P.slim)}, φ H) ↔ ∀ x ∈ A, φ ⟨x.1.trim, x.2⟩ := all_iff
theorem restricted_new (k : Stated.restrictedProversAreCompleteAndZeroKnowledge) : Surface.New.restrictedProversAreCompleteAndZeroKnowledge := by
  intro files n r
  obtain ⟨⟨⟨H, Q, u, a⟩, nar⟩, ⟨shapes, f, b⟩, ⟨o, no, cl, c⟩, d⟩ := k files n.old (n.restricted_iff.2 r)
  dsimp only; rw [show (Surface.publishedProtocols files n).IsValid = _ from isValid_eq n.spec_eq]
  refine ⟨⟨⟨_, ⟨_, u, rfl⟩, a⟩, nar⟩, ⟨shapes, forms_at _ n.spec_eq f, fun i lt => (b i lt).imp fun j z => ⟨z.1, z.2.1, marked_all.2 fun x u => z.2.2 _ _ u⟩⟩, ?_, fun bound cov => ?_⟩
  · cases r
    refine ⟨.bf16To128K, nofun, rfl, fun i (lt : i < 4) => ?_⟩
    have e : Published.bf1616K128KTotals.rooms.2 (.ofNat _ i) = Published.bf1616K128K.rooms.2 (.ofNat _ i) := congrArg (Sets.Bf1616K128K.rooms.get · |>.2) (Fin.ext (show i % 4 = i % 8 by omega))
    have le : i ≤ Published.bf1616K128KTotals.rooms.1 ∧ i ≤ Published.bf1616K128K.rooms.1 := show i ≤ 3 ∧ i ≤ 7 by omega
    funext _ _ _ _ _ _ _; simp only [Surface.explicitVerifier, ProtocolName.old, explicitSlotVerifier, Readable.verifierOf, e, le]
  · exact ((restricted_iff _ bound).2 (d bound.chosen (n.covers_iff.1 cov))).imp fun S z => marked_all.2 z
theorem restricted_old (blind : Blind) (un : Unlogged) (k : Surface.New.restrictedProversAreCompleteAndZeroKnowledge) : Stated.restrictedProversAreCompleteAndZeroKnowledge := by
  intro files n r
  obtain ⟨n, rfl⟩ := ProtocolName.old_onto n
  have k := k files n (n.restricted_iff.1 r)
  dsimp only at k; rw [show (Surface.publishedProtocols files n).IsValid = _ from isValid_eq n.spec_eq] at k
  obtain ⟨⟨⟨_, ⟨x, u, rfl⟩, a⟩, nar⟩, ⟨shapes, f, b⟩, ⟨o, no, cl, c⟩, d⟩ := k
  refine ⟨⟨⟨x.1, x.2, u, a⟩, nar⟩, ⟨shapes, forms_old_at _ n.spec_eq (blind files _) f, fun i lt => (b i lt).imp fun j z => ⟨z.1, z.2.1, fun H Q u => z.2.2 _ ⟨_, u, rfl⟩⟩⟩,
    ⟨o.old, mt o.restricted_iff.1 no, ?_, fun log i lt => by
      funext b key C π l
      show (explicitSlotVerifier files o.old log i b key C π l []).1 = (explicitSlotVerifier files n.old log i b key C π l []).1
      rw [(un files o.old log).1, (un files n.old log).1, unslotted _ o.old, unslotted _ n.old]
      exact congrArg (fun V => (V b key C π.safeguardCommitment π.new l []).1) (c i (n.variants_eq ▸ lt))⟩, fun bound cov => (restricted_iff _ bound.new).1 ((d bound.new (n.covers_iff.2 cov)).imp fun S z => marked_all.1 z)⟩
  cases n.restricted_iff.1 r
  have e := congrArg (·.className) cl
  revert e no; cases o <;> first | exact fun _ _ => rfl | (intro a b; cases b)

theorem same_provable : Surface.New.linkedProversFindBatchesProvable ↔ Stated.linkedProversFindBatchesProvable := by
  refine over_linked fun files last name b number => ?_
  rw [← linked_iff]; refine imp_congr_right fun r => and_congr (forall_congr' fun _ => all_iff.trans (forall₂_congr fun _ _ => forall₄_congr fun i _ _ _ => imp_congr_left ?_)) (and_congr (forall₂_congr fun _ _ => ?_) ?_)
  · exact or_congr (not_congr (name i).restricted_iff.symm) (by rw [← ProtocolName.variants_eq]; rfl)
  · exact ⟨fun ⟨x, m, a, _, ⟨H, u, e⟩, v⟩ => ⟨(x, m), a, H, u, by subst e; exact v⟩, fun ⟨(x, m), a, H, u, v⟩ => ⟨x, m, a, _, ⟨H, u, rfl⟩, v⟩⟩
  · exact exists₂_congr fun _ _ => ⟨fun ⟨_, ⟨H, u, e⟩, v⟩ => ⟨H, u, by subst e; exact v⟩, fun ⟨H, u, v⟩ => ⟨_, ⟨H, u, rfl⟩, v⟩⟩
end Statements.Bridge
