-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- All keys of a description. -/
import Top.Keys
import Top.Keyed
import Top.Like
import Conform.Run
import Proofs.Pair.Members
noncomputable section
open scoped Classical Proofs Proofs.Conditions
set_option backward.isDefEq.respectTransparency.types false
namespace Readable.Top
open Statements Proofs.Core
open Conform hiding Held

theorem like_swap {V : ParsedVerifierDescription} {version raw data} (s : ∀ i, Swap (V.parameters i))
    (w : ∃ x : Proofs (V.parameters 0).weights.encoding, (s 0).put.weights.encoding = x.put)
    (g : ∃ x : Proofs (V.parameters 0).safeguard.encoding, (s 0).put.safeguard.encoding = x.put)
    (index : ∀ i, (s i).put.publicIndex = (V.parameters i).publicIndex)
    (same : ∀ i p b t x y z, let Φ := V.parameters i; let Ψ := (s i).put
      Same (fun u v => Ψ.acceptsSlot p b v = Φ.acceptsSlot p b u ∧ Ψ.readBits p b v = Φ.readBits p b u)
        ([(1, 1), (8, 8)] ++ named true) (Φ.verifier p b t x y z) (Ψ.verifier p b t x y z)) :
    Like (Proofs.Core.bare ⟨version, V.last, raw, data⟩ V)
      (translatedOf (s · |>.put) (V.sharedSlots ·) (raw · |>.indexCommitments) ((V.contents 0).layout.laid.headD [])) := by
  obtain ⟨w, hw⟩ := w; obtain ⟨g, hg⟩ := g
  let I := Proofs.Core.bare ⟨version, V.last, raw, data⟩ V
  let x : Twin I.iop := ⟨w, g, Statements.Held, fun p => (s p.1).put.verifier p.2, fun p => (s p.1).put.acceptsSlot p.2, fun p => (s p.1).put.readBits p.2,
    fun p => by erw [V.index_eq p]; exact same p.1 p.2⟩
  let f (a : Encoding I.iop.Weights) (b : Encoding I.iop.Safeguard) (c) (d : ℕ → Option Bytes → Option I.iop.BatchLayout) (r : Fin (V.last + 1) → RawVerifierDescription) : KeyedIOP ProverDescription :=
    let P : HolographicProtocol := { x.put with weights := a, safeguard := b, indices := c }
    ⟨P, d, fun p => (r p.1).key (P := P) p, fun p => (r p.1).commitKey (P := P) p, I.weights, I.safeguard, fun _ _ => ∅⟩
  let J := translatedOf (s · |>.put) (V.sharedSlots ·) (raw · |>.indexCommitments) ((V.contents 0).layout.laid.headD [])
  have read : J.batchLayout = I.batchLayout := funext₂ fun n bytes => if_congr (and_congr_right fun le => by
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le le)]) rfl rfl
  have : f (s 0).put.weights.encoding (s 0).put.safeguard.encoding (List.ofFn fun i => (s i).put.publicIndex).reduceOption J.batchLayout raw =
      f w.put g.put I.iop.indices I.batchLayout fun i => raw (.ofNat _ i) :=
    congr (congr (congr (congr (congrArg f hw) hg) (congrArg (List.ofFn · |>.reduceOption) (funext index))) read) (by simp)
  exact (congrArg (Like I) this).mpr (.mk x _)

theorem whole_ok (pp : PublicParameters flashProveChecker) {F} (parsed : pp.description.parsed = some F) {done : _ → ℕ → Job → Bool}
    (sound : ∀ i n J, done i n J → J.Done) (K : _ → Key) (X : _ → Free) (ok : ∀ i, whole (X i).files (F i).schedules (K i) (done i))
    (is : ∀ i, X i = free (X i).files (pp.description.raw i).indexCommitments (F i).schedules ⟨⟨0, none, 0⟩, (F 0).meaning.Format, (F 0).meaning.Shaped⟩) :
    (Like (translate pp.description) (translatedOf (fun i => (K i).parameters (X i)) (fun i => (K i).shared)
      (X · |>.indexCommitments) ((F 0).layout.laid.headD [])) ∧
    shapesOf pp.description = ⟨pp.description.last + 1, fun i => (K (.ofNat _ i)).shape⟩) ∧
    (∀ i, (K i).BatchComputes (X i)) ∧ (K 0).CommitComputes (X 0) (K 0).weights (X 0).weights ∧
      (K 0).CommitComputes (X 0) (K 0).safeguard (X 0).safeguard := by
  obtain ⟨V, c⟩ := Proofs.Pair.chosen_of pp
  obtain ⟨spec, par, ⟨version, last, raw, data⟩, passes⟩ := pp
  obtain rfl : V.last = last := c.is.1
  have read := c.is.read
  cases (Proofs.Front.parsed_of (files := ⟨version, V.last, raw, data⟩) read).symm.trans parsed
  simp only [whole, tell_eq, Bool.and_eq_true] at ok
  have kind i := (read i).1.kind
  have N : V.IsWeights = (V.variant 0).meaning.Format ∧ V.IsSafeguard = (V.variant 0).meaning.Shaped := by
    have := V.gives; unfold constrainedModelOf at this; split at this <;> [skip; cases this]
    exact ⟨congrArg (·.IsWeights) (Option.some.inj this).symm, congrArg (·.IsSafeguard) (Option.some.inj this).symm⟩
  obtain ⟨files, rfl⟩ : ∃ files : _ → _, X = fun i => free (files i) (raw i).indexCommitments (V.contents i).schedules V.toConstrainedModel :=
    ⟨_, funext fun i => (is i).trans (by simp only [free, N]; rfl)⟩
  have e i := parameters_eq (files i) (raw i).indexCommitments (ok i).1.1.2 (kind i) ⟨V.full_outputsAgree.tokens i, V.full_outputsAgree.firstToken i⟩
  have b i := batch_ok (N := V.toConstrainedModel) (sound i 0) (files i) (raw i).indexCommitments (ok i).1.1.2 (kind i) (ok i).1.2
  have o g c := once_ok (X := free (files 0) (raw 0).indexCommitments (V.contents 0).schedules V.toConstrainedModel) (ok 0).1.1.2 (fun _ => sound 0 _) g c
    fun l => List.all_eq_true.1 (List.all_eq_true.1 (ok 0).2 g (by cases g <;> simp)) l (by cases l <;> simp)
  have settled i := (KL.Final.Proof.checked (V.valid.accepted i)).1.settled
  refine ⟨⟨?_, ?_⟩, fun i => ?_, (o false _).2 rfl fun s => ⟨_, ((settled 0 s).1.1 _ fun j m => ?_).2⟩, (o true _).2 rfl fun s => ⟨_, ((settled 0 s).2.1 _ fun j m => ?_).2⟩⟩
  · rw [c.bare, funext e, funext fun i => (shape_eq (ok i).1.1.2).2.trans (kind i).symm]
    exact like_swap _ (o false _).1 (o true _).1 (fun i => (b i).1) fun i p t s x y z => ((b i).2 p s x y z).1 t
  · rw [shapesOf, parsed]
    exact congrArg _ (funext fun i => ((shape_eq (ok _).1.1.2).1.trans (congrArg _ (kind _).symm)).symm)
  · unfold Key.BatchComputes; rw [e]
    exact fun p s x y z => ((b i).2 p s x y z).2 rfl _ ((settled i s).1.2 (V.placeEquiv i p) _ fun j m => (V.arrays_eq i p s j).trans (if_pos m)).2
  · exact (congrFun₂ (ReadingEq.public_eq (V.contents 0).schedules (V.variant 0).meaning false (V.contents 0).schedules.model.part _) s j).trans (if_pos m)
  · exact (congrFun₂ (ReadingEq.public_eq (V.contents 0).schedules (V.variant 0).meaning true (V.contents 0).schedules.guard.part _) s j).trans (if_pos m)

theorem walked (pp : PublicParameters flashProveChecker) {F} (parsed : pp.description.parsed = some F) (i) :
    ∃ U, pp.spec.resolvedText.walk = .ok U ∧ U.core = (F i).layout.lineup.bare.core := by
  obtain ⟨V, c⟩ := Proofs.Pair.chosen_of pp
  cases (Proofs.Front.parsed_of c.is.2).symm.trans parsed
  obtain ⟨key, -, t⟩ := Proofs.Tie.tied pp.passes c.is (.ofNat _ i)
  rw [← Proofs.Tie.read_eq pp.passes t]
  obtain ⟨_, _, _, -, t⟩ := t
  obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 t.walked.1
  obtain ⟨U, a, b, -⟩ := KL.Dsl.Spec.derives_ok (ok_of e)
  exact ⟨U, a, b.symm⟩
theorem tied (pp : PublicParameters flashProveChecker) {F} (parsed : pp.description.parsed = some F) (i) :
    ∃ (y : KL.Dsl.Inputs) (text : String), (y.given = none ∧ y.read = pp.spec.resolvedText) ∧ y.parameters = pp.parameters.value ∧ y.Ties (F i).schedules (F i).layout text := by
  obtain ⟨V, c⟩ := Proofs.Pair.chosen_of pp
  cases (Proofs.Front.parsed_of c.is.2).symm.trans parsed
  obtain ⟨key, -, t⟩ := Proofs.Tie.tied pp.passes c.is (.ofNat _ i)
  have e := Proofs.Tie.read_eq pp.passes t
  obtain ⟨_, _, text, -, t⟩ := t
  exact ⟨_, text, ⟨rfl, e⟩, rfl, t⟩
theorem conform_ok {d : VerifierDescription} {F} (parsed : d.parsed = some F) {i a} (yes : conform (d.raw i).texts a) :
    ∃ K, key (inputsOf (F i).schedules (F i).layout.lineup a) = .ok K ∧
      whole (filesIn (d.raw i).texts) (F i).schedules K (fun _ => (Conform.prove ·)) := by
  have one : (d.raw i).parsed = some (F i) := by
    unfold VerifierDescription.parsed at parsed; dsimp only at parsed; split at parsed <;> cases parsed
    exact (Vector.getElem_ofFn (f := fun i => (d.raw i).parsed) i.2).symm.trans (Option.some_get _).symm
  unfold conform at yes; split at yes; swap; · cases yes
  rename_i T read
  simp only [RawVerifierDescription.parsed, KL.Final.parse_iff.2 ⟨read, rfl⟩, Option.bind_some] at one
  obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 one
  simp only [dbgTrace] at yes; split at yes; · cases yes
  rw [← e]; exact ⟨_, ‹_›, yes⟩
end Readable.Top
