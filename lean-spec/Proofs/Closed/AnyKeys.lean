-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Calls

/-! The program with the keys as inputs. -/

set_option maxRecDepth 20000
namespace Proofs.Closed
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Picked Proofs.Steps Proofs.Calls KL.Entry
open KL.Klv hiding fits checked
open Quick.Run (L)
open scoped Proofs.Conditions

def parts (key a b : IndexKey) : List Bytes := [key.identifier, key.commitment, a.identifier, a.commitment, b.identifier, b.commitment]
def pack (key a b : IndexKey) : Bytes := let stamp (k : IndexKey) := k.identifier ++ (k.commitment.drop 32).take 32 ++ k.commitment; key.commitment ++ stamp a ++ stamp b
def cut (K : Kept) (s : Bytes) : List Bytes := let own := s.take K.ownLength; let at' g : IndexKey := ⟨(K.stamp g s).take 32, (K.stamp g s).drop 64⟩
  parts ⟨sealId K.papers.indexFrame own, own⟩ (at' false) (at' true)
/-- **The program**: it packs the three keys, tests that it finds them again, and runs. -/
def runKeyed (K : Kept) (log : Bool) (bytes : Option Bytes) (key : IndexKey) (C : Commitment) (proof : ProofStrings) (requests : List (ProofRequest × Bytes × Bytes)) (bySlot : List SlotRequest) : List Bool × List Bool :=
  let s := pack key proof.weights.key proof.safeguard.key
  if cut K s = parts key proof.weights.key proof.safeguard.key then run K s.toByteArray log bytes C proof requests bySlot else (requests.map fun _ => false, bySlot.map fun _ => false)

theorem parts_inj {k a b k' a' b'} (e : parts k a b = parts k' a' b') : k = k' ∧ a = a' ∧ b = b' := by
  cases k; cases a; cases b; simp only [parts, List.cons.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := e; exact ⟨rfl, rfl, rfl⟩

attribute [local irreducible] Kept.sealedAll sealId in
theorem cut_eq {V : ParsedVerifierDescription} (p : V.iop.BatchLayout) {raw : RawVerifierDescription} {R k} (ready : R ∈ (V.variant p.1).ahead ())
    (s : k ∈ (keptOf (V.contents p.1).schedules R).sealedAll (L raw.indexCommitments)) :
    cut (keptOf (V.contents p.1).schedules R) (L raw.indexCommitments) = parts (raw.key p) (raw.commitKey p false) (raw.commitKey p true) := by
  let S := V.rooms.setup p.1; let K := keptOf S.schedules R
  have sizes (F : KL.Final.PublicFiles) (ready : F.ahead () = some R) (s : (keptOf F.schedules R).sealedAll (L raw.indexCommitments) = some k) :
      F.kernel.ownLength = (keptOf F.schedules R).ownLength ∧ ∀ g, F.kernel.stampLength g = ((keptOf F.schedules R).half g).stampLength := by
    rw [KL.Final.Proof.ahead_eq] at ready
    have := stamps_eq (M := F.meaning) (inp := fun _ _ => none) F.schedules.describe [] 1 #[] (before_ok ready).1 s
    obtain ⟨_, _, _ | _⟩ := F <;> exact ⟨this.1, this.2.1⟩
  obtain ⟨own, long⟩ := sizes S ready s
  have n : (Iop.kernelIndex S.kernel (V.placeEquiv p.1 p.2) S.schedules.indexFrame).commitmentLength = K.ownLength := (Iop.kernel_size (V.formed p.1).1 ..).trans own
  have a : V.iop.weights.index.elim 0 (64 + ·.commitmentLength) = (K.half false).stampLength := (V.weightsSide p.1).size.trans (long false)
  have b : V.iop.safeguard.index.elim 0 (64 + ·.commitmentLength) = (K.half true).stampLength := (V.safeguardSide p.1).size.trans (long true)
  simp only [RawVerifierDescription.key, RawVerifierDescription.commitKey, V.index_eq p, Option.elim_some, a, b, List.drop_drop, KL.Bridge.Tie.toList_eq, if_true, Bool.false_eq_true, if_false]
  erw [n]
  rw [evaluate_workRuled, Proofs.Hash.blake2bHash_eq, ← DeterministicAlgorithm.evaluate_toSrc, cut, ← idOf_eq]; rfl

noncomputable section
open scoped Classical
variable {c : Closed} {i : Fin (c.V.last + 1)} {K : Kept}
attribute [local irreducible] sealsPass Kept.sealedAll cut decides in
/-- **Under any keys the program decides as the verifier does.** -/
theorem anyKeys (kept : ∃ R ∈ (c.V.variant i).ahead (), K = keptOf (c.V.contents i).schedules R) (form : (K.sealed []).isSome ∧ K.formedOnce ∧ (c.V.variant i).RowsApart)
    (log bytes key C proof requests bySlot) : runKeyed K log bytes key C proof requests bySlot =
      KeyedIOP.answerWithSlots { c.separated with key _ := key, commitKey _ g := bif g then proof.safeguard.key else proof.weights.key } i bytes C proof requests bySlot := by
  let a := proof.weights.key; let b := proof.safeguard.key; let s := pack key a b
  let c' : Closed := { c with indexCommitments _ := s.toByteArray }; let raw := c'.files.raw i
  have back : L raw.indexCommitments = s := Quick.Run.L_toByteArray _
  have own : ∀ p ∈ c.separated.batchLayout i bytes, p.1 = i := fun p m => Fin.ext ((placements c.V).1 i bytes p m)
  obtain ⟨R, ready, rfl⟩ := id kept
  by_cases pass : cut (keptOf (c.V.contents i).schedules R) s = parts key a b ∧ ∃ k ∈ (keptOf (c.V.contents i).schedules R).sealedAll (L raw.indexCommitments), sealsPass (keptOf (c.V.contents i).schedules R) raw.indexCommitments
  · obtain ⟨e, k, u, yes⟩ := pass
    refine (if_pos e).trans (((closed_eq c.V i (raw := raw) ready (c.kind i) u yes ..).trans (lean_eq (version := "") (raw := c'.files.raw) (data := []) "" i bytes C proof requests bySlot)).trans ?_)
    erw [← c'.separated_eq]
    have one (π check) : c'.separated.passes i bytes π check = KeyedIOP.passes { c.separated with key _ := key, commitKey _ g := bif g then b else a } i bytes π check := by
      unfold KeyedIOP.passes
      show Option.any _ (c.separated.batchLayout i bytes) = Option.any _ (c.separated.batchLayout i bytes)
      rcases m : c.separated.batchLayout i bytes with _ | p; · rfl
      obtain rfl := own p m
      obtain ⟨x, y, z⟩ := parts_inj ((cut_eq p ready u).symm.trans (back ▸ e))
      rw [← x, ← y, ← z]; rfl
    exact Prod.ext (List.map_congr_left fun ⟨r, client, o⟩ _ => one { proof with slotString := client } (c.separated.iop.checkAll C proof.safeguardCommitment r · o))
      (List.map_congr_left fun x _ => one { proof with slotString := [] } (c.separated.iop.checkWithoutMessages C proof.safeguardCommitment x))
  have no : runKeyed (keptOf (c.V.contents i).schedules R) log bytes key C proof requests bySlot = (requests.map fun _ => false, bySlot.map fun _ => false) := by
    refine ite_eq_right_iff.2 fun e => ?_
    unfold run verifyClosed
    erw [Option.filter_eq_none_iff.2 fun k u y => pass ⟨e, k, u, y⟩]
    exact (verdicts_none ..).trans (Prod.ext List.map_map List.map_map)
  have iop : (⟨c.separated.iop, c.separated.batchLayout i bytes⟩ : Σ P : HolographicProtocol, Option P.BatchLayout) = ⟨c.V.iop, c.separated.batchLayout i bytes⟩ :=
    Sigma.ext ((congrArg (·.iop) c.separated_eq).trans (own_iop c.V)) .rfl
  have none : ∀ p ∈ c.separated.batchLayout i bytes, ∀ C' x client, (decides (c.separated.iop.checkWithoutMessages C C' x (p, key, { proof with slotString := client }))).evaluate blake2bHash ≠ true := by
    refine (congrArg (fun z : Σ P : HolographicProtocol, Option P.BatchLayout => ∀ p ∈ z.2, ∀ C' x client, (decides (z.1.checkWithoutMessages C C' x (p, key, { proof with slotString := client }))).evaluate blake2bHash ≠ true) iop).mpr ?_
    suffices ∀ (p : c.V.iop.BatchLayout), p.1 = i → ∀ C' x client, (decides (c.V.iop.checkWithoutMessages C C' x (p, key, { proof with slotString := client }))).evaluate blake2bHash ≠ true from fun p m => this p (own p m)
    rintro p rfl C' x client y; refine pass ?_
    have t := takes_of_read (c.V.index_eq p) (checkWithoutTexts_iff.1 y)
    rw [Proofs.Hash.blake2bHash_eq] at t
    have u := ((c.V.outers_room p).takes_iff _ _ _ _).1 t
    have e : L raw.indexCommitments = c.V.iop.packed p key a b := by
      refine back.trans (if_pos (by_contra fun f => ?_)).symm
      have ne {P : HolographicProtocol} {p : P.BatchLayout} {M W G} {m : M} {modes : FlashProve.Compiler.Modes (M × KL.Tag) W G ℕ} {Y : KL.Paths.Outer modes} (k : P.Outers p m modes Y) {tag s} (t : Taken Y m tag s) : s ≠ [] := by
        obtain ⟨_, _, _, _, _, _, Y, _, I, B, -, unpack⟩ := k; exact (unpack _ _ _ t.1 t.2).2.2.2
      exact ne (c.V.outers_room p) u (if_neg f)
    erw [← e] at u
    obtain ⟨_, f⟩ := Option.isSome_iff_exists.1 form.1
    obtain ⟨k, v, yes⟩ := KL.Final.Once.Proof.takes (setup := c.V.rooms.setup p.1) ready (c.V.formedOnce _) (c.V.formed _).2.1 f form.2.1 form.2.2 u
    exact ⟨(back ▸ cut_eq p ready v).trans (congrArg (fun y : _ × _ × _ => parts y.1 y.2.1 y.2.2) (packed_back (c.V.outers_room p) t e)), k, v, yes⟩
  rw [no]
  refine Prod.ext (List.map_congr_left fun ⟨_, _, _⟩ _ => ?_) (List.map_congr_left fun _ _ => ?_) <;> refine (Bool.eq_false_iff.2 fun y => ?_).symm <;> obtain ⟨p, m, y⟩ := (Option.any_eq_true ..).1 y
  exacts [none p m _ _ _ (checkAll_iff.1 y).2.2.2, none p m _ _ _ y]
/-- The same on requests, for all length variants, as the page states it. -/
theorem anyKeysAll {K : ℕ → Kept} (kept : ∀ i : Fin (c.V.last + 1), (∃ R ∈ (c.V.variant i).ahead (), K i = keptOf (c.V.contents i).schedules R) ∧ ((K i).sealed []).isSome ∧ (K i).formedOnce ∧ (c.V.variant i).RowsApart)
    (log i bytes key C strings) (requests : List (ProofRequest × Bytes × Bytes)) : (if i ≤ c.V.last then (runKeyed (K i) log bytes key C strings requests []).1 else requests.map fun _ => false) =
      requests.map fun (r, client, opening) => (c.separated.batchLayout i bytes).any fun p =>
        (decides (c.separated.iop.checkAll C strings.safeguardCommitment r (p, key, { strings with slotString := client }) opening)).evaluate blake2bHash := by
  split <;> rename_i le
  · exact congrArg Prod.fst (anyKeys (i := ⟨i, Nat.lt_succ_of_le le⟩) (kept _).1 (kept _).2 ..)
  rw [show c.separated.batchLayout i bytes = none from if_neg fun y => le y.1]; rfl
end
end Proofs.Closed
