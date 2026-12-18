-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.OnceNamed
import Proofs.Keyed.Agree

/-! A protocol under keys for batches and commit proofs, against the implementation's verifier on packed seals. -/

noncomputable section
open FlashProve.Compiler in
theorem KL.Paths.Outer.split {Mode W S V : Type} {modes : Modes (Mode × KL.Tag) W S V} (X : KL.Paths.Outer modes) (cs) (proof : X.Proof) :
    X.batch cs proof = X.ended cs proof >>= fun x => pure x.1 := by simp only [batch, ended, Key.split, bind_assoc]

namespace Statements
open FlashProve KL.Paths Proofs.Compiler
local notation "srcCheck" => FlashProve.Compiler.Check.at
variable {W G M : Type}

def sealSize (I : PublicIndex) : ℕ := 64 + (I.answer [] []).length
def stampSize (I : Option PublicIndex) : ℕ := I.elim 0 (64 + sealSize ·)
/-- A key has the lengths that are packed. -/
def IndexKey.Fits (key : IndexKey) : Option PublicIndex → Prop
  | none => key = {}
  | some I => key.identifier.length = 32 ∧ key.commitment.length = sealSize I
def IndexKey.stamp (key : IndexKey) : Bytes := key.tagBytes ++ key.commitment
def IndexKey.ofStamp (bytes : Bytes) : IndexKey := ⟨bytes.take 32, bytes.drop 64⟩

theorem IndexKey.Fits.stamp {key : IndexKey} {I} (f : key.Fits I) : key.stamp.length = stampSize I ∧ IndexKey.ofStamp key.stamp = key := by
  cases I with
  | none => cases f; exact ⟨rfl, rfl⟩
  | some I =>
    obtain ⟨a, b⟩ := key
    obtain ⟨u, v⟩ : a.length = 32 ∧ b.length = 64 + _ := f
    have l : (a ++ (b.drop 32).take 32).length = 64 := by simp [u, v]; omega
    refine ⟨(List.length_append.trans (congrArg₂ _ l v)), ?_⟩
    show IndexKey.mk ((a ++ _ ++ b).take 32) ((a ++ _ ++ b).drop 64) = _
    rw [List.drop_left' l, List.append_assoc, List.take_left' u]

namespace HolographicProtocol
variable (P : HolographicProtocol)
open Classical in
/-- All seals, as the implementation packs them, or nothing if a length is wrong. -/
def packed (p : P.BatchLayout) (key a b : IndexKey) : Bytes :=
  if key.Fits (P.index p) ∧ a.Fits P.weights.index ∧ b.Fits P.safeguard.index then key.commitment ++ a.stamp ++ b.stamp else []
/-- The keys in packed seals. -/
def unpacked (p : P.BatchLayout) (tag : KL.Tag) (sealed : Bytes) : IndexKey × IndexKey × IndexKey :=
  let n := (P.index p).elim 0 sealSize; let rest := sealed.drop n
  (.of (tag, sealed.take n), .ofStamp (rest.take (stampSize P.weights.index)), .ofStamp ((rest.drop (stampSize P.weights.index)).take (stampSize P.safeguard.index)))
/-- The page's proof as the implementation's, and back. -/
def outerProof (m : M) (π : P.Proof) : (M × KL.Tag) × Bytes × Compiler.ProofFiles × Compiler.LinkFiles :=
  ((m, π.2.1.tag), P.packed π.1 π.2.1 π.2.2.weights.key π.2.2.safeguard.key, π.2.2.src)
def ofOuter (p : P.BatchLayout) (π : (M × KL.Tag) × Bytes × Compiler.ProofFiles × Compiler.LinkFiles) : P.Proof :=
  let k := P.unpacked p π.1.2 π.2.1; (p, k.1, .ofSrc k.2.1 k.2.2 π.2.2)
/-- All three keys pass. -/
def Takes (h : Hash) (p : P.BatchLayout) (key a b : IndexKey) : Prop :=
  Check.at h ((P.index p).elim (pure ()) (·.check (P.drawString.evaluate h) key)) = some () ∧ Check.at h (P.weights.checkKey a) = some () ∧ Check.at h (P.safeguard.checkKey b) = some ()

variable {P} in
theorem unpacked_packed {p key a b I} (index : P.index p = some I) (f : key.Fits (P.index p) ∧ a.Fits P.weights.index ∧ b.Fits P.safeguard.index) :
    P.unpacked p key.tag (P.packed p key a b) = (key, a, b) := by
  have ⟨u, v⟩ : key.Fits (some I) := index ▸ f.1
  have ⟨x, x'⟩ := f.2.1.stamp
  have ⟨y, y'⟩ := f.2.2.stamp
  simp only [unpacked, packed, if_pos f, index, Option.elim_some, List.append_assoc, List.take_left' v, List.drop_left' v, List.take_left' x, List.drop_left' x, List.take_of_length_le y.le, x', y']
  exact congrArg (·, a, b) (congrArg (IndexKey.mk · _) (take_tag u _))

/-- At one placement, the page's protocol is that of a verifier on packed seals. -/
inductive Outers (p : P.BatchLayout) (m : M) : (modes : Compiler.Modes (M × KL.Tag) W G ℕ) → Outer modes → Prop
  | mk (randomString : List Bytes) (model : Compiler.Committed ℕ W) (guard : Compiler.Committed ℕ G) (link link' : Compiler.LinkProof ℕ)
    (batch : M × KL.Tag → Compiler.Batch ℕ Compiler.ProofFiles ℕ) (Y : Outer (Src.modes randomString model guard link link' batch))
    (out : ∀ tag, Bool → P.BatchResult → (batch (m, tag)).Outcome) (I : PublicIndex) (batches : Batches (P := P) (p := p) (m := m) Y.inner out I)
    (pack : ∀ h key a b, P.Takes h p key a b → let s := P.packed p key a b
      Y.own m s = key.commitment ∧ srcCheck h (Y.take m s) = some () ∧ P.weights.Keyed false model link a (Y.once m s).1 ∧ P.safeguard.Keyed true guard link' b (Y.once m s).2)
    (unpack : ∀ h tag sealed, srcCheck h (Y.inner.take (m, tag) (Y.own m sealed)) = some () → srcCheck h (Y.take m sealed) = some () → let k := P.unpacked p tag sealed
      P.Takes h p k.1 k.2.1 k.2.2 ∧ k.1.tag = tag ∧ P.packed p k.1 k.2.1 k.2.2 = sealed ∧ sealed ≠ []) :
    Outers p m _ Y

namespace Outers
variable {P} {p : P.BatchLayout} {m : M} (h : Hash) {modes : Compiler.Modes (M × KL.Tag) W G ℕ} {Y : Outer modes} (k : P.Outers p m modes Y)
include k

/-- The keys pass exactly if the packed seals are taken. -/
theorem takes_iff (key a b : IndexKey) : P.Takes h p key a b ↔ let s := P.packed p key a b
    srcCheck h (Y.inner.take (m, key.tag) (Y.own m s)) = some () ∧ srcCheck h (Y.take m s) = some () := by
  obtain ⟨_, _, _, _, _, _, Y, out, I, B, pack, unpack⟩ := k
  refine ⟨fun t => ?_, fun ⟨u, v⟩ => ?_⟩
  · obtain ⟨x, y, -⟩ := pack h key a b t
    have one := t.1
    rw [B.index, Option.elim_some] at one
    exact ⟨by rw [x, ← show key.srcSeal = key.commitment from if_pos (PublicIndex.lengths h one).1, B.take_eq, one], y⟩
  · obtain ⟨t, -, -, ne⟩ := unpack h _ _ u v
    by_cases f : key.Fits (P.index p) ∧ a.Fits P.weights.index ∧ b.Fits P.safeguard.index
    · rwa [unpacked_packed B.index f] at t
    · exact absurd (if_neg f) ne

/-- A proof whose seals are taken is one of the page's. -/
theorem outerProof_ofOuter {tag sealed} (files) (u : srcCheck h (Y.inner.take (m, tag) (Y.own m sealed)) = some ()) (v : srcCheck h (Y.take m sealed) = some ()) :
    P.outerProof m (P.ofOuter p ((m, tag), sealed, files)) = ((m, tag), sealed, files) := by
  obtain ⟨_, _, _, _, _, _, Y, out, I, B, pack, unpack⟩ := k
  obtain ⟨-, a, b, -⟩ := unpack h _ _ u v
  exact Prod.ext (congrArg (m, ·) a) (Prod.ext b rfl)

theorem takes_unpacked {tag sealed} (u : srcCheck h (Y.inner.take (m, tag) (Y.own m sealed)) = some ()) (v : srcCheck h (Y.take m sealed) = some ()) :
    let k := P.unpacked p tag sealed; P.Takes h p k.1 k.2.1 k.2.2 := by
  obtain ⟨_, _, _, _, _, _, Y, out, I, B, pack, unpack⟩ := k
  exact (unpack h _ _ u v).1

/-- The parts of the checks. -/
theorem parts (key : IndexKey) : ∃ out : Bool → P.BatchResult → (modes.at (m, key.tag)).Outcome,
    (∀ cs files, srcCheck h (Y.ended cs (P.outerProof m (p, key, files))) =
      (Check.at h (P.checkBatch p key cs files)).map fun r => ((r.1, out r.2.1 r.2.2.1), r.2.2.2.toSrc)) ∧
    (∀ root second outcome x y file, srcCheck h (asClient (modes.at (m, key.tag)) false x y file (root, out second outcome)) =
      Check.at h (P.checkSlotString p root second outcome x y file)) ∧
    ∀ root second outcome evidence (all : Bool), Check.at h (P.checkOpenings p root second outcome evidence all) =
      srcCheck h (bif all then asBitsRead (modes.at (m, key.tag)) evidence (root, out second outcome) else
        guard (evidence.length ≤ (modes.at (m, key.tag)).slots) >>= fun _ => evidence.mapM ((modes.at (m, key.tag)).slotRead (root, out second outcome))) := by
  have takes := k.takes_iff h key
  obtain ⟨_, _, _, _, _, batch, Y, out, I, B, pack, -⟩ := k
  refine ⟨out key.tag, fun cs files => ?_, B.readers h key.tag⟩
  rw [checkBatch_split h B.index, Outer.ended, Outer.front]
  simp only [Compiler.Check.at_bind, Option.bind_assoc, outerProof]
  by_cases t : P.Takes h p key files.weights.key files.safeguard.key
  · obtain ⟨u, v⟩ := (takes ..).1 t
    obtain ⟨own, -, w, s⟩ := pack h _ _ _ t
    obtain ⟨a, b, c⟩ := t
    rw [B.index, Option.elim_some] at a
    erw [u, v, a, b, c, own]
    exact B.behind h a files w s cs
  · have unit (x : Option Unit) : x = none ∨ x = some () := by rcases x with _ | ⟨⟩ <;> simp
    trans none
    · rcases unit (srcCheck h (Y.inner.take (m, key.tag) (Y.own m (P.packed p key files.weights.key files.safeguard.key)))) with u | u
      · erw [u]; rfl
      rcases unit (srcCheck h (Y.take m (P.packed p key files.weights.key files.safeguard.key))) with v | v
      · erw [u, v]; rfl
      exact absurd ((takes ..).2 ⟨u, v⟩) t
    · rw [Takes, B.index, Option.elim_some] at t
      rcases unit (Check.at h (I.check (P.drawString.evaluate h) key)) with a | a; · rw [a]; rfl
      rcases unit (Check.at h (P.weights.checkKey files.weights.key)) with b | b; · rw [a, b]; rfl
      rcases unit (Check.at h (P.safeguard.checkKey files.safeguard.key)) with c | c; · rw [a, b, c]; rfl
      exact absurd ⟨a, b, c⟩ t

theorem ended_eq (key : IndexKey) (cs files) {γ : Type} (f : Compiler.Transcript → Option γ) :
    ((srcCheck h (Y.ended cs (P.outerProof m (p, key, files)))).bind fun r => f r.2) =
      (Check.at h (P.checkBatch p key cs files)).bind fun t => f t.2.2.2.toSrc := by
  obtain ⟨_, e, -⟩ := k.parts h key
  rw [e]; exact Option.bind_map ..

theorem check_eq (C x y key files) : (P.check C x y (p, key, files)).evaluate h =
    (srcCheck h (Y.check false C x y (P.outerProof m (p, key, files)))).isSome := by
  obtain ⟨_, e, client, -⟩ := k.parts h key
  refine (DeterministicAlgorithm.evaluate_bind h _ _).trans (congrArg Option.isSome (?_ : Check.at h _ = _))
  rw [Outer.check, Outer.split, Check.at_bind, Compiler.Check.at_bind, Compiler.Check.at_bind]
  erw [e, Option.bind_map, Option.bind_assoc]
  exact Option.bind_congr fun _ _ => (client ..).symm

/-- The right side is the body of the implementation's onceVerify. -/
theorem verify_eq (C x y key files) : (P.verify C x y (p, key, files)).evaluate h =
    (VerifiableInference.DeterministicOracleAlgorithm.underRule Compiler.endRule do
      pure (← (Y.check false C x y (P.outerProof m (p, key, files))).run).isSome).evaluate h := by
  rw [HolographicProtocol.verify, evaluate_workRuled, k.check_eq, Src.evaluate_endRuled, Src.evaluate_bind]; rfl

theorem bitCheckTest_iff (C : Commitment × Commitment) (x y key files) :
    (((Y.bitCheck false).underRule Compiler.endRule).check C x y (P.outerProof m (p, key, files))).evaluate h = true ↔
      (P.verify C.1 x y (p, key, files)).evaluate h = true ∧ files.safeguardCommitment = C.2 := by
  rw [HolographicProtocol.verify, evaluate_workRuled, k.check_eq]
  exact (Eq.congr_left ((Src.evaluate_endRuled ..).trans (Src.evaluate_bind ..))).trans decide_eq_true_iff

/-- On all slots or on some. The client's file plays no part. -/
theorem evidence_eq (C key files evidence) (client : Bytes) (all : Bool) : (P.readOpenings C (p, key, files) evidence all).evaluate h = fun slot =>
    (srcCheck (ruledHash h) ((bif all then Y.read else Y.readSome) C (P.outerProof m (p, key, { files with slotString := client })) evidence)).bind (·.lookup slot) := by
  obtain ⟨_, e, -, bitCheck⟩ := k.parts (ruledHash h) key
  simp only [HolographicProtocol.readOpenings, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  refine funext fun slot => congrArg (Option.bind · _) (?_ : Check.at _ _ = _)
  cases all <;> simp only [cond, Outer.read, Outer.readSome] <;>
    rw [Outer.split, Check.at_bind, Compiler.Check.at_bind, Compiler.Check.at_bind, e] <;> erw [Option.bind_map, Option.bind_assoc] <;>
    exact Option.bind_congr fun _ _ => bitCheck ..

/-- The checks of one request together, as the implementation's single game has them. -/
theorem all_of {C x y key files} (evidence) (yes : (P.verify C x y (p, key, files)).evaluate h = true) : let cs := (C, files.safeguardCommitment)
    ∃ found ∈ srcCheck (ruledHash h) (Y.all cs x y (P.outerProof m (p, key, files)) evidence),
      ∀ slot v, (P.readOpenings cs (p, key, files) evidence false).evaluate h slot = some v → some (slot, v) ∈ found := by
  intro cs
  rw [HolographicProtocol.verify, evaluate_workRuled, k.check_eq, Outer.check, Compiler.Check.at_bind, Option.isSome_iff_exists] at yes
  obtain ⟨_, yes⟩ := yes
  obtain ⟨b, full, client⟩ := Option.bind_eq_some_iff.1 yes
  refine ⟨_, (Compiler.Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, full, (Compiler.Check.at_bind ..).trans
    (Option.bind_eq_some_iff.2 ⟨_, client, Compiler.Check.at_liftM ..⟩)⟩), fun slot v told => ?_⟩
  rw [k.evidence_eq h _ _ _ _ files.slotString] at told
  simp only [cond, Outer.readSome, Compiler.Check.at_bind, Compiler.Check.at_guard, Compiler.Check.at_mapM, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at told
  obtain ⟨l, ⟨_, full', _, ⟨le, -⟩, read⟩, looked⟩ := told
  cases full.symm.trans full'
  obtain ⟨file, u, e⟩ := (Compiler.mem_of_mapM read).2 _ (Compiler.mem_of_lookup_nat looked)
  rw [Compiler.evaluate_mapM]
  exact List.mem_map.2 ⟨file, (List.take_of_length_le le).symm ▸ u, e⟩

theorem bitCheckRead_eq (C key files evidence) (client : Bytes) :
    (((Y.bitCheck false).underRule Compiler.endRule).read C (P.outerProof m (p, key, { files with slotString := client })) evidence).evaluate h =
      fun slot => ((P.readOpenings C (p, key, files) evidence).evaluate h slot).map (m, ·) := by
  rw [k.evidence_eq h C key files evidence client]
  exact (Src.evaluate_endRuled ..).trans (Src.evaluate_bind ..)

theorem bitCheckSomeRead_eq (C key files evidence) (client : Bytes) :
    (((Y.bitCheckSome false).underRule Compiler.endRule).read C (P.outerProof m (p, key, { files with slotString := client })) evidence).evaluate h =
      fun slot => ((P.readOpenings C (p, key, files) evidence false).evaluate h slot).map (m, ·) := by
  rw [k.evidence_eq h C key files evidence client]
  exact (Src.evaluate_endRuled ..).trans (Src.evaluate_bind ..)
end Outers
end HolographicProtocol
end Statements
