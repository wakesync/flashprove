-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Files

/-! A batch, a client's file and a bit check's evidence are checked as in the implementation. -/

noncomputable section
namespace Proofs.Compiler
open Statements
open FlashProve.Compiler (Committed LinkProof finished)
local notation "srcCheck" => FlashProve.Compiler.Check.at
local notation "srcRead" => FlashProve.Compiler.Reading.at
variable {α β W G : Type} {h : Hash}

theorem interleave {A B C D E : Type} (a : Option A) (b : Option B) (c : A → Option C) (d : B → Option D) (k : C → D → Option E) :
    (a.bind fun x => b.bind fun y => (c x).bind fun u => (d y).bind fun v => k u v) = (a.bind c).bind fun u => (b.bind d).bind fun v => k u v := by
  cases a <;> cases b <;> simp

theorem checkPaths_lt {n root slot digest file r} (e : srcRead h (FlashProve.Compiler.checkPaths n root [(slot, digest)]) file = some r) : slot < n := by
  by_contra c
  revert e
  at_simp [FlashProve.Compiler.checkPaths, List.forall_mem_singleton, if_neg c, reduceCtorEq, imp_self]

end Proofs.Compiler
end

section
open FlashProve.Compiler VerifiableInference
variable (batch : FlashProve.Compiler.Batch ℕ ProofFiles ℕ)

/-- What the implementation's `checkClient` does after the batch. -/
def Proofs.Compiler.clientPart (prompt output : List ℕ) (client : Bytes) (r : Bytes × batch.Outcome) : Check Unit :=
  Reading.whole client do
    let form ← FlashProve.Compiler.read 1
    let slot ← FlashProve.Compiler.read 4
    let otherSeals ← FlashProve.Compiler.read 64
    let salt ← FlashProve.Compiler.read 40
    let masks ← FlashProve.Compiler.read (batch.maskLength r.2)
    let (replySeal, replyMask) ← (if form = [0] then do
        let salt ← FlashProve.Compiler.read 40
        let mask ← FlashProve.Compiler.read 20
        pure (← FlashProve.Compiler.hash (tagged 23 (salt ++ mask)), some mask)
      else do
        guard (false ∧ form = [1])
        pure (← FlashProve.Compiler.read 32, none))
    let requestSeal ← FlashProve.Compiler.hash (tagged 6 (salt ++ masks ++ batch.prompts.head prompt ++ replySeal ++
      wordBytes (batch.prompts.text prompt) ++ wordBytes output))
    checkPaths batch.slots r.1 [(number slot, ← FlashProve.Compiler.hash (tagged 22 (requestSeal ++ otherSeals)))]
    guard (batch.holds false r.2 (number slot) masks replyMask prompt output)

set_option linter.auxLemma false in
/-- What the implementation's `bitCheck` does after the batch. -/
def Proofs.Compiler.slotPart (r : Bytes × batch.Outcome) (file : Bytes) : Check (ℕ × ℕ) :=
  Reading.whole file do
    let slot ← FlashProve.Compiler.read 4
    let otherSeals ← FlashProve.Compiler.read 64
    let salt ← FlashProve.Compiler.read 32
    let masks ← FlashProve.Compiler.read batch.verdictMaskLength
    let verdictSeal ← FlashProve.Compiler.hash (tagged 24 (salt ++ masks))
    checkPaths batch.slots r.1 [(number slot, ← FlashProve.Compiler.hash (tagged 22 (otherSeals ++ verdictSeal)))]
    Protocol.bitCheck.match_1 (fun _ => Reading (ℕ × ℕ)) (batch.verdict r.2 (number slot) masks) (fun verdict => pure (number slot, verdict)) fun _ => failure

def Proofs.Compiler.bitsReadPart (evidence : List Bytes) (r : Bytes × batch.Outcome) : Check (List (ℕ × ℕ)) := do
  let verdicts ← evidence.mapM (Proofs.Compiler.slotPart batch r)
  guard ((verdicts.map (·.1)).Perm (List.range batch.slots))
  pure verdicts
end

noncomputable section
namespace Proofs.Compiler
open Statements
open FlashProve.Compiler (Committed LinkProof finished)
local notation "srcCheck" => FlashProve.Compiler.Check.at
variable {α β W G : Type} {h : Hash} {P : HolographicProtocol} {p : P.BatchLayout} {model : Committed ℕ W} {guard : Committed ℕ G} {link link' : LinkProof ℕ}
  {batch : FlashProve.Compiler.Batch ℕ FlashProve.Compiler.ProofFiles ℕ} {out : Bool → P.BatchResult → batch.Outcome}
  (w : P.weights.Matches false model) (wl : P.weights.LinkMatches false link)
  (s : P.safeguard.Matches true guard) (sl : P.safeguard.LinkMatches true link') (b : P.BatchMatches p batch out)
include w wl s sl b

local notation "Q" => Src.assembled P.randomString model guard link link' batch

theorem checkBatch_eq (commitments : Commitment → Commitment × Commitment) (files : ProofStrings) (bare : files.Bare) (client : Bytes) (k : Bytes → Bytes × batch.Outcome → Option β) :
    ((srcCheck h ((Q).resolve (Q).links (commitments files.safeguardCommitment) (ProofStrings.src { files with slotString := client }).1 (ProofStrings.src files).2)).bind fun r =>
      (srcCheck h ((Q).checkBatch (commitments r.1.safeguardCommitment) r.1 r.2)).bind (k r.1.client)) =
    (Check.at h (P.checkBatch p {} (commitments files.safeguardCommitment) files)).bind fun r => k client (r.1, out r.2.1 r.2.2.1) := by
  have drawn : (FlashProve.Compiler.drawString P.randomString).evaluate h = P.drawString.evaluate h := by
    rw [FlashProve.Compiler.drawString, HolographicProtocol.drawString, DeterministicAlgorithm.evaluate_mapM, FlashProve.Compiler.evaluate_mapM]; rfl
  at_simp [FlashProve.Compiler.Protocol.resolve, FlashProve.Compiler.Protocol.checkBatch, HolographicProtocol.checkBatch, HolographicProtocol.checkBatchString, drawn, b.noIndex, Option.elim, Option.toList, List.map_nil,
    ProofStrings.src]
  rw [interleave, checkFiles_eq w wl _ _ _ bare.1, checkFiles_eq s sl _ _ _ bare.2]
  at_simp [linkOf, fileHashes_eq w.toShaped, b.configuration, b.label, b.rounds, FlashProve.Compiler.Rounds.start, chain_eq, finished_bind, List.append_nil]
  refine Option.bind_congr fun x _ => Option.bind_congr fun y _ => Option.bind_congr fun options _ => Option.bind_congr fun root _ =>
    Option.bind_congr fun free _ => ?_
  rw [run_eq _ none _ nofun _ [(1, P.weights.copy, x.2.1), (8, P.safeguard.copy, y.2.1)], Option.bind_assoc]
  · refine Option.bind_congr fun ⟨r, rest⟩ _ => ?_
    cases rest <;> rfl
  · intro name _
    simp only [cond, List.cons_append, List.nil_append, List.lookup_cons]
    cases name == 1 <;> cases name == 8 <;> rfl

omit w wl s sl in
theorem client_part (root second outcome prompt output file) : srcCheck h (clientPart batch prompt output file (root, out second outcome)) =
    Check.at h (P.checkSlotString p root second outcome prompt output file) := by
  at_simp [clientPart, HolographicProtocol.checkSlotString, b.maskLength, b.head, b.text, b.slots, checkPaths_same _ _ _ _, List.append_nil]
  refine congrArg _ (Option.bind_congr fun form _ => Option.bind_congr fun slot _ => Option.bind_congr fun _ _ =>
    Option.bind_congr fun _ _ => Option.bind_congr fun mask _ => ?_)
  by_cases c : form.1 = [0]
  swap; · at_simp [if_neg c, Bool.false_eq_true, false_and, if_false]
  at_simp [if_pos c]
  classical
  exact Option.bind_congr fun _ _ => Option.bind_congr fun _ _ => Option.bind_congr fun _ e =>
    if_congr (b.holds _ _ _ (checkPaths_lt e) ..) rfl rfl

omit w wl s sl in
theorem slot_part (root second outcome) : ∃ f : Bytes → Option (ℕ × ℕ), (∀ file, srcCheck h (slotPart batch (root, out second outcome) file) = f file) ∧
    ∀ evidence all, Check.at h (P.checkOpenings p root second outcome evidence all) = (evidence.mapM f).bind fun l =>
      (if bif all then decide ((l.map (·.1)).Perm (List.range batch.slots)) else decide (evidence.length ≤ batch.slots) then some l else none) := by
  refine ⟨_, fun _ => rfl, fun evidence all => Eq.symm ?_⟩
  at_simp [slotPart, HolographicProtocol.checkOpenings, HolographicProtocol.readOpening, Check.at_mapM, b.verdictMaskLength, b.slots, checkPaths_same _ _ _ _, ite_bind]
  refine congrArg₂ _ (congrArg (List.mapM · _) (funext fun file => ?_)) (funext fun _ => by cases all <;> simp)
  refine congrArg _ (Option.bind_congr fun slot _ => Option.bind_congr fun _ _ => Option.bind_congr fun _ _ =>
    Option.bind_congr fun mask _ => Option.bind_congr fun _ e => ?_)
  rw [b.verdict _ _ _ (checkPaths_lt e)]
  cases P.readBits p second outcome (number slot.1) mask.1 <;> rfl

omit w wl s sl in
theorem bitsRead_part (root second outcome evidence) : srcCheck h (bitsReadPart batch evidence (root, out second outcome)) =
    Check.at h (P.checkOpenings p root second outcome evidence) := by
  obtain ⟨f, a, c⟩ := slot_part (h := h) b root second outcome
  at_simp [c, bitsReadPart, FlashProve.Compiler.Check.at_mapM, a, ite_bind, cond, decide_eq_true_eq]

theorem client_eq (commitment prompt output) (files : ProofStrings) (bare : files.Bare) : (P.check commitment prompt output (p, {}, files)).evaluate h =
    (srcCheck h ((Q).check false commitment prompt output (ProofStrings.src files))).isSome := by
  refine (DeterministicAlgorithm.evaluate_bind h _ _).trans (congrArg Option.isSome (?_ : Check.at h _ = _))
  simp only [FlashProve.Compiler.LinkedProtocol.check, FlashProve.Compiler.Protocol.checkLinked, FlashProve.Compiler.Protocol.checkClient,
    FlashProve.Compiler.Check.at_bind, Check.at_bind]
  symm
  refine Eq.trans ?_ ((checkBatch_eq (h := h) w wl s sl b (commitment, ·) files bare files.slotString fun client r =>
    srcCheck h (clientPart batch prompt output client r)).trans (Option.bind_congr ?_))
  · rw [b.files]; rfl
  rintro ⟨root, second, outcome, _⟩ -
  exact client_part b ..

theorem evidence_eq (commitments) (files : ProofStrings) (bare : files.Bare) (evidence) (client : Bytes) : (P.readOpenings commitments (p, {}, files) evidence).evaluate h =
    ((FlashProve.Compiler.compileBitCheckLinked Q false).read commitments (ProofStrings.src { files with slotString := client }) evidence).evaluate (ruledHash h) := by
  simp only [HolographicProtocol.readOpenings, FlashProve.Compiler.compileBitCheckLinked, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind,
    Src.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Src.evaluate_pure]
  generalize ruledHash h = h
  refine funext fun slot => congrArg (Option.bind · _) (?_ : Check.at h _ = srcCheck h _)
  simp only [FlashProve.Compiler.Protocol.bitCheckLinked, FlashProve.Compiler.Protocol.bitCheck, Check.at_bind]
  symm
  refine Eq.trans ?_ ((checkBatch_eq (h := h) w wl s sl b (fun _ => commitments) files bare client fun _ r =>
    srcCheck h (bitsReadPart batch evidence r)).trans (Option.bind_congr ?_))
  · exact (FlashProve.Compiler.Check.at_bind ..).trans (Option.bind_congr fun _ _ => FlashProve.Compiler.Check.at_bind ..)
  rintro ⟨root, second, outcome, _⟩ -
  exact bitsRead_part b ..

end Proofs.Compiler
