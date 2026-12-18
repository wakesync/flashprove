-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardLinkWork.lean: with both links, clients accept and the bit check reads the right verdicts, where searches find. -/
import KL.GuardLinkZk
import KL.LinkWork
set_option linter.unusedSectionVars false
noncomputable section
namespace FlashProve.Compiler
open VerifiableInference
attribute [-simp] evaluate_hash
variable {Weights Safeguard Verdict : Type} {h : Hash} {protocol : LinkedProtocol Weights Safeguard Verdict} {committers : protocol.Committers} {a b : LinkProver protocol.Name} {prover : protocol.Prover}
  (finds : SearchesFind h) (zero : Marked committers.model.attempts 0 ∧ ∀ part mem, Marked (committers.safeguard part mem).attempts 0) (one : Marked a.attempts 1 ∧ Marked b.attempts 1)
  (setup : ∀ string, Coins protocol.randomString.length string → protocol.model.Found string committers.model 1 (fun _ _ => True) ∧
    ∀ part mem, Committed.Found part string (committers.safeguard part mem) 1 fun _ _ => True) (guarded : protocol.safeguard.isSome)
include finds zero one setup guarded
theorem resolve_found (name : ℕ → Bytes) (slot : ℕ) (client : Bytes) {x} :
    let own := (protocol.ownFiles h committers (some a, some b) prover name slot).1
    let made := ((protocol.proveAfter committers (some a, some b) prover name).evaluate h slot).1
    let c := protocol.commitment h committers
    Check.at h ((protocol.after (some a, some b)).checkBatch (c, own.safeguardCommitment) { own with client := client } (none, none)) = some x →
    ∃ kept, Check.at h (protocol.resolve protocol.links (c, own.safeguardCommitment) { made.1 with client := client } made.2 (none, none) (none, none)) = some ({ own with client := client }, kept) ∧
      Check.at h (protocol.checkBatch (c, own.safeguardCommitment) { own with client := client } kept) = some x := by
  intro own made c e
  obtain ⟨w, w', -⟩ := prove_files (h := h) (protocol.after (some a, some b)) (protocol.committersAfter committers (some a, some b)) (protocol.proverAfter (some a, some b) prover) name slot
  obtain ⟨model, guard⟩ := setup _ (coins_drawString h _)
  simp only [made, proveAfter_eq]
  refine resolve_batch e (fun l e => ?_) (fun part mem l e => ?_) fun absent => by simp [absent] at guarded
  · obtain ⟨_, -, -, u⟩ := model.check h finds
    rw [check_split, Check.at_bind, Option.bind_eq_some_iff, Committed.release_commitment] at u
    obtain ⟨_, first, -⟩ := u
    obtain ⟨⟨_, v⟩, c⟩ := check_via e
    rw [release_model]
    refine ⟨_, resolve_link (Committed.release_mark h _ (zero.1 _)) ?_ first v, c⟩
    rw [show own.weights = _ from w, release_model]
    exact Committed.release_mark h _ (one.1 _)
  · obtain ⟨mem', same⟩ := proverVia_at protocol.links.safeguard (some b) committers.safeguard part mem
    obtain ⟨_, -, -, u⟩ := (guard part mem).check h finds
    rw [check_split, Check.at_bind, Option.bind_eq_some_iff, Committed.release_commitment, ← ownFiles_safeguardCommitment (later := (some a, some b)) (prover := prover) name slot part mem] at u
    obtain ⟨_, first, -⟩ := u
    obtain ⟨⟨_, v⟩, c⟩ := check_via e
    rw [(release_safeguard _ committers).1 part mem]
    refine ⟨_, resolve_link (Committed.release_mark h _ (zero.2 part mem _)) ?_ first v, c⟩
    rw [show own.safeguardWeights = _ from w', (release_safeguard (protocol.after (some a, some b)) _).1 _ mem', show (protocol.committersAfter committers (some a, some b)).safeguard _ mem' = _ from same]
    exact Committed.release_mark h _ (one.2 _)
theorem checkBoth_found {slot} (accepts : (protocol.after (some a, some b)).SlotFound (protocol.committersAfter committers (some a, some b)) (protocol.proverAfter (some a, some b) prover) slot) (name : ℕ → Bytes) :
    let made := ((protocol.proveAfter committers (some a, some b) prover name).evaluate h slot).1
    Check.at h (protocol.checkLinked protocol.links false (protocol.commitment h committers) (prover.seat slot).prompt (prover.seat slot).output made.1 made.2 (none, none) (none, none)) = some () := by
  intro made
  have yes := accepts.checkClient h finds name
  rw [Protocol.checkClient, Check.at_bind, Option.bind_eq_some_iff] at yes
  obtain ⟨x, batch, rest⟩ := yes
  obtain ⟨kept, resolved, checked⟩ := resolve_found finds zero one setup guarded name slot _ batch
  simp only [made, proveAfter_eq] at resolved ⊢
  rw [Protocol.checkLinked, Check.at_bind, resolved, Option.bind_some]
  exact (Check.at_bind ..).trans ((congrArg (Option.bind · _) checked).trans rest)
theorem bitCheckBoth_found {property : protocol.Outcome → Prop} (accepts : (protocol.after (some a, some b)).BatchFound (protocol.committersAfter committers (some a, some b)) (protocol.proverAfter (some a, some b) prover) property)
    (part) (mem : protocol.safeguard = some part) (few : protocol.slots ≤ 2 ^ 32) (lengths : ∀ slot < protocol.slots,
      (prover.seat slot).verdictSalt.length = 32 ∧ (prover.seat slot).verdictMasks.length = protocol.verdictMaskLength) (name : ℕ → Bytes) :
    let made := (protocol.proveAfter committers (some a, some b) prover name).evaluate h
    ∃ outcome, property outcome ∧ Check.at h (protocol.bitCheckLinked protocol.links (protocol.commitment h committers,
        (part.commit protocol.randomString (committers.safeguard part mem).secret (committers.safeguard part mem).randomness).evaluate h)
        { (made 0).1.1 with client := [] } (made 0).1.2 ((List.range protocol.slots).map fun slot => (made slot).2) (none, none) (none, none)) =
      (List.range protocol.slots).mapM fun slot => (protocol.verdict outcome slot (prover.seat slot).verdictMasks).map (slot, ·) := by
  intro made
  obtain ⟨outcome, holds, reads⟩ := accepts.bitCheck h finds (by simp [mem]) few lengths name 0
  refine ⟨outcome, holds, Eq.trans ?_ reads⟩
  obtain ⟨x, batch⟩ : ∃ x, Check.at h ((protocol.after (some a, some b)).checkBatch (protocol.commitment h committers, (protocol.ownFiles h committers (some a, some b) prover name 0).1.safeguardCommitment)
      { (protocol.ownFiles h committers (some a, some b) prover name 0).1 with client := [] } (none, none)) = some x := by
    obtain ⟨files, root, outcome, path, -, checked, slots⟩ := accepts.prove h finds name
    obtain ⟨client, made⟩ := (slots 0).1
    simp only [LinkedProtocol.ownFiles, made]
    exact ⟨_, checked _⟩
  obtain ⟨kept, resolved, checked⟩ := resolve_found finds zero one setup guarded name 0 [] batch
  rw [← ownFiles_safeguardCommitment (later := (some a, some b)) (prover := prover) name 0 part mem, Protocol.bitCheckLinked, Check.at_bind, resolved, Option.bind_some]
  simp only [made, proveAfter_eq]
  exact (Check.at_bind ..).trans ((congrArg (Option.bind · _) checked).trans ((Check.at_bind ..).trans (congrArg (Option.bind · _) batch)).symm)
end FlashProve.Compiler

namespace FlashProve.Iop.Proof
open VerifiableInference Compiler
variable {Weights Safeguard Verdict : Type} {iop : Protocol Weights Safeguard Verdict} {layout : ProtocolLayout iop.Name} {committers : iop.Committers} {a b : LinkProver iop.Name} {prover : iop.Prover}
  {slot : ℕ} {salts salts' own own' : Salts}
theorem setup_found (fits : prover.FitsFound layout slot) (full : salts.Full 32) (setup : ∀ string, iop.model.Accepts string committers.model 1 (fun _ _ => True) ∧
      ∀ scheme mem, Scheme.Accepts scheme string (committers.safeguard scheme mem) 1 fun _ _ => True) (string) :
    (iop.laidOut layout).model.Found string ((committers.dress layout).salted salts).model 1 (fun _ _ => True) ∧
      ∀ part mem, Committed.Found part string (((committers.dress layout).salted salts).safeguard part mem) 1 fun _ _ => True :=
  have long (index) : (salts index).length = 32 := (full index).trans (length_zero32 index)
  ⟨scheme_found fits.names.1 (by norm_num) (fun a => (fits.offline a).1) long (fun _ _ _ _ _ _ _ _ => trivial) (setup string).1,
    ifAny_found (by norm_num) (fun a => (fits.offline a).2) (fun _ => long _) (fun _ _ _ _ _ _ _ _ => trivial) _ _ fits.names.2 (setup string).2⟩
theorem both_found {property} (fits : prover.FitsFound layout slot) (full : salts.Full 32 ∧ salts'.Full 40 ∧ own.Full 32 ∧ ∀ index, (own' index).length = 32) (guarded : iop.safeguard.isSome)
    (search : ∀ second j, (layout.model.proof true second).work j ≤ 32 ∧ (layout.safeguard.proof true second).work j ≤ 32)
    (accepts : (iop.after (some a, some b)).AcceptsBatch ⟨committers.model.via (some a), viaIfAny (some b) _ committers.safeguard⟩ ⟨prover.copy, prover.entry, prover.attempt⟩ property) :
    let laid := iop.laidOutWithLinks layout; let later := laidOutLinks (iop := iop) (some a, some b) layout (own, own')
    (laid.after later).BatchFound (laid.committersAfter ((committers.dress layout).salted salts) later) (laid.proverAfter later ((prover.dress layout).salted salts')) property := by
  have long {s : Salts} (h : s.Full 32) (index) : (s index).length = 32 := (h index).trans (length_zero32 index)
  refine ⟨by simp [LinkedProtocol.proverAfter, Compiler.Protocol.Prover.salted, Protocol.Prover.dress, littleEndian], fun string coins => ?_⟩
  refine link_found fits.names.1 fits.numbers.1 (fun s j => (search s j).1) (long full.1) (long full.2.2.1) ?_ (accepts string (fits.pieces ▸ coins))
  rintro name size rule symbols mine data long' ⟨-, more⟩
  obtain ⟨_, _, _, model, safeguard, _⟩ := iop
  obtain ⟨scheme, rfl⟩ : ∃ s, safeguard = some s := Option.isSome_iff_exists.1 guarded
  refine ⟨nofun, ?_⟩
  rintro _ ⟨⟩
  refine link_found (fits.names.2 _ rfl) fits.numbers.1 (fun s j => (search s j).2) (fun _ => long full.1 _) full.2.2.2 (fun _ _ _ _ _ _ long'' h second => ?_) (more _ rfl)
  exact ⟨(h second).1, Found.accepts_dress (fits.online _ _ _ _) _ 0 0 0 (fun _ => (full.2.1 _).trans (by cases second <;> simp [zeroSalts, littleEndian]))
    (((carried_nil []).cons _ _ _ long'').cons _ _ _ long') (h second).2⟩
theorem both_served {h : Hash} (finds : SearchesFind h) (fits : prover.FitsFound layout slot) (full : salts.Full 32 ∧ salts'.Full 40 ∧ own.Full 32 ∧ ∀ index, (own' index).length = 32) (guarded : iop.safeguard.isSome)
    (search : ∀ second j, (layout.model.proof true second).work j ≤ 32 ∧ (layout.safeguard.proof true second).work j ≤ 32) (few : iop.slots < 2 ^ 32)
    (setup : ∀ string, iop.model.Accepts string committers.model 1 (fun _ _ => True) ∧ ∀ scheme mem, Scheme.Accepts scheme string (committers.safeguard scheme mem) 1 fun _ _ => True) (name : ℕ → Bytes) :
    let laid := iop.laidOutWithLinks layout; let held := (committers.dress layout).salted salts
    let made := (laid.proveAfter held (laidOutLinks (iop := iop) (some a, some b) layout (own, own')) ((prover.dress layout).salted salts') name).evaluate h
    let after : (iop.after (some a, some b)).Committers := ⟨committers.model.via (some a), viaIfAny (some b) _ committers.safeguard⟩
    (∀ i, (prover.entry i).replyMask.length = 20 → (iop.after (some a, some b)).Accepts after ⟨prover.copy, prover.entry, prover.attempt⟩ i →
      Check.at h (laid.checkLinked laid.links false (laid.commitment h held) (prover.entry i).prompt (prover.entry i).output (made i).1.1 (made i).1.2 (none, none) (none, none)) = some ()) ∧
    ∀ property, (iop.after (some a, some b)).AcceptsBatch after ⟨prover.copy, prover.entry, prover.attempt⟩ property → (∀ i < iop.slots, (prover.entry i).verdictMasks.length = iop.verdictMaskLength) →
      ∃ outcome, property outcome ∧ Check.at h (laid.bitCheckLinked laid.links (laid.commitment h held, (made 0).1.1.safeguardCommitment)
        { (made 0).1.1 with client := [] } (made 0).1.2 ((List.range iop.slots).map fun i => (made i).2) (none, none) (none, none)) =
        (List.range iop.slots).mapM fun i => (iop.verdict outcome i (prover.entry i).verdictMasks).map (i, ·) := by
  intro laid held made after
  have seat (i j) : (salts' (0, i, j)).length = 40 := (full.2.1 _).trans (by simp [zeroSalts, littleEndian])
  have zero : Marked held.model.attempts 0 ∧ ∀ part mem, Marked (held.safeguard part mem).attempts 0 := by
    refine ⟨fun _ _ _ _ => rfl, ?_⟩
    obtain ⟨_, _, _, model, safeguard, _⟩ := iop
    obtain ⟨scheme, rfl⟩ : ∃ s, safeguard = some s := Option.isSome_iff_exists.1 guarded
    rintro _ ⟨⟩; exact fun _ _ _ _ => rfl
  obtain ⟨part, some'⟩ : ∃ part, laid.safeguard = some part := Option.isSome_iff_exists.1 (by simpa [laid] using guarded)
  refine ⟨fun i long a => checkBoth_found (protocol := laid) (prover := (prover.dress layout).salted salts') finds zero ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (fun s _ => setup_found fits full.1 setup s) (by simp [some'])
    ⟨a.1, a.1.trans few, seat i 0, seat i 1, long, both_found fits full guarded search a.2⟩ name, fun property a long => ?_⟩
  have := bitCheckBoth_found (protocol := laid) (prover := (prover.dress layout).salted salts') finds zero ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (fun s _ => setup_found fits full.1 setup s) (by simp [some'])
    (both_found fits full guarded search a) _ some' few.le (fun i lt => ⟨(full.2.1 _).trans (by simp [zeroSalts, littleEndian]), long i lt⟩) name
  rw [← ownFiles_safeguardCommitment (prover := (prover.dress layout).salted salts') name 0 _ some'] at this
  rw [show (made 0).1.1.safeguardCommitment = _ from congrArg (·.1.1.safeguardCommitment) (proveAfter_eq name 0)]
  exact this
end FlashProve.Iop.Proof
