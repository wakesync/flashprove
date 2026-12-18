-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedCut.lean: the full checks, cut into checks of the one-time files, of links and of a request. -/
import KL.KeyedFacts
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Linking Relation CheatsAtMost)
open scoped ENNReal Classical
variable {Mode Weights Safeguard Key : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode × ℕ}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop}
/-- The files of the full checks. -/
def whole (model safeguard : Sealed × Bytes) (proof : Proof) : ProofFiles := ⟨model.1.2 ++ model.2, proof.names, proof.batch, proof.client, safeguard.1.1, safeguard.1.2 ++ safeguard.2, proof.safeguardNames⟩
def linkFiles (link : Option ((Bytes × Bytes) × Bytes × Bytes)) : LinkFiles := (link.map fun l => l.1.1 ++ l.2.1, link.map fun l => l.1.2 ++ l.2.2)
namespace Proof
section
variable {Name Secret : Type} [DecidableEq Name] {p : Committed Name Secret} {h : Hash} {string : List Bytes} {c : Commitment}
omit [DecidableEq Name] in
theorem keep_head {head : Bytes} (long : head.length = headLength p) (tail : Bytes) : p.keep c (head ++ tail) = p.keep c head := by
  unfold headLength at long
  simp only [Committed.keep, List.take_left' long, List.take_of_length_le long.le]
/-- At a kept digest only the head is read. -/
theorem first_tail {head : Bytes} (long : head.length = headLength p) (tail : Bytes) (d : Digest) :
    Check.at h (p.first string c (head ++ tail) (some d)) = Check.at h (p.first string c head (some d)) := by
  have split {n : ℕ} {x : Bytes} {m} (l : x.length = n + m) : ∃ a b, x = a ++ b ∧ a.length = n ∧ b.length = m :=
    ⟨x.take n, x.drop n, (List.take_append_drop ..).symm, by simp [l], by simp [l]⟩
  have same := keep_head (c := c) long tail
  obtain ⟨a, x, rfl, la, lx⟩ := split (n := 2) (m := 32 + (32 + p.indexLength)) (long.trans (by unfold headLength; omega))
  obtain ⟨b, y, rfl, lb, ly⟩ := split lx
  obtain ⟨e, i, rfl, le, li⟩ := split ly
  have read {n : ℕ} {x : Bytes} (l : x.length = n) (y : Bytes) : Reading.at h (read n) (x ++ y) = some (x, y) := by subst l; simp
  have last := read li []
  have set (x : Bytes) : Reading.at h (set ([] : Bytes) : Reading PUnit) x = some (⟨⟩, []) := rfl
  rw [List.append_nil] at last
  unfold Committed.first
  rw [same]
  generalize p.keep c _ = keep
  simp only [List.append_assoc, Reading.at_whole, Reading.at_bind, read la, read lb, read le, read li, last, Option.bind_some, Reading.at_liftM,
    Reading.at_guard, reduceCtorEq, if_false, Reading.at_pure]
  split
  · split <;> simp only [Option.bind_some, Option.bind_none, set]
  · rfl
theorem once_iff {pieces mark} {sealed : Sealed} {proof} : Check.at h (checkOnce p pieces mark sealed proof) = some () ↔
    (sealed.2.head? = some mark ∧ sealed.2.length = headLength p) ∧ ∃ r, Check.at h (p.first ((drawString pieces).evaluate h) sealed.1 (sealed.2 ++ proof) none) = some r := by
  simp only [checkOnce, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Check.at_pure]
  split
  · simp [*, Option.bind_eq_some_iff]
  · simp [*]
/-- A file that passes is cut into a head and a proof that pass alone. -/
theorem once_of_first {pieces mark file r} (marked : file.head? = some mark) (yes : Check.at h (p.first ((drawString pieces).evaluate h) c file none) = some r) :
    let made := cut (headLength p) (c, file); Check.at h (checkOnce p pieces mark made.1 made.2) = some () := by
  have long : headLength p ≤ file.length := by
    by_contra short
    unfold Committed.first at yes
    simp only [Reading.at_whole, finished, Reading.at_bind, Reading.at_read, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at yes
    obtain ⟨_, ⟨_, ⟨l1, rfl⟩, _, ⟨l2, rfl⟩, _, ⟨l3, rfl⟩, _, ⟨l4, rfl⟩, -⟩, -⟩ := yes
    simp only [List.length_drop, headLength] at *
    omega
  refine once_iff.2 ⟨⟨?_, List.length_take_of_le long⟩, r, by rw [cut, List.take_append_drop]; exact yes⟩
  rw [cut, List.head?_take, if_neg (by unfold headLength; omega)]; exact marked
/-- Beside a file and a link that pass alone, the files resolve, and the check goes as on the head in use at its own digest. -/
theorem resolved {pieces link} {head proof : Bytes} {later : Option (Bytes × Bytes)} (once : Check.at h (checkOnce p pieces 0 (c, head) proof) = some ())
    (linked : ∀ l ∈ later, Check.at h (checkOnce (p.via link) pieces 1 (c, l.1) l.2) = some ()) : let s := (drawString pieces).evaluate h; let now := later.elim head (·.1)
    ∃ r, Check.at h (p.resolve link s c (head ++ proof) none (later.map fun l => l.1 ++ l.2) none) = some r ∧
      ∀ names, Check.at h (p.check s c r.1 names r.2) = Check.at h (p.check s c now names (some ((p.keep c now).evaluate h))) := by
  have mark {a : Bytes} {m} (b) (e : a.head? = some m) : (a ++ b).head? = some m := by rw [List.head?_append, e]; rfl
  obtain ⟨⟨zero, long⟩, r, yes⟩ := once_iff.1 once
  rcases later with _ | ⟨head', proof'⟩
  · refine ⟨(head ++ proof, none), by simp only [Committed.resolve, Check.at_bind, Check.at_guard, mark proof zero, if_true, Option.bind_some, Option.map_none, Check.at_pure], fun names => ?_⟩
    have own := first_atOwnDigest yes
    rw [first_tail long, keep_head long] at own
    simp only [check_split, Check.at_bind, Option.elim]
    rw [yes, own]
  · obtain ⟨⟨one, long'⟩, r', yes'⟩ := once_iff.1 (linked _ rfl)
    refine ⟨_, resolve_link (mark proof zero) (mark proof' one) yes yes', fun names => ?_⟩
    simp only [check_split, Check.at_bind, Option.elim]
    rw [first_tail (p := p) long', keep_head (p := p) long']
/-- What a file that resolves and passes has shown. -/
theorem once_of_resolve {pieces link setup later r names found} (yes : Check.at h (p.resolve link ((drawString pieces).evaluate h) c setup none later none) = some r)
    (more : Check.at h (p.check ((drawString pieces).evaluate h) c r.1 names r.2) = some found) :
    (let made := cut (headLength p) (c, setup); Check.at h (checkOnce p pieces 0 made.1 made.2) = some ()) ∧
    ∀ file ∈ later, let l := cut (headLength p) (c, file); Check.at h (checkOnce (p.via link) pieces 1 l.1 l.2) = some () := by
  rcases later with _ | file <;>
    simp only [Committed.resolve, Check.at_bind, Check.at_guard, Check.at_pure, Check.at_liftM, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at yes
  · obtain ⟨_, ⟨zero, -⟩, rfl⟩ := yes
    rw [check_split, Check.at_bind, Option.bind_eq_some_iff] at more
    obtain ⟨_, a, -⟩ := more
    exact ⟨once_of_first zero a, nofun⟩
  · obtain ⟨_, ⟨zero, -⟩, _, ⟨one, -⟩, _, a, _, b, -⟩ := yes
    exact ⟨once_of_first zero a, by rintro _ ⟨⟩; exact once_of_first (p := p.via link) one b⟩
end
end Proof
/-- **Beside commit proofs and a link that pass, the check of a request is the full check** on the slots that are opened. -/
theorem request_iff (has : modes.safeguard = some part) (hash : Hash) {model safeguard : Sealed × Bytes} {link : Option ((Bytes × Bytes) × Bytes × Bytes)}
    (once : Check.at hash (checkOnce modes.model modes.randomString 0 model.1 model.2) = some () ∧ Check.at hash (checkOnce part modes.randomString 0 safeguard.1 safeguard.2) = some ())
    (linked : ∀ l ∈ link, Check.at hash (checkOnce (modes.model.via modes.modelLink) modes.randomString 1 (model.1.1, l.1.1) l.2.1) = some () ∧
      Check.at hash (checkOnce (part.via modes.safeguardLink) modes.randomString 1 (safeguard.1.1, l.1.2) l.2.2) = some ())
    (mode scoreClass) (request : Request) (proof : Proof) :
    let P := modes.at mode; let links := (modes.linked mode).links; let files := whole model safeguard proof; let prompt := scoreClass :: request.words
    Check.at hash (checkRequest modes part Fits mode scoreClass (model.1.1, link.elim model.1.2 (·.1.1)) (safeguard.1.1, link.elim safeguard.1.2 (·.1.2)) request proof) = some () ↔
      Fits mode prompt request.reply ∧ Check.at hash (P.checkLinked links false model.1.1 prompt request.reply files (linkFiles link) (none, none) (none, none)) = some () ∧
      ∀ bits ∈ request.bits, ∃ verdicts, Check.at hash (P.bitCheckSomeLinked links (model.1.1, safeguard.1.1) { files with client := [] } (linkFiles link) proof.evidence (none, none) (none, none)) = some verdicts ∧
        verdicts.lookup (number ((proof.client.drop 1).take 4)) = some bits := by
  intro P links files prompt
  obtain ⟨⟨w, k⟩, a, a'⟩ := Proof.resolved (later := link.map fun l => (l.1.1, l.2.1)) once.1 fun _ m => by
    obtain ⟨l, m', rfl⟩ := Option.map_eq_some_iff.1 m; exact (linked l m').1
  obtain ⟨⟨w', k'⟩, b, b'⟩ := Proof.resolved (later := link.map fun l => (l.1.2, l.2.2)) once.2 fun _ m => by
    obtain ⟨l, m', rfl⟩ := Option.map_eq_some_iff.1 m; exact (linked l m').2
  simp only [Option.map_map, Function.comp_def, Option.elim_map] at a a' b b'
  have resolve (client) : Check.at hash (P.resolve links (model.1.1, safeguard.1.1) { files with client } (linkFiles link) (none, none) (none, none)) =
      some ({ files with client, weights := w, safeguardWeights := w' }, k, k') := by
    simp only [Protocol.resolve, Check.at_bind, Check.at_liftM, Option.bind_some, P, links, files, whole, linkFiles, has, a, b, Check.at_pure]
  have batch (client) : Check.at hash (P.checkBatch (model.1.1, safeguard.1.1) { files with client, weights := w, safeguardWeights := w' } (k, k')) =
      Check.at hash (P.checkBatch (model.1.1, safeguard.1.1) { files with client, weights := link.elim model.1.2 (·.1.1), safeguardWeights := link.elim safeguard.1.2 (·.1.2) }
        (some ((modes.model.keep model.1.1 (link.elim model.1.2 (·.1.1))).evaluate hash), some ((part.keep safeguard.1.1 (link.elim safeguard.1.2 (·.1.2))).evaluate hash))) := by
    simp only [Protocol.checkBatch, Check.at_bind, Check.at_liftM, Option.bind_some, P, has, a', b']
  let now : ProofFiles := { files with weights := link.elim model.1.2 (·.1.1), safeguardWeights := link.elim safeguard.1.2 (·.1.2) }
  let kept : KeptDigests := (some ((modes.model.keep model.1.1 now.weights).evaluate hash), some ((part.keep safeguard.1.1 now.safeguardWeights).evaluate hash))
  have client : Check.at hash (P.checkLinked links false model.1.1 prompt request.reply files (linkFiles link) (none, none) (none, none)) =
      Check.at hash (P.checkClient false model.1.1 prompt request.reply now kept) := by
    rw [Protocol.checkLinked, Check.at_bind]
    refine (congrArg (Option.bind · _) (resolve files.client)).trans ?_
    simp only [Option.bind_some, Protocol.checkClient]
    rw [Check.at_bind, Check.at_bind]
    exact congrArg (Option.bind · _) (batch files.client)
  have bitCheck : Check.at hash (P.bitCheckSomeLinked links (model.1.1, safeguard.1.1) { files with client := [] } (linkFiles link) proof.evidence (none, none) (none, none)) =
      Check.at hash (P.bitCheckSome (model.1.1, safeguard.1.1) { now with client := [] } proof.evidence kept) := by
    rw [Protocol.bitCheckSomeLinked, Check.at_bind, resolve]
    simp only [Option.bind_some, Protocol.bitCheckSome]
    rw [Check.at_bind, Check.at_bind]
    exact congrArg (Option.bind · _) (batch [])
  rw [client, bitCheck]
  unfold checkRequest
  rcases request.bits with _ | bits <;>
    simp only [Check.at_bind, Check.at_guard, Check.at_liftM, Check.at_pure, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.mem_def, reduceCtorEq,
      Option.some.injEq, and_true, forall_eq', IsEmpty.forall_iff, implies_true]
  · exact ⟨fun ⟨_, x, _, y⟩ => ⟨x, y⟩, fun ⟨x, y⟩ => ⟨(), x, (), y⟩⟩
  · exact ⟨fun ⟨_, x, _, y⟩ => ⟨x, y⟩, fun ⟨x, y⟩ => ⟨(), x, (), y⟩⟩
/-- **A bit check that passes has one-time files and links that pass alone.** -/
theorem once_of_bitCheck (has : modes.safeguard = some part) (hash : Hash) {mode c files links evidence verdicts}
    (yes : Check.at hash ((modes.at mode).bitCheckLinked (modes.linked mode).links (c, files.safeguardCommitment) files links evidence (none, none) (none, none)) = some verdicts) :
    let model := cut (headLength modes.model) (c, files.weights); let safeguard := cut (headLength part) (files.safeguardCommitment, files.safeguardWeights)
    (Check.at hash (checkOnce modes.model modes.randomString 0 model.1 model.2) = some () ∧ Check.at hash (checkOnce part modes.randomString 0 safeguard.1 safeguard.2) = some ()) ∧
    (∀ file ∈ links.1, let l := cut (headLength modes.model) (c, file); Check.at hash (checkOnce (modes.model.via modes.modelLink) modes.randomString 1 l.1 l.2) = some ()) ∧
    ∀ file ∈ links.2, let l := cut (headLength part) (files.safeguardCommitment, file); Check.at hash (checkOnce (part.via modes.safeguardLink) modes.randomString 1 l.1 l.2) = some () := by
  simp only [Protocol.bitCheckLinked, Protocol.resolve, Protocol.bitCheck, Protocol.checkBatch, has, Check.at_bind, Check.at_liftM, Check.at_pure, Option.bind_some] at yes
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at yes
  obtain ⟨_, ⟨r, a, r', b, rfl⟩, _, ⟨_, a', _, b', -⟩, -⟩ := yes
  exact ⟨⟨(Proof.once_of_resolve a a').1, (Proof.once_of_resolve b b').1⟩, (Proof.once_of_resolve a a').2, (Proof.once_of_resolve b b').2⟩
end KL.Keyed
