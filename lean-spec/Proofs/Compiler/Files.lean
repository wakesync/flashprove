-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.OnceFile
import KL.OnceWrong
import Proofs.Compiler.Rounds

/-! The files of a secret are checked as in the implementation. The implementation opens the seal twice and
reads a link's head again, which changes no answer. -/

noncomputable section
namespace Proofs.Compiler
open Statements
open FlashProve.Compiler (Committed LinkProof finished)
local notation "srcCheck" => FlashProve.Compiler.Check.at
local notation "srcRead" => FlashProve.Compiler.Reading.at
variable {α β Secret Secret' : Type} {h : Hash} {S : Encoding Secret} {g : Bool} {part : Committed ℕ Secret'}

theorem at_get (file) : srcRead h get file = some (file, file) := rfl
theorem at_set (x : Bytes) (file) : srcRead h (set x) file = some ((), x) := rfl
theorem finished_bind (x : Option β) (f : β → Option (α × Bytes)) : finished (x.bind f) = x.bind fun a => finished (f a) := by
  cases x <;> rfl
theorem finished_none : finished (none : Option (α × Bytes)) = none := rfl

theorem hash_length (x) : ((Statements.hash x).evaluate h).length = 32 := by
  show (littleEndian 32 _).length = 32
  simp only [littleEndian, List.length_map, List.length_range]

section
variable (m : S.Shaped g part)
include m

theorem fileHashes_eq : part.fileHashes.evaluate h = [] := by rw [Committed.fileHashes, m.publicFiles]; rfl
theorem point_eq (root) : (part.point root).evaluate h = (S.point g root).evaluate h := by
  rw [Committed.point, m.sampleLabel, m.sampleFrame]; rfl
theorem sealShape_eq : part.sealShape = S.saltedCommitment.toShape := by rw [Committed.sealShape, m.answerLength, m.sealTree]; rfl
theorem commitment_eq (root) : (part.commitment root).evaluate h = (S.ofSaltedCommitment root).evaluate h := by
  rw [Committed.commitment, Src.evaluate_bind, fileHashes_eq m, m.frame, List.append_nil]; rfl

theorem commit_eq {pieces string secret randomness secret' randomness'}
    (drawn : (FlashProve.Compiler.drawString pieces).evaluate h = string) (e : S.Encodes part string secret randomness secret' randomness') :
    (S.commit g string secret randomness).evaluate h = (part.commit pieces secret' randomness').evaluate h := by
  simp only [Encoding.commit, Committed.commit, DeterministicAlgorithm.evaluate_bind, Src.evaluate_bind, drawn, commitment_eq m,
    point_eq m, sealShape_eq m, m.anchor, ← build_root _ _ _ _ e.leaf]
  rw [build_root S.saltedCommitment]
  intro _ _
  rw [Committed.sealLeaf, e.answer]
  rw [Encoding.point, DeterministicAlgorithm.evaluate_bind, hash_length]

end

section
variable (m : S.Matches g part)
include m

omit m in
theorem firstWith_eq {key : IndexKey} (m : (S.under key).Matches g part) (linking : Bool) (rounds : List Bytes → Bytes → FlashProve.Compiler.Rounds ℕ Bytes) (string commitment file)
    (same : ∀ options : Bytes, options.head? = some (if linking then 1 else 0) → rounds string options = (S.under key).rounds linking string options)
    (avoids : ∀ second point answer, ((if linking then (S.under key).link else (S.under key).offline) second string point answer []).Avoids 0) :
    Check.at h (S.checkString g linking string key commitment file) = if file.head? = some (if linking then 1 else 0) then
      srcCheck h (KL.Paths.firstWith { part with label := if linking then (roleTags g).link else (roleTags g).commit, rounds }
        ((if linking then none else S.index).toList.map (indexOracle, ·.format.toShape, key.root)) string commitment file)
    else none := by
  generalize e : ({ part with label := if linking then (roleTags g).link else (roleTags g).commit, rounds } : Committed ℕ Secret') = own
  have a : own.fileHashes = part.fileHashes ∧ own.point = part.point ∧ own.sealShape = part.sealShape ∧ own.commitment = part.commitment ∧
      own.configuration = part.configuration ∧ own.indexLength = part.indexLength ∧ own.anchor = part.anchor ∧ own.sealName = part.sealName ∧
      own.rounds = rounds ∧ own.label = if linking then (roleTags g).link else (roleTags g).commit := by
    subst e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear e
  have b : (∀ root, (part.point root).evaluate h = (S.point g root).evaluate h) ∧ part.sealShape = S.saltedCommitment.toShape ∧
      (∀ root, (part.commitment root).evaluate h = (S.ofSaltedCommitment root).evaluate h) ∧ part.anchor = (1, S.word.toShape) ∧ part.indexLength = 32 + S.answerLength ∧
      part.configuration = S.proofLabel ++ key.tagBytes ++ S.label := ⟨point_eq (S := S.under key) m.toShaped, sealShape_eq (S := S.under key) m.toShaped, commitment_eq (S := S.under key) m.toShaped, m.anchor, m.indexLength, m.configuration⟩
  have iop (x y z) : (if linking then S.link x string y z (key.sample.take 32) else S.offline x string y z key.sample) =
      (if linking then (S.under key).link else (S.under key).offline) x string y z [] := by cases linking <;> rfl
  at_simp [Encoding.checkString, Encoding.readProof, iop]
  at_simp [KL.Paths.firstWith, Committed.unseal, FlashProve.Compiler.Rounds.start, if_true, a, fileHashes_eq m.toShaped, b,
    m.sealName, at_get, at_set, opening_same _ _ _ _, chain_eq, List.append_nil, ite_bind]
  clear a b iop
  rw [FlashProve.Compiler.Reading.at_read h file 2]
  by_cases long : 2 ≤ file.length
  swap; · simp only [if_neg long, Option.bind_none, finished_none, ite_self]
  have head : (file.take 2).head? = file.head? := by cases file <;> rfl
  simp only [if_pos long, Option.bind_some, head]
  by_cases mark : file.head? = some (if linking then 1 else 0)
  swap; · simp only [mark, false_and, and_false, if_false, Option.bind_fun_none, finished_none]
  simp only [mark, true_and, if_true, same _ (head.trans mark)]
  refine congrArg _ (Option.bind_congr fun root _ => Option.bind_congr fun copy _ => Option.bind_congr fun sample _ => if_congr Iff.rfl ?_ rfl)
  refine Option.bind_congr fun leaf opened => ?_
  rw [apply_ite (Option.bind · _)]
  refine if_congr Iff.rfl ?_ rfl
  have flush (x y z) : ((chain x y z).evaluate h).flush.evaluate h = (chain x y z).evaluate h := rfl
  have look (x y : FlashProve.Compiler.TreeShape × Bytes) (l) : List.lookup 0 ([(1, x), (0, y)] ++ l) = some y := rfl
  at_simp [Encoding.rounds, FlashProve.Compiler.Rounds.run, List.mapM_cons, List.mapM_nil, look, Option.mem_def.1 opened,
    Bool.false_eq_true, if_false, flush_eq, flush, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [run_eq id (some 0) _ (by rintro _ ⟨⟩; exact avoids ..) _ ((1, S.word, leaf.1.flatten.take 32) ::
    (if linking then none else S.index).toList.map (indexOracle, ·.format, key.root))]
  · simp only [Option.bind_assoc, Option.bind_some, id, ite_bind]; rfl
  · generalize (if linking then none else S.index) = I
    rintro (_ | _ | n) ne
    · exact absurd rfl ne
    · rfl
    · cases I; · rfl
      simp only [Option.toList, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.lookup_cons]
      cases n + 1 + 1 == indexOracle <;> rfl

theorem first_marked {more string commitment file} (mark : file.head? ≠ some 0) : srcCheck h (KL.Paths.firstWith part more string commitment file) = none := by
  at_simp [KL.Paths.firstWith, if_true]
  rw [FlashProve.Compiler.Reading.at_read h file 2]
  obtain _ | ⟨x, rest⟩ := file
  · rfl
  have : ((x :: rest).take 2).getD 0 0 ≠ 0 := fun e => mark (congrArg some e)
  at_simp [ite_bind, m.rounds, if_neg this, FlashProve.Compiler.Rounds.start, FlashProve.Compiler.Rounds.run, Option.bind_fun_none, ite_self, finished_none]

theorem under_empty : (S.under {}).Matches g part :=
  { m with noIndex := rfl, configuration := m.configuration.trans (by simp [IndexKey.tagBytes]) }

omit m in
theorem checkFileWith_eq {key} (m : (S.under key).Matches g part) (string commitment file) : Check.at h (S.checkString g false string key commitment file) =
    srcCheck h (KL.Paths.firstWith part (S.index.toList.map (indexOracle, ·.format.toShape, key.root)) string commitment file) := by
  rw [firstWith_eq m false part.rounds _ _ _ (fun o e => by rw [m.rounds, if_pos]; cases o <;> simp_all) (m.avoids · _)]
  simp only [Bool.false_eq_true, if_false, ← m.label]
  split
  · rfl
  · next c => exact (first_marked m c).symm

omit m in
theorem checkLinkWith_eq {key link} (m : (S.under key).Matches g part) (l : (S.under key).LinkMatches g link) (string commitment file) :
    Check.at h (S.checkString g true string key commitment file) =
      if file.head? = some 1 then srcCheck h ((part.via link).first string commitment file none) else none := by
  rw [firstWith_eq m true link.rounds _ _ _ (fun o _ => l.rounds ..) (l.avoids · _)]
  simp only [if_true, ← l.label]; rfl

theorem checkFile_eq (string commitment file) :
    Check.at h (S.checkString g false string {} commitment file) = srcCheck h (part.first string commitment file none) := by
  rw [checkFileWith_eq (under_empty m), m.noIndex]; rfl

theorem checkLink_eq {link} (l : S.LinkMatches g link) (string commitment file) :
    Check.at h (S.checkString g true string {} commitment file) =
      if file.head? = some 1 then srcCheck h ((part.via link).first string commitment file none) else none :=
  checkLinkWith_eq (under_empty m) ⟨l.label, l.rounds, l.avoids⟩ ..

end

/-- A file that has passed passes again by its digest, with the same result. -/
theorem first_kept {link asked string commitment file r} (e : srcCheck h ((part.via link asked).first string commitment file none) = some r) :
    srcCheck h (part.first string commitment file (some ((part.keep commitment file).evaluate h))) = some r := by
  revert e
  at_simp [Committed.first, if_true, reduceCtorEq, if_false, at_set, finished_bind]
  simp only [Option.bind_eq_some_iff]
  rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he, _, _, _, _, z, _, last⟩
  refine ⟨a, ha, b, hb, c, hc, d, hd, e, he, ?_⟩
  simp only [finished, Option.bind_some, if_true] at last ⊢
  split at last
  exacts [last, nomatch last]

theorem number_one {b : Bytes} (four : b.length = 4) : number b = 1 ↔ b = littleEndian 4 1 := by
  refine ⟨fun e => ?_, by rintro rfl; rfl⟩
  have := FlashProve.Compiler.le_ofLE_self b
  rw [← FlashProve.Compiler.number_eq, ← FlashProve.Compiler.littleEndian_eq, number_eq, e, four] at this
  exact this.symm

/-- The check of a copy's file against the head of a proof. -/
def named (h : Hash) (commitment : Commitment) (file : Bytes) (r : Bytes × Bytes × Bytes) : Option (Bytes × Bytes × Bytes) :=
  if file.length = 36 ∧ file.take 4 = littleEndian 4 1 ∧ (Statements.hash (tagged 21 (file.drop 4))).evaluate h = r.2.1 then
    some (digestBytes commitment ++ (Statements.hash (tagged 9 r.1)).evaluate h ++ (Statements.hash (tagged 9 file)).evaluate h, file.drop 4, r.2.2)
  else none

/-- The result of the page's `checkFiles`, as the implementation's. -/
def linkOf (S : Encoding Secret) (g : Bool) (r : Bytes × Bytes × Bytes) : FlashProve.Compiler.Link ℕ :=
  ⟨r.1, [(bif g then 8 else 1, S.copy.toShape, r.2.1)], r.2.2, []⟩

theorem check_of (m : S.Shaped g part) (string commitment file names kept) : srcCheck h (part.check string commitment file names kept) =
    (srcCheck h (part.first string commitment file kept)).bind fun r => (named h commitment names r).bind fun r => some (linkOf S g r) := by
  refine (FlashProve.Compiler.Check.at_bind h _ _).trans (Option.bind_congr ?_)
  rintro ⟨head, copy, index⟩ -
  at_simp [m.copies, m.valuesLength, m.linked, m.copy, FlashProve.Compiler.checkPaths, Nat.clog_one_right, FlashProve.Compiler.climb,
    FlashProve.Compiler.Reading.at_read, ite_bind, List.forall_mem_singleton, Nat.zero_le, if_true, List.take_zero, List.drop_zero,
    List.append_nil, named, linkOf]
  by_cases long : names.length = 36
  · have a : (names.drop 4).take 32 = names.drop 4 := List.take_of_length_le (by simp [long])
    have b : (names.drop 4).drop 32 = [] := List.drop_of_length_le (by simp [long])
    have c := number_one (b := names.take 4) (by simp [long])
    simp only [a, b, ← c, List.take_append_drop, List.length_drop, long]
    split_ifs <;> first | rfl | omega | (exfalso; grind)
  · simp only [long, false_and, if_false]
    split_ifs <;> try rfl
    simp only [finished, Option.bind_some, List.drop_eq_nil_iff, List.length_drop] at *
    rw [if_neg]; omega

variable (m : S.Matches g part)
include m

theorem check_eq (string commitment file names kept) : srcCheck h (part.check string commitment file names kept) =
    (srcCheck h (part.first string commitment file kept)).bind fun r => (named h commitment names r).bind fun r => some (linkOf S g r) :=
  check_of m.toShaped ..

omit m in
/-- The checks of a secret's files behind that of the key. -/
def filesAt (S : Encoding Secret) (g : Bool) (string : List Bytes) (commitment : Commitment) (files : SecretStrings) : Check (Bytes × Bytes × Bytes) := do
  let check linking := S.checkString g linking string files.key commitment
  let setup ← check false files.commitString
  let (head, copy, sample) ← match files.link with
    | none => pure setup
    | some link => check true link
  checkCopy commitment head copy sample files.copy

omit m in
theorem checkFiles_split (string commitment files) : Check.at h (S.checkStrings g string commitment files) =
    (Check.at h (S.checkKey files.key)).bind fun _ => Check.at h (filesAt S g string commitment files) := Check.at_bind ..

open Classical in
theorem checkKey_plain (key) : Check.at h (S.checkKey key) = if key = {} then some () else none := by
  rw [Encoding.checkKey, m.noIndex]
  at_simp []

theorem filesAt_plain {link} (l : S.LinkMatches g link) (string commitment) (files : SecretStrings) (bare : files.key = {}) :
    ((srcCheck h (part.resolve link string commitment files.commitString none files.link none)).bind fun r =>
      srcCheck h (part.check string commitment r.1 files.copy r.2)) =
    (Check.at h (filesAt S g string commitment files)).bind fun r => some (linkOf S g r) := by
  obtain ⟨setup, copy, later, _⟩ := files
  cases bare
  by_cases mark : setup.head? = some 0
  swap; · at_simp [Committed.resolve, filesAt, checkCopy, checkFile_eq m, ← KL.Paths.firstWith_nil, first_marked m mark, if_neg mark]
  obtain _ | later := later
  · at_simp [Committed.resolve, filesAt, checkCopy, checkFile_eq m, if_pos mark, check_eq m, named, ite_bind]
  at_simp [Committed.resolve, filesAt, checkCopy, checkFile_eq m, checkLink_eq m l, if_pos mark, check_eq m]
  by_cases mark : later.head? = some 1
  swap; · at_simp [if_neg mark, Option.bind_fun_none]
  at_simp [if_pos mark]
  refine Option.bind_congr fun _ _ => Option.bind_congr fun r e => ?_
  at_simp [first_kept e, named, ite_bind]

/-- The page checks a secret's files in one pass. The implementation resolves the link first. -/
theorem checkFiles_eq {link} (l : S.LinkMatches g link) (string commitment) (files : SecretStrings) (bare : files.key = {}) :
    ((srcCheck h (part.resolve link string commitment files.commitString none files.link none)).bind fun r =>
      srcCheck h (part.check string commitment r.1 files.copy r.2)) =
    (Check.at h (S.checkStrings g string commitment files)).bind fun r => some (linkOf S g r) := by
  rw [checkFiles_split, checkKey_plain m, if_pos bare, filesAt_plain m l _ _ _ bare]; rfl

omit m

section
variable {link key K} (k : S.Keyed g part link key K)
include k

theorem keyed_free : part.fileHashes.evaluate h = [] := fileHashes_eq k.shaped

/-- A commit file alone, under its key. -/
theorem keyed_first (string commitment file) : Check.at h (S.checkString g false string key commitment file) =
    srcCheck h (K.elim (part.first string commitment file none) (·.first part string commitment file)) := by
  cases K with
  | none => exact k.2.2 ▸ checkFile_eq k.1 ..
  | some K =>
    obtain ⟨⟨I, i, a, b, c⟩, m, -⟩ := k
    rw [checkFileWith_eq m, Option.mem_def.1 i, Option.elim_some, KL.Paths.Once.first, a, b, c]; rfl

theorem keyed_link (string commitment file) : Check.at h (S.checkString g true string key commitment file) =
    if file.head? = some 1 then srcCheck h ((K.elim (part.via link) (·.linked part link)).first string commitment file none) else none := by
  cases K with
  | none => exact k.2.2 ▸ checkLink_eq k.1 k.2.1 ..
  | some K => exact checkLinkWith_eq k.2.1 k.2.2 ..

/-- Under keys. -/
theorem filesAt_eq (string commitment) (files : SecretStrings) (own : files.key = key) :
    ((srcCheck h (KL.Paths.Once.resolve part link K string commitment files.commitString files.link)).bind fun r =>
      srcCheck h (part.check string commitment r.1 files.copy r.2)) =
    (Check.at h (filesAt S g string commitment files)).bind fun r => some (linkOf S g r) := by
  cases K with
  | none => exact filesAt_plain k.1 k.2.1 _ _ _ (own.trans k.2.2)
  | some K =>
    have one := keyed_first (h := h) k string commitment
    have two := keyed_link (h := h) k string commitment
    have m := k.2.1
    have kept := check_of (h := h) k.shaped string commitment
    obtain ⟨setup, copy, later, _⟩ := files
    cases own
    simp only [Option.elim_some] at one two
    by_cases mark : setup.head? = some 0
    swap; · at_simp [KL.Paths.Once.resolve, KL.Paths.Once.under, filesAt, one, KL.Paths.Once.first, first_marked m mark, if_neg mark]
    obtain _ | later := later
    · at_simp [KL.Paths.Once.resolve, KL.Paths.Once.under, filesAt, checkCopy, one, if_pos mark, kept]
      refine Option.bind_congr fun r e => ?_
      at_simp [KL.File.with_kept (part := part) (label := part.label) e, named, ite_bind]
    at_simp [KL.Paths.Once.resolve, KL.Paths.Once.under, filesAt, checkCopy, one, two, if_pos mark, kept]
    by_cases mark : later.head? = some 1
    swap; · at_simp [if_neg mark, Option.bind_fun_none]
    at_simp [if_pos mark]
    refine Option.bind_congr fun _ _ => Option.bind_congr fun r e => ?_
    at_simp [KL.File.with_kept (part := part) (configuration := K.configuration) (label := link.label) (rounds := K.link) (more := []) e, named, ite_bind]
end

end Proofs.Compiler
