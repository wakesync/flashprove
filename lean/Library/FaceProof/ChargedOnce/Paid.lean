-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ChargedOnce/Paid.lean: the priced queries of a check, refused or accepted, lie in the model's sample or in parts that depend on the files of each kind alone, and each part stays within its charge.
-/
import FaceProof.ChargedOnce.Rest
import FaceProof.ChargedOnce.Game

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {h : Hash} {H : Log}

section part
variable {Name Secret : Type} [DecidableEq Name] {part : Committed Name Secret} {string : List Bytes}

/-- The queries for the point under a commitment. -/
def Committed.pointAsks (part : Committed Name Secret) (h : Hash) (H : Log) (c : Commitment) : List Bytes :=
  asks h (part.point (((pre (digAt ((pre (digOfDigest c) H).getD []) part.rootAt) H).getD []).take 32))

/-- The queries of the proof in a weights file. -/
def Committed.proofAsks (part : Committed Name Secret) (h : Hash) (string : List Bytes) (file : Bytes) : List Bytes :=
  Reading.asked h ((part.rounds string (file.take 2)).start part.label
    (part.configuration ++ part.fileHashes.evaluate h ++ file.take 2 ++ (file.drop 2).take 32 ++ (file.drop 34).take 32)
    [(part.anchor.1, part.anchor.2, (file.drop (98 + part.indexLength)).take 32), (part.sealName, part.sealShape, (file.drop 2).take 32)]) (file.drop (66 + part.indexLength))

/-- What a batch takes over from a head and a file of names. -/
def Committed.linkOf (part : Committed Name Secret) (h : Hash) (c : Commitment) (names head : Bytes) : Link Name :=
  (Check.at h (part.second c names (head, (head.drop 34).take 32, head.drop 66))).getD ⟨[], [], [], []⟩

theorem cut_at {a b : Bytes} {n : ℕ} (l : a.length = n) : (a ++ b).take n = a ∧ (a ++ b).drop n = b := ⟨List.take_left' l, List.drop_left' l⟩

/-- **A weights file**: a weight that vanishes on silent queries, and on sample and proof where these are read and within their charges, vanishes on the check. -/
theorem first_paid (Z : Family Name) (good : Good Z.X H) (bad : ¬ Z.Clean (short (fn h)) H) {sampleError B : ℝ≥0∞} {Sep errors claim} (regular : part.Regular Z.bound errors) (small : sampleError ≤ Z.bound)
    (start : ∀ st d L, Z.start (short (fn h)) ((firstInput part.label st, d) :: L) = part.spotOf string errors claim ((firstInput part.label st, d) :: L) (firstInput part.label st))
    (places : ∀ st, digAt (firstInput part.label st) (part.at + 2) ∈ Z.X (firstInput part.label st) ∧ digAt (firstInput part.label st) (part.at + 34) ∈ Z.X (firstInput part.label st))
    (point : ∀ st d L, Z.start (short (fn h)) ((firstInput part.sampleLabel st, d) :: L) =
      part.pointSpot Sep sampleError ((firstInput part.sampleLabel st, d) :: L) (firstInput part.sampleLabel st))
    (place : ∀ st, digAt (firstInput part.sampleLabel st) part.pointAt ∈ Z.X (firstInput part.sampleLabel st)) (most : ∀ o, (errors o).sum ≤ B)
    {W : Bytes → ℝ≥0∞} (quiet : ∀ qs, Silent qs → (qs.map W).sum = 0) {c file kept}
    (one : kept = none → ((part.pointAsks h H c).map (Z.weight (short (fn h)) H)).sum ≤ sampleError → ((part.pointAsks h H c).map W).sum ≤ 0)
    (two : kept = none → ((part.proofAsks h string file).map (Z.weight (short (fn h)) H)).sum ≤ B → ((part.proofAsks h string file).map W).sum ≤ 0) :
    Check.Costs h H W (part.first string c file kept) 0 := by
  refine Check.costs_whole (Reading.costs_read fun options _ lo e1 => Reading.costs_read fun anchor _ la e2 => Reading.costs_read fun copies _ lc e3 =>
    Reading.costs_read fun index rest li e4 => Reading.costs_silent quiet (silent_commitment _) fun l7 => Reading.costs_guard fun ec =>
      Reading.costs_silent quiet (silent_fileHashes part) fun _ => ?_)
  refine Reading.costs_last ?_ fun _ _ _ => Reading.costs_pure
  cases kept with
  | some d =>
    simp only [reduceCtorEq, if_false]
    exact Reading.costs_silent quiet (silent_keep _) fun _ => Reading.costs_guard fun _ _ => show (([] : List Bytes).map _).sum ≤ 0 from le_rfl
  | none =>
  simp only [if_true]
  subst e4 e3 e2
  have lf : (part.fileHashes.evaluate h).length = 32 * part.publicFiles.length := fileHashes_length part
  refine (Reading.costs_bind (B := 0) (B' := 0) ?_ fun tree _ l0 r0 => ?_).mono (add_zero _).le
  · unfold Committed.unseal
    refine (Reading.costs_bind (B := 0) (B' := 0) (fun _ => le_rfl) fun a mid _ d => ?_).mono (by simp)
    refine (Reading.costs_bind (B := 0) (B' := 0) (opening_costs good quiet (seal_regular part) _ _ _) fun found _ l1 d => ?_).mono (by simp)
    obtain ⟨salt, content, -, lc, -, rfl, ea, eq⟩ := does_openSeal.1 d
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    refine (Reading.costs_lift (B := 0) (B' := 0) (fun lg => ?_) fun _ => ?_).mono (add_zero _).le
    swap
    · exact Reading.costs_guard fun _ _ => show (([] : List Bytes).map _).sum ≤ 0 from le_rfl
    have e : part.pointAsks h H c = asks h (part.point (content.take 32)) := by
      rw [asks_commitment, logged_append] at l7
      rw [eq] at l1
      obtain ⟨t, et⟩ := sealInput_eq part salt content
      have ya : digAt (part.input h anchor) part.rootAt = Dig.ofBytes anchor := by
        rw [Committed.input, ← List.append_nil anchor, tagged_digAt 7 _ _ _ (by simp [Committed.rootAt, lf]) la, List.append_nil]
      rw [Committed.pointAsks, ← ec.2, digOf_commitment, good.pre (l7.2 _ List.mem_cons_self), Option.getD_some, ya, ea, Dig.ofBytes_bytes,
        good.pre (l1 _ List.mem_cons_self), Option.getD_some, et, List.take_append_of_le_length (by omega)]
    rw [e] at one
    exact one rfl (point_costs Z good bad regular.1 small point place (by rw [List.length_take]; omega) lg)
  obtain ⟨salt, answer, tail, lsalt, ltree, lans, er, rfl, ea, eq⟩ := does_unseal.1 r0
  rw [eq] at l0
  have opened := openAt_seal good (logged_cons.1 l0).1 ltree (by rw [List.length_append, point_length, lans])
  rw [← Dig.ofBytes_bytes (fn h (part.sealInput _ _)), ← ea] at opened
  clear ea eq r0
  refine Reading.costs_last (fun lg => ?_) fun _ _ _ => Reading.costs_hush (HushR.guard' _) quiet
  rw [Committed.proofAsks, show 98 + part.indexLength = 66 + part.indexLength + 32 by omega, ← List.drop_drop, show 66 + part.indexLength = 34 + (32 + part.indexLength) by omega,
    ← List.drop_drop, ← List.drop_drop, show List.drop 34 file = List.drop 32 (List.drop 2 file) by rw [List.drop_drop], e1, (cut_at lo).1, (cut_at lo).2, (cut_at la).1, (cut_at la).2, (cut_at lc).1, (cut_at lc).2, (cut_at li).2,
    show (List.drop 32 _).take 32 = tree by rw [er, (cut_at lsalt).2, List.append_assoc, (cut_at ltree).1]] at two
  refine two rfl (le_trans ?_ (most options))
  generalize part.fileHashes.evaluate h = fh at lf lg
  set st := part.configuration ++ fh ++ options ++ anchor ++ copies with hst
  have xo : ((firstInput part.label st).drop part.at).take 2 = options := by
    rw [show st = (part.configuration ++ fh) ++ (options ++ (anchor ++ copies)) by simp [hst]]
    exact first_take _ _ _ _ (by simp [Committed.at, lf]) lo
  have xa : digAt (firstInput part.label st) (part.at + 2) = Dig.ofBytes anchor := by
    rw [show st = (part.configuration ++ fh ++ options) ++ (anchor ++ copies) by simp [hst]]
    exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo]; omega) la
  have xc : digAt (firstInput part.label st) (part.at + 34) = Dig.ofBytes copies := by
    rw [show st = (part.configuration ++ fh ++ options ++ anchor) ++ (copies ++ []) by simp [hst]]
    exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo, la]; omega) lc
  obtain ⟨okA, okC, reg, -⟩ := regular
  refine Z.start_costs good bad [] (claim := claim (part.openAt H (Dig.ofBytes anchor)) (part.copyAt H (Dig.ofBytes copies)))
    (by simpa [seal_regular] using okA) (reg _ _) (fun d L s => ?_) lg
  have m := seen_place (List.mem_cons_self (a := (firstInput part.label st, d)) (l := L)) (extra_mem (places st).1)
  rw [start, Committed.spotOf, ← openAt_stable good s m okA, ← oracleAt_stable good s m (seal_regular part),
    ← copyAt_stable good s (seen_place List.mem_cons_self (extra_mem (places st).2)) okC, xo, xa, xc, opened]
  rfl

/-- An accepted check, at a kept digest or not, hands on what head and names give. -/
theorem check_form (Z : Family Name) (good : Good Z.X H) {c file names kept found qs} (run : Check.Does h (part.check string c file names kept) found qs) (logged : Logged h H qs) :
    found = part.linkOf h c names (file.take (66 + part.indexLength)) ∧ LinkForm Z h H part (fun _ _ _ => True) c found := by
  rw [check_split, Check.does_bind] at run
  obtain ⟨r, q1, q2, r1, r2, rfl⟩ := run
  unfold Committed.first at r1
  rw [Reading.does_whole, Reading.read_bind] at r1
  obtain ⟨options, _, lo, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨anchor, _, la, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨copies, _, lc, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨index, rest, li, rfl, r1⟩ := r1
  rw [Reading.lift_bind] at r1
  obtain ⟨_, r1, rfl⟩ := r1
  rw [Reading.guard_bind, Reading.lift_bind] at r1
  obtain ⟨⟨-, ec⟩, _, r1, rfl⟩ := r1
  simp only [] at r1
  rw [Reading.does_bind] at r1
  obtain ⟨_, _, q3, _, -, r3, rfl⟩ := r1
  obtain ⟨rfl, -, -⟩ := Reading.does_pure.1 r3
  simp only [asks_commitment, logged_append] at logged
  have l66 : (options ++ anchor ++ copies).length = 66 := by simp [lo, la, lc]
  obtain ⟨-, hd, nm, rt, -, -, e1, e2, e3, e4, -⟩ := second_named (part := part) good l66 r2 logged.2
  refine ⟨?_, hd, nm, rt, _, e1, e2, e3, e4, ec ▸ digOf_commitment part h anchor ▸ logged.1.1.2 _ List.mem_cons_self, use_tagged (by omega) _, fun _ => trivial⟩
  rw [show options ++ (anchor ++ (copies ++ (index ++ rest))) = (options ++ anchor ++ copies ++ index) ++ rest by simp, (cut_at (by simp [lo, la, lc, li]; omega)).1, Committed.linkOf,
    (cut_at l66).2, show ((options ++ anchor ++ copies ++ index).drop 34).take 32 = copies by rw [List.append_assoc, (cut_at (by simp [lo, la])).2, (cut_at lc).1],
    show Check.at h _ = some found from r2.1, Option.getD_some]

theorem resolve_gives {link : LinkProof Name} {c setup kept linkFile keptLink f k qs} (run : Check.Does h (part.resolve link string c setup kept linkFile keptLink) (f, k) qs) :
    f = linkFile.getD setup ∧ (k = none → kept = none ∧ f = setup) := by
  unfold Committed.resolve at run
  rw [Check.does_bind] at run
  obtain ⟨_, _, _, -, run, -⟩ := run
  cases linkFile with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Check.does_pure.1 run).1
    exact ⟨rfl, fun e => ⟨e, rfl⟩⟩
  | some file =>
    simp only [Check.does_bind, Check.does_pure, Prod.mk.injEq] at run
    obtain ⟨_, _, _, -, ⟨_, _, _, -, ⟨_, _, _, -, ⟨_, _, _, -, ⟨⟨rfl, rfl⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := run
    exact ⟨rfl, nofun⟩

theorem resolve_paid {link : LinkProof Name} {W : Bytes → ℝ≥0∞} (quiet : ∀ qs, Silent qs → (qs.map W).sum = 0) {c setup kept linkFile keptLink}
    (own : Check.Costs h H W (part.first string c setup kept) 0) (later : ∀ file ∈ linkFile, Check.Costs h H W ((part.via link).first string c file keptLink) 0) :
    Check.Costs h H W (part.resolve link string c setup kept linkFile keptLink) 0 := by
  unfold Committed.resolve
  refine guard_costs ?_
  cases linkFile with
  | none => exact fun _ => le_rfl
  | some file => exact guard_costs (Check.costs_last own fun _ _ => Check.costs_last (later file rfl) fun _ _ => Check.costs_silent quiet (silent_keep _) fun _ => le_rfl)

theorem check_paid {W : Bytes → ℝ≥0∞} (quiet : ∀ qs, Silent qs → (qs.map W).sum = 0) {c file names kept} (own : kept = none → Check.Costs h H W (part.first string c file none) 0) :
    Check.Costs h H W (part.check string c file names kept) 0 := by
  cases kept with
  | some d => exact kept_costs quiet _ _ _ _ _
  | none => exact Check.costs_last (own rfl) fun r _ => second_costs quiet c names r
end part

/-- The weight of what is not yet paid. -/
def unpaid {Kind File : Type} (W : Bytes → ℝ≥0∞) (base : List Bytes) (B : ℝ≥0∞) (charge : Kind → ℝ≥0∞) (key : Kind → Option File) (part : Kind → List Bytes) (y : Bytes) : ℝ≥0∞ :=
  if PaidBy W base B charge key part [y] then 0 else W y

theorem paidBy_iff {Kind File : Type} {W base B charge} {key : Kind → Option File} {part qs} :
    PaidBy W base B charge key part qs ↔ (qs.map (unpaid W base B charge key part)).sum ≤ 0 := by
  simp only [nonpos_iff_eq_zero, List.sum_eq_zero_iff, List.forall_mem_map, unpaid, PaidBy, List.forall_mem_singleton, ite_eq_left_iff]
  exact forall₂_congr fun y _ => ⟨fun a b => (b a).elim, fun a => by_contra fun b => b (.inl (a b))⟩

variable {Mode Weights Safeguard Verdict : Type} {modes : Modes Mode Weights Safeguard Verdict}

/-- The files resolved at kept digests, then the batch. -/
def Modes.keptBatch (modes : Modes Mode Weights Safeguard Verdict) (mode : Mode) (c : Commitment) (files : ProofFiles) (links : LinkFiles) (kept keptLinks : KeptDigests) :
    Check (Bytes × (modes.batch mode).Outcome) :=
  (modes.at mode).resolve (modes.linked mode).links (c, files.safeguardCommitment) files links kept keptLinks >>= fun r => (modes.at mode).checkBatch (c, files.safeguardCommitment) r.1 r.2

/-- The priced queries by kind. -/
def Modes.part (modes : Modes Mode Weights Safeguard Verdict) (h : Hash) (H : Log) (c : Commitment) (mode : Mode) (files : ProofFiles) (links : LinkFiles) : FileKind → List Bytes
  | .offline => modes.model.proofAsks h (stringAt (short (fn h)) modes.randomString) files.weights
  | .link => (modes.model.via modes.modelLink).proofAsks h (stringAt (short (fn h)) modes.randomString) (links.1.getD [])
  | .sample => modes.safeguard.elim [] (·.pointAsks h H files.safeguardCommitment)
  | .safeguardOffline => modes.safeguard.elim [] (·.proofAsks h (stringAt (short (fn h)) modes.randomString) files.safeguardWeights)
  | .safeguardLink => modes.safeguard.elim [] fun part => (part.via modes.safeguardLink).proofAsks h (stringAt (short (fn h)) modes.randomString) (links.2.getD [])
  | .online => Check.asked h ((modes.at mode).batchRest (stringAt (short (fn h)) modes.randomString) files.batch
      (modes.model.linkOf h c files.names ((links.1.getD files.weights).take (66 + modes.model.indexLength)))
      (modes.safeguard.elim ⟨List.replicate 96 0, [], [], []⟩ fun part =>
        part.linkOf h files.safeguardCommitment files.safeguardNames ((links.2.getD files.safeguardWeights).take (66 + part.indexLength))))

private theorem digestBytes_inj {a b : Digest} (e : digestBytes a = digestBytes b) : a = b := digOfDigest_injective (by
  rw [digestBytes_eq, digestBytes_eq] at e
  rw [← Dig.ofBytes_bytes (digOfDigest a), e, Dig.ofBytes_bytes])

/-- **Equal files have equal parts.** -/
theorem Modes.part_same {c mode mode' files files' links links' kept kept' keptLinks keptLinks'} (kind : FileKind) (some : (modes.file mode files links kept keptLinks kind).isSome)
    (same : modes.file mode files links kept keptLinks kind = modes.file mode' files' links' kept' keptLinks' kind) :
    modes.part h H c mode files links kind = modes.part h H c mode' files' links' kind := by
  have one {p p' : Prop} [Decidable p] [Decidable p'] {a a' : Option Bytes} (s : (if p then a.map fun x => ((none : Option Mode), [x]) else none).isSome)
      (e : (if p then a.map fun x => ((none : Option Mode), [x]) else none) = if p' then a'.map fun x => (none, [x]) else none) : a = a' := by
    by_cases q : p <;> by_cases q' : p' <;> cases a <;> cases a' <;> simp_all
  cases kind
  · exact congrArg (modes.model.proofAsks h _) (Option.some.inj (one (a := .some _) (a' := .some _) some same))
  · exact congrArg (fun l : Option Bytes => (modes.model.via modes.modelLink).proofAsks h _ (l.getD [])) (one some same)
  · exact congrArg (fun d => modes.safeguard.elim [] (·.pointAsks h H d)) (digestBytes_inj (Option.some.inj (one (a := .some _) (a' := .some _) some same)))
  · exact congrArg (fun f => modes.safeguard.elim [] (·.proofAsks h _ f)) (Option.some.inj (one (a := .some _) (a' := .some _) some same))
  · exact congrArg (fun l : Option Bytes => modes.safeguard.elim [] fun part => (part.via modes.safeguardLink).proofAsks h _ (l.getD [])) (one some same)
  · obtain ⟨m, e⟩ := Prod.mk.inj (Option.some.inj same)
    obtain rfl := Option.some.inj m
    obtain ⟨a, e⟩ := List.cons.inj e
    obtain ⟨b, e⟩ := List.cons.inj e
    obtain ⟨d, e⟩ := List.cons.inj e
    have g : ∀ o : Option (Committed modes.Name Safeguard), (o.toList.flatMap fun part => [digestBytes files.safeguardCommitment, files.safeguardNames, (links.2.getD files.safeguardWeights).take (66 + part.indexLength)]) =
        (o.toList.flatMap fun part => [digestBytes files'.safeguardCommitment, files'.safeguardNames, (links'.2.getD files'.safeguardWeights).take (66 + part.indexLength)]) →
        (o.elim ⟨List.replicate 96 0, [], [], []⟩ fun part => part.linkOf h files.safeguardCommitment files.safeguardNames ((links.2.getD files.safeguardWeights).take (66 + part.indexLength))) =
        o.elim ⟨List.replicate 96 0, [], [], []⟩ fun part => part.linkOf h files'.safeguardCommitment files'.safeguardNames ((links'.2.getD files'.safeguardWeights).take (66 + part.indexLength)) := by
      rintro (_ | part) e
      · exact (Option.elim_none ..).trans (Option.elim_none ..).symm
      · rw [Option.toList_some, List.flatMap_singleton, List.flatMap_singleton] at e
        obtain ⟨x, e⟩ := List.cons.inj e
        obtain ⟨y, e⟩ := List.cons.inj e
        rw [Option.elim_some, Option.elim_some, digestBytes_inj x, y, (List.cons.inj e).1]
    rw [Modes.part, Modes.part, a, b, d, g _ e]

namespace Modes.RoundByRound.Regular
variable {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard} {goal : ∀ mode, (modes.at mode).Goal} {round string : ℝ≥0∞} {charge : FileKind → ℝ≥0∞} {fields : ℕ}
  {S : modes.RoundByRound extract extract' goal round string charge} (K : S.Regular fields) (good : Game.Good K.places H) (bad : ¬ K.family.Clean (short (fn h)) H)
  (c : Commitment) (mode : Mode) (files : ProofFiles) (links : LinkFiles) {File : Type} {key : FileKind → Option File}

variable (key) in
/-- The weight of what the files with these keys leave unpaid. -/
abbrev left (h : Hash) (H : Log) : Bytes → ℝ≥0∞ :=
  unpaid (K.family.weight (short (fn h)) H) (modes.model.pointAsks h H c) (charge .sample) charge key (modes.part h H c mode files links)

theorem left_quiet (qs : List Bytes) (s : Silent qs) : (qs.map (K.left c mode files links key h H)).sum = 0 :=
  nonpos_iff_eq_zero.1 (paidBy_iff.1 fun y m => .inl (by simpa using K.family.weight_silent _ H (qs := [y]) (silent_cons.2 ⟨s y m, silent_nil⟩)))

theorem left_part (kind : FileKind) (some : (key kind).isSome) {qs} (e : modes.part h H c mode files links kind = qs)
    (cost : (qs.map (K.family.weight (short (fn h)) H)).sum ≤ charge kind) : (qs.map (K.left c mode files links key h H)).sum ≤ 0 :=
  paidBy_iff.1 fun _ m => .inr (.inr ⟨kind, some, e ▸ m, e ▸ cost⟩)

include good bad

/-- The four weights files, each alone. -/
theorem offline_paid {kept} (some : kept = none → (key .offline).isSome) :
    Check.Costs h H (K.left c mode files links key h H) (modes.model.first (stringAt (short (fn h)) modes.randomString) c files.weights kept) 0 :=
  have s := K.sided (h := h) mode
  first_paid K.family good bad s.regular s.small s.start (s.places false) s.point s.place (fun o => (S.sums o).1) (K.left_quiet c mode files links)
    (fun _ cost => paidBy_iff.1 fun _ m => .inr (.inl ⟨m, cost⟩)) fun e => K.left_part c mode files links .offline (some e) rfl

theorem link_paid {kept} {file} (m : file ∈ links.1) (some : kept = none → (key .link).isSome) :
    Check.Costs h H (K.left c mode files links key h H) ((modes.model.via modes.modelLink).first (stringAt (short (fn h)) modes.randomString) c file kept) 0 :=
  have s := K.sided (h := h) mode
  first_paid (part := modes.model.via modes.modelLink) K.family good bad s.regular' s.small s.later (s.places true) s.point s.place (fun o => (S.sums o).2.1) (K.left_quiet c mode files links)
    (fun _ cost => paidBy_iff.1 fun _ m => .inr (.inl ⟨m, cost⟩)) fun e => K.left_part c mode files links .link (some e) (by rw [Modes.part, Option.mem_def.1 m]; rfl)

theorem offline_paid' {part} (es : part ∈ modes.safeguard) {kept} (some : kept = none → (key .sample).isSome ∧ (key .safeguardOffline).isSome) :
    Check.Costs h H (K.left c mode files links key h H) (part.first (stringAt (short (fn h)) modes.randomString) files.safeguardCommitment files.safeguardWeights kept) 0 :=
  have s := K.sided' (h := h) mode es
  first_paid K.family good bad s.regular s.small s.start (s.places false) s.point s.place (fun o => (S.sums o).2.2.1) (K.left_quiet c mode files links)
    (fun e => K.left_part c mode files links .sample (some e).1 (by rw [Modes.part, Option.mem_def.1 es]; rfl))
    fun e => K.left_part c mode files links .safeguardOffline (some e).2 (by rw [Modes.part, Option.mem_def.1 es]; rfl)

theorem link_paid' {part} (es : part ∈ modes.safeguard) {kept} {file} (m : file ∈ links.2) (some : kept = none → (key .sample).isSome ∧ (key .safeguardLink).isSome) :
    Check.Costs h H (K.left c mode files links key h H) ((part.via modes.safeguardLink).first (stringAt (short (fn h)) modes.randomString) files.safeguardCommitment file kept) 0 :=
  have s := K.sided' (h := h) mode es
  first_paid (part := part.via modes.safeguardLink) K.family good bad s.regular' s.small s.later (s.places true) s.point s.place (fun o => (S.sums o).2.2.2.1) (K.left_quiet c mode files links)
    (fun e => K.left_part c mode files links .sample (some e).1 (by rw [Modes.part, Option.mem_def.1 es]; rfl))
    fun e => K.left_part c mode files links .safeguardLink (some e).2 (by rw [Modes.part, Option.mem_def.1 es, Option.mem_def.1 m]; rfl)

/-- The check of the batch on the files in use. -/
theorem batch_paid (a₀ : (modes.batch mode).Outcome) (online : (key .online).isSome) {f g : Bytes} {kept : KeptDigests} (ef : f = links.1.getD files.weights)
    (eg : modes.safeguard.isSome → g = links.2.getD files.safeguardWeights) (one : kept.1 = none → f = files.weights ∧ (key .offline).isSome)
    (two : modes.safeguard.isSome → kept.2 = none → g = files.safeguardWeights ∧ (key .sample).isSome ∧ (key .safeguardOffline).isSome) :
    Check.Costs h H (K.left c mode files links key h H) ((modes.at mode).checkBatch (c, files.safeguardCommitment) { files with weights := f, safeguardWeights := g } kept) 0 := by
  have quiet := K.left_quiet (h := h) (H := H) (key := key) c mode files links
  unfold Protocol.checkBatch
  refine Check.costs_silent quiet (Protocol.RoundByRound.Regular.silent_string (protocol := modes.at mode)) ?_
  simp only []
  rw [K.string_eq]
  refine (Check.costs_bind (B := 0) (B' := 0 + 0) (check_paid quiet fun e => (one e).1 ▸ K.offline_paid good bad c mode files links fun _ => (one e).2)
    fun model l1 r1 => Check.costs_bind ?_ fun guard l2 r2 lg => ?_).mono (by simp)
  · cases es : modes.safeguard with
    | none => exact fun _ => le_rfl
    | some part => exact check_paid quiet fun e => (two (by simp [es]) e).1 ▸ K.offline_paid' good bad c mode files links es fun _ => (two (by simp [es]) e).2
  obtain ⟨e1, k1⟩ := check_form K.family good r1 l1
  have k2 : guard = (modes.safeguard.elim ⟨List.replicate 96 0, [], [], []⟩ fun part =>
      part.linkOf h files.safeguardCommitment files.safeguardNames ((links.2.getD files.safeguardWeights).take (66 + part.indexLength))) ∧
      ∀ part ∈ modes.safeguard, LinkForm K.family h H part (fun _ _ _ => True) files.safeguardCommitment guard := by
    cases es : modes.safeguard with
    | none => rw [es] at r2; exact ⟨(Check.does_pure.1 r2).1, nofun⟩
    | some part =>
      rw [es] at r2 l2
      obtain ⟨e2, k2⟩ := check_form K.family good r2 l2
      exact ⟨by rw [e2, eg (by simp [es])]; rfl, fun _ q => Option.some.inj q ▸ k2⟩
  exact K.left_part c mode files links .online online (by rw [Modes.part, ← ef, ← e1, ← k2.1]; rfl)
    (K.rest_costs good mode bad a₀ k1 k2.2 (fun es => by rw [k2.1, es]; rfl) files.batch lg)

/-- **A check with links, at any kept digests, is paid by its files.** -/
theorem kept_paid (a₀ : (modes.batch mode).Outcome) (kept keptLinks : KeptDigests) (logged : Logged h H (asks h (modes.keptBatch mode c files links kept keptLinks).run)) :
    PaidBy (K.family.weight (short (fn h)) H) (modes.model.pointAsks h H c) (charge .sample) charge (modes.file mode files links kept keptLinks) (modes.part h H c mode files links)
      (asks h (modes.keptBatch mode c files links kept keptLinks).run) := by
  refine paidBy_iff.2 ((?_ : Check.Costs h H (K.left c mode files links (modes.file mode files links kept keptLinks) h H) (modes.keptBatch mode c files links kept keptLinks) 0) logged)
  have quiet := K.left_quiet (h := h) (H := H) (key := modes.file mode files links kept keptLinks) c mode files links
  unfold Modes.keptBatch Protocol.resolve
  simp only [bind_assoc, pure_bind]
  refine Check.costs_silent quiet (Protocol.RoundByRound.Regular.silent_string (protocol := modes.at mode)) ?_
  rw [K.string_eq]
  refine Check.costs_last (resolve_paid quiet (K.offline_paid good bad c mode files links fun e => by simp [Modes.file, e])
    fun file m => K.link_paid good bad c mode files links m fun e => by simp [Modes.file, e, Option.mem_def.1 m]) fun ⟨f, k⟩ ra => Check.costs_last ?_ fun ⟨g, k'⟩ rb => ?_
  · cases es : modes.safeguard with
    | none => exact fun _ => le_rfl
    | some part =>
      exact resolve_paid quiet (K.offline_paid' good bad c mode files links es fun e => by simp [Modes.file, e, es])
        fun file m => K.link_paid' good bad c mode files links es m fun e => by simp [Modes.file, e, es, Option.mem_def.1 m]
  have a := resolve_gives ra
  have b : modes.safeguard.isSome → g = links.2.getD files.safeguardWeights ∧ (k' = none → kept.2 = none ∧ g = files.safeguardWeights) := fun s => by
    obtain ⟨part, es⟩ := Option.isSome_iff_exists.1 s
    rw [es] at rb
    exact resolve_gives rb
  exact K.batch_paid good bad c mode files links a₀ rfl (kept := (k, k')) a.1 (fun s => (b s).1) (fun e => ⟨(a.2 e).2, by simp [Modes.file, (a.2 e).1]⟩)
    fun s e => ⟨((b s).2 e).2, by simp [Modes.file, ((b s).2 e).1, s]⟩

/-- **So is the check that takes no link.** -/
theorem plain_paid (a₀ : (modes.batch mode).Outcome) (kept keptLinks : KeptDigests) (logged : Logged h H (asks h ((modes.at mode).checkBatch (c, files.safeguardCommitment) files kept).run)) :
    PaidBy (K.family.weight (short (fn h)) H) (modes.model.pointAsks h H c) (charge .sample) charge (modes.file mode files (none, none) kept keptLinks) (modes.part h H c mode files (none, none))
      (asks h ((modes.at mode).checkBatch (c, files.safeguardCommitment) files kept).run) :=
  paidBy_iff.2 (K.batch_paid good bad c mode files (none, none) a₀ rfl rfl (fun _ => rfl) (fun e => ⟨rfl, by simp [Modes.file, e]⟩) (fun s e => ⟨rfl, by simp [Modes.file, e, s]⟩) logged)

end Modes.RoundByRound.Regular
end FlashProve.Compiler
