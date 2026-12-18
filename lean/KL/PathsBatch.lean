-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsBatch.lean: the checks of a batch, a client and a bit check under a key that holds the root of a public word, and the rewriting of a batch's file between them and the checks that hold the word. -/
import KL.PathsRun
import FaceProof.LinkQueries
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference HashCore.Game Counted
variable {W S V β : Type} (P : Protocol W S V)

/-- The string, and what the batch takes over from both commitments. -/
def front (cs : Commitment × Commitment) (files : ProofFiles) (kept : KeptDigests) : Check (List Bytes × Link P.Name × Link P.Name) := do
  let string ← drawString P.randomString
  let model ← P.model.check string cs.1 files.weights files.names kept.1
  let safeguard ← (match P.safeguard with
    | some part => part.check string cs.2 files.safeguardWeights files.safeguardNames kept.2
    | none => pure { statement := List.replicate 96 0, roots := [], data := ([], []) })
  pure (string, model, safeguard)
def opened (model safeguard : Link P.Name) (options slotsRoot free : Bytes) : DeterministicOracleAlgorithm Transcript := do
  chain (littleEndian 32 0) P.label (P.configuration ++ (← P.model.fileHashes) ++ model.statement ++ options ++ slotsRoot ++ free ++ safeguard.statement)
abbrev Going (β : Type) : Type := List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Transcript → List (P.Name × TreeShape × Bytes) → Reading β
/-- Protocol.checkBatch with any reading of the proof. It also gives the file's first bytes. -/
def batchBy (go : Going P β) (cs : Commitment × Commitment) (files : ProofFiles) (kept : KeptDigests) : Check (Bytes × Bytes × β) := do
  let (string, model, safeguard) ← front P cs files kept
  Reading.whole files.batch do
    let options ← read 2
    let slotsRoot ← read 32
    let free ← read 32
    let first ← opened P model safeguard options slotsRoot free
    pure (options ++ slotsRoot ++ free, slotsRoot, ← go string options model.data safeguard.data first (model.roots ++ safeguard.roots))
/-- The client's own part of Protocol.checkClient. -/
def asClient (textOnly : Bool) (prompt output : List Token) (client : Bytes) (found : Bytes × P.Outcome) : Check Unit :=
  Reading.whole client do
    let form ← read 1
    let slot ← read 4
    let otherSeals ← read 64
    let salt ← read 40
    let masks ← read (P.maskLength found.2)
    let (replySeal, replyMask) ← (if form = [0] then do
        let salt ← read 40
        let mask ← read 20
        pure (← Compiler.hash (tagged 23 (salt ++ mask)), some mask)
      else do
        guard (textOnly ∧ form = [1])
        pure (← read 32, none))
    let head := P.prompts.head prompt
    let text := P.prompts.text prompt
    let requestSeal ← Compiler.hash (tagged 6 (salt ++ masks ++ head ++ replySeal ++ wordBytes text ++ wordBytes output))
    checkPaths P.slots found.1 [(number slot, ← Compiler.hash (tagged 22 (requestSeal ++ otherSeals)))]
    guard (P.holds textOnly found.2 (number slot) masks replyMask prompt output)
/-- The bit check's own part of Protocol.bitCheck. -/
def asBitsRead (evidence : List Bytes) (found : Bytes × P.Outcome) : Check (List (ℕ × V)) := do
  let verdicts ← evidence.mapM fun file => Reading.whole file do
    let slot ← read 4
    let otherSeals ← read 64
    let salt ← read 32
    let masks ← read P.verdictMaskLength
    let verdictSeal ← Compiler.hash (tagged 24 (salt ++ masks))
    checkPaths P.slots found.1 [(number slot, ← Compiler.hash (tagged 22 (otherSeals ++ verdictSeal)))]
    match P.verdict found.2 (number slot) masks with
    | some verdict => pure (number slot, verdict)
    | none => failure
  guard ((verdicts.map (·.1)).Perm (List.range P.slots))
  pure verdicts
theorem client_eq (textOnly c prompt output files kept) : P.checkClient textOnly c prompt output files kept = P.checkBatch (c, files.safeguardCommitment) files kept >>= asClient P textOnly prompt output files.client := rfl
theorem bitCheck_eq (cs files evidence kept) : P.bitCheck cs files evidence kept = P.checkBatch cs files kept >>= asBitsRead P evidence := rfl

/-- **What a verifier holds in the place of the word**: its name, tree and root, and rounds that query it. -/
structure Key where
  name : P.Name
  shape : TreeShape
  root : Bytes
  rounds : List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Rounds P.Name P.Outcome
variable {P}
namespace Key
variable (K : Key P) (cs : Commitment × Commitment) (files : ProofFiles) (kept : KeptDigests)
/-- **The check of a batch under the key.** -/
def batch : Check (Bytes × P.Outcome) := Prod.snd <$> batchBy P (fun s o d d' t roots => (K.rounds s o d d').run t (roots ++ [(K.name, K.shape, K.root)])) cs files kept
/-- The batch's file written anew, or as it was if it doesn't pass. -/
def rewrite (own : List ℕ → Reading (List Bytes × Bytes)) : DeterministicOracleAlgorithm Bytes := do
  pure ((← (batchBy P (fun s o d d' => recode K.name own (K.rounds s o d d')) cs files kept).run).elim files.batch fun r => r.1 ++ r.2.2.2)
def paste (word : ℕ → Bytes) (tree : Tree) := K.rewrite cs files kept (pasting word tree)
/-- At this string and word, the rounds are the protocol's. -/
structure Fits (string : List Bytes) (word : ℕ → Bytes) : Prop where
  same : ∀ o d d', inline K.name word (K.rounds string o d d') = P.rounds string o d d'
  calm : ∀ o d d', Calm K.name K.shape.leaves (K.rounds string o d d') true
  apart : P.model.copy.1 ≠ K.name ∧ ∀ part ∈ P.safeguard, part.copy.1 ≠ K.name
end Key

variable {h : Hash} {cs : Commitment × Commitment} {files : ProofFiles} {kept : KeptDigests}
theorem check_roots {N A} [DecidableEq N] {part : Committed N A} {s c w n k link} (e : Check.at h (part.check s c w n k) = some link) : ∀ x ∈ link.roots, x.1 = part.copy.1 := by
  rw [Committed.check, Check.at_bind] at e; obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [Reading.at_whole, finished, Reading.at_bind, Option.bind_eq_some_iff, Reading.at_pure, Option.some.injEq, Option.ite_none_right_eq_some] at e
  obtain ⟨_, ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩, -, rfl⟩ := e
  exact List.forall_mem_singleton.2 rfl
theorem front_at {q} (e : Check.at h (front P cs files kept) = some q) : q.1 = (drawString P.randomString).evaluate h ∧ ∀ x ∈ q.2.1.roots ++ q.2.2.roots, x.1 = P.model.copy.1 ∨ ∃ part ∈ P.safeguard, x.1 = part.copy.1 := by
  simp only [front, Check.at_bind, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Check.at_pure, Option.some.injEq] at e
  obtain ⟨a, x, b, y, rfl⟩ := e
  refine ⟨rfl, List.forall_mem_append.2 ⟨fun z m => .inl (check_roots x z m), fun z m => .inr ?_⟩⟩
  split at y; exacts [⟨_, ‹_›, check_roots y z m⟩, by cases y; cases m]
theorem by_does {go : Going P β} {r qs} (e : Check.Does h (batchBy P go cs files kept) r qs) : ∃ q o free rest, ∃ pre qs', Check.at h (front P cs files kept) = some q ∧ (o.length = 2 ∧ r.2.1.length = 32 ∧ free.length = 32) ∧
    r.1 = o ++ r.2.1 ++ free ∧ files.batch = r.1 ++ rest ∧ Reading.Does h (go q.1 o q.2.1.data q.2.2.data ((opened P q.2.1 q.2.2 o r.2.1 free).evaluate h) (q.2.1.roots ++ q.2.2.roots)) rest r.2.2 [] qs' ∧ qs = pre ++ qs' := by
  simp only [batchBy, Check.does_bind, Reading.does_whole, Reading.does_bind, Reading.does_read, Reading.does_liftM, Reading.does_pure] at e
  obtain ⟨q, _, _, a, ⟨o, _, _, _, ⟨x, k, rfl⟩, ⟨_, _, _, _, ⟨y, rfl, rfl⟩, ⟨free, _, _, _, ⟨z, rfl, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨_, _, qs', _, e, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := e
  exact ⟨q, o, free, _, _, qs', a.1, ⟨x, y, z⟩, rfl, by simp only [k, List.append_assoc], e, by simp only [List.nil_append, List.append_nil]; exact (List.append_assoc ..).symm⟩
theorem by_at {go : Going P β} {q o root free rest b} (a : Check.at h (front P cs files kept) = some q) (l : o.length = 2 ∧ root.length = 32 ∧ free.length = 32)
    (e : Reading.at h (go q.1 o q.2.1.data q.2.2.data ((opened P q.2.1 q.2.2 o root free).evaluate h) (q.2.1.roots ++ q.2.2.roots)) rest = some (b, [])) :
    Check.at h (batchBy P go cs { files with batch := o ++ root ++ free ++ rest } kept) = some (o ++ root ++ free, root, b) := by
  rw [batchBy, Check.at_bind, show front P cs { files with batch := o ++ root ++ free ++ rest } kept = front P cs files kept from rfl, a]
  simp only [Option.bind_some, Reading.at_whole, Reading.at_bind, List.append_assoc, Reading.at_read_append h l.1, Reading.at_read_append h l.2.1, Reading.at_read_append h l.2.2, Reading.at_liftM, e]; rfl
theorem at_map {α} (f : α → β) (x : Check α) : Check.at h (f <$> x) = (Check.at h x).map f := by rw [map_eq_pure_bind, Check.at_bind]; cases Check.at h x <;> rfl
theorem batch_eq : Check.at h (P.checkBatch cs files kept) = (Check.at h (batchBy P (fun s o d d' => (P.rounds s o d d').run) cs files kept)).map Prod.snd := by
  have fin {α β : Type} (f : α → β) (x : Option (α × Bytes)) : (finished x).map f = finished (x.map (Prod.map f id)) := by cases x <;> simp [finished]
  simp only [Protocol.checkBatch, batchBy, front, opened, Check.at_bind, Option.bind_assoc, Option.map_bind, Function.comp_def, Check.at_pure, Option.bind_some, Reading.at_whole, fin, Reading.at_bind, Rounds.start,
    Reading.at_liftM, evaluate_bind, Reading.at_pure, Option.map_some, Prod.map, id]
  rfl
theorem opened_empty (a b o r f) : ((opened P a b o r f).evaluate h).pending = [] := by simp only [opened, chain, evaluate_bind, evaluate_pure]
namespace Key
variable {K : Key P} {word : ℕ → Bytes} (fits : K.Fits ((drawString P.randomString).evaluate h) word) {r}
theorem rewritten {go : Going P P.Outcome} {own x} (yes : Check.at h (batchBy P go cs files kept) = some x) (e : ∀ q o t, Check.at h (front P cs files kept) = some q → t.pending = [] →
    Prod.fst <$> recode K.name own (K.rounds q.1 o q.2.1.data q.2.2.data) t (q.2.1.roots ++ q.2.2.roots) = go q.1 o q.2.1.data q.2.2.data t (q.2.1.roots ++ q.2.2.roots)) :
    ∃ out, Check.at h (batchBy P (fun s o d d' => recode K.name own (K.rounds s o d d')) cs files kept) = some (x.1, x.2.1, x.2.2, out) := by
  obtain ⟨q, o, free, rest, -, -, a, l, e₁, e₂, ⟨y, -⟩, -⟩ := by_does ⟨yes, rfl⟩
  replace y : Reading.at h _ _ = _ := y
  rw [← e q o _ a (opened_empty ..), at_fst] at y
  have k := by_at (go := fun s o d d' => recode K.name own (K.rounds s o d d')) a l y.choose_spec
  rw [← e₁, ← e₂] at k; exact ⟨_, k⟩
include fits
theorem others {q} (e : Check.at h (front P cs files kept) = some q) : ∀ x ∈ q.2.1.roots ++ q.2.2.roots, x.1 ≠ K.name := fun x m =>
  ((front_at e).2 x m).elim (· ▸ fits.apart.1) fun ⟨part, a, b⟩ => b ▸ fits.apart.2 part a
/-- **A batch that passes where the word is held passes, with symbols and paths, under the honest key.** -/
theorem paste_passes (fills : Fills K.shape word) (honest : K.root = (rootOf K.shape word).evaluate h) (yes : Check.at h (P.checkBatch cs files kept) = some r) :
    Check.at h (K.batch cs { files with batch := (K.paste cs files kept word ((treeOf K.shape word).evaluate h)).evaluate h } kept) = some r := by
  rw [batch_eq] at yes; obtain ⟨x, yes', rfl⟩ := Option.map_eq_some_iff.1 yes
  obtain ⟨out, k⟩ := rewritten (K := K) (own := pasting word ((treeOf K.shape word).evaluate h)) yes' fun q o t a _ => (held_eq ..).trans (by rw [show inline K.name word _ = _ from (front_at a).1 ▸ fits.same ..])
  obtain ⟨q, o, free, rest, _, _, a, l, e₁, -, d, -⟩ := by_does ⟨k, rfl⟩
  have y := Paths.paste_passes fills ((front_at a).1 ▸ fits.calm ..) (fun _ => opened_empty ..) (others fits a) d.1 []
  rw [List.append_nil, ← honest] at y
  rw [batch, at_map, paste, rewrite, evaluate_bind, show DeterministicOracleAlgorithm.evaluate h _ = _ from k]
  rw [evaluate_pure, Option.elim_some, e₁]
  exact congrArg (Option.map Prod.snd) (by_at (go := fun s o d d' t roots => (K.rounds s o d d').run t (roots ++ [(K.name, K.shape, K.root)])) a l y)
end Key

/-! ## Queries -/

/-- The part of Protocol.Sized that doesn't read the batch's rounds. -/
def Light (P : Protocol W S V) (n : ℕ) : Prop := ∃ a b d, Cheap P.model a ∧ Small 35 P.model.copy.2 ∧ (∀ part ∈ P.safeguard, Cheap part b ∧ Nat.clog 2 part.copies ≤ d ∧ Small 35 part.copy.2) ∧
  32 + P.randomString.length + a + b + d + Nat.clog 2 P.model.copies + Nat.clog 2 P.slots ≤ n
theorem few_by {n c} (light : Light P n) {go : Going P β} (few : ∀ s o d d' t roots, (∀ e ∈ roots, Small 35 e.2.1) → Few (go s o d d' t roots) c Any) (cs files kept) :
    Few (batchBy P go cs files kept) (n - (3 + Nat.clog 2 P.slots) + c) Any := by
  obtain ⟨a, b, d, model, small, guard, le⟩ := light
  refine step (a := 26 + P.randomString.length + a + b + d + Nat.clog 2 P.model.copies) (P := fun q => ∀ e ∈ q.2.1.roots ++ q.2.2.roots, Small 35 e.2.1) ?_ (fun ⟨_, _, _⟩ k => few_whole ?_) (by omega)
  · refine step (liftC (few_mapM (c := 1) fun _ _ => few_hash _)) (fun _ _ => step (few_check model _ _ _ _ _) (fun first h1 => ?_) (by omega)) (by omega)
    refine step (a := 13 + b + d) (P := fun link => ∀ e ∈ link.roots, Small 35 e.2.1) ?_ (fun _ h2 => done (List.forall_mem_append.2 ⟨fun e he => (h1 e he).symm ▸ small, h2⟩)) (by omega)
    split
    · rename_i part e; obtain ⟨cheap, depth, small'⟩ := guard part e
      exact mono (few_check cheap _ _ _ _ _) (fun link h e he => (h e he).symm ▸ small') (by omega)
    · exact done fun _ he => nomatch he
  · iterate 3 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
    refine step (a := 3) (P := Any) (liftR (step (few_files _ model.1) (fun _ _ => mono (few_chain ..) (fun _ _ => trivial) (by omega)) (by omega))) (fun _ _ => ?_) (by omega)
    exact step (few _ _ _ _ _ _ k) (fun _ _ => done trivial) (by omega)
theorem few_asClient (textOnly prompt output client found) : Few (asClient P textOnly prompt output client found) (3 + Nat.clog 2 P.slots) Any := by
  refine few_whole ?_
  iterate 5 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
  refine step (a := 1) (P := Any) ?_ (fun ⟨_, _⟩ _ => ?_) (by omega)
  · split
    · iterate 2 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
      exact step (liftR (few_hash _)) (fun _ _ => done trivial) (by omega)
    · exact step (guardR _) (fun _ _ => step (few_read _) (fun _ _ => done trivial) (Nat.zero_le _)) (Nat.zero_le _)
  · iterate 2 refine step (liftR (few_hash _)) (fun _ _ => ?_) (by omega)
    exact step (few_paths _ _ _) (fun _ _ => few_le (guardR _) (Nat.zero_le _)) (by rw [List.length_singleton]; omega)
end KL.Paths
