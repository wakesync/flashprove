-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsRecast.lean: a service under keys. It makes the seals at its start, hashes their tags with each batch, and adds the openings of the index to each batch's file. -/
import KL.Recast
import KL.PathsModes
import KL.SharedBatchBridge
noncomputable section
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
variable {Mode Tag W S V M R : Type} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes)
/-- A batch's file comes with the tag and the seal of its index. -/
abbrev sealedProofs (Mode Tag R : Type) : Interface := let I := proofsOnly Mode (List ProofFiles) R; { I with BatchFile := (Tag × Bytes) × I.BatchFile }
/-- One run of the indexers of all programs. -/
structure Indexing (Mode Tag : Type) where
  Made : Type
  run : DeterministicOracleAlgorithm Made
  «at» : Made → Mode → Indexed Tag
namespace Sealing
variable (N : Indexing Mode Tag)
/-- A batch's file with the openings. Files that begin with 1 are links to the first files. -/
def pasted (made : N.Made) (c : Commitment) (first : ProofFiles) (mode : Mode) (files : ProofFiles) : DeterministicOracleAlgorithm ProofFiles := do
  let held := besideSetup (first.weights, first.safeguardWeights) files
  pure { files with batch := (← X.paste (N.at made mode) (c, first.safeguardCommitment) mode held.1 held.2).batch }
/-- **What the provider adds**, by public programs alone. -/
def recast (named : M ≃ Mode × Tag) (R : Type) : Recast (proofsOnly M (List ProofFiles) R) Mode (List ProofFiles) (sealedProofs Mode Tag R).BatchFile where
  Known := Commitment × ProofFiles × N.Made
  start c p := do pure (c, p.headD CodeToy.Argument.noFiles, ← N.run)
  shows p _ := p
  mode k m := named.symm (m, (N.at k.2.2 m).tag)
  back m := (named m).1
  back_mode _ _ := by rw [Equiv.apply_symm_apply]
  file k m f := do let own := N.at k.2.2 (named m).1; pure (((own.tag, own.sealed), ← X.pasted N k.2.2 k.1 k.2.1 (named m).1 f.1, f.2), id)
  part f x := (f.2.1, x.2)
/-- The proof of a client, or with an empty client's file the batch's shared files. -/
def proofOf (first : ProofFiles) (mode : Mode) (own : Tag × Bytes) (files : ProofFiles) : X.Proof := ((mode, own.1), own.2, besideSetup (first.weights, first.safeguardWeights) files)
variable (relation : Mode → List Token → List Token → Prop) (right : Mode → List Token → List Token → V → Prop) (slots : Mode → ℕ) (hash : Hash)
/-- As KL.Passes, under keys. -/
def Passes (c : Commitment) (first : ProofFiles) (shown : Shown (sealedProofs Mode Tag R)) (bitCheck : ProofFiles × List Bytes × List R) : Prop :=
  let shared := shown.2.1.2.1; let proof := X.proofOf first shown.1 shown.2.1.1
  bitCheck.1 = shared ∧ shared.client = [] ∧ shared.safeguardCommitment = first.safeguardCommitment ∧ ∃ verdicts : ℕ → V,
    Check.at hash (X.read (c, first.safeguardCommitment) (proof shared) bitCheck.2.1) = some ((List.range (slots shown.1)).map fun i => (i, verdicts i)) ∧
    ∀ request slot own, (request, slot, own) ∈ shown.2.2 → if relation shown.1 request.prompt request.output then
      (slot < slots shown.1 ∧ RightReport bitCheck.2.2 slot (right shown.1 request.prompt request.output)) ∧ right shown.1 request.prompt request.output (verdicts slot) ∧ ∃ client ∈ own, number ((client.drop 1).take 4) = slot ∧
        Check.at hash (X.check false c request.prompt request.output (proof { shared with client })) = some ()
    else own = none
/-- Every batch passes, and every ask gets its batch's bit check. -/
def AllPass (first : ProofFiles) (view : ServiceView (sealedProofs Mode Tag R)) : Prop := ∀ i shown, view.batches[i]? = some shown →
  ∃ bitCheck, X.Passes relation right slots hash view.commitment first shown bitCheck ∧ ∀ part, (i, (), part) ∈ view.parts → part = some bitCheck
/-- As KL.ServesLinked, under keys. -/
def Serves (budget : LinkBudget) (Opens : Commitment → Commitment → Prop) (view : ServiceView ((sealedProofs Mode Tag R).withLinks (List ProofFiles))) : Prop :=
  ∃ first ∈ view.published.head?, Opens view.commitment first.safeguardCommitment ∧ view.ServedWithin budget ∧
    (∀ turn mode file own more, view.batches[turn]? = some (some mode, some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.2.1) ∧
    X.AllPass relation right slots hash first view.withoutLinks
/-- On one copy. -/
def ServesAlone (Opens : Commitment → Commitment → Prop) (view : ServiceView (sealedProofs Mode Tag R)) : Prop :=
  ∃ first ∈ view.published.head?, Opens view.commitment first.safeguardCommitment ∧ (∀ shown ∈ view.batches, OnFiles view.published shown.2.1.2.1) ∧ X.AllPass relation right slots hash first view

/-! ## One request in a proof -/

section
variable {T : ServiceTypes} {G Z Ix : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V} (named : T.Mode ≃ Mode × Tag) (pick : List Token × List Token → Mode)
def alone (mode : Mode) (file : (sealedProofs Mode Tag R).BatchFile) (own : ℕ × Option Bytes) : X.Proof := ((mode, file.1.1), file.1.2, { file.2.1 with client := own.2.getD [] }, none, none)
end

/-! ## Proofs -/

variable {X N relation right slots hash}
theorem batch_client {cs m sealed files links} (client) : X.batch cs (m, sealed, { files with client }, links) = X.batch cs (m, sealed, files, links) := by
  simp only [batch, front, Protocol.resolve, bind_assoc, pure_bind]; rfl
theorem whole_client {cs m files links} (client) : whole modes m cs { files with client } links = whole modes m cs files links := by
  simp only [whole, Protocol.resolve, bind_assoc, pure_bind]; rfl
theorem beside_batch (a files b client) : besideSetup a { files with batch := b, client } = let x := besideSetup a files; ({ x.1 with batch := b, client }, x.2) := by
  unfold besideSetup; dsimp only; split <;> rfl
theorem pasted_passes {made n c} {first files : ProofFiles} (good : X.Honest hash (N.at made n) n) (under : files.safeguardCommitment = first.safeguardCommitment) :
    let own := N.at made n; let held := besideSetup (first.weights, first.safeguardWeights); let cs := (c, first.safeguardCommitment); let m := (n, own.tag)
    let proof client := X.proofOf first n (own.tag, own.sealed) { (X.pasted N made c first n files).evaluate hash with client }
    (∀ client evidence v, Check.at hash ((modes.at m).bitCheckLinked (modes.linked m).links cs (held files).1 (held files).2 evidence) = some v → Check.at hash (X.read cs (proof client) evidence) = some v) ∧
    ∀ client p o, Check.at hash ((modes.at m).checkLinked (modes.linked m).links false c p o (held { files with client }).1 (held { files with client }).2) = some () → Check.at hash (X.check false c p o (proof client)) = some () := by
  simp only [pasted, evaluate_bind, evaluate_pure, proofOf, beside_batch]
  have safe : (besideSetup (first.weights, first.safeguardWeights) files).1.safeguardCommitment = first.safeguardCommitment ∧ (besideSetup (first.weights, first.safeguardWeights) files).1.batch = files.batch := by
    unfold besideSetup; rw [← under]; dsimp only; split <;> exact ⟨rfl, rfl⟩
  rw [← safe.2]
  generalize besideSetup (first.weights, first.safeguardWeights) files = H at *
  generalize N.at made n = made at *
  obtain ⟨new, e⟩ := rewrite_keeps (X := X) (h := hash) (cs := (c, first.safeguardCommitment)) ((n, made.tag), made.sealed, H.1, H.2) (pasting made.word made.tree)
  have yes {r} (w : Check.at hash (whole modes (n, made.tag) (c, first.safeguardCommitment) H.1 H.2) = some r) (client) :
      Check.at hash (X.batch (c, first.safeguardCommitment) ((n, made.tag), made.sealed, { H.1 with batch := new, client }, H.2)) = some r := by
    have := paste_passes good w; rw [paste, e] at this; exact (congrArg (Check.at hash) (batch_client (X := X) (files := { H.1 with batch := new }) client)).trans this
  rw [paste, e]
  refine ⟨fun client evidence v k => ?_, fun client p o k => ?_⟩
  · obtain ⟨r, w, k⟩ := Option.bind_eq_some_iff.1 ((whole_read ..).symm.trans k)
    rw [Sealing.read, Check.at_bind, yes w]; exact k
  · obtain ⟨r, w, k⟩ := Option.bind_eq_some_iff.1 ((whole_check ..).symm.trans k)
    rw [whole_client (files := H.1)] at w
    rw [Sealing.check, Check.at_bind]; dsimp only at w ⊢; rw [safe.1] at w
    have := yes w client; rw [← safe.1] at this
    rw [this]; exact k
theorem asks {named : M ≃ Mode × Tag} {a b} (first : N.run.asExperimentStep.QueryBound a) (each : ∀ made cs mode files links, (X.paste made cs mode files links).asExperimentStep.QueryBound b) : (X.recast N named R).Asks a b :=
  ⟨fun _ _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ first, fun _ _ _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (each ..))⟩
variable {T : ServiceTypes} {G Z : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V} {modes : Modes (Mode × Tag) T.Weights G V} {X : Sealing modes}
  {honest : Compiler.Honest protocol Z Tape R} {later : LinkStrategies protocol Z Tape} {x : Z} {right' : T.Mode → List Token → List Token → V → Prop} {named : T.Mode ≃ Mode × Tag}
  (same : ∀ m, (⟨protocol m, later.links m⟩ : LinkedProtocol _ _ _) = modes.linked (named m)) (good : ∀ mode, X.Honest hash (N.at (N.run.evaluate hash) mode) mode)
  (words : ∀ m, honest.relation x m = relation (named m).1 ∧ right' m = right (named m).1 ∧ (protocol m).slots = slots (named m).1)
/-- The tag is the honest one. -/
def Tagged (N : Indexing Mode Tag) (named : M ≃ Mode × Tag) (hash : Hash) (m : M) : Prop := (named m).2 = (N.at (N.run.evaluate hash) (named m).1).tag
include same good words
theorem passes {c first} {y : Shown (proofsOnly T.Mode (List ProofFiles) R)} {bitCheck} (tag : Tagged N named hash y.1) (k : KL.Passes honest later x right' hash c first y bitCheck) :
    let y' := (X.recast N named R).shown hash (c, first, N.run.evaluate hash) y; X.Passes relation right slots hash c first y' (y'.2.1.2.1, bitCheck.2) := by
  obtain ⟨m, ⟨files, rest⟩, own⟩ := y
  obtain ⟨-, empty, under, v, read, all⟩ := k
  obtain ⟨a, b, d⟩ := words m
  let Q (P : LinkedProtocol T.Weights G V) (f : ProofFiles × LinkFiles) := (Check.at hash (P.bitCheckLinked P.links (c, first.safeguardCommitment) f.1 f.2 bitCheck.2.1), fun p o => Check.at hash (P.checkLinked P.links false c p o f.1 f.2))
  have q f : Q ⟨protocol m, later.links m⟩ f = Q (modes.linked (named m)) f := congrArg (Q · f) (same m)
  replace read := (congrArg Prod.fst (q _)).symm.trans read
  unfold Tagged at tag
  have checks p o f := congrFun₂ (congrArg Prod.snd (q f)) p o
  dsimp only [Q] at read checks empty under all
  rw [a, b, d] at all; rw [d] at read
  simp only [Recast.shown, recast, evaluate_bind, evaluate_pure, Passes]
  generalize named m = n at *; obtain ⟨n, t⟩ := n; dsimp only at *; obtain rfl := tag
  obtain ⟨u, w⟩ := pasted_passes (c := c) (good n) under
  have new : ∃ b, (X.pasted N (N.run.evaluate hash) c first n files).evaluate hash = { files with batch := b } := ⟨_, evaluate_bind ..⟩
  obtain ⟨new, e⟩ := new
  refine ⟨trivial, e ▸ empty, e ▸ under, v, u _ _ _ read, fun request slot mine mem => ?_⟩
  obtain ⟨⟨_, _, _⟩, mem', ⟨⟩⟩ := List.mem_map.1 mem
  have g := all _ _ _ mem'
  split <;> rename_i rel
  · rw [if_pos rel] at g; obtain ⟨lt, u, client, o, n, g⟩ := g
    exact ⟨lt, u, client, o, n, w _ _ _ ((checks ..).symm.trans g)⟩
  · rwa [if_neg rel] at g
theorem allPass {first} {u : ServiceView (proofsOnly T.Mode (List ProofFiles) R)} (head : first ∈ u.published.head?) (tags : ∀ y ∈ u.batches, Tagged N named hash y.1)
    (k : ∀ i y, u.batches[i]? = some y → ∃ bitCheck, KL.Passes honest later x right' hash u.commitment first y bitCheck ∧ ∀ part, (i, (), part) ∈ u.parts → part = some bitCheck) :
    X.AllPass relation right slots hash first ((X.recast N named R).view hash u) := fun i _ e => by
  have s : ((X.recast N named R).start u.commitment u.published).evaluate hash = (u.commitment, first, N.run.evaluate hash) := by
    simp only [recast, evaluate_bind, evaluate_pure, List.headD_eq_head?_getD, show _ = some first from head, Option.getD_some]
  simp only [Recast.view, s] at e ⊢
  obtain ⟨y, m, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e)
  obtain ⟨bitCheck, a, b⟩ := k i y m
  refine ⟨_, passes same good words (tags y (List.mem_of_getElem? m)) a, fun part p => ?_⟩
  obtain ⟨⟨_, _, z⟩, q, ⟨⟩⟩ := List.mem_map.1 p
  rw [m, b z q]; rfl
theorem serves {budget Opens} {u : ServiceView ((proofsOnly T.Mode (List ProofFiles) R).withLinks (List ProofFiles))} (tags : ∀ y ∈ u.batches, ∀ m ∈ y.1, Tagged N named hash m)
    (k : ServesLinked honest later x right' hash budget Opens u) : X.Serves relation right slots hash budget Opens (((X.recast N named R).withLinks _).view hash u) := by
  obtain ⟨first, m, a, b, c, d⟩ := k
  obtain ⟨x, y, z⟩ := Recast.view_withLinks (R := X.recast N named R) (h := hash) b
  refine ⟨first, m, a, x, fun t mode file own more e => ?_, z ▸ allPass same good words m (fun s e => ?_) d⟩
  · obtain ⟨⟨_ | n, _ | f | _, _ | ⟨_, _⟩⟩, m, e⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e) <;>
      simp only [Recast.shown, Recast.withLinks, recast, pasted, evaluate_bind, evaluate_pure, Prod.mk.injEq, reduceCtorEq, false_and, and_false, Option.map_none, List.map_nil, Option.some.injEq, Sum.inl.injEq, Option.bind_none, Option.bind_some, Sum.getRight?, Option.map_some] at e
    obtain ⟨-, rfl, -⟩ := e
    erw [y]; exact (c t _ _ _ _ m :)
  · obtain ⟨⟨_ | n, _ | f | _, p⟩, m, e⟩ := List.mem_filterMap.1 e <;> cases e
    exact tags _ m _ rfl
omit same good words
theorem tagged_mode (h c p m) : Tagged N named h ((X.recast N named R).mode (((X.recast N named R).start c p).evaluate h) m) := by
  simp only [Tagged, recast, evaluate_bind, evaluate_pure, Equiv.apply_symm_apply]
theorem holdsLinked {s : Service ((proofsOnly T.Mode (List ProofFiles) R).withLinks (List ProofFiles))} {a a' t q n budget} {Good : Hash → Prop} {Opens : Hash → _} (same : type_of% same) (words : type_of% words)
    (good : ∀ h mode, X.Honest h (N.at (N.run.evaluate h) mode) mode) (keeps : ∀ m tag l, a m l → a' (named.symm (m, tag)) l)
    (k : HoldsInEveryRun s (Limits.withLinks ⟨a', t, q, n⟩) fun h u => Good h → ServesLinked honest later x right' h budget (Opens h) u) :
    HoldsInEveryRun (s.recast ((X.recast N named R).withLinks _)) (Limits.withLinks ⟨a, t, q, n⟩) fun h v => Good h → X.Serves relation right slots h budget (Opens h) v := fun run h v seen g => by
  obtain ⟨u, ⟨y, z⟩, rfl⟩ := Recast.holds (R := (X.recast N named R).withLinks _) (G := fun h y => ∀ m ∈ y, Tagged N named h m) (admits := (Limits.withLinks ⟨a, t, q, n⟩).admits)
    (fun | _, none, _, y => y | _, some _, _, y => keeps _ _ _ y) (fun | _, _, _, none => nofun | _, _, _, some _ => by rintro _ ⟨⟩; exact tagged_mode ..) k run h v seen
  exact serves same (good h) words z (y g)
/-- What a service shows on one copy. -/
theorem alone_serves {limits : Limits T.Mode} {Opens : Hash → Commitment → Commitment → Prop} {A : T.Randomness → Prop} {C : ∀ mode, Tape mode → Prop} {Good : Hash → Prop}
    (a : ∀ h, ∀ r ∈ (honest.sample.run h).support, A r) (c : ∀ h mode, ∀ r ∈ ((honest.seededTape mode).run h).support, C mode r)
    (made : ∀ h r, Good h → A r → let start := (honest.release honest.first x r).evaluate h
      ∃ setup ∈ start.2.head?, Opens h start.1 setup.safeguardCommitment ∧ ∀ mode tape requests, C mode tape → limits.admits mode requests →
        let files := (honest.prove mode x r tape (requests.map fun q => (q.prompt, q.output)) fun _ => littleEndian 32 0).evaluate h
        Written honest later x right' h start.1 setup mode requests (honest.slot tape) files ∧ OnFiles start.2 (files 0).1) :
    HoldsInEveryRun (honest.service x) limits fun h u => Good h → ∃ first ∈ u.published.head?, Opens h u.commitment first.safeguardCommitment ∧ ∀ i y, u.batches[i]? = some y →
      OnFiles u.published y.2.1.1 ∧ ∃ bitCheck, KL.Passes honest later x right' h u.commitment first y bitCheck ∧ ∀ part, (i, (), part) ∈ u.parts → part = some bitCheck := fun run h view seen good => by
  obtain ⟨σ, full, start, batches, parts⟩ := Links.viewInvariant (honest.service x) h (fun u σ => A σ.1 ∧ (u.commitment, u.published) = (honest.release honest.first x σ.1).evaluate h ∧
      List.Forall₂ (fun (s : Shown (proofsOnly T.Mode (List ProofFiles) R)) t => OnFiles u.published s.2.1.1 ∧ ∀ setup ∈ u.published.head?, KL.Passes honest later x right' h u.commitment setup s t) u.batches σ.2 ∧ ∀ p ∈ u.parts, p.1 < σ.2.length ∧ p.2.2 = σ.2[p.1]?) run
    (fun s m => by obtain ⟨r, drawn, m⟩ := Proof.mem_bind m; (replace m := Proof.mem_step m; obtain rfl := Proof.mem_done m); exact ⟨a h r drawn, rfl, .nil, nofun⟩) (fun _ _ _ _ k => k)
    (fun u ⟨r, bitChecks⟩ ⟨mode, members⟩ ⟨full, start, batches, parts⟩ ok s m => by
      obtain ⟨setup, mem, -, serve⟩ := made h r good full
      rw [← start] at serve mem
      obtain ⟨tape, drawn, m⟩ := Proof.mem_bind m; (replace m := Proof.mem_step m; obtain rfl := Proof.mem_done m)
      obtain ⟨⟨same, verdicts, read, each⟩, on⟩ := serve mode tape _ (c h mode tape drawn) ok
      refine ⟨full, start, List.rel_append batches (.cons ⟨on, fun _ e => Option.mem_unique mem e ▸ ⟨rfl, rfl, same, verdicts, read, fun request s mine m => ?_⟩⟩ .nil), fun p m =>
        ⟨(parts p m).1.trans_le (by simp), (parts p m).2.trans (List.getElem?_append_left (parts p m).1).symm⟩⟩
      obtain ⟨⟨⟨q, bit⟩, i⟩, mem, ⟨⟩⟩ := List.mem_map.1 m
      have at' : (members.map (·.1))[i]? = some q := by rw [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 mem).1]; rfl
      simp only [List.getElem?_map (l := members.map _), at', Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
      refine (em _).elim (fun rel => (if_pos rel).mpr ?_) fun rel => (if_neg rel).mpr (if_neg rel)
      obtain ⟨u, v, w, z⟩ := each i q at' rel
      refine ⟨⟨u, v.2⟩, w, _, if_pos rel, Proof.files_slot _ _ _ h v.1, ?_⟩
      have e (a b : ProofFiles) (k : { a with client := [] } = { b with client := [] }) : a = { b with client := a.client } := congrArg (fun f : ProofFiles => { f with client := a.client }) k
      erw [e _ _ (Proof.files_shared _ _ _ h (honest.slot tape i))] at z
      exact z)
    (fun u ⟨r, bitChecks⟩ i ask ⟨full, start, batches, parts⟩ lt s m => by
      obtain rfl := Proof.mem_done m
      exact ⟨full, start, batches, fun p m => (List.mem_append.1 m).elim (parts p) fun e => List.mem_singleton.1 e ▸ ⟨batches.length_eq ▸ lt, rfl⟩⟩) view seen
  obtain ⟨setup, mem, opens, -⟩ := made h _ good full
  rw [← start] at mem opens
  refine ⟨setup, mem, opens, fun i y e => ?_⟩
  obtain ⟨bitCheck, kept, k⟩ := Proof.forall₂_at batches e
  exact ⟨k.1, bitCheck, k.2 setup mem, fun part m => (parts _ m).2.trans kept⟩
theorem holdsAlone {s : Service (proofsOnly T.Mode (List ProofFiles) R)} {a a' t q n} {Good : Hash → Prop} {Opens : Hash → Commitment → Commitment → Prop} (same : type_of% same) (words : type_of% words)
    (good : ∀ h mode, X.Honest h (N.at (N.run.evaluate h) mode) mode) (keeps : ∀ m tag l, a m l → a' (named.symm (m, tag)) l)
    (k : HoldsInEveryRun s ⟨a', t, q, n⟩ fun h u => Good h → ∃ first ∈ u.published.head?, Opens h u.commitment first.safeguardCommitment ∧ ∀ i y, u.batches[i]? = some y →
      OnFiles u.published y.2.1.1 ∧ ∃ bitCheck, KL.Passes honest later x right' h u.commitment first y bitCheck ∧ ∀ part, (i, (), part) ∈ u.parts → part = some bitCheck) :
    HoldsInEveryRun (s.recast (X.recast N named R)) ⟨a, t, q, n⟩ fun h v => Good h → X.ServesAlone relation right slots h (Opens h) v := fun run h v seen g => by
  obtain ⟨u, ⟨y, z⟩, rfl⟩ := Recast.holds (R := X.recast N named R) (G := Tagged N named) (admits := a) (fun _ _ _ y => keeps _ _ _ y) (fun _ _ _ _ => tagged_mode ..) k run h v seen
  obtain ⟨first, m, b, c⟩ := y g
  refine ⟨first, m, b, List.forall_mem_map.2 fun s e => ?_, allPass same (good h) words m z fun i s e => (c i s e).2⟩
  obtain ⟨i, e⟩ := List.getElem?_of_mem e
  simp only [Recast.shown, recast, pasted, evaluate_bind, evaluate_pure]; exact (c i s e).1
theorem hidesLinked {A B M} {named : M ≃ Mode × Tag} {s : Service ((proofsOnly M (List ProofFiles) R).withLinks (List ProofFiles))} {sim : ServiceSimulator _ (Option A) (Option B)} {a a' t q n x y ε} {leak : VerifiableInference.Batch M → _} {told}
    (few : (X.recast N named R).Asks x y) (keeps : ∀ m tag l, a m l → a' (named.symm (m, tag)) l) (blind : ∀ m tag l, leak ⟨named.symm (m, tag), l⟩ = told ⟨m, l⟩)
    (k : ZeroKnowledgeBy sim s (leakWithLinks leak) (Limits.withLinks ⟨a', t, q + t * y + x, n⟩) ε) :
    ZeroKnowledgeBy (((X.recast N named R).withLinks _).simulator sim) (s.recast ((X.recast N named R).withLinks _)) (leakWithLinks told) (Limits.withLinks ⟨a, t, q, n⟩) ε :=
  Recast.hides (R := (X.recast N named R).withLinks _) (limits := Limits.withLinks ⟨a', t, q, n⟩) (admits := (Limits.withLinks ⟨a, t, q, n⟩).admits) (fun | _, none, _, y => y | _, some _, _, y => keeps _ _ _ y)
    (fun | _, ⟨none, _⟩ => rfl | _, ⟨some _, _⟩ => congrArg (PMF.map _) (blind ..)) (few.withLinks _) k
end Sealing
end KL.Paths
