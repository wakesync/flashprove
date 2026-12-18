-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsOuterRecast.lean: a service whose one-time files open indexes of their own. A first step makes these; the start adds their openings to the first files, and each batch's file packs all seals. After KL/PathsRecast. -/
import KL.PathsOuter
import KL.RecastBehind
import KL.KeyedRuns
noncomputable section
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
variable {Mode Tag W S W' S' V M R : Type} {modes : Modes (Mode × Tag) W S V} {modes' : Modes (Mode × Tag) W' S' V}
/-- What the one-time indexes give a provider: a public program that adds their openings to both one-time files, and the packing of their seals behind a batch's. -/
structure Stamp (Mode : Type) where
  paste : Commitment × Commitment → Bytes × Bytes → DeterministicOracleAlgorithm (Bytes × Bytes)
  pack : Mode → Bytes → Bytes
/-- First files begin with 0 and take these one-time files, which do so too. Links begin with 1 and stay. -/
def newly (own : Bytes × Bytes) (files : ProofFiles) : ProofFiles := if files.weights.head? = some 0 ∧ own.1.head? = some 0 then { files with weights := own.1, safeguardWeights := own.2 } else files
namespace Sealing
variable (X : Sealing modes') (N : Indexing Mode Tag) (named : M ≃ Mode × Tag) (R : Type) (z : Stamp Mode)
/-- **What the provider adds**, by public programs alone: all that it adds for the batch's index, the openings in the first files, and the packed seals. -/
def stamped : Recast (proofsOnly M (List ProofFiles) R) Mode (List ProofFiles) (sealedProofs Mode Tag R).BatchFile := let A := X.recast N named R
  { Known := A.Known × Bytes × Bytes
    start c p := do let k ← A.start c p; pure (k, ← z.paste (c, k.2.1.safeguardCommitment) (k.2.1.weights, k.2.1.safeguardWeights))
    shows p k := p.map (newly k.2)
    mode k := A.mode k.1, back := A.back, back_mode k := A.back_mode k.1
    file k m f := do let y ← A.file k.1 m f; pure (((y.1.1.1, z.pack (named m).1 y.1.1.2), newly k.2 y.1.2.1, y.1.2.2), y.2)
    part := A.part }
variable {Z : Type} {W' S' : Z → Type} {modes' : ∀ x, Modes (Mode × Tag) (W' x) (S' x) V} (X : ∀ x, Sealing (modes' x)) (N : Z → Indexing Mode Tag) (z : Z → Stamp Mode) {P : Type} (kept : Z → List ProofFiles → P)
/-- The same behind the first step, on one copy and with links. -/
abbrev behind := Recast.behind (fun x => (X x).stamped (N x) named R (z x)) (fun m => (named m).1) (fun f x => (f.2.1, x.2)) (fun _ => rfl) kept
abbrev behindLinked := Recast.behind (fun x => ((X x).stamped (N x) named R (z x)).withLinks (List ProofFiles)) (Option.map fun m => (named m).1) (fun | some (.inl f) => fun x => (f.2.1, x.2) | _ => id) (fun _ => rfl) kept
end Sealing
namespace Outer
variable (Y : Outer modes)
def stamp (made : Bool → Indexed Tag) : Stamp Mode := ⟨Y.paste made, fun mode sealed => Y.pack mode sealed made⟩
/-- What passes the checks that hold the one-time words passes, pasted, with the packed seals. -/
structure Bridges (X : Sealing modes') (z : Stamp Mode) (h : Hash) : Prop where
  read : ∀ mode tag sealed cs files links evidence v, Check.at h (X.read cs ((mode, tag), sealed, files, links) evidence) = some v → let own := (z.paste cs (files.weights, files.safeguardWeights)).evaluate h
    Check.at h (Y.read cs ((mode, tag), z.pack mode sealed, { files with weights := own.1, safeguardWeights := own.2 }, links) evidence) = some v
  check : ∀ mode tag sealed c prompt output files links, Check.at h (X.check false c prompt output ((mode, tag), sealed, files, links)) = some () → let own := (z.paste (c, files.safeguardCommitment) (files.weights, files.safeguardWeights)).evaluate h
    Check.at h (Y.check false c prompt output ((mode, tag), z.pack mode sealed, { files with weights := own.1, safeguardWeights := own.2 }, links)) = some ()

/-! ## One request in a proof -/

section
variable {T : ServiceTypes} {G Q Ix Z : Type} {Tape : T.Mode → Type} {protocol : Z → T.Mode → Protocol T.Weights G V} {W' S' : Z → Type} {modes' : ∀ x, Modes (Mode × Tag) (W' x) (S' x) V}
  (X : ∀ x, Sealing (modes' x)) (N : Z → Indexing Mode Tag) (z : Z → Stamp Mode) (named : T.Mode ≃ Mode × Tag) (pick : List Token × List Token → Mode) (first : RandomizedOracleAlgorithm Z)
/-- **The argument**: C is the first step and the start of the service, and P its batch of one request. The provers follow the index. -/
def argument (honest : ∀ x, Ix → Compiler.Honest (protocol x) Q Tape R) (secrets : Ix → Q) (rule : HashRule) (verifier : Commitment → List Token × List Token → Y.Proof → CommitAndProve.OracleAlgorithm 256 Bool) :
    CommitAndProve.Argument 256 Ix (List Token × List Token) Unit Commitment (Ix × (Sealing.behind named R X N z fun _ => id).Known × Z × T.Randomness) Y.Proof :=
  let service i := ((Service.after first fun x => (honest x i).service (secrets i)).recast (Sealing.behind named R X N z fun _ => id)).underRule rule
  { C i := ((service i).start.bind fun y => .done (y.1, i, y.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1)).toCommitAndProve
    P key text _ := (((service key.1).batch (key.2.1, [], ⟨key.2.2.1, key.2.2.2, []⟩) (pick text) [⟨0, text.1, text.2⟩]).bind fun y => .done (Y.inner.alone (pick text) y.1 (y.2.1 0))).toCommitAndProve
    V := verifier }
/-- It runs over any simulator of the service behind the first step. -/
def argumentSimulator (below : ServiceSimulator ((proofsOnly T.Mode (List ProofFiles) R).also Z) (List Bool × List ℕ) (List R)) : CommitAndProve.Simulator 256 Unit Commitment (List Token × List Token) Y.Proof :=
  let simulator := (Sealing.behind named R X N z fun _ => id).simulator below
  { St := simulator.State
    init _ proofs := (simulator.start proofs).map fun y => (y.1, y.2.2)
    answer := simulator.query
    prove state text := (simulator.batch state (pick text) [⟨0, text.1, text.2⟩] ([true], [0])).map fun y => (Y.inner.alone (pick text) y.1 (y.2.1 0), y.2.2) }
end

/-! ## Proofs -/

variable {Y} {h : Hash}
theorem bridges {made} (honest : Y.Honest h made) : Y.Bridges (Y.inner.held (Y.direct made)) (Y.stamp made) h := by
  refine ⟨fun mode tag sealed cs files links evidence v yes => ?_, fun mode tag sealed c p o files links yes => ?_⟩
  · rw [Sealing.read, Check.at_bind] at yes; obtain ⟨r, a, b⟩ := Option.bind_eq_some_iff.1 yes
    exact (Check.at_bind ..).trans ((congrArg (Option.bind · _) (paste_passes (m := (mode, tag)) honest a)).trans b)
  · rw [Sealing.check, Check.at_bind] at yes; obtain ⟨r, a, b⟩ := Option.bind_eq_some_iff.1 yes
    exact (Check.at_bind ..).trans ((congrArg (Option.bind · _) (paste_passes (m := (mode, tag)) honest a)).trans b)
theorem _root_.KL.Paths.Sealing.Honest.held {X : Sealing modes} {made mode} (k : X.Honest h made mode) (D) : (X.held D).Honest h made mode :=
  ⟨k.1, ⟨k.2.1, k.2.2, k.2.3.1, fun _ m => let ⟨part, a, b⟩ := Option.map_eq_some_iff.1 m; b ▸ k.2.3.2 part a⟩, k.3, k.4, k.5⟩
theorem zero {cs} {π : Y.Proof} {r} (yes : Check.at h (Y.batch cs π) = some r) : π.2.2.1.weights.head? = some 0 := by
  simp only [batch, front, resolve, Check.at_bind, Option.bind_eq_some_iff] at yes
  obtain ⟨_, ⟨_, -, _, -, _, -, _, e, -⟩, -⟩ := yes
  unfold Once.resolve at e; split at e <;> simp only [Committed.resolve, Once.under, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e <;> exact e.choose_spec.1.1
theorem _root_.KL.Paths.Sealing.zero {X : Sealing modes} {cs} {π : X.Proof} {r} (yes : Check.at h (X.batch cs π) = some r) : π.2.2.1.weights.head? = some 0 := by
  simp only [Sealing.batch, Sealing.front, Protocol.resolve, Committed.resolve, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at yes
  obtain ⟨_, ⟨_, -, _, -, _, ⟨_, e, -⟩, -⟩, -⟩ := yes
  exact e.1
theorem newly_on {own} {now : List ProofFiles} {files} (k : OnFiles now files) : OnFiles (now.map (newly own)) (newly own files) := by
  obtain ⟨_, m, rfl⟩ := k
  refine ⟨_, by rw [List.head?_map]; exact congrArg _ m, ?_⟩
  unfold newly; dsimp only; split <;> rfl
theorem newly_on' {own} {now : List ProofFiles} {files : ProofFiles} (k : OnFiles now files) (batch) : OnFiles (now.map (newly own)) (newly own { files with batch }) := newly_on k
theorem newly_link {own} {files : ProofFiles} (k : files.weights.head? = some 1) : newly own files = files := if_neg fun y => by simp [k] at y
/-- The proof that a client reads off the new files is the pasted one. -/
theorem beside_newly {own} {first files : ProofFiles} (on : files.weights.head? = some 1 ∨ OnFiles [first] files) (zero : first.weights.head? = some 0) (zero' : own.1.head? = some 0) (client) :
    let H := besideSetup (first.weights, first.safeguardWeights) { files with client }; let one := newly own first
    besideSetup (one.weights, one.safeguardWeights) { newly own files with client } = ({ H.1 with weights := own.1, safeguardWeights := own.2 }, H.2) := by
  obtain on | ⟨_, ⟨⟩, on⟩ := on
  · simp [newly, besideSetup, on, zero, zero']
  · have c : files.weights.head? = some 0 := by rwa [← on] at zero
    simp [newly, besideSetup, c, zero']
theorem beside_first {first files : ProofFiles} (on : files.weights.head? = some 1 ∨ OnFiles [first] files) (client) : let H := besideSetup (first.weights, first.safeguardWeights) { files with client }
    H.1.weights = first.weights ∧ H.1.safeguardWeights = first.safeguardWeights ∧ H.1.safeguardCommitment = files.safeguardCommitment := by
  obtain on | ⟨_, ⟨⟩, rfl⟩ := on
  · simp only [besideSetup, on, if_true, and_self]
  · unfold besideSetup; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
variable {X : Sealing modes'} {z : Stamp Mode} {relation : Mode → List Token → List Token → Prop} {right : Mode → List Token → List Token → V → Prop} {slots : Mode → ℕ}
/-- **One batch.** -/
theorem passes_of {c first} {y : Shown (sealedProofs Mode Tag R)} {bitCheck} (bridge : Y.Bridges X z h) (on : y.2.1.2.1.weights.head? = some 1 ∨ OnFiles [first] y.2.1.2.1) (k : X.Passes relation right slots h c first y bitCheck) :
    let own := (z.paste (c, first.safeguardCommitment) (first.weights, first.safeguardWeights)).evaluate h; let files := newly own y.2.1.2.1
    Y.Passes relation right slots h c (newly own first) (y.1, ((y.2.1.1.1, z.pack y.1 y.2.1.1.2), files, y.2.1.2.2), y.2.2) (files, bitCheck.2) := by
  obtain ⟨m, ⟨⟨tag, sealed⟩, files, rest⟩, packages⟩ := y
  obtain ⟨-, empty, under, v, read, all⟩ := k
  intro own new
  dsimp only at *
  have keeps (f : ProofFiles) : (newly own f).client = f.client ∧ (newly own f).safeguardCommitment = f.safeguardCommitment := by unfold newly; split <;> exact ⟨rfl, rfl⟩
  have b client := beside_first on client
  have reads (H : ProofFiles × LinkFiles) (e : H.1.weights = first.weights ∧ H.1.safeguardWeights = first.safeguardWeights ∧ H.1.safeguardCommitment = files.safeguardCommitment) (k : Check.at h (X.read (c, first.safeguardCommitment) ((m, tag), sealed, H) bitCheck.2.1) = some ((List.range (slots m)).map fun i => (i, v i))) :
      Check.at h (Y.read (c, first.safeguardCommitment) ((m, tag), z.pack m sealed, { H.1 with weights := own.1, safeguardWeights := own.2 }, H.2) bitCheck.2.1) = some ((List.range (slots m)).map fun i => (i, v i)) := by
    have := bridge.read _ _ _ _ _ _ _ _ k; rwa [e.1, e.2.1] at this
  have checks (H : ProofFiles × LinkFiles) (e : H.1.weights = first.weights ∧ H.1.safeguardWeights = first.safeguardWeights ∧ H.1.safeguardCommitment = files.safeguardCommitment) (p o) (k : Check.at h (X.check false c p o ((m, tag), sealed, H)) = some ()) :
      Check.at h (Y.check false c p o ((m, tag), z.pack m sealed, { H.1 with weights := own.1, safeguardWeights := own.2 }, H.2)) = some () := by
    have := bridge.check _ _ _ _ _ _ _ _ k
    rwa [show z.paste (c, H.1.safeguardCommitment) (H.1.weights, H.1.safeguardWeights) = z.paste (c, first.safeguardCommitment) (first.weights, first.safeguardWeights) by rw [e.1, e.2.1, e.2.2, under]] at this
  have read' := reads _ (b files.client) read
  have a : first.weights.head? = some 0 := (b files.client).1 ▸ Sealing.zero (Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans read)).choose_spec.1
  have a' : own.1.head? = some 0 := zero (Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans read')).choose_spec.1
  have e client := beside_newly on a a' client
  refine ⟨rfl, (keeps _).1.trans empty, (keeps _).2.trans (under.trans (keeps _).2.symm), v, ?_, fun request slot mine mem => ?_⟩
  · have := e files.client; rw [← (keeps files).1] at this
    rw [(keeps _).2]; exact (congrArg (fun H => Check.at h (Y.read _ ((m, tag), z.pack m sealed, H) _)) this).trans (by rw [(keeps files).1]; exact read')
  have g := all _ _ _ mem
  split <;> rename_i rel
  · rw [if_pos rel] at g; obtain ⟨lt, u, client, o, n, g⟩ := g
    have g' := checks _ (b client) _ _ g
    exact ⟨lt, u, client, o, n, (congrArg (fun H => Check.at h (Y.check false c _ _ ((m, tag), z.pack m sealed, H))) (e client)).trans g'⟩
  · rwa [if_neg rel] at g
theorem _root_.KL.Paths.Sealing.stamped_asks {N : Indexing Mode Tag} {named : M ≃ Mode × Tag} {a b c} (few : (X.recast N named R).Asks a b) (once : ∀ cs files, (z.paste cs files).asExperimentStep.QueryBound c) : (X.stamped N named R z).Asks (a + c) b :=
  ⟨fun _ _ => Ride.qb_bind (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (once ..)) _ _ (few.1 ..), fun _ _ _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (few.2 ..)⟩
variable {N : Indexing Mode Tag} {named : M ≃ Mode × Tag}
theorem started (c p) : ((X.stamped N named R z).start c p).evaluate h = let first := p.headD CodeToy.Argument.noFiles
    ((c, first, N.run.evaluate h), (z.paste (c, first.safeguardCommitment) (first.weights, first.safeguardWeights)).evaluate h) := by
  simp only [Sealing.stamped, Sealing.recast, evaluate_bind, evaluate_pure]
theorem shown_eq (k y) : (X.stamped N named R z).shown h k y = let u := (X.recast N named R).shown h k.1 y; (u.1, ((u.2.1.1.1, z.pack u.1 u.2.1.1.2), newly k.2 u.2.1.2.1, u.2.1.2.2), u.2.2) := by
  simp only [Recast.shown, Sealing.stamped, evaluate_bind, evaluate_pure]; rfl
theorem tagged_mode (h c p m) : Sealing.Tagged N named h ((X.stamped N named R z).mode (((X.stamped N named R z).start c p).evaluate h) m) := by
  simp only [Sealing.Tagged, started]; simp only [Sealing.stamped, Sealing.recast, Equiv.apply_symm_apply]
variable (bridge : Y.Bridges X z h)
include bridge
/-- **All batches of a view.** -/
theorem allPass_of {first} {u : ServiceView (proofsOnly M (List ProofFiles) R)} (head : first ∈ u.published.head?) (on : ∀ y ∈ u.batches, y.2.1.1.weights.head? = some 1 ∨ OnFiles u.published y.2.1.1)
    (k : X.AllPass relation right slots h first ((X.recast N named R).view h u)) :
    Y.AllPass relation right slots h (newly ((z.paste (u.commitment, first.safeguardCommitment) (first.weights, first.safeguardWeights)).evaluate h) first) ((X.stamped N named R z).view h u) := fun i _ e => by
  have f : u.published.headD CodeToy.Argument.noFiles = first := by rw [List.headD_eq_head?_getD, show _ = some first from head]; rfl
  have s : ((X.recast N named R).start u.commitment u.published).evaluate h = (u.commitment, first, N.run.evaluate h) := by simp only [Sealing.recast, evaluate_bind, evaluate_pure, f]
  simp only [Recast.view, started, f] at e ⊢
  obtain ⟨y, m, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e)
  obtain ⟨bitCheck, a, b⟩ := k i _ (List.getElem?_map.trans (congrArg _ m))
  rw [s] at a
  have t : let w := (X.recast N named R).shown h (u.commitment, first, N.run.evaluate h) y; ∃ b, w.2.1.2.1 = { y.2.1.1 with batch := b } := by
    simp only [Recast.shown, Sealing.recast, Sealing.pasted, evaluate_bind, evaluate_pure]; exact ⟨_, rfl⟩
  obtain ⟨new, t'⟩ := t
  have g := passes_of bridge (by rw [t']; exact (on y (List.mem_of_getElem? m)).imp_right fun ⟨_, x, w⟩ => ⟨first, rfl, w.trans (Option.mem_unique x head)⟩) a
  rw [shown_eq]
  refine ⟨_, g, fun part p => ?_⟩
  obtain ⟨⟨j, _, x⟩, q, ⟨⟩⟩ := List.mem_map.1 p
  have := b _ (List.mem_map_of_mem q)
  simp only [m, Option.bind_some] at this ⊢
  obtain ⟨x, rfl, w⟩ := Option.map_eq_some_iff.1 this
  rw [← w, shown_eq]; rfl
/-- **A view on one copy.** -/
theorem servesAlone {Opens} {u : ServiceView (proofsOnly M (List ProofFiles) R)} (k : X.ServesAlone relation right slots h Opens ((X.recast N named R).view h u)) : Y.ServesAlone relation right slots h Opens ((X.stamped N named R z).view h u) := by
  obtain ⟨first, m, a, b, c⟩ := k
  have f : u.published.headD CodeToy.Argument.noFiles = first := by rw [List.headD_eq_head?_getD, show u.published.head? = some first from m]; rfl
  have on y (n : y ∈ u.batches) : OnFiles u.published y.2.1.1 := by
    have := b _ (List.mem_map_of_mem n); simp only [Recast.shown, Sealing.recast, Sealing.pasted, evaluate_bind, evaluate_pure] at this; exact this
  refine ⟨_, ?_, ?_, List.forall_mem_map.2 fun y n => ?_, allPass_of bridge m (fun y n => .inr (on y n)) c⟩
  · simp only [Recast.view, started, f]; exact List.head?_map.trans (congrArg _ m)
  · unfold newly; split <;> exact a
  · simp only [Recast.view, Recast.shown, Sealing.stamped, Sealing.recast, Sealing.pasted, evaluate_bind, evaluate_pure]; exact newly_on' (on y n) _
end Outer
namespace Outer
variable {Y : Outer modes} {h : Hash} {X : Sealing modes'} {z : Stamp Mode} {relation : Mode → List Token → List Token → Prop} {right : Mode → List Token → List Token → V → Prop} {slots : Mode → ℕ} {N : Indexing Mode Tag} {named : M ≃ Mode × Tag}
/-- **A view with links.** -/
theorem serves (bridge : Y.Bridges X z h) {budget Opens} {u : ServiceView ((proofsOnly M (List ProofFiles) ℕ).withLinks (List ProofFiles))} (served : u.ServedWithin budget) (lies : Keyed.Lies u)
    (k : X.Serves relation right slots h budget Opens (((X.recast N named ℕ).withLinks _).view h u)) : Y.Serves relation right slots h budget Opens (((X.stamped N named ℕ z).withLinks _).view h u) := by
  obtain ⟨first, m, a, -, -, d⟩ := k
  have f : u.published.headD CodeToy.Argument.noFiles = first := by rw [List.headD_eq_head?_getD, show u.published.head? = some first from m]; rfl
  obtain ⟨x, y, w⟩ := Recast.view_withLinks (R := X.stamped N named ℕ z) (h := h) served
  have link t l (e : u.linkBefore t = some l) {files} (on : OnFiles l files) : files.weights.head? = some 1 := by
    obtain ⟨one, n, rfl⟩ := on
    exact (lies.2 l ((List.take_sublist t _).filterMap _ |>.subset (List.mem_of_getLast? e)) _ n).1
  rw [(Recast.view_withLinks (R := X.recast N named ℕ) (h := h) served).2.2] at d
  refine ⟨_, ?_, ?_, x, fun t mode file own more e => ?_, w ▸ allPass_of bridge m (fun s e => ?_) d⟩
  · simp only [Recast.view, Recast.withLinks, started, f]; exact List.head?_map.trans (congrArg _ m)
  · unfold newly; split <;> exact a
  · obtain ⟨⟨_ | n, _ | g | _, p⟩, m, e⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e) <;>
      simp only [Recast.shown, Recast.withLinks, Sealing.stamped, Sealing.recast, Sealing.pasted, evaluate_bind, evaluate_pure, Prod.mk.injEq, reduceCtorEq, false_and, and_false, Option.map_none, Option.some.injEq, Sum.inl.injEq, Option.bind_none, Option.bind_some, Sum.getRight?, Option.map_some] at e
    obtain ⟨-, rfl, -⟩ := e
    have on := lies.1 t _ _ _ m
    erw [y]
    cases c : u.linkBefore t with
    | none => rw [c] at on; simp only [Recast.view, Recast.withLinks, started]; exact newly_on' on _
    | some l => rw [c] at on; dsimp only; rw [newly_link (by exact link t l c on)]; exact on
  · obtain ⟨⟨_ | n, _ | g | _, p⟩, m, e⟩ := List.mem_filterMap.1 e <;> cases e
    obtain ⟨t, m⟩ := List.getElem?_of_mem m
    have on := lies.1 t _ _ _ m
    cases c : u.linkBefore t with
    | none => rw [c] at on; exact .inr on
    | some l => rw [c] at on; exact .inl (link t l c on)
section
variable {T : ServiceTypes} {G Q Z P R : Type} {Tape : T.Mode → Type} {protocol : Z → T.Mode → Protocol T.Weights G V} {modes' : Z → Modes (Mode × Tag) T.Weights G V} {X : ∀ x, Sealing (modes' x)} {N : Z → Indexing Mode Tag} {z : Z → Stamp Mode}
  {named : T.Mode ≃ Mode × Tag} {first : RandomizedOracleAlgorithm Z} {kept : Z → List ProofFiles → P} {x₀ : Q} {right' : T.Mode → List Token → List Token → V → Prop} {a a' t q n} {Good : Hash → Prop} {Opens : Z → Hash → Commitment → Commitment → Prop}
  {W S : Z → Type} {modes : ∀ x, Modes (Mode × Tag) (W x) (S x) V} {Y : ∀ x, Outer (modes x)}
/-- **In every run with links**: at a value of the first step, the view is served. -/
theorem holdsLinked {honest : ∀ x, Compiler.Honest (protocol x) Q Tape ℕ} {later : ∀ x, LinkStrategies (protocol x) Q Tape} {s : Z → Service ((proofsOnly T.Mode (List ProofFiles) ℕ).withLinks (List ProofFiles))} {budget}
    (same : ∀ x m, (⟨protocol x m, (later x).links m⟩ : LinkedProtocol _ _ _) = (modes' x).linked (named m))
    (words : ∀ x m, (honest x).relation x₀ m = relation (named m).1 ∧ right' m = right (named m).1 ∧ (protocol x m).slots = slots (named m).1)
    (good : ∀ x h mode, (X x).Honest h ((N x).at ((N x).run.evaluate h) mode) mode) (bridge : ∀ h, ∀ x ∈ (first.run h).support, (Y x).Bridges (X x) (z x) h) (keeps : ∀ m tag l, a m l → a' (named.symm (m, tag)) l)
    (k : ∀ x, HoldsInEveryRun (s x) (Limits.withLinks ⟨a', t, q, n⟩) fun h u => (Good h → ServesLinked (honest x) (later x) x₀ right' h budget (Opens x h) u) ∧ Keyed.Lies u) :
    HoldsInEveryRun ((Service.after first s).recast (Sealing.behindLinked named ℕ X N z kept)) (Limits.withLinks ⟨a, t, q, n⟩) fun h v => Good h → ∃ x ∈ (first.run h).support,
      ∃ w : ServiceView ((sealedProofs Mode Tag ℕ).withLinks (List ProofFiles)), (Y x).Serves relation right slots h budget (Opens x h) w ∧ v = { w with published := kept x w.published } := fun run h v seen g => by
  obtain ⟨x, m, u, ⟨⟨y, l⟩, w⟩, e⟩ := Recast.holdsBehind (R := fun x => ((X x).stamped (N x) named ℕ (z x)).withLinks _) (G := fun x h y => ∀ m ∈ y, Sealing.Tagged (N x) named h m) (limits := Limits.withLinks ⟨a', t, q, n⟩) (admits := (Limits.withLinks ⟨a, t, q, n⟩).admits)
    (fun | _, _, none, _, y => y | _, _, some _, _, y => keeps _ _ _ y) (fun _ => funext fun | none | some (.inl _) | some (.inr _) => rfl) (fun | _, _, _, _, none => nofun | _, _, _, _, some _ => by rintro _ ⟨⟩; exact tagged_mode ..) k run h v seen
  exact ⟨x, m, _, serves (u := u) (bridge h x m) (let ⟨_, _, _, b, _⟩ := y g; b) l (Sealing.serves (same x) (good x h) (words x) w (y g)), e⟩
/-- **And on one copy.** -/
theorem holdsAlone {honest : ∀ x, Compiler.Honest (protocol x) Q Tape R} {later : ∀ x, LinkStrategies (protocol x) Q Tape} {s : Z → Service (proofsOnly T.Mode (List ProofFiles) R)}
    (same : ∀ x m, (⟨protocol x m, (later x).links m⟩ : LinkedProtocol _ _ _) = (modes' x).linked (named m))
    (words : ∀ x m, (honest x).relation x₀ m = relation (named m).1 ∧ right' m = right (named m).1 ∧ (protocol x m).slots = slots (named m).1)
    (good : ∀ x h mode, (X x).Honest h ((N x).at ((N x).run.evaluate h) mode) mode) (bridge : ∀ h, ∀ x ∈ (first.run h).support, (Y x).Bridges (X x) (z x) h) (keeps : ∀ m tag l, a m l → a' (named.symm (m, tag)) l)
    (k : ∀ x, HoldsInEveryRun (s x) ⟨a', t, q, n⟩ fun h u => Good h → ∃ first ∈ u.published.head?, Opens x h u.commitment first.safeguardCommitment ∧ ∀ i y, u.batches[i]? = some y →
      OnFiles u.published y.2.1.1 ∧ ∃ bitCheck, KL.Passes (honest x) (later x) x₀ right' h u.commitment first y bitCheck ∧ ∀ part, (i, (), part) ∈ u.parts → part = some bitCheck) :
    HoldsInEveryRun ((Service.after first s).recast (Sealing.behind named R X N z kept)) ⟨a, t, q, n⟩ fun h v => Good h → ∃ x ∈ (first.run h).support,
      ∃ w : ServiceView (sealedProofs Mode Tag R), (Y x).ServesAlone relation right slots h (Opens x h) w ∧ v = { w with published := kept x w.published } := fun run h v seen g => by
  obtain ⟨x, m, u, ⟨y, w⟩, e⟩ := Recast.holdsBehind (R := fun x => (X x).stamped (N x) named R (z x)) (G := fun x => Sealing.Tagged (N x) named) (limits := ⟨a', t, q, n⟩) (admits := a)
    (fun _ _ _ _ y => keeps _ _ _ y) (fun _ => rfl) (fun _ _ _ _ _ => tagged_mode ..) k run h v seen
  obtain ⟨one, o, b, c⟩ := y g
  refine ⟨x, m, _, servesAlone (u := u) (bridge h x m) ⟨one, o, b, List.forall_mem_map.2 fun s e => ?_, Sealing.allPass (same x) (good x h) (words x) o w fun i s e => (c i s e).2⟩, e⟩
  obtain ⟨i, e⟩ := List.getElem?_of_mem e
  simp only [Recast.shown, Sealing.recast, Sealing.pasted, evaluate_bind, evaluate_pure]; exact (c i s e).1
end
section
variable {Z P A B R : Type} {W S : Z → Type} {modes : ∀ x, Modes (Mode × Tag) (W x) (S x) V} {X : ∀ x, Sealing (modes x)} {N : Z → Indexing Mode Tag} {z : Z → Stamp Mode} {first : RandomizedOracleAlgorithm Z} {kept : Z → List ProofFiles → P}
  {a : Mode → List ClientRequest → Prop} {a' : M → List ClientRequest → Prop} {t q n u v ε} (few : ∀ x, ((X x).stamped (N x) named R (z x)).Asks u v) (keeps : ∀ m tag l, a m l → a' (named.symm (m, tag)) l)
include few keeps
/-- **Zero knowledge**, from that of the service behind the first step, by any simulator. -/
theorem hidesLinked {s : Z → Service ((proofsOnly M (List ProofFiles) R).withLinks (List ProofFiles))} {sim : ServiceSimulator _ (Option A) (Option B)} {leak : VerifiableInference.Batch M → _} {told}
    (blind : ∀ m tag l, leak ⟨named.symm (m, tag), l⟩ = told ⟨m, l⟩) (k : ZeroKnowledgeBy sim (Service.after first s) (leakWithLinks leak) (Limits.withLinks ⟨a', t, q + t * v + u, n⟩) ε) :
    ZeroKnowledgeBy ((Sealing.behindLinked named R X N z kept).simulator sim) ((Service.after first s).recast (Sealing.behindLinked named R X N z kept)) (leakWithLinks told) (Limits.withLinks ⟨a, t, q, n⟩) ε :=
  Recast.hidesBehind (R := fun x => ((X x).stamped (N x) named R (z x)).withLinks _) (limits := Limits.withLinks ⟨a', t, q, n⟩) (admits := (Limits.withLinks ⟨a, t, q, n⟩).admits)
    (fun | _, _, none, _, y => y | _, _, some _, _, y => keeps _ _ _ y) (fun | _, _, ⟨none, _⟩ => rfl | _, _, ⟨some _, _⟩ => congrArg (PMF.map _) (blind ..)) (fun x => (few x).withLinks _) k
theorem hidesAlone {s : Z → Service (proofsOnly M (List ProofFiles) R)} {sim : ServiceSimulator _ A B} {leak : VerifiableInference.Batch M → _} {told}
    (blind : ∀ m tag l, leak ⟨named.symm (m, tag), l⟩ = told ⟨m, l⟩) (k : ZeroKnowledgeBy sim (Service.after first s) leak ⟨a', t, q + t * v + u, n⟩ ε) :
    ZeroKnowledgeBy ((Sealing.behind named R X N z kept).simulator sim) ((Service.after first s).recast (Sealing.behind named R X N z kept)) told ⟨a, t, q, n⟩ ε :=
  Recast.hidesBehind (R := fun x => (X x).stamped (N x) named R (z x)) (limits := ⟨a', t, q, n⟩) (admits := a) (fun _ _ _ _ y => keeps _ _ _ y) (fun _ _ _ => blind ..) few k
end
end Outer
end KL.Paths
