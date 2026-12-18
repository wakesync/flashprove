-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LinkRuns.lean: a service with links in every run. -/
import KL.GuardLinkWork
import FaceProof.ServiceLinksKeep
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
theorem salts_full {α : Type} {x : RandomizedOracleAlgorithm α} (free : x.QueryBound 0) {trees leaves first h r} (m : r ∈ ((withSalts x trees leaves first).run h).support) : r.2.Full first := by
  have same {β : Type} : ∀ y : RandomizedOracleAlgorithm β, y.QueryBound 0 → y.run h = lawOf y := fun y => by
    induction y with
    | done => exact fun _ => rfl
    | query => exact False.elim
    | sample _ _ ih => exact fun k => congrArg (PMF.bind _) (funext fun d => ih d (k d))
  exact fun i => (length_zeroSalts (mem_withSalts.1 (same _ (withSalts_noQuery free ..) ▸ m)).2 i).symm
/-- Files without links resolve to themselves. -/
theorem resolve_none {W S V : Type} {P : Protocol W S V} {links : P.Links} {h} (cc : Commitment × Commitment) (files : ProofFiles) (a : files.weights.head? = some 0) (b : files.safeguardWeights.head? = some 0) :
    Check.at h (P.resolve links cc files (none, none) (none, none) (none, none)) = some (files, none, none) := by
  simp only [Protocol.resolve, Check.at_bind, Check.at_liftM, Option.bind_some]
  generalize P.safeguard = optional
  cases optional <;> simp [Committed.resolve, a, b]
theorem files_mark {W S V : Type} {P : Protocol W S V} {c : P.Committers} {q names h i m} : let files := ((P.prove c q names).evaluate h i).1
    (Marked c.model.attempts m → files.weights.head? = some m) ∧ ∀ part mem, Marked (c.safeguard part mem).attempts m → files.safeguardWeights.head? = some m := by
  obtain ⟨a, b, -⟩ := prove_files (h := h) P c q names i
  refine ⟨fun k => ?_, fun part mem k => ?_⟩
  · rw [a, release_model]; exact Committed.release_mark _ _ (k _)
  · rw [b, (release_safeguard _ _).1 part mem]; exact Committed.release_mark _ _ (k _)
theorem release_commitments {W S V : Type} {P : Protocol W S V} {c : P.Committers} {h} : let made := (P.release c).evaluate h
    made.1.commitment = P.commitment h c ∧ ∀ part mem, made.2.commitment = (Committed.commit part P.randomString (c.safeguard part mem).secret (c.safeguard part mem).randomness).evaluate h :=
  ⟨by rw [release_model]; exact Committed.release_commitment .., fun part mem => by rw [(release_safeguard _ _).1 part mem]; exact Committed.release_commitment ..⟩

variable {T : ServiceTypes} {G V X R : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V} (honest : Honest protocol X Tape R) (later : LinkStrategies protocol X Tape) (x : X)
  (right : T.Mode → List Token → List Token → V → Prop) (hash : Hash)
/-- Where reports are verdicts, the one at this slot is right. -/
def RightReport {R V : Type} (reports : List R) (slot : ℕ) (right : V → Prop) : Prop := ∀ same : R = V, ∃ report ∈ reports[slot]?, right (cast same report)
/-- A batch and its bit check, beside the commitments and the files of the setup; files that begin with 1 are links. The bit check reads a verdict off every slot.
A request in the relation passes its client's check at its slot, whose verdict is right; any other gets no proof. -/
def Passes (c : Commitment) (setup : ProofFiles) (shown : Shown (proofsOnly T.Mode (List ProofFiles) R)) (bitCheck : ProofFiles × List Bytes × List R) : Prop :=
  let P := protocol shown.1; let links := later.links shown.1; let shared := shown.2.1.1; let held := besideSetup (setup.weights, setup.safeguardWeights)
  bitCheck.1 = shared ∧ shared.client = [] ∧ shared.safeguardCommitment = setup.safeguardCommitment ∧ ∃ verdicts : ℕ → V,
    Check.at hash (P.bitCheckLinked links (c, setup.safeguardCommitment) (held shared).1 (held shared).2 bitCheck.2.1 (none, none) (none, none)) = some ((List.range P.slots).map fun i => (i, verdicts i)) ∧
    ∀ request slot own, (request, slot, own) ∈ shown.2.2 → if honest.relation x shown.1 request.prompt request.output then
      (slot < P.slots ∧ RightReport bitCheck.2.2 slot (right shown.1 request.prompt request.output)) ∧ right shown.1 request.prompt request.output (verdicts slot) ∧ ∃ client ∈ own, number ((client.drop 1).take 4) = slot ∧ let files := held { shared with client }
        Check.at hash (P.checkLinked links false c request.prompt request.output files.1 files.2 (none, none) (none, none)) = some ()
    else own = none
/-- The files on the copies are those of the list. -/
def OnFiles (now : List ProofFiles) (files : ProofFiles) : Prop := ∃ one ∈ now.head?, { files with batch := [], client := [] } = one
/-- **What a service with links shows**: its start opens, every turn within the budget is served, a client's batch lies on the copies of the last link, every batch passes, and every ask gets its batch's bit check. -/
def ServesLinked (budget : LinkBudget) (Opens : Commitment → Commitment → Prop) (view : ServiceView ((proofsOnly T.Mode (List ProofFiles) R).withLinks (List ProofFiles))) : Prop :=
  ∃ setup ∈ view.published.head?, Opens view.commitment setup.safeguardCommitment ∧ view.ServedWithin budget ∧
    (∀ turn mode file own more, view.batches[turn]? = some (some mode, some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.1) ∧ ∀ i shown, view.withoutLinks.batches[i]? = some shown →
    ∃ bitCheck, Passes honest later x right hash view.commitment setup shown bitCheck ∧ ∀ part, (i, (), part) ∈ view.withoutLinks.parts → part = some bitCheck
/-- The files of one batch, by slot. -/
def Written (c : Commitment) (setup : ProofFiles) (mode : T.Mode) (requests : List ClientRequest) (slot : ℕ → ℕ) (files : ℕ → ProofFiles × Bytes) : Prop :=
  let P := protocol mode; let links := later.links mode; let held := besideSetup (setup.weights, setup.safeguardWeights); let shared := held { (files 0).1 with client := [] }
  (files 0).1.safeguardCommitment = setup.safeguardCommitment ∧ ∃ verdicts : ℕ → V,
    Check.at hash (P.bitCheckLinked links (c, setup.safeguardCommitment) shared.1 shared.2 ((List.range P.slots).map fun i => (files i).2) (none, none) (none, none)) = some ((List.range P.slots).map fun i => (i, verdicts i)) ∧
    ∀ i request, requests[i]? = some request → honest.relation x mode request.prompt request.output → slot i < P.slots ∧ (slot i < 2 ^ 32 ∧ RightReport (honest.reports x mode requests slot) (slot i) (right mode request.prompt request.output)) ∧ right mode request.prompt request.output (verdicts (slot i)) ∧
      Check.at hash (P.checkLinked links false c request.prompt request.output (held (files (slot i)).1).1 (held (files (slot i)).1).2 (none, none) (none, none)) = some ()
variable {honest later x right}
theorem linking_serves {budget} {limits : Limits T.Mode} {Opens : Hash → Commitment → Commitment → Prop} {A : T.Randomness → Prop} {B : later.Fresh → Prop} {C : ∀ mode, Tape mode → Prop} {Good : Hash → Prop}
    (a : ∀ h, ∀ r ∈ (honest.sample.run h).support, A r) (b : ∀ h, ∀ r ∈ (later.draw.run h).support, B r) (c : ∀ h mode, ∀ r ∈ ((honest.seededTape mode).run h).support, C mode r)
    (on : ∀ h r mode tape texts names, OnFiles ((honest.release honest.first x r).evaluate h).2 ((honest.prove mode x r tape texts names).evaluate h 0).1 ∧ ∀ n fresh, let now := honest.afterLink later n fresh
      OnFiles ((now.release honest.first x r).evaluate h).2 ((now.prove mode x r tape texts names).evaluate h 0).1)
    (made : ∀ h r, Good h → A r → let start := (honest.release honest.first x r).evaluate h
      ∃ setup ∈ start.2.head?, Opens h start.1 setup.safeguardCommitment ∧ ∀ mode tape requests, C mode tape → limits.admits mode requests → let texts := requests.map fun q => (q.prompt, q.output)
        Written honest later x right h start.1 setup mode requests (honest.slot tape) ((honest.prove mode x r tape texts fun _ => littleEndian 32 0).evaluate h) ∧ ∀ n fresh, B fresh →
        Written honest later x right h start.1 setup mode requests (honest.slot tape) (((honest.afterLink later n fresh).prove mode x r tape texts fun _ => littleEndian 32 0).evaluate h)) :
    HoldsInEveryRun ((honest.linkingService later x).within budget) limits.withLinks fun h view => Good h → ServesLinked honest later x right h budget (Opens h) view := fun run h view seen good => by
  let K (u : ServiceView (proofsOnly T.Mode (List ProofFiles) R)) (l : List (List ProofFiles)) (σ : (honest.linkingService later x).State) : Prop :=
    A σ.2.1 ∧ (u.commitment, u.published) = (honest.release honest.first x σ.2.1).evaluate h ∧ ((∀ now ∈ σ.1, B now.2) ∧ l.getLast? = σ.1.map fun now => (((honest.afterLink later now.1 now.2).release honest.first x σ.2.1).evaluate h).2) ∧
      List.Forall₂ (fun s t => ∀ setup ∈ u.published.head?, Passes honest later x right h u.commitment setup s t) u.batches σ.2.2 ∧ ∀ p ∈ u.parts, p.1 < σ.2.2.length ∧ p.2.2 = σ.2.2[p.1]?
  have step {P : Protocol T.Weights G V} {held : P.Committers} {prover : P.Prover} {c setup mode} {members : List (ClientRequest × Bool)} {slot names rest} {own : ℕ → ℕ × Option Bytes}
      (k : Written honest later x right h c setup mode (members.map (·.1)) slot ((P.prove held prover names).evaluate h))
      (is : ∀ i, let rel := ∃ text ∈ ((members.map (·.1)).map fun q => (q.prompt, q.output))[i]?, honest.relation x mode text.1 text.2
        (own i).1 = slot i ∧ (rel → (own i).2 = some ((P.prove held prover names).evaluate h (slot i)).1.client) ∧ (¬ rel → (own i).2 = none)) :
      let files := (P.prove held prover names).evaluate h; let shared := { (files 0).1 with client := [] }
      Passes honest later x right h c setup (Wrap.shownAt (I := proofsOnly T.Mode (List ProofFiles) R) ⟨mode, members⟩ (shared, rest) own) (shared, (List.range (protocol mode).slots).map (fun i => (files i).2), honest.reports x mode (members.map (·.1)) slot) := by
    obtain ⟨same, verdicts, read, each⟩ := k
    refine ⟨rfl, rfl, same, verdicts, read, fun request s mine m => ?_⟩
    obtain ⟨⟨⟨q, bit⟩, i⟩, mem, e⟩ := List.mem_map.1 m
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    have at' : (members.map (·.1))[i]? = some q := by rw [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 mem).1]; rfl
    obtain ⟨one, yes, no⟩ := is i
    rw [List.getElem?_map, at'] at yes no
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', show own i = (s, mine) from e'] at one yes no
    subst one
    refine (em _).elim (fun rel => (if_pos rel).mpr ?_) fun rel => (if_neg rel).mpr (no rel)
    obtain ⟨u, v, w, z⟩ := each i q at' rel
    refine ⟨⟨u, v.2⟩, w, _, yes rel, Proof.files_slot _ _ names h v.1, ?_⟩
    have := congrArg (fun f : ProofFiles => { f with client := ((P.prove held prover names).evaluate h (slot i)).1.client }) (Proof.files_shared held prover names h (slot i))
    exact this ▸ z
  obtain ⟨⟨σ, full, start, -, batches, parts⟩, lies⟩ := Links.within_keeps (honest.linkingService later x) budget limits limits.batches h K (fun c l s => OnFiles (l.getD c.2) s.2.1.1)
    (fun s m₀ => by
      obtain ⟨y, m, e⟩ := Proof.mem_bind m₀; obtain rfl := Proof.mem_done e; clear m₀
      obtain ⟨r, drawn, m⟩ := Proof.mem_bind m; (replace m := Proof.mem_step m; obtain rfl := Proof.mem_done m)
      exact ⟨a h r drawn, rfl, ⟨nofun, rfl⟩, .nil, nofun⟩)
    (fun _ _ _ _ _ k => k)
    (fun u l ⟨now, r, bitChecks⟩ ⟨mode, members⟩ ⟨full, start, fresh, batches, parts⟩ ok s m₀ => by
      obtain ⟨setup, mem, -, serve⟩ := made h r good full
      have grow {s t} (k : Passes honest later x right h u.commitment setup s t) : K { u with batches := u.batches ++ [s] } l (now, r, bitChecks ++ [t]) :=
        ⟨full, start, fresh, List.rel_append batches (.cons (fun _ e => Option.mem_unique (show setup ∈ (u.commitment, u.published).2.head? from start ▸ mem) e ▸ k) .nil), fun p m =>
          ⟨(parts p m).1.trans_le (by simp), (parts p m).2.trans (List.getElem?_append_left (parts p m).1).symm⟩⟩
      have here mode tape texts names := (on h r mode tape texts names).1
      rw [← start] at serve here
      obtain ⟨y, m, e⟩ := Proof.mem_bind m₀; obtain rfl := Proof.mem_done e; clear m₀
      rcases now with _ | ⟨n, f⟩ <;> obtain ⟨tape, drawn, m⟩ := Proof.mem_bind m <;> (replace m := Proof.mem_step m; obtain rfl := Proof.mem_done m)
      exacts [⟨grow (step (serve mode tape _ (c h mode tape drawn) ok).1 fun _ => ⟨rfl, fun k => if_pos k, fun k => if_neg k⟩), fresh.2 ▸ here ..⟩, ⟨grow (step ((serve mode tape _ (c h mode tape drawn) ok).2 n f (fresh.1 _ rfl)) fun _ => ⟨rfl, fun k => if_pos k, fun k => if_neg k⟩), fresh.2 ▸ (on h r ..).2 n f⟩])
    (fun u l ⟨now, r, bitChecks⟩ i ask ⟨full, start, fresh, batches, parts⟩ lt s m₀ => by
      obtain ⟨y, m, e⟩ := Proof.mem_bind m₀; obtain rfl := Proof.mem_done e; clear m₀; obtain rfl := Proof.mem_done m
      exact ⟨full, start, fresh, batches, fun p m => (List.mem_append.1 m).elim (parts p) fun e => List.mem_singleton.1 e ▸ ⟨batches.length_eq ▸ lt, rfl⟩⟩)
    (fun u l ⟨now, r, bitChecks⟩ ⟨full, start, fresh, batches, parts⟩ _ s m₀ => by
      obtain ⟨y, m, e⟩ := Proof.mem_bind m₀; obtain rfl := Proof.mem_done e; clear m₀
      obtain ⟨f, drawn, m⟩ := Proof.mem_bind m; (replace m := Proof.mem_step m; obtain rfl := Proof.mem_done m)
      exact ⟨full, start, ⟨by rintro _ ⟨⟩; exact b h f drawn, List.getLast?_concat⟩, batches, parts⟩) run view seen
  obtain ⟨setup, mem, opens, -⟩ := made h _ good full
  rw [← start] at mem opens
  have served := Links.served _ run h view seen
  refine ⟨setup, mem, opens, served, fun turn mode file own more e => ?_, fun i shown e => ?_⟩
  · obtain ⟨s, u, k⟩ | k := lies turn _ e
    · cases (Prod.mk.inj (Prod.mk.inj u).2).1; exact k
    have := served turn _ e
    split at this
    exacts [absurd (this.2 own (.head _)) (by rw [k own (.head _)]; nofun), nomatch this]
  obtain ⟨bitCheck, kept, k⟩ := Proof.forall₂_at batches e
  exact ⟨bitCheck, k setup mem, fun part m => (parts _ m).2.trans kept⟩
end KL
