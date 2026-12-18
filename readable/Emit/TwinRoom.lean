-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of a room as a closed same-weights description. -/
import Direct.HonestTwin
import Direct.RoomKey
import Direct.Roster
import Direct.TwinSame
import Emit.Emitted
import Top.PublishedTwin
noncomputable section
open scoped Proofs.Conditions
set_option backward.isDefEq.respectTransparency.types false
namespace Readable
open KL KL.Klv Direct Twinned Statements
theorem Roll.Snug.liesIn {T : Papers} {L} (s : Roll.Snug T L) : liesIn L.toLayout T.model.shape ∧ (L.tidy.isEmpty ∨ L.lineup matches .menu ..) :=
  ⟨decide_eq_true ⟨s.word ▸ rfl, List.forall_mem_map.2 fun E m x u => let ⟨u, k⟩ := List.mem_filter.1 u
    (of_decide_eq_true ((s.fits E m x u).1 (of_decide_eq_true k))).imp_right decide_eq_true⟩, s.tidy.imp_left List.isEmpty_iff.2⟩
theorem map_ok {f : Key → Key} {a : Except String Key} {y} (e : a.map f = .ok y) : ∃ x, a = .ok x ∧ f x = y := by cases a <;> cases e; exact ⟨_, rfl, rfl⟩
namespace Room
variable (r : Room) (R : Rooted) (files : ℕ → ByteArray) (K J : Key)
def twinned : Twinned := ⟨R.symbols, J.safeguard.commit, J.safeguard.link, J.batch, "root: form of the weights, laid as ".toUTF8.toList, r.laidAs J.safeguard false,
  proofNamed files R.number (J.safeguard.alone.digest files), J.digest files ++ freePart files R.number 1⟩
/-- The root's number isn't the safeguard's. -/
def parts : Bool := R.number < 2 ^ 64 ∧ r.safeguard < 2 ^ 64 ∧ R.number ≠ r.safeguard
/-- **What the twin J owes** beside key 0 of a description. -/
structure Beside (V : ParsedVerifierDescription) (H A) : Prop where
  key : r.key files = .ok K ∧ K.Formed (r.labels files K) r.setup ∧ K.Runs (r.labels files K) H A ∧ (K.kept (r.labels files K) H).formedOnce
  is : (V.contents 0).schedules = K.papers (r.labels files K) H A ∧ (V.contents 0).layout = r.setup
  once : (∀ law ∈ (A.once false).laws, .format ∉ law.gives.debts) ∧ ∀ l, (H.once false l).last = []
  certs : Certificates ∧ A.certs = listedCerts
  expands : R ∈ r.root ∧ r.twin R K = .ok J ∧ J.small ∧ J.hides ∧ J.safeguard.Sized ∧ J.safeguard.Rare
  laid : liesIn r.setup.toLayout (K.slim (r.labels files K)).model.shape ∧ (r.setup.tidy.isEmpty ∨ r.setup.lineup matches .menu ..)
  named : r.parts R
variable {r R files K J V H A} (b : r.Beside R files K J V H A)
theorem twinning_ok (m : R ∈ r.root) (k : r.key files = .ok K) (e : r.twin R K = .ok J) : r.twinning files = .ok (J, r.twinLabels files R K J) := by
  rw [twinning, Option.mem_def.1 m, k]; show r.twin R K >>= _ = _; rw [e]; rfl
/-- All weights, each with the reference matrices that match them. -/
def _root_.Proofs.ClosedTwin.matching {V} (t : Proofs.ClosedTwin V) : Set t.E.iop.Secrets := {y | ∃ w : V.iop.Weights, w.1 = y.1.1 ∧ t.E.Matches w (arrayOf y.2.1)}
open Proofs Proofs.Twins in open scoped Classical in
theorem matching_served [Final.Intake] (pp : ProverParams) : let t := pp.sameWeights.2
    (pp.providers t.matching).Nonempty ∧ ∀ w : pp.sameWeights.1.iop.Weights, ∃ y ∈ t.matching, y.1 = ⟨w.1, trivial⟩ := by
  obtain ⟨passes, -⟩ := plans pp; obtain ⟨_, m⟩ := Option.isSome_iff_exists.1 pp.modelPasses
  obtain ⟨accepted, unfixed, -⟩ := Front.plans_give (reads pp.toSameWeightsParameters).1.is m
  let V := pp.sameWeights.1; let E := pp.sameWeights.2.E
  obtain ⟨-, ⟨g⟩, some, setup⟩ := Proved.witnessesExist V _ accepted
  obtain ⟨w₀⟩ := some unfixed; obtain ⟨setup, described⟩ := setup ⟨w₀⟩
  let weights (a : E.iop.Weights) : V.iop.Weights := if h : ∃ w : V.iop.Weights, w.1 = a.1 then h.choose else w₀
  refine ⟨⟨_, _, ⟨.univ, setup, by rw [described]; exact passes, weights, 0, 0, congrFun described, fun y ⟨w, e, k⟩ => ?_, rfl⟩, rfl⟩, fun w => ?_⟩
  · have found : ∃ v : V.iop.Weights, v.1 = y.1.1 := ⟨w, e⟩
    rw [show weights y.1 = w from (dif_pos found).trans (Subtype.ext (found.choose_spec.trans e.symm))]
    exact ⟨⟨g, trivial⟩, congrArg arrayOf e, k⟩
  · obtain ⟨matrix, tied⟩ := (Proved.masterMatricesExist (⟨E, _, _, passes⟩ : SameWeightsProverDescription V _)).1 w
    exact ⟨(⟨w.1, trivial⟩, ⟨matrix, trivial⟩), ⟨w, rfl, tied⟩, rfl⟩
namespace Beside
attribute [local irreducible] laidAs proofNamed indexNamed Key.digest freePart
include b
theorem expanded : (∃ f, r.inputs.texts.map (·.modelFrame) = .ok f ∧ (r.twinned R files J).Expanded K f r.inputs.choices) ∧ (r.twinned R files J).key K = J ∧ K.terms = r.inputs.terms := by
  obtain ⟨_, k, rfl⟩ := map_ok b.key.1; obtain ⟨_, e, rfl⟩ := map_ok b.expands.2.1; obtain ⟨T, o⟩ := key_opened k
  have := Twinned.expanded o.texts (by rw [shown, o.is]; split <;> rfl) e
  exact ⟨⟨_, congrArg _ o.texts, (this ..).1⟩, (this ..).2, by rw [shown, o.is]; split <;> rfl⟩
theorem valid : let t := r.twinned R files J; let N := r.labels files K
    t.Passes K N H A r.setup ∧ (t.key K).Budgeted (Twinned.picks H) ∧ (t.key K).Sees (t.labels N) := by
  obtain ⟨⟨_, -, e⟩, is, terms⟩ := b.expanded; obtain ⟨-, f, p, -⟩ := b.key
  refine e.passes f.tidy.weights p f.tidy (b.certs.2 ▸ (b.certs.1 { K.slim (r.labels files K) with kinds := _, index.far := _ } ⟨List.prefix_rfl, f.listed.2.1, f.listed.2.2, rfl⟩).1) f.coded b.once.1 f.budget (is ▸ b.expands.2.2.1 :) (is ▸ b.expands.2.2.2.2 :) ⟨b.laid, by dsimp only [twinned]; decide +kernel, ?_⟩
  rw [is, terms]; show r.laidAs _ _ = _; unfold laidAs; rfl
theorem passes : (r.twinned R files J).Passes K (r.labels files K) H A (V.contents 0).layout := b.is.2 ▸ b.valid.1
def closed (x : ByteArray) : Proofs.ClosedTwin V := b.passes.closed b.is.1 x
variable (x : ByteArray)
theorem whole (d) : ((b.closed x).protocol d).compared = none := Passes.compared ..
/-- **The verifier holds the text's steps.** -/
theorem kept : let t := b.closed x; let T := (V.contents 0).schedules; let k := J.kept (r.twinLabels files R K J) {}
    (∃ A ∈ t.contents.ahead T (V.contents 0).layout false (), k = keptOf (t.contents.on T false) A) ∧ k.formedOnce ∧ t.contents.papers.guard.part.near = none := by
  have := b.passes.kept b.is.1 x b.key.2.2.2 index_ne
  rwa [Key.kept_picks rfl, b.expanded.2.1] at this
/-- **The IOP is the text's.** -/
theorem iop_eq (d) : let S := (b.closed x).protocol d; let I := S.toKeyed.under ((Proofs.Core.Honest.ownLabels V).withReference S.publishedSeparators); let read := tensorsOf (r.setup.laid.headD [])
    (⟨I.iop, I.weights, I.safeguard⟩ : Σ P : HolographicProtocol, (P.Weights → Tensors) × (P.Safeguard → Tensors)) =
      ⟨twinIop (J.seen.twinParameters ((r.twinLabels files R K J).free (fun _ => True) (fun _ => True) x)) (), (read <| arrayOf ·.1), (read <| arrayOf ·.1)⟩ := by
  have := b.passes.iop_eq b.is.1 x d b.valid.2.2
  rw [← b.is.2]; rw [b.expanded.2.1] at this; refine .trans ?_ this
  exact Sigma.ext (Proofs.Picked.withFrames_self (b.closed x).E.iop rfl rfl rfl rfl (fun _ => rfl) nofun) .rfl
omit x in
theorem twinning : r.twinning files = .ok (J, r.twinLabels files R K J) := twinning_ok b.expands.1 b.key.1 b.expands.2.1
/-- Room.Twins, for each room with this twin. -/
theorem twins {r' : Room} (same : r'.twinning files = r.twinning files) (K K') (R) (m : R ∈ r'.root) (k : r'.key files = .ok K) (e : r'.twin R K = .ok K') : let t := b.closed x; let T := (V.contents 0).schedules
    ∃ A ∈ t.contents.ahead T (V.contents 0).layout false (), K'.kept (r'.twinLabels files R K K') {} = keptOf (t.contents.on T false) A := by
  obtain ⟨rfl, u⟩ := Prod.mk.inj (Except.ok.inj ((twinning_ok m k e).symm.trans (same.trans b.twinning))); rw [u]; exact (b.kept x).1
omit x in
theorem verifier : twinVerifierOf r files = Proofs.ClosedTwin.runTwinKeyed (J.kept (r.twinLabels files R K J) {}) := by unfold twinVerifierOf; rw [b.twinning]; rfl
omit x in
/-- **So is the protocol**, with any domain and provers. -/
theorem protocol (d) : let S := (b.closed .empty).protocol d; let I := S.toKeyed.under ((Proofs.Core.Honest.ownLabels V).withReference S.publishedSeparators); let read := tensorsOf (r.setup.laid.headD [])
    ∀ domain provers, ∃ y : ExpandedTwin r files, ∀ {α : Type 1} (f : ∀ P : HolographicProtocol, (P.Weights → Tensors) → (P.Safeguard → Tensors) → Set P.Secrets → Set (JoiningProvers P) → α),
      f (y.key.comparison y.labels) (read <| arrayOf ·.1) (read <| arrayOf ·.1) y.domain y.provers = f I.iop I.weights I.safeguard domain provers := by
  intro S I
  have e : (⟨I.iop, I.weights, I.safeguard⟩ : Σ P : HolographicProtocol, (P.Weights → Tensors) × (P.Safeguard → Tensors)) = _ := b.iop_eq .empty d
  clear_value I; cases I; cases e
  exact fun domain provers => ⟨⟨_, _, b.twinning, domain, provers⟩, fun _ => rfl⟩
theorem reference : let C := J.safeguard; (b.closed x).E.reference =
    ⟨"root: form of the weights, laid as ".toUTF8.toList ++ r.laidAs C false, C.code R.symbols, C.rows + C.spare, C.tails, ((r.setup.only .weight).headD []).filter (·.n.kind = .weight)⟩ := by
  rw [← b.is.2]; have := b.expanded.2.1; generalize e : J.safeguard = C; rw [← this] at e; subst e
  exact congrArg (fun C => ReferenceFormat.mk (_ ++ r.laidAs (Key.safeguard C) false) _ _ _ _) this.symm
/-- **Plans serve it**, beside those of the key. -/
theorem serves (d) {y : ProverDescription} (lends : K.Lends (r.labels files K) H A (y.programs 0)) : ∃ Z n, ((b.closed x).protocol d).proofs (y, Z) = some n ∧ J.proofs ≤ n ∧
    (r.twinned R files J).Speaks K (r.labels files K) H A r.inputs.choices Z := by
  obtain ⟨⟨_, -, e⟩, is, -⟩ := b.expanded; obtain ⟨p, budget, -⟩ := b.valid; obtain ⟨-, f, -⟩ := b.key; obtain ⟨a, c, g⟩ := of_decide_eq_true b.named
  obtain ⟨_, _, w, ⟨z⟩, u, vows, same⟩ := lends
  obtain ⟨Z, k, v, said⟩ := p.toPlain.plans e f.coded (fun l => b.once.2 l ▸ List.nil_sublist _) (e.formed f.tidy.weights).2.1 p.toRuns (is ▸ b.expands.2.2.2.1 :) budget w z u vows
  replace k := k (Proofs.Front.used d y V 0) (by rw [same, Proofs.Front.used]; split <;> rfl) (by rw [same, Proofs.Front.used]; split <;> rfl)
  refine ⟨Z, _, if_pos (Passes.plans _ _ x (y := (y, Z)) (decide_eq_true ⟨⟨by simp [twinned], length_batch, digest_ne⟩, ⟨by rw [length_proof]; unfold twinned proofNamed; simp, (g <| proofNamed_inj a c ·)⟩, fun m => ?_⟩) k.1 v.1 v.2), by erw [Passes.joint]; exact (congrArg Key.proofs is).ge.trans k.2, said⟩
  exact absurd (List.prefix_of_prefix_length_le (((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)) m (by dsimp only [twinned]; decide +kernel)) (by dsimp only [twinned]; decide +kernel)
/-- A root matches weights if it holds the same matrix. -/
theorem matches_iff (w) (m : (b.closed x).E.iop.Safeguard) : (b.closed x).E.Matches w (arrayOf m.1) ↔ arrayOf w.1 = arrayOf m.1 := by
  have e : (b.closed x).E.pairs = Twinned.pairs K := rfl
  unfold SameWeightsVerifierDescription.Matches; rw [e]
  refine List.forall_mem_singleton.trans ⟨fun h => funext fun l => ?_, fun h _ _ => congrFun h _⟩
  let shape g T := let F := formatOf T g ⊤; [F.columns - 1, F.rows - 1]; let C := K.weights; let s := [C.columns + C.tails - C.tails - 1, C.rows + C.spare - 1]
  have u : shape false _ = s := congrArg _ b.is.1
  have v : shape true _ = s := (congrArg _ (b.passes.joint b.is.1 x)).trans (congrArg (fun n => [_, C.rows + C.spare - n - 1]) b.key.2.1.spans.2.1)
  by_cases k : List.Forall₂ (· ≤ ·) l s
  · obtain ⟨i, _, p, k', rfl⟩ := List.forall₂_cons_right_iff.1 k; obtain ⟨j, _, q, ⟨⟩, rfl⟩ := List.forall₂_cons_right_iff.1 k'
    simpa [-add_tsub_cancel_right, -Nat.add_sub_cancel, var, C, (min_eq_left p :), (min_eq_left q :)] using h (fun y => min (if y.name = 0 then i else j) y.top) fun _ => min_le_right ..
  · exact (if_neg (u ▸ k :)).trans (if_neg (v ▸ k :)).symm
omit b
variable {c : Proofs.Closed} (b : r.Beside R files K J c.V H A)
open Proofs.Closed in
/-- All matching pairs have a prover, and all weights a pair. -/
theorem provers [c.Whole] (lends : K.Lends (r.labels files K) H A (c.prover.programs 0)) : let t := b.closed x; let S := t.protocol c.files
    ∃ Z, (∃ n, S.proofs (c.prover, Z) = some n ∧ J.proofs ≤ n) ∧
      (S.provers (c.prover, Z) t.matching).Nonempty ∧ (∀ w, ∃ y ∈ t.matching, S.weights y.1 = c.protocol.weights w) ∧ (r.twinned R files J).Speaks K (r.labels files K) H A r.inputs.choices Z := by
  obtain ⟨Z, n, plans, le, said⟩ := b.serves x c.files lends
  obtain ⟨⟨_, y, m, -⟩, all⟩ := letI := intake fun _ => c; matching_served
    ⟨⟨⟨Proofs.Closed.checked (fun _ => c) 0, c.protocol.publishedSeparators⟩, ⟨_, b.closed x⟩, _, if_pos (chosen (fun _ => c) 0), default⟩, (c.prover, Z), Option.isSome_of_eq_some (hasBound (fun _ => c) 0), n, plans⟩
  exact ⟨Z, ⟨n, plans, le⟩, ⟨y, m⟩, fun w => let ⟨y, k, e⟩ := all w; ⟨y, k, by cases y; cases e; rfl⟩, said⟩
end Beside
/-- Both rooms lay the weights alike. -/
def LaidLike (r r' : Room) : Prop := r.inputs.texts.map (·.modelFrame) = r'.inputs.texts.map (·.modelFrame) ∧ r.setup.only .weight = r'.setup.only .weight ∧ ∀ C, r.laidAs C false = r'.laidAs C false
/-- The test for functions in integers. -/
structure Shares (r r' : Room) : Prop where
  (fits : r.inputs.fits ∧ r'.inputs.fits) (model : r.inputs.model.map (·.alone) = r'.inputs.model.map (·.alone)) (ends : r.laid = r'.laid)
  drawn : let f (x : Inputs) := Bridge.drawing x.terms.toManner x.lineup; f r.inputs = f r'.inputs
theorem only_eq (M : Model) : (@laidOut M).only .weight = (@laidOut M.alone).only .weight := by
  have k (M : Model) : (@laidOut M).only .weight = [modelLaid.filter (·.n.kind = .weight)] := congrArg ([·]) ((List.filter_append ..).trans (List.append_nil _))
  rw [k, k, show @modelLaid M = @modelLaid M.alone by kern]
variable {r' : Room} (h : r.Shares r')
include h
theorem Shares.same : r.LaidLike r' := by
  obtain ⟨M, m, -⟩ := (Option.any_eq_true ..).1 h.fits.1; obtain ⟨M', m', -⟩ := (Option.any_eq_true ..).1 h.fits.2
  have e : M.alone = M'.alone := by have := h.model; rw [m, m'] at this; exact Option.some.inj this
  obtain ⟨_, t⟩ := Inputs.texts_model m; obtain ⟨_, t'⟩ := Inputs.texts_model m'
  have a : r.setup = ⟨@laidOut M, r.inputs.lineup⟩ := by rw [setup, t]; rfl
  have a' : r'.setup = ⟨@laidOut M', r'.inputs.lineup⟩ := by rw [setup, t']; rfl
  have o := (only_eq M).trans (e ▸ (only_eq M').symm)
  refine ⟨by rw [t, t']; exact congrArg (Except.ok ·.1) (M.once_eq.1.trans (e ▸ M'.once_eq.1.symm)), by rw [a, a', o], fun C => ?_⟩
  simp only [laidAs, Bridge.Setup.reading, Bridge.Layout.bytes, a, a', o, Bool.false_eq_true, if_false, if_true, show ∀ M, (@laidOut M).word = [] from fun _ => rfl, show Bridge.drawing .. = _ from h.drawn]
omit h in
/-- **One root** for both. -/
theorem LaidLike.reference (h : r.LaidLike r') {files' K' J' V' H' A'} (b' : r'.Beside R files' K' J' V' H' A') (x y) : (b.closed x).E.reference = (b'.closed y).E.reference := by
  obtain ⟨u, v, z⟩ := h; obtain ⟨⟨_, t, e⟩, is, -⟩ := b.expanded; obtain ⟨⟨_, t', e'⟩, is', -⟩ := b'.expanded
  cases t.symm.trans (u.trans t')
  rw [b.reference, b'.reference, v, z, ← is, ← is', Twinned.key, Twinned.key, e.framed, e'.framed, laidAs, laidAs]; rfl
end Room
namespace Roster
/-- **What a set owes for its twin**: closed tests. -/
structure HasRoot (S : Roster) (R : Rooted) (proofs := 18990) : Prop where
  named : let r := S.room 0; r.root = some R ∧ r.parts R
  expands : let x := (S.room 0).inputs; ∀ passes, ∃ K J, key x passes = .ok K ∧ twinKey x K.weights R.symbols x.choices = .ok J ∧ (J.small ∧ proofs ≤ J.proofs) ∧ J.hides ∧ J.safeguard.Sized ∧ J.safeguard.Rare
variable {S : Roster} {R files proofs} (b : S.Built files)
theorem HasRoot.shown (h : S.HasRoot R proofs) : let x := (S.room 0).inputs
    ∃ J, twinKey x (b.key 0).weights R.symbols x.choices = .ok J ∧ (J.small ∧ proofs ≤ J.proofs) ∧ J.hides ∧ J.safeguard.Sized ∧ J.safeguard.Rare := by
  obtain ⟨K, J, k, e, n⟩ := h.expands (Program.compiles files)
  rw [← Except.ok.inj ((congrArg (Except.map _) k).symm.trans (b.expands 0)), Room.shown]; split; swap; · exact ⟨J, e, n⟩
  obtain ⟨_, t, e⟩ := except_ok e; obtain ⟨_, u, e⟩ := except_ok e; obtain ⟨_, v, e⟩ := except_ok e; obtain ⟨_, x, ⟨⟩⟩ := except_ok e
  exact ⟨_, by simp only [twinKey, t, u, v, x, bind, Except.bind]; rfl, by
    simpa only [Key.hides, Committed.hides, Key.small, Key.proofs, List.forall_mem_cons] using! n⟩
theorem HasRoot.beside (h : S.HasRoot R proofs) : let v := b.variant files 0; ∃ J, (S.room 0).Beside R files v.key J b.closed.V v.picks v.asides :=
  let ⟨J, e, n⟩ := h.shown b
  ⟨{ J with kinds := listedKinds }, ⟨b.expands 0, (b.formed 0).1, (b.valid 0).1.passes.toRuns, (b.valid 0).1.fits.2⟩, ⟨rfl, rfl⟩, ⟨List.forall_mem_singleton.2 oneOf_plain, fun _ => rfl⟩,
    ⟨b.certs, rfl⟩, ⟨h.named.1, congrArg (Except.map _) e, n.imp_left And.left⟩, (b.formed 0).2.1.liesIn, h.named.2⟩
theorem HasRoot.counted (h : S.HasRoot R proofs) : proofs ≤ (h.beside b).choose.proofs := by
  obtain ⟨J, e, n⟩ := h.shown b
  rw [Except.ok.inj ((h.beside b).choose_spec.expands.2.1.symm.trans (congrArg (Except.map _) e))]; exact n.1.2
include b
attribute [local irreducible] Room.labels Room.setup Room.laidAs in
theorem Built.twinsAlike {i} : let r := S.room i; let r' := S.room 0; r.LaidLike r' → (b.key i).weights = (b.key 0).weights → r.root = r'.root →
    (∀ a ∈ ["twin", "root", "root-link"], r.inputs.choices a = r'.inputs.choices a) → r.twinning files = r'.twinning files := by
  intro r r' ⟨u, _, z⟩ y root s
  have n g := Named.mk.inj (congrFun₂ (b.alike i).1 g ⊤)
  have f (r : Room) K : (r.labels files K).files = files := by unfold Room.labels; rfl
  have c R J : r.twinLabels files R (b.key i) J = r'.twinLabels files R (b.key 0) J := by
    unfold Room.twinLabels; dsimp only; erw [z, (n false).1, (n false).2.1, funext (n · |>.2.2.1), f, f]; rfl
  obtain ⟨_, k, -⟩ := map_ok (b.expands i); obtain ⟨_, k', -⟩ := map_ok (b.expands 0)
  obtain ⟨T, t, -⟩ := except_ok k; obtain ⟨_, t', -⟩ := except_ok k'; rw [t, t'] at u; simp only [List.forall_mem_cons] at s
  simp only [Room.twinning, root, r, r', b.expands, Room.twin, twinKey, t, t', s, y, c, bind, Except.bind, show T.modelFrame = _ from Except.ok.inj u]
/-- **Rooms that are alike write the same twin.** -/
theorem Built.twinning {i} : let r := S.room i; let r' := S.room 0; r.inputs.fits → r'.inputs.fits → r.Like r' → r.root = r'.root →
    (∀ a ∈ ["twin", "root", "root-link"], r.inputs.choices a = r'.inputs.choices a) → r.twinning files = r'.twinning files := by
  intro r r' a a' l
  obtain ⟨M, m, -⟩ := (Option.any_eq_true ..).1 a; obtain ⟨M', m', -⟩ := (Option.any_eq_true ..).1 a'
  have once : M.once = M'.once := by have := l.model; rw [m, m'] at this; exact Option.some.inj this
  have alone : M.alone = M'.alone := by rw [Model.alone, once]
  have q : r.inputs.terms.toManner = r'.inputs.terms.toManner := Inputs.terms_model m ▸ Inputs.terms_model m' ▸ congrArg (·.terms.toManner) once
  obtain ⟨_, k, e⟩ := map_ok (b.expands i); obtain ⟨_, k', e'⟩ := map_ok (b.expands 0)
  refine b.twinsAlike (Room.Shares.same ⟨⟨a, a'⟩, by rw [m, m']; exact congrArg some alone, congrArg (·.2) l.labels, (congrArg (Bridge.drawing · _) q).trans l.lineup.2.1⟩) ?_
  rw [← e, ← e', Room.shown_plain a, Room.shown_plain a']
  exact (Inputs.weights_eq m m' k k' alone (fun a u => l.choices a (List.mem_append_left ["guard", "guard-link"] u)) l.files.1 :)
end Roster
end Readable
