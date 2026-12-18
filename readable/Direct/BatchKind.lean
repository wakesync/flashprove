-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A key whose batch runs a function in stages: what soundness and completeness need of it. -/
import Direct.Keyed
import Direct.BatchDoorText
import Prover.Texts
import Direct.BatchWeights
import Direct.OutputWhole
import Direct.IndexStart
import Direct.BookingLaid
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Spec Direct Roll Model
/-- What m returns, if it doesn't throw. -/
def RunsTo {α} (m : P α) (p : α → Prop) : Prop := ∀ s a t, m s = .ok a t → p a
namespace RunsTo
variable {α β : Type} {m : P α} {f : α → P β} {p : α → Prop} {q : β → Prop} {c : Prop}
theorem bind (h : RunsTo m p) (g : ∀ a, p a → RunsTo (f a) q) : RunsTo (m >>= f) q := fun _ _ _ e =>
  let ⟨a, _, u, v⟩ := ok_bind.1 e; g a (h _ _ _ u) _ _ _ v
theorem pure {a} (h : p a) : RunsTo (pure a) p := fun _ _ _ e => (ok_pure.1 e).1 ▸ h
theorem right (g : ∀ a, RunsTo (f a) q) : RunsTo (m >>= f) q := bind (p := ⊤) (fun _ _ _ _ => trivial) fun a _ => g a
theorem left (h : RunsTo m fun _ => c) : RunsTo (m >>= f) fun _ => c := h.bind fun _ a _ _ _ _ => a
theorem require {b why} : RunsTo (require b why) fun _ => b := fun _ _ _ e => (ok_require.1 e).1
end RunsTo
def Committed.On (C : Committed) (f : Frame) : Prop := ∃ a b,
  C = ⟨f.cards * f.rows.sum, 0, f.length, f.randomness, padStartOf f.randomness, f.n, f.copy.n, a, b⟩
theorem Committed.On.starts [Setting] {K : Key} {f g N p future Fits} (a : K.weights.On f) (b : K.safeguard.On g) (some : K.batch.index.isSome) :
    let X := K.listing.batchGiven N p future Fits; Setting.shown = {i | i ∈ X.shown} → Setting.words = {q | q ∈ X.words} →
    Direct.Starts f.copy 1 ∧ Direct.Starts g.copy 8 ∧ indexZ ∈ Setting.shown := fun shown words => by
  obtain ⟨_, u⟩ := Option.isSome_iff_exists.1 some; obtain ⟨_, _, a⟩ := a; obtain ⟨_, _, b⟩ := b
  simp [Direct.Starts, shown, words, Key.batchGiven, Key.listing, u, a, b, givenAns, givenZ, KL.given, guardAns, guardZ, guardWord, Frame.copy]
/-- How the weights are committed, and what else differs between functions. -/
class Stored where (frame : Frame) (width limbs : ℕ) (narrow : ℕ) (advice : Bool) (copyAlong : ℕ)
@[reducible] instance [Model] : Stored := let p := batchParameters 0 0; ⟨modelFrame, 512, 1, p.narrow, false, p.copyAlong⟩
open Stored (frame width limbs)
variable (seating : P Seating) (body : [Seating] → (String → Own) → F (List OwnCheck)) (file : ℕ)
section
variable [M : Outline] [W : Stored]
/-- The run ahead of finish. -/
abbrev batchRun : P (List Own) :=
  checkedByReaders (proveBatch (frame.copy.stack 1 width) (guardFrame.copy.stack 8 guardWidth) (startIndex file) seating @body file none limbs)
/-- **The key's batch is this text**, with or without its circuit. -/
structure Key.Batched (K : Key) (passes : Program → Bool) (p : Parameters) (choices : Choices) : Prop where
  expands : Text.expand ⟨p, batchRun seating @body file >>= finishBatch⟩ choices = .ok K.batch ∧ (p.direct ∨ passes K.batch)
  parameters : (p.cards = M.cards ∧ p.folds = 1) ∧ p.owns = M.terms.keys.length ∧ p.delegates
  plain : p.share = 0 ∧ p.forms = []
  (weights : K.weights.On frame) (safeguard : K.safeguard.On guardFrame) (terms : K.terms = M.terms)
  (verdicts : K.verdicts = Readable.verdicts) (slots : K.slots = K.batch.own.head!.shape.prod) (kinds : K.kinds = K.batch.kinds)
/-- The readers' arrays, for requests with these names and rows. -/
def ownOn [Outline] (names rows : Axes) (parts := 1) : List (String × Own) := @ownArrays _ { alone with names, rows, parts }
abbrev Receiving := (Bool → Array ℕ) → Bool → ℕ → List ℕ → (ℕ → ℕ → Direct.F) → Direct.F
def Seating.V.Like [Setting] [M : Outline] (Q : Seating.V) (names rows : Axes) (recv : Receiving) (n := 1) : Prop := Q.names = names ∧ Q.rows = rows ∧ Q.parts = n ∧
  ∀ t, ∀ s < M.slots, ∀ is, InBox is (sizes names) → Q.received t s is = recv Setting.layout t s is
end
attribute [local instance] books
/-- **The function's stages are the job's rules.** -/
structure BatchKind [M : Model] (names rows : Axes) (recv : Receiving) (L : Bridge.Setup) (J : Roll.Job) (x : Inputs) : Prop where
  (laid : L.toLayout = laidOut) (fit : modelFits ∧ guardFits) (bare : ∀ y ∈ stock.flatten, Bare (y.rows ++ y.columns))
  named : ∀ q ∈ booking, q.2.1.kind = .weight → (q.1, q.2.1, q.2.2.map Readable.volume) ∈ weightNames
  even : M.terms.prompted.isSome → 2 ∣ M.slots
  seats : RunsTo seating fun Q => Q.names = names ∧ Q.rows = rows ∧ Q.parts = 1
  twins : ∀ [Setting], ∃ sv bv, ∃ mv : Seating.V → _, ∃ start : Stages.V → Stages.V, (∀ ω, den ω seating sv ∧ den ω @body bv) ∧ Functions x M sv mv start ∧
    (∀ S, ∃ a b, start S = { S with widest := a, lastMasks := b }) ∧ (∀ Q own d S, bv Q own d S = stages.V Q (mv Q) own d (start S)) ∧
    ∀ m, Setting.layout = J.lay m → Makes sv fun Q => Q.Like names rows recv ∧ ∃ G T promised, Hears Q G T ∧
      SchedulesBy { J.b with data := J.b.data ++ J.E m } promised G T (mv Q) ∧ ∀ W, J.H.promised.Hold W → promised.Hold W
theorem BatchKind.read [Model] {seating} {body : [Seating] → _} {names rows recv L J x} (kind : BatchKind seating @body names rows recv L J x) :
    weightsAt L = weightsIn ∧ guardAt L = guardIn := by unfold weightsAt guardAt; rw [kind.laid]; exact ⟨rfl, funext guard_both⟩
/-- The batch's text is batchOf at this model. -/
def Inputs.Runs [M : Outline] [W : Stored] (x : Inputs) : Prop := x.terms = M.terms ∧ ∃ q w l, ∀ T, x.texts = .ok T →
  T.batch = ⟨{ W, batchParameters M.cards q w l with owns := M.terms.keys.length }, batchRun seating @body x.batchFile >>= finishBatch⟩ ∧
  T.modelFrame = frame ∧ T.guardFrame = guardFrame ∧ T.verdicts = verdicts
def Inputs.Kinded (x : Inputs) (L : Bridge.Setup) (J : Roll.Job) : Prop :=
  ∃ (_ : Model) (seating : _) (body : [Seating] → _), x.Runs seating @body ∧ ∃ names rows recv, BatchKind seating @body names rows recv L J x
variable {seating body file} {K : Key} {passes p choices names rows} {x : Inputs}
theorem batched [Outline] [Stored] (e : key x passes = .ok K) (r : x.Runs seating @body) :
    (∃ p, K.Batched seating @body x.batchFile passes p (x.choices "proof")) ∧ K.spans = (if x.packed then x.terms.rows / 32 else 1 : ℕ) := by
  obtain ⟨terms, q, w, l, r⟩ := r; obtain ⟨⟨⟩, t, e⟩ := except_ok e; obtain ⟨rfl, rfl, rfl, rfl⟩ := r _ t
  obtain ⟨_, e₀, e⟩ := except_ok e; obtain ⟨_, -, e⟩ := except_ok e; obtain ⟨_, -, e⟩ := except_ok e; obtain ⟨_, -, e⟩ := except_ok e; obtain ⟨_, -, ⟨⟩⟩ := except_ok e
  exact ⟨(Text.expandChecked_ok e₀).elim (fun e => ⟨_, e.imp_right .inr, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, terms, rfl, rfl, rfl⟩)
    fun e => ⟨_, ⟨e, .inl rfl⟩, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, terms, rfl, rfl, rfl⟩, rfl⟩
/-- What the run returns, and what its stages require. -/
theorem returns_run [Outline] [Stored] {s : Seating → Prop} {c : Prop} (h : RunsTo seating s) (g : ∀ Q, s Q → ∀ own a b d e f o, RunsTo (@body Q own a b d e f o) fun _ => c) :
    RunsTo (batchRun seating @body file) fun own => c ∧ ∃ Q, s Q ∧ own = (@ownArrays _ Q).map (·.2) := by
  refine .bind (p := fun y => c ∧ ∃ Q, s Q ∧ y.1 = (@ownArrays _ Q).map (·.2)) ?_ fun _ a => .right fun _ => .right fun _ => .right fun _ => .pure a
  refine .right fun _ => .right fun _ => .right fun ⟨_, _⟩ => h.bind fun Q a => ?_
  have {x} (h : RunsTo x fun y => c ∧ y.1.1.1 = (@ownArrays _ Q).map (·.2)) : RunsTo ((x >>= fun y : ((_ × List OwnCheck) × IndexState) × Oracles =>
    pure (y.1.1, y.2)) >>= fun y => pure y.1) fun y => c ∧ ∃ Q, s Q ∧ y.1 = (@ownArrays _ Q).map (·.2) :=
    (h.bind fun _ b => .pure (p := fun y : (_ × _) × _ => c ∧ y.1.1 = _) b).bind fun _ b => .pure ⟨b.1, Q, a, b.2⟩
  exact this (.bind (.left (.left (.left (.left (g Q a _ _ _ _ _ _ _))))) fun _ b => .right fun _ => .right fun _ => .pure ⟨b, rfl⟩)
/-- What the run requires of the sizes. -/
theorem plan_needs [Model] [Seating] {c : Prop} {plan : R _} (h : ∀ r, RunsTo (plan r) fun _ => c) (own a b d e f o) :
    RunsTo (stages plan own a b d e f o) fun _ => c := by
  iterate 8 refine .left ?_
  exact .right fun ⟨_, _⟩ => .left (h _)
theorem schedule_needs [M : Model] [Seating] {attend n} (r) : RunsTo (schedule attend n r) fun _ => evenlyCut ∧ ∀ L ∈ M.settings.layers, supported L :=
  .right fun ⟨_, _⟩ => .left (.left fun _ _ _ e => (of_decide_eq_true (RunsTo.require _ _ _ e)).imp_right Array.all_eq_true'.1)
theorem den_proof [Outline] [Setting] {n ω a b c a' b' c' sv bv} (x : den ω a a') (y : den ω b b') (z : den ω c c') (h : den ω seating sv ∧ den ω @body bv) :
    den ω (proveBatch a b c seating @body file none n) (proveBatch.V a' b' c' sv bv file none n) :=
  den_app (den_app (den_app (den_app (den_app (den_app (den_app (den_app proveBatch.den x) y) z) h.1) h.2) (den_refl ..)) .none) (den_refl ..)
theorem den_startIndex [Setting] {ω} (h : indexZ ∈ Setting.shown) : den ω (startIndex file) (startIndex.V file ⟨⟨[2], Setting.start indexZ⟩, none⟩) :=
  startIndex.den _ le_rfl _ _ (den_refl ..) _ le_rfl _ _ (den_start h (by decide))
theorem run_twinned [Outline] [Stored] (plain : p.delegates) (h : ∀ [Setting], ∃ sv bv, den .bare seating sv ∧ den .bare @body bv) :
    BatchTwinned ⟨p, batchRun seating @body file >>= finishBatch⟩ frame.copy guardFrame.copy :=
  ⟨_, rfl, fun _ _ _ run e => e ▸ readers_own run, fun a b c => let ⟨_, _, h⟩ := h
    ⟨_, checkedByReaders.den _ le_rfl _ _ (den_proof (den_stack a) (den_stack b)
      (den_startIndex (c plain)) h)⟩⟩
theorem ownOn_eq [M : Outline] {n} : ∃ shape : String → List ℕ, ownOn names rows n = M.terms.keys.mapIdx fun i k => (k, ⟨i + 1, shape k⟩) := ⟨_, rfl⟩
theorem looked_up {T : Ends.Terms} {shape : String → List ℕ} (name) : let o := ((T.keys.mapIdx fun i k => (k, Own.mk (i + 1) (shape k))).lookup name).get!
    o.number = 0 ∨ ∃ i, T.keys[i]? = some name ∧ o = ⟨i + 1, shape name⟩ := by
  cases e : List.lookup name _; · exact .inl rfl
  obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
  obtain ⟨i, lt, ⟨⟩⟩ := List.mem_mapIdx.1 (e ▸ List.mem_append_right _ (.head _) :); exact .inr ⟨i, List.getElem?_eq_getElem lt, rfl⟩
namespace Key.Batched
variable [M : Outline] [Stored] (k : K.Batched seating @body file passes p choices)
include k
theorem ran {c} (h : RunsTo (batchRun seating @body file) c) : ∃ own s Q t, c own ∧ finish s = .ok Q t ∧
    K.batch = { Q with own := own.map (·.leaf), told := own.getLast!.leaf.id } := by
  have e := k.expands.1
  simp only [Text.expand, EStateM.run] at e; split at e <;> (try split at e) <;> cases e; rename_i e
  replace e := ‹_ = EStateM.Result.ok _ _›
  obtain ⟨own, _, a, e⟩ := ok_bind.1 e; obtain ⟨_, _, b, e⟩ := ok_bind.1 e
  exact ⟨own, _, _, _, h _ _ _ a, b, (ok_pure.1 e).1.symm⟩
theorem needs {c : Prop} (g : ∀ Q own a b d e f o, RunsTo (@body Q own a b d e f o) fun _ => c) : c :=
  let ⟨_, _, _, _, h, _⟩ := k.ran (returns_run (s := ⊤) (fun _ _ _ _ => trivial) fun Q _ => g Q); h.1
theorem owns {n} (h : RunsTo seating fun Q => Q.names = names ∧ Q.rows = rows ∧ Q.parts = n) :
    K.batch.own = (ownOn names rows n).map (·.2.leaf) ∧ K.slots = M.slots * Readable.volume names / n := by
  obtain ⟨_, _, _, _, ⟨-, Q, ⟨rfl, rfl, c⟩, rfl⟩, -, e⟩ := k.ran (returns_run (c := True) h fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  have : K.batch.own = (ownOn Q.names Q.rows n).map (·.2.leaf) := by simp only [e, ownOn, ownArrays, requests, c, List.map_map]; rfl
  refine ⟨this, ?_⟩
  rw [k.slots, this]; unfold ownOn ownArrays Ends.Terms.keys; split <;> simp [Own.leaf, requests, Seating.parts, Seating.names, Outline.slots]
theorem own (h : RunsTo seating fun Q => Q.names = names ∧ Q.rows = rows ∧ Q.parts = 1) :
    K.batch.own = (ownOn names rows).map (·.2.leaf) ∧ K.slots = M.slots * Readable.volume names := (k.owns h).imp_right (·.trans (Nat.div_one _))
theorem numbered {n} (h : RunsTo seating fun Q => Q.names = names ∧ Q.rows = rows ∧ Q.parts = n) : ∃ shape : String → List ℕ,
    ownOn names rows n = M.terms.keys.mapIdx (fun i k => (k, ⟨i + 1, shape k⟩)) ∧
    K.batch.own.map (fun x => (x.id, tops x.shape)) = Roll.numbered M.terms fun k => tops (shape k) :=
  ownOn_eq.imp fun _ e => ⟨e, by rw [(k.owns h).1, e]; unfold Roll.numbered Ends.Terms.keys; split <;> rfl⟩
theorem starts [Setting] {N p future Fits} (some : K.batch.index.isSome) : let X := K.listing.batchGiven N p future Fits
    Setting.shown = {i | i ∈ X.shown} → Setting.words = {q | q ∈ X.words} →
    Starts frame.copy 1 ∧ Starts guardFrame.copy 8 ∧ indexZ ∈ Setting.shown := k.weights.starts k.safeguard some
end Key.Batched
theorem kept_at [Model] [Setting] {i : ℕ} {q} (m : q ∈ (stock.zip (modelLayout.V ++ [guardLayout.V]))[i]?) : q.1 ≠ [] ∧ q.1 = stock[i]! ∧
    ∃ k : Kept, q.2 = k.plain ∧ if i < modelOracles.length then k = modelLayout[i]! ∧ k.stack = 0 else k = guardLayout ∧ k.stack = 1 := by
  obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.1 m
  have len : modelLayout.V.length = modelOracles.length := by simp [modelLayout.V, modelLayout, layOracles]
  refine ⟨?_, by simp [a], ?_⟩
  · have := List.mem_of_getElem? a; simp only [stock, modelOracles, List.map_cons, List.map_map, List.mem_append, List.mem_cons, List.mem_map,
      List.mem_eraseDups, List.not_mem_nil, or_false] at this
    obtain (e | e | ⟨_, ⟨y, u, rfl⟩, e⟩) | e := this <;> try exact e ▸ List.cons_ne_nil _ _
    exact e ▸ List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨u, by simp⟩))
  split
  · rw [List.getElem?_append_left (by omega), modelLayout.V, List.getElem?_map] at b
    obtain ⟨k, c, e⟩ := Option.map_eq_some_iff.1 b; refine ⟨k, e.symm, by simp [c], ?_⟩
    have := List.mem_of_getElem? c; simp only [modelLayout, layOracles, List.mem_map] at this; obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := this; rfl
  · rw [List.getElem?_append_right (by omega)] at b; exact ⟨_, List.mem_singleton.1 (List.mem_of_getElem? b), rfl, rfl⟩
theorem ownArrays_eq [Setting] [Outline] {Q : Seating.V} {n} (h : Q.parts = n) : ownArrays.V Q = ownOn Q.names Q.rows n := by
  simp only [ownArrays.V, requests.V, h]; rfl
end Readable
