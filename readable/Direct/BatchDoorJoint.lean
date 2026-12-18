-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A filling that serves the listed readers forces claims and verdicts. -/
import Direct.BatchDoor
import Direct.BatchGoal
import KL.BridgeKlvBack
noncomputable section
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bridge Function
open KL.Klv hiding owning
open Direct (Arrays ServesIf owning owns_owning)
local notation "Z" => ZMod HashCore.F128.p128

/-- One branch, whose tensors lie inside the rows. -/
structure Lies (L : Bridge.Layout) (shape guard : List ℕ) : Prop where
  word : L.word = []
  weights : ∀ w : List ℕ → Z, tensors .weight (L.laid.getD 0 []) (clip shape w) = tensors .weight (L.laid.getD 0 []) w
  guard : ∀ s : List ℕ → Z, tensors .guard (L.laid.getD 0 []) (clip guard s) = tensors .guard (L.laid.getD 0 []) s
  tidy : ∀ w : List ℕ → Z, Tidy L.tidy (clip shape w) ↔ Tidy L.tidy w
theorem Lies.branch {L a b} (h : Lies L a b) (w : List ℕ → Z) : L.branch w = 0 := by simp [Layout.branch, h.word, sumT]
def leavesOf (T : Ends.Terms) (ids : List ℕ) (own : Arrays) : Leaves Z := fun id => own (T.keys.getD (ids.idxOf id) "")
theorem keys_nodup (T : Ends.Terms) : T.keys.Nodup := by unfold Terms.keys; split <;> decide +kernel
theorem reading_eq {T : Ends.Terms} {ids told slot} {v : ℕ} (k : T.keys[ids.idxOf told]? = some "verdict") {i} (m : i ∈ ids) :
    update (T.unveil (F := Z) ids slot) told (fun _ => v) i = leavesOf T ids (fun k l => unveilOwn slot v k l) i := by
  funext l; by_cases e : i = told
  · simp [e, leavesOf, k, unveilOwn]; rfl
  · have : T.keys.getD (ids.idxOf i) "" ≠ "verdict" := fun x => by
      rw [List.getD_eq_getElem?_getD] at x
      cases y : T.keys[ids.idxOf i]? <;> rw [y] at x; · exact absurd x (by decide)
      cases x; exact e ((List.idxOf_inj m).1 ((List.getElem?_inj (List.getElem?_eq_some_iff.1 y).1 (keys_nodup T)).1 (y.trans k.symm)))
    simp only [update_of_ne e, leavesOf, Terms.unveil, Terms.leaves, unveilOwn, if_neg this]; rfl
/-- A branch with its layouts, their data and public lists, and its honest side. -/
structure Job where
  (M : Modes HashCore.F128.p128) (E : M.Mode → Spec.Data) (lists : Shapes) (lay : M.Mode → Bool → Array ℕ) (b : Branch) (H : Branch.Honest)
  (places : M.Mode → Texts → Prop) (said : M.Mode → Tensors → Tensors → Texts → ℕ → ℕ)
  /-- What a commit proof, a batch and the honest prover's filling show beside the rules. -/
  (sets met kept : Spec.World → Prop)
abbrev weightsAt (L : Setup) (w : List ℕ → Z) : Tensors := tensors .weight (L.laid.getD 0 []) w
abbrev guardAt (L : Setup) (s : List ℕ → Z) : Tensors := tensors .guard (L.laid.getD 0 []) s
def holders (T : Papers) : ℕ := T.slots * T.classes + T.slots * T.verdicts
namespace Job
variable (J : Job) (T : Papers) (L : Setup) (N : Meaning)
def system : Guarded HashCore.F128.p128 :=
  { T.guarded N with
    Mode := J.M.Mode, describe := J.M.describe, batchData := J.M.data, claim _ := N.claim, IsRight _ := N.IsRight, unveil _ := T.terms.unveil T.own
    inputs m x y := let r := request x y; if r.Valid T.terms then some fun i => T.terms.leaves T.own (J.M.own m r i) else none }
def shared : Shapes := (wts, T.pair.shape) :: (guardWts, T.pair.guard.shape) :: J.lists
/-- **What a batch shows** of the readers R. -/
def Served (rules : Rules) (Q : Spec.World → Prop) (σ : Leaves Z) (R : Leaves Z → Prop) : Prop := ∃ m, Inside J.lists σ (J.M.data m) ∧
  ServesIf Q { J.b with data := J.b.data ++ J.E m, rules } (weightsAt L (σ wts)) (guardAt L (σ guardWts)) (R <| leavesOf T.terms T.own ·)
def rule : Props := rollRule (holders T) T.part.own (J.shared T) (J.Served T L J.b.rules J.met)
/-- Rows in the format have tensors in the branch's format. -/
def law : Law := formatLaw (p := HashCore.F128.p128) [(wts, T.pair.shape)] fun σ => J.b.Format (weightsAt L (σ wts)) ∧ Tidy L.tidy (σ wts)
/-- How the arrays lie. -/
structure Placed : Prop where
  (lies : Lies L.toLayout T.pair.shape T.pair.guard.shape) (told : T.terms.keys[T.own.idxOf T.told]? = some "verdict")
  (base : ∀ q ∈ J.lists, q.1 ∈ T.part.book.base) (apart : Apart T.pair.config T.part.own (J.shared T))
  hid : ∀ i ∈ [roll, wts, guardWts], i ∉ T.part.book.base
structure Means : Prop where
  (owes : OwesIf J.sets J.met J.b J.M J.E T.terms T.slots T.verdicts) (format : ∀ w, N.Format w → J.b.Format (weightsAt L w))
  (claim : ∀ w, N.claim w = J.b.claim (weightsAt L w)) (right : ∀ w s, N.IsRight w s = J.b.IsRight (weightsAt L w) (guardAt L s))
  mode : ∀ m m', Inside J.lists (J.M.data m) (J.M.data m') → J.E m = J.E m'
  tidy : ∀ w, N.Format w → Tidy L.tidy w
variable {J T L N} {σ : Leaves Z} (a : J.Placed T L)
include a
theorem Placed.reads {rules Q} : Reads (J.shared T) (J.Served T L rules Q) := fun σ τ _ _ i s ⟨m, d, k⟩ => by
  refine ⟨m, .trans (fun q u l j => (i q (.tail _ (.tail _ u)) l j).symm) d, ?_⟩
  unfold weightsAt guardAt at *
  rw [← a.lies.weights, ← clip_congr (i _ (.head _)), a.lies.weights, ← a.lies.guard, ← clip_congr (i _ (.tail _ (.head _))), a.lies.guard]
  exact k.mono fun _ => s _
theorem Placed.cut : weightsAt L (Ken.cut ⟨[(wts, T.pair.shape)], []⟩ σ wts) = weightsAt L (σ wts) := by
  unfold weightsAt; rw [← a.lies.weights, Ken.clip_cut (.head _), a.lies.weights]
theorem Placed.tidy_cut : Tidy L.tidy (Ken.cut ⟨[(wts, T.pair.shape)], []⟩ σ wts) ↔ Tidy L.tidy (σ wts) := by
  rw [← a.lies.tidy, Ken.clip_cut (.head _), a.lies.tidy]
variable (f : J.Means T L N)
include f
theorem Placed.forces (rules : T.part.rules = [J.rule T L]) (once : (J.system T N).model.Forcing) (safe : (J.system T N).safe.Forcing) :
    (J.system T N).Forces := by
  have key {m i x y mine σ} (j : (J.system T N).input m i x y = some mine) (c : ∀ i ∈ T.part.book.base, σ i = J.M.data m i)
      (o : ∀ q ∈ T.part.own, σ q.1 = mine q.1) (h : (J.rule T L).Holds (J.system T N).toGround σ 0 0) : (request x y).Valid T.terms ∧ ∃ W : Spec.World,
      (W.weights = weightsAt L (σ wts) ∧ W.guard = guardAt L (σ guardWts)) ∧
      let P own := (Based (J.b.data ++ J.E m) (owning W own) ∧ J.b.rules.Hold (owning W own)) ∧ J.met (owning W own)
      P (fun k l => J.M.own m (request x y) i k l) ∧ ∀ own, Listed (holders T) T.part.own (σ roll) (leavesOf T.terms T.own own) → P own := by
    obtain ⟨u, m', d, W, v, w, all⟩ := (rollRule_iff a.reads).1 h
    rw [f.mode m' m fun q k l j => (d q k l j).symm.trans (congrFun (c _ (a.base q k)) l)] at all
    obtain ⟨_, j', rfl⟩ := Option.map_eq_some_iff.1 j; obtain ⟨valid, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 j'
    exact ⟨valid, W, ⟨v, w⟩, all _ (u.congr (fun _ _ => rfl) fun q k _ _ => congrFun (o q k) _), all⟩
  have one {R} (m : R ∈ (J.system T N).batch.rules) : R = J.rule T L := List.mem_singleton.1 (rules ▸ m)
  refine ⟨⟨once.1, fun m i x y mine σ lt j c o g R u h => ?_⟩, safe, fun m i x y mine v σ σ' lt few j c e o g _ ⟨_, u, h⟩ ⟨_, u', h'⟩ => ?_⟩
  · obtain ⟨valid, W, ⟨w, -⟩, k, -⟩ := key j c o (one u ▸ h)
    refine (congrFun₂ (f.claim _) x y).mpr (w ▸ f.owes.claim m (owning W _) i x y lt valid owns_owning k.1.1 ?_ k.1.2 k.2)
    exact (congrArg _ w).mpr (f.format _ g)
  obtain ⟨valid, W, ⟨w, s⟩, k, all⟩ := key j c (fun q z => (o q z).1) (one u ▸ h)
  have two := all (fun k l => unveilOwn i v k l) (((rollRule_iff a.reads).1 (one u' ▸ h')).1.congr (fun _ _ => by rw [e _ a.apart.roll]) fun q z l _ =>
    congrFun ((o q z).2.trans (reading_eq a.told (List.mem_map_of_mem z))) l)
  refine (congrFun₃ (f.right _ _) x y v).mpr (w ▸ s ▸ f.owes.right m (owning W _) (owning W _) i x y v lt few valid owns_owning owns_owning
    (fun n k => by funext l; simp [owning, k]) k.1.1 two.1.1 ?_ k.1.2 two.1.2 k.2)
  exact (congrArg _ w).mpr (f.format _ g)
/-- **The debts**, given those of the one-time programs and the further laws. -/
theorem Placed.debts (rules : T.part.rules = [J.rule T L]) (none : T.part.tables = []) : let S := J.system T N
    (∀ m σ, (∀ i ∈ T.part.book.base, σ i = J.M.data m i) → ∀ law ∈ T.part.laws, law = J.law T L ∨ law.gives.Holds S.toGround σ 0 0) →
    S.model.OneSetting ∧ S.model.Forcing → S.safe.OneSetting ∧ S.safe.Forcing → Debts S := fun laws x y =>
  ⟨⟨⟨x.1.1, fun m σ c => ⟨fun _ u => absurd none (List.ne_nil_of_mem u), fun law u k => (laws m σ c law u).elim
    (fun e => by subst e; exact anyProps_cut.2 (by rw [a.cut, a.tidy_cut]; exact ⟨f.format _ (k.2 _ (.head _)), f.tidy _ (k.2 _ (.head _))⟩)) id⟩⟩, y.1⟩, a.forces f rules x.2 y.2⟩
end Job
end Readable.Roll
