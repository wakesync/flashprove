-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The job of a batch of long requests in bf16. -/
import Chain.DoorInside
import Floats.DoorValid
import KL.BridgeKlvHush
noncomputable section
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bridge KL.Klv
local notation "Z" => ZMod HashCore.F128.p128
variable (T : Papers) (L : Setup) (X : KL.Far.Whole)
/-- A first program has tables for all batches only at hushed weights. -/
def farJob : Job := ⟨⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own T.terms)⟩, fun _ => [], [],
    fun _ _ => #[],
  X.late.toBranch, { X.honest with Valid w := X.Format w ∧ (X.K.total ∨ KL.Far.Hushed X.Z.layers w) },
  fun _ t => ∀ y ∈ t, (request y.1 y.2).Valid T.terms, fun _ w g t i => X.honest.verdict w g (t.getD i ([], [])),
  fun V => ∀ q ∈ X.sets, q.Holds V.weights, X.exact.Met X.late.longData, Beyond X.late X.more⟩
/-- The function at these sizes. -/
structure Remote : Prop where
  (far : L.lineup.distant (unshared T L) T.terms.toManner = some X) (word : L.word = [])
variable {T L X} {P : PairPlans}
namespace Remote
variable (k : Remote T L X)
include k
theorem branch (w : List ℕ → Z) : L.branch w = 0 := by simp [Layout.branch, k.word, sumT]
theorem read (kind) (w s : List ℕ → Z) : L.at kind w s = tensors kind (L.laid.getD 0 []) s := by rw [Layout.at, k.branch]
theorem pair : Bridge.pair T L = [X.player] := (Lineup.late_members (Lineup.late_distant k.far).1).1
theorem alone : ∃ requests spans, pairAt T L oneSlot = [{ X with requests, spans }.player] := by
  have := k.far; unfold pairAt Setup.members; revert this; cases L.lineup <;> rintro ⟨⟩; exact ⟨_, _, rfl⟩
theorem unplain : honestyAt T L (unshared T L) = [] := honesty_nil T L (Lineup.late_distant k.far).1
theorem honests_eq (w : List ℕ → Z) : (Bridge.honests T L)[L.branch w]? = some X.honest := by
  obtain ⟨a, -, b, -⟩ := Lineup.late_distant k.far; rw [k.branch, Bridge.honests, Bridge.honesty, k.unplain, a, b]; rfl
theorem plain (U B) : Cards.shapeFaults U L ++ Cards.estates U L = [] ∧ L.lineup.roomy B ∧ (X.K.total → L.lineup.served) := by
  have := k.far; unfold Cards.shapeFaults Cards.estates; revert this; cases L.lineup <;> rintro ⟨⟩; exact ⟨rfl, rfl, id⟩
variable (c : flatSizes T L = [])
include c
theorem sizes : X.ok ∧ X.packed = false ∧ X.ends.toTerms = T.terms ∧ X.requests = T.slots ∧ 2 ^ X.ends.flags = T.verdicts := by
  obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts T L c; obtain ⟨⟨r, p, -, e⟩, o, x, y, -⟩ := distant_sized T L z k.far
  exact ⟨o, p, x, by rw [r, ← n, e, one_mul], y⟩
theorem means : (farJob T X).Means T L (pairMeaning T L) := by
  obtain ⟨o, p, x, n, y⟩ := k.sizes c; have h := KL.Far.Whole.forced o p; rw [x, n, y] at h
  refine ⟨⟨h.format, fun _ _ => KL.Far.Whole.tabs_one _, by simpa [farJob] using! h.claim, by simpa [farJob] using! h.right⟩,
    ?_, ?_, ?_, fun _ _ _ => rfl, fun _ w => w.1.2⟩ <;>
    simp +contextual [pairMeaning, k.pair, Bridge.meaning, Whole, Bridge.Format, Branched, funext_iff, Bridge.claim, IsRight,
      Layout.at, k.branch, weightsAt, guardAt, farJob, KL.Far.Whole.player, KL.Far.Whole.late]
theorem fills {F} (sub : ∀ w, F w → (farJob T X).H.Valid (weightsAt L w)) :
    (farJob T X).Fills T L { pairMeaning T L with Format := F } := by
  obtain ⟨o, p, x, n, y⟩ := k.sizes c; have h := KL.Far.Whole.total_on o p; rw [x, n, y] at h
  refine ⟨(far_longs X).fulfils ⟨h.once, fun _ w g t a b c f =>
    (h.batch w g t a b c f).mono (fun _ => id) fun V u U B D x y own asks =>
    u U B (List.append_nil (Branch.data _) ▸ D) x y own (.inr asks), fun _ _ _ _ _ => h.verdict ..⟩, nofun, sub, fun s g => ?_,
    fun _ _ _ => ⟨_, le_rfl, fun _ _ => rfl⟩, (of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 c).1)).imp_right
      And.left⟩
  have := g.2 0 (by omega); have j := k.far; unfold guarding pairAt Setup.members at this
  clear * - this j; revert j this; cases L.lineup <;> rintro this ⟨⟩; exact (this _ rfl :)
variable (a : (farJob T X).Placed T L) (b : (farJob T X).Backed T L (pairMeaning T L) P)
include a b
theorem total (all : X.K.total) : Bridge.FlatTotal T L P := fun x =>
  (a.total (k.means c) (k.fills c fun w f => ⟨(k.means c).format w f, .inl all⟩) b x).imp fun _ u => ⟨u.1, fun m r =>
    (u.2.1 m r).trans (and_congr_right' List.forall_mem_map),
    fun m x _ _ => ⟨_, k.honests_eq .., by rw [k.read, k.read]; exact congrFun₂ (u.2.2 m x) _ _⟩⟩
/-- A first program with the usual tables has witnesses for narrow batches. -/
theorem narrow (plain : X.K = { g := X.K.g, offset := X.K.offset }) : NarrowTotal T L P := fun s w r ⟨_, is, fit⟩ => by
  cases k.far.symm.trans is; rw [k.read, k.read] at fit
  obtain ⟨o, p, x, n, y⟩ := k.sizes c; have ful := k.fills c (F := ⊥) nofun; have F := (k.means c).format _ w.2.2
  have sh := ful.shaped _ s.2.2
  have := a.batch (k.means c) ful b (Valid := (· = weightsAt L w.1)) (Shaped := (· = guardAt L s.1)) (places := fun _ => (· = System.texts r))
    ((far_longs X).fulfils ⟨by rintro _ rfl; exact KL.Far.Whole.Format.once_fills F, by
      rintro _ _ _ _ rfl rfl few rfl
      exact (KL.Far.Whole.batch_on o p (H := ⊤) F (fit.within o p plain F sh) sh (n ▸ few)).mono (fun _ => id)
        fun V u U B D v v' own asks => x ▸ u U B (List.append_nil (Branch.data _) ▸ D) v v' own (.inr (by rwa [x, n])),
      ful.fulfils.verdict⟩) () (w, s) _ rfl rfl rfl
  choose! ω all using this
  refine ⟨fun _ => ω, by rw [k.honests_eq]; rfl, fun W zero tables verdicts short valid => ?_⟩
  have same : W.verdict () (w, s) = (farJob T X).said () (weightsAt L w.1) (guardAt L s.1) := funext₂ fun texts slot => by
    obtain ⟨_, m, e⟩ := verdicts texts slot; cases (k.honests_eq w.1).symm.trans m; rw [e, k.read, k.read]; rfl
  refine met_of_readers ful.room.2 zero short ?_ ?_ <;> rw [same]
  exacts [fun _ => ful.fulfils.verdict .., tables ▸ all ((List.length_map _).trans_le short) (List.forall_mem_map.2 valid)]
omit b in
theorem hush (one : T.model.part.rules.length = 1) : let M := pairMeaning T L; let quiet w := L.lineup.hushed (L.at .weight w w)
    (farJob T X).Backed T L { M with Format w := M.Format w ∧ quiet w } P → (∃ w : (T.guarded M).model.Weights, quiet w.1) →
      HushTotal T L P := by
  intro M quiet b some; have f := k.means c
  refine ⟨one, some, fun s ⟨w, u, v⟩ q => ?_⟩
  obtain ⟨W', meets, takes, tells⟩ := a.total (N := { M with Format w := M.Format w ∧ quiet w }) (back := b)
    ⟨f.1, fun w y => f.format w y.1, f.3, f.4, f.5, fun w y => f.6 w y.1⟩
    (k.fills c fun w y => ⟨f.format w y.1, .inr ((hushed_iff k.far _).1 (by simpa only [quiet, k.read] using y.2))⟩)
      (⟨w, u, v, q⟩, s)
  refine ⟨W'.batch () (⟨w, u, v, q⟩, s), by rw [k.honests_eq]; rfl, fun W zero tables verdicts requests short valid => ?_⟩
  have met := meets.2.2 (⟨w, u, v, q⟩, s) () requests (.inl ((takes ..).2 ⟨short, List.forall_mem_map.2 valid⟩))
  have z : W'.model.branch ⟨w, u, v, q⟩ = 0 := Nat.lt_one_iff.1 ((meets.1 _).1.trans_eq ((List.length_map _).trans one))
  have same : W.verdict () (⟨w, u, v⟩, s) = W'.verdict () (⟨w, u, v, q⟩, s) := funext₂ fun texts slot => by
    obtain ⟨_, m, e⟩ := verdicts texts slot; cases (k.honests_eq w).symm.trans m; rw [e, k.read, k.read]
    exact (congrFun₂ (tells () (⟨w, u, v, q⟩, s)) _ _).symm
  have up {σ} {Q : Props} (h : Q.Holds { (T.guarded M).toGround with Format w := M.Format w ∧ quiet w } σ 0 0) :=
    wider h fun _ => And.left
  simp only [Guarded.Met, Guarded.tables, Guarded.verdictAt, zero, tables, same]; erw [z] at met
  exact ⟨met.1, fun Q a b => up (met.2.1 Q a b), fun i t m r y e => up (met.2.2.1 i t m r y e), fun i lt =>
    (met.2.2.2 i lt).imp_right up⟩
end Remote
end Readable.Roll
