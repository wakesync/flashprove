-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Setup.Defs
import Proofs.Standard.VerifierDescription

/-! Each field of the page's parameters is the implementation's, at corresponding placements. -/

noncomputable section
open scoped Classical
open Statements HashCore.F128

namespace Proofs.Setup

theorem prepared (S : KL.Final.Setup) : ∃ R, KL.Klv.prepared S.schedules true (1 / 2 ^ 128) KL.perCheck = some R :=
  ⟨_, (KL.Klv.before_ok ((congrFun (KL.Final.Proof.ahead_eq S.toPublicFiles) ()).symm.trans
    (Option.some_get S.accepted).symm)).1⟩

theorem fits_mono {r : DecodedRequest} {t a b f} (h : r.Fits t a f) (le : r.text.length ≤ b) : r.Fits t b f :=
  ⟨h.1, h.2.1, h.2.2.1, le, h.2.2.2.2⟩

theorem scheduleOf_congr {g g' readers} : ∀ {ms : List KL.Move} {z rules},
    (∀ w c made watch, .draw w c made watch ∈ ms → matricesFor made g = matricesFor made g') → scheduleOf g readers ms z rules = scheduleOf g' readers ms z rules
  | [], _, _, _ => rfl
  | m :: ms, z, rules, h => by
    have ih z rules := scheduleOf_congr (readers := readers) (z := z) (rules := rules) fun w c made watch k => h w c made watch (.tail _ k)
    cases m <;> simp only [scheduleOf, ih]
    case draw => rw [h _ _ _ _ (.head _)]
    case ghost f => cases f <;> rfl

theorem matricesFor_congr {K K' all ms w c made watch} (e : KL.Bridge.drawnKinds K all = KL.Bridge.drawnKinds K' all) (m : ms ∈ all)
    (d : KL.Move.draw w c made watch ∈ ms) : matricesFor made (matricesOf K) = matricesFor made (matricesOf K') := by
  funext kind
  unfold matricesFor
  split; swap; · rfl
  obtain ⟨q, k, _, _, x⟩ := ‹∃ _, _›
  have := List.map_inj_left.1 e kind (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨ms, m, List.mem_flatMap.2
    ⟨_, d, List.mem_filterMap.2 ⟨q, k, by obtain ⟨_, _, _⟩ := q; cases x; rfl⟩⟩⟩))
  simp only [Prod.mk.injEq, true_and] at this
  unfold matricesOf
  simp only [this.1, this.2]

theorem formatOf_congr {T U : KL.Klv.Papers} (a : T.model = U.model ∧ T.guard = U.guard ∧ T.common = U.common)
    (b : T.onceKinds = U.onceKinds ∧ T.onceCerts = U.onceCerts) : formatOf T = formatOf U := by
  funext g c
  have half : halfOf T g = halfOf U g := by cases g; exacts [a.1, a.2.1]
  have kinds : KL.Bridge.drawnKinds T.kinds (KL.Bridge.movesOf (halfOf U g)) = KL.Bridge.drawnKinds U.kinds (KL.Bridge.movesOf (halfOf U g)) := by
    cases g; exacts [(KL.Klv.Papers.once_kinds a b).1, (KL.Klv.Papers.once_kinds a b).2]
  have arrays : publicArraysOf T g (halfOf U g).part.data = publicArraysOf U g (halfOf U g).part.data := by
    cases g; · rfl
    funext D s i
    unfold publicArraysOf
    cases l : List.lookup i _; · rfl
    have m : i ∈ U.guard.part.book.base := List.mem_map_of_mem (f := (·.1)) (KL.mem_of_lookup l)
    have e : T.index.made.lookup i = U.index.made.lookup i := (KL.Klv.Papers.lookup_filter (P := (· ∈ T.guard.part.book.base)) (a.2.1 ▸ m) _).symm.trans
      ((congrArg (·.made.lookup i) a.2.2).trans (KL.Klv.Papers.lookup_filter (P := (· ∈ U.guard.part.book.base)) m _))
    rw [e, show T.index.labels = U.index.labels from congrArg (·.labels) a.2.2]
    cases f : U.index.made.lookup i; · rfl
    simp only [Option.elim_some, Check.drawn_eq, MatricesEq.matrices_eq]
    exact congrFun (KL.Klv.Papers.drawn_alike a b (.head _) (.head _) _ (List.mem_filter.2 ⟨KL.mem_of_lookup f, decide_eq_true m⟩)).1 _
  unfold formatOf
  rw [half, show T.index.spare = U.index.spare from congrArg (·.spare) a.2.2]
  dsimp only
  rw [arrays]
  congr 1
  funext linking second
  congr 1
  refine scheduleOf_congr fun _ _ _ _ => matricesFor_congr kinds (List.mem_map_of_mem ?_)
  cases linking <;> cases second <;> cases (halfOf U g).links <;> simp [Option.getD] <;> split <;> simp [*]

end Proofs.Setup

namespace Statements.ParsedVerifierDescription
open Proofs.Setup
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) (i : Fin (files.last + 1))

/-! ## Placements -/

theorem describe_eq (p) : ((files.parameters i).describe p).1 ++ ((files.parameters i).describe p).2 = (files.rooms.setup i).kernel.describe (files.placeEquiv i p) :=
  PlacementEq.describe_eq (files.rooms.setup i) files.model (files.placeEquiv_same i p)

theorem arrays_eq (p string j) : (files.parameters i).arrays p string j =
    if j ∈ (files.rooms.setup i).kernel.batch.book.base
    then (files.rooms.setup i).kernel.feed string ((files.rooms.setup i).kernel.batchData (files.placeEquiv i p)) j else 0 :=
  (congrFun₂ (ReadingEq.public_eq (files.rooms.setup i).schedules (files.rooms.setup i).meaning true _ _) string j).trans
    (PlacementEq.arrays_eq (files.rooms.setup i) files.model (files.placeEquiv_same i p) string j)

theorem bitsReadArrays_eq (p places slot verdict) :
    (files.parameters i).bitsArrays p slot verdict = (files.rooms.setup i).kernel.reading places slot verdict :=
  PlacementEq.bitsRead_eq (files.rooms.setup i) files.model p places slot verdict

/-- `clientArrays_eq` has no hypothesis on the noise. -/
theorem clientArrays_eq_of (noise : noiseAt = KL.Ends.noiseAt) (p places) {slot} (lt : slot < (files.parameters i).slots) (x y) :
    (files.parameters i).clientArrays p slot x y = (files.rooms.setup i).kernel.input places slot x y :=
  PlacementEq.client_eq (files.rooms.setup i) files.model noise p places lt x y

theorem unveilArrays_eq : (files.parameters i).unveilArrays = (files.rooms.setup i).kernel.config.own := rfl
theorem slots_eq : (files.parameters i).slots = (files.rooms.setup i).kernel.slots := rfl
theorem randomString_eq : (files.parameters i).randomString = (files.rooms.setup i).kernel.index.pieces := rfl

theorem readPlacement_eq (bytes : Bytes) : files.readBatchLayout (i, bytes) =
    ((files.rooms.setup i).readPlaces ⟨bytes.toArray⟩).map fun places => files.placementEquiv.symm ⟨i, places⟩ := by
  rw [readPlacement_eq_old]
  obtain ⟨some_iff, same⟩ := PlacementEq.read_eq (files.rooms.setup i) bytes
  cases e : (files.rooms.setup i).readPlaces ⟨bytes.toArray⟩ with
  | none => exact dif_neg fun h => by simpa [e] using some_iff.1 h
  | some places =>
    have h : ∃ p : (files.parameters i).BatchLayout, files.sharedSlots i → BatchLayout.bytes p = bytes := some_iff.2 (by simp [e])
    refine (dif_pos h).trans (congrArg (fun p => some (⟨i, p⟩ : files.iop.BatchLayout)) ?_)
    exact (Equiv.eq_symm_apply _).2 (Option.some.inj
      ((files.placeEquiv_same i h.choose).symm.trans (same h.choose h.choose_spec places e)))

/-- One set admits what the implementation's room admits. -/
theorem admittedAt_iff (p) (requests : List ClientRequest) : (files.parameters i).Admitted p requests ↔
    (files.rooms.setup i).Admitted (files.placeEquiv i p) (requests.map fun r => ⟨0, 0 :: r.prompt, r.output⟩) :=
  PlacementEq.admitted_eq (files.rooms.setup i) files.model (files.placeEquiv_same i p) requests

theorem admitted_src {p requests} (h : files.iop.Admitted p requests) :
    (files.rooms.setup p.1).Admitted (files.placeEquiv p.1 p.2) (requests.map fun r => ⟨0, 0 :: r.prompt, r.output⟩) :=
  (files.admittedAt_iff p.1 p.2 requests).1 h.1

theorem room_eq_zero (one : files.last = 0) : i = 0 := Fin.ext (by have := i.2; simp; omega)

theorem admitted_iff_of_one (one : files.last = 0) (p requests) : files.iop.Admitted p requests ↔
    (files.rooms.setup p.1).Admitted (files.placeEquiv p.1 p.2) (requests.map fun r => ⟨0, 0 :: r.prompt, r.output⟩) := by
  refine (and_iff_left fun r _ h => ?_).trans (files.admittedAt_iff p.1 p.2 requests)
  suffices le : (Finset.univ.sup fun j => (files.parameters j).longest) ≤ (files.parameters p.1).longest from
    ⟨h.1, h.2.1, fits_mono h.2.2 (h.2.2.2.2.2.1.trans le)⟩
  refine Finset.sup_le fun j _ => ?_
  rw [files.room_eq_zero j one, files.room_eq_zero p.1 one]

theorem longest_eq : (files.parameters i).longest = (PlacementEq.shape (files.rooms.setup i)).longestIn
    (KL.Single.rows (files.contents i).schedules (files.contents i).layout) :=
  congrArg (BatchShape.longestIn _) (PlacementEq.reach_eq (files.rooms.setup i))

/-! ## What all sets share -/

theorem formatOf_shared : formatOf (files.contents i).schedules = formatOf (files.contents 0).schedules :=
  have h := files.alike i
  formatOf_congr h.programs h.matrices

theorem weights_shared : (files.parameters i).weights = (files.parameters 0).weights :=
  congrFun₂ (files.formatOf_shared i) false _

theorem safeguard_shared : (files.parameters i).safeguard = (files.parameters 0).safeguard :=
  congrFun₂ (files.formatOf_shared i) true _

theorem randomString_shared : (files.parameters i).randomString = (files.parameters 0).randomString :=
  (congrArg KL.Index.pieces (files.alike i).programs.2.2 :)

theorem weights_eq : (files.parameters i).weights = Before.formatOf (files.rooms.setup i).kernel.model 0
    files.IsWeights (fun _ => (files.rooms.setup i).kernel.onceData) ((files.rooms.setup i).onceFrame false) :=
  congrArg (·.weights) (ReadingEq.checked_eq files i)

theorem safeguard_eq : (files.parameters i).safeguard = Before.formatOf (files.rooms.setup i).kernel.safe
    (files.rooms.setup i).kernel.index.spare files.IsSafeguard
    ((files.rooms.setup i).kernel.feed · (files.rooms.setup i).kernel.guardData) ((files.rooms.setup i).onceFrame true) :=
  congrArg (·.safeguard) (ReadingEq.checked_eq files i)

/-! ## Well-formed requests -/

/-- The files have one function, and the scope's model has its tokens. -/
structure TokensAgree : Prop where
  one : ∀ i, (files.rooms.setup i).functions.length = 1
  tokens : ∀ i, files.model.tokens = (files.contents i).schedules.terms.vocabulary
  firstToken : ∀ i, files.model.firstToken = (files.contents i).schedules.terms.start

theorem wellFormed_iff_some (x y) : files.iop.WellFormed x y ↔ ∃ i, (files.parameters i).WellFormed x y := by
  obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (files.parameters i).longest
  refine ⟨fun h => ⟨j, h.1, h.2.1, fits_mono h.2.2 (h.2.2.2.2.2.1.trans e.le)⟩, fun ⟨i, h⟩ => ⟨h.1, h.2.1, fits_mono h.2.2 ?_⟩⟩
  exact h.2.2.2.2.2.1.trans (Finset.le_sup (f := fun i => (files.parameters i).longest) (Finset.mem_univ i))

/-- In an admitted batch, a request that is well formed for some set is so for the batch's. -/
theorem wellFormed_iff_at {p requests} (h : files.iop.Admitted p requests) {r} (m : r ∈ requests) (c) :
    files.iop.WellFormed (c :: r.prompt) r.output ↔ (files.parameters p.1).WellFormed (c :: r.prompt) r.output :=
  ⟨fun k => ⟨k.1, (h.2 r m ⟨show 0 < 42 by decide, k.2⟩).2⟩,
    fun k => (files.wellFormed_iff_some _ _).2 ⟨_, k⟩⟩

namespace TokensAgree
variable {files} (T : files.TokensAgree)
include T

theorem wellFormedAt_iff (i x y) : (files.parameters i).WellFormed x y ↔ (files.rooms.setup i).WellFormed x y :=
  PlacementEq.wellFormed_eq (files.rooms.setup i) files.model (T.tokens i) (T.firstToken i) x y

theorem wellFormed_iff (x y) : files.iop.WellFormed x y ↔ ∃ i, (files.rooms.setup i).WellFormed x y :=
  (files.wellFormed_iff_some x y).trans (exists_congr (T.wellFormedAt_iff · x y))

theorem wellFormed_iff_of_one (one : files.last = 0) (x y) : files.iop.WellFormed x y ↔ (files.rooms.setup 0).WellFormed x y :=
  (T.wellFormed_iff x y).trans ⟨fun ⟨i, h⟩ => by obtain rfl := files.room_eq_zero i one; exact h, fun h => ⟨0, h⟩⟩

theorem wellFormed_iff_of_admitted {p requests} (h : files.iop.Admitted p requests) {r} (m : r ∈ requests) (c) :
    files.iop.WellFormed (c :: r.prompt) r.output ↔ (files.rooms.setup p.1).WellFormed (c :: r.prompt) r.output :=
  (files.wellFormed_iff_at h m c).trans (T.wellFormedAt_iff ..)

/-- All weights name the one function. -/
theorem branch_eq_zero (i) (w : (files.rooms.setup i).Weights) : (files.contents i).layout.branch w.1 = 0 := by
  have format : ∀ (F : KL.Final.PublicFiles) (w : F.Weights), (KL.Bridge.pairMeaning F.schedules F.layout).Format w.1 := by
    rintro ⟨_, _ | _, _⟩ w; exacts [w.2.2, w.2.2.1]
  obtain ⟨_, m, -⟩ := (format _ w).1.1
  exact Nat.lt_one_iff.1 ((List.getElem?_eq_some_iff.1 m).1.trans_eq ((List.length_map _).trans (T.one i)))

end TokensAgree
end Statements.ParsedVerifierDescription
