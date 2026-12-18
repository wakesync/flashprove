-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A key of the text is valid, by the kind of its batch. -/
import Direct.Asides
import Direct.Counted
import Direct.Description
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says KL.Says.Further Direct Roll HashCore.F128
/-- The listed matrices have distance (Certified/Index). -/
def Certificates : Prop := ∀ T : Papers, ListsAll T.kinds T.index → (∀ G : Ground p128, G.gen = T.kinds.gen _ → Certified G listedCerts) ∧
  ∀ M h, Listed.Good h → (T.guarded M).Far ((FlashProve.Compiler.drawString T.index.pieces).evaluate h)
theorem passing_stock {T : Papers} {L X most shared} (one : T.model.part.rules.length = 1)
    (h : bif shared then Cards.Thin.Packed.planned T ⟨[], [], []⟩ L [] [] X most else Cards.Thin.planned T ⟨[], [], []⟩ L [] [] X most) : Cards.Rooms.passing T ⟨[], [], []⟩ L [] [] X most shared false none := by
  cases shared <;> exact decide_eq_true ⟨one, decide_eq_true h⟩
def noPlans : PairPlans := by repeat (first | exact default | exact fun _ => (⟨[], []⟩, []) | constructor)
namespace Key
variable (K : Key) (N : Labels) (L : Bridge.Setup) (J : Roll.Job) (M : Meaning)
abbrev variant (further : Option (Further × String)) : Variant := ⟨K, N, Roll.listing K N, K.asides N L J M, L, further⟩
/-- **Form, counts, layout and labels.** -/
structure Formed : Prop where
  (tidy : K.Tidy) (coded : K.Coded) (indexed : K.batch.index.isSome) (budget : K.Budgeted (Roll.listing K N))
  listed : listedKinds <+: K.kinds ∧ listedMade <+: K.batch.drawn ∧ K.strings = matrixStrings
  spans : K.safeguard.spare = 0 ∧ K.weights.spare = 0 ∧ K.spans ≠ 0 ∧ (K.batch.lists = [] → K.spans = 1) ∧ (K.terms.prompted.isSome → K.batch.lists = [])
  told : K.terms.keys[(K.slim N).own.idxOf K.batch.told]? = some "verdict" ∧ K.terms.heats = 0
  tied : ∀ H A, tied (K.papers N H A) L
  apart : N.indexLabel false ≠ N.indexLabel true ∧ ∀ g, N.indexLabel g ≠ N.batchIndexLabel
variable {K N L J M} (f : K.Formed N L)
include f
theorem Formed.kept {H} : (K.kept N H).apart := by
  have at' g (a : ((K.kept N H).half g).part.near.isSome) : ((K.kept N H).half g).indexFrame = N.indexLabel g := by cases g <;> exact if_pos (Option.isSome_map.symm.trans a)
  exact decide_eq_true ⟨fun a e => f.apart.1 ((at' false (a _)).symm.trans (e.trans (at' true (a _)))), fun g a e => f.apart.2 g ((at' g a).symm.trans e)⟩
theorem Formed.orderly (s : Snug (K.slim N) L) : Orderly K N L := have v := f.tidy.sees (N := N) f.coded f.spans.2
  ⟨s, f.told.1, List.nodup_cons.2 ⟨(f.tidy.batch.1.fresh (f.tidy.batch_begins (N := N) (A := ⟨fun _ => {}, {}, [], [], []⟩)).1).2 _ (List.mem_append_right _ (.head _)), (f.tidy.apart f.coded).2⟩,
    fun g => ⟨(v.data g).2.2.1, (v.data g).2.1⟩, fun q m => v.unfed (List.mem_map_of_mem m)⟩
theorem Formed.valid {further} (certs : Certificates) (lists : J.Lists K N) (placed : J.Placed (K.slim N).unfed L) (blind : Blind (K.slim N) M) (sound : K.Sound N L J M) :
    let v := K.variant N L J M further; let T := v.files.schedules; Cards.shapeFaults T L ++ Cards.estates T L = [] → K.Agrees N v.picks v.asides L further →
    v.Valid ∧ (v.kept.sealed []).isSome ∧ dom ∉ Public.reads v.files.kernel.defined := by
  intro v T shapes agrees
  have all : ListsAll K.kinds (K.thin N v.asides).index := ⟨f.listed.1, f.listed.2.1, f.listed.2.2, rfl⟩
  have n := f.budget.numbers (N := N) (A := v.asides) ⟨fun _ => rfl, rfl⟩; have sized g := (f.budget.once g).1; have asks := f.budget.asks
  have some : K.strings ≠ [] := f.listed.2.2 ▸ by decide +kernel
  have r := f.tidy.runs all f.coded lists f.indexed sound placed blind ⟨sized, n.2.2.1.2.trans_lt (by decide)⟩ f.spans.1 f.budget.counted
  obtain ⟨a, b, c, d, -⟩ := f.tidy.fits (N := N) (H := v.picks) f.indexed (fun _ => rfl) (.refl _) (asks.2.trans (by decide)) some
  exact ⟨⟨f.tidy.passes all f.coded lists f.indexed r (certs (K.thin N v.asides) all).1 (certs (K.thin N v.asides) all).2 n.1 ⟨f.tied .., reads_bare some ▸ d⟩ f.spans.1 ⟨shapes, f.told.2⟩, agrees, a,
    f.tidy.formedOnce f.coded sized (fun _ => List.nil_sublist _) (asks.1 · false) f.kept⟩, b _, r.defined .. ▸ c⟩
omit f in
theorem kind {H A} : K.shared = !(K.papers N H A).lists.isEmpty := by
  have e : K.batch.earliest = K.batch.lists.map (·.2.2) := by
    rw [Program.lists, List.map_filterMap]; refine congrArg (List.filterMap · _) (funext ?_); rintro ⟨_, _, _ | _ | _ | _ | _⟩ <;> rfl
  simp only [shared, e, papers, thin, papersBy]; cases K.terms.prompted <;> simp
theorem Formed.kind {H A} : K.shared = !(K.papers N H A).lists.isEmpty := Key.kind
variable {S : Ends.Model} {Y : Ends.Honesty} (certs : Certificates) (s : Snug (K.slim N) L) (k : Single L S Y) (plain : ¬L.lineup matches .menu ..)
omit f in
variable (K N L S Y) in
/-- The job of a batch under the stock safeguard. -/
def job : Roll.Job := bif K.shared then packedJob (K.slim N).unfed S Y else flatJob (K.slim N).unfed L S Y
omit f in
theorem plain_shapes (plain : ¬L.lineup matches .menu ..) (T) : Cards.shapeFaults T L ++ Cards.estates T L = [] := by
  unfold Cards.shapeFaults Cards.estates; revert plain; cases L.lineup <;> simp
include certs s k
/-- **Under the stock safeguard.** -/
theorem Formed.stocked : let J := K.job N L S Y; let M := pairMeaning (K.slim N).unfed L; let v := K.variant N L J M none; let T := v.files.schedules; let U := T.unfed
    Cards.shapeFaults T L ++ Cards.estates T L = [] → K.Sound N L J M → (bif K.shared then packedSizes U L else flatSizes U L) = [] → K.terms.prompted = none ∧ K.terms.test.told = 0 → (∀ S ∈ (pairAt U L Ends.oneSlot).map (·.ends), S.ok ∧ S.question ≠ 0) →
    (v.Valid ∧ (v.kept.sealed []).isSome ∧ dom ∉ Public.reads v.files.kernel.defined) ∧ ∀ X : Scrolls, honest T X ⟨[], [], []⟩ (2 ^ 51) → (X.core T.pair).fills T.pair X.fills ∧ 2 ^ 13 ≤ X.serves T.pair →
      Roomy U L (bif K.shared then packedBatch U else unshared U L) → Roll.Kept K N L J (X.core T.pair) → pairBlank T L = [] → v.Planned X := by
  have o := f.orderly s; have kind := f.kind (H := {}) (A := ⟨fun _ => {}, {}, [], [], []⟩)
  unfold job; cases e : K.shared <;> intro J M v T U shapes sound sizes a b <;> have door : T.part.door.lets True := Door.opened_lets.2 trivial
  · have none : K.batch.lists = [] := by simpa [e, papers, thin, papersBy, a.1] using kind
    have l : J.Lists K N := flat_lists o.apart.of_cons none
    refine ⟨f.valid certs l (l.placed s o.told o.apart) s.blind sound shapes (agrees_plain rfl (by rw [e]; exact ⟨sizes, o.debts l (k.flat_means sizes) s.blind⟩) a b), fun X h c r p z => passing_stock rfl ?_⟩
    rw [show v.key.shared = _ from e]; exact planned_flat door h c.1 c.2 le_rfl r ((flat_doors o k none sizes).2 r p) z
  · have l : J.Lists K N := packed_lists o.apart.of_cons a.1
    refine ⟨f.valid certs l (l.placed s o.told o.apart) s.blind sound shapes (agrees_plain rfl (by rw [e]; exact ⟨sizes, o.debts l (k.packed_means sizes) s.blind⟩) a b), fun X h c r p z => passing_stock rfl ?_⟩
    rw [show v.key.shared = _ from e]; exact planned_packed door h c.1 c.2 le_rfl r ((packed_doors o k a.1 sizes).2 r p) z
include plain in
theorem Formed.stock : type_of% (f.stocked certs s k (plain_shapes plain _)) := f.stocked certs s k (plain_shapes plain _)
omit f certs s k
variable (K N L S Y) (X : Further)
/-- The batch's sizes, its function and its job under further settings, ahead of the choice of bits. -/
def batchOf : Spec.Batch := let U := (K.slim N).unfed; if K.terms.prompted = none ∧ K.shared then packedBatch U else unshared U L
def ends : Ends.Model := S.at (K.batchOf N L) K.terms.toManner
def fullJob : Roll.Job := K.terms.prompted.elim (K.job N L S Y) (behindJob (K.slim N).unfed L S Y)
def toldJob : Roll.Job := (K.fullJob N L S Y).told (K.slim N).unfed X (K.ends N L S)
abbrev toldVariant (text : String) : Variant := K.variant N L (K.toldJob N L S Y X) (X.meaning (K.slim N).unfed L) (some (X, text))
/-- **Tests of further settings.** -/
structure Tells (text : String) (T : Papers) : Prop where
  takes : X.takes T L text
  top : K.verdicts ≤ 2 ^ 120 ∧ X.top + 1 = K.terms.bits + K.terms.prompted.isSome.toNat
  sizes : let U := T.unfed; match K.terms.prompted with
    | none => (bif K.shared then packedSizes (full U) L else flatSizes (full U) L) = []
    | some n => Classes U L S n ∧ Eased U L S Y n ∧ behindOk U L n
  ok : X.toTelling.ok (K.ends N L S) (K.fullJob N L S Y).b ∧ Spare (K.slim N).unfed X (K.fullJob N L S Y) (K.ends N L S)
  sides : let D := S.at Ends.oneSlot K.terms.toManner; let C := cut T.unfed L
    (D.ok ∧ D.question ≠ 0) ∧ X.toFacts.ok D C ∧ (X.steps.shown ≠ [] → X.steps.ok D)
  roomy : Roomy T.unfed L (K.batchOf N L)
  blank : pairBlank T L = [] ∧ ∀ P, X.blankFaults T.unfed L P [] = []
variable {K N L S Y X}
include f s in
theorem Formed.toldLists : (K.toldJob N L S Y X).Lists K N := by
  have o := f.orderly s; have kind := f.kind (H := {}) (A := ⟨fun _ => {}, {}, [], [], []⟩)
  suffices l : (K.fullJob N L S Y).Lists K N from ⟨l.1, l.2, l.3⟩
  unfold fullJob job; cases p : K.terms.prompted; cases e : K.shared
  · exact flat_lists o.apart.of_cons (by simpa [e, papers, thin, papersBy, p] using kind)
  · exact packed_lists o.apart.of_cons p
  · exact behind_lists o.apart.of_cons (f.spans.2.2.2.2 (p ▸ rfl)) (p ▸ rfl) fun q m e => absurd (e ▸ (f.tidy.batch.1.listed.2 q m).1) (by decide)
include f certs s k plain in
/-- **Under further settings.** -/
theorem Formed.further {text} : let J := K.toldJob N L S Y X; let v := K.toldVariant N L S Y X text; let T := v.files.schedules
    K.Sound N L J (X.meaning (K.slim N).unfed L) → K.Tells N L S Y X text T →
    (v.Valid ∧ (v.kept.sealed []).isSome ∧ dom ∉ Public.reads v.files.kernel.defined) ∧ ∀ P : Scrolls, honest T P ⟨[], [], []⟩ (2 ^ 51) → (P.core T.pair).fills T.pair P.fills ∧ 2 ^ 13 ≤ P.serves T.pair →
      Roll.Kept K N L J (P.core T.pair) → v.Planned P := by
  have l := f.toldLists (S := S) (Y := Y) (X := X) s; revert l; unfold toldVariant toldJob ends; generalize is : K.fullJob N L S Y = I, at' : K.batchOf N L = B
  intro l J v T sound ⟨taken, top, fit, tells, side, r, z, w⟩; rw [ends, is, at'] at tells; rw [at'] at r
  have o := f.orderly s; have kind := f.kind (H := {}) (A := ⟨fun _ => {}, {}, [], [], []⟩)
  have door : T.unfed.part.door.lets True := Door.opened_lets.2 trivial
  have rules {B free Q} (q : Q) := told_rules (K := K) (N := N) (L := L) (A := v.asides) rfl (X := X) (B := B) (free := free) q
    ⟨top, by rw [Further.marked, k.pair]; exact List.forall_mem_singleton.2 ⟨side.2.1, rfl⟩⟩ (by rw [k.pair]; exact List.forall_mem_singleton.2 side.1) (by rw [k.pair]; exact List.forall_mem_singleton.2 side.2.2)
  suffices h : X.faultsBy (K.thin N v.asides).unfed L [] [] K.shared = [] ∧ ∀ P, Roll.Kept K N L J P → ∃ F Q, Q ∧
      X.backBy T.unfed L P [] [] K.shared = X.backAt T.unfed L P [] [] B { Bridge.files T.unfed L with free := F } Q by
    refine ⟨f.valid certs l (l.placed s o.told o.apart) s.blind_told sound (by unfold Cards.shapeFaults Cards.estates; revert plain; cases L.lineup <;> simp) ⟨taken, h.1⟩, fun P a b c => decide_eq_true ⟨rfl, ?_⟩⟩
    obtain ⟨_, _, q, e⟩ := h.2 _ c
    refine Bool.and_eq_true_iff.2 ⟨a, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨b.1, decide_eq_true b.2⟩, List.isEmpty_iff.2 (List.append_eq_nil_iff.2 ⟨List.append_eq_nil_iff.2 ⟨e.trans ?_, w _⟩, z⟩)⟩⟩
    simp only [Further.backAt, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq, Door.spares_open door]
    refine ⟨⟨⟨⟨⟨r.1, fun y => ?_⟩, r.2.2, tells.2.2, r.2.1⟩, q, le_rfl⟩, trivial⟩, trivial⟩
    obtain ⟨n, y : K.terms.prompted = _⟩ := Option.isSome_iff_exists.1 y; simp only [y] at fit; obtain ⟨a, b, c⟩ := fit.2.1.1
    exact ⟨a, k.pair .. ▸ List.length_pos_iff.2 b, by rw [← at', batchOf, if_neg (by simp [y])]; exact c⟩
  rcases p : K.terms.prompted with _ | n <;> cases e : K.shared <;> simp only [fullJob, job, batchOf, p, e, Option.elim, cond, true_and, reduceCtorEq, false_and, if_true, if_false] at fit is at' <;> subst is at'
  · have none : K.batch.lists = [] := by simpa [e, papers, thin, papersBy, p] using kind
    exact ⟨List.append_eq_nil_iff.2 ⟨List.append_eq_nil_iff.2 ⟨fit, Even.need_nil.2 (decide_eq_true p)⟩, rules (told_flat_doors (P := noPlans) o k top none p fit tells.1).1⟩,
      fun P c => ⟨_, _, (told_flat_doors o k top none p fit tells.1).2 r tells.2 c, rfl⟩⟩
  · have some {H A} : (K.papers N H A).unfed.spans ≠ 0 := (if_neg (by simp [p])).trans_ne f.spans.2.2.1
    exact ⟨(if_neg (some (H := v.picks) (A := v.asides))).trans (List.append_eq_nil_iff.2 ⟨List.append_eq_nil_iff.2 ⟨Even.need_nil.2 (decide_eq_true p), fit⟩, rules (told_packed_doors (P := noPlans) o k top p fit tells.1).1⟩),
      fun P c => ⟨_, _, (told_packed_doors o k top p fit tells.1).2 r tells.2 c, if_neg some⟩⟩
  · simp [shared, p] at e
  have y : K.terms.prompted.isSome := by simp [p]
  have d P := behind_doors (P := P) o k top (f.spans.2.2.2.2 y) (fun q m e => absurd (e ▸ (f.tidy.batch.1.listed.2 q m).1) (by decide)) fit.1 tells.1
  refine ⟨(if_pos (if_pos y)).trans (List.append_eq_nil_iff.2 ⟨List.append_eq_nil_iff.2 ⟨fit.1.flat, Even.need_nil.2 (decide_eq_true ?_)⟩, rules (d noPlans).1⟩), fun P c => ⟨_, _, (d P).2 r tells.2 fit.2.1 c, if_pos fit.1.empty⟩⟩
  have := k.late (unshared T.unfed L) K.terms.toManner
  exact ⟨⟨congrArg List.length (if_pos y), (absurd door ·), (if_pos (if_pos y)).symm, .inl (if_pos y)⟩, by revert this; unfold Ends.Lineup.late; cases L.lineup <;> first | exact fun _ => ⟨rfl, rfl⟩ | nofun,
    (absurd door ·), (Option.any_eq_true ..).2 ⟨n, p, fit.2.2⟩⟩
end Key
end Readable
