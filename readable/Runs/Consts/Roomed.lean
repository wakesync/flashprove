-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The numbers of a closed key in integers. -/
import Consts.Constant
import Consts.Told
import Consts.Texts.Rooms
import Consts.Texts.Told
import Direct.LaidKey
import Consts.Every
namespace Readable
open KL KL.Klv KL.Bridge Roll
/-- The inputs give these numbers. -/
def Inputs.Counts (x : Inputs) (Z : Papers) (D : Ends.Model) (bound : ℕ) : Prop := let behind := x.terms.prompted.isSome
  (x.terms = Z.terms ∧ x.own.head!.shape.prod = Z.slots ∧ (if behind then 0 else if x.packed then x.terms.rows / 32 else 1) = Z.spans ∧ (!(x.packed || behind)) = Z.lists.isEmpty ∧ x.scores = Z.scores ∧ x.hottest = Z.hottest) ∧
  x.own.map (fun o => (o.leaf.id, tops o.leaf.shape)) = Roll.numbered x.terms (ownShape D) ∧ x.texts.toOption.any (·.verdicts = bound) ∧ _root_.Texts.spelling Z = []
instance (x : Inputs) (Z D b) : Decidable (x.Counts Z D b) := by unfold Inputs.Counts; infer_instance
/-- What runs show of a closed key. -/
structure Room.Went (r : Room) (passes : Program → Bool) (K : Key) : Prop where
  (key : Readable.key r.inputs passes = .ok K) (tested : ∃ most places first, K.tested r.inputs most places first) (twins : r.inputs.Twinned) (labels : r.Apart)
structure Room.Ran (r : Room) (passes : Program → Bool) (K : Key) : Prop extends r.Went passes K where fits : r.inputs.fits
theorem unlisted {part data i} (h : i ∉ data.map (·.1)) : i ∉ publicOf part data := by
  refine KL.Even.forall_foldl (P := (i ∉ ·)) _ (by simp) fun P q m n => ?_
  simpa [n] using fun e : q.1 = i => h (e ▸ List.mem_map_of_mem m)
def unfiledAt (room rows : ℕ) : Says.Filed := ⟨.empty, 0, room, [], [], true, 2, rows⟩
/-- Tests on the safeguard's rows under further settings. -/
def Inputs.Sided (x : Inputs) (c : Bool) (room rows : ℕ) (D : Ends.Model) : Prop := ∀ M ∈ x.model, let _ := M; let L : Setup := ⟨⟨[], [guardLaid]⟩, x.lineup⟩; let X := _root_.Texts.told c (unfiledAt room rows)
  let C := Says.Further.cut (_root_.Texts.small x.terms 0 0 false 0 0) L
  ((∀ q ∈ weightNames, q.2.1.key ≠ "safeguard/word_rows") ∧ X.toFacts.ok D C ∧ X.roomy D C (rawLength [guardLaid]) D.channels []) ∧
  (X.top + 1 = x.terms.bits + c.toNat ∧ x.packed = false ∧ x.terms.prompted.isSome = c ∧ (rawSizes [guardLaid]).2 / 128 = room ∧ (rawSizes [guardLaid]).2 / rawLength [guardLaid] = rows) ∧ let names := X.shown ++ [X.last]; X.items = names.map .inl ∧ names.map X.place = Model.shown
instance (x : Inputs) (c a b D) : Decidable (x.Sided c a b D) := by unfold Inputs.Sided; infer_instance
namespace Room.Went
variable {r : Room} {passes K} (h : Went r passes K) {files : ℕ → ByteArray} (plain : r.inputs.Seated) {Z D bound} (c : r.inputs.Counts Z D bound)
include h
theorem texts : ∃ X, r.inputs.texts = .ok X ∧ (K.verdicts = X.verdicts ∧ K.spans = (if r.inputs.packed then r.inputs.terms.rows / 32 else 1) ∧ K.scores = r.inputs.scores ∧ K.hottest = r.inputs.hottest ∧ K.strings = matrixStrings) ∧
    ∀ N H A, A.batch.door.lets True → ∀ T ∈ [K.listing.papers N H A, (K.listing.papers N H A).unfed], InFrames T X.modelFrame X.guardFrame r.inputs.terms := by
  have k := h.key; cases e : r.inputs.texts; · simp only [Readable.key, e, bind, Except.bind] at k; cases k
  refine ⟨_, rfl, ?_, fun N H A d => let F := in_frames k e N H A d; List.forall_mem_cons.2 ⟨⟨F.1, F.2, nofun, F.4, F.5⟩, List.forall_mem_singleton.2 ⟨F.1, F.2, nofun, F.4, F.5.1, rfl⟩⟩⟩
  simp only [Readable.key, e, bind, Except.bind] at k; repeat (split at k; · cases k)
  cases k; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
include plain
theorem formed : (K.listing.Tidy ∧ K.listing.Coded ∧ K.listing.batch.index.isSome) ∧ K.listing.batch.Laid := by
  obtain ⟨_, _, _, t⟩ := h.tested; have n := (of_decide_eq_true t).1; have f := key_formed (H := {}) plain h.twins h.key n.1 n.2.2.2 fun _ => rfl
  exact ⟨⟨f.1.1, f.1.2.1, f.1.2.2.1⟩, f.2.2.2⟩
theorem unspelt : ∀ q ∈ K.safeguard.commit.listed files, ∀ a low, q.2 ≠ .digit a low 8 := fun q m a low e => by
  obtain ⟨y, u, v⟩ := List.mem_filterMap.1 m; have := ((h.formed plain).1.1.safeguard.data y u).2
  split at v <;> cases v <;> cases e; exact absurd (this _ _ _ ‹_›) (by decide)
theorem lists : List.Forall₂ (fun q (b : Bool) => q.2.1 = b ∧ (q.1, [K.slots - 1, K.spans - 1]) ∈ K.batch.shapes ∧ ∀ j < K.spans, q.2.2[j]! = 0) K.batch.lists (if r.inputs.packed then [false, true] else []) := by
  obtain ⟨_, _, _, t⟩ := h.tested; obtain ⟨-, -, a, b, -⟩ := of_decide_eq_true t
  have l : List.Forall₂ _ K.batch.lists (K.batch.laid.filterMap listOf) := (h.formed plain).2.lists
  generalize K.batch.lists = u, List.filterMap .. = v at l a b
  generalize r.inputs.packed = p at a; cases p
  · cases List.map_eq_nil_iff.1 a; cases l; exact .nil
  obtain _ | ⟨x, _ | ⟨y, _ | _⟩⟩ := l <;> simp only [List.map, List.cons.injEq, Prod.mk.injEq, if_true, reduceCtorEq, and_false] at a
  exact .cons ⟨x.1 ▸ a.1.2, (a.1.1 ▸ x.2 :), x.1 ▸ b _ (.head _)⟩ (.cons ⟨y.1 ▸ a.2.1.2, (a.2.1.1 ▸ y.2 :), y.1 ▸ b _ (.tail _ (.head _))⟩ .nil)
include c
theorem counts (one : r.setup.laid.length = 1) : r.Fits files K.listing Z ∧ K.verdicts = bound ∧ K.listing.shared = (r.inputs.packed || r.inputs.terms.prompted.isSome) ∧
    ∀ N, (K.listing.slim N).part.own = Roll.numbered K.terms (ownShape D) := by
  obtain ⟨X, e, n, -⟩ := h.texts; obtain ⟨o, s, t, -⟩ := key_owns plain h.key; obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b, v, z⟩ := c
  have l : (K.listing.slim (r.labels files K.listing)).lists.isEmpty = !(r.inputs.packed || r.inputs.terms.prompted.isSome) := by
    show List.isEmpty (if K.terms.prompted.isSome then _ else K.batch.lists) = _
    have := (h.lists plain).length_eq; rw [t]; revert this; cases K.batch.lists <;> cases r.inputs.packed <;> cases r.inputs.terms.prompted <;> simp
  refine ⟨⟨⟨t.trans a1, s.trans a2, .trans (by rw [← n.2.1, ← t]; rfl) a3, l.trans a4, n.2.2.1.trans a5, n.2.2.2.1.trans a6⟩, t, ⟨h.unspelt plain, z⟩, n.2.2.2.2.trans_ne (by decide +kernel), one, h.labels⟩,
    n.1.trans (by rw [e] at v; exact of_decide_eq_true v), ?_, fun N => ?_⟩
  · have e : K.batch.earliest = K.batch.lists.map (·.2.2) := by
      rw [Program.lists, List.map_filterMap]; refine congrArg (List.filterMap · _) (funext ?_); rintro ⟨_, _, _ | _ | _ | _ | _⟩ <;> rfl
    show (!K.batch.earliest.isEmpty || K.terms.prompted.isSome) = _
    have := (h.lists plain).length_eq; rw [e, t]; revert this; cases K.batch.lists <;> cases r.inputs.packed <;> simp
  · rw [t, ← b]; show K.batch.own.map _ = _; rw [o.1, List.map_map]; rfl
omit c
theorem placed (N H A) (e : r.inputs.packed) (none : K.terms.prompted = none) : let U := (K.listing.papers N H A).unfed; U.lists.map (·.2.1) = [false, true] ∧ (U.lists.map (·.1)).Nodup ∧
    ∀ q ∈ U.lists, q.1 ∉ publicOf U.part (listed U.data) ∧ U.part.data.lookup q.1 = some [K.slots - 1, K.spans - 1] ∧ ∀ j < K.spans, q.2.2[j]! = 0 := by
  intro U; have f := (h.formed plain).1; have a := data_apart (N := N) (f.1.apart f.2.1).2; have l := h.lists plain
  rw [show U.lists = K.batch.lists from if_neg (show ¬K.terms.prompted.isSome by simp [none])]; rw [if_pos e] at l
  refine ⟨by generalize K.batch.lists = u at l; obtain _ | ⟨x, _ | ⟨y, ⟨⟩⟩⟩ := l; simp [x.1, y.1], ?_, fun q m => ?_⟩
  · exact List.pairwise_map.2 ((List.pairwise_map.1 a.1).filterMap _ fun x y n u v w z => by split at v <;> cases v <;> split at z <;> cases z <;> exact n)
  obtain ⟨s, z⟩ : (q.1, [K.slots - 1, K.spans - 1]) ∈ K.batch.shapes ∧ ∀ j < K.spans, q.2.2[j]! = 0 := by
    generalize K.batch.lists = u at l m; obtain _ | ⟨x, _ | ⟨y, ⟨⟩⟩⟩ := l; obtain _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ := m; exacts [x.2, y.2]
  refine ⟨unlisted fun n => ?_, a.2.2 _ s, z⟩
  obtain ⟨x, u, v⟩ := List.mem_filterMap.1 m; obtain ⟨_, n, e⟩ := List.mem_map.1 n; obtain ⟨_, o, rfl⟩ := List.mem_map.1 n; obtain ⟨y, w, t⟩ := List.mem_filterMap.1 o
  have : y = x := List.inj_on_of_nodup_map a.1 w u (by split at v <;> cases v <;> split at t <;> cases t <;> exact e)
  subst this; split at v <;> cases v <;> simp_all
end Room.Went
namespace Room.Ran
variable {r : Room} {passes K} (h : Ran r passes K) {files : ℕ → ByteArray} {Z D bound} (c : r.inputs.Counts Z D bound)
include h
section
open Consts
variable {S G base M A most n d more} (f : Fine S G base A most M) (t : TenTests (byLayer n (tenShapes S)) S) (room : _root_.Texts.Room d Z r.inputs.lineup r.text more)
include f t room c
theorem tie (U : r.inputs.lineup = .ten S ∨ ∃ l P k, r.inputs.lineup = .every ⟨S, l⟩ P k) : ∃ X ∈ r.inputs.model, let _ := X; let N := r.labels files K.listing
    r.inputs.Plain ∧ r.setup = ⟨laidOut, r.inputs.lineup⟩ ∧ (∀ H A, tied (K.listing.papers N H A) r.setup) ∧ ∀ J M, let H := Roll.listing K.listing N; let A := K.listing.asides N r.setup J M
      let v : Variant := ⟨K.listing, N, H, A, r.setup, r.further files K.listing H A more⟩
      (WellLaid v.files.schedules r.setup ∧ WellLaid v.files.schedules.unfed r.setup ∧ Snug (K.listing.slim N) r.setup) ∧ v.Tied d r.text ∧ ∀ q ∈ v.further, q.1.takes v.files.schedules r.setup r.text := by
  obtain ⟨X, e, -, F⟩ := h.texts; obtain ⟨Y, m, y⟩ := (Option.any_eq_true ..).1 h.fits; obtain ⟨a, b, v, -⟩ := of_decide_eq_true y
  obtain ⟨_, _, _, s⟩ := h.tested; have heats := (of_decide_eq_true s).2.2.2.2.2.2.1
  have k : r.inputs.Plain ∧ r.setup = ⟨laidOut, r.inputs.lineup⟩ ∧ ∀ T, InFrames T X.modelFrame X.guardFrame r.inputs.terms → WellLaid T ⟨laidOut, r.inputs.lineup⟩ := by
    unfold Inputs.Plain Room.setup; rw [e]; unfold Inputs.texts at e; unfold Inputs.model at m
    rcases U with U | ⟨l, P, k, U⟩ <;> rw [U] at e m ⊢ <;> cases e <;> cases m <;> refine ⟨rfl, rfl, fun T F => ?_⟩
    exacts [InFrames.ten (M := _) F ⟨a.1, a.2, b⟩ t ⟨f.ok, f.full⟩ ⟨heats, v⟩, InFrames.every (M := _) F ⟨a.1, a.2, b⟩ t ⟨f.ok, f.full⟩ ⟨heats, v⟩ f.served]
  have z := (h.counts (files := files) k.1 c (k.2.1 ▸ rfl)).1
  have tied H A := z.tied H A (k.2.1 ▸ List.isEmpty_iff.2 model_laying.tidy_nil)
  refine ⟨Y, m, k.1, k.2.1, tied, fun J M => ?_⟩; intro H A
  have w T u := k.2.1 ▸ k.2.2 T (F (r.labels files K.listing) H A (Door.opened_lets.2 trivial) T u); have x := w _ (.head _)
  have := z.ties H A room (tied H A) x.read x.rows (List.isEmpty_iff.2 ((if_neg (by rcases U with U | ⟨_, _, _, U⟩ <;> simp [Room.setup, U])).trans x.onto)) x.free
  exact ⟨⟨x, w _ (.tail _ (.head _)), x.word, .inl x.tidy, x.empty, x.fits⟩, this.1, this.2.1⟩
omit c room
def batchAt (Z : Papers) : Spec.Batch := if Z.spans ≤ 1 then Consts.flat Z.terms Z.slots Z.spans else ⟨8, Z.slots / Z.spans / 8, Z.spans, true⟩
theorem stock_ten (U : r.inputs.lineup = .ten S) (room : _root_.Texts.Room d Z r.inputs.lineup r.text false) (c : r.inputs.Counts Z (M.at (batchAt Z) Z.terms.toManner) bound)
    (k : Meets S G base M Z.terms Z.slots Z.spans bound) (stock : (Z.terms.prompted = none ∧ Z.terms.test.told = 0) ∧ (r.inputs.packed → (Z.spans = 32 ∨ 64 < Z.spans ∧ Z.spans ≤ 256) ∧ Z.slots % (Z.spans * 8) = 0)) :
    let N := r.labels files K.listing; (∀ H A, tied (K.listing.papers N H A) r.setup) ∧ K.listing.Constant N r.setup (.ofTen S) (honesty S) d r.text := by
  obtain ⟨_, -, plain, e, tied, w⟩ := h.tie (files := files) c f t room (.inl U); obtain ⟨z, v, s, o⟩ := h.counts (files := files) plain c (e ▸ rfl)
  have a : K.terms = Z.terms := z.same.1; have b : K.slots = Z.slots := z.same.2.1; have p := a ▸ stock.1
  have n : K.spans = Z.spans := (if_neg (show ¬K.terms.prompted.isSome by simp [p.1])).symm.trans z.same.2.2.1
  have q : r.inputs.terms.prompted = none := c.1.1 ▸ stock.1.1; have one := c.1.2.2.1; simp only [q, Option.isSome_none, Bool.or_false, Bool.false_eq_true, if_false] at s one
  have cut : Cut (M.at (batchAt Z) Z.terms.toManner) (Roll.numbered K.terms _) := a.trans k.1.2.2.1.1.symm ▸ cut_numbered fun _ _ => rfl
  refine ⟨tied, ?_⟩; obtain ⟨⟨x, -, y⟩, u, -⟩ := w (K.listing.job _ r.setup (.ofTen S) (honesty S)) (pairMeaning (K.listing.slim _).unfed r.setup); rw [U] at e; rw [e] at x y u ⊢
  refine f.constant (K := K.listing) (a ▸ b ▸ n ▸ v ▸ k :) p (h.formed plain).1.2.2 ?_ ?_ y (x.blank f.served) u <;> clear x y u w <;> rw [s] <;> cases g : r.inputs.packed
  · exact n.trans (by rw [← one, g]; rfl)
  · exact ⟨(b ▸ n ▸ stock.2 g :), h.placed plain _ _ _ g p.1⟩
  · rw [batchAt, if_pos (by rw [← one, g]; rfl), ← z.same.1, ← z.same.2.1, ← z.same.2.2.1] at cut o; rw [cond, f.unshared_eq, f.model]; exact (o (r.labels files K.listing) ▸ cut :)
  · rw [batchAt, if_neg (by have := (stock.2 g).1; omega), ← z.same.1, ← z.same.2.1, ← z.same.2.2.1] at cut o; rw [f.model]; exact (o (r.labels files K.listing) ▸ cut :)
theorem told_ten {more a b} (U : r.inputs.lineup = .ten S) (room : _root_.Texts.Room d Z r.inputs.lineup r.text true) : let B := Consts.flat Z.terms Z.slots Z.spans; let D := M.at B Z.terms.toManner
    let X := _root_.Texts.told more (unfiledAt a b); let own := Roll.numbered Z.terms (ownShape D); r.inputs.Counts Z D bound → Meets S G base M Z.terms Z.slots Z.spans (2 ^ Z.terms.bits) → bound ≤ 2 ^ 120 →
    r.inputs.Sided more a b (M.at Ends.oneSlot Z.terms.toManner) → _root_.Texts.tells (.ofText Z (_root_.Texts.unlaid r.inputs.lineup) r.text "") more →
    Z.terms.prompted.elim (ToldFlat X D (honesty S) Z.terms own bound) (fun n => ToldBehind X D (honesty S) Z.terms n own bound ∧ Behinds D (honesty S) Z.terms n ((Ends.Lineup.ten S).large B)) →
    let N := r.labels files K.listing; (∀ H A, tied (K.listing.papers N H A) r.setup) ∧ K.listing.ToldConstant N r.setup (.ofTen S) (honesty S) X d r.text := by
  intro B D X own c k few sided tells told N
  obtain ⟨Y, m, plain, e, tied, w⟩ := h.tie (files := files) c f t room (.inl U); obtain ⟨z, v, s, o⟩ := h.counts (files := files) plain c (e ▸ rfl)
  obtain ⟨⟨names, ok, roomy⟩, ⟨top, flat, behind, steps⟩, -⟩ := sided Y m
  obtain ⟨⟨x, x', y⟩, u, takes⟩ := w (K.listing.toldJob N r.setup (.ofTen S) (honesty S) X) (X.meaning (K.listing.slim N).unfed r.setup)
  have only : r.setup.only .guard = [guardLaid] := e ▸ model_laying.only_guard
  have is H A : r.further files K.listing H A true = some (X, r.text) := by
    rw [Room.further, if_pos rfl, _root_.Texts.told_eq z.laid (z.like H A) tells, _root_.Texts.filed, only, steps.1, steps.2]; rfl
  rw [is] at u takes x x'; apply And.intro tied; clear w is tied
  have cut T (q : T.terms = r.inputs.terms) : Says.Further.cut T r.setup = Says.Further.cut (_root_.Texts.small r.inputs.terms 0 0 false 0 0) ⟨⟨[], [guardLaid]⟩, r.inputs.lineup⟩ := by
    have : modelLaid.find? (·.n.key = "safeguard/word_rows") = none := List.find?_eq_none.2 fun x u => by
      obtain ⟨_, i, rfl⟩ := List.mem_map.1 (model_laying.perm.mem_iff.1 u); obtain ⟨_, j, rfl⟩ := List.mem_map.1 i; exact fun c => names _ (spotsOf_named j).1 (of_decide_eq_true c)
    unfold Says.Further.cut pairAt; rw [only, q, e]; simp only [laidOut, List.headD_cons, List.find?_append, this, Option.none_or]; rfl
  let V := (K.listing.slim N).unfed; let T := (K.listing.toldVariant N r.setup (.ofTen S) (honesty S) X r.text).files.schedules
  have q : K.terms = r.inputs.terms := z.terms; have c' := cut T.unfed q; have one := c.1.2.2.1; have a : K.terms = Z.terms := z.same.1
  rw [← c'] at ok roomy; rw [← only] at roomy; rw [← a] at ok roomy; rw [← q] at top behind s one; simp only [flat, Bool.false_or, Bool.false_eq_true, if_false] at s one
  have le : V.spans ≤ 1 := z.same.2.2.1.trans_le (by rw [← one]; split <;> omega)
  have own' : own = V.part.own := by rw [show V.part.own = _ from o N, a]
  rw [own', ← v] at told; simp only [D, B, ← z.same.1, ← z.same.2.1, ← z.same.2.2.1] at k told; clear own' o c cut c'
  have batch : K.listing.batchOf N r.setup = unshared V r.setup := if_neg fun g => by rw [s, show K.terms.prompted = none from g.1] at g; cases g.2
  have blank P := x'.further _ (by rw [e, U]; exact .head _) X P [] rfl rfl
  rw [U] at e; cases f.model; obtain ⟨E, e⟩ : ∃ E, r.setup = lineup S E := ⟨_, e⟩
  have door : T.unfed.part.door.lets True := Door.opened_lets.2 trivial
  have sizes := e ▸ f.flatSizes (U := Says.Further.full T.unfed) E k door (if_pos (h.formed plain).1.2.2) le
  have key : (X.toTelling.ok (K.listing.ends N r.setup (.ofTen S)) (K.listing.fullJob N r.setup (.ofTen S) (honesty S)).b ∧ Spare V X (K.listing.fullJob N r.setup (.ofTen S) (honesty S)) (K.listing.ends N r.setup (.ofTen S)) ∧
      let J := K.listing.toldJob N r.setup (.ofTen S) (honesty S) X; (∀ m, Direct.Coherent (J.b.data ++ J.E m)) ∧ ownInside K.terms V.part.own (J.b.rules ++ J.H.promised)) ∧
      ∀ n, K.terms.prompted = some n → Classes T.unfed r.setup (.ofTen S) n ∧ Eased T.unfed r.setup (.ofTen S) (honesty S) n ∧ Says.Further.behindOk T.unfed r.setup n := by
    unfold Key.toldJob Key.ends Key.fullJob Key.job; rw [batch, s]; change Option.elim K.terms.prompted .. at told
    change let p := K.terms.prompted; _; show (_ ∧ _) ∧ _; rw [show K.listing.terms.prompted = K.terms.prompted from rfl]
    cases g : K.terms.prompted <;> rw [g] at told
    · exact ⟨e ▸ f.told_flat (U := V) E k le told, nofun⟩
    · have := e ▸ f.told_behind (U := V) E k le told
      exact ⟨this.1, by rintro _ ⟨⟩; exact ⟨⟨sizes, if_pos (Option.isSome_of_mem g), g, this.2.1⟩, this.2.2⟩⟩
  refine ⟨⟨y, by rw [e]; exact single_ten, by rw [e]; nofun⟩, ⟨takes (X, r.text) rfl, ⟨v.trans_le few, ?_⟩, ?_, ⟨key.1.1, key.1.2.1⟩, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, key.1.2.2, u⟩
  · exact top.trans (congrArg (_ + ·.toNat) behind.symm)
  rotate_left
  · exact ⟨k.2.2.1, ok, (absurd rfl ·)⟩
  rotate_left
  · exact x.blank (by rw [e]; exact f.served)
  · exact fun P => blank P k.2.2.1 ok roomy
  · intro _; split
    · rw [s, show K.terms.prompted = none from ‹_›]; exact sizes
    · exact key.2 _ ‹_›
  · rw [batch]; exact (e ▸ (f.whole (Says.Further.full T.unfed) E k le).2 :)
end
end Room.Ran
end Readable
