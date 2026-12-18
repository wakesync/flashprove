-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The constants of a closed key in bf16. -/
import Floats.Key
import Consts.Family
import Consts.Fitting
import Consts.Behind
set_option maxRecDepth 10000
namespace Readable.Room
open KL KL.Klv KL.Bridge Roll Consts
/-- Closed tests on a frame's layout. -/
structure Framed (Z : Bf16.Frame) (n : ℕ) : Prop where
  cut : let _ := floatAt Z 956301312; guardFits ∧ volume Model.channels = Z.width ∧ 0 < Z.width
  fit : let _ := floatAt Z 956301312; Bfloat.fits (Bf16.words Z) [] Bfloat.oracles
  (tests : FloatTests (byLayer n (setShapes (base Z 64 16).sets)) (base Z 64 16)) (small : gains Z)
/-- And on the numbers of inputs. -/
structure Numbered (x : Inputs) (P : Papers) (Z k bound) : Prop where
  is : x.lineup = .exact Z 64 16 k ∧ x.rowLength = 956301312
  stock : Stock x.terms 262144 Z.width
  listed : (x.lineup, P.terms, P.slots, P.spans) ∈ Floats.keys
  counts : let _ := x.floats Z k; x.Counts P Direct.Dy.ends bound ∧ Bfloat.supported ∧ Direct.Dy.batch.longest = x.terms.rows / 32 ∧
    (x.packed → P.spans = 32 ∨ 64 < P.spans)
  whole : x.lineup.whole (Small.worked x.lineup P.terms P.slots P.spans) P.terms.toManner = some (@Direct.Dy.whole (x.floats Z k))
variable {r : Room} {K : Key} {passes files d} {P : Papers} {Z n k bound} (l : Framed Z n)
include l
theorem Numbered.exact {x : Inputs} (m : Numbered x P Z k bound) : @x.Exact (x.floats Z k) 64 16 k := by
  obtain ⟨⟨U, row⟩, s, -, ⟨-, c, e, -⟩, -⟩ := m; refine ⟨⟨U, rfl⟩, ?_, c, e⟩; clear c e U
  obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩ := x; obtain ⟨⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, -, ⟨⟩, -⟩ := id s; cases row
  exact decide_eq_true ⟨⟨l.fit, guard_fits (O := _) (l.cut.2.1.symm ▸ s :) l.cut.1⟩, (by decide : 2 ^ 15 ∣ 956301312), rfl,
    (Nat.sub_add_cancel l.cut.2.2).trans l.cut.2.1.symm⟩
theorem Numbered.placed {x : Inputs} (m : Numbered x P Z k bound) {T} : let _ := x.floats Z k
    let L : Setup := ⟨Bfloat.laidOut Bfloat.kinds [] Bfloat.oracles, x.lineup⟩; InFrames T Bfloat.stackFrame guardFrame x.terms →
    (∀ W ∈ x.lineup.whole (unshared T L) T.terms.toManner, W.ok) → WellLaid T L := by
  obtain ⟨⟨a, b⟩, -⟩ := of_decide_eq_true (m.exact l).2.1; obtain ⟨⟨U, -⟩, s, -⟩ := m; rw [U]; clear U; intro _ _ F
  obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩ := x; obtain ⟨⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, -, ⟨⟩, -⟩ := s
  refine InFrames.exact (M := _) F b l.small lines a l.tests ?_
  rw [pairAt, F.terms]; exact List.forall_mem_singleton.2 (@Matches.mk (_) _ rfl rfl ((Nat.sub_add_cancel l.cut.2.2).trans l.cut.2.1.symm)
    lines.symm rfl rfl (show 8 * 64 * 16 * 32 = 262144 from rfl))
variable (m : Numbered r.inputs P Z k bound) (h : r.Went passes K)
include m
theorem Numbered.setup : let _ := r.inputs.floats Z k; r.setup = ⟨Bfloat.laidOut Bfloat.kinds [] Bfloat.oracles, r.inputs.lineup⟩ := by
  intro _; rw [Room.setup, (m.exact l).texts.1]; rfl
theorem Numbered.ready : r.Ready := let _ := r.inputs.floats Z k; (m.exact l).ready
include h
attribute [local irreducible] Room.labels Direct.Dy.whole
theorem Numbered.tied (H A) : tied (K.listing.papers (r.labels files K.listing) H A) r.setup := have e := m.setup l
  (h.counts (m.ready l).1 m.counts.1 (e ▸ rfl)).1.tied H A (e ▸ List.isEmpty_iff.2 (let _ := r.inputs.floats Z k; Bfloat.lying.tidy_nil))
theorem Numbered.measured {H} {A : Asides} (door : A.batch.door.lets True) : let N := r.labels files K.listing; let T := K.listing.papers N H A
    let W := @Direct.Dy.whole (r.inputs.floats Z k); (WellLaid T r.setup ∧ WellLaid T.unfed r.setup) ∧
    (∀ v, v = 256 → K.listing.Measured N r.setup W { T.unfed with verdicts := v }) ∧ Cut W.ends (K.listing.slim N).part.own ∧ K.terms.question ≠ 0 := by
  intro N T W; let _ := r.inputs.floats Z k; have u := m.exact l; have seats := u.ready.1; have e := m.setup l
  obtain ⟨f, -, -, own⟩ := h.counts (files := files) seats m.counts.1 (e ▸ rfl)
  obtain ⟨_, t, ⟨-, spans, -⟩, F⟩ := h.texts; cases u.texts.1.symm.trans t
  let U : Papers := { T.unfed with verdicts := 256 }; let y := (r.setup.lineup, U.terms, U.slots, U.spans)
  have is : y = (r.inputs.lineup, P.terms, P.slots, P.spans) := Prod.ext rfl (Prod.ext f.same.1 (Prod.ext f.same.2.1 f.same.2.2.1))
  have k : Small.Meets r.setup.lineup U.terms U.slots U.spans U.verdicts := Floats.meets y (List.mem_append_left _ (is ▸ m.listed))
  obtain ⟨suits, served⟩ := Floats.suits y (is ▸ m.listed)
  have flat : ¬r.setup.lineup.spread := by simp [Room.setup, m.is.1, Ends.Lineup.spread]
  have ok W w := of_decide_eq_true (List.all_eq_true.1 k.2.2.2.1.1 W (Option.mem_toList.2 w))
  have x : WellLaid T r.setup := e ▸ m.placed l (F N H A door _ (.head _)) ok
  have whole := (congrArg (fun y => y.1.whole (Small.worked y.1 y.2.1 y.2.2.1 y.2.2.2) y.2.1.toManner) is).trans m.whole
  obtain ⟨_, _, _, t⟩ := h.tested; obtain ⟨-, -, -, -, -, q, -, behind⟩ := of_decide_eq_true t
  have lists := (h.lists seats).length_eq; have c : U.classes = 42 := if_pos (h.formed seats).1.2.2
  suffices z : K.listing.Measured N r.setup W U by
    refine ⟨⟨x, e ▸ m.placed l (F N H A door _ (.tail _ (.head _))) ok⟩, fun _ v => v ▸ z, ?_, f.terms ▸ q⟩
    erw [own, ← (z.ok ⟨rfl, rfl, rfl⟩).2.2]; exact cut_numbered fun _ _ => rfl
  suffices z : K.listing.sizesOf N r.setup = Small.worked y.1 y.2.1 y.2.2.1 y.2.2.2 ∧ _ from
    ⟨⟨x.word, .inl x.tidy, x.empty, x.fits⟩, ⟨z.1 ▸ whole, x.word⟩, served.resolve_right flat, z.2, k.sides.1⟩
  rw [Key.sizesOf, Small.worked] at *; cases g : r.inputs.packed
  · have none : K.listing.batch.lists = [] := List.length_eq_zero_iff.1 (lists.trans (by simp [g]))
    have le : U.spans ≤ 1 := by show ite _ _ K.spans ≤ 1; rw [spans, g]; split <;> simp
    rw [if_pos le] at suits; rw [if_pos none, if_pos none, if_pos le]; refine ⟨rfl, ?_⟩
    simp only [flatSizes, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq]
    exact ⟨⟨c, (k.whole le suits).1⟩, (Door.spares_open door).2 trivial⟩
  have some : K.listing.batch.lists ≠ [] := fun a => by simp [g, show K.batch.lists = [] from a] at lists
  have p : K.terms.prompted = none := Option.not_isSome_iff_eq_none.1 fun a => behind (f.terms ▸ a) g
  have s : U.spans = K.spans := if_neg (show ¬K.terms.prompted.isSome by simp [p])
  have wide : U.spans = 32 ∨ 64 < U.spans := (show U.spans = _ from f.same.2.2.1) ▸ m.counts.2.2.2 g
  have lt : 1 < U.spans := by omega
  rw [if_neg lt.not_ge] at suits; rw [if_neg some, if_neg some, if_neg lt.not_ge]; refine ⟨rfl, ?_⟩
  obtain ⟨a, b, i, j⟩ := (k.packed lt suits).1; have le := Nat.le_of_dvd a (Nat.dvd_of_mod_eq_zero b)
  have lists := h.placed seats N H A g p; rw [← s] at lists
  have reach : Bridge.reach U r.setup = U.spans := by rw [Bridge.reach, if_neg (by simp [flat, lt])]; split_ifs with c; exacts [rfl, by simp only [c, false_and, or_false] at i; omega]
  refine Even.need_nil.2 (decide_eq_true ⟨⟨c, runs_fit U (by omega) (fun q m j x => ((lists.2.2 q m).2.2 j x).trans_le (Nat.zero_le _)) (by omega)⟩, a, b,
    ⟨i, (absurd door ·)⟩, j.1, j.2, lists.1, lists.2.1, fun q m => (lists.2.2 q m).imp (fun a _ => a) (.imp_right fun z j x y => ?_)⟩)
  exact (z j x).trans (if_pos (show j < 32 by omega)).symm
theorem Numbered.ties {more H A} (room : _root_.Texts.Room d P r.inputs.lineup r.text more) :
    let v : Variant := ⟨K.listing, r.labels files K.listing, H, A, r.setup, r.further files K.listing H A more⟩; let T := v.files.schedules
    WellLaid T r.setup → v.Tied d r.text ∧ ∀ q ∈ v.further, q.1.takes T r.setup r.text := fun x =>
  ((h.counts (m.ready l).1 m.counts.1 (m.setup l ▸ rfl)).1.ties H A room (m.tied l h ..) x.read x.rows
    (List.isEmpty_iff.2 ((if_neg (by simp [Room.setup, m.is.1])).trans x.onto)) x.free).imp_right (·.1)
omit m
/-- **Under the stock safeguard.** -/
theorem Numbered.stocked (m : Numbered r.inputs P Z k 256) (p : P.terms.prompted = none) (room : _root_.Texts.Room d P r.inputs.lineup r.text false) :
    K.listing.ExactConstant (r.labels files K.listing) r.setup (@Direct.Dy.whole (r.inputs.floats Z k)) none d r.text := by
  unfold Key.ExactConstant; intro v T; obtain ⟨⟨x, -⟩, z, c⟩ := m.measured (files := files) (H := v.picks) (A := v.asides) l h (Door.opened_lets.2 trivial)
  obtain ⟨f, b, -⟩ := h.counts (files := files) (m.ready l).1 m.counts.1 (m.setup l ▸ rfl)
  exact ⟨⟨z _ b, (congrArg (·.prompted) f.same.1).trans p, (congrArg (·.test.told) f.terms).trans (congrArg (·.told) m.stock.1.2.2.2)⟩, c, x.blank (z _ rfl).served, (m.ties l h room x).1⟩
/-- Tests on the safeguard's rows behind a classifier. -/
def _root_.Readable.Inputs.Rowed (x : Inputs) (Z : Bf16.Frame) (k : ℕ) : Prop := let _ := x.floats Z k; let X := _root_.Texts.told true (unfiledAt 32768 4)
  (∀ q ∈ Bfloat.weightNames Bfloat.kinds [], q.2.1.key ≠ "safeguard/word_rows") ∧ (rawSizes [guardLaid]).2 = 2 ^ 22 ∧ rawLength [guardLaid] = 2 ^ 20 ∧
  (let C := Says.Further.cut (_root_.Texts.small x.terms 0 0 false 0 0) ⟨⟨[], [guardLaid]⟩, x.lineup⟩; (C.1, C.2, C.3) = (2048, 512, 12)) ∧
  let names := X.shown ++ [X.last]; X.items = names.map .inl ∧ names.map X.place = Model.shown
instance (x : Inputs) (Z k) : Decidable (x.Rowed Z k) := by unfold Inputs.Rowed; infer_instance
omit l h in
theorem cut_eq [Bfloat] (names : ∀ q ∈ Bfloat.weightNames Bfloat.kinds [], q.2.1.key ≠ "safeguard/word_rows") {T : Papers} {U q} (t : T.terms = q) :
    Says.Further.cut T ⟨Bfloat.laidOut Bfloat.kinds [] Bfloat.oracles, U⟩ = Says.Further.cut (_root_.Texts.small q 0 0 false 0 0) ⟨⟨[], [guardLaid]⟩, U⟩ := by
  have : (Bfloat.laid Bfloat.kinds [] Bfloat.oracles).find? (·.n.key = "safeguard/word_rows") = none := List.find?_eq_none.2 fun x u => by
    obtain ⟨_, i, rfl⟩ := List.mem_map.1 (Bfloat.lying.perm.mem_iff.1 u); obtain ⟨_, j, rfl⟩ := List.mem_map.1 i
    exact fun c => names _ (spotsOf_named j).1 (of_decide_eq_true c)
  unfold Says.Further.cut pairAt; rw [show (Bfloat.laidOut Bfloat.kinds [] Bfloat.oracles).only .guard = _ from Bfloat.lying.only_guard, t]
  simp only [Bfloat.laidOut, List.headD_cons, List.find?_append, this, Option.none_or]; rfl
omit l in
set_option maxHeartbeats 800000 in
attribute [local irreducible] Says.Further.cut guardLaid Room.setup Floats.frame in
/-- **Behind a classifier.** -/
theorem Numbered.classed (l : Framed Floats.frame n) (m : Numbered r.inputs P Floats.frame k 512) {length} (listed : (k, length, P.slots) ∈ [(7, 1024, 96), (6, 2048, 48), (4, 4096, 16)])
    (p : P.terms = Floats.terms length (some 96) ∧ P.spans = 0) (rowed : r.inputs.Rowed Floats.frame k) (room : _root_.Texts.Room d P r.inputs.lineup r.text true)
    (tells : _root_.Texts.tells (.ofText P (_root_.Texts.unlaid r.inputs.lineup) r.text "") true) :
    K.listing.ExactConstant (r.labels files K.listing) r.setup (@Direct.Dy.whole (r.inputs.floats Floats.frame k)) (_root_.Texts.told true (unfiledAt 32768 4)) d r.text := by
  unfold Key.ExactConstant; intro v T; let _ := r.inputs.floats Floats.frame k; have e := m.setup l
  obtain ⟨⟨x, x'⟩, z, c⟩ := m.measured (files := files) (H := v.picks) (A := v.asides) l h (Door.opened_lets.2 trivial)
  obtain ⟨f, b, -⟩ := h.counts (files := files) (m.ready l).1 m.counts.1 (e ▸ rfl); obtain ⟨names, size, long, cut, -⟩ := rowed
  have t : K.terms = _ := f.same.1.trans p.1; have U : r.setup.lineup = Floats.short k := e ▸ m.is.1
  have only : r.setup.only .guard = [guardLaid] := e ▸ Bfloat.lying.only_guard
  have := m.ties (H := v.picks) (A := v.asides) l h room x
  rw [Room.further, if_pos rfl, _root_.Texts.told_eq f.laid (f.like ..) (U.trans m.is.1.symm ▸ tells :), _root_.Texts.filed, only, size, long] at this
  have c' : Says.Further.cut T.unfed r.setup = ⟨2048, 512, 12⟩ :=
    (e ▸ cut_eq names f.terms).trans (congrArg (fun y : ℕ × ℕ × ℕ => Says.Facts.Cut.mk y.1 y.2.1 y.2.2) cut)
  replace z := z (2 ^ T.unfed.terms.bits) (congrArg (2 ^ ·.bits) t)
  have w := m.whole; rw [p.1, p.2, m.is.1, Small.worked, if_pos zero_le_one] at w
  replace w : Floats.behind k length P.slots = Direct.Dy.whole := by unfold Floats.behind Floats.short; exact Option.get_of_eq_some _ w
  obtain ⟨free, -, told⟩ := Floats.tried listed; rw [w] at free told
  obtain ⟨⟨a₁, a₂, a₃⟩, a₄, a₅⟩ := Floats.told_ok free told (X := _root_.Texts.told true (unfiledAt 32768 4)) ⟨rfl, rfl⟩
  obtain ⟨s, facts⟩ := Floats.behind_sizes (X := _root_.Texts.told true (unfiledAt 32768 4)) rfl ⟨rfl, rfl⟩ _ listed
  have same : T.unfed.terms = _ ∧ T.unfed.slots = P.slots ∧ T.unfed.spans = 0 := ⟨t, f.same.2.1, f.same.2.2.1.trans p.2⟩
  dsimp only at s facts; rw [← same.1, ← U] at s facts; rw [← same.2.1, ← same.2.2] at s; rw [← c', ← long, ← only] at facts
  obtain ⟨Y, one⟩ : ∃ Y, pairAt T.unfed r.setup Ends.oneSlot = [Y] := by rw [pairAt, Setup.members, U]; exact ⟨_, rfl⟩
  have y : Y ∈ pairAt T.unfed r.setup Ends.oneSlot := one ▸ .head _
  obtain ⟨_, _, _, g⟩ := h.tested; have q : K.listing.terms.prompted = some 96 := congrArg (·.prompted) t
  have none : K.listing.batch.lists = [] := List.length_eq_zero_iff.1 ((h.lists (m.ready l).1).length_eq.trans
    (congrArg _ (if_neg ((of_decide_eq_true g).2.2.2.2.2.2.2 (f.terms ▸ Option.isSome_of_mem q)))))
  refine ⟨⟨z, ⟨this.2 _ rfl, ⟨b.trans_le (by decide), congrArg (fun t => t.bits + t.prompted.isSome.toNat) t.symm⟩, fun Y u => ⟨⟨(facts Y u).2.1, ?_⟩, (absurd rfl ·)⟩, ?_, ?_, fun _ =>
    x'.further Y y _ _ _ rfl rfl (z.ends _ (List.mem_map_of_mem y)) (facts Y y).2.1 ((facts Y y).1 ▸ (facts Y y).2.2)⟩, rfl, rfl, rfl, rfl, rfl⟩, c, x.blank z.served, this.1⟩
  · rw [Says.Further.marked, one] at *; cases List.mem_singleton.1 u; rfl
  · rw [Key.floatJob, if_pos none, q]; exact ⟨a₁, ⟨⟨a₂, a₃⟩, b.ge⟩, a₄⟩
  · rw [q]; rintro _ ⟨⟩
    exact ⟨Floats.behind_ok (same.2.1 ▸ listed) ⟨U, same.1, same.2.2⟩, ⟨s.1, List.ne_nil_of_length_eq_add_one f.laid, s.2⟩, a₅⟩
end Readable.Room
namespace Readable
open KL Direct
/-- **A set in bf16**: closed tests. -/
structure Floating extends Roster where
  (frame : Bf16.Frame) (turn : Fin (last + 1) → ℕ) (papers : Fin (last + 1) → Klv.Papers) (bound : ℕ)
  (framed : Room.Framed frame 51) (numbered : ∀ i, Room.Numbered (room i).inputs (papers i) frame (turn i) bound)
  (labels : ∀ i, (room i).Apart) (like : ∀ i, (room i).Like (room 0)) (whole : restricted = fun _ => false)
  once : ∀ i, let M i := (room i).inputs.floats frame (turn i); (M i).once' = (M 0).once' ∧ @Bfloat.Hushed (M i) further
  constants : ∀ i files passes K, let r := room i; r.Went passes K → K.listing.ExactConstant (r.labels files K.listing) r.setup
    (@Dy.whole (r.inputs.floats frame (turn i))) further ⟨spec.toSpec, parameters.value, entry i, [], spec.contents⟩ r.text
namespace Floating
variable (F : Floating)
@[reducible] def model (i : Fin (F.last + 1)) : Bfloat := (F.room i).inputs.floats F.frame (F.turn i)
theorem went {i passes K} (e : key (F.room i).inputs passes = .ok K) (t : K.tested (F.room i).inputs F.most F.places (i = 0)) : (F.room i).Went passes K :=
  ⟨e, ⟨_, _, _, t⟩, ((F.numbered i).ready F.framed).2.1, F.labels i⟩
noncomputable def family : OpenFamily := have u i := (F.numbered i).exact F.framed
  { F with
    format := @Bfloat.inFormat (F.model 0), shape := let _ := F.model 0; inShape, ready i := (F.numbered i).ready F.framed
    job i K N := (K.exactJob N (@Dy.whole (F.model i)) F.further, K.exactMeant N (F.room i).setup F.further)
    akin i := ⟨F.like i, (u i).akin (u 0) (F.once i).1 (F.like i).files⟩, tied i _ _ _ e t := (F.numbered i).tied F.framed (F.went e t) }
theorem owes : F.family.Exact F.model := ⟨fun i => ⟨⟨_, _, _, (F.numbered i).exact F.framed⟩, (F.once i).symm⟩, fun _ _ _ => rfl, ⟨rfl, rfl, F.whole⟩,
  fun i _ _ _ t k => F.constants i _ _ _ (F.went k.key t)⟩
end Floating
end Readable
