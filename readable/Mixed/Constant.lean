-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The constants of a closed key with all kinds. -/
import Mixed.DoorKey
import Mixed.Laid
import Direct.Made
import Consts.Roomed
import Consts.Small
import Consts.Fitting
namespace Readable.Room
open KL KL.Klv KL.Bridge Roll Consts
variable {r : Room} {K : Key} {passes files most places first d} {P : Papers} {Z S n k} {Y : Bf16.Mix.Whole}
/-- Closed tests on the numbers of the inputs. -/
structure Mixes (r : Room) (P : Papers) (Z S k) (Y : Bf16.Mix.Whole) : Prop where
  is : r.inputs.lineup = .hybrid Z S 64 16 k
  counts : r.inputs.Counts P Y.ends 256 ∧ r.Apart
  flat : r.inputs.packed = false ∧ P.terms.prompted = none ∧ P.terms.test.told = 0
  blend : let U := r.inputs.lineup
    U.blend (Small.batch U P.terms P.slots P.spans) P.terms.toManner = some Y
  meets : let U := r.inputs.lineup; Small.Meets U P.terms P.slots P.spans 256 ∧ U.suits (Small.batch U P.terms P.slots P.spans)
  stock : Stock r.inputs.terms 262144 Z.width
/-- And on the frame's layout. -/
structure Lies (row : ℕ) (Z : Bf16.Frame) (S : Bf16.Mix.Sizes) (n : ℕ) : Prop where
  cut : let _ := floatAt Z row; guardFits ∧ volume Model.channels = Z.width ∧ 0 < Z.width
  fit : let _ : Mixed := { floatAt Z row with sizes := S }; let m := volume Mixed.tenants.rows
    Bfloat.fits (S.plan Z).shapes [("all/tenants", [m])] Mixed.oracles ∧ m = Bf16.Mix.Sizes.bits Z ∧ Z.mix = [] ∧ Z.bound = false
  tests : MixTests (byLayer n (setShapes ((base Z 64 16).sets ++ (S.laid Z).sets))) (base Z 64 16) (S.laid Z)
  (small : gains Z) (tidy : S.tidy Z)
theorem Lies.placed {x : Inputs} (l : Lies x.rowLength Z S n) (U : x.lineup = .hybrid Z S 64 16 k) (s : Stock x.terms 262144 Z.width) {X L T}
    (e : x.texts = .ok X) (lay : L ∈ X.layout) (F : InFrames T X.modelFrame X.guardFrame x.terms) : let L : Setup := ⟨L, x.lineup⟩
    x.lineup.suits (unshared T L) → (∀ Y ∈ x.lineup.blend (unshared T L) T.terms.toManner, Y.toWhole.ok) → WellLaid T L := by
  obtain ⟨cut, fit, t, small, tidy⟩ := l; rw [Inputs.texts, U] at e; cases e; cases lay; rw [U]
  obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩ := x; obtain ⟨⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, -, ⟨⟩, -⟩ := id s
  refine InFrames.hybrid (M := _) F (guard_fits (O := _) (cut.2.1.symm ▸ s :) cut.1) small lines fit.2 fit.1 t tidy ?_
  rw [pairAt, F.terms]; exact List.forall_mem_singleton.2 (@Matches.mk (_) _ rfl rfl ((Nat.sub_add_cancel cut.2.2).trans cut.2.1.symm)
    lines.symm rfl rfl (show 8 * 64 * 16 * 32 = 262144 from rfl))
theorem Lies.fits {x : Inputs} (l : Lies x.rowLength Z S n) (s : Stock x.terms 262144 Z.width) (spans slots atOnce) :
    let _ : Mixed := { x with frame := Z, sizes := S, cards := 8, spans, slots, atOnce }
    Bfloat.fits Mixed.kinds Mixed.more Mixed.oracles ∧ guardFits := by
  obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩ := x; obtain ⟨⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, -, ⟨⟩, -⟩ := id s
  exact ⟨l.fit.1, guard_fits (O := _) (l.cut.2.1.symm ▸ s :) l.cut.1⟩
variable (m : r.Mixes P Z S k Y) (t : K.tested r.inputs most places first)
include m t
theorem Mixes.fits (seats : r.inputs.Seated) (twins : r.inputs.Twinned) (key : Readable.key r.inputs passes = .ok K) :
    r.Fits files K.listing P ∧ K.listing.batch.lists = [] ∧ K.verdicts = 256 ∧ r.setup.tidy = [] := by
  obtain ⟨⟨⟨a1, a2, a3, a4, a5, a6⟩, -, v, z⟩, apart⟩ := m.counts; obtain ⟨p, q, -⟩ := m.flat
  obtain ⟨X, o⟩ := key_opened key; obtain ⟨n, -, lists, -⟩ := of_decide_eq_true t
  obtain ⟨⟨tidy, -⟩, -, ⟨-, s, terms, -⟩, laid⟩ := key_formed (H := {}) seats twins key n.1 n.2.2.2 fun _ => rfl
  have none : K.listing.batch.lists = [] :=
    List.length_eq_zero_iff.1 (laid.lists.length_eq.trans ((List.length_map _).symm.trans ((congrArg _ lists).trans (by simp [p]))))
  have u := terms.trans a1; have free : ¬K.listing.terms.prompted.isSome := by simp [u, q]
  have spans : K.spans = P.spans := (congrArg (·.spans) o.is).trans (by simpa [a1, q] using a3)
  have one : r.setup.laid.length = 1 ∧ r.setup.tidy = [] := by
    have k (M : Mixed) : let L := Bfloat.laidOut Mixed.kinds Mixed.more Mixed.oracles; L.laid.length = 1 ∧ L.tidy = [] := ⟨rfl, Mixed.lying.tidy_nil⟩
    rw [setup, Inputs.texts, m.is]; exact k _
  refine ⟨⟨⟨u, s.trans a2, (if_neg free).trans spans, (congrArg List.isEmpty ((if_neg free).trans none)).trans (by simpa [p, a1, q] using a4),
    (congrArg (·.scores) o.is).trans a5, (congrArg (·.hottest) o.is).trans a6⟩, terms, ⟨fun y w a low e => ?_, z⟩,
    (congrArg (·.strings) o.is).trans_ne (show matrixStrings ≠ [] by decide +kernel), one.1, apart⟩, none,
    (congrArg (·.verdicts) o.is).trans (by rw [o.texts] at v; exact of_decide_eq_true v), one.2⟩
  obtain ⟨y, u, v⟩ := List.mem_filterMap.1 w; have := (tidy.safeguard.data y u).2
  split at v <;> cases v <;> cases e; exact absurd (this _ _ _ ‹_›) (by decide)
theorem Mixes.tied (seats : r.inputs.Seated) (twins : r.inputs.Twinned) (key : Readable.key r.inputs passes = .ok K) (H A) :
    tied (K.listing.papers (r.labels files K.listing) H A) r.setup :=
  have f := m.fits t seats twins key; f.1.tied H A (List.isEmpty_iff.2 f.2.2.2)
/-- **The constants**, at any circuits. -/
theorem Mixes.constant (l : Lies r.inputs.rowLength Z S n) (room : _root_.Texts.Room d P r.inputs.lineup r.text false) :
    let N := r.labels files K.listing; r.inputs.Made passes K N r.setup → K.listing.MixConstant N r.setup Y d r.text := by
  intro N h
  obtain ⟨fits, none, bound, -⟩ := m.fits (files := files) t h.seats h.twinned h.key; obtain ⟨-, q, told⟩ := m.flat; have f := h.formed
  obtain ⟨X, o⟩ := key_opened h.key; obtain ⟨own, -, terms, -⟩ := key_owns h.seats h.key; have u : K.terms = P.terms := fits.same.1
  have free : ¬K.terms.prompted.isSome := by simp [u, q]
  let v := K.listing.mixVariant N r.setup Y; let T := v.files.schedules
  have door : T.part.door.lets True := Door.opened_lets.2 trivial
  have same : T.terms = P.terms ∧ T.slots = P.slots ∧ T.spans = P.spans := ⟨fits.same.1, fits.same.2.1, fits.same.2.2.1⟩
  have batch : unshared T r.setup = Small.batch r.inputs.lineup P.terms P.slots P.spans := by rw [← same.1, ← same.2.1, ← same.2.2]; rfl
  have meets : Small.Meets r.setup.lineup T.unfed.terms T.unfed.slots T.unfed.spans T.unfed.verdicts := by
    erw [same.1, same.2.1, same.2.2, show T.unfed.verdicts = 256 from bound]; exact m.meets.1
  have suits : r.inputs.lineup.suits (unshared T r.setup) := batch ▸ m.meets.2
  have served : r.setup.lineup.served := by rw [show r.setup.lineup = _ from m.is]; exact l.tidy
  have F := in_frames h.key o.texts N v.picks v.asides (Door.opened_lets.2 trivial)
  have x : WellLaid T r.setup := l.placed m.is m.stock o.texts (h.layout.2 _ o.texts) ⟨F.1, F.2, nofun, F.4, F.5⟩ suits (meets.blank served).2
  have tied := fits.ties v.picks v.asides room (f.tied ..) x.read x.rows
    (List.isEmpty_iff.2 ((if_neg (by simp [Room.setup, m.is])).trans x.onto)) x.free
  have blend := m.blend; dsimp only at blend; rw [← batch, ← same.1] at blend
  have all : Y.Z.mix = [] := by rw [m.is] at blend; exact Option.some.inj blend ▸ l.fit.2.2.1
  refine ⟨⟨x.word, .inl x.tidy, x.empty, x.fits⟩, ⟨blend, x.word, all⟩, served, none, ?_, meets.sides.1, u ▸ ⟨q, told⟩, ⟨?_, terms ▸ (of_decide_eq_true t).2.2.2.2.2.1⟩,
    x.blank served, tied.1⟩
  · simp only [flatSizes, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq]
    exact ⟨⟨if_pos f.indexed, (meets.whole (f.spans.2.2.2.1 none ▸ (if_neg free).le) suits).1⟩, (Door.spares_open door).2 trivial⟩
  · have e := ((meets.whole (f.spans.2.2.2.1 none ▸ (if_neg free).le) suits).1.2.2.2.2.1 _
      ((Ends.Lineup.blend_is blend).2.2.2.1 ▸ List.mem_cons_self)).1
    have : (K.listing.slim N).part.own = Roll.numbered Y.ends.toTerms (ownShape Y.ends) := by
      rw [show Y.ends.toTerms = _ from e.trans terms, ← m.counts.1.2.1]; show K.batch.own.map _ = _; rw [own.1, List.map_map]; rfl
    exact this ▸ cut_numbered fun _ _ => rfl
end Readable.Room
