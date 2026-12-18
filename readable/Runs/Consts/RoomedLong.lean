-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The constants of a closed key for long requests in bf16. -/
import Consts.Roomed
import Consts.Laid.Bf16Placed
import Consts.Floats
import Chain.DoorKey
import Direct.OpenFamily
namespace Readable.Room
open KL KL.Klv KL.Bridge Roll Consts
variable {r : Room} {n P Y T}
theorem laid_long {Z m} (U : r.inputs.lineup = .far Z 64 16 n P) (e : r.inputs.texts = .ok Y) (small : gains Z ∧ 130 ≤ Z.width)
    (c : let _ := floatAt Z r.inputs.rowLength; (guardFits ∧ volume Model.channels = Z.width ∧ 0 < Z.width) ∧
      Bfloat.fits (Bf16.words Z) [] Bfloat.oracles) (t : FloatTests (byLayer m (setShapes (base Z 64 16).sets)) (base Z 64 16))
    (s : r.inputs.terms.toManner = (Floats.terms 0).toManner ∧ r.inputs.terms.vocabulary = 262144) : let L := r.setup
    (L.laid.length = 1 ∧ L.tidy = []) ∧ ∀ T, InFrames T Y.modelFrame Y.guardFrame r.inputs.terms →
    (∀ W ∈ L.lineup.distant (unshared T L) T.terms.toManner, W.ok) →
    WellLaid T L ∧ ∃ w : (T.guarded (pairMeaning T L)).model.Weights, L.lineup.hushed (L.at .weight w.1 w.1) := by
  have tidy (M : Bfloat) : (Bfloat.laidOut (Bf16.words M.frame) [] Bfloat.oracles).tidy = [] := Bfloat.lying.tidy_nil
  unfold setup; rw [e]; rw [Inputs.texts, U] at e; cases e; rw [U]; dsimp only [Except.toOption, Option.bind, Option.getD]
  obtain ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ := r; obtain ⟨⟨⟩, ⟨⟩⟩ := s; obtain ⟨⟨a, b, c⟩, fit⟩ := c
  refine ⟨⟨rfl, tidy _⟩, fun T F => InFrames.far (M := _) F
    (guard_fits (O := _) ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, small.2.trans_eq b.symm⟩ a) small.1 lines fit t ?_⟩
  rw [pairAt, F.terms]
  exact List.forall_mem_singleton.2 (@Matches.mk (_) _ rfl rfl ((Nat.sub_add_cancel c).trans b.symm) lines.symm rfl rfl
    (show 8 * 64 * 16 * 32 = 262144 from rfl))
theorem Ready.long (h : r.Ready) {passes K Z X d} (e : Readable.key r.inputs passes = .ok K)
    (ran : K.Numbers ∧ K.batch.laid.filterMap listOf = []) (labels : r.Apart)
    (U : r.inputs.lineup = Floats.long n P) (row : r.inputs.rowLength = 956301312 ∧ r.inputs.packed = false)
    (s : Z.terms.toManner = (Floats.terms 0).toManner ∧ Z.terms.vocabulary = 262144)
    (listed : (Floats.long n P, Z.terms, Z.slots, 1) ∈ Floats.keys) (c : r.inputs.Counts Z (byRequest X) 256)
    (is : X = ⟨Floats.frame, P, 64, 16, n, 8, Z.slots / 1, Z.terms.rows / 32, Z.terms.toManner, false⟩)
    (room : _root_.Texts.Room d Z r.inputs.lineup r.text false) (files) : let N := r.labels files K.listing
    (∀ H A, tied (K.listing.papers N H A) r.setup) ∧ K.listing.FarConstant N r.setup X d r.text := by
  intro N
  obtain ⟨⟨tidy, -, indexed, -⟩, -, ⟨own, slots, terms, -⟩, laid⟩ := key_formed (H := {}) h.1 h.2.1 e ran.1.1 ran.1.2.2.2 fun _ => rfl
  obtain ⟨Y, o⟩ := key_opened e; obtain ⟨⟨a, b, a3, a4, a5, a6⟩, shapes, v, z⟩ := c
  have q : K.terms = Z.terms := terms.trans a; have p : K.terms.prompted = none := q ▸ congrArg (·.prompted) s.1
  have none : K.batch.lists = [] := List.length_eq_zero_iff.1 (laid.lists.length_eq.trans (congrArg _ ran.2))
  have one : K.spans = 1 := (congrArg (·.spans) o.is).trans (by simp [row.2])
  have no : ¬K.terms.prompted.isSome := by simp [p]
  rw [← show K.terms = _ from terms, p, row.2] at a3 a4; rw [o.texts] at v
  obtain ⟨⟨x, y⟩, well⟩ := laid_long U o.texts ⟨Floats.small, by decide⟩ (row.1 ▸ ⟨Floats.cut, Floats.laid_fits⟩) Floats.tests (a ▸ s)
  have f : r.Fits files K.listing Z := ⟨⟨q, slots.trans b, (if_neg no).trans (one.trans a3), (congrArg _ ((if_neg no).trans none)).trans a4,
    (congrArg (·.scores) o.is).trans a5, (congrArg (·.hottest) o.is).trans a6⟩, terms, ⟨fun q m a low e => by
      obtain ⟨y, u, v⟩ := List.mem_filterMap.1 m; have := (tidy.safeguard.data y u).2
      split at v <;> cases v <;> cases e; exact absurd (this _ _ _ ‹_›) (by decide), z⟩,
    (congrArg (·.strings) o.is).trans_ne (show matrixStrings ≠ [] by decide +kernel), x, labels⟩
  have tied H A := f.tied H A (List.isEmpty_iff.2 y)
  refine ⟨tied, ?_⟩
  let v' := K.listing.farVariant N r.setup X; let T := v'.files.schedules; have door : T.part.door.lets True := Door.opened_lets.2 trivial
  have sizes : (r.setup.lineup, T.terms, T.slots, T.spans) = (Floats.long n P, Z.terms, Z.slots, 1) :=
    Prod.ext U (Prod.ext q (Prod.ext f.same.2.1 (f.same.2.2.1.trans a3.symm)))
  have k := Floats.meets _ (List.mem_append_left _ (sizes ▸ listed)); have u := (Floats.suits _ (sizes ▸ listed)).1
  rw [← show T.verdicts = 256 from (congrArg Key.verdicts o.is).trans (of_decide_eq_true v : Y.verdicts = 256)] at k
  have le : T.spans ≤ 1 := (congrArg (·.2.2.2) sizes).le
  have whole := (Small.Meets.whole (T := T.unfed) k le (by rwa [Small.worked, if_pos le] at u)).1
  have far : r.setup.lineup.distant (unshared T r.setup) T.terms.toManner = some X :=
    is ▸ congrArg (fun y => y.1.distant (Small.batch y.1 y.2.1 y.2.2.1 y.2.2.2) y.2.1.toManner) sizes
  have ok := whole.2.2.2.2.2.2.1; have F := in_frames e o.texts N v'.picks v'.asides door
  obtain ⟨w, quiet⟩ := well T ⟨F.1, F.2, nofun, F.4, F.5⟩ ok
  have m : Remote T.unfed r.setup X := ⟨far, w.word⟩
  have fit : flatSizes T.unfed r.setup = [] := by
    simp only [Bridge.flatSizes, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq]
    exact ⟨⟨if_pos indexed, whole⟩, (Door.spares_open door).2 trivial⟩
  refine ⟨⟨⟨w.word, .inl w.tidy, w.empty, w.fits⟩, m, fit⟩, ⟨none, p, q ▸ congrArg (·.test.told) s.1⟩, (Small.Meets.sides (T := T.unfed) k).1, ?_,
    ⟨fun t => w.blank ((m.plain T Ends.oneSlot).2.2 t), quiet⟩,
    (f.ties _ _ room (tied ..) w.read w.rows (List.isEmpty_iff.2 ((if_neg (by simp [setup, U, Floats.long])).trans w.onto)) w.free).1⟩
  show Cut _ (K.batch.own.map _); rw [show K.batch.own = _ from own.1, List.map_map]
  erw [shapes, ← (m.sizes fit).2.2.1.trans terms]; exact cut_numbered fun _ _ => rfl
end Readable.Room
