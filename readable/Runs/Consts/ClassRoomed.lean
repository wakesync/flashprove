-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The numbers of a class's closed key. -/
import Consts.Roomed
import Consts.Small
import Direct.ClassFamily
import Direct.ClassKept
namespace Readable
open KL KL.Klv KL.Bridge Roll Consts
/-- The inputs give these numbers. -/
def Inputs.ClassCounts (x : Inputs) (C : Menu.Class) (Z : Papers) : Prop := let _ := C.outline Menu.allChannels
  (x.terms = Z.terms ∧ C.own.head!.shape.prod = Z.slots ∧ (if x.packed then x.terms.rows / 32 else 1) = Z.spans ∧ (!x.packed) = Z.lists.isEmpty ∧ x.scores = Z.scores ∧ x.hottest = Z.hottest) ∧
  verdicts = 256 ∧ _root_.Texts.spelling Z = [] ∧ (x.terms.prompted = none ∧ x.terms.test.told = 0) ∧ (x.packed → 1 < Z.spans) ∧ guardFits
instance (x : Inputs) (C Z) : Decidable (x.ClassCounts C Z) := by unfold Inputs.ClassCounts; infer_instance
theorem Room.setup_menu {r : Room} {C} (m : r.inputs.menu = some C) : r.setup = ⟨r.laid, r.inputs.lineup⟩ := by
  rw [setup]; cases e : r.inputs.texts; · rfl
  obtain ⟨_, -, rfl⟩ := Inputs.texts_menu m e; rfl
theorem only_guard' [Outline] {E : List Entry} (h : ∀ x ∈ E, x.n.kind = .weight) : Layout.only ⟨[], [E ++ guardLaid]⟩ .guard = [guardLaid] :=
  congrArg ([·]) ((List.filter_append ..).trans (congrArg₂ (· ++ ·) (List.filter_eq_nil_iff.2 fun x m => by simp [h x m]) (List.filter_eq_self.2 fun x m => by simp [guardLaid_kind x m])))
theorem guard_leaves [Outline] : ∀ y ∈ guardLaid, y.n.kind ≠ .weight ∧ ∀ t ∈ y.body, ∃ f ∈ t.fs, f.1 = .leaf guardWts := fun x m => by
  have k := guardLaid_kind x m; obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
  refine ⟨k ▸ nofun, List.forall_mem_singleton.2 ?_⟩
  unfold Spot.term; dsimp only; split <;> simp [show y.name.kind = _ from k]
/-- The checks on a layout, behind the open door. -/
def Checked (T : Papers) (L : Setup) : Prop := Cards.shapeFaults T L = [] ∧ Cards.roomFaults T L = [] ∧ Cards.estates T L = [] ∧ (Formed T L → pairBlank T L = []) ∧ L.empty 0 = [] ∧
  ((L.laid.headD []).find? (·.n = ⟨.weight, 0, "model/gain"⟩)).any fun x => List.Forall₂ (· ≤ ·) [0] (x.axes.map (·.top)) ∧ ontoBy T.part.door T.pair.modulus T.pair.shape [x] [] 0 [] = []
theorem Room.Classed.constant {r : Room} {C lines passes K most places first files Z d E shape D} [P : Menu.Depth] (c : r.Classed C lines) (e : Readable.key r.inputs passes = .ok K)
    (t : K.tested r.inputs most places first) (labels : r.Apart) (n : r.inputs.ClassCounts C Z) (is : r.inputs.lineup = .menu P D)
    (room : _root_.Texts.Room d Z r.inputs.lineup r.text false) (laid : r.laid = ⟨[], [E ++ @guardLaid (C.outline Menu.allChannels)]⟩)
    (within : ∀ x ∈ E, x.n.kind = .weight ∧ x.inside shape) (framed : ∀ Y, C.once.shapes = .ok Y → let f := (C.once.laid Y).1; [f.length - 1, f.cards * f.rows.sum - 1] = shape)
    (meets : Small.Meets (.menu P D) Z.terms Z.slots Z.spans 256) (suits : (Ends.Lineup.menu P D).served ∧ (Ends.Lineup.menu P D).suits (Small.worked (.menu P D) Z.terms Z.slots Z.spans))
    (checks : ∀ T : Papers, T.part.door.lets True → T.pair.shape = shape → T.terms = Z.terms → Checked T ⟨r.laid, .menu P D⟩) :
    let B := K.listing.blinded; let N := r.labels files B; (∀ H A, tied (B.papers N H A) r.setup) ∧ (r.inputs.ClassKeyed C lines passes K N r.setup →
      B.ClassConstant N r.setup (Menu.lined D Ends.oneSlot) ⟨Menu.linedHonest D, Menu.logit, Menu.linedBlank D⟩ d r.text) := by
  intro B N; let _ := C.outline Menu.allChannels
  obtain ⟨m, -, a, b, -, -, heats, -⟩ := of_decide_eq_true t
  obtain ⟨⟨tidy, coded, indexed, -⟩, -, listed⟩ := class_formed (H := {}) c.menu (Inputs.classed c.menu) e m.1 m.2.2.2 fun _ => rfl
  obtain ⟨-, slots, -⟩ := class_owns c.menu e; obtain ⟨X, o⟩ := key_opened e; have F := in_frames e o.texts N
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, v, z, stock, many, fit⟩ := n
  have terms : K.terms = r.inputs.terms := congrArg (·.terms) o.is; have spans : K.spans = Z.spans := (congrArg (·.spans) o.is).trans a3
  have none : ¬K.terms.prompted.isSome := by simp [terms, stock.1]
  have lists : List.Forall₂ (fun q (b : Bool) => q.2.1 = b ∧ (q.1, [K.slots - 1, K.spans - 1]) ∈ K.batch.shapes ∧ ∀ j < K.spans, q.2.2[j]! = 0) K.batch.lists (if r.inputs.packed then [false, true] else []) := by
    have l : List.Forall₂ _ K.batch.lists (K.batch.laid.filterMap listOf) := listed.lists
    generalize K.batch.lists = u, List.filterMap .. = v at l a b
    generalize r.inputs.packed = p at a; cases p
    · cases List.map_eq_nil_iff.1 a; cases l; exact .nil
    obtain _ | ⟨x, _ | ⟨y, _ | _⟩⟩ := l <;> simp only [List.map, List.cons.injEq, Prod.mk.injEq, if_true, reduceCtorEq, and_false] at a
    exact .cons ⟨x.1 ▸ a.1.2, (a.1.1 ▸ x.2 :), x.1 ▸ b _ (.head _)⟩ (.cons ⟨y.1 ▸ a.2.1.2, (a.2.1.1 ▸ y.2 :), y.1 ▸ b _ (.tail _ (.head _))⟩ .nil)
  have few : K.batch.lists.isEmpty = !r.inputs.packed := by have := lists.length_eq; revert this; cases K.batch.lists <;> cases r.inputs.packed <;> simp
  have setup := setup_menu c.menu; rw [is] at setup
  have fits : r.Fits files B Z := ⟨⟨terms.trans a1, slots.trans a2, (if_neg none).trans spans, (congrArg _ (if_neg none)).trans (few.trans a4), (congrArg (·.scores) o.is).trans a5,
    (congrArg (·.hottest) o.is).trans a6⟩, terms, ⟨fun q m a low e => by
      obtain ⟨y, u, v⟩ := List.mem_filterMap.1 m; have := (tidy.safeguard.data y u).2
      split at v <;> cases v <;> cases e; exact absurd (this _ _ _ ‹_›) (by decide), z⟩, (congrArg (·.strings) o.is).trans_ne (show matrixStrings ≠ [] by decide +kernel), by rw [setup, laid]; rfl, labels⟩
  have tied H A : tied (B.papers N H A) r.setup := decide_eq_true ⟨.inr (by rw [setup]), fits.ends H A⟩
  refine ⟨tied, fun k => ?_⟩
  have one : Single r.setup (Menu.lined D Ends.oneSlot) ⟨Menu.linedHonest D, Menu.logit, Menu.linedBlank D⟩ := by rw [setup, laid]; exact ⟨rfl, rfl, rfl⟩
  unfold Key.ClassConstant; intro J w T U
  have door : T.part.door.lets True := Door.opened_lets.2 trivial
  replace F := F w.picks w.asides door
  obtain ⟨Y, y, rfl⟩ := Inputs.texts_menu c.menu o.texts
  have model : T.pair.shape = shape := F.model.trans (framed Y y)
  have guard := (show (let C := K.safeguard; [C.columns + C.tails - C.tails - 1, C.rows + C.spare - 1]) = _ from rfl).trans F.guard.1
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := setup ▸ checks T door model fits.same.1
  have space : 2 ^ 23 ≤ guardFrame.length - 1 + 1 ∧ 8 * guardLayout.rows ≤ guardFrame.cards * guardFrame.rows.sum - 1 + 1 := ⟨le_tsub_add, by
    rw [guardFrame_rows, show guardFrame.cards = 8 from (of_decide_eq_true fit).2.1.1]; exact le_tsub_add⟩
  have shared : B.shared = r.inputs.packed := by
    have e : K.batch.earliest = K.batch.lists.map (·.2.2) := by
      rw [Program.lists, List.map_filterMap]; refine congrArg (List.filterMap · _) (funext ?_); rintro ⟨_, _, _ | _ | _ | _ | _⟩ <;> rfl
    show (!K.batch.earliest.isEmpty || K.terms.prompted.isSome) = _; simp [e, few, none]
  have sp : U.spans = Z.spans := fits.same.2.2.1
  rw [← show r.setup.lineup = .menu P D from is, ← fits.same.1, ← fits.same.2.1, ← sp] at meets suits
  replace meets : Small.Meets r.setup.lineup U.terms U.slots U.spans U.verdicts := by rwa [show U.verdicts = 256 from (congrArg (·.verdicts) o.is).trans v]
  have main : (bif B.shared then packedSizes U r.setup else flatSizes U r.setup) = [] ∧ Roomy U r.setup (bif B.shared then packedBatch U else unshared U r.setup) ∧ Formed U r.setup := by
    rw [shared]; cases g : r.inputs.packed
    · have le : U.spans ≤ 1 := by rw [sp, ← a3, g]; rfl
      have := meets.whole le (by have := suits.2; rwa [Small.worked, if_pos le] at this)
      have s : flatSizes U r.setup = [] := by
        simp only [flatSizes, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq, Door.spares_open (show U.part.door.lets True from door)]; exact ⟨⟨if_pos indexed, this.1⟩, trivial⟩
      exact ⟨s, ⟨suits.1, this.2⟩, flat_format _ _ s ⟨suits.1, this.2⟩⟩
    have lt := sp ▸ many g; obtain ⟨⟨p₁, p₂, p₃, p₄, p₅⟩, p⟩ := meets.packed lt (by have := suits.2; rwa [Small.worked, if_neg lt.not_ge] at this)
    have apart := data_apart (N := N) (tidy.apart coded).2; have kind := k.kind.2.2; rw [spans, ← sp] at kind lists; rw [g, if_pos rfl] at lists
    have reach : Bridge.reach U r.setup = U.spans := by unfold Bridge.reach; rw [p₅.near]; clear * - p₃ kind lt; grind
    have each : ∀ q ∈ K.batch.lists, (q.1, [K.slots - 1, U.spans - 1]) ∈ K.batch.shapes ∧ ∀ j < U.spans, q.2.2[j]! = 0 := by
      generalize K.batch.lists = u at lists; obtain _ | ⟨x, _ | ⟨y, ⟨⟩⟩⟩ := lists; simp only [List.forall_mem_cons]; exact ⟨x.2, y.2, nofun⟩
    have le := Nat.le_of_dvd p₁ (Nat.dvd_of_mod_eq_zero p₂); have u : U.lists = K.batch.lists := if_neg none
    have s : packedSizes U r.setup = [] := Even.need_nil.2 (decide_eq_true ⟨⟨if_pos indexed, runs_fit U (by omega) (fun q m j x => ((each q (u ▸ m)).2 j x).trans_le (Nat.zero_le _)) (by omega)⟩,
      p₁, p₂, ⟨p₃, (absurd door ·)⟩, p₄, p₅, by rw [u]; generalize K.batch.lists = u at lists; obtain _ | ⟨x, _ | ⟨y, ⟨⟩⟩⟩ := lists; simp [x.1, y.1],
      u ▸ List.pairwise_map.2 ((List.pairwise_map.1 apart.1).filterMap _ fun x y n u v w z => by split at v <;> cases v <;> split at z <;> cases z <;> exact n),
      fun q m => ⟨(absurd door ·), apart.2.2 _ (each q (u ▸ m)).1, fun j x y => ((each q (u ▸ m)).2 j x).trans (if_pos (show j < 32 by omega)).symm⟩⟩)
    exact ⟨s, ⟨suits.1, p⟩, packed_format _ _ (packed_sizes _ _ s).1.2.1 (Ends.Lineup.suits_ok p₅.1 (.inr rfl)) p₅.near (fun S m => (p₅.2.1 S m).2.2) suits.1 p.2⟩
  refine ⟨⟨⟨one.word, .inr (by rw [setup]), fun | 0 => c₅ | _ + 1 => by rw [setup, laid]; rfl, ?_⟩, one, by rw [c₁, c₃]; rfl⟩, main.1, terms ▸ stock, meets.sides.1, main.2.1,
    k.kept one (terms ▸ heats) main.1, c₄ main.2.2, (fits.ties _ _ room (tied ..) (read_nil door fit c.layout.2 (one.pair ..) (k.matches one))
      (row_nil door fit c.layout.2 (one.pair ..) (k.matches one) space (.trans (by dsimp only; rw [show K.safeguard.spare = 0 from k.formed.spans.1]; exact congrArg ([_, · - 1]) (Nat.add_sub_cancel ..)) guard)) (List.isEmpty_iff.2 ((if_pos (by rw [setup])).trans c₂)) ?_).1⟩
  · rw [setup, laid, show (B.slim N).pair.shape = shape from model, show (B.slim N).pair.guard.shape = _ from guard]
    exact List.forall_mem_singleton.2 (List.forall_mem_append.2 ⟨fun x m => ⟨fun _ => (within x m).2, by simp [(within x m).1]⟩,
      fun x m => ⟨by simp [guardLaid_kind x m], fun _ => guardLaid_inside fit space x m⟩⟩)
  · show freeAt T r.setup; rw [freeAt, show r.setup.lineup = _ from is]; exact c₆
end Readable
