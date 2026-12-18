-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The kinds of short batches. -/
import Direct.BatchKind
import Direct.Twins.Short
import Direct.ScheduleTold
import Direct.ScheduleShared
import Direct.OutputShared
import Direct.BookingLaid
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Spec KL.Says KL.Says.Further Direct Roll Model
attribute [local instance] books
@[reducible] def Inputs.short (x : Inputs) (settings : Ten.Settings) : Model := let spans := x.terms.rows / 32
  { x with settings, cards := 8, spans, slots := x.slots / 8 / if x.packed then spans else 1 }
def shortNames [M : Model] : Axes := if M.packed then [card, span] else [card]
theorem short_seats [M : Model] : RunsTo shortSeating fun Q => Q.names = shortNames ∧ Q.rows = position ∧ Q.parts = 1 := by
  unfold shortSeating shortNames; split
  exacts [fun _ _ _ e => let ⟨_, _, e⟩ := ok_map.1 e; e ▸ ⟨rfl, rfl, rfl⟩, .pure ⟨rfl, rfl, rfl⟩]
theorem short_den [Setting] [Model] {ω} : den ω shortSeating shortSeating.V ∧
    den ω (fun [Seating] => stages shortPlan) fun Q => stages.V Q (shortPlan.V Q) :=
  ⟨shortSeating.den, fun _ _ _ _ h => den_app (den_app stages.den h) (den_app shortPlan.den h)⟩
variable {x : Inputs} {passes K N L s H A} (k : x.Keyed passes K N L) (ten : x.lineup = .ten s)
include ten
theorem short_texts : let _ := x.short s
    x.texts = .ok ⟨modelFrame, guardFrame, modelProof x.modelFile, guardProof x.guardFile, batchText x.queryWork x.batchFile, verdicts, laidOut⟩ := by rw [Inputs.texts, ten]; rfl
theorem short_runs : let _ := x.short s; x.Runs shortSeating (stages shortPlan) :=
  ⟨rfl, _, _, _, fun _ t => by cases (short_texts ten).symm.trans t; exact ⟨rfl, rfl, rfl, rfl⟩⟩
include k
theorem Inputs.Keyed.short : let _ := x.short s
    K.spans = (if x.packed then x.terms.rows / 32 else 1 : ℕ) ∧ (L = ⟨laidOut, .ten s⟩ ∧ modelFits ∧ guardFits) ∧
    ((evenlyCut ∧ ∀ L ∈ s.layers, supported L) ∧ 32 ≤ x.terms.rows / 32) ∧ K.terms = x.terms ∧ K.slots = Model.slots * Readable.volume shortNames := by
  intro M
  obtain ⟨⟨p, b⟩, c⟩ := batched k.key (short_runs ten)
  have e := k.layout.2 _ (short_texts ten); have fit := k.fits; rw [Inputs.fits, Inputs.model, ten] at fit
  exact ⟨c, ⟨by cases L; cases e; cases k.layout.1.trans ten; rfl, (of_decide_eq_true fit).1⟩,
    ⟨b.needs fun _ => plan_needs fun _ => .right fun ⟨_, _⟩ => .right fun ⟨_, _⟩ => schedule_needs _,
      b.needs fun _ => plan_needs fun _ => .left (.left fun _ _ _ e => (of_decide_eq_true (RunsTo.require _ _ _ e)).2.1)⟩, b.terms, (b.own short_seats).2⟩
theorem Inputs.Keyed.suits {T : Papers} (terms : T.terms = x.terms) : let _ := x.short s
    sized T L batch → batch.broad → batch.longest = batch.spans → Suits := by
  intro M z broad longest; obtain ⟨-, ⟨rfl, -⟩, ⟨⟨even, -⟩, -⟩, -⟩ := k.short ten
  have m := model_mem T _ (B := batch) (single_ten (laid := laidOut.laid) (S := s)).mem; obtain ⟨a, -, b⟩ := z.2.1 _ m
  have c := (z.2.2.2.2 _ m).1.1; rw [terms] at a b c
  exact { spanAxes := rfl, heads := rfl, rows := rfl, turned := rfl, cards := rfl, slots := broad.2.2.1, spans := broad.2.2.2.1
          experts := (of_decide_eq_true even).2.2.2, suits := z.1, broad, longest, terms := a, ok := b, ticks := c }
/-- A kind, from its schedule. -/
theorem Inputs.Keyed.kind {J : Roll.Job} {recv} : let _ := x.short s; ∀ [Suits], (x.terms.prompted.isSome → 2 ∣ Model.slots) → (∀ W, J.H.promised.Hold W → ((Ten.honest s).promised batch).Hold W) →
    (∀ [Setting] m, Setting.layout = J.lay m → Makes shortSeating.V fun Q => Q.Like shortNames position recv ∧
      ∃ G T, Hears Q G T ∧ SchedulesBy { J.b with data := J.b.data ++ J.E m } ((Ten.honest s).promised batch) G T (shortSchedule Q)) →
    x.Kinded L J := by
  intro M S two promised h; obtain ⟨-, ⟨rfl, fit⟩, ⟨⟨even, all⟩, -⟩, -⟩ := k.short ten
  exact ⟨M, _, _, short_runs ten, _, _, recv, rfl, fit, bare_declared Names.bare, fun _ => booked_named S.settings.1 even all, two, short_seats, ⟨_, fun Q => stages.V Q (shortPlan.V Q), shortPlan.V, id,
    fun _ => short_den, .short (by rw [Inputs.model, ten]; rfl) ten, fun _ => ⟨_, _, rfl⟩, fun _ _ _ _ => rfl,
    fun m e => (h m e).mono fun _ => .imp_right fun ⟨G, T, a, b⟩ => ⟨G, T, _, a, b, promised⟩⟩⟩
theorem Inputs.Keyed.rows {T : Papers} {B} (terms : T.terms = x.terms) (z : sized T L B) : x.terms.rows / 32 = B.spans := by
  obtain ⟨-, ⟨rfl, -⟩, -⟩ := k.short ten
  rw [← terms, ← (z.2.1 _ (model_mem _ _ single_ten.mem)).1]; exact Nat.mul_div_cancel_left _ (by decide)
/-- Requests have their slots to themselves. -/
theorem Inputs.Keyed.flat (none : K.batch.lists = []) {v} : let _ := x.short s; let U := (K.listing.slim N).unfed
    flatSizes { (K.listing.papers N H A).unfed with verdicts := v } L = [] → x.packed = false ∧ unshared U L = batch ∧ Suits := by
  intro M U c; obtain ⟨⟨-, z, ok⟩, -⟩ := flat_facts _ _ c; obtain ⟨spans, ⟨e, -⟩, ⟨-, big⟩, terms, slots⟩ := k.short ten
  have rows := k.rows ten (by exact terms) z; subst e; replace ok := ok rfl
  have flat : x.packed = false := by
    have : K.spans = 1 := k.formed.spans.2.2.2.1 none
    rw [← Bool.not_eq_true]; intro p; rw [if_pos p] at spans; omega
  have e : unshared U ⟨laidOut, .ten s⟩ = batch := by
    simp only [shortNames, show M.packed = false from flat] at slots
    exact congr (congr (congrArg _ ((congrArg (· / 8) slots).trans (Nat.mul_div_cancel _ (by decide : 0 < 8)))) rows.symm) flat.symm
  exact ⟨flat, e, k.suits ten (by exact terms) (e ▸ z) (e ▸ ok) ((e ▸ ok : batch.broad).whole flat)⟩
theorem Inputs.Keyed.packed (plain : K.terms.prompted = none) {v} : let _ := x.short s; let U := (K.listing.slim N).unfed
    packedSizes { (K.listing.papers N H A).unfed with verdicts := v } L = [] → x.packed ∧ packedBatch U = batch ∧ Readable.volume Readable.spans = U.slots ∧
      (∀ m : (layouts U).Mode, batch.admits (Bridge.starts U m.1)) ∧ Suits := by
  intro M U c; obtain ⟨⟨sp, ok, -, -, z, admits⟩, -⟩ := packed_sizes _ _ c; obtain ⟨spans, -, -, terms, slots⟩ := k.short ten
  have rows : M.spans = U.spans := k.rows ten (by exact terms) z
  have u : U.spans = K.spans := if_neg (by erw [plain]; nofun)
  replace sp : U.spans = 32 ∨ (U.spans = 48 ∨ U.spans = 64) ∨ 64 < U.spans := sp.imp_right (.imp_right (·.1.1))
  have p : x.packed := by by_contra p; rw [if_neg p] at spans; omega
  replace slots : U.slots = 8 * M.slots * M.spans := by
    simp only [shortNames, show M.packed = true from p] at slots; refine slots.trans ?_; show _ * (8 * (M.spans * 1)) = _; ring
  have e : packedBatch U = batch := congr (congr (congrArg _ (by
    rw [slots, ← rows, Nat.mul_div_cancel _ (rows ▸ ok.2.2.2.1)]; exact Nat.mul_div_cancel_left _ (by decide))) rows.symm) p.symm
  refine ⟨p, e, by rw [slots]; show 8 * (M.slots * (M.spans * 1)) = _; ring, e ▸ admits,
    k.suits ten (by exact terms) (e ▸ z) (e ▸ ok) ?_⟩
  have := k.spans; simp only [Batch.longest, rows]; split <;> omega
omit k ten
def toOne : Receiving := fun _ _ _ is told => told is[0]! 0
def toSpans [M : Outline] : Receiving := fun layout total s is told => if total then ∑ i ∈ Finset.range M.spans,
  (if is[1]! = (layout false).getD (M.slots * M.spans * is[0]! + (M.spans * s + i)) 0 then (1 : Direct.F) else 0) * told is[0]! i else told is[0]! is[1]!
section
variable [Setting] [M : Model] {p : Seating.V → Prop}
theorem makes_alone (flat : M.packed = false) (h : p alone.V) : Makes shortSeating.V fun Q => Q.Like shortNames position toOne ∧ p Q := by
  unfold shortSeating.V shortNames; rw [flat]; exact .pure ⟨⟨rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩, h⟩
theorem makes_shared [Suits] {L} (packed : M.packed) (l : SpansListed L) (h : ∀ Y, LaidOut L Y → p (Sharing.seating.V Y)) :
    Makes shortSeating.V fun Q => Q.Like shortNames position toSpans ∧ p Q := by
  unfold shortSeating.V shortNames; rw [packed]
  refine (makes_sharing l).bind fun Y y => .pure ⟨⟨rfl, rfl, rfl, ?_⟩, h Y y⟩
  rintro t s lt _ (_ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩); funext told
  refine if_congr .rfl (Finset.sum_congr rfl fun i m => congrArg (· * _) ((y.listed _ a _ lt _ (Finset.mem_range.1 m) _ b).trans ?_)) rfl
  obtain ⟨u, v, w⟩ := slot_digits (a := _) lt (Finset.mem_range.1 m)
  erw [l _ ?_]; · exact if_congr (Eq.congr_right (congr (congr (congrArg _ u) v) w).symm) rfl rfl
  have := Finset.mem_range.1 m; have := Nat.mul_le_mul_left (M.slots * M.spans) (Nat.succ_le_of_lt a); have := Nat.mul_le_mul_left M.spans (Nat.succ_le_of_lt lt)
  have : i < M.spans := ‹_›; have : M.spans * (s + 1) ≤ M.spans * M.slots := ‹_›
  show _ * _ + _ < card.size * (M.slots * (M.spans * 1)); simp only [List.getElem!_cons_zero, Outline.slots, Outline.spans] at *; nlinarith
end
variable {S Y} {X : Further} (single : Single L S Y)
include k ten single
theorem Inputs.Keyed.model {B} : let _ := x.short s; B = batch → S.at B K.terms.toManner = Direct.ends ∧
    ∀ W, (Y.promised B).Hold W → ((Ten.honest s).promised batch).Hold W := by
  obtain ⟨-, ⟨rfl, -⟩, -, t, -⟩ := k.short ten; rintro _ rfl
  cases (List.cons.inj single.models).1; cases (List.cons.inj single.honests).1; rw [t]; exact ⟨rfl, fun _ => id⟩
abbrev KindedIf (x : Inputs) (L : Bridge.Setup) (J : Roll.Job) : Prop := (∀ m, Coherent (J.b.data ++ J.E m)) → x.Kinded L J
theorem flat_kind (none : K.batch.lists = []) (all : x.unshown = [] ∧ x.terms.prompted = .none) : let U := (K.listing.slim N).unfed
    flatSizes (K.listing.papers N H A).unfed L = [] → KindedIf x L (flatJob U L S Y) := by
  intro U c data; let _ := x.short s; obtain ⟨flat, e, _⟩ := k.flat ten none c; obtain ⟨a, b⟩ := k.model ten single e
  refine k.kind ten (by simp [all.2]) b fun _ _ => makes_alone flat ?_
  replace data := data (); rw [show (flatJob U L S Y).b = _ from congrArg (·.branch) a] at data ⊢; erw [List.append_nil] at data ⊢
  exact ⟨_, _, whole_alone.hears, schedules_alone (fun _ => id) data flat all⟩
theorem packed_kind (all : x.unshown = [] ∧ x.terms.prompted = .none) : let U := (K.listing.slim N).unfed
    packedSizes (K.listing.papers N H A).unfed L = [] → KindedIf x L (packedJob U S Y) := by
  intro U c data; let _ := x.short s
  obtain ⟨p, e, n, admits, _⟩ := k.packed ten ((k.short ten).2.2.2.1 ▸ all.2) c; obtain ⟨a, b⟩ := k.model ten single e
  refine k.kind ten (by simp [all.2]) b fun m l => makes_shared p (listing_of_fits m.2 (congrFun l false) e.symm n) fun _ y => ?_
  replace data := data m; rw [show (packedJob U S Y).b = _ from congrArg (·.branch) a,
    show (packedJob U S Y).E m = _ from congrArg (·.layout (Bridge.starts U m.1)) e] at data ⊢
  exact ⟨_, _, y.hears, schedules_shared p (admits m) (fun _ => id) data all y⟩
variable (shows : let _ := x.short s; ShowsBits X.toTelling X.place)
include shows
theorem told_flat_kind (none : K.batch.lists = []) (plain : x.terms.prompted = .none) : let U := (K.listing.slim N).unfed
    flatSizes (full (K.listing.papers N H A).unfed) L = [] → KindedIf x L ((flatJob U L S Y).told U X (S.at (unshared U L) U.terms.toManner)) := by
  intro U c data; let _ := x.short s; obtain ⟨flat, e, _⟩ := k.flat ten none c; obtain ⟨a, b⟩ := k.model ten single e
  refine k.kind ten (by simp [plain]) b fun _ _ => makes_alone flat ⟨_, _, whole_alone.hears, schedules_told_alone (fun _ => id) shows
    (classed_ends fun _ m => nomatch plain.symm.trans m) (data ()) flat ?_⟩
  rw [show ((flatJob U L S Y).told U X _).b = _ from congrArg (fun D => X.on D X.place D.branch) a, toldBranch,
    show Direct.ends.prompted = _ from plain]
  exact ⟨rfl, rfl, List.subset_append_left ..⟩
theorem behind_kind {n} (none : K.batch.lists = []) : let U := (K.listing.slim N).unfed
    Classes (K.listing.papers N H A).unfed L S n → KindedIf x L ((behindJob U L S Y n).told U X (S.at (unshared U L) U.terms.toManner)) := by
  intro U c data; let _ := x.short s; obtain ⟨flat, e, _⟩ := k.flat ten none c.flat; obtain ⟨a, b⟩ := k.model ten single e
  have ok := (congrArg (fun D => Behind.ok D (Behind.ints D n) (Behind.twofold D D.branch)) a).mp c.ok.1
  have p : x.terms.prompted = some n := (k.short ten).2.2.2.1 ▸ c.prompted
  refine k.kind ten (fun _ => ⟨_, ok.2.2.1.1⟩) (fun _ h => b _ (Rules.hold_append.1 h).1) fun m _ => makes_alone flat ⟨_, _, whole_alone.hears,
    schedules_told_alone (fun _ => id) shows (classed_ends fun _ m => by cases p.symm.trans m; exact ⟨_, ok⟩) (data m) flat ?_⟩
  rw [show ((behindJob U L S Y n).told U X _).b = _ from
    congrArg (fun D => X.on D X.place (Behind.onto D (Behind.ints D n) (Behind.twofold D D.branch))) a,
    toldBranch, show Direct.ends.prompted = _ from p]
  exact ⟨rfl, rfl, List.subset_append_left ..⟩
end Readable
