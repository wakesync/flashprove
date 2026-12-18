-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The schedule in the form that the batch takes. -/
import Direct.Schedule
import Direct.BatchPlan
import Direct.SeatedAlone
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model List
variable [Setting] [Booked] [M : Model] {L : Starts} {Q : Seating.V} {H H' K first last : Known} {fit is} {b : Branch}
section
variable {E : Ends.Model} [X : Fit E] {m : RV (List Planned.V)}
theorem Watched.mono (h : Watched E K Q H first last fit is) (s : ∀ x, H' x → H x) : Watched E K Q H' first last fit is where
  base x a := h.base x (s x a)
  marks := Does.mono h.marks fun _ _ t => ⟨t.1, t.2.1, t.2.2.mono s .rfl (fun _ _ => .rfl) fun _ => id⟩
  report a c := Does.mono (h.report a c) fun _ _ t =>
    ⟨t.1, t.2.1, t.2.2.mono (fun x a => ⟨⟨s x a.1.1, a.1.2⟩, a.2⟩) .rfl (fun _ _ => .rfl) fun _ => id⟩
  verdict a := Does.mono (h.verdict a) fun _ _ t =>
    ⟨t.1, t.2.1, t.2.2.mono (fun x a => ⟨⟨s x a.1.1, a.1.2⟩, a.2⟩) .rfl (fun _ _ => .rfl) fun _ => id⟩
variable (E K Q m) in
/-- m is the schedule with an attention that suits E. -/
def Scheduled : Prop := ∀ {H first last fit is}, (Guarded → Watched E K Q H first last fit is) → ∀ r n, r.clamps = [] →
    Since r n [] r m fun ps l r =>
  (r.tables = [] ∧ r.rules = #[]) ∧ (∃ rank ρ, Sofar H E.branch.tabs rank l ρ (core E first last) [] ps) ∧
    SentOutputs E H Q l (ps.flatMap (·.outputs))
variable (run : Scheduled Q K E m) (data : Coherent b.data)
include run data
/-- For any seating, and any branch that differs from the model's in what holders are told and in a classifier. -/
theorem schedulesBy {G T} (tabs : b.tabs = E.branch.tabs) (W : Guarded → Watched E K Q (Based b.data ·.W) first last fit is)
    (back : Mannered → Headed E → ∀ x, Based b.data x.W → Rules.known b.rules (pledged E.toBatch) x → core E first last x)
    (out : ∀ l os, SentOutputs E (Based b.data ·.W) Q l os → ∀ x, Known.after (Based b.data ·.W) l x →
      (∀ o ∈ os, G o) ∧ (Rules.known b.rules (pledged E.toBatch) x ↔ core E first last x ∧ ∀ o ∈ os, T o x.θ x.own)) :
    SchedulesBy b (pledged E.toBatch) G T m := fun r n e shaped low =>
  (run W r n e.2.2 n shaped (.nil le_rfl)).mono fun _ _ _ ⟨l, ⟨_, s⟩, done, ⟨_, _, ⟨names, t, nodup, cells⟩, staged⟩, sent⟩ => ⟨l, s, _, _,
    ⟨⟨_, _, s, done⟩, ⟨e.1, e.2.1, shaped, low⟩, ⟨names, tabs ▸ t, nodup, fun k m => (cells k m).1⟩, fun _ x' e a => data.based a x'.small e⟩,
    staged.planned, fun x a _ => ⟨⟨a, fun _ => back sent.1 sent.2.1 x a⟩,
      fun u => (out l _ sent x u).imp_right fun e => ⟨(e.2 · |>.1), fun _ => (e.1 · |>.2)⟩⟩⟩
omit [Setting] [Booked] run data in
theorem first_lt_clients [Z : Headed E] (p : M.terms.prompted = none) {j} (lt : j < E.turns) : E.first j < clientSlots := by
  have := Ends.Model.first_lt (S := E) (Z.slots.1 ▸ Z.slots.2) X.head.2.2 lt
  have : E.first (j + 1) ≤ M.slots := (Ends.Model.first_le (S := E) lt).trans_eq Z.slots.1
  rw [show clientSlots = M.slots from if_neg (by rw [show Outline.terms.prompted = _ from p]; simp)]; omega
/-- Without a classifier and with all bits shown, by the laws of outputs. -/
theorem schedules_plain {G T} (same : b.tabs = E.branch.tabs ∧ b.rules = E.rules) (rowed : ∀ x, K x → Rowed E L x.W) (seated :
    Seated E Q L)
    (plain : M.terms.prompted = none) (based : ∀ x : Both, Based b.data x.W → K x)
    (score : ∀ [Mannered] [Headed E] {x : Both} {j o}, Based b.data x.W → j < E.turns → Scored E j Q.rows o x →
      G o ∧ (T o x.θ x.own ↔ ∀ z ∈ E.telling j, x.Zero z))
    (reveal : ∀ [Mannered] [Headed E] {x : Both} {number}, Based b.data x.W → Is x (rowDict E) number (shownAt E x.W) →
      let o : Output.V := ⟨"reveal", 0, slot, [], [("verdict", 0, Q.telling * Tensor.fix.V number (position.diff Q.apart) 0)]⟩
      G o ∧ (T o x.θ x.own ↔ E.unveilRule.Hold x.W)) : SchedulesBy b (pledged E.toBatch) G T m := by
  have iff [Mannered] [Headed E] (x : Both) : Rules.known b.rules (pledged E.toBatch) x ↔ core E (fun _ => True) (fun x =>
    (Behind.verdict E E.flag E.excess).Hold x.W) x ∧
      (∀ j < E.turns, ∀ z ∈ E.telling j, x.Zero z) ∧ E.unveilRule.Hold x.W := by
    rw [same.2, Rules.known, rules_parts]
    exact ⟨fun ⟨⟨a, b, c, d⟩, e⟩ => ⟨⟨⟨a, e⟩, ⟨trivial, b⟩, fun _ lt k => absurd k (first_lt_clients plain lt).not_ge⟩, d, c⟩,
      fun ⟨⟨⟨a, e⟩, ⟨_, b⟩, _⟩, d, c⟩ => ⟨⟨a, b, c, d⟩, e⟩⟩
  refine schedulesBy run data same.1 (fun _ => (watched E K rowed seated plain).mono based) (fun _ _ x _ a => ((iff x).1 a).1) ?_
  rintro l _ ⟨_, _, scored, _, rfl, sent, bits⟩ x a
  obtain ⟨_, rfl, is⟩ := bits x a; obtain ⟨good, true⟩ := reveal a.1 ((plain_eq (E := E) plain).2.2.2 ▸ is)
  rw [filter_eq_self.2 fun j m => decide_eq_true (first_lt_clients plain (mem_range.1 m))] at sent
  have each : (∀ o ∈ scored, G o) ∧ ((∀ o ∈ scored, T o x.θ x.own) ↔ ∀ j ∈ range E.turns, ∀ z ∈ E.telling j, x.Zero z) := by
    have lt : ∀ j ∈ range E.turns, j < E.turns := fun _ => mem_range.1
    generalize range E.turns = js at sent lt; induction sent with
    | nil => simp
    | cons p _ ih =>
      simp only [forall_mem_cons] at lt ⊢; have := score a.1 lt.1 (p x a)
      exact ⟨⟨this.1, (ih lt.2).1⟩, and_congr this.2 (ih lt.2).2⟩
  simp only [forall_mem_append, forall_mem_singleton, each.2, true, mem_range]
  exact ⟨⟨each.1, good⟩, iff x⟩
end
variable [S : Suits]
variable (L) in
/-- The public tensors have their values. -/
def base (x : Both) : Prop := (Based ((Ten.body M.settings).data batch) x.W ∧ Lays batch L x.W) ∧ Rowed ends L x.W
@[reducible] def shortTimed : Timed := ⟨0, fun q => (Ten.site M.settings q.1 q.2).order⟩
attribute [local instance] shortTimed
def valueOut (i : ℕ) : Spec.Ex := Ints.held i "o/value" (Nemotron.tok batch [Ten.gA, Ten.hA, Llama.pA, Llama.cA]) + 128
omit [Setting] [Booked] in
theorem tables_sub {i} (le : i ≤ layers) : @Ten.tables M.settings batch i batch.reach ⊆ ends.branch.tabs := fun _ m =>
  mem_append_left _ (mem_flatMap.2 ⟨i, mem_range.2 (Nat.lt_succ_of_le le), m⟩)
omit [Setting] [Booked] in
theorem ticks_short (count : counted) (on : M.terms.clamps) : Ticks ends := by
  have c : ends.clamps = true := on
  have t := S.ticks c; rw [Ends.Model.ticks, if_pos c] at t
  have e : ends.limits = Every.limitsBy M.settings (layers + 2) (Ten.wordOf true) := by
    change (Ends.tenLimits _).ticks ≠ 0 at t; change Ends.tenLimits _ = _; simp only [Ends.tenLimits] at t ⊢; split at t
    exacts [if_pos ‹_›, absurd rfl t]
  have b (n) : begun n = n := by simp [begun, Timed.ahead]
  have s : stageOf = Ten.wordOf true := funext fun q => by simp [stageOf, b, Ten.wordOf]
  have w (k) (le : k ≤ layers + 2) : wordsTo k = k := Nat.count_of_forall fun j lt => by
    simpa [active, s] using (of_decide_eq_true count).2 j (lt.trans_le le)
  exact ⟨by rw [Ends.Model.ticks, if_pos c, e, b, w _ le_rfl]; rfl, Ten.wordOf true,
    fun q m u => by rw [w _ (b layers ▸ (active_lt (decide_eq_true ⟨q, m, rfl, u⟩)).le :), s], fun j => by rw [e]; rfl⟩
theorem stacked_short (count : counted) : LayerRules ends (base L)
    (@Ten.layer M.settings batch · batch.reach) headRules valueOut := by
  refine ⟨S.settings.1, (of_decide_eq_true S.settings.2).1.2.2.2.2, S.turned, ticks_short count, fun _ a => a.2.data, ?_, fun _ =>
    headed, rfl, rfl,
    fun i _ W => ?_, ⟨tables_sub zero_le, fun i lt _ m => tables_sub lt (layer_tabs i.succ_pos (mem_append_right _ m))⟩, ⟨rfl,
      fun _ _ => rfl⟩,
    fun i lt _ _ _ b => (Does.layer batch _ S.settings.1 ⟨i.succ_pos, lt⟩ rfl b).mono fun _ _ =>
      .imp_left (·.mono (fun _ a => ⟨a.1.1.1, a.2⟩) .rfl (fun _ _ => .rfl) fun _ => id)⟩
  · rintro i - _ (rfl | ⟨rfl, -⟩) <;> simp [S.rows, Timed.order, Ten.site, Ten.onChannels, siteWidth]
  · simp only [Ten.layer, Ten.source, i.succ_ne_zero, if_false, headRules, tailRulesOn, middleOf, Ten.output, valueOut, hold_all,
      forall_mem_cons]
    exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨c, d, nofun⟩, a, b, e⟩, fun ⟨⟨c, d, _⟩, a, b, e⟩ => ⟨a, b, c, d, e⟩⟩
theorem Attends.attending {i stream A l} (few : dims.heads ∣ 8) (lt : i < layers) (h : Attends L (i + 1) stream A l) :
    Attending ends (base L) headRules valueOut i stream A l := by
  obtain ⟨t, ⟨a₁, a₂, -⟩, rest, scores, queries, keys, _, _, hashed, closings, ⟨c, site, C⟩, idle⟩ := h
  simp only [forall_mem_cons] at idle
  refine ⟨⟨_, _, t.mono (fun _ a => ⟨a.1.1, a.2⟩) .rfl (fun _ _ => .rfl) fun _ => id, fun _ m =>
    tables_sub lt (layer_tabs i.succ_pos (mem_append_left _ m)),
    timed _ 1 _ (by unfold headKeys; split <;> decide +kernel)⟩, a₁, by
      simp [hashed, a₂, idle], keys, c, site.keys few rfl, C, fun j => ?_⟩
  rw [tablesAt, closings, a₁]
  rcases j with _ | _ | _ | _ | j
  exacts [⟨[rest], rfl, by simp [idle]⟩, ⟨[scores], rfl, by simp [idle]⟩, ⟨[queries], rfl, by
    simp [idle]⟩, ⟨[], rfl, nofun⟩, ⟨[], by simp, nofun⟩]
/-- What batchText hands to its stages. -/
abbrev shortSchedule (Q : Seating.V) : RV (List Planned.V) := do
  StateT.lift (V.require (decide (M.settings.ok ∧ 32 ≤ M.spans ∧ counted)))
  let attend ← attention.V Q; schedule.V Q (fun _ => attend) (max (23 * 1024 / positions) 1)
theorem runs_short (book : ∀ q ∈ booking, Booked.has q.1 q.2.1 q.2.2) (P : Placing L Q) :
    Scheduled Q (base L) ends (shortSchedule Q) := fun W _ _ e =>
  .made .require fun _ p => .does (.attention P) fun _ _ _ ⟨u, A⟩ ⟨_, _, s⟩ => by
    subst u; cases s; obtain ⟨-, p, q⟩ := of_decide_eq_true p
    exact .schedule book W (stacked_short q) (fun i _ lt s => (A _ _ _ i.succ_pos lt (layerBooked book lt).heads
      ((of_decide_eq_true s).2.imp_right And.left)).mono fun _ _ h => h.attending (of_decide_eq_true q).1 lt) (fun _ =>
        (ends_atOnce p).symm) e
omit [Booked] in
theorem base_flat (flat : M.packed = false) {x : Both} (h : Based ends.branch.data x.W) : base L x :=
  ⟨⟨h.mono (subset_append_left ..), h.mono (by simp [Batch.layout, flat]), fun _ _ j a c =>
    (if_pos (a.trans_le (S.longest.ge.trans c))).trans_le zero_le⟩,
    .flat (by simpa [flat] using S.ok) (h.mono (subset_append_right ..))⟩
/-- **One request a slot, all bits shown.** -/
theorem schedules_alone (book : ∀ q ∈ booking, Booked.has q.1 q.2.1 q.2.2) (data : Coherent ends.branch.data) (flat :
    M.packed = false) (all : M.unshown = [] ∧ M.terms.prompted = none) :
    Schedules ends.branch (pledged batch) [card] (shortSchedule alone.V) :=
  schedules_plain (L := fun _ _ _ => false) (runs_short book (placing_alone _ flat)) data ⟨rfl, rfl⟩ (fun _ =>
    And.right) (seated_alone flat _) all.2 (fun _ => base_flat flat)
    (fun _ lt h => ⟨h.good lt, h.true_iff lt flat⟩) fun _ => reveal_alone flat all
end Readable.Direct
