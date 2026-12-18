-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The schedule with bits that aren't shown, or with a classifier. -/
import Direct.ScheduleShared
import Direct.HeadOutputs
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model List
variable [Setting] [Booked] [M : Model] {E : Ends.Model} [X : Fit E] {N : Known} {m : RV (List Planned.V)} {L : Starts} {Q :
    Seating.V} {b : Branch}
  {K : Says.Telling} {place : String → ℕ}
theorem watched_told [Guarded] (rowed : ∀ x, N x → Rowed E L x.W) (seated : Seated E Q L) (c : Classed E) :
    Watched E N Q (fun x => N x ∧ Prompted E x) (TextsCopied E)
    (fun x => (Behind.verdict E (Says.flagOf E) (excessOf E)).Hold x.W)
    (fun Y => 0 < E.patterns ∧ Y.found.length = 2 ∧ FromLater E Y.fromLater)
    fun a x => Is x ((Says.flagOf E, [Model.bit]) :: rowDict E) a ((excessOf E - actedOf E).val x.W) where
  base _ := And.left
  marks := Does.mono (.markRows' seated c) fun _ _ h => ⟨⟨h.1.1, fun p =>
    let ⟨f, e⟩ := Option.isSome_iff_exists.1 (h.1.2.2.2.1.trans p)
    (h.1.2.2.2.2 f e).1, h.1.2⟩, h.2.1, h.2.2.mono (fun _ a => ⟨rowed _ a.1, a.2⟩) .rfl (fun _ _ => .rfl) fun _ => id⟩
  report a b := (Does.report' seated c a b).mono fun _ _ h =>
    ⟨trivial, h.1, h.2.mono (fun _ a => ⟨⟨rowed _ a.1.1.1, a.1.2⟩, a.2⟩) .rfl (fun _ _ => .rfl) fun _ => id⟩
  verdict a := (Does.verdict' seated c a).mono fun _ _ h =>
    ⟨trivial, h.1.2, h.2.mono (fun _ a => ⟨⟨rowed _ a.1.1.1, a.1.2⟩, a.2⟩) .rfl (fun _ _ => .rfl) fun _ => id⟩
/-- The branch whose reader of bits is told K. -/
abbrev toldBranch (E : Ends.Model) (K : Says.Telling) (place : String → ℕ) : Branch :=
  K.on E place (Behind.laid E.prompted E (Behind.ints E) E.branch)
omit M in
/-- K names the bits that the text shows. -/
def ShowsBits [Outline] (K : Says.Telling) (place : String → ℕ) : Prop := ∃ names : List String, K.items = names.map .inl ∧ names.map place = shown
theorem schedules_told {G T} (run : Scheduled Q N E m) (k : ShowsBits K place) (c : Classed E) (A : Apart E) (d : Mannered → E.differs = 0)
    (data : Coherent b.data) (same : b.tabs = E.branch.tabs ∧ b.rules = (toldBranch E K place).rules) (rowed : ∀ x, N x → Rowed E L x.W)
    (seated : Seated E Q L) (based : ∀ x : Both, Based b.data x.W → N x ∧ Prompted E x)
    (score : ∀ [Mannered] [Headed E] {x : Both} {j o}, Based b.data x.W → j < E.turns → Scored E j Q.rows o x →
      G o ∧ (T o x.θ x.own ↔ ∀ z ∈ E.telling j, x.Zero z))
    (reveal : ∀ [Mannered] [Headed E] {x : Both} {number}, Based b.data x.W → Is x (rowDict E) number (toldAt E x.W) →
      let o : Output.V := ⟨"reveal", 0, slot, [], [("verdict", 0, Q.telling * Tensor.fix.V number (position.diff Q.apart) 0)]⟩
      G o ∧ (T o x.θ x.own ↔ x.Zero (Says.unveilBy E (saidEx E)))) : SchedulesBy b (pledged E.toBatch) G T m := by
  obtain ⟨names, k, s⟩ := k
  have iff [Y : Mannered] [Z : Headed E] (x : Both) : Rules.known b.rules (pledged E.toBatch) x ↔
      core E (TextsCopied E) (fun x => (Behind.verdict E (Says.flagOf E)
      (excessOf E)).Hold x.W) x ∧ ClientsHeard E x ∧ x.Zero (Says.unveilBy E (saidEx E)) := by
    rw [same.2, Rules.known, told_parts Z.slots A c (d Y) rfl k s]
    exact ⟨fun ⟨⟨⟨a, b, c, d⟩, e⟩, f⟩ => ⟨⟨⟨a, f⟩, ⟨c, b⟩, d⟩, e⟩, fun ⟨⟨⟨a, f⟩, ⟨c, b⟩, d⟩, e⟩ => ⟨⟨⟨a, b, c, d⟩, e⟩, f⟩⟩
  refine schedulesBy run data same.1 (fun _ => (watched_told rowed seated c).mono based) (fun _ _ x _ a => ((iff x).1 a).1) ?_
  rintro l _ ⟨_, _, scored, _, rfl, sent, bits⟩ x a
  obtain ⟨_, rfl, is⟩ := bits x a; obtain ⟨good, true⟩ := reveal a.1 is
  have each := Scores.iff (T := (T · x.θ x.own)) (sent.imp fun _ _ p => p x a) fun _ lt _ => score a.1 lt
  simp only [forall_mem_append, forall_mem_singleton, each.2, true]
  exact ⟨⟨each.1, good⟩, iff x⟩
/-- **One request a slot.** -/
theorem schedules_told_alone [Suits] (book : ∀ q ∈ booking, Booked.has q.1 q.2.1 q.2.2) (k : ShowsBits K place) (c : Classed ends)
    (data : Coherent b.data) (flat : M.packed = false) (same : b.tabs = (toldBranch ends K place).tabs ∧
      b.rules = (toldBranch ends K place).rules ∧
      (toldBranch ends K place).data ⊆ b.data) : Schedules b (pledged batch) [card] (shortSchedule alone.V) :=
  schedules_told (L := fun _ _ _ => false) (runs_short book (placing_alone _ flat)) k c apart_ends (fun _ => differs_ends) data
    ⟨same.1.trans (by unfold toldBranch; cases ends.prompted <;> rfl), same.2.1⟩ (fun _ => And.right) (seated_alone flat _)
    (fun _ h => have h := h.mono same.2.2; ⟨base_flat flat (h.mono (Behind.laid_data ..)), fun n e =>
      h.mono (by unfold toldBranch; rw [show ends.prompted = n from e]; exact subset_append_right ..)⟩)
    (fun _ lt h => ⟨h.good lt, h.true_iff lt flat⟩) fun _ n => reveal_said flat n _ fun _ _ => toldAt_eq rfl
/-- **Requests that share slots.** -/
theorem schedules_told_shared [Suits] {Y} (packed : M.packed) (admits : batch.admits L) (book :
    ∀ q ∈ booking, Booked.has q.1 q.2.1 q.2.2)
    (k : ShowsBits K place) (p : M.terms.prompted = none) (data : Coherent (ends.branch.data ++ batch.layout L)) (h :
      LaidOut L Y) :
    SchedulesBy { K.on ends place ends.branch with data := ends.branch.data ++ batch.layout L } (pledged batch) (·.Rowed)
      (·.Shared L)
      (shortSchedule (Sharing.seating.V Y)) :=
  have n : ends.prompted = none := p
  schedules_told (runs_short book h.placing) k (fun _ e => nomatch p.symm.trans e) apart_ends (fun _ => differs_ends) data ⟨rfl, by
    rw [toldBranch, n]; rfl⟩
    (fun _ => And.right) h.seated (fun _ d => ⟨(base_shared packed admits d).2, by simp [Prompted, n]⟩)
    (fun d lt s => s.shared_iff (base_shared packed admits d).1 lt) fun d u =>
      reveal_shared (base_shared packed admits d).1 u _ fun e _ => by
        rw [← toldAt_eq (i := e ends.row) (Ix.val_one _), Function.update_eq_self]
end Readable.Direct
