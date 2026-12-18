-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The kinds of long batches. -/
import Direct.BatchKind
import Direct.Twins.LongBatch
import Direct.BookingLaid
import Direct.LongLaid
import Direct.LongReveal
import Direct.LongSchedule
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Spec KL.Says KL.Says.Further Direct Roll Model Long
attribute [local instance] books
@[reducible] def Inputs.byCards (x : Inputs) (settings : Ten.Settings) : Model := { x with settings, cards := 8, spans := x.terms.rows / 32 / 8 }
@[reducible] def Inputs.long (x : Inputs) (settings : Ten.Settings) (P : Every.Plan) : Model := @longModel (x.byCards settings) P
theorem long_seats [Outline] : RunsTo spread fun Q => Q.names = [] ∧ Q.rows = card :: position ∧ Q.parts = 1 :=
  .right fun _ => .pure ⟨rfl, rfl, rfl⟩
/-- m throws unless c. -/
def Wants {σ α} (m : StateT σ P α) (c : Prop) : Prop := ∀ r, RunsTo (m r) fun _ => c
namespace Wants
variable {σ α β : Type} {m : StateT σ P α} {f : α → StateT σ P β} {c d : Prop}
theorem both (h : Wants m c) (g : ∀ a, Wants (f a) d) : Wants (m >>= f) (c ∧ d) :=
  fun r => (h r).bind fun ⟨a, s⟩ x _ _ _ e => ⟨x, g a s _ _ _ e⟩
theorem left (h : Wants m c) : Wants (m >>= f) c := fun r => .left (h r)
theorem right (g : ∀ a, Wants (f a) c) : Wants (m >>= f) c := fun _ => .right fun ⟨a, s⟩ => g a s
theorem require {b why} : Wants (monadLift (require b why) : StateT σ P Unit) b := fun _ => .left .require
end Wants
theorem marks_want [M : Model] [Q : Seating] (h : Q.names = []) : Wants markRows (M.terms.prompted = none) := by
  have last {β a b f} : Wants (Outline.terms.prompted.mapM (repeated · a b) >>= f : R β) (M.terms.prompted = none) := .left <| by
    show Wants (M.terms.prompted.mapM _) _; cases M.terms.prompted; · exact fun _ _ _ _ _ => rfl
    exact fun r _ _ _ e => let ⟨_, _, e, _⟩ := ok_bind.1 e; nomatch h.symm.trans (of_decide_eq_true (Wants.require.left r _ _ _ e)).2.1
  unfold markRows; dsimp only
  repeat' first | with_reducible exact last | split | with_reducible refine .right fun _ => ?_
theorem body_needs [M : Model] [Q : Seating] {P n a b masks} (h : Q.names = []) (own s d e f g o) :
    RunsTo (longBody P n a b masks own s d e f g o) fun _ => (a ∧ b) ∧ decide (evenlyCut ∧ M.settings.layers.all supported) ∧ M.terms.prompted = none := by
  have need {c why} (s d e f g o) : RunsTo ((require c why : F Unit) s d e f g o) fun _ => c := by
    iterate 6 refine .left ?_
    exact .require
  have plan s d e f g o : RunsTo (stages (longPlan P n) own s d e f g o) fun _ =>
      decide (evenlyCut ∧ M.settings.layers.all supported) ∧ M.terms.prompted = none := by
    exact plan_needs (Wants.right fun _ => .right fun _ => .both .require fun _ => .left (marks_want h)) _ _ _ _ _ _ _
  exact .bind (need _ _ _ _ _ _) fun ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ p => .bind (need _ _ _ _ _ _) fun ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ q _ _ _ e =>
    ⟨⟨p, q⟩, plan _ _ _ _ _ _ _ _ _ e⟩
def toAll [M : Model] : Receiving := fun _ _ _ _ told => ∑ c ∈ Finset.range M.cards, told c 0
variable {x : Inputs} {passes K N L s P n H A} (k : x.Keyed passes K N L) (every : x.lineup = .every s P n)
include every
theorem long_texts : let _ := x.byCards s.1; x.texts = .ok ⟨modelFrame, guardFrame,
    modelProof x.modelFile, guardProof x.guardFile, Long.batchText P n x.queryWork x.batchFile, verdicts, laidOut⟩ := by
  rw [Inputs.texts, every]; rfl
include k
/-- **A long batch**: its sizes, and its kind from its schedule. It has no classifier. -/
theorem Inputs.Keyed.long {v} : let U := (K.listing.slim N).unfed; let _ := x.long s.1 P
    flatSizes { (K.listing.papers N H A).unfed with verdicts := v } L = [] →
    (L.lineup = .every s P n ∧ unshared U L = wholeBatch ∧ K.terms = x.terms ∧ x.terms.prompted = none) ∧ ∃ _ : LongSuits s.1 P n, timed P ∧
      ∀ J : Roll.Job, J.H.promised = (Every.honest s.1 P).promised wholeBatch → (∀ [Setting] Q m, Spreads s.1 P n Q → Schedules
        { J.b with data := J.b.data ++ J.E m } ((Ten.honest Model.settings).promised wholeBatch) [] (longPlan.V P n Q)) → x.Kinded L J := by
  intro U T c
  have fit := k.fits; rw [Inputs.fits, Inputs.model, every] at fit; replace fit := (of_decide_eq_true fit).1
  obtain rfl : L = ⟨@laidOut (x.byCards s.1), .every s P n⟩ := by
    cases L; cases k.layout.2 _ (long_texts every); cases k.layout.1.trans every; rfl
  obtain ⟨⟨-, z, -⟩, -⟩ := flat_facts _ _ c
  have m := model_mem { (K.listing.papers N H A).unfed with verdicts := v } _ (B := unshared U ⟨@laidOut (x.byCards s.1), .every s P n⟩)
    (single_every (laid := (@laidOut (x.byCards s.1)).laid) (S := s) (P := P) (n := n)).mem
  obtain ⟨a, -, ok⟩ := z.2.1 _ m
  have h := (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 z.1).1).1).1.2.2.2.2.2.2
  let masks := @longMasks (x.byCards s.1)
  obtain ⟨w, l, text⟩ := @longText_eq (x.byCards s.1) P n x.queryWork x.batchFile
  have g := @guard_wide (x.byCards s.1) P; have laid := @laid_wide (x.byCards s.1) P h fit.1
  have frame := (@frame_wide (x.byCards s.1) P fit.1).symm
  rw [frame, ← g.2.2.2] at text
  have runs {body} (text : @Long.batchText (x.byCards s.1) P n x.queryWork x.batchFile =
      batchOf modelFrame 512 spread @body x.queryWork x.batchFile w l) : x.Runs spread @body :=
    ⟨rfl, _, w, l, fun _ t => by cases (long_texts every).symm.trans t; exact ⟨text, frame, g.2.2.2.symm, rfl⟩⟩
  replace runs := runs text
  obtain ⟨⟨p, b⟩, -⟩ := batched k.key runs
  obtain ⟨_, _, _, _, ⟨⟨⟨u, u'⟩, even, plain⟩, -⟩, -⟩ := b.ran (returns_run long_seats fun _ q => body_needs q.1)
  obtain ⟨even, all⟩ := of_decide_eq_true even
  have terms : U.terms = x.terms := b.terms
  have e : unshared U ⟨@laidOut (x.byCards s.1), .every s P n⟩ = wholeBatch := by
    have d : 8 ∣ U.terms.rows / 32 := (ok.1.2.2.2.2.2.2 rfl).2.1
    have : U.slots = x.slots * 1 := (b.own long_seats).2
    show (⟨1, U.slots / 1, U.terms.rows / 32, false⟩ : Batch) = ⟨1, x.slots, 8 * (x.terms.rows / 32 / 8), false⟩
    rw [← terms, Nat.mul_div_cancel' d, this, Nat.mul_div_cancel _ one_pos]
  have sized : let E := (Ends.Model.ofEvery s.1 P n).at (unshared U ⟨@laidOut (x.byCards s.1), .every s P n⟩) U.terms.toManner
      (Ends.Lineup.every s P n).suits E.toBatch ∧ E.toTerms = U.terms ∧ E.ok ∧ (E.clamps → E.ticks ≠ 0) := ⟨z.1, a, ok, (z.2.2.2.2 _ m).1.1⟩
  rw [e, terms] at sized
  obtain ⟨shut, whole, chunks⟩ := of_decide_eq_true u; obtain ⟨-, heads, marking, time⟩ := of_decide_eq_true u'
  have S : LongSuits s.1 P n := @longSuits (x.byCards s.1) P n s.2 rfl rfl ⟨(of_decide_eq_true even).2.2.2, heads⟩ marking
    ⟨shut, whole, chunks.trans (dvd_of_eq (show 8 * (T.spans * (32 * 1)) = 256 * T.spans by ring))⟩ sized.1 sized.2.1 sized.2.2.1 sized.2.2.2
  rw [u, u'] at runs
  refine ⟨⟨rfl, e, b.terms, plain⟩, S, time, fun J promised plan => ⟨T, _, _, runs, [], card :: position, toAll, ?_⟩⟩
  have := S.parted
  refine ⟨laid.symm, ⟨@fits_wide (x.byCards s.1) P h fit.1, g.2.2.1.trans fit.2⟩, bare_declared Names.bare,
    fun _ => booked_named (of_decide_eq_true S.ok).1.1 even (Array.all_eq_true'.1 all), (by rw [plain]; nofun), long_seats,
    ⟨spread.V, longBody.V P n true true masks, longPlan.V P n, ({ · with widest := 264, lastMasks := masks }),
    fun _ => ⟨spread.den, by twin⟩, .long (by rw [Inputs.model, every]; rfl) every rfl, fun _ => ⟨_, _, rfl⟩, fun _ _ _ _ => ?_,
    fun m _ => makes_spread.mono fun Q q => ⟨⟨q.axes.1, q.axes.2.1, q.axes.2.2.2, fun _ _ _ _ _ => funext (q.received _ _ _)⟩, _, _, _,
      q.axes.1 ▸ q.whole.hears, plan Q m q, fun W => by rw [promised, spread_promised (T := S)]; exact id⟩⟩⟩
  have y : V.require True = pure () := funext₂ fun _ _ => if_pos trivial
  simp only [longBody.V, y]; rfl
theorem long_kind {S Y} (single : Single L S Y) (all : x.unshown = []) : let J := flatJob (K.listing.slim N).unfed L S Y
    flatSizes (K.listing.papers N H A).unfed L = [] → (∀ m, Coherent (J.b.data ++ J.E m)) → x.Kinded L J := fun c data => by
  obtain ⟨⟨l, e, t, plain⟩, T, time, kind⟩ := k.long every c
  have a := single.models; have b := single.honests; rw [Setup.models, l] at a; rw [l] at b; cases a; cases b
  simp only [flatJob, e, show (K.listing.slim N).unfed.terms = _ from t] at data ⊢
  let _ := x.long s.1 P
  exact kind _ rfl fun Q m q => schedules_plain (L := fun _ _ _ => false) (runs_long (fun _ => id) time) (data m) ⟨rfl, rfl⟩
    (fun _ h => .flat T.ends (h.mono (List.subset_append_right ..))) (q.seated _) plain (fun _ h => h.mono (List.subset_append_left ..))
    (fun _ lt h => by rw [q.axes.2.1] at h; exact ⟨h.good lt, h.true_iff lt rfl⟩) fun _ => q.reveal ⟨all, plain⟩
end Readable
