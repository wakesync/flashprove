-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Apache-2.0) for a part.
Hide/Twin2/Loose.lean: the world of honest views without the abort at overload and without a log. It aborts only when an attempt is dropped, and it lies under J but for overload.
Shared with VCV-io (`massA_obind`, after Prob/Count.lean of FlashProve 0.16.0): CREDITS.md, section 4.
-/
import Hide.Twin2.Lost

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {α β γ : Type}

/-- The mean of a value over what doesn't abort. -/
def massA (p : PMF (Option α)) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p (some a) * f a

theorem massA_obind (p : PMF (Option α)) (k : α → PMF (Option β)) (f : β → ℝ≥0∞) : massA (obind p k) f = massA p fun a => massA (k a) f := by
  simp only [massA, obind_some, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem massA_bind (p : PMF α) (k : α → PMF (Option β)) (f : β → ℝ≥0∞) : massA (p.bind k) f = avg p fun a => massA (k a) f := by
  simp only [massA, avg, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem massA_pure (a : α) (f : α → ℝ≥0∞) : massA (PMF.pure (some a)) f = f a := by
  rw [massA, tsum_eq_single a fun b ne => by simp [PMF.pure_apply, ne]]
  simp

theorem massA_sure (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) : massA (p.map fun a => some (g a)) f = avg p fun a => f (g a) := by
  rw [PMF.map, massA_bind]
  simp only [Function.comp_def, massA_pure]

theorem massA_le_one (p : PMF (Option α)) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : massA p f ≤ 1 :=
  (ENNReal.tsum_le_tsum fun a => mul_le_of_le_one_right' (h a)).trans (le_self_add.trans (tsum_some p).le)

theorem avg_add_const (p : PMF α) (f : α → ℝ≥0∞) (x : ℝ≥0∞) : avg p (fun a => f a + x) = avg p f + x := by
  simp only [avg, mul_add, ENNReal.tsum_add]
  exact congrArg _ (avg_const p x)

theorem sure_le (p : PMF α) (g : α → β) (g' : α → γ) {f : β → ℝ≥0∞} {f' : γ → ℝ≥0∞} {y : ℝ≥0∞} (h : ∀ a, f (g a) ≤ f' (g' a) + y) :
    massA (p.map fun a => some (g a)) f ≤ massA (p.map fun a => some (g' a)) f' + y := by
  rw [massA_sure, massA_sure, ← avg_add_const]
  exact avg_mono p fun a _ => h a

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}
  {leak admits bounds} (hides : honest.Hides leak admits bounds) (string : List Bytes) (F : Frame honest) (told : Batch T.Mode → PMF (BatchLeak Report))
  (secrets : Secrets) (seen : (ℕ → SetupCoins) → T.Randomness → (b : Batch T.Mode) → Tosses → PMF (Option (View (protocol := protocol) (Report := Report) b.mode)))

/-- The honest views, rendered; it aborts when an attempt is dropped. -/
@[reducible] def Frame.plain : World (OptionT PMF) (Files (T := T) (Report := Report)) where
  State := (F.Ahead × T.Randomness) × F.State
  start := OptionT.mk (F.law.bind fun ahead => obind (keptLaw (lawOf honest.sample) (honest.KeptOffline honest.first secrets string (F.coins ahead)) id) fun randomness =>
    (F.start ahead (cutAt (fun _ _ => ∅) (honest.offline honest.first secrets string (F.coins ahead) randomness))).map fun x => some (x.1, x.2.1, (ahead, randomness), x.2.2))
  draw bound := OptionT.mk ((PMF.uniformOfFintype (Fin (bound + 1))).map some)
  query s x := OptionT.mk ((F.query s.2 x).map fun z => some (z.1, s.1, z.2))
  batch s b := OptionT.mk ((F.lawAt b.mode).bind fun own => obind (seen (F.coins s.1.1) s.1.2 b (F.tosses _ own)) fun v =>
    (F.batch s.2 b own v).map fun z => some (z.1, s.1, z.2))
  part s n ask := OptionT.mk ((F.part s.2 n ask).map fun z => some (z.1, s.1, z.2))

variable {string secrets seen} {ok : Batch T.Mode → Prop} {scheduler : ServiceView (Files (T := T) (Report := Report)) → Option (Batch T.Mode)}
  (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
include fits

theorem plain_steps {ahead randomness}
    (under : ∀ b, ok b → ∀ tosses, Under (seen (F.coins ahead) randomness b tosses) (online hides string told (honest.offline honest.first secrets string (F.coins ahead) randomness) b tosses))
    {f : ServiceView (Files (T := T) (Report := Report)) → ℝ≥0∞} (one : ∀ v, f v ≤ 1) (adversary : Adversary (Files (T := T) (Report := Report))) :
    ∀ n view s log, Ranged ((protocol honest.first).model.copies - 1) log →
      massA ((F.plain string secrets seen).steps scheduler adversary n view ((ahead, randomness), s)).run f ≤
        massA (traced ((F.viewed hides string secrets seen ahead).at randomness) scheduler adversary n view (s, log)).run (fun x => f x.1) +
          crowd bounds.serves n (countsIn ((protocol honest.first).model.copies - 1) log) := by
  have stop (view) (s : F.State × Log) (y : ℝ≥0∞) : massA (PMF.pure (some view)) f ≤ massA (PMF.pure (some (view, s))) (fun x => f x.1) + y := by
    rw [massA_pure, massA_pure]; exact le_self_add
  have step {A : Type} (p : PMF A) {l r : A → ℝ≥0∞} {y : ℝ≥0∞} (h : ∀ a, l a ≤ r a + y) : avg p l ≤ avg p r + y := (avg_mono p fun a _ => h a).trans_eq (avg_add_const p r y)
  induction adversary with
  | stop => exact fun _ view s log _ => stop view _ _
  | query x next ih =>
    intro n view s log r
    simp only [World.steps, traced, run_bind, massA_obind]
    exact sure_le (F.query s x) _ (fun z => (z.1, z.2, log)) fun z => ih _ n _ z.2 log r
  | sample b next ih =>
    intro n view s log r
    simp only [World.steps, traced, run_bind, massA_obind]
    exact sure_le _ id id fun z => ih _ n _ s log r
  | askPart i a next ih =>
    intro n view s log r
    simp only [World.steps, traced, run_bind, massA_obind]
    exact sure_le (F.part s i a) _ (fun z => (z.1, z.2, log)) fun z => ih _ n _ z.2 log r
  | nextBatch next ih =>
    intro n view s log r
    cases n with
    | zero => exact stop view _ _
    | succ n =>
      simp only [World.steps, traced]
      cases chosen : scheduler view with
      | none => exact stop view _ _
      | some b =>
        have okb := fits view b chosen
        simp only [Option.elim, run_bind, massA_obind]
        refine ((massA_bind _ _ _).trans_le (step _ fun own => ?_)).trans_eq (congrArg (· + _) (massA_bind _ _ _).symm)
        rw [massA_obind, massA_obind]
        let bound (v : View (protocol := protocol) (Report := Report) b.mode) : ℝ≥0∞ :=
          crowd bounds.serves n (countsIn ((protocol honest.first).model.copies - 1) (logged hides string log b.mode (F.tosses _ own) v.1))
        have total : massA (seen (F.coins ahead) randomness b (F.tosses _ own)) bound ≤ crowd bounds.serves (n + 1) (countsIn ((protocol honest.first).model.copies - 1) log) := by
          refine (ENNReal.tsum_le_tsum fun v => mul_le_mul_left (under b okb _ v) _).trans ?_
          refine (avg_bind _ _ _).trans_le (avg_mono _ (g := fun c => crowd bounds.serves n (oneMore (countsIn _ log) c)) fun c _ => avg_le _ fun v mem => ?_)
          simp only [bound, logged, onlineAt_fst hides told mem, countsIn_snoc, le_refl]
        refine le_trans ?_ (add_le_add_right total _)
        rw [massA, massA, massA, ← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun v => ?_
        by_cases zero : seen (F.coins ahead) randomness b (F.tosses _ own) (some v) = 0
        · simp [zero]
        rw [← mul_add]
        refine mul_le_mul_right ?_ _
        obtain ⟨c, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 fun e => zero (le_antisymm (e ▸ under b okb _ v) zero_le)
        have ranged : Ranged ((protocol honest.first).model.copies - 1) (logged hides string log b.mode (F.tosses _ own) v.1) := fun entry inside => by
          rcases List.mem_append.1 inside with old | new
          · exact r entry old
          · exact ⟨c, by rw [List.mem_singleton.1 new]; exact onlineAt_fst hides told mem⟩
        dsimp only
        split_ifs with served
        · exact sure_le (F.batch s b own v) _ _ fun z => ih _ n _ z.2 _ ranged
        · exact (massA_le_one _ fun _ => massA_le_one _ one).trans ((crowd_of_crowded n (crowded_of_not_served ranged served)).ge.trans le_add_self)

/-- **The honest views lie under J but for overload.** -/
theorem plain_slack (starts : honest.Starts secrets string)
    (under : ∀ coins, ∀ randomness ∈ (lawOf honest.sample).support, honest.KeptOffline honest.first secrets string coins randomness → ∀ b, ok b → ∀ tosses,
      Under (seen coins randomness b tosses) (online hides string told (honest.offline honest.first secrets string coins randomness) b tosses))
    (adversary) {n most : ℕ} (few : n ≤ most) (event : Set (ServiceView (Files (T := T) (Report := Report)))) :
    (∑' a, event.indicator (fun a => ((F.plain string secrets seen).experiment scheduler adversary n).run (some a)) a) ≤
      eventProbability ((F.freeRun hides string told scheduler adversary n).map (·.1)) event + overload (protocol honest.first).model.copies bounds.serves most := by
  let f (v : ServiceView (Files (T := T) (Report := Report))) : ℝ≥0∞ := if v ∈ event then 1 else 0
  have left : (∑' a, event.indicator (fun a => ((F.plain string secrets seen).experiment scheduler adversary n).run (some a)) a) =
      massA ((F.plain string secrets seen).experiment scheduler adversary n).run f := tsum_congr fun a => by by_cases h : a ∈ event <;> simp [Set.indicator, f, h]
  have right : massA (F.viewedRun hides string secrets seen scheduler adversary n) (fun x => f x.1) ≤ eventProbability ((F.freeRun hides string told scheduler adversary n).map (·.1)) event := by
    rw [event_eq_avg, avg_map]
    exact ENNReal.tsum_le_tsum fun x => mul_le_mul_left (viewed_under_free hides F told seen scheduler adversary n starts under fits x) _
  refine left.trans_le (le_trans ?_ (add_le_add_left right _))
  rw [World.experiment, run_bind, massA_obind, Frame.viewedRun, massA_bind, ← avg_add_const]
  refine (massA_bind _ _ _).trans_le (avg_mono _ fun ahead _ => ?_)
  rw [massA_obind, massA_obind, massA, massA, keptLaw_sum, keptLaw_sum]
  refine le_trans (avg_mono _ fun randomness drawn => ?_) (avg_add_const _ _ _).le
  split_ifs with kept
  · simp only [id, tracedExperiment, run_bind, massA_obind]
    refine sure_le (F.start ahead _) _ (fun x => (x.1, x.2.1, x.2.2, [])) fun x => ?_
    exact (plain_steps hides F told fits (under _ randomness drawn kept) (fun v => by simp only [f]; split_ifs <;> simp) _ n _ x.2.2 [] nofun).trans
      (add_le_add_right ((crowd_mono _ few).trans_eq (crowd_zero _ _)) _)
  · exact zero_le

end FlashProve.Compiler.Twin
