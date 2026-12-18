-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Copyright (c) 2026 James Waters; Copyright (c) 2026 Emile; Apache-2.0) for a part.
Hide/Twin2/Exchange.lean: a hidden object that a run reads at few places, chosen as it goes, can be exchanged for one that dominates it at every such set of places.
-/
import Face.Hides
import Hide.Twin2.Under

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {Ω O V τ σ α β : Type}

/-- The object of a kept draw. -/
def keptLaw (law : PMF Ω) (kept : Ω → Prop) (object : Ω → O) : PMF (Option O) := law.map fun ω => if kept ω then some (object ω) else none

theorem keptLaw_sum (law : PMF Ω) (kept : Ω → Prop) (object : Ω → O) (g : O → ℝ≥0∞) :
    ∑' o, keptLaw law kept object (some o) * g o = ∑' ω, law ω * if kept ω then g (object ω) else 0 := by
  simp only [keptLaw, PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ω => ?_
  by_cases h : kept ω
  · rw [tsum_eq_single (object ω) fun o ne => by simp [h, ne]]
    simp [h]
  · simp [h]

/-- Domination of a cut, on values that read the cut only. -/
theorem Dominated.sum {law : PMF Ω} {kept : Ω → Prop} {object : Ω → O} {q : PMF O} {cut : O → V} (h : Dominated law kept (cut ∘ object) (q.map cut))
    {g : O → ℝ≥0∞} (reads : ∀ o o', cut o = cut o' → g o = g o') : ∑' o, keptLaw law kept object (some o) * g o ≤ ∑' o, q o * g o := by
  let G (seen : V) : ℝ≥0∞ := if e : ∃ o, cut o = seen then g e.choose else 0
  have through (o : O) : g o = G (cut o) := by
    have e : ∃ o', cut o' = cut o := ⟨o, rfl⟩
    simp only [G, dif_pos e]
    exact (reads _ _ e.choose_spec).symm
  have right : ∑' o, q o * g o = ∑' seen, (q.map cut) seen * G seen := by
    simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun o => ?_
    rw [tsum_eq_single (cut o) fun seen ne => by simp [ne], if_pos rfl, through]
  have left : ∑' ω, law ω * (if kept ω then g (object ω) else 0) = ∑' seen, eventProbability law {ω | kept ω ∧ (cut ∘ object) ω = seen} * G seen := by
    simp only [eventProbability, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun ω => ?_
    rw [tsum_eq_single (cut (object ω)) fun seen ne => by simp [Set.indicator, ne.symm]]
    by_cases k : kept ω <;> simp [Set.indicator, k, through]
  rw [keptLaw_sum, left, right]
  exact ENNReal.tsum_le_tsum fun seen => mul_le_mul_left (h seen) _

/-- **The exchange, on traces**: p, q laws of the object; at each trace that occurs, p lies under q on values that respect "same trace", and the run respects it. -/
theorem exchange_traces {p : PMF (Option O)} {q : PMF O} {F : O → PMF (Option τ)} (Same : τ → O → O → Prop) (Within : τ → Prop)
    (within : ∀ o t, F o (some t) ≠ 0 → Within t) (reads : ∀ t o o', Same t o o' → F o (some t) = F o' (some t))
    (under : ∀ t, Within t → ∀ g : O → ℝ≥0∞, (∀ o o', Same t o o' → g o = g o') → ∑' o, p (some o) * g o ≤ ∑' o, q o * g o) :
    UnderA (obind p F) (q.bind F) := fun t => by
  rw [obind_some, PMF.bind_apply]
  by_cases ok : Within t
  · exact under t ok _ (reads t)
  · have zero (o) : F o (some t) = 0 := by_contra fun ne => ok (within o t ne)
    simp [zero]

/-! ## Worlds that read an object -/

variable {I : Interface}

/-- The steps of a world, by the object. -/
structure Reader (O : Type) (I : Interface) (σ : Type) where
  start : O → OptionT PMF (Commitment × I.Published × σ)
  draw : (bound : ℕ) → OptionT PMF (Fin (bound + 1))
  query : O → σ → BitString → OptionT PMF (Digest × σ)
  batch : O → σ → Batch I.Mode → OptionT PMF (Shown I × σ)
  part : O → σ → ℕ → I.Ask → OptionT PMF (Option I.Part × σ)

@[reducible] def Reader.at (R : Reader O I σ) (o : O) : World (OptionT PMF) I := ⟨σ, R.start o, R.draw, R.query o, R.batch o, R.part o⟩

/-- World.steps with the last state. -/
def traced {m : Type → Type} [Monad m] (world : World m I) (scheduler : ServiceView I → Option (Batch I.Mode)) :
    Adversary I → ℕ → ServiceView I → world.State → m (ServiceView I × world.State)
  | .stop, _, view, state => pure (view, state)
  | .query input next, remaining, view, state => world.query state input >>= fun r =>
    traced world scheduler (next r.1) remaining { view with queryLog := view.queryLog ++ [(input, r.1)] } r.2
  | .sample bound next, remaining, view, state => world.draw bound >>= fun draw =>
    traced world scheduler (next draw) remaining { view with randomSamples := view.randomSamples ++ [draw.val] } state
  | .nextBatch _, 0, view, state => pure (view, state)
  | .nextBatch next, remaining + 1, view, state => (scheduler view).elim (pure (view, state)) fun batch => world.batch state batch >>= fun r =>
    traced world scheduler (next r.1) remaining { view with batches := view.batches ++ [r.1] } r.2
  | .askPart batch ask next, remaining, view, state => world.part state batch ask >>= fun r =>
    traced world scheduler (next r.1) remaining { view with parts := view.parts ++ [(batch, ask, r.1)] } r.2

theorem traced_fst {m : Type → Type} [Monad m] [LawfulMonad m] (world : World m I) (scheduler) (adversary : Adversary I) :
    ∀ n view state, (·.1) <$> traced world scheduler adversary n view state = world.steps scheduler adversary n view state := by
  induction adversary with
  | stop => intro _ _ _; simp only [traced, World.steps, map_pure]
  | query x next ih => intro _ _ _; simp only [traced, World.steps, map_bind, ih]
  | sample b next ih => intro _ _ _; simp only [traced, World.steps, map_bind, ih]
  | askPart i a next ih => intro _ _ _; simp only [traced, World.steps, map_bind, ih]
  | nextBatch next ih =>
    intro n view state
    cases n with
    | zero => simp only [traced, World.steps, map_pure]
    | succ n =>
      rw [traced, World.steps]
      cases scheduler view <;> simp only [Option.elim, map_pure, map_bind, ih]

/-- A step reads the object only where the state after it says, and what was read stays read. -/
def Reads (Same : σ → O → O → Prop) (Within : σ → Prop) (s : σ) (step : O → OptionT PMF (α × σ)) : Prop :=
  (∀ x o o', Same x.2 o o' → (step o).run (some x) = (step o').run (some x)) ∧
  ∀ o x, (step o).run (some x) ≠ 0 → Within x.2 ∧ ∀ a b, Same x.2 a b → Same s a b

structure Reader.Local (R : Reader O I σ) (Same : σ → O → O → Prop) (Within : σ → Prop) (ok : Batch I.Mode → Prop) : Prop where
  start : ∀ x o o', Same x.2.2 o o' → (R.start o).run (some x) = (R.start o').run (some x)
  started : ∀ o x, (R.start o).run (some x) ≠ 0 → Within x.2.2
  query : ∀ s, Within s → ∀ input, Reads Same Within s (R.query · s input)
  batch : ∀ s, Within s → ∀ b, ok b → Reads Same Within s (R.batch · s b)
  part : ∀ s, Within s → ∀ n ask, Reads Same Within s (R.part · s n ask)

variable {R : Reader O I σ} {Same : σ → O → O → Prop} {Within : σ → Prop} {ok : Batch I.Mode → Prop}

theorem Reads.pure {s : σ} (within : Within s) (a : α) : Reads Same Within s fun _ : O => (Pure.pure (a, s) : OptionT PMF (α × σ)) :=
  ⟨fun _ _ _ _ => rfl, fun _ x ne => by
    obtain rfl : x = (a, s) := by
      by_contra other
      exact ne (PMF.pure_apply_of_ne _ _ fun e => other (Option.some.inj e))
    exact ⟨within, fun _ _ h => h⟩⟩

theorem Reads.bind {s : σ} {step : O → OptionT PMF (α × σ)} (h : Reads Same Within s step) {rest : O → α × σ → OptionT PMF (β × σ)}
    (hrest : ∀ x, Within x.2 → Reads Same Within x.2 (rest · x)) : Reads Same Within s fun o => step o >>= rest o := by
  refine ⟨fun y o o' same => ?_, fun o y ne => ?_⟩
  · simp only [run_bind, obind_some]
    refine tsum_congr fun x => ?_
    by_cases w : Within x.2
    · rw [(hrest x w).1 y o o' same]
      by_cases zero : (rest o' x).run (some y) = 0
      · simp [zero]
      · rw [h.1 x o o' (((hrest x w).2 o' y zero).2 _ _ same)]
    · have none (a) : (step a).run (some x) = 0 := by_contra fun ne => w (h.2 a x ne).1
      simp [none]
  · rw [run_bind, obind_some, Ne, ENNReal.tsum_eq_zero, not_forall] at ne
    obtain ⟨x, ne⟩ := ne
    have first := h.2 o x (left_ne_zero_of_mul ne)
    have second := (hrest x first.1).2 o y (right_ne_zero_of_mul ne)
    exact ⟨second.1, fun a b same => first.2 a b (second.2 a b same)⟩

theorem Reads.draw {s : σ} (draw : OptionT PMF α) {rest : O → α → OptionT PMF (β × σ)} (hrest : ∀ a, Reads Same Within s (rest · a)) :
    Reads Same Within s fun o => draw >>= rest o := by
  refine ⟨fun y o o' same => ?_, fun o y ne => ?_⟩
  · simp only [run_bind, obind_some]
    exact tsum_congr fun a => congrArg _ ((hrest a).1 y o o' same)
  · rw [run_bind, obind_some, Ne, ENNReal.tsum_eq_zero, not_forall] at ne
    obtain ⟨a, ne⟩ := ne
    exact (hrest a).2 o y (right_ne_zero_of_mul ne)

theorem Reader.Local.traced (h : R.Local Same Within ok) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary : Adversary I) :
    ∀ n view s, Within s → Reads Same Within s fun o => traced (R.at o) scheduler adversary n view s := by
  induction adversary with
  | stop => exact fun _ view s w => Reads.pure w view
  | query x next ih => exact fun n view s w => (h.query s w x).bind fun r w' => ih r.1 n { view with queryLog := view.queryLog ++ [(x, r.1)] } r.2 w'
  | sample b next ih => exact fun n view s w => Reads.draw (R.draw b) fun a => ih _ _ _ _ w
  | askPart i a next ih => exact fun n view s w => (h.part s w i a).bind fun r w' => ih r.1 n { view with parts := view.parts ++ [(i, a, r.1)] } r.2 w'
  | nextBatch next ih =>
    intro n view s w
    cases n with
    | zero => exact Reads.pure w view
    | succ n =>
      simp only [Twin.traced]
      cases chosen : scheduler view with
      | none => exact Reads.pure w view
      | some b => exact (h.batch s w b (fits view b chosen)).bind fun r w' => ih _ _ _ _ w'

theorem UnderA.map {p q : PMF (Option α)} (h : UnderA p q) (f : α → β) : UnderA (p.map (Option.map f)) (q.map (Option.map f)) := fun b => by
  rw [map_some, map_some]
  exact ENNReal.tsum_le_tsum fun a => by split <;> [exact h a; exact le_rfl]

/-- **The exchange**: if p lies under q on all values that respect what a state within the budget has read, the experiment over p lies under the one over q. -/
theorem Reader.Local.exchange (h : R.Local Same Within ok) {p : PMF (Option O)} {q : PMF O}
    (under : ∀ s, Within s → ∀ g : O → ℝ≥0∞, (∀ o o', Same s o o' → g o = g o') → ∑' o, p (some o) * g o ≤ ∑' o, q o * g o)
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary : Commitment → I.Published → Adversary I) (n : ℕ) :
    UnderA (obind p fun o => ((R.at o).experiment scheduler adversary n).run) (q.bind fun o => ((R.at o).experiment scheduler adversary n).run) := by
  let F (o : O) : OptionT PMF (ServiceView I × σ) := R.start o >>= fun x => Twin.traced (R.at o) scheduler (adversary x.1 x.2.1) n { commitment := x.1, published := x.2.1 } x.2.2
  have view (o : O) : ((R.at o).experiment scheduler adversary n).run = (F o).run.map (Option.map (·.1)) := by
    have e : (R.at o).experiment scheduler adversary n = (·.1) <$> F o := by
      simp only [F, map_bind]
      exact bind_congr fun a => (traced_fst (R.at o) ..).symm
    rw [e, ← bind_pure_comp, run_bind]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    cases x <;> rfl
  have later (x : Commitment × I.Published × σ) := h.traced fits (adversary x.1 x.2.1) n { commitment := x.1, published := x.2.1 } x.2.2
  have main : UnderA (obind p fun o => (F o).run) (q.bind fun o => (F o).run) := by
    refine exchange_traces (fun t => Same t.2) (fun t => Within t.2) (fun o t ne => ?_) (fun t o o' same => ?_) fun t => under t.2
    · rw [run_bind, obind_some, Ne, ENNReal.tsum_eq_zero, not_forall] at ne
      obtain ⟨x, ne⟩ := ne
      exact ((later x (h.started o x (left_ne_zero_of_mul ne))).2 o t (right_ne_zero_of_mul ne)).1
    · simp only [F, run_bind, obind_some]
      refine tsum_congr fun x => ?_
      by_cases w : Within x.2.2
      · rw [(later x w).1 t o o' same]
        by_cases zero : (Twin.traced (R.at o') scheduler (adversary x.1 x.2.1) n { commitment := x.1, published := x.2.1 } x.2.2).run (some t) = 0
        · simp [zero]
        · rw [h.start x o o' (((later x w).2 o' t zero).2 _ _ same)]
      · have none (a) : (R.start a).run (some x) = 0 := by_contra fun ne => w (h.started a x ne)
        simp [none]
  have := main.map (·.1)
  simp only [view]
  rw [PMF.map_bind] at this
  refine fun a => le_trans (le_of_eq ?_) (this a)
  unfold obind
  rw [PMF.map_bind]
  refine congrArg (fun k => PMF.bind p k (some a)) (funext fun o => ?_)
  cases o with
  | none => exact (PMF.pure_map (Option.map fun x : ServiceView I × σ => x.1) none).symm
  | some o => rfl

/-! ## At the commitments -/

section
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report} {leak admits bounds}

/-- The one-time proofs, with anchors and copies shown at these places. -/
def cutAt {Name : Type} (places : ℕ → ℕ → Finset ℕ) (shown : List (Offline Name)) : List (Offline Name) := shown.zipIdx.map fun (one, i) => one.at (places i)

/-- The places are within the budget of Hides.commitments. -/
def InBudget (bounds : HidingBounds) (places : ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ i copy, (places i copy).card ≤ if copy = 0 then bounds.spare else bounds.opens * bounds.serves

/-- The premise "under" of the exchange, at the places that a state has read. -/
theorem commitments_under (hides : honest.Hides leak admits bounds) {secrets string} (coins) (starts : honest.Starts secrets string) (read : σ → ℕ → ℕ → Finset ℕ)
    (s : σ) (within : InBudget bounds (read s)) (g : List (Offline (protocol honest.first).Name) → ℝ≥0∞) (reads : ∀ o o', cutAt (read s) o = cutAt (read s) o' → g o = g o') :
    ∑' o, keptLaw (lawOf honest.sample) (honest.KeptOffline honest.first secrets string coins) (honest.offline honest.first secrets string coins) (some o) * g o ≤
      ∑' o, hides.offline string coins o * g o :=
  Dominated.sum (cut := cutAt (read s)) (hides.commitments secrets string coins (read s) starts within) reads

/-- The places that a list of batches has read: each names its copy, and its places for each secret. -/
def readBy (log : List (ℕ × (ℕ → Finset ℕ))) (i copy : ℕ) : Finset ℕ := ((log.filter (·.1 = copy)).map (·.2 i)).foldr (· ∪ ·) ∅

theorem readBy_snoc (log : List (ℕ × (ℕ → Finset ℕ))) (entry) (i copy : ℕ) :
    readBy (log ++ [entry]) i copy = readBy log i copy ∪ if entry.1 = copy then entry.2 i else ∅ := by
  induction log with
  | nil => by_cases e : entry.1 = copy <;> simp [readBy, e]
  | cons a log ih =>
    unfold readBy at ih ⊢
    by_cases e : a.1 = copy
    · simp only [List.cons_append, List.filter_cons, e, decide_true, if_true, List.map_cons, List.foldr_cons, ih, Finset.union_assoc]
    · simp only [List.cons_append, List.filter_cons, e, decide_false, Bool.false_eq_true, if_false, ih]

theorem readBy_card {opens : ℕ} (log : List (ℕ × (ℕ → Finset ℕ))) (few : ∀ entry ∈ log, ∀ i, (entry.2 i).card ≤ opens) (i copy : ℕ) :
    (readBy log i copy).card ≤ opens * log.countP (·.1 = copy) := by
  induction log with
  | nil => simp [readBy]
  | cons a log ih =>
    have rest := ih fun entry mem => few entry (List.mem_cons_of_mem _ mem)
    unfold readBy at rest ⊢
    by_cases e : a.1 = copy
    · simp only [List.filter_cons, e, decide_true, if_true, List.map_cons, List.foldr_cons, List.countP_cons, Nat.mul_add, Nat.mul_one]
      exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (few a List.mem_cons_self i) rest).trans (Nat.add_comm _ _).le)
    · simpa only [List.filter_cons, e, decide_false, Bool.false_eq_true, if_false, List.countP_cons, Nat.add_zero] using rest

/-- No batch names the copy 0 and no copy is named too often: the places are within the budget. -/
theorem inBudget_readBy {bounds : HidingBounds} (log : List (ℕ × (ℕ → Finset ℕ))) (few : ∀ entry ∈ log, ∀ i, (entry.2 i).card ≤ bounds.opens)
    (copies : ∀ entry ∈ log, entry.1 ≠ 0) (serves : ∀ copy, log.countP (·.1 = copy) ≤ bounds.serves) : InBudget bounds (readBy log) := fun i copy => by
  refine (readBy_card log few i copy).trans ?_
  split_ifs with zero
  · rw [List.countP_eq_zero.2 fun entry mem => by simpa [zero] using copies entry mem]
    exact Nat.zero_le _
  · exact Nat.mul_le_mul_left _ (serves copy)

/-- More places tell more. -/
theorem cutAt_mono {Name : Type} {places places' : ℕ → ℕ → Finset ℕ} (le : ∀ i copy, places i copy ⊆ places' i copy) {o o' : List (Offline Name)}
    (same : cutAt places' o = cutAt places' o') : cutAt places o = cutAt places o' := by
  have again (o : List (Offline Name)) : cutAt places (cutAt places' o) = cutAt places o := by
    refine List.ext_getElem (by simp [cutAt]) fun i _ _ => ?_
    simp only [cutAt, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, Offline.at]
    congr 1
    funext copy place
    by_cases mem : place ∈ places i copy
    · simp [mem, le i copy mem]
    · simp [mem]
  rw [← again o, same, again]

end

end FlashProve.Compiler.Twin
