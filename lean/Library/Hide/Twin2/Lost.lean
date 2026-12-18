-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Lost.lean: how often the world of honest views aborts: a dropped one-time proof, a dropped first attempt of a batch, or overload.
-/
import Hide.Twin2.Fair
import Hide.Twin2.Worlds

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {α β : Type}

theorem lost_obind (p : PMF (Option α)) (f : α → PMF (Option β)) : obind p f none = p none + ∑' a, p (some a) * f a none := by
  rw [obind, PMF.bind_apply, ← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable, add_comm]
  simp

theorem keptLaw_none {Ω O : Type} (law : PMF Ω) (kept : Ω → Prop) (object : Ω → O) : keptLaw law kept object none = avg law fun ω => if kept ω then 0 else 1 := by
  rw [keptLaw, PMF.map_apply]
  exact tsum_congr fun ω => by by_cases k : kept ω <;> simp [k]

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}
  {leak admits bounds} (hides : honest.Hides leak admits bounds) {string : List Bytes} (F : Frame honest) (told : Batch T.Mode → PMF (BatchLeak Report))

/-- How often the log names each copy. -/
def countsIn (m : ℕ) (log : Log) : Fin (m + 1) → ℕ := fun c => log.countP (·.1 = c.val + 1)

/-- The log names copies only. -/
def Ranged (m : ℕ) (log : Log) : Prop := ∀ entry ∈ log, ∃ c : Fin (m + 1), entry.1 = c.val + 1

theorem countsIn_snoc {m : ℕ} (log : Log) (c : Fin (m + 1)) (places) : countsIn m (log ++ [(c.val + 1, places)]) = oneMore (countsIn m log) c := funext fun c' => by
  simp [countsIn, oneMore, List.countP_append, List.countP_cons, Fin.val_inj]

theorem crowded_of_not_served {m : ℕ} {log : Log} (ranged : Ranged m log) (h : ¬ Served bounds log) : Crowded bounds.serves (countsIn m log) := by
  obtain ⟨copy, many⟩ := not_forall.1 h
  obtain ⟨entry, mem, e⟩ := List.countP_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) (not_le.1 many))
  obtain ⟨c, hc⟩ := ranged entry mem
  exact ⟨c, by simpa only [countsIn, ← hc, of_decide_eq_true e] using not_le.1 many⟩

variable {secrets : Secrets} {seen : (ℕ → SetupCoins) → T.Randomness → (b : Batch T.Mode) → Tosses → PMF (Option (View (protocol := protocol) (Report := Report) b.mode))}
  {scheduler : ServiceView (Files (T := T) (Report := Report)) → Option (Batch T.Mode)} {ok : Batch T.Mode → Prop} {δ₀ δ : ℝ≥0∞}

/-! ## At fair coins -/

variable {sizes} (small : honest.Small admits sizes)
include small

omit small hides in
/-- The coins of the one-time proofs are fair at each value of the roots and points. -/
def FairAhead (K : ℕ) : Prop := ∀ (seals : ℕ → Digest × Digest), ∀ i < 2,
  Fair (fun ahead => F.law ahead * if (fun i => ((F.coins ahead i).root, (F.coins ahead i).point)) = seals then 1 else 0) (fun ahead => (F.coins ahead i).tosses) K

theorem first_lost (fair : FairAhead F sizes.moves) (starts : honest.Starts secrets string) :
    avg F.law (fun ahead => keptLaw (lawOf honest.sample) (honest.KeptOffline honest.first secrets string (F.coins ahead)) id none) ≤ hides.abort string := by
  let sealsOf (ahead : F.Ahead) : ℕ → Digest × Digest := fun i => ((F.coins ahead i).root, (F.coins ahead i).point)
  let at_ (seals : ℕ → Digest × Digest) : ℕ → SetupCoins := fun i => ⟨(seals i).1, (seals i).2, default⟩
  have split (f : F.Ahead → ℝ≥0∞) : avg F.law f = ∑' seals, ∑' ahead, (F.law ahead * if sealsOf ahead = seals then 1 else 0) * f ahead := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun ahead => ?_
    rw [tsum_eq_single (sealsOf ahead) fun seals ne => by simp [ne.symm]]
    simp
  refine le_trans ?_ ((split fun _ => hides.abort string).symm.trans (avg_const _ _)).le
  rw [split]
  refine ENNReal.tsum_le_tsum fun seals => ?_
  rw [ENNReal.tsum_mul_right]
  refine le_trans ?_ (mul_le_mul_right (hides.abortOffline secrets string (at_ seals) starts) _)
  simp only [keptLaw_none, avg]
  rw [tsum_swap, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun randomness => ?_
  by_cases zero : lawOf honest.sample randomness = 0
  · simp [zero]
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  have each := (small.offline secrets string (at_ seals) starts randomness zero).2
  set helds := honest.held honest.first secrets string (at_ seals) randomness
  calc _ ≤ ∑' ahead, (F.law ahead * if sealsOf ahead = seals then 1 else 0) *
        (helds.zipIdx.map fun e => lostAt (e.1.attempts false).2 [e.1.anchor, e.1.sealed] [] [] (F.coins ahead e.2).tosses).sum := ENNReal.tsum_le_tsum fun ahead => ?_
    _ = (helds.zipIdx.map fun e => (∑' ahead, F.law ahead * if sealsOf ahead = seals then 1 else 0) * (e.1.attempts false).2.dropped).sum := ?_
    _ = _ := by rw [List.sum_map_mul_left, ← List.zipIdx_map_fst 0 helds, List.map_map, List.zipIdx_map_fst]; rfl
  · by_cases same : sealsOf ahead = seals
    · refine mul_le_mul_right ?_ _
      split_ifs with kept
      · exact zero_le
      · obtain ⟨e, lost⟩ := not_forall.1 kept
        obtain ⟨mem, lost⟩ := Classical.not_imp.1 lost
        subst same
        refine le_trans (le_of_eq ?_) (List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem (f := fun e => lostAt (e.1.attempts false).2 [e.1.anchor, e.1.sealed] [] [] (F.coins ahead e.2).tosses) mem))
        exact (if_neg lost).symm
    · simp [same]
  · have two : helds.length ≤ 2 := by
      have rest : ∀ (o : Option (Committed (protocol honest.first).Name Safeguard)) (f : ∀ part, o = some part → List (Held (protocol honest.first).Name)),
          (∀ part mem, (f part mem).length = 1) → (o.pelim [] f).length ≤ 1 := by
        rintro (_ | _) f one
        exacts [Nat.zero_le _, (one _ rfl).le]
      exact Nat.succ_le_succ (rest _ _ fun _ _ => rfl)
    have inside : ∀ e ∈ helds.zipIdx, e.1 ∈ helds ∧ e.2 < 2 := fun e mem =>
      ⟨List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 mem), by have := List.snd_lt_of_mem_zipIdx mem; omega⟩
    generalize helds.zipIdx = l at inside
    induction l with
    | nil => simp
    | cons e l ih =>
      obtain ⟨⟨-, regular, few⟩, -⟩ := each e.1 (inside e List.mem_cons_self).1
      simp only [List.map_cons, List.sum_cons, mul_add, ENNReal.tsum_add, ih fun e mem => inside e (List.mem_cons_of_mem _ mem)]
      exact congrArg (· + _) ((fair seals e.2 (inside e List.mem_cons_self).2).dropped _ [] [] _ _ regular fun t => (few t).1)

end FlashProve.Compiler.Twin
