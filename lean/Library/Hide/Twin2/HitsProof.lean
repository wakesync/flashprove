-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/HitsProof.lean: one proof's log by class and guesses that also read draws made from the view.
About definitions, not programs.
-/
import Hide.Twin2.DraftPlay
import Hide.Twin2.Ghost
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr
variable {Name α A Ω View X B : Type}

/-- **More draws from the view don't help a guess.** -/
theorem guess_kernel [Nonempty B] {p : PMF Ω} {view : Ω → View} {E : Ω → B → Prop} {δ : ℝ≥0∞} (h : ∀ g : View → B, eventProbability p {ω | E ω (g (view ω))} ≤ δ)
    {k : Ω → PMF X} (k' : View → PMF X) (hk : ∀ ω b, p ω ≠ 0 → E ω b → k ω = k' (view ω)) (g : View → X → B) :
    eventProbability (p.bind fun ω => (k ω).map (ω, ·)) {z | E z.1 (g (view z.1) z.2)} ≤ δ := by
  let a (o : View) (b : B) : ℝ≥0∞ := ∑' ω, p ω * if view ω = o ∧ E ω b then 1 else 0
  have one : ∀ f : View → Ω → ℝ≥0∞, ∑' o, ∑' ω, p ω * (if view ω = o then f o ω else 0) = ∑' ω, p ω * f (view ω) ω := fun f => by
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun ω => by rw [tsum_eq_single (view ω) fun o ho => by simp [Ne.symm ho]]; simp
  refine le_trans ?_ (tsum_iSup_le (f := a) fun g => le_trans (le_of_eq ?_) (h g))
  · rw [event_eq, tsum_bind]
    simp only [tsum_map]
    calc _ ≤ ∑' ω, p ω * ∑' x, k' (view ω) x * if E ω (g (view ω) x) then 1 else 0 := ENNReal.tsum_le_tsum fun ω => by
          by_cases z : p ω = 0
          · simp [z]
          refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun x => ?_)
          by_cases e : E ω (g (view ω) x)
          · simp [e, hk ω _ z e]
          · simp [e]
      _ = _ := (one fun o ω => ∑' x, k' o x * if E ω (g o x) then 1 else 0).symm
      _ ≤ _ := ENNReal.tsum_le_tsum fun o => by
          calc _ = ∑' x, k' o x * a o (g o x) := by
                rw [tsum_swap]
                exact tsum_congr fun ω => congrArg _ (by by_cases v : view ω = o <;> simp [v])
            _ ≤ ∑' x, k' o x * ⨆ b, a o b := ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (le_iSup (a o) _)
            _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · rw [event_eq]
    simp only [a, ite_and, one fun o ω => if E ω (g o) then 1 else 0]
    exact tsum_congr fun ω => by simp [Set.indicator]

variable [DecidableEq Name]

omit [DecidableEq Name] in
theorem finds_congr {ω ω' : A → Digest} {i : Ad → A} (h : ∀ w n, ω' (i (.try w n)) = ω (i (.try w n))) : ∀ (moves : List (Move Name)) (k : ℕ), HashCore.Hide.Twin2.Finds ω' i (moves.map blind) k ↔ HashCore.Hide.Twin2.Finds ω i moves k := by
  have e : ∀ w b t f, hit ω' i w b t f = hit ω i w b t f := fun w b t => by
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih => exact fun f => by simp only [hit, h, ih]
  intro moves
  induction moves with
  | nil => exact fun _ => Iff.rfl
  | cons m l ih => intro k; cases m <;> simp only [List.map_cons, blind, HashCore.Hide.Twin2.Finds, ih, e]

/-- The shown entries of the trees that a proof sent. -/
def treesNow (ω : A → Digest) (i : Ad → A) (moves : List (Move Name)) (sent : Oracles Name) : List (BitString × Digest) :=
  sent.zipIdx.flatMap fun o => ((TL.of ω i o.2).now o.1.2.1 o.1.2.2 (opened moves o.1.1)).map (·.2)

theorem class_tree (play : Play Name α) {k : ℕ} {o} (h : play.sent[k]? = some o) (l : Loc) : Twin2.proofClass play (l.ad k) = .now ↔ l.Shown o.2.1 (opened play.moves o.1) := by
  cases l <;> simp [Loc.ad, Twin2.proofClass, h, Twin2.Seen, Twin2.locOf]

/-- **A proof's log by class.** -/
theorem log_split {ω : A → Digest} {i : Ad → A} {play : Play Name α} {now : A → Prop} (cls : ∀ a, now (i a) ↔ Twin2.proofClass play a = .now) {log replay : List (Entry A)}
    (perm : log.Perm (replay ++ treeLogs ω i play.sent 0)) (states : ∀ e ∈ replay, ∃ a, e.1 = i a ∧ ∀ k (l : Loc), a ≠ l.ad k) :
    ((log.filter fun e => now e.1).map (·.2)).Perm (replay.map (·.2) ++ treesNow ω i play.moves play.sent) ∧
      ∀ e ∈ log, ¬ now e.1 → ∃ k, ∃ o ∈ play.sent[k]?, ∃ e' ∈ (TL.of ω i k).shut o.2.1 o.2.2 (opened play.moves o.1), e'.2 = e.2 := by
  have all : ∀ e ∈ replay, now e.1 := fun e m => by
    obtain ⟨a, b, c⟩ := states e m
    rw [b, cls]
    cases a <;> first | rfl | exact absurd rfl (c _ (.leaf _)) | exact absurd rfl (c _ (.part _ _)) | exact absurd rfl (c _ (.four _)) | exact absurd rfl (c _ (.node _ _))
  refine ⟨((perm.filter _).map _).trans (.of_eq ?_), fun e m no => ?_⟩
  · rw [List.filter_append, List.map_append, List.filter_eq_self.2 fun e m => decide_eq_true (all e m), treeLogs_eq, List.filter_flatMap, List.map_flatMap, treesNow]
    refine congrArg _ (List.flatMap_congr fun o m => ?_)
    simp only [lift, List.filter_map, List.map_map, TL.now, Function.comp_def, cls, class_tree play (List.mem_zipIdx_iff_getElem?.1 m)]
  · obtain m | m := List.mem_append.1 (perm.subset m)
    · exact absurd (all e m) no
    · rw [treeLogs_eq] at m
      obtain ⟨o, a, m⟩ := List.mem_flatMap.1 m
      obtain ⟨e', b, rfl⟩ := List.mem_map.1 m
      have a := List.mem_zipIdx_iff_getElem?.1 a
      exact ⟨o.2, o.1, a, e', List.mem_filter.2 ⟨b, by simpa [cls, class_tree play a] using no⟩, rfl⟩

theorem attempt_states (ω : A → Digest) (i : Ad → A) (shows) (label : String) (statement : Bytes) (moves : List (Move Name)) (seen) :
    ∀ e ∈ (labRun ω (attemptA i shows label statement moves seen)).2, ∃ a, e.1 = i a ∧ ∀ k (l : Loc), a ≠ l.ad k := fun x m => by
  simp only [attemptA, labRun_bind, List.mem_append] at m
  rcases m with m | m
  · obtain rfl : x = (i (.state 0), _, _) := List.mem_singleton.1 m
    exact ⟨_, rfl, fun k l => by cases l <;> nofun⟩
  · obtain ⟨l, a, -, b⟩ := replay_addresses ω i shows moves _ seen [] ⟨0, 1, 0, 0⟩ _ le_rfl
    obtain ⟨y, c, d⟩ := List.mem_map.1 (show x.1 ∈ l.map i from a ▸ List.mem_map_of_mem (f := fun e : Entry A => e.1) m)
    exact ⟨y, d.symm, fun k l q => by have := b y c; rw [q] at this; cases l <;> exact this⟩

end FlashProve.Compiler.Twin
