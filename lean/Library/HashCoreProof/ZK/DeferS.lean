-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/ZK/DeferS.lean: real hashing against labels, for inputs that hold a salt and no index.
-/
import HashCoreProof.ZK.Defer

noncomputable section
open scoped ENNReal Classical
namespace HashCore.ZK
open Prob VerifiableInference

variable {ι S α : Type} [Fintype ι] [Fintype S] [Nonempty S] {key : BitString → Option S}

/-- Each index is committed once and opened as committed, and at most q other inputs that are asked or
programmed hold a salt. -/
def WFS (key : BitString → Option S) : G ι S α → Coms ι S → ℕ → Prop
  | .done _, _, _ => True
  | .ask x k, C, q => (key x = none ∧ ∀ d, WFS key (k d) C q) ∨ ∃ r, q = r + 1 ∧ ∀ d, WFS key (k d) C r
  | .sample _ k, C, q => ∀ d, WFS key (k d) C q
  | .com i x k, C, q => C i = none ∧ (∀ s, key (x s) = some s) ∧
      ∀ d, WFS key (k d) (Function.update C i (some (x, d))) q
  | .opn i x l k, C, q => C i = some (x, l) ∧ ∀ s, WFS key (k s) C q
  | .set x _ k, C, q => (key x = none ∧ WFS key k C q) ∨ ∃ r, q = r + 1 ∧ WFS key k C r

/-- The table's inputs hold at most n salts. -/
def Small (key : BitString → Option S) (T : Ans) (n : ℕ) : Prop :=
  ∃ s : Finset S, s.card ≤ n ∧ ∀ y c, T y ≠ none → key y = some c → c ∈ s

omit [Fintype ι] [Fintype S] [Nonempty S] in
theorem WFS.mono : ∀ {g : G ι S α} {C : Coms ι S} {q r : ℕ}, WFS key g C q → q ≤ r → WFS key g C r
  | .done _, _, _, _, _, _ => trivial
  | .ask _ _, _, _, r, h, hr => by
    rcases h with ⟨h, h'⟩ | ⟨q, rfl, h⟩
    · exact .inl ⟨h, fun d => (h' d).mono hr⟩
    · exact .inr ⟨r - 1, by omega, fun d => (h d).mono (by omega)⟩
  | .sample _ _, _, _, _, h, hr => fun d => (h d).mono hr
  | .com _ _ _, _, _, _, h, hr => ⟨h.1, h.2.1, fun d => (h.2.2 d).mono hr⟩
  | .opn _ _ _ _, _, _, _, h, hr => ⟨h.1, fun d => (h.2 d).mono hr⟩
  | .set _ _ _, _, _, r, h, hr => by
    rcases h with ⟨h, h'⟩ | ⟨q, rfl, h⟩
    · exact .inl ⟨h, h'.mono hr⟩
    · exact .inr ⟨r - 1, by omega, h.mono (by omega)⟩

/-- The salts not yet shown differ, and no input of the table holds one. -/
def CleanS (key : BitString → Option S) (T : Ans) (K : ι → Option S) (τ : ι → S) : Prop :=
  (∀ i j, K i = none → K j = none → τ i = τ j → i = j) ∧
    ∀ i y, K i = none → T y ≠ none → key y ≠ some (τ i)

theorem pr_hitS (c : S) : expect (unif (ι → S)) (fun τ => if ∃ i, τ i = c then 1 else 0)
    ≤ (Fintype.card ι : ℝ≥0∞) / Fintype.card S := by
  have := pr_exists_le_mul (unif (ι → S)) (fun i τ => τ i = c) (1 / Fintype.card S) fun i => by
    have : pr (unif (ι → S)) {τ | τ i = c} = pr ((unif (ι → S)).map fun τ => τ i) {c} := by
      rw [pr_map]; rfl
    rw [this, map_eval_unif_pi (A := fun _ => S), pr_singleton]; simp
  rw [pr_eq_expect] at this
  refine le_trans (le_of_eq (expect_congr _ fun τ => ?_)) (this.trans_eq (by simp [div_eq_mul_inv]))
  by_cases h : ∃ i, τ i = c <;> simp [h]

theorem deferS_aux (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1) : ∀ (g : G ι S α) (C : Coms ι S) (q : ℕ)
    (T : Ans) (K : ι → Option S) (R : (ι → S) → Ans) (Ok : (ι → S) → Prop),
    WFS key g C q → (∀ i x l, C i = some (x, l) → ∀ s, key (x s) = some s) →
    (∀ i s, K i = some s → ∃ x l, C i = some (x, l) ∧ T (x s) ≠ none) →
    (∀ τ, Ok τ → CleanS key T K τ ∧ TabRel T (R τ) C K τ) →
    (expect (unif (ι → S)) fun τ =>
        if Ok τ then (expect (g.lreal (ov K τ) (R τ)) fun z => f z.1) else 0)
      ≤ (expect (unif (ι → S)) fun τ => expect (g.ideal (ov K τ) T) fun z => f z.1)
        + q * ((Fintype.card ι : ℝ≥0∞) / Fintype.card S)
  | .done a, _, _, _, _, _, _, _, _, _, _ => by
    refine le_add_right (expect_mono _ fun τ => ?_)
    simp only [G.lreal, G.ideal, expect_pure]
    split <;> simp
  | .sample b k, C, q, T, K, R, Ok, w, hC, hK, hO => by
    simp only [G.lreal, G.ideal, expect_bind]
    have : ∀ τ, (if Ok τ then expect (unif (Fin (b + 1))) fun d =>
        (expect ((k d).lreal (ov K τ) (R τ)) fun z => f z.1) else 0) = expect (unif (Fin (b + 1))) fun d =>
        if Ok τ then (expect ((k d).lreal (ov K τ) (R τ)) fun z => f z.1) else 0 := fun τ => by
      split <;> simp [expect_zero]
    simp only [this]
    rw [expect_comm, expect_comm (unif (ι → S)), ← expect_const (unif (Fin (b + 1))) (_ * _),
      ← expect_add]
    exact expect_mono _ fun d => deferS_aux f hf (k d) C q T K R Ok (w d) hC hK hO
  | .com i x k, C, q, T, K, R, Ok, w, hC, hK, hO => by
    obtain ⟨hi, hx, w⟩ := w
    have hKi : K i = none := by
      cases h : K i with
      | none => rfl
      | some s => obtain ⟨_, _, e, -⟩ := hK i s h; simp [hi] at e
    have ne : ∀ τ, Ok τ → ∀ j y l, K j = none → C j = some (y, l) → x (τ i) ≠ y (τ j) := by
      intro τ o j y l hj hCj e
      have := congrArg key e
      rw [hx, hC j y l hCj] at this
      have := (hO τ o).1.1 i j hKi hj (Option.some.inj this)
      subst this; simp [hi] at hCj
    simp only [G.lreal, G.ideal, expect_bind]
    have : ∀ τ, (if Ok τ then expect (askL (R τ) (x (ov K τ i))) fun z =>
        (expect ((k z.1).lreal (ov K τ) z.2) fun z => f z.1) else 0) = expect (unif Digest) fun d =>
        if Ok τ then (expect ((k d).lreal (ov K τ)
          (Function.update (R τ) (x (τ i)) (some d))) fun z => f z.1) else 0 := fun τ => by
      split
      · next o =>
        have : R τ (x (τ i)) = none := by
          rw [(hO τ o).2.2 _ (ne τ o)]
          by_contra h
          exact (hO τ o).1.2 i _ hKi h (hx _)
        simp only [ov, hKi, Option.getD_none, askL, this, expect_map]
      · simp [expect_zero]
    simp only [this]
    rw [expect_comm, expect_comm (unif (ι → S)), ← expect_const (unif Digest) (_ * _),
      ← expect_add]
    refine expect_mono _ fun d => deferS_aux f hf (k d) _ q T K _ Ok (w d) ?_ ?_ ?_
    · intro j y l e
      by_cases h : j = i
      · subst h; simp at e; exact e.1 ▸ hx
      · rw [Function.update_of_ne h] at e; exact hC j y l e
    · intro j s e
      rw [Function.update_of_ne (by rintro rfl; simp [hKi] at e)]
      exact hK j s e
    · refine fun τ o => ⟨(hO τ o).1, fun j y l hj e => ?_, fun y hy => ?_⟩
      · by_cases h : j = i
        · subst h; simp at e; obtain ⟨rfl, rfl⟩ := e; simp
        · rw [Function.update_of_ne h] at e
          rw [Function.update_of_ne (ne τ o j y l hj e).symm]
          exact (hO τ o).2.1 j y l hj e
      · rw [Function.update_of_ne (hy i x d hKi (by simp))]
        refine (hO τ o).2.2 y fun j z l hj e => hy j z l hj ?_
        rwa [Function.update_of_ne (by rintro rfl; simp [hi] at e)]
  | .opn i x l k, C, q, T, K, R, Ok, w, hC, hK, hO => by
    obtain ⟨hi, w⟩ := w
    simp only [G.lreal, G.ideal]
    cases hKi : K i with
    | some s =>
      obtain ⟨y, l', e, hT⟩ := hK i s hKi
      rw [hi] at e; obtain ⟨rfl, rfl⟩ : x = y ∧ l = l' := by simpa using e
      simp only [show ∀ τ, ov K τ i = s from fun τ => by simp [ov, hKi], G.prog, if_neg hT]
      exact deferS_aux f hf (k s) C q T K R Ok (w s) hC hK hO
    | none =>
      rw [expect_resample i, expect_resample i fun τ => expect _ _,
        ← expect_const (unif S) (_ * _), ← expect_add]
      refine expect_mono _ fun s => ?_
      have e1 : ∀ τ, ov K (Function.update τ i s) = ov (Function.update K i (some s)) τ := by
        intro τ; funext j
        by_cases h : j = i
        · subst h; simp [ov, hKi]
        · simp [ov, h]
      have e2 : ∀ τ, ov (Function.update K i (some s)) τ i = s := fun τ => by simp [ov]
      simp only [e1, e2]
      have nk : ∀ j, Function.update K i (some s) j = none → j ≠ i ∧ K j = none := fun j h => by
        have : j ≠ i := by rintro rfl; simp at h
        exact ⟨this, by rwa [Function.update_of_ne this] at h⟩
      refine deferS_aux f hf (k s) C q _ _ (fun τ => R (Function.update τ i s))
        (fun τ => Ok (Function.update τ i s)) (w s) hC ?_ ?_
      · intro j c e
        by_cases h : j = i
        · subst h
          obtain rfl : s = c := by simpa using e
          refine ⟨x, l, hi, ?_⟩
          unfold G.prog; split <;> simp [*]
        · rw [Function.update_of_ne h] at e
          obtain ⟨y, l', a, b⟩ := hK j c e
          refine ⟨y, l', a, ?_⟩
          unfold G.prog; split
          · next hn => rwa [Function.update_of_ne (by intro h; simp [h, hn] at b)]
          · exact b
      · intro τ o
        obtain ⟨⟨c1, c2⟩, r1, r2⟩ := hO _ o
        have hT : T (x s) = none := by
          by_contra h
          exact c2 i _ hKi h (by simp [hC i x l hi])
        simp only [G.prog, if_pos hT]
        refine ⟨⟨fun a b ha hb e => ?_, fun j y hj hy e => ?_⟩, fun j y l' hj e => ?_,
          fun y hy => ?_⟩
        · exact c1 a b (nk a ha).2 (nk b hb).2 (by simp [(nk a ha).1, (nk b hb).1, e])
        · by_cases h : y = x s
          · subst h
            rw [hC i x l hi] at e
            exact (nk j hj).1 (c1 j i (nk j hj).2 hKi
              (by simp [(nk j hj).1, (Option.some.inj e).symm]))
          · rw [Function.update_of_ne h] at hy
            exact c2 j y (nk j hj).2 hy (by simp [(nk j hj).1, e])
        · simpa [(nk j hj).1] using r1 j y l' (nk j hj).2 e
        · by_cases h : y = x s
          · subst h; simpa using r1 i x l hKi hi
          · rw [Function.update_of_ne h]
            refine r2 y fun j z l' hj e => ?_
            by_cases hj' : j = i
            · subst hj'
              rw [hi] at e; obtain ⟨rfl, rfl⟩ : x = z ∧ l = l' := by simpa using e
              simpa using h
            · simpa [hj'] using hy j z l' (by simp [hj', hj]) e
  | .set y d k, C, q, T, K, R, Ok, w, hC, hK, hO => by
    obtain ⟨r, w', hr⟩ : ∃ r : ℕ, WFS key k C r ∧
        (expect (unif (ι → S)) fun τ => if ∃ i, key y = some (τ i) then 1 else 0)
          + r * ((Fintype.card ι : ℝ≥0∞) / Fintype.card S)
        ≤ q * ((Fintype.card ι : ℝ≥0∞) / Fintype.card S) := by
      rcases w with ⟨h, w⟩ | ⟨r, rfl, w⟩
      · exact ⟨q, w, by simp [h, expect_zero]⟩
      · refine ⟨r, w, ?_⟩
        rw [Nat.cast_succ, add_mul, one_mul, add_comm]
        gcongr
        cases h : key y with
        | none => simp [expect_zero]
        | some c => simpa [eq_comm] using pr_hitS (ι := ι) c
    have off : ∀ (U : Ans) {z}, z ≠ y → G.prog U y d z = U z := fun U z h => by
      unfold G.prog; split <;> simp [h]
    have keep : ∀ (U : Ans) {z}, U z ≠ none → G.prog U y d z ≠ none := fun U z h => by
      unfold G.prog; split
      · next e => rwa [Function.update_of_ne (by rintro rfl; exact h e)]
      · exact h
    simp only [G.lreal, G.ideal]
    obtain ⟨Ok', hOk⟩ : ∃ Ok' : (ι → S) → Prop,
        ∀ τ, Ok' τ ↔ Ok τ ∧ ¬ ∃ i, key y = some (τ i) := ⟨_, fun _ => Iff.rfl⟩
    have : ∀ τ, (if Ok τ then (expect (k.lreal (ov K τ) (G.prog (R τ) y d)) fun z => f z.1) else 0)
        ≤ (if Ok' τ then
            (expect (k.lreal (ov K τ) (G.prog (R τ) y d)) fun z => f z.1) else 0)
          + if ∃ i, key y = some (τ i) then 1 else 0 := fun τ => by
      by_cases o : Ok τ
      · by_cases b : ∃ i, key y = some (τ i)
        · rw [if_pos o, if_pos b]; exact le_add_left (expect_le_one _ fun _ => hf _)
        · simp [o, b, hOk]
      · simp [o]
    refine (expect_mono _ this).trans ?_
    rw [expect_add]
    refine le_trans ?_ (add_le_add_right hr _)
    rw [add_comm (expect _ _) (_ * _), ← add_assoc]
    gcongr ?_ + _
    refine deferS_aux f hf k C r _ K (fun τ => G.prog (R τ) y d) Ok' w' hC (fun j c e => ?_)
      fun τ o => ?_
    · obtain ⟨x, l, a, b⟩ := hK j c e
      exact ⟨x, l, a, keep _ b⟩
    · obtain ⟨o, b⟩ := (hOk τ).1 o
      obtain ⟨⟨c1, c2⟩, r1, r2⟩ := hO _ o
      refine ⟨⟨c1, fun j z hj hz e => ?_⟩, fun j x l hj e => ?_, fun z hz => ?_⟩
      · by_cases h : z = y
        · exact b ⟨j, h ▸ e⟩
        · rw [off _ h] at hz; exact c2 j z hj hz e
      · exact (off _ fun h : x (τ j) = y => b ⟨j, h ▸ hC j x l e _⟩).trans (r1 j x l hj e)
      · by_cases h : z = y
        · subst h; simp only [G.prog, r2 z hz]; split <;> simp [r2 z hz]
        · exact (off _ h).trans ((r2 z hz).trans (off _ h).symm)
  | .ask y k, C, q, T, K, R, Ok, w, hC, hK, hO => by
    have same : ∀ τ, Ok τ → (∀ i, K i = none → key y ≠ some (τ i)) → R τ y = T y :=
      fun τ o h => (hO τ o).2.2 y fun i x l hi e e' => h i hi (e' ▸ hC i x l e _)
    simp only [G.lreal, G.ideal, expect_bind]
    cases hT : T y with
    | some d =>
      have w' : WFS key (k d) C q := by
        rcases w with ⟨-, w⟩ | ⟨r, rfl, w⟩
        exacts [w d, (w d).mono (by omega)]
      refine le_trans (expect_mono _ fun τ => ?_)
        ((deferS_aux f hf (k d) C q T K R Ok w' hC hK hO).trans_eq ?_)
      · split
        · next o =>
          simp only [askL, same τ o fun i hi => (hO τ o).1.2 i y hi (by simp [hT]), hT,
            expect_pure, le_refl]
        · rfl
      · simp only [askL, hT, expect_pure]
    | none =>
      obtain ⟨r, w', hr⟩ : ∃ r : ℕ, (∀ d, WFS key (k d) C r) ∧
          (expect (unif (ι → S)) fun τ => if ∃ i, key y = some (τ i) then 1 else 0)
            + r * ((Fintype.card ι : ℝ≥0∞) / Fintype.card S)
          ≤ q * ((Fintype.card ι : ℝ≥0∞) / Fintype.card S) := by
        rcases w with ⟨h, w⟩ | ⟨r, rfl, w⟩
        · exact ⟨q, w, by simp [h, expect_zero]⟩
        · refine ⟨r, w, ?_⟩
          rw [Nat.cast_succ, add_mul, one_mul, add_comm]
          gcongr
          cases h : key y with
          | none => simp [expect_zero]
          | some c => simpa [eq_comm] using pr_hitS (ι := ι) c
      obtain ⟨Ok', hOk⟩ : ∃ Ok' : (ι → S) → Prop,
          ∀ τ, Ok' τ ↔ Ok τ ∧ ¬ ∃ i, key y = some (τ i) := ⟨_, fun _ => Iff.rfl⟩
      have : ∀ τ, (if Ok τ then expect (askL (R τ) y) fun z =>
          (expect ((k z.1).lreal (ov K τ) z.2) fun z => f z.1) else 0)
          ≤ (expect (unif Digest) fun d => if Ok' τ then (expect ((k d).lreal (ov K τ)
            (Function.update (R τ) y (some d))) fun z => f z.1) else 0)
            + if ∃ i, key y = some (τ i) then 1 else 0 := fun τ => by
        by_cases o : Ok τ
        · by_cases b : ∃ i, key y = some (τ i)
          · rw [if_pos o, if_pos b]
            exact le_add_left (expect_le_one _ fun _ => expect_le_one _ fun _ => hf _)
          · have o' : Ok' τ := (hOk τ).2 ⟨o, b⟩
            simp only [if_pos o, if_pos o', askL, same τ o fun i _ e => b ⟨i, e⟩, hT, expect_map]
            exact le_self_add
        · simp [o]
      refine (expect_mono _ this).trans ?_
      rw [expect_add]
      refine le_trans ?_ (add_le_add_right hr _)
      rw [add_comm (expect _ _) (_ * _), ← add_assoc]
      gcongr ?_ + _
      simp only [askL, hT, expect_map]
      rw [expect_comm, expect_comm (unif (ι → S)), ← expect_const (unif Digest) (_ * _),
        ← expect_add]
      refine expect_mono _ fun d => deferS_aux f hf (k d) C r _ K _ Ok' (w' d) hC ?_ ?_
      · intro j c e
        obtain ⟨x, l, a, b⟩ := hK j c e
        exact ⟨x, l, a, by rwa [Function.update_of_ne (by intro h; simp [h, hT] at b)]⟩
      · intro τ o
        obtain ⟨o, b⟩ := (hOk τ).1 o
        obtain ⟨⟨c1, c2⟩, r1, r2⟩ := hO _ o
        refine ⟨⟨c1, fun j z hj hz e => ?_⟩, fun j x l hj e => ?_, fun z hz => ?_⟩
        · by_cases h : z = y
          · exact b ⟨j, h ▸ e⟩
          · rw [Function.update_of_ne h] at hz; exact c2 j z hj hz e
        · rw [Function.update_of_ne fun h : x (τ j) = y => b ⟨j, h ▸ hC j x l e _⟩]; exact r1 j x l hj e
        · by_cases h : z = y
          · subst h; simp
          · simp only [Function.update_of_ne h]; exact r2 z hz

theorem pr_uncleanS {T : Ans} {n : ℕ} (hT : Small key T n) :
    (expect (unif (ι → S)) fun τ => if CleanS key T (fun _ => none) τ then 0 else 1)
      ≤ (n + Fintype.card ι) * ((Fintype.card ι : ℝ≥0∞) / Fintype.card S) := by
  obtain ⟨s, hs, hT⟩ := hT
  have : ∀ τ : ι → S, (if CleanS key T (fun _ => none) τ then 0 else 1 : ℝ≥0∞)
      ≤ (∑ c ∈ s, if ∃ i, τ i = c then 1 else 0)
        + ∑ i, if ∃ j, j ≠ i ∧ τ j = τ i then 1 else 0 := fun τ => by
    split
    · simp
    · next h =>
      rw [CleanS, not_and_or] at h
      rcases h with h | h <;> push Not at h
      · obtain ⟨i, j, -, -, e, hn⟩ := h
        refine le_add_left (le_trans ?_ (Finset.single_le_sum (f := fun i =>
          if ∃ j, j ≠ i ∧ τ j = τ i then (1 : ℝ≥0∞) else 0) (by simp) (Finset.mem_univ j)))
        simp only [if_pos (show ∃ a, a ≠ j ∧ τ a = τ j from ⟨i, hn, e⟩), le_refl]
      · obtain ⟨i, y, -, hy, e⟩ := h
        refine le_add_right (le_trans ?_ (Finset.single_le_sum (f := fun c =>
          if ∃ i, τ i = c then (1 : ℝ≥0∞) else 0) (by simp) (hT y _ hy e)))
        simp only [if_pos (show ∃ a, τ a = τ i from ⟨i, rfl⟩), le_refl]
  refine (expect_mono _ this).trans ?_
  rw [expect_add, expect_finset_sum, expect_finset_sum, add_mul]
  gcongr
  · refine (Finset.sum_le_card_nsmul _ _ _ fun c _ => pr_hitS c).trans ?_
    rw [nsmul_eq_mul]; gcongr
  · refine (Finset.sum_le_card_nsmul _ _ ((Fintype.card ι : ℝ≥0∞) / Fintype.card S)
      fun i _ => ?_).trans (by simp)
    rw [expect_resample i]
    refine expect_le_of_forall_le _ fun c _ => le_trans (expect_mono _ fun τ => ?_) (pr_hitS c)
    split
    · next h =>
      obtain ⟨j, hj, e⟩ := h
      rw [if_pos ⟨j, by simpa [hj] using e⟩]
    · simp

/-- Real hashing against labels, over uniform salts. -/
theorem deferS {g : G ι S α} {q n : ℕ} {T : Ans} (w : WFS key g (fun _ => none) q)
    (hT : Small key T n) (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1) :
    (expect (unif (ι → S)) fun σ => expect (g.lreal σ T) fun z => f z.1)
      ≤ (expect (unif (ι → S)) fun σ => expect (g.ideal σ T) fun z => f z.1)
        + (n + q + Fintype.card ι) * ((Fintype.card ι : ℝ≥0∞) / Fintype.card S) := by
  have h := deferS_aux f hf g _ q T (fun _ => none) (fun _ => T) (CleanS key T fun _ => none) w
    (by simp) (by simp) fun τ o => ⟨o, by simp, fun _ _ => rfl⟩
  have e : ∀ τ : ι → S, ov (fun _ => none) τ = τ := fun _ => rfl
  simp only [e] at h
  have : ∀ τ : ι → S, (expect (g.lreal τ T) fun z => f z.1)
      ≤ (if CleanS key T (fun _ => none) τ then (expect (g.lreal τ T) fun z => f z.1) else 0)
        + if CleanS key T (fun _ => none) τ then 0 else 1 := fun τ => by
    split
    · simp
    · simpa using expect_le_one _ fun _ => hf _
  refine (expect_mono _ this).trans ?_
  rw [expect_add]
  refine (add_le_add h (pr_uncleanS hT)).trans_eq ?_
  ring

end HashCore.ZK
