-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CompleteStart.lean. -/
import KL.CompleteRun
import KL.Start
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
open RulesKit
variable {p : ℕ} [Big p] {S : System p} {H : Plans} {data ω σ : Leaves (ZMod p)} {rand : ℕ → List ℕ → List ℕ → ZMod p} {b : Bool}
  {x τ τ' ans : List ℕ → ZMod p} {w : S.Weights}

theorem cp_play_result {cfg : Config} {G : Ground p} {α : Type} {result : Leaves (ZMod p) → Coins (ZMod p) → α} (keeps keeps') {as ms z ρ} (tosses given moves sent) :
    ((prover cfg G ω rand result keeps as ms z σ ρ).play tosses given moves sent).result = ((prover cfg G ω rand result keeps' as ms z σ ρ).play tosses given moves sent).result := by
  induction as generalizing ms z σ ρ moves sent with
  | nil => rfl
  | cons a as ih =>
    cases a
    case next =>
      rcases ms with _ | ⟨m, ms⟩
      · exact ih _ _
      · cases m <;> exact ih _ _
    all_goals exact ih _ _
theorem cp_stacked_one {len : ℕ} {b : Block} (h : 0 < b.cnt) : stacked len σ [b] = joined b.T len b.cnt (σ b.τ) (σ b.load) := funext fun l => by
  rw [stacked]; split
  · rfl
  · refine (if_neg fun hl => ?_).symm
    obtain ⟨i, -, j, hj, rfl⟩ := In.two hl
    simp at *; omega
theorem cp_clip_zero (shape : List ℕ) : clip shape (0 : List ℕ → ZMod p) = 0 := funext fun _ => ite_self _
theorem System.cp_sizes (yes : S.accepts) (b : Bool := true) : (S.codeAt b).exact ∧ S.tail < S.code.len ∧ (S.codeAt b).n - 1 + 1 = (S.codeAt b).n ∧ S.code.len - 1 + 1 = S.code.len ∧ S.rows - 1 + 1 = S.rows := by
  obtain ⟨hj, ht, h0, -⟩ := of_decide_eq_true yes
  have he := (CodesKit.johnson_iff.1 (hj b)).1
  have := CodesKit.exact_iff.1 he
  exact ⟨he, ht, by omega, by omega, by omega⟩
theorem System.cp_seen_zero {i} (hi : i ∉ (S.start b).shown) : S.seen b data x ans i = 0 := by
  simp only [Programs.start, List.mem_append, List.mem_cons, not_or] at hi
  simp only [System.seen, hi, if_false]
  refine (S.beyond_eq ..).trans (if_neg ?_); rintro ⟨rfl, m⟩
  rcases S.lent_cases b with ⟨n, -⟩ | ⟨_, rfl, -, -, e⟩; exacts [by simp [n] at m, hi.1.2 (by rw [e]; exact .head _)]
theorem System.cp_visible_start (see : Sees (S.start b).shown σ (S.seen b data x ans)) : visible (S.start b) σ = S.seen b data x ans := funext fun i => by
  unfold visible; split
  exacts [(see i ‹_›).symm, (System.cp_seen_zero ‹_›).symm]
theorem System.cp_shown_start (yes : S.accepts) {i} (hi : i ∈ (S.start b).shown) : i ∈ (S.start b).ids ∧ (i = 0 ∨ i = 2 ∨ i = 3 ∨ 8 ≤ i) := by
  refine ⟨((Programs.tidy yes b).shown i hi).1, ?_⟩
  rcases List.mem_append.1 hi with e | e
  · rcases List.mem_append.1 e with e | e; swap; · have := (Programs.lent_big e).1; omega
    simp only [List.mem_cons, List.not_mem_nil] at e; tauto
  · simp [((Programs.apart yes b).1 i e).1]

/-- The invariant at the start of a plan. -/
theorem System.cp_start_core (yes : S.accepts) (plans : H.accepts S.toPrograms) (second : Bool)
    (see : Sees (S.start b).shown σ (S.seen b data x (answersF S.code S.rows x (S.rowsOf τ w.1)))) (hx : clip [1] x = x)
    (h1 : σ given = S.wordOf τ w.1 b) (h4 : σ givenVal = S.rowsOf τ w.1) (h5 : σ wts = w.1) (h6 : clip [(S.codeAt true).n - 1, S.rows - 1] (σ copy) = σ copy) (h7 : σ mask = 0)
    (tape : ∀ slot shape, clip shape (rand slot shape) = rand slot shape)
    (once : b = false → σ tail₀ = τ ∧ σ tail₀ = rand 0 [S.tail - 1, S.rows - 1] ∧ σ tail₁ = rand 1 [S.tail - 1, S.rows - 1] ∧ σ copyVal = S.rowsOf (σ tail₁) w.1) :
    CpCore S.toGround (S.cfg b) data ω σ rand 0 H.slots H.size (Plans.start S.toPrograms b second) ∧
    (∀ fin owed plan, CpTruth S.toGround (S.cfg b) ω σ 0 (Plans.start S.toPrograms b second) fin owed plan) ∧
    CpWords σ (S.start b) [(given, ⟨(S.codeAt b).n, 16 * S.rows⟩, column S.rows (S.wordOf τ w.1 b))] := by
  obtain ⟨he, ht, en, el, er⟩ := System.cp_sizes yes b
  obtain ⟨p1, p2, p3, -⟩ := of_decide_eq_true plans
  have low {i} (hi : i < 7) : (Plans.start S.toPrograms b second).cpClean (S.cfg b) i := (Programs.low yes b hi).imp_left (List.mem_append_left _)
  have lent {i} (hi : i ∈ (S.lent b).map (·.1)) : (Plans.start S.toPrograms b second).cpClean (S.cfg b) i :=
    ((Programs.tidy yes b).shown i (List.mem_append_left _ (List.mem_append_right _ hi))).imp_left (List.mem_append_left _)
  have ok (t : ℕ) : (How.rows S.code.len [⟨S.rows, S.tail, t, wts⟩]).ok 0 H.slots H.size := by simp [How.ok]; omega
  have mine {i} (hi : i ∈ [tail₀, tail₁, copyVal]) : (Plans.start S.toPrograms false second).cpClean (S.cfg false) i := ⟨List.mem_append_right _ hi, List.not_mem_nil⟩
  have sure : Sure S.toGround (S.cfg b) (S.start b) data σ 0 := by
    refine System.start_sure yes see ?_ (by rw [h5, h4, S.payload_rows ht, w.2.1]) hx (clip_clip _ _) ?_ (by rw [h7, cp_clip_zero])
    · rw [h1, h4]
      refine (clip_clip _ _).symm.trans ((clip_congr fun l hl => ?_).trans (clip_clip _ _))
      obtain ⟨c, hc, r, hr, rfl⟩ := hl.two
      exact (value_encoded S.toGround he (show c < S.code.len by omega) (by omega) _ _).symm
    · exact ⟨h1 ▸ clip_encoded .., h6⟩
  refine (fun (A B : Prop) (a : A) (f : A → B) => And.intro a (f a)) _ _ ⟨sure.firm, ?_, ?_, ?_, tape, nofun⟩ fun c => ⟨fun _ _ _ σ' _ n _ => ⟨⟨?_, ?_⟩, fun _ => ⟨nofun, nofun⟩⟩, ?_⟩
  · cases b
    · obtain ⟨-, e0, e1, e2⟩ := once rfl
      have fit : volume [S.tail - 1, S.rows - 1] ≤ H.size := by simpa [er, Nat.sub_add_cancel p1] using p3
      refine List.forall_mem_cons.2 ⟨⟨mine (by simp), nofun, decide_eq_true ⟨by omega, fit⟩, e0⟩, List.forall_mem_cons.2 ⟨⟨mine (by simp), nofun, decide_eq_true ⟨by omega, fit⟩, e1⟩,
        List.forall_mem_singleton.2 ⟨mine (by simp), List.forall_mem_cons.2 ⟨mine (by simp), List.forall_mem_singleton.2 (low (i := wts) (by decide))⟩, ok _, ?_⟩⟩⟩
      rw [How.val, cp_stacked_one (by simp; omega), h5]; exact e2
    · exact List.forall_mem_nil _
  · cases b; swap; · exact List.forall_mem_nil _
    have k ρ := System.granted_plain (ρ := ρ) yes fun i m => (see i (List.mem_append_left _ (List.mem_append_right _ m))).symm
    have old f m : CpFact S.toGround (S.cfg false) σ (Plans.start S.toPrograms false second) f := ⟨fun ρ => (k ρ).2 f m, (Programs.granted_ids f m).2, fun i n => lent ((Programs.granted_ids f m).1 n)⟩
    rcases S.lent_cases false with ⟨n, -⟩ | ⟨_, -, n, -, e⟩ <;> simp only [Plans.start, Programs.told, n, Option.elim]; · nofun
    exact List.forall_mem_cons.2 ⟨⟨fun ρ => nil_says ((k ρ).1 (by rw [n]; rfl)), rfl, List.forall_mem_singleton.2 (lent (by rw [e]; simp))⟩, old⟩
  · refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨fun i hi => low (by revert i; decide), fun _ => lent⟩, fun i hi => ?_⟩),
      List.forall_mem_map.2 fun i hi => low (i := i) (by revert i; decide)⟩, ?_⟩
    · exact (sure.base i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))).imp_left (List.mem_append_left _)
    · cases b
      · exact fun q hq => mine (List.mem_map_of_mem (f := (·.1)) hq)
      · exact List.forall_mem_nil _
  · have near {i} (hi : i < 7) := n i (low hi)
    refine List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨(sure.congr (fun i a b => n i ⟨List.mem_append_left _ a, b⟩) (.refl _ _)).holds.1 _ (.head _),
      List.forall_mem_cons.2 ⟨cp_evaluated_holds (by simp) ?_, List.forall_mem_singleton.2 (answered_holds ((of_decide_eq_true yes).2.2.2.2.1.2.trans_lt ht) ?_)⟩⟩, ?_⟩
    · rw [near (by decide), near (by decide), near (by decide), h1, h4, sure.based.1, en, el, er]; rfl
    · rw [near (by decide), near (by decide), near (by decide), h4, ← see givenAns (by simp [Programs.start]), ← see givenZ (by simp [Programs.start])]; rfl
    · cases b
      · refine List.forall_mem_append.2 ⟨How.cp_claims_hold (ω := ω) (rand := rand) (ok _) ?_,
          How.cp_claims_hold (ok _) ((c.near n).made (copyVal, _) (by simp [Plans.start])).2.2.2⟩
        rw [How.val, cp_stacked_one (by simp; omega), near (by decide), n _ (mine (by simp)), near (i := wts) (by decide), h4, h5, (once rfl).1]; rfl
      · exact List.forall_mem_nil _
  · refine List.forall_mem_singleton.2 ?_
    rw [Debt.Holds, n _ (low (by decide)), h5]; exact w.2.2
  · refine List.forall_mem_singleton.2 fun n r e => ?_
    have := lookup_of_mem sure.apart e
    obtain ⟨rfl, rfl⟩ : (S.codeAt b).n - 1 = n ∧ S.rows - 1 = r := by simpa using (Option.some.inj this : [_, _] = [n, r])
    exact ⟨_, by rw [en, er]; rfl, h1.trans (clip_encoded ..).symm, .inl rfl⟩
end KL
