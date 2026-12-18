-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Opening: its second and third step. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import Direct.Stack
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable
open KL hiding State
open Finset Direct
variable [Setting]
local notation "c" => cardCount
local notation "pt" => Setting.ground.pt
local notation "folds" => Setting.parameters.folds
namespace Opening.V
variable (x : Opening.V) (μ : Meanings) (f : ℕ)
/-- What the tests compare, for fold f. -/
def atPosition (i : ℕ) : F := evalF (x.folded.at μ 1 [·, f]) x.oracle.code.decoded.len (pt i) - foldOf x.blocks f (x.oracle.rowsWord [i, ·])
def atPoint (z : ℕ) : F := pastF (x.folded.at μ 1 [·, f]) x.oracle.code.padStart x.oracle.code.decoded.len (x.oracle.points [z]) -
  foldOf x.blocks f (x.oracle.answers [z, ·])
def atValues : F := ∑ card ∈ range c, x.onCard card * x.b (fun i => x.folded.at μ 1 [x.oracle.code.randomness + c * i + card, f]) -
  foldOf x.blocks f fun row => ∑ card ∈ range c, x.onCard card * x.values.at μ 1 [card, row]
def atRest (a : SecretV) (z : ℕ) : F :=
  evalF (x.folded.at μ 1 [·, 0]) x.oracle.code.padStart (x.oracle.points [z]) - foldOf x.blocks 0 (a.at μ 1 [z, ·])
def Passed (place : ℕ → ℕ) : Prop := (∀ f < folds, x.atValues μ f = 0 ∧ (∀ q < x.oracle.code.t, x.atPosition μ f (place q) = 0) ∧
  ∀ z < x.oracle.code.points, x.atPoint μ f z = 0) ∧ ∀ a ∈ x.rest, ∀ z < x.oracle.code.points, x.atRest μ a z = 0
theorem foldOf_blocks (y) : foldOf x.blocks f y = ∑ row ∈ range x.oracle.rows, x.mix (x.oracle.rows * f + row) * y row := by simp [foldOf, blocks]
end Opening.V
namespace Direct
variable {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet} {x : Opening.V}
theorem share_lt {n i card : ℕ} (h : c ∣ n) (hi : i < n / c) (hc : card < c) : c * i + card < n := by
  have := Nat.mul_div_cancel' h; nlinarith

section
variable [Judge] [Decoding] (fine : s.Fine) (linear : x.folded.Linear)
include fine linear
omit fine in
theorem wp_testOpening {k k' rho : CoinV} {δ} (h : x.Fine)
    (test : wp (Oracle.test.V x.oracle x.columns.get! x.blocks x.folded k k' rho) s fun _ s' => Gains s s' δ) :
    wp (Opening.test.V x k k' rho) s fun _ s' => Gains s s' fun μ => δ μ + ∑ f ∈ range folds, rho f * x.atValues μ f := by
  have values : x.values.Linear := let ⟨_, e⟩ := h.values.1; Lin.pi fun l => by simp only [e]; exact Lin.id.at _
  obtain ⟨g, hg⟩ := h.b
  refine wp_bind (wp_pure (wp_then test fun _ s₁ g₁ => wp_bind (wp_define fun b _ hb => ?_)))
  refine wp_then (wp_claim g₁.fine (by linear)) fun _ s₂ g₂ => wp_mono (wp_claim g₂.1.fine (by linear)) fun _ s₃ g₃ => ?_
  refine ((g₁.trans g₂.1).trans g₃.1).congr fun μ => ?_
  simp only [Pi.add_apply, add_assoc, ← sum_neg_distrib, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun f _ => ?_)
  have e : ∑ e ∈ range (x.oracle.code.randomness + x.oracle.code.length), rho f * b [e] * x.folded.at μ 1 [e, f] =
      rho f * ∑ card ∈ range c, x.onCard card * x.b fun i => x.folded.at μ 1 [x.oracle.code.randomness + c * i + card, f] := by
    rw [sum_congr rfl fun e m => by rw [hb [e] (by simpa using m)]]
    simp only [onFirst_cons, onNone_nil, hg, mul_sum, sum_mul]
    rw [sum_comm]; refine sum_congr rfl fun card hc => ?_
    rw [sum_comm]; refine sum_congr rfl fun i hi => ?_
    have := share_lt h.oracle.2.1 (mem_range.1 hi) (mem_range.1 hc)
    rw [sum_eq_single_of_mem (x.oracle.code.randomness + c * i + card) (mem_range.2 (by omega)) fun _ _ n => by simp [n]]
    simp only [if_true]; ring
  rw [e, Opening.V.atValues, Opening.V.foldOf_blocks]
  simp only [mul_sum, sum_neg_distrib, mul_sub, mul_assoc]
  ring
theorem wp_testRest {a : SecretV} {rho k : CoinV} (h : a.Linear) : wp (Opening.testRest.V x a rho k) s fun _ s' =>
    Gains s s' fun μ => ∑ z ∈ range x.oracle.code.points, k z * (rho.val 0 * x.atRest μ a z) := by
  refine wp_bind (wp_define fun b _ hb => ?_)
  refine wp_then (wp_claim fine (by linear)) fun _ s₂ g₂ => wp_mono (wp_claim g₂.1.fine (by linear)) fun _ s₃ g₃ => ?_
  refine (g₂.1.trans g₃.1).congr fun μ => ?_
  rw [Pi.add_apply, sum_congr rfl fun e m => by rw [hb [e] (by simpa using m)]]
  simp only [onFirst_cons, onNone_nil, mul_sum, sum_mul, Opening.V.atRest, Opening.V.foldOf_blocks, evalF, mul_sub, sum_sub_distrib]
  rw [sum_comm, sub_eq_add_neg]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [mul_zero, zero_add]; ring)
end

theorem wp_finish {place} (r : F) (fine : s.Fine) (h : x.Fine) (linear : x.folded.Linear) (opened : x.oracle.Opened x.columns.get! place) :
    wp (Opening.finish.V x) s fun _ s' => (∃ δ, Gains s s' δ) ∧ (s'.worth μ + r = 0 → s.worth μ + r = 0 ∧ x.Passed μ place) := by
  refine wp_bind (wp_batch (J := Fin folds) (x.atValues μ ·) (fun f q => x.atPosition μ f (place q)) fun k _ _ _ l₁ => ?_)
  refine wp_bind (wp_batch (J := Fin folds) (fun f => x.atValues μ f + ∑ q ∈ range x.oracle.code.t, k q * x.atPosition μ f (place q))
    (x.atPoint μ ·) fun k' _ _ _ l₂ => wp_bind (wp_pure ?_))
  refine wp_bind (wp_coins (Batched folds (fun _ : Unit => s.worth μ + r) fun _ f => x.atValues μ f +
    ∑ q ∈ range x.oracle.code.t, k q * x.atPosition μ f (place q) + ∑ z ∈ range x.oracle.code.points, k' z * x.atPoint μ f z)
    (luck_linear _ _) fun y _ _ l₃ => ?_)
  refine wp_then (wp_testOpening linear h (wp_test (by exact fine) h.oracle.1 opened linear (by simp [Opening.V.blocks]))) fun _ s₁ g₁ => ?_
  have back (e : s₁.worth μ + r = 0) : s.worth μ + r = 0 ∧ ∀ f < folds, x.atValues μ f = 0 ∧
      (∀ q < x.oracle.code.t, x.atPosition μ f (place q) = 0) ∧ ∀ z < x.oracle.code.points, x.atPoint μ f z = 0 := by
    have a := l₃ (fun _ => by
      rw [← e, g₁.worth]; simp only [State.worth_at, mul_add, sum_add_distrib, Opening.V.atPosition, Opening.V.atPoint]; ring) ()
    have b := l₂ fun f => a.2 f f.2
    exact ⟨a.1, fun f m => ⟨(l₁ (b · |>.1) ⟨f, m⟩).1, (l₁ (b · |>.1) ⟨f, m⟩).2, (b ⟨f, m⟩).2⟩⟩
  have rest := h.values.2.2.1
  unfold Opening.V.Passed
  generalize x.rest = u at rest ⊢
  cases u with
  | none => exact wp_bind (wp_pure (wp_pure ⟨⟨_, g₁.at.at.at⟩, fun e => ⟨(back e).1, (back e).2, nofun⟩⟩))
  | some a =>
    rw [Option.toList_some, List.forIn_cons]
    refine wp_bind (wp_bind (wp_bind (wp_batch (fun _ : Unit => s₁.worth μ + r) (fun _ z => coinOf prime (y 0) * x.atRest μ a z) fun k'' _ _ _ l₄ => ?_)))
    refine wp_then (wp_testRest (by exact g₁.fine) linear (rest a rfl).1) fun _ s₂ g₂ => wp_pure (wp_pure (wp_pure ⟨⟨_, g₁.at.at.at.trans g₂.at⟩, fun e => ?_⟩))
    have b := l₄ (fun _ => by rw [← e, g₂.worth]; simp only [State.worth_at, Function.comp]; ring) ()
    refine ⟨(back b.1).1, (back b.1).2, ?_⟩
    rintro _ ⟨⟩ z m; exact (mul_eq_zero.1 (b.2 z m)).resolve_left (coinOf_ne _).1

/-- What passed the tests and is near the code gives the rows' values. -/
theorem valued_of {place} (two : folds ∈ [1, 2]) (h : x.Fine) (mixed : x.Mixed μ) (passed : x.Passed μ place)
    (near : x.oracle.Near x.blocks folds (x.folded.at μ)) : x.Valued μ := by
  have w := (mixed.unfolds trivial _ near fun z hz f hf => ⟨sub_eq_zero.1 ((passed.1 f hf).2.2 z hz), fun a m => ?_⟩).2
  · refine mixed.batched trivial fun f hf => ?_
    obtain ⟨g, hg⟩ := h.b
    rw [← (passed.1 f hf).1]
    simp only [Opening.V.atValues, Opening.V.foldOf_blocks, Opening.V.gap, Opening.V.rowValue, mul_sub, sum_sub_distrib, hg, mul_sum]
    congr 1
    rw [sum_comm]; refine sum_congr rfl fun card hc => ?_
    rw [sum_comm]; refine sum_congr rfl fun i hi => ?_
    have := share_lt h.oracle.2.1 (mem_range.1 hi) (mem_range.1 hc)
    have := h.oracle.1.code.2.1
    rw [w f hf _ (show _ < x.oracle.code.randomness + x.oracle.code.length by omega) (by omega), Opening.V.foldOf_blocks, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [Oracle.V.share]; ring
  · obtain ⟨b, m', rfl⟩ := Option.mem_map.1 m
    have : folds ≠ 2 := fun e => by simpa [Option.mem_def.1 m'] using h.values.2.2.2.2 e
    obtain rfl : f = 0 := by simp at two; omega
    exact sub_eq_zero.1 (passed.2 b m' z hz)

def WellMixed (μ : Meanings) (x : Opening.V) (raw : ℕ → ℕ) : Prop := let y := { x with mix := { size := folds * x.oracle.rows, raw } }
  x.oracle.Unfolds y.blocks folds (x.rest.map (·.at μ)) ∧ ((∀ f < folds, foldOf y.blocks f (x.gap μ) = 0) → x.Valued μ)
theorem luck_fold (two : folds ∈ [1, 2]) (h : x.Fine) (few : folds * x.oracle.rows ≤ 2 ^ 60) :
    Pr [folds * x.oracle.rows] (fun raw => ¬ WellMixed μ x (raw 0)) ≤ up (x.oracle.code.mixRisk x.oracle.rows + degreeRisk 1) := by
  have le : x.oracle.rows ≤ folds * x.oracle.rows := Nat.le_mul_of_pos_left _ (by simp at two; omega)
  refine luck_both ?_ ((Pr_mono fun raw => mt fun l all row m => ?_).trans
    (luck_linear (fun _ : Unit => 0) (fun _ i => if i < x.oracle.rows then x.gap μ i else 0) few))
  · have points := h.oracle.2.2; have rest := h.values.2.2.2; have := h.oracle.1.code.2.2
    rcases (by simpa using two : folds = 1 ∨ folds = 2) with e | e <;> simp only [e, one_mul] at few points rest ⊢
    · obtain ⟨a, u⟩ := Option.ne_none_iff_exists'.1 fun n : x.rest = none => by simp [n] at rest
      rw [u]; exact luck_lap h.oracle.1 (points.2 trivial) _ few
    · rw [Option.isNone_iff_eq_none.1 (rest.2 trivial)]
      exact luck_mix (blocks := []) h.oracle.1 (by simp at points; omega) (fun n => absurd rfl n) (by simp) few
  · have := (l (fun _ => ?_) ()).2 row (m.trans_le le)
    · rwa [if_pos m] at this
    have := all 0 (by simp at two; omega)
    rw [Opening.V.foldOf_blocks] at this
    rw [zero_add, ← sum_subset (range_mono le) fun i _ n => by simp [mem_range.not.1 n]]
    exact (sum_congr rfl fun i m => by simp [mem_range.1 m]).trans this

/-- A step that keeps meanings, takes nothing and leaves nothing. -/
def Onward (μ : Meanings) (r : F) (o : Oracles.V) (s : State) (G : Prop) (p : Oracles.V × State) : Prop :=
  o.Later μ s μ p.1 p.2 ∧ p.1.Fine μ p.2 ∧ p.1.ending = o.ending ∧ (p.1.Holds μ p.2 r → o.Holds μ s r ∧ G)
variable {r : F} {G : Prop} {p : Oracles.V × State}
theorem Onward.start (h : o.Fine μ s) (g : G) : Onward μ r o s G (o, s) := ⟨later_refl, h, rfl, fun a => ⟨a, g⟩⟩
theorem Onward.refl (h : o.Fine μ s) : Onward μ r o s True (o, s) := .start h trivial
theorem Onward.trans {G' G'' q} (h : Onward μ r o s G p) (g : Onward μ r p.1 p.2 G' q) (imp : G → G' → G'') : Onward μ r o s G'' q :=
  ⟨later_trans h.1 g.1, g.2.1, g.2.2.1.trans h.2.2.1, fun a => ⟨(h.2.2.2 (g.2.2.2 a).1).1, imp (h.2.2.2 (g.2.2.2 a).1).2 (g.2.2.2 a).2⟩⟩
theorem Onward.step {β} {m : StateT Oracles.V V β} {facts : β → Oracles.V → State → Prop} (h : Onward μ r o s G p)
    (g : Spec m μ p.1 p.2 0 0 fun b μ' o' s' => μ' = μ ∧ facts b o' s')
    (ending : ∀ b o' s', facts b o' s' → o'.ending = p.1.ending) : wp m p fun b q => Onward μ r o s G q ∧ facts b q.1 q.2 :=
  wp_mono (g r h.2.1) fun _ _ ⟨_, a, b, ⟨rfl, d⟩, e⟩ =>
    ⟨h.trans ⟨a, b, ending _ _ _ d, fun u => by simpa using e (by simpa using u)⟩ fun u (_ : True) => u, d⟩
theorem Onward.gains {s' δ} (fine : o.Fine μ s) (g : Gains s s' δ) (back : s'.worth μ + (o.worth μ + r) = 0 → s.worth μ + (o.worth μ + r) = 0 ∧ G) :
    Onward μ r o s G (o, s') := ⟨(fine_gains fine g).2, (fine_gains fine g).1, rfl, fun a =>
  have b := back (add_assoc _ _ r ▸ a.1); ⟨⟨add_assoc _ _ r ▸ b.1, a.2.1, a.2.2, fun z m u => a.2.3 z m (g.keeps _ u)⟩, b.2⟩⟩
/-- New lists of openings. -/
theorem Onward.lists {valued folded} (fine : { o with valued, folded }.Fine μ s)
    (owes : (∀ x ∈ valued ++ folded, x.Valued μ) → (∀ x ∈ o.valued ++ o.folded, x.Valued μ) ∧ G) :
    Onward μ r o s G ({ o with valued, folded }, s) := have l : o.Later μ s μ o s := later_refl
  ⟨{ l with }, fine, rfl, fun a => ⟨⟨a.1, (owes a.2.1).1, a.2.2, a.2.3⟩, (owes a.2.1).2⟩⟩
/-- Lists that were taken out and whose debts are paid or back. -/
theorem Onward.taken {valued folded} (h : Onward μ r { o with valued, folded } s G p)
    (owes : G → (∀ x ∈ valued ++ folded, x.Valued μ) → ∀ x ∈ o.valued ++ o.folded, x.Valued μ) : Onward μ r o s True p :=
  ⟨{ h.1 with }, h.2.1, h.2.2.1, fun a => let ⟨b, d⟩ := h.2.2.2 a; ⟨⟨b.1, owes d b.2.1, b.2.2, b.2.3⟩, trivial⟩⟩
theorem Onward.spec {β} {m : StateT Oracles.V V β} {facts : β → Oracles.V → State → Prop}
    (h : ∀ r, o.Fine μ s → wp m (o, s) fun b q => Onward μ r o s True q ∧ facts b q.1 q.2) :
    Spec m μ o s 0 0 fun b μ' o' s' => μ' = μ ∧ facts b o' s' :=
  fun r fine => wp_mono (h r fine) fun _ _ ⟨a, b⟩ => ⟨μ, a.1, a.2.1, ⟨rfl, b⟩, fun u => by simpa using a.2.2.2 (by simpa using u)⟩

theorem spec_addFolds : Spec (addFolds.V sheet) μ o s 0 0 fun _ μ' o' _ => μ' = μ ∧ o'.ending = o.ending := Onward.spec fun r fine => by
  refine wp_then ((Onward.refl (r := r) fine).step spec_layBits fun _ _ _ => id) fun _ ⟨o₁, s₁⟩ ⟨g₁, _⟩ => ?_
  have f₁ : o₁.Fine μ s₁ := g₁.2.1
  obtain ⟨a, b, d, e⟩ := f₁.openings
  refine wp_bind (wp_lift (wp_pure (wp_bind (wp_modifyGet (wp_then (wp_for
    (fun done => Onward μ r { o₁ with valued := [] } s₁ (∀ x ∈ done, x.Valued μ)) ?_ fun done x _ ⟨o₂, s₂⟩ split g₂ => ?_) fun _ p g₂ => ?_)))))
  · exact .start { f₁ with openings := ⟨fun x m => a x (by grind), fun x m => b x (by grind), fun x m => d x (by grind), e⟩ } (List.forall_mem_nil _)
  · have m : x ∈ o₁.valued := by simp [show o₁.valued = _ from split]
    have hx := a x (by simp [m])
    suffices ∀ u v, wp _ (o₂, s₂.at u v) _ from wp_ite (fun _ => wp_bind (wp_lift (wp_work this))) fun _ => this _ _
    refine fun u v => wp_bind (wp_lift (wp_coins _ (luck_fold (μ := μ) f₁.state.2.2 hx) fun y u v luck => ?_))
    have g₃ := g₂.trans (Onward.gains g₂.2.1 ((Gains.refl g₂.2.1.state.1).to_at u v) fun h => ⟨h, trivial⟩) fun h _ => h
    refine wp_then (g₃.step spec_add fun _ _ _ h => h.1.2.2.1) fun y₁ _ ⟨g₄, h₁⟩ => ?_
    refine wp_then (g₄.step spec_add fun _ _ _ h => h.1.2.2.1) fun y₂ ⟨o₅, s₅⟩ ⟨g₅, h₂⟩ =>
      wp_bind (wp_lift (wp_require fun _ => wp_bind (wp_lift (wp_ghost (wp_bind (wp_modifyGet (wp_pure ⟨rfl, ?_⟩)))))))
    have f₅ : o₅.Fine μ s₅ := g₅.2.1
    obtain ⟨a', b', d', e'⟩ := f₅.openings
    refine g₅.trans (Onward.lists (G := x.Valued μ) { f₅ with openings := ⟨?_, b', ?_, ?_⟩, opened := ?_ } ?_) (by simp +contextual [or_imp])
    · rw [← List.append_assoc]; exact List.forall_mem_append.2 ⟨a', List.forall_mem_singleton.2 { hx with }⟩
    · rw [← List.append_assoc]; exact List.forall_mem_append.2 ⟨d', List.forall_mem_singleton.2 (g₅.1.keeps _ (d x (by simp [m]))).1⟩
    · exact List.forall_mem_append.2 ⟨e', List.forall_mem_singleton.2 ⟨⟨foldedRows_linear h₁.2.1 h₂.2.1, h₁.2.2.1⟩, fun _ => luck.1, fun _ => luck.2⟩⟩
    · have := Option.isNone_iff_eq_none.1 (b x (by simp [m]))
      simpa only [List.filter_append, List.filter_singleton, this, Option.isSome_none, cond_false, List.append_nil] using f₅.opened
    · rw [← List.append_assoc, List.forall_mem_append, List.forall_mem_singleton]; exact id
  · have g₃ := g₁.trans (g₂.taken (o := o₁) fun u v => List.forall_mem_append.2 ⟨u, v⟩) fun h _ => h
    refine wp_bind (wp_get (wp_then (wp_for (fun _ => Onward μ r o s True) g₃ fun _ i _ q _ g => ?_) fun _ _ g => wp_pure ⟨g, g.2.2.1⟩))
    exact wp_then (g.step spec_foldStack fun _ _ _ => id) fun _ _ h => wp_pure ⟨rfl, h.1⟩

theorem opened_unique {z : Oracle.V} {y place place' q} (h : z.Opened y place) (g : z.Opened y place') (m : q < z.code.t) : place q = place' q := by
  have a := (h.2 q m).2.1 (place q); rw [(g.2 q m).2.1, if_pos rfl] at a
  by_contra n; simp [n] at a

theorem spec_openColumns : Spec openColumns.V μ o s 0 0 fun _ μ' o' _ => μ' = μ ∧ o' = { o with folded := o'.folded } ∧
    ∀ x ∈ o'.folded, x.columns.isSome := Onward.spec fun r fine => by
  unfold openColumns.V
  simp only [List.partition_eq_filter_filter]
  refine wp_bind (wp_get ?_)
  generalize hc : o.folded.filter (not ∘ fun x => x.columns.isSome) = closed
  have sub y (m : y ∈ closed) : y ∈ o.folded := (List.mem_filter.1 (hc ▸ m)).1
  obtain ⟨a, b, d, e⟩ := fine.openings
  refine wp_then (wp_for (fun (done : List Opening.V) (p : Oracles.V × State) => o = p.1 ∧ Gains s p.2 0 ∧ ∀ x ∈ done, p.2.Fixed x.folded.key) ⟨rfl, .refl fine.state.1, List.forall_mem_nil _⟩
    fun _ x _ ⟨_, s₁⟩ _ ⟨u, g, h⟩ => wp_bind (wp_lift (wp_mono (wp_fixed g.fine) fun _ _ q => wp_pure ⟨rfl, u, by simpa using g.trans q.1,
      List.forall_mem_append.2 ⟨fun y m => q.1.keeps _ (h y m), List.forall_mem_singleton.2 q.2⟩⟩))) fun _ ⟨o₁, s₁⟩ ⟨u, g₁, fixed⟩ => ?_
  obtain rfl : o = o₁ := u
  refine wp_bind (wp_lift (wp_mono (wp_openEach g₁.fine (List.forall_mem_map.2 fun y m => (a y (by simp [sub y m])).oracle.1)
    fun i => closed[i]!.oracle.Agrees closed[i]!.blocks folds (closed[i]!.folded.at μ)) fun columns s₂ ⟨g₂, len, place, opened, luck⟩ => ?_))
  simp only [List.length_map] at len opened luck
  have at' i (m : i < closed.length) : (closed.map (·.oracle))[i]! = closed[i]!.oracle := by simp [m]
  have g := g₁.trans g₂
  have f₂ := (fine_gains fine g).1
  refine wp_modifyGet ?_
  generalize hn : List.zipWith _ closed columns = new
  have mem y : y ∈ new ↔ ∃ i < closed.length, y = { closed[i]! with columns := some columns[i]! } := by
    simp only [← hn, List.mem_iff_getElem, List.length_zipWith, len, min_self, List.getElem_zipWith]
    exact ⟨fun ⟨i, m, h⟩ => ⟨i, m, by simp [← h, m, len]⟩, fun ⟨i, m, h⟩ => ⟨i, m, by simp [h, m, len]⟩⟩
  have old i (m : i < closed.length) : closed[i]! ∈ closed := by simp [m]
  have all (P : Opening.V → Prop) (h : ∀ y ∈ o.folded, P y) (k : ∀ y v, P y → P { y with columns := v }) :
      ∀ y ∈ o.folded.filter (·.columns.isSome) ++ new, P y := List.forall_mem_append.2 ⟨fun y m => h y (List.mem_filter.1 m).1,
    fun y m => by obtain ⟨i, u, rfl⟩ := (mem y).1 m; exact k _ _ (h _ (sub _ (old i u)))⟩
  have full : ∀ y ∈ o.folded.filter (·.columns.isSome) ++ new, y.columns.isSome := List.forall_mem_append.2
    ⟨fun y m => (List.mem_filter.1 m).2, fun y m => by obtain ⟨i, u, rfl⟩ := (mem y).1 m; rfl⟩
  obtain ⟨a, b, d, e⟩ := f₂.openings
  rw [List.forall_mem_append] at a d
  refine ⟨(Onward.gains fine g fun h => ⟨by simpa [g.worth] using h, trivial⟩).trans (Onward.lists (G := True) { f₂ with
    openings := ⟨List.forall_mem_append.2 ⟨a.1, all (·.Fine) a.2 fun _ _ h => { h with }⟩, b,
      List.forall_mem_append.2 ⟨d.1, all (s₂.Fixed ·.values.key) d.2 fun _ _ => id⟩, all (·.Mixed μ) e fun _ _ h => { h with }⟩
    opened := fun _ => ?_ } fun h => ⟨?_, trivial⟩) fun h _ => h, rfl, full⟩
  · obtain ⟨place₀, before, luck₀⟩ := f₂.opened trivial
    have ex : ∀ y ∈ o.folded.filter (·.columns.isSome) ++ new, s₂.Fixed y.folded.key ∧ ∃ u, ∀ z ∈ y.columns, y.oracle.Opened z u :=
      List.forall_mem_append.2 ⟨fun y m => ⟨(before y m).1, _, (before y m).2⟩, fun y m => by
        obtain ⟨i, u, rfl⟩ := (mem y).1 m
        exact ⟨g₂.keeps _ (fixed closed[i]! (old i u)), place i, by rintro _ ⟨⟩; exact at' i u ▸ opened i u⟩⟩
    choose! fx u hu using ex
    refine ⟨u, ?_⟩
    simp only [List.filter_eq_self.2 full]
    refine ⟨fun y m => ⟨fx y m, hu y m⟩, fun agree => List.forall_mem_append.2 ⟨luck₀ fun y m q hq => ?_, fun y m => ?_⟩⟩
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 m).2
      have m' := List.mem_append_left new m
      exact opened_unique (hu y m' z hz) ((before y m).2 z hz) hq ▸ agree y m' q hq
    · obtain ⟨i, v, rfl⟩ := (mem y).1 m
      refine at' i v ▸ luck (fun j w q hq => ?_) i v
      have m' := List.mem_append_right (o.folded.filter (·.columns.isSome)) ((mem _).2 ⟨j, w, rfl⟩)
      rw [at' j w] at hq
      exact opened_unique (hu _ m' _ rfl) (at' j w ▸ opened j w) hq ▸ agree _ m' q hq
  · simp only [List.forall_mem_append] at h ⊢
    refine ⟨h.1, fun y m => ?_⟩
    by_cases n : y.columns.isSome
    · exact h.2.1 y (List.mem_filter.2 ⟨m, n⟩)
    obtain ⟨i, u, rfl⟩ := List.getElem_of_mem (hc ▸ List.mem_filter.2 ⟨m, by simpa using n⟩ : y ∈ closed)
    have := h.2.2 _ ((mem _).2 ⟨i, u, rfl⟩)
    rwa [getElem!_pos closed i u] at this

theorem spec_openFolded : Spec openFolded.V μ o s 0 0 fun _ μ' o' _ => μ' = μ ∧ o'.ending = o.ending := Onward.spec fun r fine => by
  refine wp_then ((Onward.refl (r := r) fine).step spec_openColumns fun _ _ _ h => by rw [h.1]) fun _ p ⟨g₁, _, full⟩ => wp_bind (wp_get ?_)
  refine wp_then (wp_for (fun _ q => Onward μ r o s True q ∧ q.1.folded = p.1.folded) ⟨g₁, rfl⟩ fun _ i _ q _ g =>
    wp_then (g.1.step spec_testStack fun _ _ _ h => h.1) fun _ _ h => wp_pure ⟨rfl, h.1, h.2.2.trans g.2⟩) fun _ ⟨o₂, s₂⟩ ⟨g₂, same⟩ => ?_
  have f₂ : o₂.Fine μ s₂ := g₂.2.1
  obtain ⟨a, b, d, e⟩ := f₂.openings
  obtain ⟨place, opened, luck⟩ := f₂.opened trivial
  rw [← same] at full
  rw [List.filter_eq_self.2 full] at opened luck
  rw [List.forall_mem_append] at a d
  refine wp_bind (wp_modifyGet (wp_then (wp_for
    (fun done => Onward μ r { o₂ with folded := [] } s₂ (∀ x ∈ done, x.Passed μ (place x))) ?_ fun done x _ ⟨o₃, s₃⟩ split g₃ => ?_) fun _ p g₃ => ?_))
  · exact .start { f₂ with openings := ⟨by simpa using a.1, b, by simpa using d.1, List.forall_mem_nil _⟩
                           opened := fun _ => ⟨place, List.forall_mem_nil _, fun _ => List.forall_mem_nil _⟩ } (List.forall_mem_nil _)
  · have m : x ∈ o₂.folded := by simp [show o₂.folded = _ from split]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (full x m)
    refine wp_bind (wp_lift (wp_mono (wp_finish (μ := μ) (place := place x) (o₃.worth μ + r) g₃.2.1.state.1 (a.2 x m) (e x m).folded.1
      (by rw [hy]; exact (opened x m).2 y hy)) fun _ _ ⟨⟨_, g⟩, back⟩ => wp_pure ⟨rfl, ?_⟩))
    exact g₃.trans (Onward.gains g₃.2.1 g back) (by simp +contextual [or_imp])
  · have g₄ := g₂.trans (g₃.taken (o := o₂) fun u v => List.forall_mem_append.2 ⟨by simpa using v, fun x m =>
      valued_of f₂.state.2.2 (a.2 x m) (e x m) (u x m) (luck (fun y n q hq f hf => sub_eq_zero.1 (((u y n).1 f hf).2.1 q hq)) x m)⟩) fun h _ => h
    exact wp_mono (g₄.step spec_testBits fun _ _ _ => id) fun _ _ h => ⟨h.1, h.1.2.2.1⟩
end Direct
end Readable
