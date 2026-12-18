-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A term of a tensor is summed over its copies of variables. -/
import Direct.TensorTerms
import Direct.Match
noncomputable section
namespace Readable
open Direct TermOf
local notation "𝔽" => Direct.F
variable {c d : ℚ}
theorem den_mul_ne (h : (c.den : 𝔽) ≠ 0) (g : (d.den : 𝔽) ≠ 0) : ((c * d).den : 𝔽) ≠ 0 := fun z => by
  obtain ⟨k, e⟩ := Rat.mul_den_dvd c d; exact mul_ne_zero h g (by rw [← Nat.cast_mul, e, Nat.cast_mul, z, zero_mul])
theorem den_add_ne (h : (c.den : 𝔽) ≠ 0) (g : (d.den : 𝔽) ≠ 0) : ((c + d).den : 𝔽) ≠ 0 := fun z => by
  obtain ⟨k, e⟩ := Rat.add_den_dvd c d; exact mul_ne_zero h g (by rw [← Nat.cast_mul, e, Nat.cast_mul, z, zero_mul])
theorem nodup_eraseDups {α} [BEq α] [LawfulBEq α] {l : List α} : l.eraseDups.Nodup := by
  induction n : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih => cases l with
    | nil => simp
    | cons a l => rw [List.eraseDups_cons]; exact List.nodup_cons.2 ⟨by simp, ih _ (n ▸ Nat.lt_succ_of_le (List.length_filter_le ..)) rfl⟩
theorem Direct.Bare.unmasked {A} (h : Bare A) : Unmasked A := fun v m => (h v m).2
variable [Setting] {θ : Tabs 𝔽} {η : Place} {s t : TermV} {A B L : Axes} {σ : Axis → Axis} {v : Axis}
def TermOf.body (t : TermV) (θ : Tabs 𝔽) (η : Place) : 𝔽 := t.coef * prodVal θ t.factors η
def TermOf.copies (t : TermV) : Axes := (vars.V t).filter (·.copy ≠ 0)
def TermOf.closed (t : TermV) (θ : Tabs 𝔽) : Place → 𝔽 := sumOn t.copies (t.body θ)
theorem mem_vars : v ∈ vars.V t ↔ ∃ f ∈ t.factors, v ∈ f.2 := mem_variablesOf
theorem mem_copies : v ∈ t.copies ↔ v ∈ vars.V t ∧ v.copy ≠ 0 := by simp [copies]
theorem nodup_copies : t.copies.Nodup := nodup_variablesOf.filter _
theorem reads_body : ReadsOnly (t.body θ) (· ∈ vars.V t) := fun η ξ e => congrArg (_ * ·) (reads_prodVal η ξ e)
theorem reads_closed : ReadsOnly (t.closed θ) fun v => v ∈ vars.V t ∧ v.copy = 0 := (reads_body.sumOn _).mono (by simp +contextual [mem_copies])
theorem val_closed (b : Bare A) (h : ∀ v ∈ vars.V t, v.copy = 0 → v ∈ A) : t.val θ A η = t.closed θ η := by
  rw [val_eq]; refine sumOn_same (nodup_variablesOf.filter _) nodup_copies fun v => ?_
  simp only [List.removeAll, List.mem_filter, mem_copies]
  exact and_congr_right fun m => by simpa using ⟨mt (h v m), mt fun x => (b v x).1⟩
theorem lt_unused (m : v ∈ vars.V t) : v.copy < unused.V t := by
  obtain ⟨f, a, b⟩ := mem_vars.1 m
  have : v.copy ≤ (t.factors.flatMap fun f => f.2.map (·.copy)).foldl max 0 := by
    rw [List.foldl_max]; exact le_max_of_le_right (List.le_max?_getD_of_mem (List.mem_flatMap.2 ⟨f, a, List.mem_map_of_mem b⟩))
  exact Nat.lt_one_add_iff.2 this
theorem unused_pos : 0 < unused.V t := Nat.add_pos_left one_pos _
theorem mem_renamed : v ∈ vars.V (renamed.V t σ) ↔ ∃ w ∈ vars.V t, σ w = v := by
  simp only [mem_vars, renamed.V, List.mem_map]
  exact ⟨fun ⟨_, ⟨f, a, e⟩, m⟩ => let ⟨w, x, y⟩ := List.mem_map.1 (show v ∈ f.2.map σ from by subst e; exact m); ⟨w, ⟨f, a, x⟩, y⟩,
    fun ⟨w, ⟨f, a, x⟩, y⟩ => ⟨_, ⟨f, a, rfl⟩, List.mem_map.2 ⟨w, x, y⟩⟩⟩
theorem body_renamed : (renamed.V t σ).body θ = fun η => t.body θ (η ∘ σ) := by
  funext η; simp [body, renamed.V, prodVal_eq, Function.comp_def]
theorem good_renamed (h : t.Good) (size : ∀ v ∈ vars.V t, (σ v).size = v.size ∧ (σ v).masks = []) : (renamed.V t σ).Good := by
  refine ⟨⟨h.coef, List.forall_mem_map.2 fun f m => ⟨?_, List.forall_mem_map.2 fun v x => (size v (mem_vars.2 ⟨f, m, x⟩)).2⟩⟩,
    List.forall_mem_map.2 h.atoms⟩
  rw [← (h.vars f m).1]; simpa [sizes] using fun v x => (size v (mem_vars.2 ⟨f, m, x⟩)).1
/-- The variables in L become the copies. -/
theorem closed_renamed (n : L.Nodup) (size : ∀ v ∈ L, (σ v).size = v.size) (m : ∀ v, v ∈ L ↔ v ∈ vars.V t ∧ (σ v).copy ≠ 0)
    (inj : ∀ v ∈ L, ∀ w ∈ vars.V t, σ w = σ v → w = v) : (renamed.V t σ).closed θ η = sumOn L (t.body θ) (η ∘ σ) := by
  rw [← sumOn_rename σ reads_body size inj, closed, body_renamed]
  refine sumOn_same nodup_copies (n.map_on fun v a w b e => inj w b v ((m v).1 a).1 e) fun v => ?_
  simp only [mem_copies, mem_renamed, List.mem_map, m]
  exact ⟨fun ⟨⟨w, a, e⟩, b⟩ => ⟨w, ⟨a, e ▸ b⟩, e⟩, fun ⟨w, ⟨a, b⟩, e⟩ => ⟨⟨w, a, e⟩, e ▸ b⟩⟩
theorem closed_coef {c : ℚ} {x : 𝔽} (h : (c : 𝔽) = x * t.coef) : closed ⟨c, t.factors⟩ θ η = x * t.closed θ η := by
  rw [closed, closed, ← sumOn_smul]; exact sumOn_congr' fun η _ _ => by simp only [body, h, mul_assoc]
theorem closed_append (h : s.Good) (g : t.Good) (apart : ∀ v ∈ vars.V s, v ∈ vars.V t → v.copy = 0) :
    closed ⟨s.coef * t.coef, s.factors ++ t.factors⟩ θ η = s.closed θ η * t.closed θ η := by
  have e : body ⟨s.coef * t.coef, s.factors ++ t.factors⟩ θ = fun η => s.body θ η * t.body θ η := by
    funext η; simp only [body, prodVal_eq, List.map_append, List.prod_append, Rat.cast_mul_of_ne_zero h.coef g.coef]; ring
  rw [closed, e, sumOn_same (l' := s.copies ++ t.copies) nodup_copies (nodup_copies.append nodup_copies fun v a b =>
    (mem_copies.1 a).2 (apart v (mem_copies.1 a).1 (mem_copies.1 b).1)) (by simp only [mem_copies, mem_vars, List.mem_append]; grind),
    sumOn_append, mul_comm, show s.closed θ = sumOn s.copies _ from rfl, ← sumOn_mul (reads_closed.mono fun v a b => (mem_copies.1 b).2 a.2)]
  refine sumOn_congr' fun ξ _ _ => ?_
  rw [sumOn_mul (reads_body.mono fun v a b => (mem_copies.1 b).2 (apart v a (mem_copies.1 b).1)), mul_comm]; rfl
omit [Setting] in
theorem lookup_diagonal (x) : ((B.zip B).lookup v).getD x = if v ∈ B then v else x := by
  induction B with
  | nil => rfl
  | cons b B ih => by_cases e : v = b <;> simp [List.lookup_cons, e, ih, beq_false_of_ne]
/-- What a term of a tensor on these axes owes. -/
def TermOf.Within (t : TermV) (A : Axes) : Prop := t.Good ∧ ∀ v ∈ vars.V t, v.copy = 0 → v ∈ A
theorem within_times (h : s.Within A) (g : t.Within B) (b : Bare B) :
    (times.V s t (B.zip B) (unused.V s)).Within (A ++ B) ∧ (times.V s t (B.zip B) (unused.V s)).closed θ η = s.closed θ η * t.closed θ η := by
  let σ (v : Axis) : Axis := if v ∈ B then v else { v with copy := v.copy + unused.V s }
  have e : times.V s t (B.zip B) (unused.V s) = ⟨s.coef * (renamed.V t σ).coef, s.factors ++ (renamed.V t σ).factors⟩ := by
    simp only [times.V, lookup_diagonal]; rfl
  have p := unused_pos (t := s)
  have G : (renamed.V t σ).Good := good_renamed g.1 fun v m => by have := (g.1.pos v m).2; simp only [σ]; split <;> simp [this]
  have k v (m : v ∈ vars.V (renamed.V t σ)) : v ∈ B ∨ unused.V s ≤ v.copy := by
    obtain ⟨w, -, rfl⟩ := mem_renamed.1 m; simp only [σ]; split <;> simp [*]
  rw [e, closed_append h.1 G fun v x y => (k v y).elim (b v · |>.1) fun le => absurd (lt_unused x) le.not_gt]
  refine ⟨⟨⟨⟨den_mul_ne h.1.coef G.coef, List.forall_mem_append.2 ⟨h.1.vars, G.vars⟩⟩, List.forall_mem_append.2 ⟨h.1.atoms, G.atoms⟩⟩,
    fun v m z => ?_⟩, congrArg _ ?_⟩
  · obtain ⟨f, x, y⟩ := mem_vars.1 m
    exact List.mem_append.2 ((List.mem_append.1 x).imp (fun x => h.2 v (mem_vars.2 ⟨f, x, y⟩) z) fun x => (k v (mem_vars.2 ⟨f, x, y⟩)).resolve_right (by omega))
  · have out v (m : v ∈ t.copies) : v ∉ B := fun x => (mem_copies.1 m).2 (b v x).1
    rw [closed_renamed (L := t.copies) nodup_copies (fun v m => by simp [σ, out v m]) (fun v => ?_) fun v m w _ e => ?_]
    · exact reads_closed _ _ fun v m => by simp [σ, g.2 v m.1 m.2]
    · rw [mem_copies]; refine and_congr_right fun m => ?_
      by_cases x : v ∈ B
      · simp [σ, x]
      · simp [σ, x, mt (g.2 v m) x]
    · by_cases x : w ∈ B
      · have := congrArg Axis.copy e; simp [σ, x, out v m, (b w x).1] at this; omega
      · cases w; cases v; simpa [σ, x, out _ m] using e
theorem within_summed (h : t.Within B) (n : A.Nodup) (b : Bare A) (own : ∀ v, v ∈ L ↔ v ∈ A) {N} (p : 0 < N) (lt : ∀ v ∈ vars.V t, v.copy < N) :
    let u := renamed.V (spread.V t L) fun v => if v ∈ A then { v with copy := N } else v
    u.Within (B.filter (· ∉ A)) ∧ u.closed θ η = sumOn A (t.closed θ) η := by
  let σ (v : Axis) : Axis := if v ∈ A then { v with copy := N } else v
  let lacks := A.filter (· ∉ vars.V t)
  have u : Unmasked L := fun v m => (b v ((own v).1 m)).2
  have e : spread.V t L = ⟨t.coef * volume lacks, t.factors⟩ := by
    simp only [spread.V]; rw [confined_eq fun v m => u v (List.mem_eraseDups.1 (List.mem_filter.1 m).1)]
    congr 3; refine (List.Perm.map _ ((List.perm_ext_iff_of_nodup ((nodup_eraseDups.filter _).filter _) (n.filter _)).2 fun v => ?_)).prod_eq
    simp only [List.mem_filter, List.mem_eraseDups, own, and_assoc]
    refine and_congr_right fun m => ?_
    have := (b v m).2; cases v; simp_all
  have G : TermOf.Good (⟨t.coef * volume lacks, t.factors⟩ : TermV) := h.1.sub (den_mul_ne h.1.coef (by simp)) (List.Subset.refl _)
  rw [e]; refine ⟨⟨good_renamed G fun v m => ?_, fun v m z => ?_⟩, ?_⟩
  · have := (G.pos v m).2; split <;> simp [this]
  · obtain ⟨w, x, rfl⟩ := mem_renamed.1 m
    by_cases y : w ∈ A
    · simp [y] at z; omega
    · simp only [y, if_false] at z ⊢; simpa [y] using h.2 w x z
  · have out v (m : v ∈ t.copies) : v ∉ A := fun x => (mem_copies.1 m).2 (b v x).1
    refine (closed_coef (t := renamed.V t σ) (x := volume lacks) (by
      rw [Rat.cast_mul_of_ne_zero h.1.coef (by simp), Rat.cast_natCast, mul_comm]; rfl)).trans ?_
    rw [closed_renamed (L := A.filter (· ∈ vars.V t) ++ t.copies) ((n.filter _).append nodup_copies fun v x y => out v y (List.mem_filter.1 x).1)
      (fun v _ => by simp only [σ]; split <;> rfl) (fun v => ?_) fun v m w x e => ?_, sumOn_append,
      ← sumOn_perm (List.filter_append_perm (· ∉ vars.V t) A), sumOn_append, sumOn_const ((reads_closed.sumOn _).mono (by simp +contextual))]
    · congr 1; simp only [decide_not, Bool.not_not]
      exact reads_closed.sumOn _ _ _ fun v m => by simp [σ, show v ∉ A by simpa [m.1.1] using m.2]
    · by_cases y : v ∈ A
      · simp [σ, y, mem_copies, p.ne', (b v y).1]
      · simp [σ, y, mem_copies]
    · have m' : v ∈ vars.V t := by simp only [List.mem_append, List.mem_filter, mem_copies, decide_eq_true_eq] at m; tauto
      have := lt _ x; have := lt _ m'; have k := congrArg Axis.copy e
      by_cases y : w ∈ A <;> by_cases z : v ∈ A <;> simp only [σ, y, z, if_true, if_false] at e k
      · have := (b w y).1; have := (b v z).1; cases w; cases v; simp_all
      all_goals omega
theorem within_confined (h : t.Within B) (b : Bare B) (f : FitsOn A L) (s : ∀ q ∈ A.zip L, q.1.masks ≠ [] → q.2 ∈ B) :
    (confined.V t A L).Within B ∧ (confined.V t A L).closed θ η = ind (Opened False A (L.map η)) * t.closed θ η :=
  have w v m z := (confined_vars.1 m).elim (h.2 v · z) fun ⟨_, x, y⟩ => s _ x y
  ⟨⟨confined_good h.1 f, w⟩, by rw [← val_closed b w, ← val_closed b h.2, confined_val' h.1 f s]⟩
theorem Marks.closed {m} (k : Marks t.factors v m) (h : t.Good) (z : v.copy = 0) (l : 1 < v.size) (off : ¬m.On (η v)) : t.closed θ η = 0 :=
  (sumOn_congr' fun ξ _ e => by rw [body, k.dead h.goods l (by rwa [e v (by simp [mem_copies, z])]), mul_zero]).trans sumOn_zero
theorem marks_times {m} (g : t.Within B) (b : Bare B) (z : v.copy = 0) :
    Marks (times.V s t (B.zip B) (unused.V s)).factors v m ↔ Marks s.factors v m ∨ Marks t.factors v m := by
  have p := unused_pos (t := s)
  simp only [times.V, lookup_diagonal, marks_append]
  refine or_congr_right ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨w, rfl, k⟩ := marks_renamed k; split at z <;> simp_all
  · have i := g.2 v k.mem z
    simpa [i] using k.renamed (σ := fun v => if v ∈ B then v else { v with copy := v.copy + unused.V s }) fun w _ e => by
      simp only [i, if_true] at e; split at e; exacts [e, by have := congrArg Axis.copy e; simp at this; omega]
theorem within_renamed (h : t.Within A) (keeps : ∀ v, v.copy ≠ 0 → σ v = v) (size : ∀ v, (σ v).size = v.size)
    (bare : ∀ v, (v.copy = 0 → (σ v).copy = 0) ∧ (v.masks = [] → (σ v).masks = [])) :
    (renamed.V t σ).Within (A.map σ) ∧ (renamed.V t σ).closed θ η = t.closed θ (η ∘ σ) := by
  have k v : (σ v).copy = 0 ↔ v.copy = 0 := ⟨fun z => by_contra fun x => x (keeps v x ▸ z), (bare v).1⟩
  refine ⟨⟨good_renamed h.1 fun v m => ⟨size v, (bare v).2 (h.1.pos v m).2⟩, fun v m z => ?_⟩,
    closed_renamed nodup_copies (fun v _ => size v) (by simp [mem_copies, k]) fun v m w _ e => ?_⟩
  · obtain ⟨w, x, rfl⟩ := mem_renamed.1 m; exact List.mem_map_of_mem (h.2 w x ((k w).1 z))
  · have x := (mem_copies.1 m).2; have y := keeps w fun z => x ((k v).1 (by rw [← e]; exact (k w).2 z)); rwa [keeps v x, y] at e
end Readable
