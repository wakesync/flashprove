-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The entry constraints of a house and its tenants. -/
import Mixed.RootMath
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting] [Unclassed] {X : House.V} {S : SecretV} {s : State} {σ : Sides} {L : Layout} {D : Wide F} {t : Placed.V}
local notation "c" => cardCount
/-- What the entry constraints give of a table's own Gram matrix. -/
def OnOwnGram (x : Stage.V) (X : Wide F) (t : Placed.V) : Prop := let u := t.toTable
  Definite u.rules (u.width - u.zeros) (32 * c * u.A * (u.J1 * u.J2) * u.slots) ∧
  OnGram u.rules u.slots u.width u.zeros (Table.rows.V u) (32 * Setting.parameters.cards * u.A * ((u.J1 * u.J2 : ℕ) : ℤ) : F) (x.layout.gram X t.slab)
def boxed (n : ℕ) (v : ℕ → ℕ → F) : Values := fun l => if InBox l [n, n] then v (l.getD 0 0) (l.getD 1 0) else 0
theorem boxed_at {n v i j} (a : i < n) (b : j < n) : boxed n v [i, j] = v i j := if_pos (.cons a (.cons b .nil))
/-- A new secret for a Gram matrix. -/
def NewGram (s s' : State) (n : ℕ) (G : SecretV) : Prop := G.key % 2 = 1 ∧ ¬s.Fixed G.key ∧ s'.Fixed G.key ∧ G.shape = [n, n]
def _root_.Readable.House.V.Definite (X : House.V) : Prop := ∀ y ∈ X.tenants, let u := y.toTable
  Direct.Definite u.rules (u.width - u.zeros) (32 * c * u.A * (u.J1 * u.J2) * u.slots)
def _root_.Readable.House.V.Ruled (X : House.V) (y : Tenant.V) (G : ℕ → ℕ → F) : Prop := let u := y.toTable
  OnGram u.rules u.slots u.width u.zeros (X.reach y) ((32 * c * u.A * (u.J1 * u.J2) : ℕ) : F) G
/-- One tenant, for any judge. -/
theorem wp_tenant [Judge] {y : Tenant.V} (k : F) (fine : s.Fine) (even : ∀ k ∈ s.pending, k % 2 = 0) (z : y.toTable.zeros ≤ y.toTable.width) (whole : S.entry = id)
    {E} {E' : (ℕ → F) → (ℕ → F) → Prop} (luck : Grants (X.reach y - y.toTable.slots * y.toTable.width) E) (luck' : ∀ k, Grants (y.toTable.rules.length + y.toTable.zeros) (E' k)) :
    wp (entryConstraints.V (X.grown y) X.rows (Table.chunks.V (X.grown y) : ℤ) >>= fun G =>
      V.claim G (fun G => -∑ i ∈ range (X.reach y), k * G [i, i]) 1 >>= fun _ => V.claim S (fun s => k * Tenant.entries.V y c *
        ((y.toTable.slots * y.toTenancy.idle.sum : ℤ) : F) * s [y.toTenancy.bit, y.toTenancy.other]) 1 >>= fun _ => pure G) s fun G s' =>
      let u := y.toTable; (NewGram s s' X.rows G ∧ Definite u.rules (u.width - u.zeros) (32 * c * u.A * (u.J1 * u.J2) * u.slots)) ∧
      ∃ a b, E a ∧ E' a b ∧ Gains s s' fun μ => (∑ i ∈ range (X.reach y - u.slots * u.width), a i * μ G.key [u.slots * u.width + i, u.slots * u.width + i] +
        ∑ i ∈ range (u.rules.length + u.zeros), b i * weighedRow u.rules u.slots u.width u.zeros ((32 * c * u.A * (u.J1 * u.J2) : ℕ) : F) (μ G.key [·, ·]) i) +
        k * (-∑ i ∈ range (X.reach y), μ G.key [i, i] + Tenant.entries.V y c * ((u.slots * y.toTenancy.idle.sum : ℤ) : F) *
          μ S.key [y.toTenancy.bit, y.toTenancy.other]) := by
  obtain ⟨n, e⟩ := House.V.grown_eq (X := X) (x := y)
  unfold House.V.reach at *; rw [e] at luck ⊢
  refine wp_then (entryConstraints_gains { y.toTable with align := n } _ _ fine even z luck luck') ?_
  rintro G s₁ ⟨⟨shape, id₁, odd, new, fixed, definite⟩, a, b, ea, eb, g₁⟩
  refine wp_then (wp_claim g₁.fine (by rw [id₁]; exact ⟨fun _ _ => by simp [mul_add, sum_add_distrib, add_comm], fun _ _ => by simp [mul_sum, mul_left_comm]⟩)) fun _ s₂ g₂ => wp_then (wp_claim g₂.1.fine
    (by rw [whole]; exact ⟨fun _ _ => mul_add .., fun _ _ => mul_left_comm ..⟩)) fun _ s₃ g₃ => wp_pure
    ⟨⟨⟨odd, new, g₃.1.keeps _ g₂.2, shape⟩, definite⟩, a, b, ea, eb, ((g₁.trans g₂.1).trans g₃.1).congr fun μ => ?_⟩
  simp only [Pi.add_apply, SecretV.at, id₁, whole, id, pow_one, ← mul_sum, Table.chunks.V]; push_cast; ring
theorem grams_eq : House.entryConstraints.V X S = V.coins 1 (degreeRisk 1) >>= fun coin => newSecret.V [X.rows, X.rows] >>= fun G =>
    V.claim G (fun G => ∑ i ∈ range X.rows, coin.val 0 * G [i, i]) 1 >>= fun _ => X.tenants.mapM (fun y =>
      entryConstraints.V (X.grown y) X.rows (Table.chunks.V (X.grown y) : ℤ) >>= fun G =>
      V.claim G (fun G => -∑ i ∈ range (X.reach y), coin.val 0 * G [i, i]) 1 >>= fun _ => V.claim S (fun s => coin.val 0 * Tenant.entries.V y c *
        ((y.toTable.slots * y.toTenancy.idle.sum : ℤ) : F) * s [y.toTenancy.bit, y.toTenancy.other]) 1 >>= fun _ => pure G) >>= fun l => pure (G :: l) := by
  unfold House.entryConstraints.V; simp only [pure_bind]; rfl
omit [Setting] in
theorem min_le {l : List ℕ} {a} (m : a ∈ l) : l.min?.get! ≤ a := by
  cases e : l.min? with
  | none => simp_all
  | some b => exact (List.min?_eq_some_iff.1 e).2 a m
theorem Grams.mono {l x Is Is' Gs} (h : Grams σ l x t D Is Gs) (e : ∀ G n v, Is G n v → Is' G n v) : Grams σ l x t D Is' Gs := by
  obtain ⟨G, more, a, b, d⟩ := h
  refine ⟨G, more, a, e _ _ _ b, ?_⟩
  revert d; cases List.find? _ l.houses; exacts [id, .imp fun _ _ => e _ _ _]
section
variable {θ : Tabs F} (h : X.Built) (is : t.toTable = X.toTable) (cards : L.cards = c)
  (few : 32 * c * t.slab.A * (t.slab.J1 * t.slab.J2) * (t.toTable.slots + 1) < 2 ^ 47) (lodges : X.Lodges σ θ)
  (bits : ∀ card < c, ∀ p < t.slab.J1, ∀ q < t.slab.A, ∀ lane < 32, ∀ row < t.slab.rows, Bit (L.part D t.slab card p q 0 row lane))
  (same : ∀ card < c, ∀ p < t.slab.J1, ∀ q < t.slab.A, ∀ lane < 32, ∀ row < t.slab.rows, t.slab.entry θ card p q 0 row lane = L.part D t.slab card p q 0 row lane)
include h is cards few bits
theorem ruled_iff {y} (m : y ∈ X.tenants) : let u := y.toTable; Definite u.rules (u.width - u.zeros) (32 * c * u.A * (u.J1 * u.J2) * u.slots) → (X.Ruled y (X.gram σ L D t.slab y) ↔
    ∀ card < c, ∀ j1 < u.J1, ∀ a < u.A, ∀ j2 < u.J2, ∀ lane < 32,
      Obeys u.rules u.slots u.width u.zeros (X.reach y) (X.virtual σ (L.part D t.slab · · · 0 · ·) y card j1 a j2 · lane)) := by
  simp only [Placed.V.slab, Table.V.slab, is] at few bits ⊢
  intro definite
  refine obeys_iff L cards ((h.used m).2.trans (h.reach_le m).1) (h.each y m).1.zeros.1 (fun _ a _ b _ d _ e _ f row g => ?_) definite (h.few m few) fun _ _ => rfl
  unfold House.V.virtual; split; exacts [bits _ a _ (h.page_lt m b e) _ (h.place_lt m d) _ f _ (g.trans_le (h.reach_le m).2), h.idle_bit m _]
theorem trace_iff : X.trace σ L D t.slab = 0 ↔ ∀ card < c, ∀ p < X.toTable.J1, ∀ q < X.toTable.A,
    ∀ row < X.rows, ∀ lane < 32, ¬X.Taken σ X.reach p q row → L.part D t.slab card p q 0 row lane = 0 := by
  refine h.trace_iff is cards (by simpa only [Placed.V.slab, Table.V.slab, is] using bits) ?_
  simp only [Placed.V.slab, Table.V.slab, is, h.sizes.1, mul_one] at few
  have : X.rows ≤ 4 * (X.toTable.slots + 1) := by simp only [House.V.rows, Table.rows.V, roundUp, ceilDiv, h.sizes.2.1, h.sizes.2.2.2.2.1]; omega
  exact lt_of_le_of_lt (b := 4 * (32 * c * X.toTable.A * X.toTable.J1 * (X.toTable.slots + 1))) (by
    calc _ ≤ c * (X.toTable.J1 * (X.toTable.A * (32 * (4 * (X.toTable.slots + 1))))) := by gcongr
      _ = _ := by ring) (by omega)
include lodges same
omit cards few bits in
theorem entry_virtual {y} (m : y ∈ X.tenants) {card j1 a j2 row lane} (hc : card < c) (h1 : j1 < y.toTable.J1) (ha : a < y.toTable.A)
    (h2 : j2 < y.toTable.J2) (hr : row < y.rows) (hl : lane < 32) :
    y.toTable.slab.entry θ card j1 a j2 row lane = X.virtual σ (L.part D t.slab · · · 0 · ·) y card j1 a j2 row lane := by
  rw [h.entry_lodged lodges m hc h1 ha h2 hr hl]; unfold House.V.virtual; split; swap; · rfl
  simp only [Placed.V.slab, Table.V.slab, is] at same ⊢
  exact same _ hc _ (h.page_lt m h1 h2) _ (h.place_lt m ha) _ hl _ (hr.trans_le ((h.rows_le m).trans h.slots_le))
/-- **The house and its tenants are clean.** -/
theorem _root_.Readable.House.V.Built.cleans {x : Stage.V} (pos : 0 < c) (ruled : X.Definite ∧ X.trace σ L D t.slab = 0 ∧ ∀ y ∈ X.tenants, X.Ruled y (X.gram σ L D t.slab y))
    (e : x.layout = L := by rfl) : OnOwnGram x D t ∧ (clip (X.toTable.slab.shape c) (θ X.id) = θ X.id → X.Gathers σ θ) ∧ ∀ y ∈ X.tenants, y.toTable.Clean θ := by
  have obeys y m := (ruled_iff h is cards few bits m (ruled.1 y m)).1 (ruled.2.2 y m)
  have zero card (a : card < c) p (b : p < X.toTable.J1) q (d : q < X.toTable.A) row (f : row < X.rows) lane (g : lane < 32) (n : ¬X.Taken σ (·.rows) p q row) :
      L.part D t.slab card p q 0 row lane = 0 := by
    by_cases k : X.Taken σ X.reach p q row; swap; · exact (trace_iff h is cards few bits).1 ruled.2.1 _ a _ b _ d _ f _ g k
    obtain ⟨y, m, ⟨here, j1, h1, i, hi, j2, h2, rfl, rfl⟩, lt⟩ := k
    exact (if_pos here).symm.trans ((obeys y m _ a _ h1 _ hi _ h2 _ g).unused row lt
      ((h.used m).2.trans (not_lt.1 fun z => n ⟨y, m, ⟨here, j1, h1, i, hi, j2, h2, rfl, rfl⟩, z⟩)))
  obtain ⟨J2, width, rules, zeros, -⟩ := h.sizes
  refine ⟨?_, fun clipped => ?_, fun y m j1 h1 j2 h2 a ha card hc lane hl => ?_⟩
  · subst e
    simp only [OnOwnGram, is, rules, zeros, width]
    refine ⟨⟨nofun, rfl⟩, fun i a b => ?_, nofun, nofun⟩
    rw [gram_parts, cards]; simp only [Placed.V.slab, Table.V.slab, is, J2, sum_range_one] at zero ⊢
    exact sum_eq_zero fun _ u => sum_eq_zero fun _ v => sum_eq_zero fun _ z => sum_eq_zero fun _ n => mul_eq_zero_of_left (zero _ (mem_range.1 u) _ (mem_range.1 v)
      _ (mem_range.1 z) _ a _ (mem_range.1 n) fun ⟨y, m, _, lt⟩ => by have := h.rows_le m; dsimp only at lt; omega) _
  · refine (h.gathers_iff lodges pos clipped).2 fun _ a _ b _ d _ f _ g n => Eq.trans ?_ (zero _ a _ b _ d _ f _ g n)
    simp only [Placed.V.slab, Table.V.slab, is] at same ⊢; exact same _ a _ b _ d _ g _ f
  · have e row hr := entry_virtual h is lodges same m hc h1 ha h2 (row := row) hr hl
    have o := obeys y m _ hc _ h1 _ ha _ h2 _ hl; have le := h.reach_le m
    refine ⟨fun row hr => (congrArg Bit (e row hr)).mpr ?_, .congr (h.used m).2 (h.each y m).1.zeros.1 e { o with unused := fun i a => o.unused i (a.trans_le le.1) }⟩
    simp only [Placed.V.slab, Table.V.slab, is] at bits ⊢
    unfold House.V.virtual; split; exacts [bits _ hc _ (h.page_lt m h1 h2) _ (h.place_lt m ha) _ hl _ (hr.trans_le (le.1.trans le.2)), h.idle_bit m _]
end
variable (h : X.Built) (fine : s.Fine) (even : ∀ k ∈ s.pending, k % 2 = 0) (own : S.entry = id ∧ s.Fixed S.key)
include h fine even own
/-- **Soundness.** -/
theorem wp_house (μ : Meanings) (owed : F) (sides : ∀ y ∈ X.tenants, μ S.key [y.toTenancy.bit, y.toTenancy.other] = σ.val y.toTenancy.bit y.toTenancy.other) :
    wp (House.entryConstraints.V X S) s fun Gs s' => ∃ μ' G more, Gs = G :: more ∧ Keeps μ s μ' s' ∧ s'.Fine ∧ s'.pending = s.pending ∧ X.Definite ∧
      (s'.Fixed G.key ∧ G.shape = [X.rows, X.rows] ∧ μ' G.key = boxed X.rows (L.gram D t.slab)) ∧
      List.Forall₂ (fun y G => s'.Fixed G.key ∧ G.shape = [X.rows, X.rows] ∧ μ' G.key = boxed X.rows (X.gram σ L D t.slab y)) X.tenants more ∧
      (s'.worth μ' + owed = 0 → s.worth μ + owed = 0 ∧ X.trace σ L D t.slab = 0 ∧ ∀ y ∈ X.tenants, X.Ruled y (X.gram σ L D t.slab y)) := by
  rw [grams_eq]
  refine wp_bind (wp_batch_one (fun _ : Unit => s.worth μ + owed) (fun _ => X.trace σ L D t.slab) fun k u o _ _ luck =>
    wp_then (wp_newSecret (fine.at u o)) fun G s₁ ⟨g₁, shape, whole, odd, low, high⟩ => wp_then (wp_claim g₁.fine (by rw [whole]; exact ⟨fun _ _ => by simp [mul_add, sum_add_distrib], fun _ _ => by simp [mul_sum, mul_left_comm]⟩)) ?_)
  rintro _ s₂ ⟨g₂, fixed⟩
  let μ₁ := Function.update μ G.key (boxed X.rows (L.gram D t.slab)); let less := X.less σ L D t.slab
  have g := g₁.at.trans g₂; have k₁ : Keeps μ s μ₁ s₂ := (g.toKeeps μ).update (fun m => m.1.not_ge low) _
  refine wp_then (wp_mapM (fun done more s' => ∃ μ', Keeps μ₁ s₂ μ' s' ∧ s'.Fine ∧ s'.pending = s.pending ∧
    (∀ y ∈ done, let u := y.toTable; Definite u.rules (u.width - u.zeros) (32 * c * u.A * (u.J1 * u.J2) * u.slots)) ∧
    List.Forall₂ (fun y G => s'.Fixed G.key ∧ G.shape = [X.rows, X.rows] ∧ μ' G.key = boxed X.rows (X.gram σ L D t.slab y)) done more ∧
    (s'.worth μ' + (owed + k.val 0 * ((X.tenants.map less).sum - (done.map less).sum)) = 0 →
      s₂.worth μ₁ + (owed + k.val 0 * (X.tenants.map less).sum) = 0 ∧ ∀ y ∈ done, X.Ruled y (X.gram σ L D t.slab y)))
    ⟨μ₁, .refl, g.fine, g.pending, nofun, .nil, fun e => ⟨by simpa using e, nofun⟩⟩ ?_) ?_
  · rintro done y rest more s₃ e ⟨ν, keeps, f₃, p₃, definite, all, back⟩
    have m : y ∈ X.tenants := by simp [e]
    let v := boxed X.rows (X.gram σ L D t.slab y); let r := s₃.worth ν + (owed + k.val 0 * ((X.tenants.map less).sum - (done.map less).sum))
    let u := y.toTable; let used := u.slots * u.width
    refine wp_mono (wp_tenant (k.val 0) f₃ (p₃ ▸ even) (h.each y m).1.zeros.1 own.1 (grants_batch r fun i => v [used + i, used + i]) fun a =>
      grants_batch (r + ∑ i ∈ range (X.reach y - used), a i * v [used + i, used + i])
        (weighedRow u.rules u.slots u.width u.zeros ((32 * c * u.A * (u.J1 * u.J2) : ℕ) : F) (v [·, ·]))) ?_
    rintro G' s₄ ⟨⟨⟨-, new, fixed', shape'⟩, d⟩, a, b, ea, eb, g₄⟩
    have k₄ := (g₄.toKeeps ν).update new v; have le := (h.reach_le m).2
    refine ⟨_, keeps.trans k₄, g₄.fine, g₄.pending.trans p₃, List.forall_mem_append.2 ⟨definite, List.forall_mem_singleton.2 d⟩, List.rel_append
      (all.imp fun _ _ q => ⟨(k₄ _ q.1).1, q.2.1, (k₄ _ q.1).2.trans q.2.2⟩) (.cons ⟨fixed', shape', Function.update_self ..⟩ .nil), fun z => ?_⟩
    have side := ((k₁.trans (keeps.trans k₄)) _ own.2).2
    rw [g₄.worth, f₃.worth k₄, side, sides y m, Function.update_self, sum_congr rfl fun i n => boxed_at ((mem_range.1 n).trans_le le) ((mem_range.1 n).trans_le le),
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at z
    have one := eb sure (by simp only [less, House.V.less] at z; simp only [r, less]; linear_combination z)
    have two := ea sure one.1
    exact (back two.1).imp_right fun q => List.forall_mem_append.2 ⟨q, List.forall_mem_singleton.2 ((weighed_iff.2 ⟨two.2, one.2⟩).congr
      ((h.used m).2.trans (h.reach_le m).1) (h.each y m).1.zeros.1 fun i a j b => (boxed_at (a.trans_le le) (b.trans_le le)).symm)⟩
  rintro more s₃ ⟨ν, keeps, f₃, p₃, definite, all, back⟩
  refine wp_pure ⟨ν, G, more, rfl, k₁.trans keeps, f₃, p₃, definite, ⟨(keeps _ fixed).1, shape, (keeps _ fixed).2.trans (Function.update_self ..)⟩, all, fun z => ?_⟩
  obtain ⟨a, b⟩ := back (by simpa using z)
  rw [g.worth, fine.worth k₁] at a
  simp only [Pi.add_apply, Pi.zero_apply, SecretV.at, whole, id, pow_one, μ₁, Function.update_self, ← mul_sum,
    sum_congr rfl fun i (n : i ∈ range X.rows) => boxed_at (v := L.gram D t.slab) (mem_range.1 n) (mem_range.1 n)] at a
  have := luck (fun _ => by rw [House.V.trace]; linear_combination a) ()
  exact ⟨this.1, this.2, b⟩
end Readable.Direct
