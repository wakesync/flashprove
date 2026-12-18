-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest copies of tenants, and of their house. -/
import Mixed.Copied
import Mixed.CopyMath
import Prover.MixedQuery
import Direct.CopiesClean
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable
open Direct KL Finset
local notation "F" => Direct.F
variable [Setting] [Unclassed] {X C : House.V} {x y : Tenant.V} {q : Queries.V} {d : Queried.V} {m : ℕ} {k z : Copy.V} {θ ρ : Tabs F} {σ : Sides}
local notation "c" => cardCount
namespace Tenant.V.Copied
variable (h : x.Copied X q d m k y) (B : X.Built) (u : x ∈ X.tenants) (hg : q.g ∣ 64)
include h
theorem rows' : Table.rows.V k.whole = x.rows := h.tenant.1 ▸ h.rows
theorem source_eq {e} (v : e ∈ k.queried) {j1 j2 i card row lane} (lt : row < x.rows) : k.source' q ρ e j1 j2 i card row lane =
    x.toTable.slab.entry ρ card j1 (q.picked e.table (card / q.layout.half) j1 j2 i) j2 row lane := by
  rw [h.queried, List.mem_singleton] at v; subst v
  simp only [Copy.V.source', Copy.V.row, h.source]
  rw [show Option.filter _ _ = Option.none by split <;> simp [h.whole.2.2.2.2.2.2.2.2.1]]
  exact if_pos lt
include B u hg
theorem groups_eq {e} (v : e ∈ k.queried) : e.count / (e.table.toTable.J1 * e.table.toTable.J2) = ceilDiv x.toTable.A q.g ∧ e.first = 0 ∧
    e.table.toTable.J1 = x.toTable.J1 ∧ e.table.toTable.J2 = x.toTable.J2 ∧
    ∀ i < ceilDiv x.toTable.A q.g, ∀ side j1 j2, q.picked e.table side j1 j2 i < x.toTable.A := by
  rw [h.queried, List.mem_singleton] at v; subst v
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  refine ⟨Nat.mul_div_cancel_left _ (Nat.mul_pos (B.pos u).1 (B.pos u).2.2.1), rfl, rfl, rfl, fun i hi side j1 j2 => ?_⟩
  have := pickIn_lt (A := X.toTable.A) g0 (hi.trans_le (ceilDiv_mono (B.A_le u)))
  show pickIn q.g X.toTable.A i _ < x.toTable.A
  generalize q.digit _ = n; replace this := this n
  obtain e | ⟨⟨w, e⟩, -⟩ := h.groups; · omega
  have lt := (lt_ceilDiv g0).1 hi; rw [e] at lt ⊢
  exact this.2.trans_le (by rw [← mul_add_one]; exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left lt))
theorem sizes : k.whole.J1 * k.whole.A = x.toTable.J1 * x.toTable.J2 * ceilDiv x.toTable.A q.g := by
  rw [h.whole.2.2.2.2.2.2.1, ← mul_assoc, mul_comm _ m, h.whole.2.2.2.2.2.1]; rfl
theorem isBy (e : θ k.whole.id = k.copiedBy q ρ) : k.IsBy q θ ρ := fun d' v j1 h1 j2 h2 i hi card hc row hr lane hl => by
  obtain ⟨G, first, J1, J2, -⟩ := h.groups_eq B u hg v
  have head : k.queried.head! = d' := by rw [h.queried, List.mem_singleton] at v; rw [h.queried, v]; rfl
  have lt := digits_lt (digits_lt h1 h2) hi; rw [G] at hi
  conv_rhs at lt => rw [G, J1, J2, ← h.sizes B u hg]
  have A0 : 0 < k.whole.A := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)
  show θ k.whole.id _ = _
  rw [e, Copy.V.copiedBy, head, first, zero_add]
  refine (clip_inside (shape := [_, _, _, _, 32]) (.cons hc <| .cons (Nat.div_lt_of_lt_mul (mul_comm k.whole.A _ ▸ lt)) <| .cons (Nat.mod_lt _ A0) <|
    .cons (by simpa [Table.V.slab, h.whole.2.2.2.2.1] using hr) <| .cons hl .nil)).trans ?_
  simp [Nat.div_add_mod, G, two_digits hi, two_digits h2]
/-- What holds of the tenant's columns holds of the copy's. -/
theorem columns (is : k.IsBy q θ ρ) {P : (ℕ → F) → Prop} (congr : ∀ v w : ℕ → F, (∀ row < x.rows, w row = v row) → P v → P w)
    (all : x.toTable.Columns ρ P) : k.whole.Columns θ P := fun j1 h1 j2 h2 a ha card hc lane hl => by
  obtain rfl : j2 = 0 := Nat.lt_one_iff.1 (h.whole.2.2.2.2.1 ▸ h2)
  have v : k.queried.head! ∈ k.queried := by rw [h.queried]; exact .head _
  obtain ⟨G, first, J1, J2, picked⟩ := h.groups_eq B u hg v
  have lt := (digits_lt h1 ha).trans_eq (h.sizes B u hg); set n := k.whole.A * j1 + a with hn; set H := ceilDiv x.toTable.A q.g
  have H0 : 0 < H := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt); have p := (B.pos u).2.2.1
  have b1 : n / H / x.toTable.J2 < x.toTable.J1 := Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by rwa [mul_comm H, mul_comm x.toTable.J2]))
  refine congr _ _ (fun row hr => ?_) (all _ b1 _ (Nat.mod_lt (n / H) p) _ (picked _ (Nat.mod_lt n H0) (card / q.layout.half) (n / H / x.toTable.J2) (n / H % x.toTable.J2))
    card hc lane hl)
  have := is _ v _ (J1 ▸ b1) _ (J2 ▸ Nat.mod_lt (n / H) p) _ (G ▸ Nat.mod_lt n H0) card hc row (h.rows' ▸ hr) lane hl
  simp only [G] at this; simp only [first, J2, zero_add, Nat.div_add_mod] at this; rw [(two_digits ha).1, (two_digits ha).2] at this
  exact this.trans (h.source_eq v hr)
theorem clean (is : k.IsBy q θ ρ) (zeros : x.toTable.zeros = 0) (all : x.toTable.Clean ρ) : k.whole.Clean θ := by
  obtain ⟨-, -, -, -, -, -, -, slots, width, -, rules, none, -⟩ := h.whole
  rw [Table.V.Clean, slots, width, rules, none, h.rows']; rw [Table.V.Clean, zeros] at all
  exact h.columns B u hg is (fun _ _ e p => ⟨fun r l => e r l ▸ p.1 r l, p.2.congr (le_roundUp (B.each x u).1.align) (Nat.zero_le _) e⟩) all
theorem idles (is : k.IsBy q θ ρ) (all : x.toTenancy.Idles x.toTable ρ) : y.toTenancy.Idles y.toTable θ := by
  have : y.toTenancy.at y.toTable = x.toTenancy.at x.toTable := by
    funext row; simp only [Tenancy.at, h.tenant.1, h.tenant.2.1, h.whole.2.2.2.2.2.2.2.1, h.whole.2.2.2.2.2.2.2.2.1]
  rw [Tenancy.Idles, this, h.tenant.1, h.rows']
  exact h.columns B u hg is (fun _ _ e p r l => (e r l).trans (p r l)) all
end Tenant.V.Copied
namespace Direct
omit [Setting] [Unclassed] in
theorem partner {α β} {R : α → β → Prop} {l m b} (h : List.Forall₂ R l m) (k : b ∈ m) : ∃ a ∈ l, R a b := by
  induction h with
  | nil => cases k
  | cons r _ ih => exact (List.mem_cons.1 k).elim (fun e => ⟨_, .head _, e ▸ r⟩) fun m => (ih m).imp fun _ => .imp_left (.tail _)
theorem isBy_congr {θ' ρ'} (h : k.IsBy q θ ρ) (e : θ' k.whole.id = θ k.whole.id) (f : ∀ d ∈ k.queried, ρ' d.table.toTable.id = ρ d.table.toTable.id) :
    k.IsBy q θ' ρ' := fun d v => by
  simpa only [Copy.V.source', Slab.entry, show θ' k.whole.slab.id = _ from e, show ρ' d.table.slab.id = _ from f d v] using! h d v
/-- A copy is fixed by its source. -/
theorem is_unique {θ' n} (of : z.Of q.toFolded.tables q.g n) (some : 0 < c) (a : z.Is q θ ρ) (b : z.Is q θ' ρ) :
    clip (z.whole.slab.shape c) (θ z.whole.id) = clip (z.whole.slab.shape c) (θ' z.whole.id) := clip_congr fun l i => by
  obtain ⟨p1, p2, p3, p4, p5⟩ := of.pos
  have : 0 < Table.rows.V z.whole := (Nat.mul_pos p3 p4).trans_le (le_roundUp p5)
  rcases i with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩
  simp only [Table.V.slab, of.whole.1, one_mul] at *
  have := of.every (P := fun j1 a => z.whole.slab.entry θ _ j1 a 0 _ _ = z.whole.slab.entry θ' _ j1 a 0 _ _) (fun d m j1 h1 j2 h2 i hi =>
    (a d m j1 h1 j2 h2 i hi _ (Nat.lt_of_le_pred some u0) _ (Nat.lt_of_le_pred this u3) _ (Nat.lt_succ_of_le u4)).trans
      (b d m j1 h1 j2 h2 i hi _ (Nat.lt_of_le_pred some u0) _ (Nat.lt_of_le_pred this u3) _ (Nat.lt_succ_of_le u4)).symm)
    (Nat.lt_of_le_pred p1 u1) (Nat.lt_of_le_pred p2 u2)
  simpa [Slab.entry, Table.V.slab] using this
/-- **The copy of a house lodges and gathers the copies of its tenants.** -/
theorem copy_housed {n} (h : X.Copied C q z) (of : z.Of q.toFolded.tables q.g n) (hg : q.g ∣ 64) (some : 0 < c) (lodges : X.Lodges σ θ) (gathers : X.Gathers σ θ)
    (is : z.Is q θ θ) (clipped : clip (C.toTable.slab.shape c) (θ C.id) = θ C.id) (each : ∀ k ∈ C.copies, k.IsBy q θ θ)
    (apart : ∀ y ∈ C.tenants, y.id ≠ C.id ∧ clip (y.toTable.slab.shape c) (θ y.id) = θ y.id) : C.Lodges σ θ ∧ C.Gathers σ θ := by
  obtain ⟨d, -, -, pairs, long⟩ := h.each
  have pair {y} (m : y ∈ C.tenants) : ∃ x ∈ X.tenants, ∃ k ∈ C.copies, x.Copied X q d C.outer k y := by
    obtain ⟨⟨k, _⟩, v, rfl⟩ := List.mem_map.1 (List.map_snd_zip long.ge ▸ m :)
    obtain ⟨x, u, p⟩ := partner pairs v; exact ⟨x, u, k, (List.of_mem_zip v).1, p⟩
  have own {k} (m : k ∈ C.copies) : ∃ y ∈ C.tenants, y.toTable = k.whole := by
    obtain ⟨⟨_, y⟩, v, rfl⟩ := List.mem_map.1 (List.map_fst_zip long.le ▸ m :)
    obtain ⟨x, -, p⟩ := partner pairs v; exact ⟨y, (List.of_mem_zip v).2, p.tenant.1⟩
  have G : C.Gathers σ θ := by
    let θ' := Function.update θ C.id (C.gathered σ θ)
    have g : C.Gathers σ θ' := (Function.update_self ..).trans (House.V.gathered_congr fun y m => Function.update_of_ne (apart y m).1 ..).symm
    have := is_unique of some is (h.is of hg gathers g fun k m => isBy_congr (each k m)
      (let ⟨y, v, e⟩ := own m; Function.update_of_ne (e ▸ (apart y v).1) ..) fun _ _ => rfl)
    rw [h.rider.1] at this
    exact clipped.symm.trans (this.trans ((congrArg _ (Function.update_self ..)).trans (clip_clip ..)))
  refine ⟨h.built.2.lodges some G (apart · · |>.2) fun y m off => ?_, G⟩
  obtain ⟨x, u, k, v, p⟩ := pair m
  refine p.idles h.built.1 u hg (each k v) fun j1 h1 j2 h2 a ha card hc lane hl row hr => ?_
  refine (h.built.1.entry_lodged lodges u hc h1 ha h2 hr hl).trans ?_
  rw [House.V.virtual, if_neg (by rw [Tenant.V.here, ← p.tenant.2.1]; exact ne_true_of_eq_false off)]
end Direct
end Readable
