-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A kind that has no weights leaves its tables idle. -/
import Mixed.Blend
import Mixed.Worlds
noncomputable section
set_option linter.unusedSectionVars false
namespace KL.Bf16
open Spec Finset Readable.Direct
/-- Idle planes are a setting for the sum 0 only. -/
theorem Entry.still_sum {E : Entry} {b S} (m : E ∈ entries) (n : E.shape ≠ .logistic) (a : Alike E.still b 0 E.width) (g : Grid E.point S)
    (near : |E.phi b S - 1 / 2| ≤ 32) : S = 0 := by
  obtain ⟨d, z, c⟩ := (show ∀ E ∈ entries, E.shape ≠ .logistic → E.D.val E.still = 0 ∧ E.boundary E.still = 0 ∧
    (33 : ℚ) * 2 ^ E.point ≤ 2 ^ E.first * E.B1.val E.still * E.B2.val E.still by decide +kernel) E m n
  obtain ⟨k, rfl⟩ := g
  rw [(Entry.values_congr (List.mem_append_left _ m) a).2.1, phi, d, z] at near
  generalize (2 : ℚ) ^ E.first * _ * _ = u at *
  have p : (0 : ℚ) < 2 ^ E.point := by positivity
  obtain ⟨v, rfl⟩ : ∃ v, u = v * 2 ^ E.point := ⟨u / 2 ^ E.point, by field_simp⟩
  replace c := le_of_mul_le_mul_right c p
  rw [sub_zero, Int.cast_zero, sub_zero, show k / 2 ^ E.point * (v * 2 ^ E.point) = k * v by field_simp, abs_le] at near
  obtain h | rfl | h := lt_trichotomy k 0; swap; · simp
  · have : (k : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    nlinarith
  · have : (1 : ℚ) ≤ k := by exact_mod_cast h
    nlinarith
theorem Mix.Home.rested {H : Mix.Home} {B n R} {W : World} (c : H.fine B n R) (small : ∀ i k l, 2 * |W.weights i k l| < prime)
    (bit : (Mix.bitsOf n).Holds W.weights) (once : ∀ e, Ok e → ∀ a ∈ H.once, prime ∣ a.val W e) (r : R.Hold W)
    (off : W.weights 0 "all/tenants" [H.bit, 1] = 0 ↔ H.other = false) : ∀ x ∈ H.idles B, x.Holds W := by
  obtain ⟨lt, c, -⟩ := of_decide_eq_true c
  have l := bit.bit_limbs (ok_zero.update (v := ⟨n - 1, 150⟩) (Nat.le_sub_one_of_lt lt)) ⟨rfl, rfl, rfl⟩
  simp [Mix.bitsOf, World.weights] at l off
  have unit : 2 ^ (64 * 1 + 0) * ((prime + 1) / 2) ^ 133 % prime * 2 ^ 69 ≡ 1 [ZMOD prime] := by decide +kernel
  have y e : (H.vacant (Whole.counted 0 "all/tenants" [.num H.bit] 0)).val W e ≡ 1 [ZMOD prime] := by
    unfold Mix.Home.vacant; split <;> rename_i o
    · simpa [Whole.counted, sum_range_succ, l, l.2.2.2.resolve_left (by simp [off, o])] using unit
    · simp [Whole.counted, sum_range_succ, l, off.2 (by simpa using o)]
  refine Mix.Tenant.all_rested r (Mix.Nil.closed_holds (List.forall_mem_flatMap.2 fun x k => Mix.Nil.entry_holds fun e o => ?_) r) c
  have := once e o _ (List.mem_map_of_mem k); rw [Ex.val_mul] at this
  exact eq_of_small (by simpa [Mix.Home.read] using (Int.modEq_zero_iff_dvd.1 (((y e).mul_right _).symm.trans (Int.modEq_zero_iff_dvd.2 this))))
    (small ..) (by simp)
end KL.Bf16
namespace Readable.Direct.Dy.Mixed
open KL KL.Spec KL.Bf16 List Bfloat Model
variable [M : Readable.Mixed] [B : Blends]
abbrev mix : Mix.Whole := both whole M.sizes
/-- The kind on that side of the bit has no weights. -/
def Off (w : Tensors) (bit side : ℕ) : Prop := w 0 "all/tenants" [bit, 1] = 0 ↔ side = 0
theorem idle_world {D W} (G : Grounded whole M.sizes D W) (small : ∀ n l, n.kind ≠ .long → 2 * |W n l| < Spec.prime) (x : mix.exact.Hold W)
    (y : mix.more.Hold W) {i} (lt : i < M.frame.layers) {k l} (m : (tenantSites i)[k]? = some l) (off : Off W.weights (2 * i + k / 2) (k % 2)) :
    ∀ s ∈ l, s.entry.shape ≠ .logistic ∧ ∀ e, Ok e → Alike s.entry.still (s.bits W e) 0 s.entry.width := by
  have fine := (of_decide_eq_true B.sizes).2.2; rw [Mix.Sizes.all_lodged B.mix] at fine
  obtain ⟨V, -, same, v⟩ := G.format.2
  have once := Mix.Core.vacancies same.symm ((((v.of_all (.tail _ (.head _))).of_all (.head _))).of_all (.tail _ (.head _)))
  have all H (m : H ∈ M.sizes.homes M.frame) (e : H.layer = i) := H.rested (fine H m).2 (fun _ _ _ => small _ _ nofun)
    (G.format.1 _ (mem_append_right _ (.head _))) (fun e o => forall_mem_flatMap.1 (once e o).zero H m) (by
      rw [Mix.Sizes.known, if_pos B.mix, e]
      exact holds_all.2 (forall_mem_cons.2 ⟨(x.of_all (.head _)).of_all (.tail _ (.tail _ (mem_map.2 ⟨i, mem_range.2 lt, rfl⟩))),
        forall_mem_singleton.2 (((y.of_all (.head _)).of_all (.head _)).of_all (.tail _ (mem_map.2 ⟨i, mem_range.2 lt, rfl⟩)))⟩))
  have one {s : Bf16.Site} (h : Mix.Idle.Holds (s.table, s.first, s.entry.idle) W) e (o : Ok e) : Alike s.entry.still (s.bits W e) 0 s.entry.width :=
    fun j _ u => (h e o j (by simpa [Entry.idle] using u)).trans (Entry.idle_at (by simpa using u))
  simp only [Mix.Sizes.homes, forall_mem_flatMap] at all; replace all := all i (mem_range.2 lt)
  simp only [forall_mem_cons, Mix.Home.idles, Mix.Sizes.single, Mix.Sizes.double, Mix.Tenant.idles, flatMap_cons, flatMap_nil, cons_append,
    nil_append, Option.toList, map_cons, map_nil, forall_const] at all
  rcases k with _ | _ | _ | _ | _ <;> cases m <;> simp only [forall_mem_cons]
  · have := all.1 (by simpa [Off] using off)
    exact ⟨⟨nofun, one this.2.2.2.2.2.2.1⟩, ⟨nofun, one this.1⟩, ⟨nofun, one this.2.2.1⟩, ⟨nofun, one this.2.2.2.2.1⟩,
      ⟨nofun, one this.2.2.2.2.2.2.2.2.1⟩, nofun⟩
  · have := all.2.1 (by simpa [Off] using off)
    exact ⟨⟨nofun, one this.1⟩, ⟨nofun, one this.2.2.1⟩, ⟨nofun, one this.2.2.2.2.1⟩, ⟨nofun, one this.2.2.2.2.2.2.1⟩,
      ⟨nofun, one this.2.2.2.2.2.2.2.2.1⟩, ⟨nofun, one this.2.2.2.2.2.2.2.2.2.2.1⟩, nofun⟩
  · have := all.2.2.1 (by simpa [Off] using off)
    exact ⟨⟨nofun, one this.1⟩, ⟨nofun, one this.2.2.1⟩, ⟨nofun, one this.2.2.2.2.1⟩, ⟨nofun, one this.2.2.2.2.2.2.1⟩, nofun⟩
  · have := all.2.2.2.1 (by simpa [Off] using off)
    exact ⟨⟨nofun, one this.1⟩, ⟨nofun, one this.2.2.1⟩, nofun⟩
variable [Setting]
def Housing (i : ℕ) (x : Both) : Prop := ∀ l ∈ tenantSites i, AllHomed s!"layer{i}" l x
/-- Its sum is 0, and its planes are idle. -/
def Rests (y : Site.V) (θ : Tabs F) : Prop := y.entry.shape ≠ .logistic ∧ ∀ η, InRange η →
  y.S.rat θ η = 0 ∧ y.table.Whole θ η ∧ Alike y.entry.still (y.bits θ η) 0 y.entry.width
/-- **The sites that take a side** lie on the tables of their names, and rest if their side is off. -/
def Homes (all : List Site.V) (w : Tensors) (θ : Tabs F) : Prop := ∀ i < M.frame.layers, ∀ k l, (tenantSites i)[k]? = some l → ∀ s ∈ l, ∃ y ∈ all,
  y.table.table.name = s!"{s!"layer{i}"}/{s.table.table.key}" ∧ (y.entry = s.entry ∧ y.first = s.first ∧ y.table.table.width = s.width) ∧
  (Off w (2 * i + k / 2) (k % 2) → Rests y θ)
theorem homes {D all} {x : Both} (G : Grounded whole M.sizes D x.W) (small : ∀ n l, n.kind ≠ .long → 2 * |x.W n l| < Spec.prime)
    (e : mix.exact.Hold x.W) (m : mix.more.Hold x.W) (h : ∀ i < M.frame.layers, Housing i x) (sites : ∀ y, x.lodged y → y ∈ all ∧ y.Good ∧
      ∀ η, InRange η → y.table.Whole x.θ η ∧ y.Gridded x.θ η ∧ y.At x.θ true η) : Homes all x.W.weights x.θ := fun i lt k l u s v => by
  obtain ⟨y, D, g, A, _, a, n, S, p⟩ := h i lt l (mem_of_getElem? u) s v; obtain ⟨b, c, d⟩ := sites y a
  refine ⟨y, b, n, ⟨S.same.1, S.same.2.1, S.same.2.2.1⟩, fun off => ?_⟩
  obtain ⟨q, r⟩ := idle_world G small e m lt u off s v; rw [← S.same.1] at q r
  refine ⟨q, fun η i => ?_⟩
  obtain ⟨ε, j⟩ := S.valid.env i; obtain ⟨w, f, t⟩ := d η i
  have al : Alike y.entry.still (y.bits x.θ η) 0 y.entry.width := fun k a b =>
    ((S.alike p j).2 k a (S.same.1 ▸ b)).trans (r ε j.ok k a b)
  exact ⟨Entry.still_sum (S.same.1 ▸ S.entry) q al f (c.psi.2.2 _ η i w ▸ t.1), w, al⟩
end Readable.Direct.Dy.Mixed
