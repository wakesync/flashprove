-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CompleteCube.lean: a sum of small degree in each of several coins has coefficients. -/
import KL.Plan
import KL.Zero
namespace KL
open Finset Function Polynomial
variable {F : Type} [Field F] {σ : Leaves F} {e : Env} {D : ℕ}
def Shallow (d : ℕ) (f : F → F) : Prop := ∃ P : F[X], P.natDegree ≤ d ∧ ∀ x, f x = P.eval x
theorem Shallow.const {d} (a : F) : Shallow d fun _ => a := ⟨C a, by simp, by simp⟩
theorem Shallow.add {d} {f g : F → F} : Shallow d f → Shallow d g → Shallow d fun x => f x + g x
  | ⟨P, a, b⟩, ⟨Q, c, e⟩ => ⟨P + Q, natDegree_add_le_of_degree_le a c, by simp [b, e]⟩
theorem Shallow.mul {d d'} {f g : F → F} : Shallow d f → Shallow d' g → Shallow (d + d') fun x => f x * g x
  | ⟨P, a, b⟩, ⟨Q, c, e⟩ => ⟨P * Q, natDegree_mul_le.trans (add_le_add a c), by simp [b, e]⟩
theorem Shallow.over {d} {f : F → Env → F} (h : ∀ e, Shallow d (f · e)) : ∀ bs e, Shallow d fun x => sumOver bs (f x) e
  | [], e => h e
  | b :: bs, e => by
    simp only [sumOver]
    induction b.top + 1 with
    | zero => exact .const _
    | succ n ih => simpa only [sum_range_succ] using ih.add (Shallow.over h bs _)
theorem small_cube {k ts} (h : ∀ t ∈ ts, ((Term.fs t).map (·.1.degIn k)).sum ≤ D) : ∀ ks ρ, k ∉ ks → Shallow D fun x => cube ks (sumT σ e ts) (update ρ k fun _ => x)
  | j :: ks, ρ, out => by
    rw [List.mem_cons, not_or] at out
    simpa only [cube, update_comm out.1] using (small_cube h ks _ out.2).add (small_cube h ks _ out.2)
  | [], ρ, _ => by
    induction ts with
    | nil => exact .const _
    | cons t ts ih =>
      simp only [cube, sumT_cons]
      refine Shallow.add (((Shallow.const (d := 0) _).mul (Shallow.over (d := (t.fs.map (·.1.degIn k)).sum) (fun e => ?_) _ _)).imp fun _ => .imp_left (·.trans (by simpa using h t (.head _)))) (ih fun t a => h t (.tail _ a))
      induction t.fs with
      | nil => exact .const _
      | cons f fs ih =>
        simp only [prodF_cons, List.map_cons, List.sum_cons]
        refine Shallow.mul ?_ ih
        cases f.1 <;> simp only [Head.val, Head.degIn, update_apply] <;> (try split_ifs) <;> try exact .const _
        exacts [⟨X, by simp, by simp⟩, ⟨X ^ _, natDegree_X_pow_le _, by simp⟩, ⟨X, by simp, by simp⟩, ⟨1 - X, by compute_degree, by simp⟩]
theorem cube_poly {v : ℕ → F} (inj : Set.InjOn v (range (D + 1))) (f : Coins F → F) : ∀ ks : List Name, ks.Nodup →
    (∀ k ∈ ks, ∀ ρ, f ρ = f (update ρ k fun _ => ρ k 0) ∧ Shallow D fun x => f (update ρ k fun _ => x)) →
    ∀ ρ : Coins F, ∃ a : ℕ → F, ∀ x : Coins F, f (fun k => if k ∈ ks then x k else ρ k) = ∑ i ∈ range ((D + 1) ^ ks.length), a i * prodF σ x (powers D ks i) e
  | [], _, _, ρ => ⟨fun _ => f ρ, by simp [powers]⟩
  | k :: ks, apart, h, ρ => by
    classical
    rw [List.nodup_cons] at apart
    choose a ha using fun s => cube_poly inj f ks apart.2 (fun j m => h j (.tail _ m)) (update ρ k fun _ => v s)
    refine ⟨fun i => ∑ s ∈ range (D + 1), (Lagrange.basis (range (D + 1)) v s).coeff (i % (D + 1)) * a s (i / (D + 1)), fun x => ?_⟩
    obtain ⟨first, P, low, hP⟩ := h k (.head _) fun j => if j ∈ k :: ks then x j else ρ j
    have at' s : P.eval (v s) = _ := (hP _).symm.trans ((congrArg f (funext fun j => by by_cases g : j = k <;> simp [g, apart.1])).trans (ha s x))
    rw [first.trans (hP _), Lagrange.eq_interpolate inj (f := P) (degree_le_natDegree.trans_lt (by rw [card_range]; exact_mod_cast Nat.lt_succ_of_le low)), Lagrange.interpolate_apply, eval_finsetSum,
      List.length_cons, pow_succ, sum_range_mul, if_pos List.mem_cons_self]
    simp only [sum_mul]
    rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
    refine sum_congr rfl fun s hs => ?_
    rw [eval_mul, eval_C, at', eval_eq_sum_range' (n := D + 1) (by rw [Lagrange.natDegree_basis inj hs]; simp), sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    simp only [powers, prodF_cons, val_coin, Nat.mul_add_mod, Nat.mul_add_div D.succ_pos, Nat.mod_eq_of_lt (mem_range.1 hj), Nat.div_eq_of_lt (mem_range.1 hj), add_zero]; ring
theorem powers_val {σ' e' ρ} : ∀ ks i, prodF σ ρ (powers D ks i) e = prodF σ' ρ (powers D ks i) e' | [], _ => rfl | _ :: ks, _ => by simp only [powers, prodF_cons, val_coin]; rw [powers_val ks]
theorem powers_names {k} : ∀ {ks i}, (∃ f ∈ powers D ks i, k ∈ f.1.names) → k ∈ ks
  | _ :: _, _, ⟨_, .head _, h⟩ => List.mem_singleton.1 h ▸ .head _ | _ :: _, _, ⟨_, .tail _ m, h⟩ => .tail _ (powers_names ⟨_, m, h⟩)
end KL
