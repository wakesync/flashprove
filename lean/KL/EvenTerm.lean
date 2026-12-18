-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvenTerm.lean: axes cut anew, tidy factors and collected terms, all of the same value. -/
import KL.Algebra
set_option linter.unusedSectionVars false
namespace KL.Even
open Finset Function
variable {F : Type} [CommRing F] {σ : Leaves F} {ρ : Coins F} {e : Env}

/-! ## Digits -/
def digits : List Var → ℕ → List ℕ
  | [], _ => []
  | _ :: vs, x => x / volume (tops vs) :: digits vs (x % volume (tops vs))
theorem radix_cons (v : Var) (vs) : (radix (v :: vs)).val e = volume (tops vs) * e v + (radix vs).val e := by simp
theorem digits_radix (he : Ok e) : ∀ vs, digits vs ((radix vs).val e) = vs.map e
  | [] => rfl
  | v :: vs => by
    have := radix_lt he vs
    rw [digits, radix_cons, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, digits_radix he vs]; rfl
theorem vars_radix : ∀ vs, (radix vs).vars = vs
  | [] => rfl
  | v :: vs => congrArg (v :: ·) (vars_radix vs)
theorem exists_radix : ∀ {vs : List Var}, vs.Nodup → ∀ x < volume (tops vs), ∀ e, Ok e → ∃ e', Ok e' ∧ (radix vs).val e' = x ∧ ∀ v ∉ vs, e' v = e v
  | [], _, x, hx, e, he => ⟨e, he, by simp [volume, tops] at hx; simp [radix, hx], fun _ _ => rfl⟩
  | v :: vs, h, x, hx, e, he => by
    have p := volume_pos (tops vs)
    have : x / volume (tops vs) ≤ v.top := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by simpa [volume, tops, mul_comm] using hx))
    obtain ⟨e', a, b, c⟩ := exists_radix (List.nodup_cons.1 h).2 _ (Nat.mod_lt x p) _ (he.update this)
    refine ⟨e', a, ?_, fun u hu => ?_⟩
    · rw [radix_cons, b, c v (List.nodup_cons.1 h).1, update_self, Nat.div_add_mod]
    · rw [c u (by simp_all), update_of_ne (by simp_all)]
theorem sum_radix {f : Env → F} : ∀ {vs : List Var}, vs.Nodup → ∀ (g : ℕ → F) (e : Env), (∀ x, (∀ u ∉ vs, x u = e u) → f x = g ((radix vs).val x)) →
    sumOver vs f e = ∑ i ∈ range (volume (tops vs)), g i
  | [], _, g, e, h => by simpa [sumOver, volume, tops, radix] using h e fun _ _ => rfl
  | v :: vs, hn, g, e, h => by
    rw [sumOver_cons, show volume (tops (v :: vs)) = (v.top + 1) * volume (tops vs) from rfl, sum_range_mul]
    refine sum_congr rfl fun i _ => sum_radix (List.nodup_cons.1 hn).2 (fun j => g (volume (tops vs) * i + j)) _ fun x hx => ?_
    rw [h x fun u hu => by rw [hx u (by simp_all), update_of_ne (by simp_all)], radix_cons, hx v (List.nodup_cons.1 hn).1, update_self]

/-! ## Free axes take affine values, and each bound one becomes a run of new ones -/
def re (s : Var → Aff) (cut : Var → List Var) (t : Term) : Option Term :=
  if t.bound = [] then some ⟨t.coef, [], subAll s t.fs⟩ else let new := t.bound.flatMap cut
  if new.Nodup ∧ (∀ v ∈ t.bound, volume (tops (cut v)) = v.top + 1) ∧ ∀ u ∈ t.vars, u ∈ t.bound ∨ ∀ v ∈ (s u).vars, v ∉ new
  then some ⟨t.coef, new, subAll (fun u => if u ∈ t.bound then radix (cut u) else s u) t.fs⟩ else none
theorem re_val {s cut} {t t' : Term} (h : re s cut t = some t') (e : Env) : t'.val σ ρ e = t.val σ ρ fun u => (s u).val e := by
  unfold re at h
  split_ifs at h with h0
  · cases h; simp [Term.val, h0, sumOver, prodF_sub]
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := h
  suffices ∀ bs : List Var, bs ⊆ t.bound → ∀ e e' : Env, (∀ u ∈ t.vars, u ∉ bs → e' u = (if u ∈ t.bound then radix (cut u) else s u).val e) →
      sumOver (bs.flatMap cut) (prodF σ ρ (subAll (fun u => if u ∈ t.bound then radix (cut u) else s u) t.fs)) e = sumOver bs (prodF σ ρ t.fs) e' from
    congrArg _ (this _ (fun _ h => h) e _ fun _ _ hu => by rw [if_neg hu])
  obtain ⟨n1, n2⟩ := List.nodup_flatMap.1 h1
  intro bs; induction bs with
  | nil => exact fun _ e e' he => (prodF_sub ..).trans (prodF_env _ fun v hv => (he v hv (by simp)).symm)
  | cons w bs ih =>
    intro hb e e' he
    have hw := hb List.mem_cons_self
    rw [List.flatMap_cons, sumOver_append, sumOver_cons, ← h2 w hw]
    refine sum_radix (n1 w hw) (fun i => sumOver bs (prodF σ ρ t.fs) (update e' w i)) _ fun x hx => ih (fun w hw => hb (by simp [hw])) _ _ fun u hu hub => ?_
    by_cases huw : u = w
    · subst huw; simp [hw]
    · rw [update_of_ne huw, he u hu (by simp [huw, hub])]
      refine Aff.congr _ fun v hv => (hx v fun hc => ?_).symm
      split_ifs at hv with hu'
      · exact (haveI : Std.Symm (onFun List.Disjoint cut) := ⟨fun _ _ h => List.disjoint_symm h⟩; n2.forall hu' hw huw) (by rwa [vars_radix] at hv) hc
      · exact (h3 u hu).resolve_left hu' v hv (List.mem_flatMap.2 ⟨w, hw, hc⟩)
theorem re_var {cut} {t t' : Term} (h : re var cut t = some t') : t'.val σ ρ e = t.val σ ρ e := by simpa using re_val (σ := σ) (ρ := ρ) h e
theorem sumT_mapM {g : Term → Option Term} {e' : Env} (hg : ∀ t t', g t = some t' → t'.val σ ρ e' = t.val σ ρ e) :
    ∀ {ts us : List Term}, ts.mapM g = some us → sumT σ e' us ρ = sumT σ e ts ρ
  | [], _, h => by cases h; rfl
  | t :: ts, _, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rw [sumT_cons, sumT_cons, hg _ _ ha, sumT_mapM hg hb]

/-! ## Tidy factors -/
def put (m : ℕ × Var) : List (ℕ × Var) → List (ℕ × Var)
  | [] => [m]
  | n :: l => if m.2.name < n.2.name then m :: n :: l else if m.2 = n.2 then (m.1 + n.1, n.2) :: l else
      if m.2.name = n.2.name ∧ m.2.top < n.2.top then m :: n :: l else n :: put m l
def tidyA (a : Aff) : Aff := ⟨a.c, a.ms.foldr (fun m l => if m.1 = 0 then l else put m l) []⟩
theorem tidyA_val (a : Aff) : (tidyA a).val e = a.val e := by
  have p (m l) : ((put m l).map fun m => m.1 * e m.2).sum = m.1 * e m.2 + (l.map fun m => m.1 * e m.2).sum := by
    induction l with
    | nil => simp [put]
    | cons n l ih => unfold put; split_ifs with a b <;> simp [*, add_mul, add_assoc, add_left_comm]
  obtain ⟨c, ms⟩ := a
  simp only [tidyA, Aff.val, add_right_inj]
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [List.foldr_cons]; split_ifs with h <;> simp [*]
def mix (a b : UInt64) : UInt64 := let x : UInt64 := ((a + 1) * 0xD6E8FEB86659FD93 ^^^ (b + 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9; (x ^^^ (x >>> (29 : UInt64))) * 0x94D049BB133111EB + (a >>> (7 : UInt64))
def hashV (v : Var) : UInt64 := mix v.top.toUInt64 v.name.toUInt64
def hashA (a : Aff) : UInt64 := a.ms.foldl (fun h m => mix (mix h m.1.toUInt64) (hashV m.2)) a.c.toUInt64
def hashH : Head → UInt64 | .leaf i => i.toUInt64 + 2 | _ => 1
def hashF (f : Factor) : UInt64 := f.2.foldl (fun h a => mix h (hashA a)) (hashH f.1)
def tidyF (f : Factor) : Factor := match f with
  | (.tie n, [a, b]) => let a := tidyA a; let b := tidyA b; if hashA a ≤ hashA b then (.tie n, [a, b]) else (.tie n, [b, a])
  | f => (f.1, f.2.map tidyA)
theorem tidyF_val (f : Factor) : (tidyF f).1.val σ ρ ((tidyF f).2.map (Aff.val e)) = f.1.val σ ρ (f.2.map (Aff.val e)) := by
  unfold tidyF; split
  · dsimp only; split_ifs <;> simp [Head.val, tidyA_val, eq_comm]
  · simp [comp_def, tidyA_val]
def sorted {α : Type} (key : α → UInt64) : List α → List α
  | [a] => [a]
  | [a, b] => if key a ≤ key b then [a, b] else [b, a]
  | l => ((l.map fun a => (key a, a)).mergeSort fun a b => a.1 ≤ b.1).map (·.2)
theorem sorted_perm {α : Type} (key : α → UInt64) (l : List α) : (sorted key l).Perm l := by
  unfold sorted; split
  · rfl
  · split_ifs; exacts [.rfl, .swap ..]
  · simpa [comp_def] using (List.mergeSort_perm (l.map fun a => (key a, a)) fun a b => a.1 ≤ b.1).map (·.2)
theorem prodF_tidy (fs : List Factor) : prodF σ ρ (fs.map tidyF) = prodF σ ρ fs := funext fun e => by simp [prodF, comp_def, tidyF_val]
def tidy (t : Term) : Term := ⟨t.coef, sorted hashV t.bound, sorted hashF (t.fs.map tidyF)⟩
theorem tidy_val (t : Term) : (tidy t).val σ ρ e = t.val σ ρ e := by
  simp only [tidy, Term.val, sumOver_perm _ (sorted_perm _ _), ← prodF_tidy t.fs]
  congr 2; exact funext fun e => prodF_perm (sorted_perm _ _)

/-! ## Like terms add up -/
def hashT (t : Term) : UInt64 := t.fs.foldl (fun h f => mix h (hashF f)) (t.bound.foldl (fun h v => mix h (hashV v)) 3)
def emit (p : ℕ) (t : Term) (acc : List Term) : List Term :=
  let c := if t.coef.natAbs < 2 ^ 62 then t.coef else t.coef.bmod p; if c = 0 then acc else ⟨c, t.bound, t.fs⟩ :: acc
def gather (p : ℕ) (t : Term) (acc : List Term) : List Term → List Term
  | [] => emit p t acc
  | u :: us => if u.fs = t.fs ∧ u.bound = t.bound then gather p ⟨t.coef + u.coef, t.bound, t.fs⟩ acc us else gather p u (emit p t acc) us
def collect (p : ℕ) (ts : List Term) : List Term := gather p ⟨0, [], []⟩ [] (sorted hashT ts)
theorem collect_val {p : ℕ} {σ : Leaves (ZMod p)} {ρ} (ts : List Term) : sumT σ e (collect p ts) ρ = sumT σ e ts ρ := by
  have a (t acc) : sumT σ e (emit p t acc) ρ = t.val σ ρ e + sumT σ e acc ρ := by
    have : (((if t.coef.natAbs < 2 ^ 62 then t.coef else t.coef.bmod p : ℤ)) : ZMod p) = t.coef := by
      split_ifs; rfl; exact (ZMod.intCast_eq_intCast_iff' ..).2 Int.bmod_emod
    unfold emit; dsimp only; generalize (if t.coef.natAbs < 2 ^ 62 then t.coef else t.coef.bmod p) = c at *
    split_ifs with h
    · simp [Term.val, ← this, h]
    · simp [Term.val, this]
  have b (us : List Term) : ∀ t acc, sumT σ e (gather p t acc us) ρ = t.val σ ρ e + sumT σ e acc ρ + sumT σ e us ρ := by
    induction us with
    | nil => simp [gather, a]
    | cons u us ih => intro t acc; unfold gather; split_ifs with h <;> simp [Term.val, *] <;> ring
  simp [collect, b, sumT_perm (sorted_perm _ _)]
end KL.Even
