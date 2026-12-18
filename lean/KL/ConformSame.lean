-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums that carry the proof that they equal a first sum. All rewriting goes through the few steps of this page. -/
import KL.Algebra
import KL.RunGoOk
namespace Readable.Conform
open KL Function Finset

/-- Where sums are taken: modulo p, in the binary field, modulo the number in array q, in the rationals,
in the field of 2 ^ 127 elements, or in its exponents. -/
inductive Field | prime | binary | residue (q : ℕ) | exact | third | exponents
deriving DecidableEq, Hashable, Inhabited
def Field.modulus : Field → ℕ
  | .prime => 340282366920938463463374607393113505793 | .binary | .third => 2 | .exponents => 2 ^ 127 - 1 | _ => 0
/-- Array 6 is a half, and array 5 is two. -/
def Field.dyadic : Field → Bool | .residue _ | .exact => true | _ => false
def Field.two (f : Field) : Bool := f.dyadic ∨ f = .exponents
def Field.defines : Field → Bool | .exact | .exponents => false | _ => true
/-- The array id has the entries that the body gives. Some fields only keep a sum. -/
structure Rule where
  id : ℕ
  params : List Var
  body : List KL.Term
  field : Field
deriving Inhabited
/-- What may be used: the rules of one field before a place, and its characteristic. -/
structure Scope where
  rules : Array Rule
  before : ℕ
  field : Field
def Rule.Holds {F : Type} [CommRing F] (σ : Leaves F) (ρ : Coins F) (r : Rule) : Prop :=
  r.field.defines → ∀ e, Ok e → σ r.id (r.params.map e) = sumT σ e r.body ρ
def Scope.Holds {F : Type} [CommRing F] (S : Scope) (σ : Leaves F) (ρ : Coins F) : Prop :=
  ((S.field.modulus : F) = 0 ∧ (S.field.two → ∀ l, σ 5 l = 2) ∧ (S.field.dyadic → ∀ l, 2 * σ 6 l = 1)) ∧
    ∀ i < S.before, ∀ r ∈ S.rules[i]?, r.field = S.field → r.Holds σ ρ
def Same (S : Scope) (a b : List KL.Term) : Prop :=
  ∀ (F : Type) [CommRing F] (σ : Leaves F) (ρ : Coins F), S.Holds σ ρ → ∀ e, Ok e → sumT σ e a ρ = sumT σ e b ρ
abbrev Sum (S : Scope) (first : List KL.Term) := {ts // Same S ts first}
abbrev Cell (S : Scope) (first : KL.Term) := {t // Same S [t] [first]}

variable {S : Scope} {first : KL.Term} {a b c d : List KL.Term}
theorem Same.refl : Same S a a := fun _ _ _ _ _ _ _ => rfl
theorem Same.trans (h : Same S a b) (k : Same S b c) : Same S a c := fun F _ σ ρ m e o => (h F σ ρ m e o).trans (k F σ ρ m e o)
theorem Same.append (h : Same S a b) (k : Same S c d) : Same S (a ++ c) (b ++ d) := fun F _ σ ρ m e o => by
  rw [sumT_append, sumT_append, h F σ ρ m e o, k F σ ρ m e o]
theorem Same.perm (h : a.Perm b) : Same S a b := fun _ _ _ _ _ _ _ => sumT_perm h

/-- The bound variables are named n, n + 1, ... -/
def numbered (n : ℕ) (t : KL.Term) : KL.Term := let new (u : Var) : Var := ⟨u.top, n + t.bound.idxOf u⟩
  ⟨t.coef, t.bound.map new, subAll (fun u => var (if u ∈ t.bound then new u else u)) t.fs⟩
theorem numbered_val {F : Type} [CommRing F] {σ : Leaves F} {ρ} {t : KL.Term} {n} (h : ∀ u ∈ t.free, u.name < n) (e : Env) :
    (numbered n t).val σ ρ e = t.val σ ρ e := by
  let new (u : Var) : Var := ⟨u.top, n + t.bound.idxOf u⟩
  suffices ∀ bs : List Var, bs ⊆ t.bound → ∀ e e' : Env, (∀ u ∈ t.vars, u ∉ bs → e' u = e (if u ∈ t.bound then new u else u)) →
      sumOver (bs.map new) (prodF σ ρ (subAll (fun u => var (if u ∈ t.bound then new u else u)) t.fs)) e =
        sumOver bs (prodF σ ρ t.fs) e' from congrArg (_ * ·) (this _ (fun _ h => h) e _ fun _ _ hu => by rw [if_neg hu])
  intro bs; induction bs with
  | nil => exact fun _ e e' he => (prodF_sub ..).trans (prodF_env _ fun v hv => by rw [he v hv (by simp), val_var])
  | cons w bs ih =>
    refine fun hb e e' he => sum_congr rfl fun i _ => ih (fun w hw => hb (by simp [hw])) _ _ fun u hu hub => ?_
    have hw := hb List.mem_cons_self
    by_cases huw : u = w
    · subst huw; simp [hw]
    rw [update_of_ne huw, he u hu (by simp [huw, hub]), update_of_ne]
    split_ifs with hu'
    · exact fun x => huw ((List.idxOf_inj hu').1 (by simpa [new] using congrArg Var.name x))
    · intro x; have := h u (Term.mem_free.2 ⟨hu, hu'⟩); rw [x] at this; simp [new] at this

/-- Each variable once, the heaviest first. -/
def plain (a : Aff) : Aff := match a.ms with
  | [] => a
  | [m] => if m.1 = 0 ∨ m.2.top = 0 then a.norm else a
  | _ => ⟨a.c, a.norm.ms.mergeSort fun m n =>
      n.1 < m.1 ∨ n.1 = m.1 ∧ (m.2.name < n.2.name ∨ m.2.name = n.2.name ∧ m.2.top ≤ n.2.top)⟩
theorem plain_val {e} (o : Ok e) (a : Aff) : (plain a).val e = a.val e := by
  unfold plain; split; rfl; split; exact Run.norm_val o a; rfl
  rw [← Run.norm_val o a]; exact congrArg (a.c + ·) ((List.mergeSort_perm ..).map _).sum_eq
def turned (flip : Aff → Aff → Bool) : Factor → Factor
  | f@(.tie n, [a, b]) => if flip a b then (.tie n, [b, a]) else f
  | f => f

namespace Cell
variable (x : Cell S first)
def start (t : KL.Term) : Cell S t := ⟨t, .refl⟩
def sum : Sum S [first] := ⟨[x.1], x.2⟩
/-- A rewrite of the kernel. -/
def rewrite (r : Rw) : Option (Sum S [first]) := match h : r.apply x.1 with
  | some ts => some ⟨ts, .trans (fun _ _ _ _ _ _ o => by simpa using Rw.sound h o) x.2⟩
  | none => none
def rw (r : Rw) : Option (Cell S first) := match x.rewrite r with
  | some ⟨[t], h⟩ => some ⟨t, h⟩
  | _ => none
def number (n : ℕ) : Option (Cell S first) := if h : ∀ u ∈ x.1.free, u.name < n then
  some ⟨numbered n x.1, .trans (fun _ _ _ _ _ e _ => by simpa using numbered_val h e) x.2⟩ else none
/-- Other factors with the same product. -/
def factors (fs : List Factor) (h : ∀ (F : Type) [CommRing F] (σ : Leaves F) ρ e, Ok e → prodF σ ρ fs e = prodF σ ρ x.1.fs e) :
    Cell S first := ⟨{ x.1 with fs }, .trans (fun F _ σ ρ _ _ o => by simpa using x.1.val_fs o (h F σ ρ)) x.2⟩
def tidy : Cell S first := x.factors (x.1.fs.map fun f => (f.1, f.2.map plain)) fun _ _ _ _ _ o => by
  simp [prodF, comp_def, plain_val o]
def turn (flip : Aff → Aff → Bool) : Cell S first := x.factors (x.1.fs.map (turned flip)) fun _ _ _ _ _ _ => by
  rw [prodF, List.map_map]; refine congrArg _ (List.map_congr_left fun f _ => ?_)
  simp only [comp, turned]; split; swap; rfl
  split <;> simp [eq_comm]
def sort (key : Factor → UInt64) : Cell S first :=
  x.factors (((x.1.fs.map fun f => (key f, f)).mergeSort (·.1 ≤ ·.1)).map (·.2)) fun _ _ _ _ _ _ => by
    rw [prodF_perm ((List.mergeSort_perm ..).map _)]; simp [comp_def]
/-- Factor i goes to the front. -/
def front (i : ℕ) : Cell S first := match h : pull i x.1.fs with
  | some q => x.factors (q.1 :: q.2) fun _ _ _ _ _ _ => prodF_perm (pull_perm h).symm
  | none => x
/-- A bit that is always 0 is bit 0 of 0. -/
def unset : Option (Cell S first) := match h : x.1.fs with
  | (.bit k b, [a]) :: fs => if c : a.c / 2 ^ b = a.most / 2 ^ b ∧ a.c / 2 ^ b % 2 = 0 then
      some (x.factors ((.bit k 0, [num 0]) :: fs) fun _ _ _ _ e o => by
        have : a.val e / 2 ^ b = a.c / 2 ^ b :=
          le_antisymm (c.1 ▸ Nat.div_le_div_right (a.val_le o)) (Nat.div_le_div_right (a.c_le e))
        simp [h, this, c.2]) else none
  | _ => none
def bind (bound : List Var) : Cell S first := if h : bound.Perm x.1.bound then
  ⟨{ x.1 with bound }, .trans (fun _ _ _ _ _ _ _ => by simp [Term.val, sumOver_perm _ h]) x.2⟩ else x
/-- The coefficient modulo the characteristic. -/
def reduce : Cell S first := ⟨{ x.1 with coef := x.1.coef.bmod S.field.modulus }, .trans (fun F _ σ ρ m e _ => by
  have : ((x.1.coef.bmod S.field.modulus : ℤ) : F) = x.1.coef := by
    conv_rhs => rw [← Int.bmod_add_bdiv x.1.coef S.field.modulus]
    simp [m.1.1]
  simp [Term.val, this]) x.2⟩
/-- A power 0 is 1; constant powers of two go into the coefficient, and a half takes k twos out of it. -/
def twos (k : ℕ) : Option (Cell S first) := match h : x.1.fs with
  | (.power a, ⟨c, ms⟩ :: as) :: fs => let new (coef : ℤ) : KL.Term := ⟨coef, x.1.bound, (.power a, ⟨c - k, ms⟩ :: as) :: fs⟩
    have apart {F : Type} [CommRing F] (σ : Leaves F) (ρ e y) (le : k ≤ c) (all : ∀ l, σ a l = y) :
        x.1.val σ ρ e = y ^ k * (new x.1.coef).val σ ρ e := by
      simp only [Term.val, new, h, mul_left_comm (y ^ k), ← sumOver_mul]
      congr; funext e; simp [all, Aff.val, ← mul_assoc, ← pow_add, ← add_assoc, le]
    if z : c = 0 ∧ ms = [] then some (x.factors fs fun _ _ _ _ _ _ => by simp [h, z, Aff.val]) else
    if d : S.field.two ∧ 0 < k ∧ k ≤ c ∧ a = 5 then some ⟨new (2 ^ k * x.1.coef), .trans (fun _ _ σ ρ m e _ => by
      simp only [sumT_cons, apart σ ρ e 2 d.2.2.1 fun l => d.2.2.2 ▸ m.1.2.1 d.1 l]; simp [Term.val, new, mul_assoc]) x.2⟩ else
    if d : S.field.dyadic ∧ 0 < k ∧ k ≤ c ∧ a = 6 ∧ 2 ^ k * (x.1.coef / 2 ^ k) = x.1.coef then
      some ⟨new (x.1.coef / 2 ^ k), .trans (fun F _ σ ρ m e _ => by
        have half := m.1.2.2 d.1
        have : (σ 6 [] ^ k * x.1.coef : F) = (x.1.coef / 2 ^ k : ℤ) := by
          conv_lhs => rw [← d.2.2.2.2]
          push_cast; rw [← mul_assoc, ← mul_pow, mul_comm _ 2, half, one_pow, one_mul]
        simp only [sumT_cons, apart σ ρ e (σ 6 []) d.2.2.1 fun l => by
          rw [d.2.2.2.1]; linear_combination σ 6 [] * half l - σ 6 l * half []]
        simp only [Term.val, new, ← mul_assoc, this]) x.2⟩ else none
  | _ => none
/-- The first factor gives way to the body of rule i. Bound variables move up by n. -/
def unfold (i n : ℕ) : Option (Sum S [first]) := match hr : S.rules[i]?, hf : x.1.fs with
  | some r, (.leaf id, as) :: rest => let ps := r.params.zip as; let around : KL.Term := ⟨x.1.coef, x.1.bound, rest⟩
    if h : (i < S.before ∧ (r.field = S.field ∧ r.field.defines) ∧ id = r.id ∧ r.params.map (subBy ps) = as) ∧
        (∀ q ∈ ps, q.2.most ≤ q.1.top) ∧
        (∀ v ∈ around.vars, v.name < n) ∧ ∀ t ∈ r.body, ∀ u ∈ t.free, ∀ v ∈ (subBy ps u).vars, v.name < n then
      some ⟨(r.body.map (Term.inst ps n)).map around.inside, .trans (fun F _ σ ρ m e o => by
        obtain ⟨⟨h1, h2, rfl, h4⟩, h5, h6, h7⟩ := h
        rw [sumT_inside _ _ fun t ht v hv hv' => ?_, sumT_cons, sumT_nil, add_zero, Term.val, hf]
        · refine congrArg _ (sumOver_congr _ o fun e o _ => ?_)
          rw [sumT_inst _ h7, ← m.2 i h1 r hr h2.1 h2.2 _ (subBy_ok h5 o), prodF_cons, mul_comm]
          conv_rhs => rw [← h4]
          simp [around, comp_def]
        · obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
          obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv'
          simpa [moved] using h6 _ hv) x.2⟩ else none
  | _, _ => none
end Cell

/-- Rewrites each term as long as a step is found. -/
def rewriteAll (step : ∀ t, Sum S [t] ⊕ Cell S t) : ℕ → List KL.Term → List KL.Term → List KL.Term
  | 0, todo, done => todo ++ done
  | _, [], done => done
  | n + 1, t :: ts, done => match step t with
    | .inl r => rewriteAll step n (r.1 ++ ts) done
    | .inr u => rewriteAll step n ts (u.1 :: done)
theorem rewriteAll_same {step : ∀ t, Sum S [t] ⊕ Cell S t} : ∀ {n todo done}, Same S (rewriteAll step n todo done) (todo ++ done)
  | 0, _, _ => by rw [rewriteAll]; exact .refl
  | _ + 1, [], _ => .refl
  | n + 1, t :: ts, done => by
    rw [rewriteAll]; split
    · rename_i r _; exact rewriteAll_same.trans ((r.2.append .refl).append .refl)
    · rename_i u _; exact rewriteAll_same.trans ((Same.perm List.perm_middle).trans (u.2.append .refl))
/-- Adds up neighbours that differ in their coefficients only. -/
def collect (S : Scope) : List KL.Term → KL.Term → List KL.Term → List KL.Term
  | [], t, done => let t := (Cell.start (S := S) t).reduce.1; if t.coef = 0 then done else t :: done
  | u :: us, t, done => if u.bound = t.bound ∧ u.fs = t.fs then collect S us { t with coef := t.coef + u.coef } done else
      let t := (Cell.start (S := S) t).reduce.1; collect S us u (if t.coef = 0 then done else t :: done)
theorem collect_same : ∀ {us t done}, Same S (collect S us t done) (t :: us ++ done) := by
  have keep (t done) : Same S
      (if (Cell.start (S := S) t).reduce.1.coef = 0 then done else (Cell.start (S := S) t).reduce.1 :: done)
      (t :: done) := by
    refine .trans ?_ ((Cell.start t).reduce.2.append .refl)
    split; swap; exact .refl
    rename_i h; exact fun _ _ _ _ _ _ _ => by simp [Term.val, h]
  intro us; induction us with
  | nil => exact keep _ _
  | cons u us ih =>
    intro t done; rw [collect]; split
    · rename_i h; exact ih.trans fun _ _ _ _ _ _ _ => by simp [Term.val, h.1, h.2, add_mul, add_assoc]
    · exact ih.trans (((Same.refl (a := u :: us)).append (keep t done)).trans (.perm List.perm_middle))
/-- All terms rewritten, sorted by a key and added up. -/
def Sum.settle (x : Sum S a) (step : ∀ t, Sum S [t] ⊕ Cell S t) (key : KL.Term → UInt64) (fuel : ℕ) : Sum S a :=
  let l := ((rewriteAll step fuel x.1 []).map fun t => (key t, t)).mergeSort (·.1 ≤ ·.1)
  ⟨collect S (l.map (·.2)) ⟨0, [], []⟩ [], collect_same.trans (.trans (b := rewriteAll step fuel x.1 []) (fun _ _ _ _ _ _ _ => by
    rw [List.append_nil, sumT_cons, sumT_perm ((List.mergeSort_perm ..).map _)]; simp [comp_def])
    (rewriteAll_same.trans (by simpa using x.2)))⟩
end Readable.Conform
