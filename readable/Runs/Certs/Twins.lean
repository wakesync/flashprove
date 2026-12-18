-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The checker of distance certificates (KL/DistCk*) in a form that Lean's kernel evaluates. -/
import KL.DistCk
import KL.DistLaw
namespace Certs
open KL.Dist Cube2.Ck Counting.Cert.Dk
open Cube2.Ck.V hiding nrm upk pw ent
noncomputable section

/-! ## Powers -/
def pwBy (mul : ℕ → ℕ → ℕ) (one fuel : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun _ _ => one) (fun _ ih a n => Bool.rec
  (fy (mul a a) fun b => fy (n >>. ♮1) fun h => Bool.rec (ih b h) (mul (ih b h) a) (Nat.beq (n %. ♮2) ♮1)) a (Nat.beq n ♮1)) fuel
def pwK (a n : ℕ) : ℕ := fy a fun a => fy n fun n => pwBy mul (nrm 1 0) n a n
theorem pwBy_eq {mul pw : ℕ → ℕ → ℕ} {one} (step : ∀ a n, pw a n = if n = 0 then one else if n = 1 then a else
    if n % 2 = 1 then mul (pw (mul a a) (n / 2)) a else pw (mul a a) (n / 2)) (fuel) : ∀ a n, n ≤ fuel → (n = 0 → fuel = 0) → pw a n = pwBy mul one fuel a n := by
  induction fuel with
  | zero => intro a n h _; rw [step, if_pos (by omega)]; rfl
  | succ f ih =>
    intro a n h z
    rw [step, if_neg (by omega)]
    show _ = Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) (pwBy mul one f (mul a a) (n / 2)) (mul (pwBy mul one f (mul a a) (n / 2)) a) (Nat.beq (n % 2) 1)) a (Nat.beq n 1)
    by_cases e : n = 1
    · subst e; rfl
    have b (x y : ℕ) : Nat.beq x y = decide (x = y) := by rw [Bool.eq_iff_iff]; simp
    rw [if_neg e, ← ih _ _ (by omega) (by omega), b, b, decide_eq_false e]; split <;> rename_i g <;> [rw [decide_eq_true g]; rw [decide_eq_false g]]
theorem pwK_eq : pw = pwK := funext₂ fun a n => by rw [pwK, fy_eq', fy_eq']; exact pwBy_eq (fun a n => by rw [pw]) n a n le_rfl id

/-! ## Tables -/
/-- zl, with each entry evaluated; the third argument of f is an entry of a further list. -/
def zk {α : Type} (f : α → ℕ → ℕ → ℕ) (Q : List α) : List ℕ → ℕ → (List ℕ → Bool) → Bool :=
  List.rec (fun _ _ c => c []) (fun q _ ih X x0 c => List.rec (c []) (fun x X _ => fy (f q x x0) fun y => ih X x fun l => c (y :: l)) X) Q
theorem zk_eq {α : Type} {F} (f : α → ℕ → ℕ → ℕ) (g : ℕ → α) (h : ∀ m x x0, f (g (m + 1)) x x0 = F (m + 1) x x0) (X : List ℕ) : ∀ m x0 c,
    zk f ((List.range' (m + 1) X.length).map g) X x0 c = c (zl F X (m + 1) x0) := by
  induction X with
  | nil => intros; rfl
  | cons x X ih => intro m x0 c; rw [zl, ← h]; exact ih (m + 1) x fun l => c (f (g (m + 1)) x x0 :: l)
structure Two where (a b : ℕ)
def tab2 {α : Type} (f g : ℕ → ℕ) (n : ℕ) (k : List Two → α) : α :=
  Nat.rec (motive := fun _ => List Two → α) k (fun i ih acc => fy (f i) fun x => fy (g i) fun y => ih (⟨x, y⟩ :: acc)) n []
theorem tab2_eq {α : Type} (f g : ℕ → ℕ) (n : ℕ) (k : List Two → α) : tab2 f g n k = k ((List.range' 1 n).map fun m => ⟨f (m - 1), g (m - 1)⟩) := by
  have h (n) : ∀ acc, Nat.rec (motive := fun _ => List Two → α) k (fun i ih acc => fy (f i) fun x => fy (g i) fun y => ih (⟨x, y⟩ :: acc)) n acc =
      k (((List.range' 1 n).map fun m => ⟨f (m - 1), g (m - 1)⟩) ++ acc) := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro acc; rw [List.range'_concat, List.map_append, List.append_assoc]; simpa using! ih (⟨f n, g n⟩ :: acc)
  rw [tab2, h, List.append_nil]
def stK (p1 p2 s : ℕ) (q : Two) (x x0 : ℕ) : ℕ := Two.rec (fun a b =>
  fy (p1 *. x +. p2 *. x0) fun y => fy (a *. x +. b *. x0) fun z => Bool.rec ((y >>. s) +. ♮1) ((z >>. s) +. ♮1) (Nat.ble y z)) q
theorem stK_eq (p1 p2 s a b x x0) : stK p1 p2 s ⟨a, b⟩ x x0 = max ((p1 * x + p2 * x0) / 2 ^ s + 1) ((a * x + b * x0) / 2 ^ s + 1) := by
  rw [Nat.add_max_add_right, ← Monotone.map_max (f := (· / 2 ^ s)) fun _ _ => Nat.div_le_div_right, ← mx_eq, ← shr_eq]
  show Bool.rec (motive := fun _ => ℕ) _ _ (Nat.ble (p1 * x + p2 * x0) (a * x + b * x0)) = _
  unfold mx; cases Nat.ble _ _ <;> rfl
def itK (f : Two → ℕ → ℕ → ℕ) (Q : List Two) (e : List ℕ → Bool) (n : ℕ) : List ℕ → Bool := Nat.rec e (fun _ ih A => zk f Q A ♮0 ih) n
def lastK (U w : ℕ) (first : Bool) (A : List ℕ) : List ℕ → List ℕ → Bool := List.rec (fun _ _ => true) (fun a A ih D Y =>
  List.rec false (fun d D _ => List.rec false (fun y Y _ =>
    cond ((first && !A.isEmpty) || Nat.ble (U *. U *. a +. (U *. d <<. ♮49) +. (y <<. ♮96)) w) (ih D Y) false) Y) D) A
/-- cubeOK from five places on. -/
def cubeK (r T U tmn : ℕ) (first : Bool) (k v : ℕ) : Bool :=
  fy (cho k (k /. ♮2)) fun c => fy (v *. fac k <<. ♮96) fun w => fy (k +. ♮48) fun s => fy (♮1 <<. k) fun K =>
  tab (fun i => (♮65536 ^. (i +. ♮1) <<. ♮320) /. tmn ^. (i +. ♮1) +. ♮1 +. ♮3 ^. (♮120 +. i)) k fun A0 =>
  fy ((K -. ♮1 -. k) *. T) fun p2 => fy (K *. T) fun p3 => fy ((♮1 <<. ♮48) +. (K -. ♮1) *. U) fun p1 =>
  tab2 (fun i => (ln k c (i +. ♮1) <<. ♮48) +. (K -. ln k c (i +. ♮1)) *. U) (fun i => (K -. ln k c (i +. ♮1) -. k) *. T) k fun QA =>
  tab2 (fun i => ln k c (i +. ♮1) <<. ♮48) (fun i => (K -. ln k c (i +. ♮1) -. k) *. T) k fun QD =>
  tab2 (fun i => cond (Nat.blt (i +. ♮1) k) (ln k c (i +. ♮1)) ♮0 <<. ♮48) (fun i => (K -. cond (Nat.blt (i +. ♮1) k) (ln k c (i +. ♮1)) ♮0) *. T) k fun QT =>
  itK (stK p1 p2 s) QA (fun A => zk (fun q x x0 => fy (om U x) fun y => stK ♮281474976710656 p2 s q y x0) QD A ♮0 fun D =>
    zk (fun q x x0 => fy (om U x) fun y => stK ♮0 p3 s q y x0) QT A ♮0 fun Y =>
    zk (fun q x x0 => fy (om U x) fun y => stK ♮0 p3 s q y x0) QT Y ♮0 fun Y' => lastK U w first A D Y') r A0
def allnK (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun i ih => cond (p i) ih false) n
def tabK (t : Tab) : Bool := t.tail t.vl.length && Nat.ble ♮1 t.tmn && Nat.ble t.U ♮281474976710656 && fy t.vl.length fun K => Nat.ble K ♮64 &&
  fy t.r fun r => fy t.T fun T => fy t.U fun U => fy t.tmn fun tmn =>
  allnK (fun i => fy (i +. ♮1) fun k => fy (dec (nth t.vl i)) fun v => cond (Nat.ble ♮5 k) (cubeK r T U tmn t.first k v) (cubeOK r T U tmn t.first k v)) K
theorem allnK_eq : alln = allnK := funext₂ fun p n => by induction n with | zero => rfl | succ n ih => rw [alln, ih]; rfl
theorem alln_of {p n} (h : ∀ i < n, p i = true) : alln p n = true := by
  induction n with | zero => rfl | succ n ih => rw [alln, h n (by omega)]; exact ih fun i m => h i (by omega)
theorem lastK_ok {U w first} (A : List ℕ) : ∀ D Y, lastK U w first A D Y = true → ∀ i < A.length,
    ((first && Nat.blt (i + 1) A.length) || Nat.ble (U *. U *. nth A i +. (U *. nth D i <<. ♮49) +. (nth Y i <<. ♮96)) w) = true := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rintro (_ | ⟨d, D⟩) (_ | ⟨y, Y⟩) h <;> try cases h
    replace h : cond _ (lastK U w first A D Y) false = true := h
    rw [Bool.cond_false_right, Bool.and_eq_true] at h
    rintro (_ | i) m
    · cases A <;> exact h.1
    · exact ih D Y h.2 i (by simpa using m)
theorem itK_ok {f : Two → ℕ → ℕ → ℕ} {g : ℕ → Two} {k c T U e e'} (hf : ∀ m x x0, f (g (m + 1)) x x0 = fA k c T U (m + 1) x x0) (he : ∀ A, A.length = k → e A = true → e' A A = true) (n) :
    ∀ A : List ℕ, A.length = k → itK f ((List.range' 1 k).map g) e n A = true → it k c T U true n A A e' = true := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rintro A rfl h
    replace h : zk f _ A 0 (itK f _ e n) = true := h
    rw [zk_eq _ _ hf] at h
    exact ih _ (zl_get ..).1 h
attribute [local irreducible] om ln zl it cho fac in
theorem cube_ok {r T U tmn first k v} (five : Nat.ble 5 k = true) (h : cubeK r T U tmn first k v = true) : cubeOK r T U tmn first k v = true := by
  have l (kk an x a x0) : lin k T U kk an x a x0 = (an * x * 2 ^ 48 + (2 ^ k - an) * U * a + (2 ^ k - an - kk) * T * x0) / 2 ^ (k + 48) + 1 := by
    simp only [lin, shl_eq, shr_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; rw [show (♮1 : ℕ) * 2 ^ k = 2 ^ k from one_mul _]
  have one : ♮1 <<. k = 2 ^ k := (shl_eq ..).trans (one_mul _)
  simp only [cubeK, cubeOK, fy_eq', tab_eq, tab2_eq, one, show Nat.ble ♮5 k = true from five, cond_true, zp_eq] at h ⊢
  refine itK_ok (fun m x x0 => ?_) (fun A len h => ?_) r _ (by simp) h
  · simp only [stK_eq, fA, st, fy_eq', mx_eq, l, shl_eq, ad, mu]; congr 3 <;> (simp only [Nat.sub_eq, Nat.add_sub_cancel]; ring)
  subst len
  have top (X : List ℕ) (len : X.length = A.length) := len ▸ zk_eq (F := fT A.length (cho A.length (A.length /. ♮2)) T U)
    (fun q x x0 => stK ♮0 (2 ^ A.length *. T) (A.length +. ♮48) q (om U x) x0) (fun m => ⟨cond (Nat.blt (m - 1 +. ♮1) A.length) (ln A.length (cho A.length (A.length /. ♮2)) (m - 1 +. ♮1)) ♮0 <<. ♮48,
      (2 ^ A.length -. cond (Nat.blt (m - 1 +. ♮1) A.length) (ln A.length (cho A.length (A.length /. ♮2)) (m - 1 +. ♮1)) ♮0) *. T⟩) (fun m x x0 => by
      simp only [stK_eq, fT, st, fy_eq', mx_eq, l, shl_eq, ad, mu]; congr 3 <;> (simp only [Nat.sub_eq, Nat.add_sub_cancel, show ∀ a : ℕ, a - ♮0 = a from fun _ => rfl]; ring)) X 0
  rw [zk_eq (F := fD A.length (cho A.length (A.length /. ♮2)) T U) _ _ (fun m x x0 => by
    simp only [stK_eq, fD, st, fy_eq', mx_eq, l, shl_eq, ad, mu]; congr 3 <;> (simp only [Nat.sub_eq, Nat.add_sub_cancel]; ring)) A 0, top A rfl, top _ (zl_get ..).1] at h
  refine alln_of fun i m => ?_
  rw [pN, if_neg (by have := Nat.le_of_ble_eq_true five; omega)]
  exact lastK_ok A _ _ h i m
theorem tab_ok (t : Tab) (h : tabK t = true) : t.ok = true := by
  simp only [tabK, Tab.ok, fy_eq', Bool.and_eq_true, ← allnK_eq] at h ⊢
  refine ⟨h.1, h.2.1, alln_of fun i m => ?_⟩
  have := alln_iff h.2.2 i m
  cases e : Nat.ble ♮5 (i +. ♮1) <;> rw [e] at this; exacts [this, cube_ok e this]

/-! ## Blocks and boxes: the same bodies on the twins -/
open Lean Elab Command in
/-- The same body under the name with K, in which the constants that have such a twin give way to it. -/
elab "twin " cs:ident* : command => do
  for c in cs do
    let n ← liftCoreM (realizeGlobalConstNoOverload c); let env ← getEnv
    let twin (m : Name) := `Certs ++ (m.replacePrefix `KL.Dist .anonymous).appendAfter "K"
    let d ← getConstInfoDefn n
    let has (m : Name) := m.getPrefix.getRoot == `KL && env.contains (twin m)
    let value := d.value.replace fun | .const m _ => if has m then some (mkConst (twin m)) else none | _ => none
    liftCoreM (addDecl (.defnDecl { d with name := twin n, value, all := [twin n], hints := .regular (getMaxHeight env value + 1) }))
    let eq (m : Name) := mkIdent ((twin m).appendAfter "_eq")
    let used ← (d.value.getUsedConstants.filter has).mapM fun m => `(Parser.Tactic.rwRule| $(eq m):ident)
    elabCommand (← `(theorem $(mkIdent (`_root_ ++ (eq n).getId)) : @$c = @$(mkIdent (twin n)) := by delta $c $(mkIdent (twin n)); rw [$used,*]))
twin ent inv2 side ends gain runOK dealOK turnOK cellOK boxOK Mx.ok
end
end Certs
