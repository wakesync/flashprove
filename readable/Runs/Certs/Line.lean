-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a certificate shows, and the commands that read certificates and have the kernel check them. The commands are untrusted. -/
import Certs.Twins
import Certs.Law
import KL.KindText
namespace Certs
section
open Finset KL KL.Run KL.Dist HZ Cube Cube2 Cube2.Ck Cube2.Ck.V Counting.Cert.Dk
open scoped Classical
structure Line where
  (shape : Shape) (d e : ℕ) (hashed : Fin 17)
set_option synthInstance.maxSize 2000
/-- One matrix of this shape, or two stacked, have no word of weight up to d on the hashed sums, but for about 2^-e each. -/
def Line.Holds (r : Line) : Prop := ∀ (p : ℕ) [Big p] (h : Shape) (ok : h.ok), h.one = r.shape.one → h.sides ≤ 2 →
  share (fun ω : (h.mat ok).X h.sides => ¬ Dist (fun i (t : Low _ r.hashed) => ((h.mat ok).all ω i t.1 : ZMod p)) (r.d + 1)) ≤ 1011 / 1000 * h.sides / 2 ^ r.e + 1 / 2 ^ 166
def Boxed (MX : List Mx) (m : Mat) (b : Bo) : Prop := ∃ TB T ds cs, (∀ t ∈ TB, t.ok = true) ∧ boxOK TB MX m b T ds cs = true
theorem boxed {TB MX m b T ds cs} (hT : ∀ t ∈ TB, t.ok = true) (h : boxOKK TB MX m b T ds cs = true) : Boxed MX m b := ⟨TB, T, ds, cs, hT, boxOKK_eq ▸ h⟩
theorem all_nil {α : Type} (P : α → Prop) : ∀ x ∈ [], P x := nofun
theorem all_cons {α : Type} (P : α → Prop) (a l) (h : P a) (k : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := List.forall_mem_cons.2 ⟨h, k⟩
/-- KL.Dist.ladder_of, with tables for each box. -/
theorem ladder {MX : List Mx} {v kap : ℕ} {rho} {q : ℝ} (hMX : ∀ x ∈ MX, x.ok v kap rho = true) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hκ : q ^ 2 ≤ (kap : ℝ) / 2 ^ 48 * (1 - q))
    {m : Mat} {d e : ℕ} {T : Tr} {bs : List Bo} (h : rowOK m d e T bs = true) (hb : ∀ b ∈ bs, Boxed MX m b) : m.Ladder v true q (rhoF 200 256 rho) d (1 / 2 ^ e) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  let g := fun i => bs.getD i ⟨0, 0, 0, 0, 0, 0⟩
  refine ⟨fun y => ∑ i ∈ range bs.length, if y ∈ Icc (g i).s0 (g i).s1 ×ˢ Icc (g i).u0 (g i).u1 then ((g i).um : ℝ) / 2 ^ 208 else 0, fun y hy => ?_, ?_⟩
  · simp only [Mat.pairs, mem_filter] at hy
    obtain ⟨b, hm, h1, h2, h3⟩ := tile_all (fun s u _ => s + u ≤ d → u ≤ s → ∃ b ∈ bs, s ∈ Icc b.s0 b.s1 ∧ u ∈ Icc b.u0 b.u1 ∧ s + u ≤ b.cap)
      (fun _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ => by simp only [decide_eq_true_eq] at h; omega)
      (fun _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ => let ⟨b, hm, h⟩ := at_mem h; ⟨b, hm, by simp only [decide_eq_true_eq, mem_Icc] at h ⊢; omega⟩)
      T _ _ _ _ _ _ h.2 y.1 y.2 0 hy.2.1 (by omega) y.2.zero_le (by cases e : m.two <;> simp [e] at hy ⊢ <;> omega) le_rfl le_rfl hy.2.2.1 hy.2.2.2.1
    obtain ⟨TB, T, ds, cs, hTB, hc⟩ := hb b hm
    obtain ⟨n, a, a', c, V, p1, p2, p3⟩ := box_ok hTB hMX h1 h2 hq0 hq1 hκ h3 hc
    obtain ⟨i, hi, e⟩ := getD_of_mem ⟨0, 0, 0, 0, 0, 0⟩ hm
    refine ⟨n, a, a', c, V, p1, p2, p3.trans (le_trans (le_of_eq ?_) (single_le_sum (fun i _ => by split_ifs <;> positivity) (mem_range.2 hi)))⟩
    rw [show g i = b from e, if_pos (mem_product.2 ⟨h1, h2⟩)]
  · rw [sum_comm]
    refine (sum_le_sum (g := fun i => ((((g i).s1 + 1 - (g i).s0) * ((g i).u1 + 1 - (g i).u0) * (g i).um : ℕ) : ℝ) / 2 ^ 208) fun i _ => ?_).trans ?_
    · rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_mul, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun y hy => (mem_filter.1 hy).2).trans (by simp))) (by positivity)
    · rw [← sum_div, ← Nat.cast_sum, sum_getD bs _ fun b => (b.s1 + 1 - b.s0) * (b.u1 + 1 - b.u0) * b.um, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast h.1
noncomputable def rowK (r : Line) (m : Mat) (T : Tr) (bs : List Bo) : Bool := m.sane && rowOK { m with two := false } r.d r.e T bs && rowOK { m with two := true } r.d r.e T bs
theorem two_free (TB MX) (m : Mat) (x) : boxOK TB MX { m with two := x } = boxOK TB MX m := rfl
attribute [local irreducible] Mat.drawn Mat.K Mat.d rhoOf kapOf boxOK rowOK Mx.ok Tab.ok in
theorem holds (r : Line) (ok : decide r.shape.ok = true) (rho MX T bs) (law : rhoK r.shape.A rho = true) (mix : ∀ x ∈ MX, Mx.okK r.hashed (kapOf r.shape.A) rho x = true)
    (row : rowK r (r.shape.mat (of_decide_eq_true ok)) T bs = true) (boxes : ∀ b ∈ bs, Boxed MX (r.shape.mat (of_decide_eq_true ok)) b) : r.Holds := fun p _ h ok' one low => by
  obtain ⟨⟨S, A, n, s, a, b, c⟩, d, e, v⟩ := r
  obtain ⟨_, _, _, s', _, _, _⟩ := h
  cases one
  simp only [rowK, Bool.and_eq_true] at row
  obtain ⟨q, q1, q2, hL⟩ := law_ok (bigP (p := p)) (Shape.mat _ ok') ok'.2.2.1 ok'.2.2.2.1
  rw [← rho_ok law, ← Mx.okK_eq] at mix
  have far := Mat.far (v := v) (fun _ => paras p) (m := Shape.mat _ ok') row.1.1 hL (ladder (d := d) (e := e) (T := T) mix hL.1 q1 q2
    (by unfold Shape.mat; cases decide (s' = 2); exacts [row.1.2, row.2]) fun b m => let ⟨TB, T, ds, cs, x, y⟩ := boxes b m; ⟨TB, T, ds, cs, x, (congrFun (congrFun₃ (two_free TB MX _ _) b T ds) cs).trans y⟩)
  have two := mat_sides ok' low
  generalize (Shape.mat _ ok').sides = T at far two
  subst two
  exact far.trans_eq (by rw [mul_one_div])
end

open Lean Meta Elab Command KL.Run KL.Dist
local instance : ToExpr ℕ := ⟨mkRawNatLit, mkConst ``Nat⟩
deriving instance ToExpr for Tab
deriving instance ToExpr for Mx
deriving instance ToExpr for Rn
deriving instance ToExpr for De
deriving instance ToExpr for Ce
deriving instance ToExpr for Bo
deriving instance ToExpr for Tr
deriving instance ToExpr for Shape
deriving instance ToExpr for Line
def file (name : String) : CoreM Proofs := do
  IO.ofExcept (KL.Parse.read Proofs (← IO.FS.readBinFile ((System.FilePath.mk (← getFileName)).parent.get! / ".." / ".." / "data" / name)))
def named (name : Name) (value : Expr) : MetaM Expr := do
  addDecl (.defnDecl (mkDefinitionValEx name [] (← inferType value) value .abbrev .safe [name])); pure (mkConst name)
def proved (name : Name) (type value : Expr) : MetaM Expr := do
  addDecl (.thmDecl { name, levelParams := [], type, value }); pure (mkConst name)
/-- The kernel evaluates x. -/
def yes (name : Name) (x : Expr) : MetaM Expr := do proved name (← mkEq x (toExpr true)) (← mkEqRefl (toExpr true))
/-- A list, and that P holds of its entries. -/
def each (α P : Expr) (l : List (Expr × Expr)) : Expr × Expr := l.foldr (init := (mkApp (mkConst ``List.nil [0]) α, mkApp2 (mkConst ``all_nil) α P))
  fun (a, h) (l, k) => (mkApp3 (mkConst ``List.cons [0]) α a l, mkApp6 (mkConst ``all_cons) α P a l h k)
def table (i : ℕ) : Name := `Certs.Table |>.str s!"t{i}"
def Tab.Ok (t : Tab) : Prop := t.ok = true
/-- The tables from number first on. -/
elab "tables " first:num : command => liftTermElabM do
  for (t, i) in (← file s!"tables{first.getNat}").tabs.zipIdx first.getNat do
    let x ← named (table i) (toExpr t)
    discard <| proved (table i ++ `ok) (mkApp (mkConst ``Tab.Ok) x) (mkApp2 (mkConst ``tab_ok) x (← yes (table i ++ `run) (mkApp (mkConst ``tabK) x)))
/-- A proof that the line holds, from the file of this number. -/
elab "certificate% " n:num : term => do
  let [f] := (← file s!"line{n.getNat}").far | throwError "one line"
  let at' (s : String) := (`Certs |>.str s!"line{n.getNat}").str s
  let r := toExpr (Line.mk f.shape f.d f.e f.hashed); let shape := mkApp (mkConst ``Line.shape) r; let A := mkApp (mkConst ``Shape.A) shape
  let ok ← yes (at' "ok") (← mkDecide (mkApp (mkConst ``Shape.ok) shape))
  let m ← named (at' "m") (mkApp2 (mkConst ``Shape.mat) shape (← mkAppM ``of_decide_eq_true #[ok]))
  let rho ← named (at' "rho") (toExpr (rhoOf f.shape.A))
  let law ← yes (at' "law") (mkApp2 (mkConst ``rhoK) A rho)
  let check := mkApp3 (mkConst ``Mx.okK) (← mkAppM ``Fin.val #[mkApp (mkConst ``Line.hashed) r]) (mkApp (mkConst ``kapOf) A) rho
  let (MX, mixes) := each (mkConst ``Mx) (.lam `x (mkConst ``Mx) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp check (.bvar 0)) (toExpr true)) .default)
    (← f.mixes.zipIdx.mapM fun (x, i) => do let x ← named (at' s!"x{i}") (toExpr x); pure (x, ← yes (at' s!"mix{i}") (mkApp check x)))
  let (bs, boxes) := each (mkConst ``Bo) (mkApp2 (mkConst ``Boxed) MX m) (← f.boxes.zipIdx.mapM fun ((b, T, ds, cs), i) => do
    let used := (ds.flatMap (·.runs.flatMap fun q => [q.i, q.i'])).eraseDups
    let ds := ds.map fun d : De => { d with runs := d.runs.map fun q : Rn => { q with i := used.idxOf q.i, i' := used.idxOf q.i' } }
    let (TB, hT) := each (mkConst ``Tab) (mkConst ``Tab.Ok) (used.map fun i => (mkConst (table i), mkConst (table i ++ `ok)))
    let args := #[TB, MX, m, toExpr b, ← named (at' s!"tree{i}") (toExpr T), ← named (at' s!"deals{i}") (toExpr ds), ← named (at' s!"cells{i}") (toExpr cs)]
    let run ← yes (at' s!"run{i}") (mkAppN (mkConst ``boxOKK) args)
    pure (toExpr b, ← proved (at' s!"box{i}") (mkApp3 (mkConst ``Boxed) MX m (toExpr b)) (mkApp2 (mkAppN (mkConst ``boxed) args) hT run)))
  let T := toExpr f.tree
  let row ← yes (at' "row") (mkApp4 (mkConst ``rowK) r m T bs)
  proved (at' "holds") (mkApp (mkConst ``Line.Holds) r) (mkAppN (mkConst ``holds) #[r, ok, rho, MX, T, bs, law, mixes, row, boxes])
end Certs
