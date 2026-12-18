-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Quote
/- Home.fine on one layer holds on others, which have the same rules under other names. -/
open KL KL.Spec KL.Bf16 KL.Bf16.Mix Function
set_option linter.unusedSimpArgs false
namespace Consts.Moved
variable (σ : ℕ → ℕ)
def nm (n : Nm) : Nm := ⟨n.kind, σ n.layer, n.key⟩
abbrev ex (a : Ex) := a.as (nm σ)
def dy (a : Dy) : Dy := ⟨ex σ a.ex, a.point⟩
def cell (c : Cell) : Cell := ⟨nm σ c.table, c.ixs⟩
def both (R : Both) : Both := ⟨R.plain.as (nm σ), R.exact.zero.map (dy σ), R.exact.sized.map (Prod.map (dy σ) id), R.exact.limbs.map (Prod.map σ id)⟩
def site (s : Site) : Site := { s with table := cell σ s.table }
def nil (z : Nil) : Nil := z.map (Prod.map (nm σ) id)
variable {σ}
theorem total (l : List Ex) : ex σ (.total l) = .total (l.map (ex σ)) := by induction l; rfl; exact congrArg _ ‹_›
theorem lin (f : Lin) (t k) : f.ex (cell σ t) k = ex σ (f.ex t k) := by rw [Lin.ex, Lin.ex, total, List.map_cons, List.map_map]; rfl
theorem never (f : Never) (t k) : f.ex (cell σ t) k = ex σ (f.ex t k) := by rw [Never.ex, Never.ex, total, List.map_map]; simp only [lin]; rfl
theorem add (a b) : dy σ (a + b) = dy σ a + dy σ b := by
  have (a : Ex) (k) : ex σ (a.doubled k) = (ex σ a).doubled k := by unfold Ex.doubled; split <;> rfl
  exact congrArg (Dy.mk · _) (congrArg₂ Ex.add (this ..) (this ..))
theorem sub (a b) : dy σ (a - b) = dy σ a - dy σ b := add ..
theorem mul (a b) : dy σ (a * b) = dy σ a * dy σ b := rfl
theorem two (k) : dy σ (.two k) = .two k := rfl
theorem part (s : Site) (r p) : dy σ (s.part r p) = (site σ s).part r p := rfl
theorem form (s : Site) (f) : dy σ (.whole (s.form f)) = .whole ((site σ s).form f) := congrArg Dy.whole (lin ..).symm
theorem laid (s : Site) : (site σ s).laid = s.laid.as (nm σ) := by simp only [Site.laid, Rules.as, site, never, List.map_map, comp_def]; rfl
theorem parts (s : Site) : (site σ s).parts = (s.parts.1.map (dy σ), dy σ s.parts.2) := by
  unfold Site.parts; rw [show (site σ s).entry = s.entry from rfl]; dsimp only
  split <;> simp only [List.map, Site.is, Site.scaled, Site.value, sub, add, mul, two, part, form] <;> rfl
theorem rules (s : Site) (S) : (site σ s).rules (dy σ S) = both σ (s.rules S) := by
  simp only [Site.rules, both, laid, parts, List.map_append, List.map, Prod.map, Site.is, Site.psi, sub, mul, two, part, form]; rfl
theorem strict (s : Site) (a b) : (site σ s).strict a b = both σ (s.strict a b) := by
  have := rules (σ := σ) (s.second a b) (s.psi + .two (-1)); rw [add] at this
  unfold Site.strict; dsimp only; erw [this]
  simp only [Both.all, both, Rules.all, Exacts.all, Rules.as, List.map, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, Site.form]
  erw [lin, lin (t := (s.second a b).table)]; rfl
theorem entry (n ixs) : Nil.entry (nm σ n) ixs = nil σ (Nil.entry n ixs) := by unfold Nil.entry; split <;> rfl
theorem lone (a : Ex) : Nil.lone (ex σ a) = nil σ (Nil.lone a) := by
  rcases a with _ | _ | _ | _ | ⟨a, b⟩ | _ <;> try first | rfl | exact entry ..
  cases a <;> try rfl
  cases b <;> try rfl
  simp only [Ex.as, Nil.lone, entry]; split <;> rfl
theorem names : ∀ a : Ex, (ex σ a).names = a.names.map (nm σ)
  | .num _ | .tie .. | .leaf .. => rfl
  | .add a b | .mul a b => by simp only [Ex.as, Ex.names, names a, names b, List.map_append]
  | .sum _ a => names a
variable (inj : Injective σ) {z : Nil} {R : Both}
include inj
theorem nm_inj : Injective (nm σ) := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simpa [nm, inj.eq_iff] using h
theorem ex_inj : Injective (ex σ) := fun a => by induction a <;> intro b h <;> cases b <;> simp_all [Ex.as, (nm_inj inj).eq_iff] <;> grind
theorem has : ∀ a : Ex, (nil σ z).has (ex σ a) = z.has a
  | .num _ | .tie .. => rfl
  | .leaf .. => by simp [Ex.as, Nil.has, nil, List.any_map, comp_def, (nm_inj inj).eq_iff]
  | .add a b | .mul a b => by simp only [Ex.as, Nil.has, has a, has b]
  | .sum _ a => has a
theorem prune : ∀ a : Ex, (nil σ z).prune (ex σ a) = ex σ (z.prune a)
  | .num _ | .tie .. | .leaf .. | .sum .. | .mul (.tie ..) _ | .mul (.leaf ..) _ | .mul (.add ..) _ | .mul (.mul ..) _ | .mul (.sum ..) _ => rfl
  | .add a b => by simp only [Ex.as, Nil.prune, has inj, prune a, prune b]; split_ifs <;> rfl
  | .mul (.num _) b => congrArg _ (prune b)
theorem known : (both σ R).exact.zero.map ((nil σ z).prune ·.ex) = (R.exact.zero.map (z.prune ·.ex)).map (ex σ) := by simp only [both, List.map_map, comp_def, dy, prune inj]
theorem closed : (nil σ z).closed (both σ R) = nil σ (z.closed R) := by
  have more (y : Nil) : (nil σ y ++ (both σ R).exact.zero.flatMap fun a => Nil.lone ((nil σ y).prune a.ex)) = nil σ (y ++ R.exact.zero.flatMap fun a => Nil.lone (y.prune a.ex)) := by
    simp only [both, List.flatMap_map, dy, prune inj, lone]; simp only [nil, List.map_append, List.map_flatMap]
  have first : (nil σ z ++ (both σ R).exact.limbs.flatMap fun q => if (nil σ z).has (.leaf ⟨.weight, q.1, q.2.1⟩ (q.2.2 ++ [.num 3])) then Nil.entry ⟨.long, q.1, q.2.1⟩ q.2.2 else []) =
      nil σ (z ++ R.exact.limbs.flatMap fun q => if z.has (.leaf ⟨.weight, q.1, q.2.1⟩ (q.2.2 ++ [.num 3])) then Nil.entry ⟨.long, q.1, q.2.1⟩ q.2.2 else []) := by
    rw [nil.eq_1 σ (z ++ _), List.map_append, List.map_flatMap, both, List.flatMap_map]; congr 2; funext q
    rw [← has inj (z := z), apply_ite (List.map _), ← nil, ← entry]; rfl
  unfold Nil.closed; dsimp only; rw [first, more, more]
theorem gives {R'} (h : z.gives R R') : (nil σ z).gives (both σ R) (both σ R') := by
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := of_decide_eq_true h
  refine decide_eq_true ⟨⟨List.map_subset _ a, List.map_subset _ b, by simp [both, Rules.as, c]⟩, List.forall_mem_map.2 fun x m => ?_, List.map_subset _ e, by simp [both, f]⟩
  rw [known inj]; exact (prune inj x.ex).symm ▸ List.mem_map_of_mem (d x m)
theorem point (t : Tenant) : Tenant.point (t.map (site σ) id) (both σ R) (nil σ z) = t.point R z := by
  unfold Tenant.point; rw [known inj]; dsimp only; congr; funext p
  rw [show (t.map (site σ) id).1.rules ⟨0, p⟩ = _ from rules t.1 ⟨0, p⟩, show ((both σ (t.1.rules ⟨0, p⟩)).exact.zero.getD 4 0).ex = ex σ ((t.1.rules ⟨0, p⟩).exact.zero.getD 4 0).ex from rfl, prune inj,
    show (t.map (site σ) id).1.name "distance" = nm σ (t.1.name "distance") from rfl]
  simp only [List.mem_filter, List.mem_map_of_injective (ex_inj inj), names, List.head?_map, ← Option.map_some (f := nm σ), (Option.map_injective (nm_inj inj)).eq_iff]
theorem allRest : ∀ {l : List Tenant} {z}, Tenant.allRest R l z → Tenant.allRest (both σ R) (l.map (Prod.map (site σ) id)) (nil σ z)
  | [], _, _ => rfl
  | t :: l, z, h => by
    obtain ⟨h, k⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨a, b, c, d⟩ := of_decide_eq_true h
    refine Bool.and_eq_true_iff.2 ⟨decide_eq_true ⟨a, by rw [point inj, show (t.map (site σ) id).1.rules ⟨0, _⟩ = _ from rules t.1 ⟨0, _⟩]; exact gives inj b, fun e => gives inj (c e), ?_⟩, ?_⟩
    · obtain ⟨s, _ | q⟩ := t; exact d
      replace d := of_decide_eq_true d; exact decide_eq_true ⟨d.1, d.2.1, (strict s ..).symm ▸ gives inj d.2.2⟩
    · convert allRest k using 1; unfold Tenant.after; rw [nil.eq_1 σ (z ++ _), List.map_append, apply_ite (List.map _), ← nil, ← nil, ← entry]; rfl
theorem fine {H H' : Home} {B n} (h : H.fine B n R) (e : H'.tenants B = (H.tenants B).map (Prod.map (site σ) id) ∧ H'.reads = H.reads ∧ H'.layer = σ H.layer) (lt : H'.bit < n) : H'.fine B n (both σ R) := by
  obtain ⟨-, a, b⟩ := of_decide_eq_true h
  have c : Injective (cell σ) := fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa [cell, (nm_inj inj).eq_iff] using h
  have i : H'.idles B = (H.idles B).map (Prod.map (cell σ) id) := by
    rw [Home.idles, e.1, List.flatMap_map, Home.idles, List.map_flatMap]; congr; funext ⟨s, q⟩; cases q <;> rfl
  have t : H'.tables B = (H.tables B).map (Prod.map (cell σ) id) := by
    simp only [Home.tables, i, List.map_map, show (·.1) ∘ Prod.map (cell σ) id = cell σ ∘ (Prod.fst : Idle → _) from rfl]
    rw [← List.map_map, List.dedup_map_of_injective c, List.map_map]
    simp only [comp_def, List.filter_map, List.map_map, List.flatMap_map, Prod.map, c.eq_iff, id]
  refine decide_eq_true ⟨lt, ?_, ?_⟩
  · convert allRest inj a using 2; exact e.1
    rw [← closed inj, nil, List.map_flatMap, e.2.1]; congr; funext q; rw [← nil, ← lone, Home.read, e.2.2]; rfl
  · rw [t, i]; exact List.forall_mem_map.2 fun q m k le => let ⟨x, u, v, w⟩ := b q m k le; ⟨_, List.mem_map_of_mem u, congrArg (cell σ) v, w⟩
omit inj
noncomputable def worst (p : ℕ → Prop) : {n // p n → ∀ j, p j} := ⟨Classical.epsilon (¬p ·), fun h j => by_contra fun n => Classical.epsilon_spec (p := (¬p ·)) ⟨j, n⟩ h⟩
open Lean Elab Meta in
/-- ∀ j : ℕ, p j, from p at a closed number that the kernel can't open. -/
elab "at_hidden" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal; let t ← instantiateMVars (← g.getType)
  let .forallE n d b i := t | throwError "∀"
  let p := Expr.lam n d b i; let q ← withLocalDeclD `x d fun x => do mkLambdaFVars #[x] (← mkArrow (p.beta #[x]) t)
  let name ← mkAuxDeclName `_number
  addDecl (.opaqueDecl { name, levelParams := [], type := mkApp2 (mkConst ``Subtype [1]) d q, value := mkApp (mkConst ``worst) p, isUnsafe := false })
  let m ← mkFreshExprSyntheticOpaqueMVar (p.beta #[mkApp3 (mkConst ``Subtype.val [1]) d q (mkConst name)])
  g.assign (mkApp (mkApp3 (mkConst ``Subtype.property [1]) d q (mkConst name)) m); Tactic.replaceMainGoal [m.mvarId!]
end Consts.Moved
