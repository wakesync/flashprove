-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules that read no own array, and what keeps them so. -/
import Direct.BatchDoorInside
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Menu Lean Meta Elab Tactic
variable {T : Ends.Terms} {own : Shapes} {α β : Type} {P : β → Prop} {a : Spec.Ex} {R : Rules}
theorem All.any {l} (h : ∀ a, P a) : All P l := ⟨fun a _ => h a⟩
theorem All.range {P : ℕ → Prop} {n} (h : ∀ a, P a) : All P (List.range n) := .any h
theorem All.mono {k l} (s : k ⊆ l) (h : All P l) : All P k := ⟨fun a m => h.1 a (s m)⟩
theorem All.over {f : α → β} {l : List α} (h : All (fun a => P (f a)) l) : All P (l.map f) := ⟨List.forall_mem_map.2 h.1⟩
theorem All.flat {f : α → List β} {l : List α} (h : All (fun a => All P (f a)) l) : All P (l.flatMap f) := ⟨List.forall_mem_flatMap.2 fun a m => (h.1 a m).1⟩
theorem All.zipped {f : α → ℕ → β} {l k} (h : All (fun a => ∀ b, P (f a b)) l) : All P (l.zipWith f k) := ⟨fun _ m =>
  let ⟨i, u, e⟩ := List.mem_iff_getElem.1 m; by rw [← e, List.getElem_zipWith]; exact h.1 _ (List.getElem_mem _) _⟩
theorem All.filter {l p} (h : All P l) : All P (l.filter p) := h.mono (List.filter_subset_self ..)
theorem All.take {l n} (h : All P l) : All P (l.take n) := h.mono (List.take_subset ..)
theorem All.drop {l n} (h : All P l) : All P (l.drop n) := h.mono (List.drop_subset ..)
theorem All.tail {l} (h : All P l) : All P l.tail := h.mono (List.tail_subset ..)
theorem All.erase {l n} (h : All P l) : All P (l.eraseIdx n) := h.mono (List.eraseIdx_subset ..)
theorem Nears.parts (h : Nears T own R) : All (Near T own) R.zero ∧ All (·.1.table.kind ≠ .own) R.bits ∧ All (·.1.kind ≠ .own) R.within := by
  have k := h.1
  simp only [ownInside, Bool.and_eq_true, List.all_eq_true, List.forall_mem_append, List.forall_mem_map, decide_eq_true_eq] at k
  exact ⟨⟨fun a m => ⟨k.1 a m⟩⟩, ⟨k.2.1⟩, ⟨k.2.2⟩⟩
theorem Near.left {b} : Near T own (.add a b) ∨ Near T own (.mul a b) → Near T own a ∧ Near T own b := fun h =>
  have := Bool.and_eq_true_iff.1 (h.elim (·.1) (·.1)); ⟨⟨this.1⟩, ⟨this.2⟩⟩
theorem Near.bare {n l} (h : Near T [] (.leaf n l)) : n.kind ≠ .own := fun e => by simpa [exInside, e] using h.1
/-- What reads no own array reads none outside. -/
theorem Near.wider : ∀ {a}, Near T [] a → Near T own a
  | .num _, _ => num | .tie .., _ => tie | .leaf .., h => leaf h.bare | .sum .., h => summed (wider ⟨h.1⟩)
  | .add .., h => add (wider (left (.inl h)).1) (wider (left (.inl h)).2) | .mul .., h => mul (wider (left (.inr h)).1) (wider (left (.inr h)).2)
theorem Nears.wider (h : Nears T [] R) : Nears T own R := .mk' ⟨fun a m => (h.parts.1.1 a m).wider⟩ h.parts.2.1 h.parts.2.2
local notation "Bare" => Near T []
local notation "Bares" => Nears T []

/-! ## What changes rules -/
theorem bare_put {z} : ∀ {a}, Bare a → Bare (a.put z)
  | .num _, h | .tie .., h => h
  | .leaf n l, h => by rw [Ex.put]; cases z n l; exacts [h, .num]
  | .sum _ a, h => by have := bare_put (z := z) (a := a) ⟨h.1⟩; rw [Ex.put]; split; exacts [.num, .summed this]
  | .add a b, h => by
    have x := bare_put (z := z) (Near.left (.inl h)).1; have y := bare_put (z := z) (Near.left (.inl h)).2
    rw [Ex.put]; split; exacts [.num, y, x, x.add y]
  | .mul a b, h => by
    have x := bare_put (z := z) (Near.left (.inr h)).1; have y := bare_put (z := z) (Near.left (.inr h)).2
    rw [Ex.put]; split; exact .num; split; exacts [.num, .num, x.mul y]
theorem bare_lean {K : Spec.Cut} (h : Bare a) : Bare (K.lean a) := by unfold Cut.lean; split; exacts [h, bare_put h]
theorem bares_cut {K : Spec.Cut} (h : Bares R) : Bares (K.rules R) := .mk' ⟨fun b m => by
  obtain ⟨a, m, e⟩ := List.mem_filterMap.1 m; have := h.parts.1.1 a m
  dsimp only at e; split at e <;> cases e; unfold Cut.ex; split; exacts [bare_put this, this]⟩ h.parts.2.1.filter h.parts.2.2.filter
theorem bares_promised {K : Spec.Cut} (h : Bares R) : Bares (K.promised R) := by
  unfold Cut.promised; split; exact h
  exact .mk' (.filter (.over ⟨fun a m => bare_lean (h.parts.1.1 a m)⟩)) (bares_cut h).parts.2.1 (bares_cut h).parts.2.2
theorem swap_kind {x y n : Nm} (h : x.kind = .cell ∧ y.kind = .cell) (k : n.kind ≠ .own) : (Equiv.swap x y n).kind ≠ .own := by
  rw [Equiv.swap_apply_def]; split_ifs <;> simp [*]
theorem bare_as {x y : Nm} (h : x.kind = .cell ∧ y.kind = .cell) : ∀ {a}, Bare a → Bare (a.as (Equiv.swap x y))
  | .num _, k | .tie .., k => k | .leaf .., k => .leaf (swap_kind h k.bare) | .sum .., k => .summed (bare_as h ⟨k.1⟩)
  | .add .., k => .add (bare_as h (Near.left (.inl k)).1) (bare_as h (Near.left (.inl k)).2)
  | .mul .., k => .mul (bare_as h (Near.left (.inr k)).1) (bare_as h (Near.left (.inr k)).2)
theorem bares_as {x y : Nm} (h : x.kind = .cell ∧ y.kind = .cell) (k : Bares R) : Bares (R.as (Equiv.swap x y)) :=
  .mk' (.over ⟨fun a m => bare_as h (k.parts.1.1 a m)⟩) (.over ⟨fun a m => swap_kind h (k.parts.2.1.1 a m)⟩) (.over ⟨fun a m => swap_kind h (k.parts.2.2.1 a m)⟩)
theorem bare_to {s} : ∀ {a}, Bare a → Bare (a.to s)
  | .num _, k => k | .tie .., _ => .tie | .leaf .., k => .leaf k.bare | .sum .., k => .summed (bare_to ⟨k.1⟩)
  | .add .., k => .add (bare_to (Near.left (.inl k)).1) (bare_to (Near.left (.inl k)).2)
  | .mul .., k => .mul (bare_to (Near.left (.inr k)).1) (bare_to (Near.left (.inr k)).2)
theorem bare_on {m : Mask} : Bare m.on := .leaf Kind.noConfusion
theorem bare_ex {K : Menu.Parts} : ∀ {a}, Bare a → Bare (K.ex a)
  | .num _, k | .tie .., k => k
  | .leaf .., k => by rw [Parts.ex]; split; exacts [bare_on.mul bare_on, .leaf k.bare]
  | .sum _ a, k => by have := bare_ex (K := K) (a := a) ⟨k.1⟩; rw [Parts.ex]; split; exacts [this.summed.summed, this.summed]
  | .add .., k => .add (bare_ex (Near.left (.inl k)).1) (bare_ex (Near.left (.inl k)).2)
  | .mul .., k => .mul (bare_ex (Near.left (.inr k)).1) (bare_ex (Near.left (.inr k)).2)
theorem bares_parts {K : Menu.Parts} (k : Bares R) : Bares (K.rules R) :=
  .mk' (.over ⟨fun a m => bare_ex (k.parts.1.1 a m)⟩) (.over k.parts.2.1) (.over k.parts.2.2)
theorem bares_halves {K : Menu.Parts} {has} (k : Bares R) : Bares (K.halves has R) := .mk' (.flat ⟨fun a m => by
  have h := k.parts.1.1 a m
  split; swap; exact .nil
  have x := bare_ex (K := K) (Near.left (.inl h)).1
  split; exacts [.cons (x.sub (x.mul bare_on)) (.cons (x.sub (x.mul bare_on)) .nil), .nil]⟩) .nil .nil
section
variable {K : Masks} (s : Near T [] K.switch) (k : All (·.2.kind ≠ .own) K.axes)
include k
theorem bare_masked {v} (h : Bare a) : Bare (K.masked v a) := by
  unfold Masks.masked; cases e : K.find v; exacts [h, .mul (.leaf (k.1 _ (List.mem_of_find?_eq_some e))) h]
theorem bare_sums : ∀ {a}, Bare a → Bare (K.sums a)
  | .num _, h | .tie .., h | .leaf .., h => h | .sum .., h => .summed (bare_masked k (bare_sums ⟨h.1⟩))
  | .add .., h => .add (bare_sums (Near.left (.inl h)).1) (bare_sums (Near.left (.inl h)).2)
  | .mul .., h => .mul (bare_sums (Near.left (.inr h)).1) (bare_sums (Near.left (.inr h)).2)
include s
theorem bare_alive {vs} (h : Bare a) : Bare (K.live vs a) := by
  refine s.mul ?_; induction vs.dedup; exacts [h, bare_masked k ‹_›]
theorem bares_masks (h : Bares R) : Bares (K.rules R) := .mk' (.over ⟨fun a m => by
  have x := h.parts.1.1 a m; have y vs := bare_alive s k (vs := vs) (bare_sums k x)
  unfold Masks.rule; split; swap; exact y _
  split; exacts [(bare_sums k (Near.left (.inl x)).1).add (bare_alive s k (bare_sums k (Near.left (.inl x)).2)), y _]⟩) h.parts.2.1 h.parts.2.2
theorem bare_zeros {t : Tab} (h : t.cell.table.kind ≠ .own) : All Bare (K.zeros t) := .cons (.sub (.leaf h) (.mul (.leaf h) s)) ⟨fun b m => by
  obtain ⟨v, -, e⟩ := List.mem_filterMap.1 m; obtain ⟨x, u, rfl⟩ := Option.map_eq_some_iff.1 e
  exact .sub (.leaf h) (.mul (.leaf h) (.leaf (k.1 _ (List.mem_of_find?_eq_some u))))⟩
end
theorem bare_hashed {K : Masks} (s : Bare K.switch) (k : All (·.2.kind ≠ .own) K.axes) (h : Bares R) : All Bare ((Sized.hashed R).flatMap K.zeros) :=
  .flat (.over ⟨fun q m => bare_zeros s k (h.parts.2.1.1 q m)⟩)
theorem bare_number {t : Spec.Cell} {f n} (h : t.table.kind ≠ .own) : Bare (t.number f n) := .form h
theorem bares_laid {t : Spec.Cell} {n k z w} (h : t.table.kind ≠ .own) (a : All Bare z) (b : All (·.1.kind ≠ .own) w) : Bares (Nemotron.laid t n k z w) :=
  .mk' (.append (both_cases (fun _ => .nil) fun _ => .cons (.form h) .nil) a) (.cons h .nil) b
/-- A kind with its masks, tables and rules. -/
structure BareKind (T : Ends.Terms) (q : Masks × List Tab × Rules) : Prop where
  (switch : Near T [] q.1.switch) (axes : All (·.2.kind ≠ .own) q.1.axes) (tabs : All (·.cell.table.kind ≠ .own) q.2.1) (rules : Nears T [] q.2.2)
theorem BareKind.of {K l} (a : Bare K.switch) (b : All (·.2.kind ≠ .own) K.axes) (c : All (·.cell.table.kind ≠ .own) l) (d : Bares R) : BareKind T (K, l, R) := ⟨a, b, c, d⟩
theorem bares_kinds {l} (h : All (BareKind T) l) : Bares (.all (l.map fun q => .all [q.1.rules q.2.2, {zero := q.2.1.flatMap q.1.zeros}])) ∧
    All Bares (l.map fun q => {zero := (Sized.hashed q.2.2).flatMap q.1.zeros}) :=
  ⟨.all (.over ⟨fun q m => have k := h.1 q m; .all (.cons (bares_masks k.1 k.2 k.4) (.cons (.mk' (.flat ⟨fun t u => bare_zeros k.1 k.2 (k.3.1 t u)⟩) .nil .nil) .nil))⟩),
    .over ⟨fun q m => have k := h.1 q m; .mk' (bare_hashed k.1 k.2 k.4) .nil .nil⟩⟩
structure BareTab (T : Ends.Terms) (t : Tab) : Prop where (cell : t.cell.table.kind ≠ .own) (own : Nears T [] t.own)
theorem BareTab.of {t n l} (a : t.table.kind ≠ .own) (b : Bares R) : BareTab T ⟨t, n, l, R⟩ := ⟨a, b⟩
structure BarePart (T : Ends.Terms) (P : Super.Hybrid.Part) : Prop where (tabs : All (BareTab T) P.tabs) (others : Nears T [] P.others) (promised : Nears T [] P.promised)
theorem BarePart.of {k l S} (a : All (BareTab T) l) (b : Bares R) (c : Bares S) : BarePart T ⟨k, l, R, S⟩ := ⟨a, b, c⟩
theorem bares_parted {K : String → Masks} (s : ∀ k, Bare (K k).switch) (m : ∀ k, All (·.2.kind ≠ .own) (K k).axes) {l} (h : All (BarePart T) l) :
    Bares (.all (l.map fun P => .all [(K P.kind).rules P.rules, { zero := P.tabs.flatMap (K P.kind).zeros }])) ∧
    Bares (.all (l.map fun P => .all [P.promised, { zero := P.laid.flatMap (K P.kind).zeros }])) :=
  ⟨.all (.over ⟨fun P u => have k := h.1 P u; .all (.cons (bares_masks (s _) (m _) (.all (.cons (.all (.over ⟨fun t v => (k.1.1 t v).2⟩)) (.cons k.2 .nil))))
      (.cons (.mk' (.flat ⟨fun t v => bare_zeros (s _) (m _) (k.1.1 t v).1⟩) .nil .nil) .nil))⟩),
    .all (.over ⟨fun P u => have k := h.1 P u; .all (.cons k.3 (.cons (.mk' (bare_hashed (s _) (m _) k.2) .nil .nil) .nil))⟩)⟩
/-- One step by the lemma whose conclusion has the goal's heads. -/
elab "headed" more:ident* : tactic => withMainContext do
  let g ← getMainGoal; let heads (e : Expr) := (e.getAppFn.constName, e.appArg!.headBeta.getAppFn.constName)
  let e := (← instantiateMVars (← g.getType)).headBeta
  if e.isMData then return ← replaceMainGoal [← g.replaceTargetDefEq e.consumeMData]
  let goal := heads e; let x := e.appArg!.headBeta
  if x.isAppOfArity ``Option.elim 5 && [``some, ``none].any (x.getArg! 2).isAppOf then
    return ← replaceMainGoal [← g.replaceTargetDefEq (mkApp e.appFn! (← whnfCore (← unfoldDefinition x)))]
  for c in more do
    let c ← resolveGlobalConstNoOverload c
    if heads (← getConstInfo c).type.getForallBody == goal then return ← replaceMainGoal (← g.apply (← mkConstWithFreshMVarLevels c))
  throwError "no lemma"
macro "bare" more:ident* : tactic => `(tactic| repeat' first
  | (show _ ≠ _; first | exact Kind.noConfusion | (apply_assumption -exfalso; done) | exact swap_kind ⟨rfl, rfl⟩ Kind.noConfusion) | exact ⟨rfl, rfl⟩ | ((fail_if_success show _ ≠ _); intro _)
  | (with_reducible apply_assumption -exfalso; done)
  | headed All.range All.over All.flat All.zipped All.filter All.take All.drop All.tail All.erase bare_number bares_laid bare_on BareKind.of BareTab.of BarePart.of bares_as bare_as bares_masks bare_zeros near_stepRules near_stepValue $more*
  | nearer | split | (apply All.any; intro a; fail_if_success (have : Spec.Ex := a)))
end Readable.Roll
