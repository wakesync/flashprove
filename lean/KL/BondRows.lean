-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BondRows.lean: claims that two words have the same rows, and the check that they carry one layout's tensors to another's. -/
import KL.BridgeIndex
set_option linter.unusedSectionVars false
namespace KL.Bond
open KL.Bridge Spec Function
/-- A place in the first word and one in the second, on free variables. -/
abbrev Pairs := List (List Aff × List Aff)
def stated (q : List Aff × List Aff) : Claim := ⟨[], [⟨1, [], [(.leaf wts, q.1)]⟩, ⟨-1, [], [(.leaf guardWts, q.2)]⟩]⟩
/-- Untrusted: the pairs that a rule states. -/
def pairsOf (R : Props) : Pairs := R.claims.filterMap fun | ⟨_, [⟨_, _, [(_, a)]⟩, ⟨_, _, [(_, b)]⟩]⟩ => some (a, b) | _ => none
/-- Untrusted: the values of a pattern's variables at a place, the largest stride first. -/
def share : List (ℕ × Var) → ℕ → List (ℕ × Var) → List (Var × Aff)
  | [], _, _ => []
  | (n, v) :: l, c, ms => let q := ms.partition (·.1 % n = 0); (v, ⟨c / n, q.1.map fun m => (m.1 / n, m.2)⟩) :: share l (c % n) q.2
def values (pattern place : List Aff) : List (Var × Aff) := (pattern.zip place).flatMap fun (x, y) => share (x.ms.mergeSort (·.1 ≥ ·.1)) (y.c - x.c) y.ms
variable (P : Pairs)
def paired (a b : List Aff) : Bool := P.any fun q => let ps := values q.1 a
  List.Forall₂ (fun x y : Aff => (x.sub (subBy ps)).same y) q.1 a ∧ List.Forall₂ (fun x y : Aff => (x.sub (subBy ps)).same y) q.2 b ∧ ∀ x ∈ ps, x.2.most ≤ x.1.top
def Term.alike (t u : Term) : Bool := t.coef = u.coef ∧ t.bound = u.bound ∧ List.Forall₂ (fun f g : Factor => f.1 matches .leaf _ ∧ g.1 matches .leaf _ ∧ paired P f.2 g.2 ∨ f.1.ids = [] ∧ f = g) t.fs u.fs
def terms (ts us : List Term) : Bool := List.Forall₂ (Term.alike P · ·) ts us
def Entry.alike (x y : Entry) : Bool := x.groups = y.groups ∧ x.groups.flatten.Nodup ∧ terms P x.body y.body
/-- Each tensor of this kind in the second list is in the first, at paired places. Of entries with one name the first is the tensor. -/
def carries (kind : Kind) (E E' : List Entry) : Bool := ∀ y ∈ E', y.n.kind = kind → (E'.find? (·.n = y.n)).all fun z => (E.find? (·.n = y.n)).any (Entry.alike P · z)
def covers (kind : Kind) (E E' : List Entry) : Bool := ∀ x ∈ E, x.n.kind = kind → ∃ y ∈ E', y.n = x.n

variable {p : ℕ} [Big p] (w s : List ℕ → ZMod p)
def Equal : Prop := ∀ q ∈ P, ∀ e, Ok e → w (q.1.map (Aff.val e)) = s (q.2.map (Aff.val e))
/-- The tensors that the second list names are the same under both readings. -/
def Agree (kind : Kind) (E E' : List Entry) : Prop := ∀ y ∈ E', y.n.kind = kind → Bridge.read E (fun _ => w) y.n = Bridge.read E' (fun _ => s) y.n
variable {P w s}
theorem Equal.swap (h : Equal P w s) : Equal (P.map .swap) s w := List.forall_mem_map.2 fun q m e he => (h q m e he).symm
theorem equal_of {G : Ground p} {σ : Leaves (ZMod p)} {R : Props} (k : R.Holds G σ 0 0) {shape} (m : ∀ q ∈ P, stated q ∈ R.claims ∧ inShape q.2 shape) : Equal P (σ wts) (clip shape (σ guardWts)) := fun q a e he => by
  have := k.1 _ (m q a).1 e he 0 fun _ _ => rfl
  rw [clip_in _ (RulesKit.inShape_val (m q a).2 he)]
  simpa [stated, cube, sumT, Term.val, sumOver, prodF, Head.val, add_neg_eq_zero] using this
variable (h : Equal P w s)
include h
theorem paired_ok {a b} (k : paired P a b) {e} (he : Ok e) : w (a.map (Aff.val e)) = s (b.map (Aff.val e)) := by
  obtain ⟨q, m, k⟩ := List.any_eq_true.1 k
  obtain ⟨x, y, z⟩ := of_decide_eq_true k
  have one {l l' : List Aff} (g : List.Forall₂ (fun x y : Aff => (x.sub (subBy (values q.1 a))).same y) l l') : l.map (Aff.val fun u => (subBy (values q.1 a) u).val e) = l'.map (Aff.val e) := by
    induction g; rfl; rename_i g _ ih; rw [List.map_cons, List.map_cons, ih, ← Aff.val_sub, Aff.same_val g]
  rw [← one x, ← one y]; exact h q m _ (subBy_ok z he)
theorem terms_ok {ts us} (k : terms P ts us) {e} (he : Ok e) : sumT (fun _ => w) e ts 0 = sumT (fun _ => s) e us 0 := by
  replace k := of_decide_eq_true k
  unfold sumT; congr 1
  induction k; rfl
  rename_i t u _ _ g _ ih
  obtain ⟨a, b, c⟩ := of_decide_eq_true g
  rw [List.map_cons, List.map_cons, ih, Term.val, Term.val, a, b]
  refine congrArg (fun x => _ * x :: _) (sumOver_congr _ he fun e he _ => ?_)
  unfold prodF; congr 1
  generalize t.fs = fs, u.fs = gs at c
  induction c; rfl
  rename_i f g _ _ c _ ih
  rw [List.map_cons, List.map_cons, ih]; congr 1
  obtain ⟨f, a⟩ := f; obtain ⟨g, b⟩ := g
  rcases c with ⟨x, y, z⟩ | ⟨x, ⟨⟩⟩
  · cases f <;> cases x; cases g <;> cases y; exact paired_ok h z he
  · cases f <;> first | rfl | cases x
theorem carries_ok {kind E E'} (k : carries P kind E E') : Agree w s kind E E' := fun y m c => funext fun l => by
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, m, decide_eq_true rfl⟩ : (E'.find? (·.n = y.n)).isSome)
  have n : z.n = y.n := of_decide_eq_true (List.find?_some e :)
  have k := of_decide_eq_true k y m c; rw [e, Option.all_some, ← n] at k
  obtain ⟨x, e', a⟩ := (Option.any_eq_true _ _).1 k
  obtain ⟨g, apart, a⟩ := of_decide_eq_true a
  rw [Bridge.read, Bridge.read, e, ← n, e', Option.elim_some, Option.elim_some, ← g]
  refine if_ctx_congr .rfl (fun k => terms_ok h a (Run.envAt_ok apart ?_).1) fun _ => rfl
  generalize x.groups = gs at k; clear * - k; induction k; exact .nil
  simp only [List.zipWith, List.flatten_cons, tops, List.map_append]; exact List.rel_append (digits_in ‹_›) ‹_›
omit h in
theorem Agree.tensors {kind E E'} (a : Agree w s kind E E') (c : covers kind E E') : tensors kind E w = tensors kind E' s := by
  funext i key l
  by_cases k : ∃ y ∈ E', y.n = ⟨kind, i, key⟩
  · obtain ⟨y, m, e⟩ := k; rw [Bridge.tensors, Bridge.tensors, ← e, a y m (e ▸ rfl)]
  have none {E : List Entry} (k : ¬∃ y ∈ E, y.n = ⟨kind, i, key⟩) (x : List ℕ → ZMod p) : Bridge.tensors kind E x i key l = 0 := by
    rw [Bridge.tensors, Bridge.read, List.find?_eq_none.2 fun y m e => k ⟨y, m, of_decide_eq_true e⟩]; exact ZMod.valMinAbs_zero _
  rw [none k, none fun ⟨x, m, e⟩ => k (e ▸ of_decide_eq_true c x m (e ▸ rfl))]
end KL.Bond
