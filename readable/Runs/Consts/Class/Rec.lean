-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Str
/- Functions on lists and expressions by their recursors, which the kernel runs faster. -/
open KL KL.Spec KL.Menu
namespace Consts.Rec
noncomputable section
universe u v
variable {α : Type u} {β : Type v}
theorem append_is (a b : List α) : append a b = a ++ b := by rw [← append.eq]; rfl
@[reducible] def joined : Append (List α) := ⟨append⟩
@[swift] theorem joined_eq : @List.instAppend = @joined := funext fun _ => congrArg Append.mk (funext₂ fun a b => (append_is a b).symm)
@[swift] theorem filter_eq : @List.filter = @filter := filter.eq
@[swift] theorem flatMap_eq : @List.flatMap = @flatMap := flatMap.eq
@[swift] theorem find_eq : @List.find? = @find := find.eq
@[swift] theorem lookup_eq : @List.lookup = @lookup := lookup.eq
@[swift] theorem any_eq : @List.any = @some' := some'.eq
@[swift] theorem foldr_eq : @List.foldr = @foldr := foldr.eq
def among [BEq α] [LawfulBEq α] (a : α) (l : List α) : Decidable (a ∈ l) := .byTest (some' l (a == ·)) (by rw [← any_eq]; simp)
@[swift] theorem among_eq : @List.instDecidableMemOfLawfulBEq = @among := Subsingleton.elim ..
def forAll (p : α → Prop) [DecidablePred p] (l : List α) : Decidable (∀ a ∈ l, p a) := .byTest (every l (p ·)) (by rw [← every_eq]; simp)
@[swift] theorem forAll_eq : @List.decidableBAll = @forAll := Subsingleton.elim ..
def exists' (p : α → Prop) [DecidablePred p] (l : List α) : Decidable (∃ a ∈ l, p a) := .byTest (some' l (p ·)) (by rw [← any_eq]; simp)
@[swift] theorem exists_eq : @List.decidableBEx = @exists' := Subsingleton.elim ..
def sameVar (a b : Var) : Decidable (a = b) := .byTest (Bool.rec false (Nat.beq a.top b.top) (Nat.beq a.name b.name)) (by
  cases e : Nat.beq a.name b.name <;> cases a <;> cases b <;> simp_all [← Bool.not_eq_true])
@[swift] theorem sameVar_eq : @instDecidableEqVar = @sameVar := Subsingleton.elim ..
theorem both_is (a b : Bool) : decide (a ∧ b) = both a b := by cases a <;> cases b <;> rfl
theorem either_is (a b : Bool) : decide (a ∨ b) = either a b := by cases a <;> cases b <;> rfl
/-- A fold that takes add, mul and sum from their parts, and others as they are. -/
def fold {γ : Type} (own : Ex → γ) (add mul : Ex → γ → γ → γ) (sum : Var → Ex → γ → γ) (a : Ex) : γ :=
  Ex.rec (fun c => own (.num c)) (fun n l => own (.leaf n l)) (fun x y => own (.tie x y)) (fun x _ => add x) (fun x _ => mul x) sum a
theorem folds {γ : Type} {f own : Ex → γ} {add mul sum} (o : (∀ c, f (.num c) = own (.num c)) ∧ (∀ n l, f (.leaf n l) = own (.leaf n l)) ∧ ∀ x y, f (.tie x y) = own (.tie x y))
    (a : ∀ x y, f (.add x y) = add x (f x) (f y)) (m : ∀ x y, f (.mul x y) = mul x (f x) (f y)) (s : ∀ v x, f (.sum v x) = sum v x (f x)) : f = fold own add mul sum := funext fun x => by
  induction x <;> simp only [*] <;> rfl
def digits (fuel : ℕ) : ℕ → List Char := Nat.rec (fun _ => []) (fun _ ih n => Bool.rec (.ofNat (Nat.mod n 256) :: ih (Nat.div n 256)) [] (Nat.ble n 1)) fuel
theorem digits_eq : ∀ (l : List UInt8) (f), numberOf l ≤ f → digits f (numberOf l) = l.map (.ofNat ·.toNat) ∧ 0 < numberOf l
  | [], f, _ => by cases f <;> exact ⟨rfl, Nat.one_pos⟩
  | b :: l, f, h => by
    have e : numberOf (b :: l) = numberOf l * 256 + b.toNat := rfl; have := b.toNat_lt; have p := (digits_eq l _ le_rfl).2
    obtain _ | f := f; · omega
    refine ⟨?_, by omega⟩; show (Bool.rec (Char.ofNat (_ % 256) :: digits f (_ / 256)) [] (Nat.ble _ 1) : List Char) = _
    rw [Bool.eq_false_iff.2 fun x : Nat.ble (numberOf (b :: l)) 1 = true => by have := Nat.le_of_ble_eq_true x; omega, show numberOf (b :: l) / 256 = numberOf l by omega, show numberOf (b :: l) % 256 = b.toNat by omega, (digits_eq l f (by omega)).1]; rfl
/-- f n, on one term for all names that are equal, whose values the kernel keeps. -/
def named {γ : Type} (n : Nm) (f : Nm → γ) : γ := Nm.rec (fun k i s => let g (t : String) := Kind.rec (motive := fun _ => γ) (f ⟨.weight, i, t⟩) (f ⟨.guard, i, t⟩) (f ⟨.data, i, t⟩) (f ⟨.own, i, t⟩) (f ⟨.cell, i, t⟩) (f ⟨.long, i, t⟩) k
  Bool.rec (g s) (Nat.rec (g s) (fun m _ => g (ofList (digits m.succ m.succ))) (number s)) (every (bytes s) (Nat.ble ·.toNat 127))) n
theorem named_is {γ : Type} (n) (f : Nm → γ) : named n f = f n := by
  obtain ⟨k, i, s⟩ := n; unfold named; dsimp only; cases e : every (bytes s) _; · cases k <;> rfl
  have : ofList (digits (number s) (number s)) = s := by
    rw [number, (digits_eq _ _ le_rfl).1, ← ofList_eq]; refine .trans (congrArg _ ?_) String.ofList_toList; rw [toList_eq, toList, every_eq, e]; rfl
  generalize number s = m at this; cases m <;> dsimp only <;> (try rw [this]) <;> cases k <;> rfl
def atLeaf {γ : Type} (f : Ex → γ) : Ex → γ | .leaf n l => named n (f <| .leaf · l) | a => f a
theorem at_leaf {γ : Type} (f : Ex → γ) (n l) : f (.leaf n l) = atLeaf f (.leaf n l) := (named_is n (f <| .leaf · l)).symm
def free  := fold (Ex.free ) (fun _ => append) (fun _ => append) fun v _ x => x.filter (· ≠ v)
theorem free_eq : @Ex.free = @free := by exact folds ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ => (append_is ..).symm) (fun _ _ => (append_is ..).symm) fun _ _ => rfl
def names  := fold (atLeaf <| Ex.names ) (fun _ => append) (fun _ => append) fun _ _ x => x
theorem names_eq : @Ex.names = @names := by exact folds ⟨fun _ => rfl, fun _ _ => at_leaf .., fun _ _ => rfl⟩ (fun _ _ => (append_is ..).symm) (fun _ _ => (append_is ..).symm) fun _ _ => rfl
def as (g : Nm → Nm) := fold (Ex.as g) (fun _ => .add) (fun _ => .mul) fun v _ => .sum v
theorem as_eq : @Ex.as = @as := by funext g; exact folds ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
def sums (K : Masks) := fold (Masks.sums K) (fun _ => .add) (fun _ => .mul) fun v _ x => .sum v (K.masked v x)
theorem sums_eq : @Masks.sums = @sums := by funext K; exact folds ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
def fine (K : Masks) := fold (Masks.fine K) (fun _ => both) (fun _ => both) fun v _ x => K.known v ∧ x
theorem fine_eq : @Masks.fine = @fine := by funext K; exact folds ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ => both_is ..) (fun _ _ => both_is ..) fun _ _ => rfl
def nil (K : Menu.Parts) (a : Bool) (v : Var) (t : ℕ) := fold (atLeaf <| Parts.nil K a v t) (fun _ => both) (fun _ => either) fun u _ x => u ≠ v ∧ x
theorem nil_eq : @Parts.nil = @nil := by funext K a v t; exact folds ⟨fun _ => rfl, fun _ _ => at_leaf .., fun _ _ => rfl⟩ (fun _ _ => both_is ..) (fun _ _ => either_is ..) fun _ _ => rfl
def fit (K : Menu.Parts) (h : ℕ → Bool) (i : ℕ) := fold (atLeaf <| Parts.fit K h i) (fun _ => both) (fun _ => both) fun v a x => x ∧ (v = K.flat ∨ K.plain v ∨ ∃ r ∈ K.less, r.1 = v ∧ K.nil false v r.2.top a)
theorem fit_eq : @Parts.fit = @fit := by funext K h i; exact folds ⟨fun _ => rfl, fun _ _ => at_leaf .., fun _ _ => rfl⟩ (fun _ _ => both_is ..) (fun _ _ => both_is ..) fun _ _ => rfl
def layer (K : Menu.Parts) := fold (atLeaf <| Parts.layer K) (fun _ => max) (fun _ => max) fun _ _ x => x
theorem layer_eq : @Parts.layer = @layer := by funext K; exact folds ⟨fun _ => rfl, fun _ _ => at_leaf .., fun _ _ => rfl⟩ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
def ex (K : Menu.Parts) := fold (atLeaf <| Parts.ex K) (fun _ => .add) (fun _ => .mul) fun v _ x => if v = K.flat then .sum Parts.part (.sum Parts.group x) else .sum (K.short v) x
theorem ex_eq : @Parts.ex = @ex := by funext K; exact folds ⟨fun _ => rfl, fun _ _ => at_leaf .., fun _ _ => rfl⟩ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
def reads (k : List String) (D : Data) := fold (atLeaf <| Ex.reads k D) (fun _ => and) (fun _ => and) fun _ _ x => x
theorem reads_eq : @Ex.reads = @reads := by funext k D; exact folds ⟨fun _ => rfl, fun _ _ => at_leaf .., fun _ _ => rfl⟩ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
def leaves  := fold (atLeaf <| leavesOf ) (fun _ x y l => x (y l)) (fun _ x y l => x (y l)) fun _ _ x => x
theorem leaves_eq : @leavesOf = @leaves := by exact folds ⟨fun _ => rfl, fun _ _ => at_leaf .., fun _ _ => rfl⟩ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
def covers (M : Marks) (up : List (Nm × Option Var)) (a : Ex) : Bool := fold (atLeaf fun a up => M.covers up a) (fun _ x y up => both (x up) (y up))
  (fun a x y up => both (x up) (y (match a with | .leaf k [.num 0] => (k, none) :: up | .leaf k [.on [v]] => (k, some v) :: up | _ => up))) (fun v _ x up => x (up.filter (·.2 ≠ some v))) a up
theorem covers_eq : @Marks.covers = @covers := by
  funext M up a; induction a generalizing up; swap; · exact (congrFun (named_is _ fun n up => M.covers up (.leaf n _)) up).symm
  all_goals simp only [Marks.covers, both_is, *]; rfl
def alike : Ex → Ex → Bool := fold (fun | .num c, .num d => c = d | .leaf n l, .leaf m k => n = m ∧ l = k | .tie x y, .tie u v => x = u ∧ y = v | _, _ => false)
  (fun _ x y => fun | .add a b => both (x a) (y b) | _ => false) (fun _ x y => fun | .mul a b => both (x a) (y b) | _ => false) fun v _ x => fun | .sum u a => v = u ∧ x a | _ => false
theorem alike_iff (a b : Ex) : alike a b = true ↔ a = b := by
  induction a generalizing b <;> cases b <;> first
    | (show both (alike _ _) (alike _ _) = true ↔ _; simp [← both_is, *]) | (show decide (_ ∧ alike _ _ = true) = true ↔ _; simp [*]) | (show false = true ↔ _; simp) | exact decide_eq_true_iff.trans (by simp)
def sameEx (a b : Ex) : Decidable (a = b) := .byTest (alike a b) (alike_iff a b)
theorem sameEx_eq : @instDecidableEqEx = @sameEx := Subsingleton.elim ..
def pruned (z : Nm → List Spec.Ix → Bool) := fold (Menu.pruned z) (fun _ x y => if y = .num 0 then x else if x = .num 0 then y else .add x y) (fun _ x y => if x = .num 0 ∨ y = .num 0 then .num 0 else .mul x y) fun v _ x => if x = .num 0 then x else .sum v x
theorem pruned_eq : @Menu.pruned = @pruned := by funext z; exact folds ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
@[swift] theorem within_eq : @List.isSublist = @within := within.eq
#derive dedup := @List.dedup forAll_eq
@[swift] theorem dedup_eq : @List.dedup = @dedup := dedup.eq
end
end Consts.Rec
