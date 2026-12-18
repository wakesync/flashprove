-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The order of stages and the names of weights, with sets of numbers as bits. -/
import Protocol.ForProofs.Order
import Run.Numbers
noncomputable section
namespace Readable.Kernel
open Model List
variable {α β : Type}
/-- k n, after n is evaluated. -/
def now (n : ℕ) (k : ℕ → β) : β := Nat.rec (k 0) (fun m _ => k m.succ) n
def nowAll (f : α → (α → β) → β) (l : List α) : (List α → β) → β := List.rec (· []) (fun a _ r k => f a fun a => r fun l => k (a :: l)) l
def nowBoth {γ : Type} (f : α → (α → β) → β) (g : γ → (γ → β) → β) (x : α × γ) (k : α × γ → β) : β := f x.1 fun a => g x.2 fun c => k (a, c)
theorem now_eq : @now β = fun n k => k n := by funext n; cases n <;> rfl
theorem nowAll_eq : nowAll (fun (a : α) (k : α → β) => k a) = fun l k => k l := by funext l; induction l <;> simp_all [nowAll]
theorem nowBoth_eq {γ} : nowBoth (fun (a : α) (k : α → β) => k a) (fun (c : γ) k => k c) = fun x k => k x := rfl
/-- A set of numbers as the bits of one. -/
def bits (l : List ℕ) : ℕ := List.rec 0 (fun i _ m => m.lor (Nat.shiftLeft 1 i)) l
def has (m i : ℕ) : Bool := ((m.shiftRight i).land 1).beq 1
theorem has_eq (m i : ℕ) : has m i = m.testBit i := by
  rw [Bool.eq_iff_iff, has, Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, ← Nat.and_one_is_mod, ← Nat.shiftRight_eq_div_pow]; rfl
theorem has_cons (m i j : ℕ) : has (m.lor (Nat.shiftLeft 1 j)) i = (has m i || decide (j = i)) := by
  rw [has_eq, has_eq, ← Nat.testBit_two_pow, ← Nat.testBit_or, ← Nat.one_shiftLeft]; rfl
theorem has_bits {l i} : has (bits l) i = true ↔ i ∈ l := by
  induction l with | nil => simp [bits, has_eq] | cons j l ih => erw [has_cons, Bool.or_eq_true, ih]; simp [or_comm, eq_comm]
theorem has_mem (l i) : has (bits l) i = decide (i ∈ l) := Bool.eq_iff_iff.2 (has_bits.trans decide_eq_true_iff.symm)
abbrev Numbers := List ℕ × List Reader × List ℕ
def nowBool (b : Bool) (k : Bool → β) : β := cond b (k true) (k false)
def nowReader (t : Reader) (k : Reader → β) : β := now t.1 fun a => nowBool t.2 fun b => nowAll now t.3 fun c => nowBool t.4 fun d => k ⟨a, b, c, d⟩
theorem nowReader_eq : @nowReader β = fun t k => k t := by
  funext ⟨_, b, _, d⟩ _; cases b <;> cases d <;> simp [nowReader, nowBool, now_eq, nowAll_eq]
def inTurn (first : ℕ) (l : List Numbers) : List ℕ → Bool := List.rec (fun _ => true) (fun x later next hashed =>
  nowAll now (x.1 ++ hashed) fun hashed => now ((hashed ++ x.2.1.map (·.id)).foldl max 0) fun newest =>
  let staying := (later.flatMap (·.2.1)).filter (·.id ≤ newest); let all := x.2.1 ++ staying
  nowAll now ((all.filter (·.hashed)).map (·.id)) fun fixed => now (bits fixed) fun H => now (bits (staying.map (·.id))) fun S => now (bits (x.2.1.map (·.id))) fun C =>
  hashed.isPerm fixed && (x.2.2.all (fun i => i < first || (has C i || has S i)) && (all.all (fun t => t.reads.all fun i => i < first || (has H i || i ≤ t.id && (has C i || has S i))) &&
    (x.2.1.all (fun t => first ≤ t.id && (t.inPlace && t.reads.all fun i => i < first || (i = t.id || has S i))) && next (hashed.filter (!has C ·)))))) l
def inBits (first : ℕ) (hashed : List ℕ) (l : List Numbers) : Bool :=
  now first fun first => nowAll (nowBoth (nowAll now) (nowBoth (nowAll nowReader) (nowAll now))) l (inTurn first · hashed)
theorem inBits_eq : inOrder = inBits := by
  funext first hashed l; simp only [inBits, now_eq, nowAll_eq, nowBoth_eq, nowReader_eq]
  induction l generalizing hashed; · rfl
  rename_i ih; rw [inOrder, ih, Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [inTurn, now_eq, nowAll_eq, has_mem, removeAll, elem_eq_mem, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, all_eq_true, map_append, mem_append]
  refine and_congr_right' (and_congr_right' (and_congr_left' (forall₄_congr fun _ _ _ _ => or_congr_right ?_)))
  simp only [mem_map, mem_filter, mem_append]; grind
def tag (s : String) : ℕ := s.code % 262139
def declaring (oracle width : ℕ) (old : List Atom) (l : List (Shape × ℕ)) : ℕ → List Atom → P (List Atom) := List.rec (fun _ new => pure (old ++ new.reverse)) (fun y _ next seen new => do
  let x := y.1; let w := Atom.laid { id := ← fresh, name := x.name, axes := x.rows ++ x.columns, kind := .weight oracle y.2 x.rows.length (x.line width), reads := [oracle], bits := x.bits }
  now (tag x.name) fun n => do
    require (proper w.axes && (!has seen n || (old ++ new.reverse).all (·.name ≠ x.name))) s!"the weights {x.name}"; now (seen.lor (Nat.shiftLeft 1 n)) (next · (w :: new))) l
def declared (shapes : List Shape) (width : ℕ) : R ℕ := fun s => do
  let oracle ← fresh; now (bits (s.weights.map (tag ·.name))) fun seen => return (oracle, { s with weights := ← declaring oracle width s.weights shapes.zipIdx seen [] })
theorem declared_eq : @declare = declared := by
  funext shapes width s; simp only [declare, declared, now_eq]; show (_ : R ℕ).run s = _
  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, StateT.run_pure]; refine bind_congr fun oracle => ?_
  generalize shapes.zipIdx = l
  suffices ∀ new seen old, s.weights = old ++ reverse new → (∀ w ∈ s.weights, has seen (tag w.name)) → _ = (return (oracle, { s with weights := ← declaring oracle width old l seen new }) : P _) from
    this [] _ _ (append_nil _).symm fun _ m => has_bits.2 (mem_map_of_mem m)
  induction l generalizing s <;> intro new seen old e h
  · simp [declaring, ← e]
  rename_i y _ ih
  have t : (!has seen (tag y.1.name) || s.weights.all (·.name ≠ y.1.name)) = s.weights.all (·.name ≠ y.1.name) := by
    cases k : has seen (tag y.1.name) <;> simp; exact fun w m u => by simpa [u, k] using h w m
  simp only [declaring, now_eq, ← e, t, forIn_cons, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, StateT.run_get, StateT.run_modify, Bool.decide_and, Bool.decide_eq_true] at ih ⊢
  refine bind_congr fun i => bind_congr fun _ => ih _ _ _ _ (by simp [e]) (forall_mem_append.2 ⟨fun w m => by rw [has_cons, h w m]; rfl,
    forall_mem_singleton.2 (by rw [has_cons]; simp [Atom.laid])⟩)
end Readable.Kernel
