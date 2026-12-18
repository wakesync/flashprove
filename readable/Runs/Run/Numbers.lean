-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Run.Quick
import Protocol.Tensor
/- Faster forms of tests and of arithmetic on whole rationals. -/
noncomputable section
open Readable Quick
universe u v
def Nat.decEq.quick (n m : ℕ) : Decidable (n = m) := delta% Decidable.byTest (n.beq m) (by simp)
theorem Nat.decEq.quick_eq : Nat.decEq = Nat.decEq.quick := Subsingleton.elim ..
def instDecidableEqNat.quick : DecidableEq ℕ := delta% Nat.decEq.quick
theorem instDecidableEqNat.quick_eq : instDecidableEqNat = instDecidableEqNat.quick := Subsingleton.elim ..
def String.code (s : String) : ℕ := String.rec (fun b _ => Nat.add (List.rec 1 (fun x _ n => Nat.add (Nat.mul n 256) x.toNat) b.data.toList) 0) s
theorem String.code_inj (s t : String) (h : s.code = t.code) : s = t := by
  obtain ⟨⟨⟨a⟩⟩, _⟩ := s; obtain ⟨⟨⟨b⟩⟩, _⟩ := t
  have pos (l : List UInt8) : 1 ≤ (List.rec 1 (fun x _ n => Nat.add (Nat.mul n 256) x.toNat) l : ℕ) := by induction l <;> simp_all; omega
  suffices a = b by subst this; rfl
  simp only [String.code] at h; clear * - h pos
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons y b => have := pos b; simp at h this; omega
  | cons x a ih => cases b with
    | nil => have := pos a; simp at h this; omega
    | cons y b => have := x.toNat_lt; have := y.toNat_lt; simp at h ih; rw [ih b (by omega), UInt8.toNat_inj.1 (show x.toNat = y.toNat by omega)]
def String.decEq.quick (s t : String) : Decidable (s = t) := delta% Decidable.byTest (s.code.beq t.code) ⟨fun h => s.code_inj t (Nat.eq_of_beq_eq_true h), fun e => e ▸ Nat.beq_refl _⟩
theorem String.decEq.quick_eq : String.decEq = String.decEq.quick := Subsingleton.elim ..
def instDecidableEqString.quick : DecidableEq String := delta% String.decEq.quick
theorem instDecidableEqString.quick_eq : instDecidableEqString = instDecidableEqString.quick := Subsingleton.elim ..
def List.instDecidableMemOfLawfulBEq.quick {α : Type u} [BEq α] [LawfulBEq α] (a : α) (l : List α) : Decidable (a ∈ l) :=
  .byTest (Consts.Rec.some' l (a == ·)) (by rw [← Consts.Rec.some'.eq]; simp)
theorem List.instDecidableMemOfLawfulBEq.quick_eq : @List.instDecidableMemOfLawfulBEq.{u} = @List.instDecidableMemOfLawfulBEq.quick := Subsingleton.elim ..
theorem Quick.both (x y : Bool) : @Bool.rec (fun _ => Bool) false x y = (y && x) := by cases y <;> rfl
theorem Int.same_iff (a b : ℤ) : a.same b = true ↔ a = b := by cases a <;> cases b <;> simp [same]
def Int.decEq.quick (a b : ℤ) : Decidable (a = b) := .byTest (a.same b) (a.same_iff b)
theorem Int.decEq.quick_eq : Int.decEq = Int.decEq.quick := Subsingleton.elim ..
def instDecidableEqRat.quick : DecidableEq ℚ := fun a b => .byTest (Bool.rec false (a.1.same b.1) (a.2.beq b.2)) (by simp [both, Int.same_iff, and_comm]; exact ⟨fun h => Rat.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩)
theorem instDecidableEqRat.quick_eq : instDecidableEqRat = instDecidableEqRat.quick := Subsingleton.elim ..
def Quick.whole (n : ℤ) : ℚ := ⟨n, 1, by decide, by simp⟩
def Int.add.quick := delta% Consts.add
theorem Int.add.quick_eq : Int.add = Int.add.quick := Consts.add.eq
def Int.mul.quick := delta% Consts.mul
theorem Int.mul.quick_eq : Int.mul = Int.mul.quick := Consts.mul.eq
def Quick.onWhole (f : ℤ → ℤ → ℤ) (g : ℚ → ℚ → ℚ) (a b : ℚ) : ℚ := Bool.rec (g a b) (whole (f a.1 b.1)) (Nat.beq (Nat.mul a.2 b.2) 1)
theorem Quick.onWhole_eq {f g} (h : ∀ m n : ℤ, g m n = f m n) : g = onWhole f g := by
  funext a b; unfold onWhole; cases e : Nat.beq (a.2.mul b.2) 1; · rfl
  simp at e; rw [← (Rat.den_eq_one_iff a).1 e.1, ← (Rat.den_eq_one_iff b).1 e.2]; exact h ..
def Rat.add.quick := onWhole Int.add.quick Rat.add
theorem Rat.add.quick_eq : Rat.add = Rat.add.quick := onWhole_eq fun m n => Int.add.quick_eq ▸ (Int.cast_add m n).symm
def Rat.mul.quick := onWhole Int.mul.quick Rat.mul
theorem Rat.mul.quick_eq : Rat.mul = Rat.mul.quick := onWhole_eq fun m n => Int.mul.quick_eq ▸ (Int.cast_mul m n).symm
def Readable.instDecidableEqAxis.quick : DecidableEq Axis := fun a b => .byTest (Axis.rec (fun n s c k m => Axis.rec (fun n' s' c' k' m' =>
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (List.rec (List.rec true (fun _ _ _ => false) m') (fun _ _ _ => decide (m = m')) m)
    (Bool.rec (Bool.rec true false c') c' c)) (n.code.beq n'.code)) (k.beq k')) (s.beq s')) b) a) <| by
  obtain ⟨n, s, c, k, m⟩ := a; obtain ⟨n', s', c', k', m'⟩ := b
  have := String.code_inj n n'
  simp only [both]; cases c <;> cases c' <;> cases m <;> cases m' <;> simp <;> grind
theorem Readable.instDecidableEqAxis.quick_eq : instDecidableEqAxis = instDecidableEqAxis.quick := Subsingleton.elim ..
/-- The kernel has no step for log2. Halving finds it, for numbers under 2 ^ 4096. -/
def Quick.halving (n : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun k => k) fun i r k =>
  Bool.rec (force r (Nat.add k (Nat.shiftLeft 1 i))) (r k) (Nat.beq (Nat.shiftRight n (Nat.add k (Nat.shiftLeft 1 i))) 0)
def Nat.log2.quick (n : ℕ) : ℕ := force (n := n) fun n => force (n := halving n (Bool.rec 12 5 (Nat.ble n 4294967295)) 0) fun k => Bool.rec (Nat.log2 n) k (Nat.beq (Nat.shiftRight n k) 1)
theorem Nat.log2.quick_eq : Nat.log2 = Nat.log2.quick := by
  funext n; simp only [quick, force_eq]; generalize halving .. = k; cases h : Nat.beq _ 1; · rfl
  replace h : n / 2 ^ k = 1 := Nat.shiftRight_eq_div_pow .. ▸ Nat.eq_of_beq_eq_true h
  have p : 0 < 2 ^ k := by positivity
  rw [Nat.div_eq_iff p] at h; exact Nat.log2_eq_log_two.trans (Nat.log_eq_of_pow_le_of_lt_pow (m := k) (by omega) (by omega))
def Nat.size.quick (n : ℕ) : ℕ := Bool.rec (Nat.add (Nat.log2.quick n) 1) 0 (Nat.beq n 0)
theorem Nat.size.quick_eq : Nat.size = Nat.size.quick := by
  funext n; unfold quick; rw [← Nat.log2.quick_eq]; obtain _ | n := n; · exact Nat.size_zero
  exact eq_of_forall_ge_iff fun k => Nat.size_le.trans (Nat.log2_lt n.succ_ne_zero).symm
def Readable.log2.quick (n : ℕ) : ℕ := Bool.rec (Nat.add (Nat.log2.quick (Nat.sub n 1)) 1) 0 (Nat.ble n 1)
theorem Readable.log2.quick_eq : log2 = log2.quick := by
  funext n; unfold log2 quick; rw [← Nat.log2.quick_eq]; cases h : n.ble 1 <;> simp [← Bool.not_eq_true] at h ⊢
  · rw [Nat.log2_eq_log_two]; apply le_antisymm
    · exact (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.le_of_pred_lt (Nat.lt_pow_succ_log_self (by decide) _))
    · exact (Nat.lt_clog_iff_pow_lt (by decide)).2 (by have := Nat.pow_log_le_self 2 (show n - 1 ≠ 0 by omega); omega)
  · exact Nat.clog_of_right_le_one h 2
def Array.extract.quick {α : Type u} (a : Array α) (start : ℕ := 0) (stop : ℕ := a.size) : Array α := ⟨a.1.extract start stop⟩
theorem Array.extract.quick_eq : @Array.extract.{u} = @Array.extract.quick := by funext α ⟨a⟩ i j; simp [quick]
def Quick.past {α : Type u} (l : List α) : ℕ → List α := Nat.rec l fun _ r => r.drop 32
theorem Quick.nth_eq {α : Type u} (d : α) (l i) : Consts.nth l d i = l.getD i d := by rw [← Consts.nth.eq]
theorem Quick.past_eq {α : Type u} (l : List α) (k) : past l k = l.drop (32 * k) := by unfold past; induction k <;> simp_all [Nat.mul_succ]
def List.get!Internal.quick {α : Type u} [Inhabited α] (l : List α) (i : ℕ) : α := Consts.nth (past l (Nat.div i 32)) default (Nat.mod i 32)
theorem List.get!Internal.quick_eq : @List.get!Internal.{u} = @List.get!Internal.quick := by
  funext α _ l i; show l[i]! = Consts.nth (past l (i / 32)) default (i % 32); simp [nth_eq, past_eq, Nat.div_add_mod]
def Array.get!Internal.quick {α : Type u} [Inhabited α] (a : Array α) (i : ℕ) : α := List.get!Internal.quick a.1 i
theorem Array.get!Internal.quick_eq : @Array.get!Internal.{u} = @Array.get!Internal.quick := by
  funext α _ ⟨a⟩ i; rw [quick, ← List.get!Internal.quick_eq]; show (Array.mk a)[i]! = a[i]!; simp
theorem Quick.from_eq (n s) : Consts.counted n s = List.range' s n := by rw [← Consts.counted.eq]
def List.range.quick (n : ℕ) : List ℕ := Consts.counted n 0
theorem List.range.quick_eq : List.range = List.range.quick := by funext n; rw [quick, from_eq, List.range_eq_range']
def Array.range.quick (n : ℕ) : Array ℕ := ⟨Consts.counted n 0⟩
theorem Array.range.quick_eq : Array.range = Array.range.quick := by funext n; ext1; simp [quick, from_eq]; simp [quick, from_eq]
def Array.map.quick {α : Type u} {β : Type v} (f : α → β) (a : Array α) : Array β := ⟨Consts.mapped f a.1⟩
theorem Array.map.quick_eq : @Array.map.{u, v} = @Array.map.quick := by funext α β f ⟨a⟩; simp [quick, ← Consts.mapped.eq]
theorem List.countP.quick_eq : @List.countP.{u} = @List.countP.quick := quick.eq
theorem List.length.quick_eq : @List.length.{u} = @List.length.quick := List.length_eq_lengthTR.trans quick.eq
def Array.modify.quick {α : Type u} (a : Array α) (i : ℕ) (f : α → α) : Array α := ⟨a.1.modify i f⟩
theorem Array.modify.quick_eq : @Array.modify.{u} = @Array.modify.quick := by funext α ⟨a⟩ i f; simp [quick]
def Quick.codes (s : String) : List ℕ := let b := s.toByteArray.data.toList.map (·.toNat); cond (b.all (·.ble 127)) b (s.toList.map (·.toNat))
theorem Quick.codes_eq (s : String) : codes s = s.toList.map (·.toNat) := by
  unfold codes; dsimp only; rw [← String.utf8Encode_toList, List.utf8Encode, List.data_toByteArray]; generalize s.toList = l
  cases h : List.all _ _; rfl; simp only [cond_true]; induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.flatMap_cons, List.map_append, List.all_append, Bool.and_eq_true] at h ⊢; rw [ih h.2, List.map_cons]; congr 1
    have k := h.1; revert k; fun_cases String.utf8EncodeChar c <;> simp_all +zetaDelta <;> omega
theorem Quick.before_iff (l m : List Char) : before (l.map (·.toNat)) (m.map (·.toNat)) = true ↔ l < m := by
  rw [← before.eq]; induction l generalizing m <;> cases m <;> simp_all [List.cons_lt_cons_iff, BEq.beq, Char.toNat_inj]; rfl
def String.decidableLT.quick (s t : String) : Decidable (s < t) := .byTest (before (codes s) (codes t)) (by rw [codes_eq, codes_eq]; exact before_iff ..)
theorem String.decidableLT.quick_eq : String.decidableLT = String.decidableLT.quick := Subsingleton.elim ..
theorem Quick.sameList_eq (l m : List ℕ) : sameList l m = decide (l = m) := by
  rw [← sameList.eq, Bool.eq_iff_iff]; induction l generalizing m <;> cases m <;> simp_all [List.beq, BEq.beq]
def Readable.foretell.quick (key x : List ℕ) : P Unit := fun s => Bool.rec (.ok () { s with foretold := ⟨(key, x) :: s.foretold.1⟩ }) (.error "noted twice" s)
  (seen s.foretold.1 (sameList key ·.1))
theorem Readable.foretell.quick_eq : foretell = foretell.quick := by
  funext key x s; let _ : BEq (List ℕ) := instBEqOfDecidableEq
  have e (l : List (List ℕ × List ℕ)) : seen l (sameList key ·.1) = (Assoc.mk l).contains key := by
    show _ = (@List.lookup _ _ instBEqOfDecidableEq key l).isSome
    rw [← seen.eq]; induction l with | nil => rfl | cons q l ih => simp only [sameList_eq] at ih ⊢; rw [List.any_cons, ih, List.lookup_cons]; by_cases h : key = q.1 <;> simp [h, beq_false_of_ne]
  unfold quick; rw [e]; show (require (!s.foretold.contains key) _ >>= _) s = _
  cases h : s.foretold.contains key; swap; rfl
  have : s.foretold.insert key x = ⟨(key, x) :: s.foretold.1⟩ := congrArg (Assoc.mk <| _ :: ·) (List.filter_eq_self.2 fun q m => by
    replace h : (@List.lookup _ _ instBEqOfDecidableEq key s.foretold.1).isSome = false := h
    rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, List.lookup_eq_none_iff] at h; exact decide_eq_true (bne_iff_ne.1 (h q m)).symm)
  rw [← this]; rfl
def List.range'.quick (s n : ℕ) (step : ℕ := 1) : List ℕ := Consts.mapped (fun i => Nat.add s (Nat.mul step i)) (List.range.quick n)
theorem List.range'.quick_eq : @List.range' = @List.range'.quick := by
  funext s n k; rw [quick, ← List.range.quick_eq, ← Consts.mapped.eq]; exact List.ext_getElem (by simp) (by simp)
theorem Readable.Kernel.most_test (l : List ℕ) (n) : l.foldl max n = most.quick l n := by rw [← most.quick.eq]; simp only [← max_test]
end
