-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundTurn.lean: fair pairs of weights, the cells of one state, and the tosses from one state cut off at a budget.
-/
import FaceProof.RoundSpot

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

namespace Fair
variable {U U' : Set Bytes} {F G F' G' : _root_.HashCore.Game.Fn → ℝ≥0∞}

theorem zero (e : ∀ g, F g = 0) : Fair U F G := fun _ => avg_mono fun _ => (e _).le.trans bot_le

theorem add (h : Fair U F G) (h' : Fair U F' G') : Fair U (fun g => F g + F' g) fun g => G g + G' g := fun g => by
  rw [avg_add, avg_add]; exact add_le_add (h g) (h' g)

theorem fix (h : ∀ g₀ : _root_.HashCore.Game.Fn, ∃ F₀ G₀, Fair U F₀ G₀ ∧ ∀ g, (∀ y ∉ U, g y = g₀ y) → F g ≤ F₀ g ∧ G₀ g ≤ G g) : Fair U F G :=
  fun g => by
  obtain ⟨F₀, G₀, f, e⟩ := h g
  exact (avg_mono fun _ => (e _ fun _ n => if_neg n).1).trans ((f g).trans (avg_mono fun _ => (e _ fun _ n => if_neg n).2))

theorem le (h : Fair U F' G') (a : ∀ g, F g ≤ F' g) (b : ∀ g, G' g ≤ G g) : Fair U F G :=
  fix fun _ => ⟨_, _, h, fun g _ => ⟨a g, b g⟩⟩

theorem split (s : U ⊆ U') (F : _root_.HashCore.Game.Fn → ℝ≥0∞) (g : _root_.HashCore.Game.Fn) : avg (fun a : Game.Sh → Dig => F (mix U' (ext a) g)) =
    avg fun b : Game.Sh → Dig => avg fun a : Game.Sh → Dig => F (mix U (ext a) (mix U' (ext b) g)) := by
  let sw : (Game.Sh → Dig) × (Game.Sh → Dig) → (Game.Sh → Dig) × (Game.Sh → Dig) := fun z =>
    (fun y => if y.1 ∈ U then z.1 y else z.2 y, fun y => if y.1 ∈ U then z.2 y else z.1 y)
  have inv : Function.Involutive sw := fun z => by
    ext y <;> by_cases m : y.1 ∈ U <;> simp [sw, m]
  let K : (Game.Sh → Dig) → ℝ≥0∞ := fun a => F (mix U' (ext a) g)
  have e1 : avg K = avg fun z : (Game.Sh → Dig) × (Game.Sh → Dig) => K z.1 := by
    rw [avg_prod]; exact (avg_const _).symm
  show avg K = _
  rw [e1, ← avg_equiv inv.toPerm, avg_prod]
  refine congrArg avg (funext fun b => congrArg avg (funext fun a => ?_))
  have : mix U' (ext (sw (a, b)).1) g = mix U (ext a) (mix U' (ext b) g) := by
    funext y
    by_cases m : y ∈ U
    · simp [mix, ext, sw, m, s m]
    · simp [mix, ext, sw, m]
  simp only [K, Function.Involutive.coe_toPerm, this]

theorem mono (h : Fair U F G) (s : U ⊆ U') : Fair U' F G := fun g => by
  rw [split s F, split s G]; exact avg_mono fun _ => h _

theorem toss {Label : Type} (names : List Label) (ι : Label → Bytes) (inj : ∀ a ∈ names, ∀ b ∈ names, ι a = ι b → a = b)
    (sh : ∀ a, (ι a).length ≤ 64) (mem : ∀ a ∈ names, ι a ∈ U) (event : List Bytes → Prop) {B : ℝ≥0∞}
    (small : chance names event ≤ B) :
    Fair U (fun g => if event (names.map fun a => (g (ι a)).bytes) then 1 else 0) fun _ => B := fun g => by
  have c := (Ch.cells (I := {a // a ∈ names}) (fun a => ι a.1) (fun a b e => Subtype.ext (inj _ a.2 _ b.2 e)) (fun a => sh a.1)
    {D | event (names.attach.map fun a => (D a).bytes)}).mono (U' := U) (by rintro _ ⟨a, rfl⟩; exact mem _ a.2) g
  rw [avg_const]
  refine le_trans (le_of_eq ?_) (c.trans (le_trans (le_of_eq ?_) small))
  · refine congrArg avg (funext fun a => if_congr ?_ rfl rfl)
    simp only [Set.mem_setOf_eq]
    rw [List.attach_map_val (f := fun n => (mix U (ext a) g (ι n)).bytes)]
  · rw [chance, prob_uniform, prob_uniform, ← avg_equiv (Equiv.arrowCongr (Equiv.refl {a // a ∈ names}) digEquiv)]
    refine congrArg avg (funext fun a => if_congr ?_ rfl rfl)
    simp only [Set.mem_setOf_eq, digestBytes_eq]
    rfl

end Fair

/-! ## Cells -/

theorem use_cellIn (s : Dig) (c : Cell) : use (cellIn s c) = match c with | .coin _ => 3 | .place _ => 8 | .bits _ _ => 12 := by
  cases c <;> exact use_hInput (by omega) _

theorem name_cellIn (s : Dig) : ∀ c : Cell, name (cellIn s c) = s
  | .coin _ | .place _ => name_hInput _ _ _
  | .bits _ _ => by rw [cellIn, List.append_assoc]; exact name_hInput _ _ _

theorem short_cellIn (s : Dig) (c : Cell) : (cellIn s c).length ≤ 64 := by
  cases c <;> exact (length_hInput _ _).trans (by simp [Dig.length_bytes, littleEndian])

theorem cellIn_inj {s : Dig} {a b : Cell} {n m : ℕ} (ha : a.Fresh n) (hb : b.Fresh m) (e : cellIn s a = cellIn s b) : a = b := by
  have u := congrArg use e
  rw [use_cellIn, use_cellIn] at u
  cases a <;> cases b <;> simp only [Nat.reduceEqDiff] at u
  · exact congrArg _ (coin_inj ha.2 hb.2 e)
  · exact congrArg _ (place_inj ha hb e)
  · obtain ⟨rfl, rfl⟩ := bits_inj ha.1 hb.1 ha.2 hb.2 e; rfl

/-- The cells that the state d has not given after c coins. -/
def freshCells (d : Dig) (c : ℕ) : Set Bytes := {y | ∃ cell : Cell, cell.Fresh c ∧ y = cellIn d cell}

theorem freshCells_mono (d : Dig) (c n : ℕ) : freshCells d (c + n) ⊆ freshCells d c := by
  rintro _ ⟨cell, f, rfl⟩
  refine ⟨cell, ?_, rfl⟩
  cases cell
  exacts [⟨by have := f.1; omega, f.2⟩, f, f]

/-! ## The tosses of one state, cut off at a budget -/

variable {Name α : Type} [DecidableEq Name] (B : ℝ≥0∞)

def lostCut (g : _root_.HashCore.Game.Fn) (s : Dig) (claim : α → Prop) (o : List (Name × Oracle)) : Rounds Name α → List ℝ≥0∞ → ℕ → ℝ≥0∞ → Prop
  | .message n k, e, c, u => n = 0 ∧ lostCut g s claim o (k []) e c u
  | .coins n k, e, c, u => u + e.headD 0 ≤ B ∧
      (((Rounds.coins n k).Enforces claim o e ∧ ¬ (k (tossed g s c n)).Enforces claim o e.tail) ∨
        lostCut g s claim o (k (tossed g s c n)) e.tail (c + n) (u + e.headD 0))
  | .draw cells k, e, _, u => u + e.headD 0 ≤ B ∧
      (Rounds.draw cells k).Enforces claim o e ∧ ¬ (k (drawn g s cells)).Enforces claim o e.tail
  | .query names places marked k, e, c, u =>
      marked = false ∧ ∃ found, answers o names places = some found ∧ lostCut g s claim o (k found) e c u
  | _, _, _, _ => False

def spentCut (g : _root_.HashCore.Game.Fn) (s : Dig) (o : List (Name × Oracle)) : Rounds Name α → List ℝ≥0∞ → ℕ → ℝ≥0∞ → ℝ≥0∞
  | .message n k, e, c, u => if n = 0 then spentCut g s o (k []) e c u else 0
  | .coins n k, e, c, u =>
      if u + e.headD 0 ≤ B then e.headD 0 + spentCut g s o (k (tossed g s c n)) e.tail (c + n) (u + e.headD 0) else 0
  | .draw _ _, e, _, u => if u + e.headD 0 ≤ B then e.headD 0 else 0
  | .query names places marked k, e, c, u =>
    match answers o names places with
    | some found => if marked then 0 else spentCut g s o (k found) e c u
    | none => 0
  | _, _, _, _ => 0

variable {B} {g g' : _root_.HashCore.Game.Fn} {s : Dig} {claim : α → Prop} {o : List (Name × Oracle)}

theorem spentCut_budget (r : Rounds Name α) : ∀ e c u, u ≤ B → u + spentCut B g s o r e c u ≤ B := by
  induction r with
  | accept _ | reject | oracle _ _ _ _ | work _ _ _ => intro e c u h; simpa [spentCut] using h
  | message n k ih => intro e c u h; rw [spentCut]; split; exacts [ih _ _ _ _ h, by simpa using h]
  | coins n k ih =>
    intro e c u h; rw [spentCut]; split
    · next z => rw [← add_assoc]; exact ih _ _ _ _ z
    · simpa using h
  | draw _ _ _ => intro e c u h; rw [spentCut]; split; exacts [‹_›, by simpa using h]
  | query names places marked k ih =>
    intro e c u h; rw [spentCut]; split
    · split; exacts [by simpa using h, ih _ _ _ _ h]
    · simpa using h

theorem spentCut_le (r : Rounds Name α) : ∀ e c u, spentCut B g s o r e c u ≤ spentAt g s o r e c := by
  induction r with
  | accept _ | reject | oracle _ _ _ _ | work _ _ _ => intro e c u; simp [spentCut]
  | message n k ih => intro e c u; rw [spentCut, spentAt]; split; exacts [ih _ _ _ _, le_rfl]
  | coins n k ih => intro e c u; rw [spentCut, spentAt]; split; exacts [add_le_add le_rfl (ih _ _ _ _), bot_le]
  | draw _ _ _ => intro e c u; rw [spentCut, spentAt]; split; exacts [le_rfl, bot_le]
  | query names places marked k ih =>
    intro e c u; rw [spentCut, spentAt]
    cases answers o names places with
    | none => exact le_rfl
    | some found => dsimp only; split; exacts [le_rfl, ih _ _ _ _]

theorem lostCut_of (r : Rounds Name α) : ∀ e c u, u + spentAt g s o r e c ≤ B → lostAt g s claim o r e c →
    lostCut B g s claim o r e c u := by
  induction r with
  | accept _ | reject | oracle _ _ _ _ | work _ _ _ => intro e c u _ l; exact l.elim
  | message n k ih => intro e c u h l; rw [spentAt, if_pos l.1] at h; exact ⟨l.1, ih _ _ _ _ h l.2⟩
  | coins n k ih =>
    intro e c u h l; rw [spentAt, ← add_assoc] at h
    exact ⟨le_self_add.trans h, l.imp_right (ih _ _ _ _ h)⟩
  | draw _ _ _ => intro e c u h l; exact ⟨h, l⟩
  | query names places marked k ih =>
    intro e c u h ⟨m, found, a, l⟩
    subst m
    rw [spentAt, a] at h
    exact ⟨rfl, found, a, ih _ _ _ _ h l⟩

theorem spentAt_le {bound : ℝ≥0∞} (r : Rounds Name α) : ∀ e c u, r.Regular bound e c u → u ≤ bound →
    u + spentAt g s o r e c ≤ bound := by
  induction r with
  | accept _ | reject | oracle _ _ _ _ | work _ _ _ => intro e c u _ h; simpa [spentAt] using h
  | message n k ih =>
    intro e c u r h; rw [spentAt]; split
    · next z => have := r []; rw [if_pos z] at this; exact ih _ _ _ _ this h
    · simpa using h
  | coins n k ih => intro e c u r _; rw [spentAt, ← add_assoc]; exact ih _ _ _ _ (r.2.2 _) r.2.1
  | draw _ _ _ => intro e c u r _; exact r.2.1
  | query names places marked k ih =>
    intro e c u r h; rw [spentAt]; split
    · next found _ =>
      have := r.2 found
      split
      · simpa using h
      · next z => rw [if_neg z] at this; exact ih _ _ _ _ this h
    · simpa using h

theorem spentCut_congr (a : ∀ c, g (cellIn s c) = g' (cellIn s c)) (r : Rounds Name α) :
    ∀ e c u, spentCut B g s o r e c u = spentCut B g' s o r e c u := by
  induction r with
  | accept _ | reject | oracle _ _ _ _ | work _ _ _ | draw _ _ _ => intro e c u; rfl
  | message n k ih | query _ _ _ k ih => intro e c u; simp only [spentCut, ih]
  | coins n k ih => intro e c u; simp only [spentCut, ih, tossed, a]

theorem advance_congr (a : ∀ c, g (cellIn s c) = g' (cellIn s c)) (τ : Log) (r : Rounds Name α) :
    ∀ o e c, advance g s τ r o e c = advance g' s τ r o e c := by
  induction r with
  | accept _ | reject | oracle _ _ _ _ | work _ _ _ => intro o e c; rfl
  | message n k ih | query _ _ _ k ih => intro o e c; simp only [advance, ih]
  | coins n k ih => intro o e c; simp only [advance, ih, tossed, a]
  | draw _ _ _ => intro o e c; simp only [advance, drawn, a]

theorem turn_fair {bound : ℝ≥0∞} (r : Rounds Name α) : ∀ e c v u, r.Regular bound e c v →
    Fair (freshCells s c) (fun g => if lostCut B g s claim o r e c u then 1 else 0) fun g => spentCut B g s o r e c u := by
  induction r with
  | accept _ | reject | oracle _ _ _ _ | work _ _ _ => intro e c v u _; exact Fair.zero fun g => if_neg id
  | message n k ih =>
    intro e c v u r
    by_cases z : n = 0
    · have := r []; rw [if_pos z] at this
      exact (ih _ _ _ _ u this).le (fun g => ind_mono (·.2)) fun g => by rw [spentCut, if_pos z]
    · exact Fair.zero fun g => if_neg fun l => z l.1
  | query names places marked k ih =>
    intro e c v u r
    cases marked
    swap; · exact Fair.zero fun g => if_neg fun l => nomatch l.1
    cases a : answers o names places with
    | none => exact Fair.zero fun g => if_neg fun ⟨_, _, b, _⟩ => nomatch a.symm.trans b
    | some found =>
      exact (ih found _ _ _ u (r.2 found)).le
        (fun g => ind_mono fun l => by obtain ⟨_, _, b, l⟩ := l; exact Option.some.inj (b.symm.trans a) ▸ l) fun g => by rw [spentCut, a]; exact le_rfl
  | draw cells k _ =>
    intro e c v u r
    by_cases z : u + e.headD 0 ≤ B ∧ (Rounds.draw cells k).Enforces claim o e
    · exact (Fair.toss cells (cellIn s) (fun a ha b hb => cellIn_inj (r.1 a ha) (r.1 b hb)) (short_cellIn s)
        (U := freshCells s c) (fun a ha => ⟨a, r.1 a ha, rfl⟩) _ z.2).le (fun g => ind_mono (·.2.2)) fun g => by rw [spentCut, if_pos z.1]
    · exact Fair.zero fun g => if_neg fun l => z ⟨l.1, l.2.1⟩
  | coins n k ih =>
    intro e c v u r
    by_cases z : u + e.headD 0 ≤ B
    swap; · exact Fair.zero fun g => if_neg fun l => z l.1
    have fresh : ∀ i ∈ List.range n, (Cell.coin (c + i)).Fresh c := fun i m =>
      ⟨Nat.le_add_right _ _, by have := r.1; have := List.mem_range.1 m; omega⟩
    have one : Fair (freshCells s c) (fun g => if (Rounds.coins n k).Enforces claim o e ∧
        ¬ (k (tossed g s c n)).Enforces claim o e.tail then 1 else 0) fun _ => e.headD 0 := by
      by_cases w : (Rounds.coins n k).Enforces claim o e
      · exact (Fair.toss (List.range n) (fun i => cellIn s (.coin (c + i)))
          (fun a ha b hb q => Nat.add_left_cancel (Cell.coin.inj (cellIn_inj (fresh a ha) (fresh b hb) q)))
          (fun _ => short_cellIn s _) (U := freshCells s c) (fun a ha => ⟨Cell.coin (c + a), fresh a ha, rfl⟩) _ w).le
          (fun g => by split; exacts [(if_pos ‹_ ∧ _›.2).ge, bot_le]) fun _ => le_rfl
      · exact Fair.zero fun g => if_neg fun l => w l.1
    have two : Fair (freshCells s (c + n))
        (fun g => if lostCut B g s claim o (k (tossed g s c n)) e.tail (c + n) (u + e.headD 0) then 1 else 0)
        fun g => spentCut B g s o (k (tossed g s c n)) e.tail (c + n) (u + e.headD 0) :=
      Fair.fix fun g₀ => ⟨_, _, ih (tossed g₀ s c n) _ _ _ (u + e.headD 0) (r.2.2 _), fun g a => by
        have : tossed g s c n = tossed g₀ s c n := List.map_congr_left fun i m => by
          rw [a]
          rintro ⟨cell, f, q⟩
          obtain rfl := cellIn_inj (fresh i m) f q
          have := f.1; have := List.mem_range.1 m; omega
        rw [this]; exact ⟨le_rfl, le_rfl⟩⟩
    refine (one.add (two.mono (freshCells_mono s c n))).le (fun g => ?_) fun g => by rw [spentCut, if_pos z]
    split
    · next l =>
      rcases l.2 with a | a
      · rw [if_pos a]; exact le_self_add
      · rw [if_pos a]; exact le_add_self
    · exact bot_le

theorem awaits_congr (a : ∀ c, g (cellIn s c) = g' (cellIn s c)) (r : Rounds Name α) :
    ∀ c, awaits g s o r c = awaits g' s o r c := by
  induction r with
  | accept _ | reject | oracle _ _ _ _ | work _ _ _ | draw _ _ _ => intro c; rfl
  | message n k ih | query _ _ _ k ih => intro c; simp only [awaits, ih]
  | coins n k ih => intro c; simp only [awaits, ih, tossed, a]

theorem afterFirst_congr (a : ∀ c, g (cellIn s c) = g' (cellIn s c)) (r : Rounds Name α) (e) :
    afterFirst g s r e = afterFirst g' s r e := by
  cases r <;> simp only [afterFirst, tossed, a]

theorem fair_of_ch {U : Set Bytes} {E : Set _root_.HashCore.Game.Fn} {c : ℝ≥0∞} : Fair U (fun g => if g ∈ E then 1 else 0) (fun _ => c) ↔ Ch U E c :=
  forall_congr' fun _ => by rw [avg_const]

/-- The first toss behind a work of b bits. -/
theorem first_ch {bound : ℝ≥0∞} {r : Rounds Name α} {e} (b : ℕ) (reg : r.Regular bound e 0 0) :
    Ch (freshCells s 0) {g | firstLost g s claim o b r e} (2 ^ b * e.headD 0) := by
  have hd : (e.modifyHead (2 ^ b * ·)).headD 0 = 2 ^ b * e.headD 0 := by cases e <;> simp
  have tl : (e.modifyHead (2 ^ b * ·)).tail = e.tail := by cases e <;> simp
  cases r with
  | coins n k =>
    by_cases w : (Rounds.coins n k).Enforces claim o (e.modifyHead (2 ^ b * ·))
    swap; · exact Ch.empty.sub fun g l => w l.1
    have fresh : ∀ i ∈ List.range n, (Cell.coin (0 + i)).Fresh 0 := fun i m =>
      ⟨Nat.zero_le _, by have := reg.1; have := List.mem_range.1 m; omega⟩
    rw [Rounds.Enforces, hd, tl] at w
    exact fair_of_ch.1 ((Fair.toss (List.range n) (fun i => cellIn s (.coin (0 + i)))
      (fun a ha b hb q => Nat.add_left_cancel (Cell.coin.inj (cellIn_inj (fresh a ha) (fresh b hb) q)))
      (fun _ => short_cellIn s _) (U := freshCells s 0) (fun a ha => ⟨Cell.coin (0 + a), fresh a ha, rfl⟩) _ w).le
      (fun g => ind_mono (·.2)) fun _ => le_rfl)
  | draw cells k =>
    by_cases w : (Rounds.draw cells k).Enforces claim o (e.modifyHead (2 ^ b * ·))
    swap; · exact Ch.empty.sub fun g l => w l.1
    rw [Rounds.Enforces, hd, tl] at w
    exact fair_of_ch.1 ((Fair.toss cells (cellIn s) (fun a ha b hb => cellIn_inj (reg.1 a ha) (reg.1 b hb)) (short_cellIn s)
      (U := freshCells s 0) (fun a ha => ⟨a, reg.1 a ha, rfl⟩) _ w).le (fun g => ind_mono (·.2)) fun _ => le_rfl)
  | _ => exact Ch.empty.sub fun g l => l

/-- The tosses after the first. -/
theorem rest_fair {bound : ℝ≥0∞} {r : Rounds Name α} {e} (u) (reg : r.Regular bound e 0 0) :
    Fair (freshCells s 0)
      (fun g => if lostCut B g s claim o (afterFirst g s r e).1 (afterFirst g s r e).2.1 (afterFirst g s r e).2.2 u then 1 else 0)
      fun g => spentCut B g s o (afterFirst g s r e).1 (afterFirst g s r e).2.1 (afterFirst g s r e).2.2 u := by
  cases r with
  | coins n k =>
    refine Fair.mono (U := freshCells s (0 + n)) (Fair.fix fun g₀ => ⟨_, _,
      turn_fair (B := B) (s := s) (claim := claim) (o := o) (k (tossed g₀ s 0 n)) e.tail _ _ u (reg.2.2 _), fun g a => ?_⟩) (freshCells_mono s 0 n)
    have : tossed g s 0 n = tossed g₀ s 0 n := List.map_congr_left fun i m => by
      rw [a]
      rintro ⟨cell, f, q⟩
      have fr : (Cell.coin (0 + i)).Fresh 0 := ⟨Nat.zero_le _, by have := reg.1; have := List.mem_range.1 m; omega⟩
      obtain rfl := cellIn_inj fr f q
      have := f.1; have := List.mem_range.1 m; omega
    simp only [afterFirst, this, Nat.zero_add]; exact ⟨le_rfl, le_rfl⟩
  | _ => exact Fair.zero fun g => if_neg id

theorem rest_le {bound : ℝ≥0∞} {r : Rounds Name α} {e} (t : r.Tosses) (reg : r.Regular bound e 0 0) :
    e.headD 0 + spentAt g s o (afterFirst g s r e).1 (afterFirst g s r e).2.1 (afterFirst g s r e).2.2 ≤ bound := by
  cases r with
  | coins n k => simpa [afterFirst] using spentAt_le (g := g) (s := s) (o := o) _ _ _ _ (reg.2.2 (tossed g s 0 n)) reg.2.1
  | draw cells k => simpa [afterFirst, spentAt] using reg.2.1
  | _ => exact t.elim

end FlashProve.Compiler
