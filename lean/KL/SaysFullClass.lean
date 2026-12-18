-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysFullClass.lean: what attention keeps of a row in a long class. -/
import KL.CardsSaysMenu
import KL.SaysFull
import KL.SaysEveryFull
namespace KL.Says
open Finset KL.Klv KL.Bridge
open StatementLanguage hiding Model Meaning Term
/-- With gaps below the highest score, in units of the weight at gap 0: the weights of all keys up to the query add up to the sum of exp within a third and 1/8,
keys without weight hold at most 3/16, and the divisor of the total is at least `least`. -/
def Keeps (curve divisor : ℤ → ℤ) (least : ℤ) (rows : ℕ) : Prop := ∃ unit : ℝ, 64 ≤ unit ∧ ∀ t < rows, ∀ gap : ℕ → ℤ, (∀ r, 0 ≤ gap r) →
  let e r := Real.exp (-gap r / unit); let total := ∑ r ∈ range (t + 1), curve (gap r)
  |total / curve 0 - ∑ r ∈ range (t + 1), e r| ≤ (∑ r ∈ range (t + 1), e r) / 3 + 1 / 8 ∧ ∑ r ∈ range (t + 1) with curve (gap r) ≤ 0, e r ≤ 3 / 16 ∧ (0 < total → least ≤ divisor total)
/-- Curve and divisor of each head are those of Ints.mixed. -/
def Ints.Heads.Keep (H : Ints.Heads) (heads rows : ℕ) : Prop := ∀ n < heads, Keeps H.curve (fun total => (2 * H.scale n + H.near * total) / (2 * total)) 16 rows
theorem Ints.Full.keep {H : Ints.Heads} {heads rows} (h : Ints.Full H heads rows) : H.Keep heads rows := fun n m =>
  h.keeps.imp fun _ k => ⟨k.1, fun t lt gap g => ⟨(k.2 t lt gap g).1, (k.2 t lt gap g).2.1, (k.2 t lt gap g).2.2 n m⟩⟩
namespace Menu
/-- P holds of all attention in the program, by layer. -/
def Attends (a : Architecture) (P : ℕ → Attention → Prop) : Prop := ∀ i < a.layers.length, ∀ b ∈ a.layers.getD i [], ∀ part ∈ b.parts, ∀ A, part.operation = .attention A → P i A
/-- **Attention in a long class.** In ints and in Super's kinds a query sees all earlier keys. In wide the bars hold of scores less a committed number for the distance, which may leave keys without weight, as a window does.
In the class far a layer of ints sees its chunk of 8,192 or all earlier keys (one in each whole group of four does), and Super's kinds see all. Past the first chunk, each key's weight follows exp from the row's best score (Joined.IsJoined, Reached.IsJoined). -/
def Numbers.Full (a : Architecture) (rows : ℕ) : Numbers → Prop
  | ints N => Attends a fun i A => A.mask = {} ∧ (N.layer i).heads.Keep A.heads rows
  | hybrid _ => Attends a fun _ A => A.mask = {} ∧ Keeps Super.Attention.falling (2 ^ 41 / ·) 64 rows
  | broad N => Attends a fun i A => A.mask = { span := .byDistance } ∧ (Broad.weighing N i).Keep A.heads rows
  | chunks N => Chunks.Floored a ∧ Attends a fun i A => let H := (N.layer i).heads; (A.mask = { span := .chunk 8192 } ∨ A.mask = {}) ∧ H.Keep A.heads 8192 ∧ Joined.IsJoined H.curve N.step N.share 2048 ∧ ∀ t < rows, ∀ score,
      let total := ∑ r ∈ range (t + 1), Joined.weight H.curve N.step N.share 2048 t score r; ∀ n < A.heads, 0 < total → 16 ≤ (2 * (H.scale n * 2 ^ (N.live + N.finer)) + H.near * total) / (2 * total)
  | distant _ => Attends a fun _ A => A.mask = {} ∧ Keeps Super.Attention.falling (2 ^ 41 / ·) 64 8192 ∧ Distant.Full rows
attribute [-instance] KL.Menu.Depth.plain
attribute [local instance] KL.Menu.Depth.reach
theorem full_far [KL.Menu.Depth] {c M w} (law : let x := heldFar c M w; x.2.Near x.1 context) : let x := heldFar c M w; x.2.Full x.1 context := by
  revert law; unfold heldFar; split_ifs <;> dsimp only <;> intro law
  · refine ⟨law.1.2, fun i hi b m q n A e => ?_⟩
    obtain ⟨j, k, rfl⟩ := List.getElem_of_mem n
    have f := law.2 i hi b m (_, j) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem k))
    dsimp only at f; rw [e] at f
    suffices s : A.scoreCurve = .exponential ∧ (A.mask = { span := .chunk 8192 } ∨ A.mask = {}) from have x := (f.1.1 s.1).2 (by omega)
      have z := f.2.1
      ⟨s.2, x.keep, z.1, fun t lt _ => Joined.divisor (by omega) x z.1 z.2.1 (lt.trans_le z.2.2)⟩
    replace n := And.intro n e; generalize b.parts[j] = q at n; clear f e k
    rw [show (Chunks.program _ w _).layers.getD i [] = _ from layer_at (by simpa [Chunks.program, shape] using hi), Chunks.blocks] at m
    revert m; cases Sized.turns _ <;> cases KL.Reach.Int.isFar _ <;> cases Chunks.heats _ <;> cases Sized.routes _ <;> intro m <;> rcases List.mem_pair.1 m with rfl | rfl <;> simp [Ints.block, Sized.second] at n <;>
      first | (obtain ⟨rfl, ⟨⟩⟩ := n; exact ⟨rfl, by simp [Chunks.mixer]⟩) | obtain ⟨rfl | rfl, ⟨⟩⟩ := n
  exact fun i hi b m q n A e => ⟨Distant.unmasked i hi b m q n A e, Hybrid.keeps law.2.1, law.2.2⟩
theorem full {T L D} [P : KL.Menu.Depth] (long : P.reach.long) (h : fits T L D) (tests : nearOk D) {w} (F : (whole T L D).Format w) : let x := held D (whole T L D) w; let R := if P.far then 2 ^ 17 else 8192; x.2.Full x.1 R := by
  have c : P.rows = if P.far then 2 ^ 17 else 8192 := by rcases Spec.Reach.is with ⟨a, -⟩ | ⟨-, b, -⟩; exacts [absurd long (by simp [a]), by rw [KL.Menu.Depth.rows, show P.reach.spans = _ from b]]
  obtain ⟨⟨-, -, -, -, -, -, law, -⟩, ⟨near, e⟩ | ⟨up, _, e⟩⟩ := held_is h F <;> rw [e] at law ⊢
  swap; · have k : context = 2 ^ 17 := if_pos up; have := full_far ((law context (k.trans_le (if_pos up).ge)).2 tests); rwa [if_pos up, ← k]
  simp only [near, Bool.false_eq_true, if_false] at c ⊢
  replace law := (law 8192 c.ge).2 tests
  revert law; unfold heldNear; split_ifs with x y <;> dsimp only <;> intro law
  · intro i hi b m q n A e
    obtain ⟨j, k, rfl⟩ := List.getElem_of_mem n
    have f := law.2 i hi b m (_, j) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem k))
    dsimp only at f; rw [e] at f
    suffices s : A.mask = {} ∧ A.scoreCurve = .exponential from ⟨s.1, ((f.1 s.2).2 (by omega)).keep⟩
    replace n := And.intro n e; generalize b.parts[j] = q at n; clear f e k
    rw [show (Sized.program _ w _).layers.getD i [] = _ from layer_at (by simpa [Sized.program, shape] using hi), Sized.blocks] at m
    revert m; cases Sized.turns _ <;> cases Sized.routes _ <;> intro m <;> rcases List.mem_pair.1 m with rfl | rfl <;> simp [Ints.block, Sized.second] at n <;>
      first | (obtain ⟨rfl, ⟨⟩⟩ := n; exact ⟨rfl, rfl⟩) | obtain ⟨rfl | rfl, ⟨⟩⟩ := n
  · intro i hi b m q n A e
    refine ⟨?_, Hybrid.keeps (law.2 (by omega))⟩
    replace n := And.intro n e; clear e law
    rw [show (Mixed.program _ w _).layers.getD i [] = _ from layer_at (by simpa [Mixed.program, shape] using hi), Mixed.blocks] at m
    revert m; cases Super.Hybrid.lit _ _ "through" <;> cases Super.Hybrid.lit _ _ "attention" <;> intro m <;> simp at m <;> rcases m with rfl | rfl <;> simp [Ints.block, Mixed.last, Mixed.mixing] at n <;>
      first | (obtain ⟨rfl, ⟨⟩⟩ := n; rfl) | obtain ⟨rfl | rfl, ⟨⟩⟩ := n
  · intro i hi b m q n A e
    have hi' : i < KL.Menu.depth w := by simpa [Broad.program, shape] using hi
    have f := (law.2.1.1.2 (by omega) i hi).keep
    have at' : (Broad.program (whole T L D) w (KL.Menu.broadParts.seen w)).layers.getD i [] = _ := layer_at hi'
    have p : (Broad.sizes (Broad.program (whole T L D) w (KL.Menu.broadParts.seen w)) (Broad.numbers (whole T L D) w (KL.Menu.broadParts.seen w)) i).p = (KL.Broad.shape (i + 1) (KL.Menu.broadParts.seen w)).p := by
      rw [Broad.sizes, at']; change 2 * ((KL.Broad.shape (i + 1) (KL.Menu.broadParts.seen w)).p + 1) / 2 - 1 = _; omega
    rw [p] at f; rw [at'] at m; replace n := And.intro n e
    rcases List.mem_pair.1 m with rfl | rfl <;> simp [Ints.block, Broad.mixing, Broad.pooling] at n <;> obtain ⟨rfl, ⟨⟩⟩ := n
    exact ⟨rfl, f⟩
end Menu
end KL.Says
