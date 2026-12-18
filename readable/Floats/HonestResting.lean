-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The states of a batch in bf16 between stages, for the honest prover. -/
import Floats.Resting
import Floats.Leafy
import Floats.Retouch
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open List
variable [Setting] (A : Aim) {a a' a'' : Spot'} {g g' : Aside}
namespace Spot'
/-- Any steps lead from a to a'. -/
structure Far (a a' : Spot') : Prop where
  (grown : a.L.Grown a'.L) (since : a.Since a'.o a'.s a'.L) (count : a.s.count ≤ a'.s.count)
  tables : ∀ i < a.s.count, ∀ h, a'.θ h i = a.θ h i
  queries : ∀ k : ℕ, ∀ q ∈ a.w.2.d.queries[k]?, ∃ l, a'.w.2.d.queries[k]? = some { q with onCopies := l }
theorem On.far (k : a.On g a' g') : a.Far a' := ⟨k.grown, k.since, k.count, k.tables, k.queries⟩
theorem Far.trans (h : a.Far a') (k : a'.Far a'') : a.Far a'' := ⟨h.grown.trans k.grown,
  fun x D μ u => let ⟨p, q⟩ := k.since x D μ u; (h.since x D μ p).imp_right (later_trans · q), h.count.trans k.count,
  fun n m x => (k.tables n (m.trans_le h.count) x).trans (h.tables n m x), fun n q m => let ⟨l, e⟩ := h.queries n q m
  k.queries n { q with onCopies := l } e⟩
theorem On.far' {own} (k : a.On g (a'.retouch own a'.L.mind) g') (sure : a'.o.Sure a'.s a'.L) : a.Far a' :=
  { k with grown := { k.grown with le := k.grown.le.trans (le_retouch (own := a'.L.own)), calm := sure.calm }, since h D μ u :=
      k.since h D μ { u with } }
/-- A late claim may read this table or commitment. -/
def Sheer (a : Spot') (i : ℕ) : Prop := i < a.s.count ∧ a.L.Leafy (a.θ · i) ∧ ∀ h, a.L.path h → ∀ l, l.length = 5 → Bit (a.θ h
    i l)
theorem Sheer.far {i} (h : a.Sheer i) (k : a.Far a') : a'.Sheer i := by
  have e := k.tables i h.1
  exact ⟨h.1.trans_le k.count, by simpa only [e] using h.2.1.mono k.grown.le, fun x p => e x ▸ h.2.2 x (k.grown.le.path p)⟩
theorem Copied.lt {y} (h : a.Copied g y) : y.whole.id < a.s.count := by
  obtain ⟨n, -, e, -⟩ := h.of.pieces; have := h.right.2.1; rwa [e] at this
theorem Copied.sheer {y t} (h : a.Copied g y) (pos : 0 < cardCount) (m : t ∈ y.source) (u : a.Sheer t.id) : a.Sheer y.whole.id
    := by
  obtain ⟨k, -, e, rows, -⟩ := h.of.pieces; obtain ⟨p, q, -, -⟩ := h.of.pos
  have some : 0 < Table.rows.V y.whole := (Nat.mul_pos h.of.pos.2.2.1 h.of.pos.2.2.2.1).trans_le (le_roundUp h.of.pos.2.2.2.2)
  have box (P : List ℕ → Prop) (l) (i : KL.In l (y.pieces.slab.shape cardCount)) (all : ∀ card < cardCount, ∀ j < y.whole.J1, ∀
      b < y.whole.A,
      ∀ row < Table.rows.V y.whole, ∀ lane < 32, P [card, j, b, Table.rows.V y.whole * 0 + row, lane]) : P l := by
    rw [show y.pieces.slab.shape _ = [cardCount - 1, y.whole.J1 - 1, y.whole.A - 1, Table.rows.V y.whole - 1, 31]
        by rw [← rows, e]; rfl] at i
    obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩ := i
    simpa using all _ (by omega) _ (by omega) _ (by omega) _ (by omega) _ (by omega)
  have cut z (p : a.L.path z) : KL.clip _ (a.θ z y.whole.id) = a.θ z y.whole.id := (show y.pieces.id = y.whole.id
      by rw [e]) ▸ (h.right.2.2 z p).1
  refine ⟨h.lt, fun z z' p p' same => (cut z p).symm.trans ((KL.clip_congr fun l i => box (fun l => _ = a.θ z' _ l) l i fun _ c
      j x b v _ r _ n => ?_).trans
    (cut z' p')), fun z p l _ => cut z p ▸ ?_⟩
  · obtain ⟨d, w, no⟩ := Of.onto h.of (digits_lt x v); by_contra ne
    refine no fun j1 h1 j2 h2 i h3 at' => ne ?_
    have is z := h.is z d w j1 h1 j2 h2 i h3 _ c _ r _ n
    simp only [at', two_digits v, Copy.V.source'] at is
    obtain rfl : d.table.toTable = t := mem_singleton.1 ((h.of.own t m).1 ▸ mem_map_of_mem w)
    exact (is z).trans (.trans (by rw [entry_congr (t := d.table.slab) (u.2.1 z z' p p' same)]) (is z').symm)
  · unfold KL.clip; split; swap; · exact .inl rfl
    exact box (Bit <| a.θ z _ ·) l ‹_› fun _ c _ x _ v => bits_whole h.of (h.right.2.2 z p).2 (n := 0) _ c _ x _ v 0
        (h.of.whole.1.ge)
/-- The pages' tables are true. -/
structure Pages (a : Spot') (g : Aside) (s : Floats.V) : Prop where
  made : ∀ x ∈ s.newest ++ s.rooted, x.Made
  rooted : ∀ x ∈ s.rooted, x.table.id ≺ g.base ∧ ∀ h, a.θ h x.table.id = x.bits
  tested : ∀ x ∈ s.waiting, x.gap x.bits = 0
theorem Pages.far {s} (h : a.Pages g s) (b : g.base ≼ a.s.count) (k : a.Far a') (e : g.base ⊆ g'.base) : a'.Pages g' s := { h with
  rooted x m := let ⟨u, v⟩ := h.rooted x m; ⟨e u, fun z => (k.tables _ (u.trans_le b) z).trans (v z)⟩ }
theorem Idle.low (h : a.Idle g) (b : g.base ≼ a.s.count) : a.w.1.Open (· < a.s.count) := fun i y m =>
  (h.rows i y m).elim (b i) fun ⟨Y, u, e⟩ => e ▸ (h.syndromes Y u).1.2.1
theorem Far.up (k : a.Far a') {named i} (lt : i < a.s.count) (h) : up named (a'.θ h) i = up named (a.θ h) i := by
  unfold Direct.up exactly bitsOnly; rw [k.tables i lt]
theorem Far.carrying (k : a.Far a') {named} {y : Carried.V} (f : y.Fine) (low : ∀ i ∈ y.x.reads, i < a.s.count)
    (h : a.L.Carrying (fun h => Direct.up named (a.θ h)) y) : a'.L.Carrying (fun h => Direct.up named (a'.θ h)) y :=
  h.imp fun _ ⟨u, v, z⟩ => ⟨u.mono k.grown.le, fun x D μ p => v x D μ (k.grown.allows p), fun x p => (z x (k.grown.le.path
      p)).imp_right fun r => by
    unfold Carried.V.Right Carried.V.sum at *; rwa [f.good.fine.reads _ _ fun i m => k.up (low i m) x]⟩
theorem Far.supplied {A d} (k : a.Far a') (h : Supplied A a d) (low : ∀ n, (d.commitments n).isSome → n < a.s.count) : Supplied
    A a' d := fun n q m => by
  rw [funext (k.tables n (low n (Option.isSome_of_mem m)))]; exact (h n q m).later k.since
end Spot'
/-- The riders read tables and written numbers. -/
def Ledger.Ridden (L : Ledger) (l : List Ride) : Prop := ∃ old, (∀ y ∈ l, ∃ ids, y.Fit old ids) ∧ ∀ x ∈ old, ∃ v, L.Settled v ∧ L.Has x v
/-- **Between stages.** The function has the numbers in lo, and named has its weights. The claim has a rider r. -/
structure Poised (lo : ℕ → Prop) (named : List Dy.Atom.V) (s : Floats.V) (d : Descent.V) (a : Spot') (g : Aside)
    (r : Hid → F := 0) : Prop where
  (stands : a.Stands g fun h => d.owed (a.θ h) + r h) (idle : a.Idle g) (pages : a.Pages g s) (riders : s.riders = [])
  (fine : d.Fine) (shared : d.shared = []) (supplied : Supplied A a d) (weights : ∀ n, (d.commitments n).isSome → lo n)
  reads : ∀ t ∈ d.waiting ++ d.large, ∀ f ∈ t.factors, ∀ i ∈ f.1.reads, lo i
  (low : ∀ i, lo i → i ≺ g.base ∧ a.Sheer i) (spent : a.L.SpentUnder a.s.count)
  carried : ∀ y ∈ s.carried, y.Fine ∧ (∀ i ∈ Dy.Atom.V.reads y.x, lo i) ∧ a.L.Carrying (fun h => up named (a.θ h)) y
/-- What the prover has of a stage. -/
structure _root_.Readable.Due.V.Kept (x : Due.V) (lo : ℕ → Prop) (named : List Dy.Atom.V) (a : Spot') : Prop where
  (closing : ∀ t ∈ x.closing, a.Right t ∧ a.Sheer t.id) (laid : ∀ t ∈ x.laid, t.paged = none ∧ t.id < a.s.count)
  (copies : ∀ i ∈ x.copies, a.Sheer i) (weights : weightsOf x.named = weightsOf named)
  rules : ∀ t ∈ x.rules, t.Good ∧ (∀ i ∈ Tensor.reads.V t, lo i) ∧ ∀ h, a.L.path h → t.Zero (a.θ h)
  exact : ∀ t ∈ x.exact, (∀ i ∈ Dy.Tensor.reads.V t, a.Sheer i) ∧ ∀ h, a.L.path h → ∀ η, InRange η → t.val (up named (a.θ h)) η
      = 0
  atoms : ∀ y : Dy.Atom.V, y ∈ x.named → (∀ i ∈ y.reads, lo i) ∧ (y.carried → ∀ h, a.L.path h → y.Short (up named (a.θ h)))
  sized : (∀ w ∈ weightsOf named, lo w.1) ∧ ∀ h, a.L.path h → Limbed named (a.θ h)
variable {A} {lo : ℕ → Prop} {named : List Dy.Atom.V} {s : Floats.V} {d : Descent.V} {r : Hid → F}
namespace Poised
variable (h : Poised A lo named s d a g r)
include h
theorem under {i} (lt : lo i) : i < a.s.count := (h.low i lt).2.1
theorem owed (k : a.Far a') : (fun x => d.owed (a'.θ x) + r x) = fun x => d.owed (a.θ x) + r x :=
  funext fun x => congrArg (· + _) <| owed_reads h.fine fun t m f u i v => k.tables i (h.under (h.reads t m f u i v)) x
theorem step (k : a.On g a' g') (st : a'.Stands g' fun h => d.owed (a.θ h) + r h) (same : a.Same a') (rows : a'.w.1.rowValues =
    a.w.1.rowValues) :
    Poised A lo named s d a' g' r := { h with
  stands := h.owed k.far ▸ st, idle := h.idle.on k same fun _ y m => .inr ⟨y, by rwa [Stages.V.Has, ← rows]⟩
  pages := h.pages.far h.stands.1.base k.far k.base.ge, supplied := h.supplied.on k fun n m => h.under (h.weights n m)
  low i lt := (h.low i lt).imp (k.base ▸ id) (·.far k.far), spent := h.spent.mono k.own k.count
  carried y m := let ⟨u, v, z⟩ := h.carried y m; ⟨u, v, k.far.carrying u (fun i m => h.under (v i m)) z⟩ }
theorem links {links} (sub : a.w.2.d.links ⊆ links) (ok : ({ a.w.2.d with links } : QueryState.V).Ok) :
    let b : Spot' := ⟨a.w.more links a.s.count, a.L, a.ν⟩; a.On g b g ∧ Poised A lo named s d b g r :=
  let ⟨k, st⟩ := h.stands.linked sub le_rfl ok; ⟨k, h.step k st .refl rfl⟩
/-- Tables under new numbers. -/
theorem tables {n f} (le : a.s.count ≤ n) (keeps : ∀ name ≠ "table", (f a.L.mind).get name = a.L.mind.get name)
    (old : ∀ i < a.s.count, (f a.L.mind).get "table" i = a.L.mind.get "table" i) (settled : a.L.Settled (f a.L.mind).tabs) :
    let b := a.below a.o { a.s with count := n } (a.L.think f); a.On g b g ∧ Poised A lo named s d b g r :=
  let ⟨_, _, fine⟩ := h.stands.1.sure.shape
  let ⟨k, st⟩ := h.stands.newTables (fine.state.1.more le) (fun n m => keeps n
      (by simp_all)) old settled (h.idle.low h.stands.1.base)
  ⟨k, h.step k st .refl rfl⟩
theorem narrowRiders : hp A narrowRiders.V a.w a.L fun _ w L => L = a.L ∧ w.2 = a.w.2 ∧ w.1.copies = a.w.1.copies ∧ Poised A lo
    named s d ⟨w, L, a.ν⟩ g r :=
  letI := A.judge; let ⟨k, st⟩ := h.stands.books (S := { a.w.1 with widest := 60 }) h.stands.1.plain (fun _ _ => id) ⟨rfl, rfl⟩
  hp_modifyGet ⟨rfl, rfl, rfl, h.step k st .refl rfl⟩
theorem registerRows {n q} (low : lo n) (u : Supplies' A (a.θ · n) q a) :
    hp A (registerRows.V n q) (d, a.w) a.L fun _ p L => p.2 = a.w ∧ L = a.L ∧ Poised A lo named s p.1 a g r := by
  let _ := A.judge
  refine hp_modifyGet ⟨rfl, rfl, { h with fine := { h.fine with }, supplied := fun m x e => ?_, weights := fun m e => ?_ }⟩ <;>
      by_cases c : m = n
  · subst c; obtain rfl : q = x := by simpa using e
    exact u
  exacts [h.supplied m x (by simpa [c] using e), c ▸ low, h.weights m (by simpa [c] using e)]
theorem hashTables {tables} (low : ∀ t ∈ tables, lo t.id) : hp A (StateT.lift (hashTables.V tables false)) a.w a.L fun _ w L =>
    ∃ ν g', let b : Spot' := ⟨w, L, ν⟩; a.On g b g' ∧ w.1 = a.w.1 ∧ Poised A lo named s d b g' r :=
  letI := A.judge; hp_mono (hp_hashTables h.stands fun t m => h.under (low t m)) fun _ _ _ ⟨ν, g', k, st, e, same⟩ =>
    ⟨ν, g', k, e, h.step k st same (congrArg _ e)⟩
end Poised
end Readable.Direct
