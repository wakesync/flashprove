-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The books, for the honest prover. -/
import Direct.BooksSound
import Direct.HonestMove
import Direct.HonestBits
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.IndexEnd
open KL hiding State Mind
open Finset Direct Sumcheck
variable [Setting] {β : Type} (A : Aim) (o₀ : Oracles.V) (s₀ : State) (L₀ : Ledger) {k : Kept.V} {z : Stack.V} {rows : Values}
structure Paid (o : Oracles.V) (s : State) (L : Ledger) (o' : Oracles.V) (s' : State) (L' : Ledger) (x y : Meanings → F) : Prop where
  (went : Went o s L o' s' L' (fun _ => x) (fun _ => y)) (light : o.Light s L o' s' L' ∧ s.pending ⊆ s'.pending ∧ Alike o o')
def Served (x : Meanings → F) (m : OV β) (Q : β → (Meanings → F) → Prop) : Prop :=
  ∀ (o : Oracles.V) s L, o₀.After s₀ L₀ o s L → o.stack = o₀.stack → o.Sure s L → hp A m (o, s) L fun b p L' => 
    ∃ y, Paid o s L p.1 p.2 L' x y ∧ Q b y
def Told (x : SecretV) : Prop := x.Linear ∧ ∃ v, L₀.Settled v ∧ L₀.Has x v
variable {A o₀ s₀ L₀}
theorem rider {o s L o' s' L'} {t u : [Decoding] → Hid → Meanings → F} {x y : Meanings → F} (h : Went o s L o' s' L' @t @u) (e : Meanings → F)
    (g : ∀ h (D : Decoding) μ, L'.Allows h D μ → x μ = e μ + t h μ ∧ y μ = e μ + u h μ) : Went o s L o' s' L' (fun _ => x) (fun _ => y) :=
  ⟨h.1, h.2, h.3, fun a D μ p q r w => by rw [(g a D μ p).1, ← add_assoc] at w; rw [(g a D μ p).2, ← add_assoc]; exact h.holds a D μ p q _ w⟩
theorem Served.gains {x d : Meanings → F} {m : V Unit} (h : ∀ [Judge] (s : State), s.Fine → wp m s fun _ s' => Gains s s' d) :
    Served A o₀ s₀ L₀ (fun μ => x μ + d μ) (lift m) fun _ y => y = x := fun o s L _ _ sure => by
  let _ := A.judge; obtain ⟨_, _, f⟩ := sure.shape
  exact hp_lift (hp_of (h s f.state.1) fun _ _ g => let ⟨a, b, d, e⟩ := sure_gains sure g
    ⟨x, ⟨⟨a, b, d, fun _ _ _ p _ _ u => (holds_gains (sure.fine _ _ _ p).1 g).2 (by rwa [add_assoc])⟩, e, g.pending ▸ fun _ => id, rfl, rfl⟩, rfl⟩)
theorem Served.move {x : Meanings → F} {bare : Bool} {l} {ops : Meanings → List (List Values)} {g : Direct.Mind → Hid → List (List Values)}
    (used : ∀ μ, List.Forall₂ (Used · ·.length) l (ops μ)) (h : ∀ o s L, o₀.After s₀ L₀ o s L →
      (∀ h D μ, L.Allows h D μ → g L.mind h = ops μ) ∧ ∀ h h', (if bare then L.path h ∧ L.path h' else L.Same h h') → g L.mind h = g L.mind h') :
    Served A o₀ s₀ L₀ (fun μ => x μ + (l.zipWith worth (ops μ)).sum)
      (lift (V.ghost fun m => m.operands fun n i h => ((g m h)[n]!)[i]!) >>= fun _ => move.V l none bare 1)
      fun o y => (Moved l o ∧ y = fun μ => x μ + (o.left.zipWith rest (ops μ)).sum) ∧
        (bare → o.values.shape = [padsOf.V l] → ∃ μ, o.Says (bareEntry (degrees.V (roundsOf l 1) (Sumcheck.placed l 1) bare) (Sumcheck.placed l 1) (fun n i => ((ops μ)[n]!)[i]!) (pointOf o.point))) := fun o s L after _ sure => by
  let _ := A.judge
  refine hp_bind (hp_lift (hp_ghost ?_))
  obtain ⟨is, same⟩ := h o s L after
  generalize e : L.think _ = L₁
  obtain ⟨a, b, d, light⟩ : o.Sure s L₁ ∧ o.After s L o s L₁ ∧ o.Frame L o s L₁ ∧ o.Light s L o s L₁ :=
    e ▸ sure_keeps sure fun _ _ n => Function.update_of_ne n ..
  have op n i h : L₁.mind.operand n i h = ((g L.mind h)[n]!)[i]! := by simp [← e, Ledger.think, Mind.operand, Mind.operands]
  refine (serves_moveAlive' fun h h' u _ _ _ _ _ _ => ?_).use a fun out o' s' L' w ⟨⟨still, gentle, len, done⟩, told⟩ => ⟨_, ⟨rider
    ((went_ledger ⟨a, b, d⟩).trans w) x fun h D μ p => ?_, light_trans light gentle.1, gentle.2, still.2.2.2.1, still.1.2.2.1⟩,
    ⟨(moved_of (used 0) len done).1, rfl⟩, fun e wide => ?_⟩
  · rw [op, op, same h h' (by cases bare; exacts [b.le.same _ _ u, ⟨b.le.path u.1, b.le.path u.2⟩])]
  · simp only [op, is h D μ (b.allows _ _ _ (w.after.allows _ _ _ p).1).1, value_eq (used μ), (moved_of (used μ) len done).2, and_self]
  · obtain ⟨t, p⟩ := w.sure.some
    exact ⟨_, by simpa only [op, is t _ _ (L.allows (b.le.path (w.after.le.path p)))] using told e wide t p⟩
theorem Served.openly {x l g src ops Q} (used : List.Forall₂ (Used · ·.length) l ops) (source : List.Forall₂ Sourced (l.zip ops) src)
    (h : Served A o₀ s₀ L₀ x (lift (V.ghost g) >>= fun _ => move.V l none true 1) fun o y => Q o y ∧
      (true → o.values.shape = [padsOf.V l] → ∃ _ : Meanings, o.Says (bareEntry (degrees.V (roundsOf l 1) (Sumcheck.placed l 1) true) (Sumcheck.placed l 1) (fun n i => (ops[n]!)[i]!) (pointOf o.point)))) :
    Served A o₀ s₀ L₀ x (lift (V.ghost g) >>= fun _ => moveOpenly.V l (pure src)) Q := fun o s L a b f => by
  let _ := A.judge
  rw [moveOpenly_eq, ← bind_assoc]
  refine hp_then (h o s L a b f) fun out _ _ ⟨y, p, q, u⟩ => hp_ite (fun _ => hp_bind (hp_lift (hp_wp (wp_require fun wide =>
    hp_bind (hp_lift (hp_vouch (fun _ _ a m i lt => ?_) (hp_pure ⟨y, p, q⟩)))))))  fun _ => hp_pure ⟨y, p, q⟩
  rw [noted_entry used source]
  simp only [noted, List.length_map] at m lt ⊢
  rw [getElem!_pos (List.map ..) a (by simpa using m), List.getElem_map, ← getElem!_pos _ a m] at lt ⊢
  exact (u rfl (of_decide_eq_true wide)).choose_spec a m i lt
theorem boxed_eq {x : SecretV} {v} {L : Ledger} (has : L.Has x v) {h D μ} (p : L.Allows h D μ) :
    x.boxed μ = fun l => if InBox l x.shape then v h l else 0 := funext fun l => if_ctx_congr .rfl (has h D μ p l) fun _ => rfl
variable (A s₀) in
def served (h : Indexed o₀ k z) (index : z.oracle.word.id = indexWord) (is : ∀ h, L₀.path h → L₀.mind.rows indexWord h = rows) :
    Books (Told L₀) k (k.tensor (2 ^ 27 / cardCount) rows) where
  Owes := Served A o₀ s₀ L₀
  pure q _ _ _ _ _ sure := letI := A.judge; hp_pure ⟨_, ⟨.refl sure, fun _ => id, fun _ => id, rfl, rfl⟩, q⟩
  bind a b _ _ _ u v sure := letI := A.judge; hp_then (a _ _ _ u v sure) fun _ _ _ q => q.elim fun _ q => have e := q.1.2
    hp_mono (b _ _ q.2 _ _ _ (after_trans u q.1.1.after) (e.2.2.1.trans v) q.1.1.sure) fun _ _ _ => .imp fun _ => .imp_left fun w =>
      ⟨q.1.1.trans w.1, light_trans e.1 w.2.1, fun _ m => w.2.2.1 (e.2.1 m), w.2.2.2.1.trans e.2.2.1, w.2.2.2.2.trans e.2.2.2⟩
  fail _ _ _ _ _ _ := letI := A.judge; hp_lift (hp_wp wp_fail)
  close x _ _ _ _ _ sure := (Exact.serves (exact_close h.plain) fun _ _ _ ⟨a, b⟩ => ⟨b ▸ rfl, a ▸ rfl⟩).use sure fun _ _ _ _ w ⟨_, light, a, b⟩ =>
    ⟨x, ⟨rider w x fun _ _ _ _ => by simp, light, a ▸ fun _ => id, b ▸ ⟨rfl, rfl⟩⟩, rfl⟩
  shown _ _ := .gains fun _ f => wp_addKnown f
  claim _ _ _ a b := .gains fun _ f => wp_mono (wp_claim f (b.comp a.1)) fun _ _ => And.left
  rows x _ _ _ _ _ a b e e' pos _ _ _ _ u v sure := (Exact.serves (exact_rows { h with at' := v ▸ h.at' } a b e e' pos)
      fun _ _ _ ⟨a, b⟩ => ⟨by rw [b], a ▸ rfl⟩).use sure fun _ _ _ _ w ⟨_, light, a, b⟩ =>
    ⟨x, ⟨rider w x fun t _ _ p => have p := (u.allows _ _ _ (w.after.allows _ _ _ p).1).1
      ⟨by rw [Oracle.V.value, p.rows _ (.inr index), index, is t p.path], (add_zero _).symm⟩, light, a ▸ fun _ => id, by rw [b]; exact ⟨rfl, rfl⟩⟩, rfl⟩
  move _ bare _ xs ops told none used o s L u v sure := letI := A.judge
    hp_mono (Served.move (g := fun m h => ops (xs.map (·.boxed (m.meanings h)))) (fun _ => used _) (fun _ _ L u => ⟨fun _ _ _ p =>
      congrArg ops (List.map_congr_left fun x m => let ⟨_, _, _, has⟩ := told x m
        (boxed_eq (has.after u) (L.allows p.path)).trans (boxed_eq (has.after u) p).symm), fun t t' e => by
      cases bare; swap; · rw [none rfl]; rfl
      refine congrArg ops (List.map_congr_left fun x m => ?_)
      obtain ⟨_, _, settled, has⟩ := told x m
      rw [boxed_eq (has.after u) (L.allows e.left), boxed_eq (has.after u) (L.allows e.right), settled.mono u.le t t' e]⟩) o s L u v sure)
      fun _ _ _ => .imp fun _ => .imp_right (and_assoc.1 ·.1)
  openly _ _ ops _ used source := .openly used source <| .move (ops := fun _ => ops) (g := fun _ _ => ops) (fun _ => used) fun _ _ _ _ =>
    ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  onIndex _ _ ops _ used source := .openly used source <| .move (ops := fun _ => _) (g := fun m h => ops (k.tensor _ (m.rows indexWord h))) (fun _ => used) fun _ _ L u =>
    have e t (p : L.path t) : L.mind.rows indexWord t = rows := (congrFun (u.rows _ (.inr rfl)) t).trans (is t (u.le.path p))
    ⟨fun t _ _ p => by rw [e t p.path], fun t t' p => by rw [e t p.1, e t' p.2]⟩
theorem Books.serves {d} {m : OV Unit} (h : Indexed o₀ k z) (index : z.oracle.word.id = indexWord) (is : ∀ h, L₀.path h → L₀.mind.rows indexWord h = rows)
    (g : ∀ B : Books (Told L₀) k (k.tensor (2 ^ 27 / cardCount) rows), B.Owes d m fun _ y => y = 0) :
    Serves A m o₀ s₀ L₀ (fun _ => d) 0 fun _ o s L => o₀.Light s₀ L₀ o s L ∧ s₀.pending ⊆ s.pending ∧ Alike o₀ o := serves_of fun sure =>
  letI := A.judge; hp_mono (g (served A s₀ h index is) _ _ _ after_refl.1 rfl sure) (by rintro _ _ _ ⟨_, w, rfl⟩; exact ⟨w.1, w.2⟩)
/-- The index's rows are the same in all states. -/
theorem rows_known {x : IndexState.V} {o : Oracles.V} {s L} (sure : o.Sure s L)
    (laid : ∀ h (D : Decoding) μ, L.Allows h D μ → x.Laid o) (shut : !o.stack[2]!.tested)
    (y first) : let z := o.stack[2]!; Indexed o (Indexed.layout.V y first cardCount z.oracle.code.length z.width) z ∧ z.oracle.word.id = indexWord ∧
      ∃ a rows, IndexHolds z.oracle.code.length z.width x.kept a ∧ a.Agrees rows ∧ ∀ h, L.path h → L.mind.rows indexWord h = rows := by
  obtain ⟨t, p⟩ := sure.some
  let _ := L.decoding t
  obtain ⟨k, -, -, a, holds, agrees⟩ := indexed (laid _ _ _ (L.allows p)) shut y first
  obtain ⟨-, z, m, -, -, index, ne⟩ := laid _ _ _ (L.allows p)
  obtain rfl : o.stack[2]! = z := by rw [getElem!_def, Option.mem_def.1 m]
  have := (sure.opening.2 _ (Array.mem_of_getElem? m) ne).2.1
  rw [Ledger.Knows, if_pos index] at this
  exact ⟨k, index, a, _, holds, index ▸ agrees fun _ _ => trivial, fun h q => (this h q).1 t p⟩
end Readable.IndexEnd
