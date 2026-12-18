-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Room in sheets, for the honest prover. -/
import Direct.HonestKit
import Direct.SheetSettle
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL Finset
variable [Setting] {A : Aim} {o o' o'' : Oracles.V} {s s' s'' : State} {L L' L'' : Ledger} {sheet : Sheet} {x : SecretV} {v : Hid → Values} {y : SheetState.V} {β : Type}
local notation "c" => cardCount
/-- No sheet was committed or opened that was there before, and operands stay. -/
structure Gentle (o : Oracles.V) (s : State) (L : Ledger) (o' : Oracles.V) (s' : State) (L' : Ledger) : Prop where
  (light : o.Light s L o' s' L') (pending : s.pending ⊆ s'.pending) (operand : L'.mind.get "operand" = L.mind.get "operand")
theorem Gentle.refl : Gentle o s L o s L := ⟨fun _ => id, fun _ => id, rfl⟩
theorem Gentle.trans (a : Gentle o s L o' s' L') (b : Gentle o' s' L' o'' s'' L'') : Gentle o s L o'' s'' L'' :=
  ⟨light_trans a.1 b.1, fun _ m => b.2 (a.2 m), b.3.trans a.3⟩
/-- What a commitment changes. -/
structure SheetCommitted (sheet : Sheet) (o : Oracles.V) (s : State) (L : Ledger) (o' : Oracles.V) (s' : State) (L' : Ledger) : Prop where
  (quiet : Quiet o o') (light : o.Light s L o' s' L') (fixed : s'.Fixed (key o sheet)) (pools : o'.pool = o.pool ∧ o'.spare = o.spare)
  sheets : ∀ i ≠ sheet.number, o'.sheets[i]? = o.sheets[i]?
  pending : ∀ k ∈ s.pending, ¬o.sheets[sheet.number]!.keys k → k ∈ s'.pending
  stack : o'.stack.map ({ · with promised := [], valued := [] }) = o.stack.map ({ · with promised := [], valued := [] })
  operand : L'.mind.get "operand" = L.mind.get "operand"
  settled : let z := settled (key o sheet) o; o'.promised = z.promised ∧ o'.valued = z.valued ∧ o'.stack = z.stack
/-- Some steps have run, and the claim had the rider r + taken and has r + left. -/
structure Went (o : Oracles.V) (s : State) (L : Ledger) (o' : Oracles.V) (s' : State) (L' : Ledger) (taken left : [Decoding] → Hid → Meanings → F) : Prop where
  (sure : o'.Sure s' L') (after : o.After s L o' s' L') (frame : o.Frame L o' s' L')
  holds : ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → ∀ r, o.Holds μ s (r + taken h μ) → o'.Holds μ s' (r + left h μ)
theorem Went.refl {t : [Decoding] → _} (h : o.Sure s L) : Went o s L o s L @t @t := ⟨h, after_refl.1, after_refl.2.1, fun _ _ _ _ _ _ => id⟩
theorem Went.trans {t u w : [Decoding] → _} (a : Went o s L o' s' L' @t @u) (b : Went o' s' L' o'' s'' L'' @u @w) : Went o s L o'' s'' L'' @t @w :=
  ⟨b.sure, after_trans a.after b.after, frame_trans a.after b.after a.frame b.frame, fun h D μ p q r e =>
    b.holds h D μ p q r (a.holds h D μ (b.after.allows h D μ p).1 (b.after.le.good h ⟨p.path, q⟩).2 r e)⟩
/-- The same rider on both sides. -/
theorem Went.ride {t u : [Decoding] → _} (a : Went o s L o' s' L' @t @u) (w : [Decoding] → Hid → Meanings → F) :
    Went o s L o' s' L' (fun h μ => w h μ + t h μ) (fun h μ => w h μ + u h μ) :=
  { a with holds h D μ p q r := by simpa only [add_assoc] using a.holds h D μ p q (r + w h μ) }
theorem Went.same {t : [Decoding] → _} (a : Went o s L o' s' L' 0 0) : Went o s L o' s' L' @t @t :=
  { a with holds h D μ p q r := by simpa using a.holds h D μ p q (r + t h μ) }
theorem went_ledger {t : [Decoding] → _} (a : o.Sure s L' ∧ o.After s L o s L' ∧ o.Frame L o s L') : Went o s L o s L' @t @t := ⟨a.1, a.2.1, a.2.2, fun _ _ _ _ _ _ => id⟩
theorem went_gains {δ} (h : o.Sure s L) (g : Gains s s' δ) : Went o s L o s' L (fun _ => δ) 0 := let ⟨a, b, d, _⟩ := sure_gains h g
  ⟨a, b, d, fun _ _ _ p _ _ e => (holds_gains (h.fine _ _ _ p).1 g).2 (by simpa using e)⟩
section
variable {m : StateT Oracles.V V β} {taken : [Decoding] → Hid → Meanings → F} {left : [Decoding] → β → Hid → Meanings → F}
theorem Serves.use {facts Q} (a : Serves A m o s L @taken @left facts) (h : o.Sure s L)
    (g : ∀ b o' s' L', Went o s L o' s' L' @taken (left b) → facts b o' s' L' → Q b (o', s') L') : hp A m (o, s) L Q :=
  letI := A.judge; hp_mono (a h) fun b _ _ q => g b _ _ _ ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.2⟩ q.2.2.2.1
theorem serves_of {facts} (a : o.Sure s L → hp A m (o, s) L fun b p L' => Went o s L p.1 p.2 L' @taken (left b) ∧ facts b p.1 p.2 L') :
    Serves A m o s L @taken @left facts := fun h => letI := A.judge; hp_mono (a h) fun _ _ _ q => ⟨q.1.1, q.1.2, q.1.3, q.2, q.1.4⟩
end
theorem Exact.hp {m : StateT Oracles.V V β} {taken : [Decoding] → _} {left : [Decoding] → _} {facts Q} (a : ∀ [Judge], Exact m o s @taken @left facts) (h : o.Sure s L)
    (g : ∀ b o' s', facts b o' s' → (∀ [Decoding] μ, o.Fine μ s → o.Later μ s μ o' s' ∧ o'.Fine μ s' ∧
      ∀ r, (o'.Holds μ s' (r + left b μ) ↔ o.Holds μ s (r + taken μ))) → Q b (o', s') L) : hp A m (o, s) L Q :=
  letI := A.judge; let ⟨_, _, f⟩ := h.shape; hp_wp (a.use f fun b o' s' _ => g b o' s')
theorem at_modify {α} {a : Array α} {n f y} (m : a[n]? = some y) : (a.modify n f)[n]? = some (f y) := by simp [Array.getElem?_modify, m]
theorem mem_modify {n f z} (m : y ∈ o.sheets[n]?) (a : z ∈ o.sheets.modify n f) : z = f y ∨ z ∈ o.sheets := by
  obtain ⟨i, a⟩ := Array.getElem?_of_mem a; rw [Array.getElem?_modify] at a; split at a
  · subst i; rw [show o.sheets[n]? = _ from m] at a; cases a; exact .inl rfl
  · exact .inr (Array.mem_of_getElem? a)
theorem forall_modify {n f} {p : SheetState.V → Prop} (m : y ∈ o.sheets[n]?) (a : p (f y)) (b : ∀ z ∈ o.sheets, p z) : ∀ z ∈ o.sheets.modify n f, p z :=
  fun z u => (mem_modify m u).elim (· ▸ a) (b z)
theorem ready_modify [Decoding] {μ n f} (r : o.Ready μ s) (m : y ∈ o.sheets[n]?) (answered : s.Fixed (f y).all.key → !(f y).last → (f y).oracle.Answered)
    (dealt : ∀ q ∈ (f y).dealt, let n := q.1.shape[1]!; μ q.2.key = fun l => if InBox l [c * n] then q.1.at μ 1 [l[0]! / n, l[0]! % n] else 0) :
    Oracles.V.Ready μ { o with sheets := o.sheets.modify n f } s :=
  { r with answered := ⟨forall_modify (f := f) m answered r.answered.1, r.answered.2⟩, dealt := forall_modify (f := f) m dealt r.dealt }
/-- A sheet changes in size or holders alone. -/
theorem sure_resize {n} {size held : SheetState.V → ℕ} (h : o.Sure s L) (m : y ∈ o.sheets[n]?) (le : y.size ≤ size y ∧ o.bounds n ≤ held y) :
    let o' := { o with sheets := o.sheets.modify n fun y => { y with size := size y, held := held y } }
    (∀ [Decoding] μ, o.Fine μ s → o.Later μ s μ o' s ∧ o'.Fine μ s) → o'.Sure s L ∧ o.After s L o' s L ∧ (held y = y.held → o.Frame L o' s L) := by
  intro o' step
  have a := (h.sheets n y m).2
  refine have u := (sure_modify (o' := o') (s' := s) (f := fun y => { y with size := size y, held := held y }) h (grown_refl h) m rfl ⟨fun _ => id, h.pools.1, rfl, rfl, fun _ _ => rfl⟩ ⟨fun _ => id, fun z u => ⟨z, u, rfl⟩⟩ (fun _ => .inl)
    (fun _ _ _ p => ?_) rfl (fun _ _ _ => ⟨rfl, rfl⟩) ⟨le.2, { a with pending := fun u => (a.pending u).imp_right fun b l w => ?_ }, rfl, le.1⟩
    (fun _ _ _ _ u => by exact u) (fun _ _ _ => id) (fun _ _ => rfl) rfl); ⟨u.1, u.2.1, fun e => u.2.2.2 (by rw [← e]; rfl) fun _ _ _ _ => id⟩
  · obtain ⟨f, r⟩ := h.fine _ _ _ p; have m' := Array.mem_of_getElem? m; unfold o'
    exact ⟨(step _ f).2, ready_modify r m (r.answered.1 y m' :) (r.dealt y m' :), (step _ f).1⟩
  · obtain _ | ⟨b1, _ | ⟨b2, b3⟩⟩ := b l w; exact .cons b1 (.cons (b2.trans_le le.1) b3)
theorem hp_held (g : ℕ → ℕ) (h : o.Sure s L) (held : ∀ y ∈ o.sheets[sheet.number]?, o.bounds sheet.number ≤ g y.held) :
    hp A (Sheet.change.V sheet fun y => { y with held := g y.held }) (o, s) L fun _ p L' => L' = L ∧ p.2 = s ∧ p.1.Sure s L ∧ o.After s L p.1 s L ∧
      p.1 = { o with sheets := o.sheets.modify sheet.number fun y => { y with held := g y.held } } := Exact.hp (exact_held g) h fun _ _ _ ⟨a, b⟩ step => by
  subst a b; refine ⟨rfl, rfl, and_assoc.1 ⟨?_, rfl⟩⟩
  cases m : o.sheets[sheet.number]? with
  | none => rw [show o.sheets.modify _ _ = o.sheets from Array.ext_getElem? fun i => by rw [Array.getElem?_modify]; split <;> simp_all]; exact ⟨h, after_refl.1⟩
  | some y => exact (sure_resize (size := (·.size)) h m ⟨le_rfl, held y m⟩ fun _ f => (step _ f).imp_right (·.1)).imp_right (·.1)
theorem hp_hold (h : o.Sure s L) : hp A (Sheet.hold.V sheet) (o, s) L fun _ p L' => L' = L ∧ p.2 = s ∧ p.1.Sure s L ∧ o.After s L p.1 s L ∧
    p.1 = { o with sheets := o.sheets.modify sheet.number fun y => { y with held := y.held + 1 } } :=
  hp_held (· + 1) h fun y m => (h.sheets _ y m).1.trans (Nat.le_succ _)
theorem hp_release (h : o.Sure s L) (held : ∀ y ∈ o.sheets[sheet.number]?, o.bounds sheet.number < y.held) :
    hp A (Sheet.release.V sheet) (o, s) L fun _ p L' => L' = L ∧ p.2 = s ∧ p.1.Sure s L ∧ o.After s L p.1 s L ∧
    p.1 = { o with sheets := o.sheets.modify sheet.number fun y => { y with held := y.held - 1 } } :=
  hp_held (· - 1) h fun y m => Nat.le_sub_one_of_lt (held y m)
theorem serves_newSheet {name grain masked} : Serves A (newSheet.V name grain masked) o s L 0 0 fun x o' s' L' => L' = L ∧ Gentle o s L o' s' L' ∧
    x.number = o.sheets.size ∧ ∃ y : SheetState.V, o' = { o with sheets := o.sheets.push y } ∧ y.size = 0 ∧ y.held = 0 ∧ y.grain = grain ∧
      y.maskedWeights = masked ∧ y.all.key ∈ s'.pending ∧ 2 * s.count ≤ y.all.key ∧ y.dealt = [] := serves_of fun h => Exact.hp exact_newSheet h <| by
  rintro x _ s' ⟨number, y, rfl, size, grain, masked, new, held, dealt, rows, small, pending⟩ step; dsimp only
  obtain ⟨D, μ, f⟩ := h.shape; have fixed k a := ((step μ f).1.keeps k a).1
  have back k (a : k < 2 * s.count) (b : s'.Fixed k) : s.Fixed k := ⟨a, fun u => b.2 (pending ▸ .tail _ u)⟩
  have no : ¬s'.Fixed y.all.key := fun u => u.2 (pending ▸ .head _)
  have old {i : ℕ} {z} (m : z ∈ o.sheets[i]?) : z ∈ (o.sheets.push y)[i]? := by
    rw [Array.getElem?_push, if_neg (Array.getElem?_eq_some_iff.1 m).1.ne]; exact m
  have cases {i : ℕ} {z} (m : z ∈ (o.sheets.push y)[i]?) : i = o.sheets.size ∧ z = y ∨ z ∈ o.sheets[i]? := by
    rw [Array.getElem?_push] at m; split at m; exacts [.inl ⟨‹_›, (Option.some.inj m).symm⟩, .inr m]
  have count := count_le f fixed
  refine ⟨⟨(grown_refl h).sure h _ (fun _ _ _ p => ?_) (fun k l m => (h.written k l m).imp_right (by omega)) fixed (fun _ _ _ => .inl) (fun i z m => ?_) (by simp)
      fun _ _ z m => ⟨z, old m, fun _ => id⟩, { (after_refl (o := o) (s := s) (L := L)).1 with
        allows _ _ _ p := ⟨p, (step _ (h.fine _ _ _ p).1).1⟩, count, fixed, sheets i z m := ⟨z, old m, rfl, le_rfl⟩
        new i z m e := (cases m).elim (·.2 ▸ new) fun m => by cases e.symm.trans m },
      fun i z m _ m' => by cases (old m).symm.trans m'; exact ⟨fun _ _ _ _ => id, rfl, fun _ _ _ => id⟩, fun _ _ _ p _ r => ((step _ (h.fine _ _ _ p).1).2.2 r).2⟩,
    rfl, ⟨fun _ => .imp_right fun ⟨k, i, e, u⟩ => ⟨k, i, e, u.imp_left (by omega)⟩, pending ▸ List.subset_cons_self .., rfl⟩, number, y, rfl, size, held, grain, masked,
    pending ▸ .head _, new, dealt⟩
  · obtain ⟨f, r⟩ := h.fine _ _ _ p; have r := ready_on f r back
    exact ⟨(step _ f).2.1, { r with answered := ⟨fun z m => (Array.mem_push.1 m).elim (r.answered.1 z) (fun e u => absurd (e ▸ u) no), r.answered.2⟩
                                    dealt z m := (Array.mem_push.1 m).elim (r.dealt z) (· ▸ dealt ▸ nofun) }⟩
  · obtain ⟨rfl, rfl⟩ | m := cases m
    · exact ⟨(List.countP_eq_zero.2 fun q u => by simpa using (h.bounded q u).1.ne).trans_le (Nat.zero_le _), small, fun _ _ _ _ => funext fun l => by
        rw [h.blank _ l fun u => (h.written _ l u).2.not_ge new, h.blank _ l fun u => (h.written _ l u).2.not_ge new],
        fun _ => ⟨rows, fun l u => absurd new (h.written _ l u).2.not_ge⟩, (absurd · no)⟩
    · exact (h.sheets i z m).imp_right fun a => (grown_refl h).sheet a ⟨back _ (f.sheets.1 z (Array.mem_of_getElem? m)).all.2.2.2, fixed _⟩ fun n => ⟨a.settled, (a.pending n).2⟩
theorem area_part {first shape} (entry : x.entry = id) (two : x.shape = [c, 0]) : (area x first shape).Area first (first + shape.prod) := by
  obtain ⟨u, inv, -⟩ := overAll_digits shape
  have e : (area x first shape).shape = c :: shape := by simp [Secret.part.V, Secret.view.V, two]
  refine ⟨fun l => (l.headD 0, first + digits.V (l.tail.zip shape)), ?_, ?_⟩ <;> rw [e]
  · rintro _ (_ | ⟨-, a⟩) _ (_ | ⟨-, b⟩) e
    simp only [List.headD_cons, List.tail_cons, Prod.mk.injEq, Nat.add_left_cancel_iff] at e
    rw [e.1, ← inv _ a, e.2, inv _ b]
  · rintro _ (_ | ⟨a, b⟩)
    exact ⟨a, Nat.le_add_right .., Nat.add_lt_add_left (digitsV_lt b) _, fun _ => by simp [Secret.part.V, Secret.view.V, two, entry]⟩
theorem blank_past {i : ℕ} (h : o.Sure s L) (m : y ∈ o.sheets[i]?) (no : ¬s.Fixed y.all.key) {lo hi} (le : y.size ≤ lo) : L.mind.Blank y.all.key lo hi :=
  fun _ _ a _ u => by obtain _ | ⟨-, _ | ⟨b, -⟩⟩ := ((h.sheets i y m).2.pending no).2 _ u; omega
theorem serves_add {shape} : Serves A (Sheet.add.V sheet shape) o s L 0 0 fun x o' s' L' => L' = L ∧ s' = s ∧ x.Picks ∧ Even x.key ∧ x.key < 2 * s.count ∧
    ¬s.Fixed x.key ∧ x.shape = c :: shape ∧ ∃ y ∈ o.sheets[sheet.number]?, ∃ first, y.size ≤ first ∧ (y.size = 0 → first = 0) ∧
      x = area y.all first shape ∧ o' = { o with sheets := o.sheets.modify sheet.number ({ · with size := first + shape.prod }) } ∧
      x.Area first (first + shape.prod) ∧ L.mind.Blank x.key first (first + shape.prod) ∧ x.Stops shape := serves_of fun h => Exact.hp exact_add h <| by
  rintro _ _ _ ⟨rfl, a1, a2, a3, a4, a5, y, m, first, ⟨-, le⟩, zero, rfl, rfl⟩ step
  obtain ⟨D, μ, f⟩ := h.shape; have u := (f.sheets.1 y (Array.mem_of_getElem? m)).all
  obtain ⟨b1, b2, b3⟩ := sure_resize (size := fun _ => first + shape.prod) (held := (·.held)) h m ⟨by omega, (h.sheets _ y m).1⟩ fun _ f => (step _ f).imp_right (·.1)
  exact ⟨⟨b1, b2, b3 rfl, fun _ _ _ p _ r => ((step _ (h.fine _ _ _ p).1).2.2 r).2⟩, rfl, rfl, a1, a2, a3, a4, a5, y, m, first, le, zero, rfl, rfl,
    area_part u.1 u.2.1, blank_past h m a4 le, area_stops ⟨u.1, u.2.1⟩ _ _⟩
/-- Room that was added since the state o is filled. -/
theorem Went.fill {t u : [Decoding] → _} {lo hi} {i : ℕ} (a : Went o s L o' s' L' @t @u) (m : y ∈ o'.sheets[i]?) (key : x.key = y.all.key) (area : x.Area lo hi)
    (inside : hi ≤ y.size) (blank : L'.mind.Blank x.key lo hi) (settled : ∀ l, InBox l x.shape → L'.SettledBut y.keys (v · l))
    (new : ∀ z ∈ o.sheets[i]?, z.size ≤ lo) : Went o s L o' s' (L'.think (·.fill x v)) @t @u ∧ (L'.think (·.fill x v)).Has x v := by
  obtain ⟨b1, b2, b3, b4⟩ := sure_fill a.sure m key area inside blank settled
  refine ⟨⟨b1, after_trans a.after b2, fun j z n z' n' => (a.frame j z n z' n').imp_left fun g no p q le w => b4 _ _ _ ?_ (g no p q le w),
    fun h D μ p => a.holds h D μ (b2.allows h D μ p).1⟩, b3⟩
  obtain ⟨D, μ, f⟩ := a.sure.shape; obtain ⟨_, e, all, -⟩ := a.after.sheets j z n; cases e.symm.trans n'
  refine or_iff_not_imp_left.2 fun e => .inl (le.trans (new z ?_))
  exact key_apart f m n' (.head _) (by rw [← key, ← not_not.1 e, ← all]; exact .head _) ▸ n
/-- Room that is filled at once, by a step f that fills it with v. -/
theorem hp_add_fill {shape Q} {f : SecretV → Mind → Mind} {k : SecretV → StateT Oracles.V V β} (h : o.Sure s L) (fills : ∀ x, f x L.mind = L.mind.fill x v)
    (settled : ∀ l, InBox l (c :: shape) → L.SettledBut (· = key o sheet) (v · l))
    (g : ∀ x o', Went o s L o' s (L.think (f x)) 0 0 → Gentle o s L o' s (L.think (f x)) → o' = { o with sheets := o'.sheets } → x.Picks → Even x.key → x.key < 2 * s.count →
      x.key = key o sheet → x.shape = c :: shape ∧ x.Stops shape → (L.think (f x)).Has x v → hp A (k x) (o', s) (L.think (f x)) Q) :
    hp A (Sheet.add.V sheet shape >>= fun x => StateT.lift (V.ghost (f x)) >>= fun _ => k x) (o, s) L Q := by
  let _ := A.judge; refine hp_bind (serves_add.use h ?_)
  rintro x _ _ _ w ⟨rfl, rfl, a1, a2, a3, -, a5, y, m, first, le, -, e, rfl, room, blank, stops⟩; hp_step
  have key : x.key = y.all.key := e ▸ rfl
  have k' : Direct.key o sheet = y.all.key := by simp [Direct.key, getElem!_def, show _ = _ from m]
  have := w.fill (v := v) (at_modify m) key room le_rfl blank
    (fun l u => (settled l (a5 ▸ u)).mono le_rfl fun _ e => e ▸ k' ▸ .head _) fun z n => by cases m.symm.trans n; exact le
  rw [Ledger.think, ← fills] at this
  exact g x _ this.1 ⟨fun _ => id, fun _ => id, (congrArg (Mind.get · "operand") (fills x)).trans (Mind.get_write (by decide) (by decide))⟩ rfl a1 a2 a3 (key.trans k'.symm) ⟨a5, stops⟩ this.2
end Readable.Direct
