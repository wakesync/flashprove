-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The steps of an opening, ahead of their move and behind it. -/
import Direct.HonestRuns
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
variable [Setting] {A : Aim} {o o' o'' : Oracles.V} {s s' s'' : State} {L L' L'' : Ledger} {key lo hi : ℕ}

structure StepPiece where
  (step : StepV) (Y : ℕ → ℕ → Hid → Values) (lo hi : ℕ) (back : List Reduced.V → Hid → F) (extra : Hid → F) (net : List Reduced.V → Hid → Meanings → F)
variable (o s L key lo hi) in
def Unfilled : Prop := hi = 0 ∨ key ∈ s.pending ∧ (∃ i : ℕ, ∃ y ∈ o.sheets[i]?, y.all.key = key ∧ hi ≤ y.size) ∧ L.mind.Blank key lo hi
theorem Unfilled.later {a b} (h : Unfilled o s L key lo hi) (g : Advances o o' s s' L L') (f : FrameBut o o' s' L L' key a b) (apart : hi ≤ a ∨ b ≤ lo) :
    Unfilled o' s' L' key lo hi := h.imp_right fun ⟨p, ⟨i, y, m, e, le⟩, u⟩ => by
  obtain ⟨y', m', e', le'⟩ := g.sheets i y m; subst e
  exact ⟨g.pending p, ⟨i, y', m', by rw [e'], le.trans le'⟩, (f i y m y' m').1 (·.2 (g.pending p)) _ _ (.inr apart) le u⟩
variable (A o s L key) in
/-- It waits for the move. -/
structure StepPiece.Waits (q : StepPiece) : Prop where
  (settled : ∀ n i, L.Settled (q.Y n i)) (continues : Continues A o s L q.step q.Y key q.lo q.hi q.back) (unfilled : Unfilled o s L key q.lo q.hi)
  net : ∀ h (D : Decoding) μ, L.Allows h D μ → ∀ k left, Moved q.step.1 k left → q.back left h - q.extra h = q.net left h μ
theorem StepPiece.Waits.later {q : StepPiece} {a b} (h : q.Waits A o s L key) (g : Advances o o' s s' L L') (f : FrameBut o o' s' L L' key a b)
    (apart : q.hi ≤ a ∨ b ≤ q.lo) : q.Waits A o' s' L' key := ⟨fun n i => (h.settled n i).mono g.le, fun _ _ _ u => h.continues _ _ _ (g.trans u),
  h.unfilled.later g f apart, fun x D μ u => h.net x D μ (g.allows x D μ u).1⟩
def StepPiece.Behind (q : StepPiece) (o : Oracles.V) (key : ℕ) : Prop := q.hi = 0 ∨ ∀ y ∈ o.sheets, y.all.key = key → y.size ≤ q.lo
def stackOf (qs : List StepPiece) (old : ℕ → ℕ → ℕ → Hid → Values) : ℕ → ℕ → ℕ → Hid → Values := qs.foldl (fun u q j => j.casesOn q.Y u) old
variable (A o o' s s' L L' key) in
/-- What actions have made so far. -/
structure Piled (taken : [Decoding] → Meanings → F) (qs : List StepPiece) : Prop where
  (sure : o'.Sure s' L') (onward : Advances o o' s s' L L') (frame : FrameBut o o' s' L L' key 0 0) (queue : L'.mind.queued = stackOf qs L.mind.queued)
  (each : ∀ q ∈ qs, q.Waits A o' s' L' key ∧ q.Behind o key) (apart : qs.Pairwise fun q q' => q'.hi ≤ q.lo ∨ q.hi ≤ q'.lo)
  holds : ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → ∀ r, o.Holds μ s (r + taken μ) →
    o'.Holds μ s' (r + (qs.map fun q => valueAll q.step.1 (q.Y · · h) - q.extra h).sum)
theorem Piled.append {t t' : [Decoding] → _} {qs qs'} (h : Piled A o o' s s' L L' key @t qs) (g : Piled A o' o'' s' s'' L' L'' key @t' qs') :
    Piled A o o'' s s'' L L'' key (fun μ => t μ + t' μ) (qs ++ qs') := by
  refine ⟨g.sure, h.onward.trans g.onward, h.frame.trans g.frame h.onward.sheets g.onward.fixed, by rw [g.queue, h.queue, stackOf, stackOf, stackOf, List.foldl_append],
    List.forall_mem_append.2 ⟨fun q m => (h.each q m).imp_left (·.later g.onward g.frame (.inr zero_le)), fun q m => (g.each q m).imp_right (.imp_right fun u y k e => ?_)⟩,
    List.pairwise_append.2 ⟨h.apart, g.apart, fun q m q' m' => ?_⟩, fun x D μ a v r u => ?_⟩
  · obtain ⟨i, k⟩ := Array.getElem?_of_mem k; obtain ⟨y', k', e', le⟩ := h.onward.sheets i y k
    exact le.trans (u y' (Array.mem_of_getElem? k') (e' ▸ e))
  · obtain u | ⟨-, ⟨i, y, k, e, le⟩, -⟩ := (h.each q m).1.unfilled; · omega
    exact (g.each q' m').2.imp (by omega) fun u => le.trans (u y (Array.mem_of_getElem? k) e)
  · have := h.holds x D μ (g.onward.allows x D μ a).1 (valid_of g.onward.le a v) (r + t' μ) (by convert u using 1; ring)
    convert g.holds x D μ a v _ (by rwa [add_right_comm] at this) using 1; simp; ring
theorem Piled.quiet (h : Runs o s L L' (o', s')) (pending : s.pending ⊆ s'.pending) : Piled A o o' s s' L L' key 0 [] :=
  ⟨h.sure, h.after.onward pending, h.frame.but, congrArg (fun u j n i => u (Nat.pair j (Nat.pair n i))) (h.after.registers "queue" (by simp)), nofun, .nil,
    fun x D μ a v r u => h.holds x D μ a v _ u⟩
theorem queued_queue {m : Mind} {q} : (m.queue q).queued = q := by funext j n i; simp [Mind.queued, Mind.queue, Nat.unpaired]
theorem YieldsStep.piled {m} {t : [Decoding] → _} {net handed facts} (h : YieldsStep A o s L m key lo hi @t net handed facts) (sure : o.Sure s L)
    (unfilled : Unfilled o s L key lo hi) {o₀ s₀ L₀} (before : Piled A o₀ o s₀ s L₀ L key 0 []) (behind : hi = 0 ∨ ∀ y ∈ o₀.sheets, y.all.key = key → y.size ≤ lo) :
    hp A m (o, s) L fun step p L' => ∃ q : StepPiece, Piled A o₀ p.1 s₀ p.2 L₀ L' key @t [q] ∧ q.step = step ∧ q.net = net ∧ facts p.1 ∧
      ∀ k left, Moved step.1 k left → handed left := by
  let _ := A.judge
  refine hp_mono (h sure) ?_
  rintro step p _ ⟨L₁, Y, back, extra, rfl, a, b, d, e, f, g, k, l, u⟩
  obtain ⟨a', grown, e', -⟩ := sure_think (f := (·.push Y)) a fun n m => Function.update_of_ne (by rintro rfl; simp at m) ..
  have on := before.onward.trans (b.onward d)
  refine ⟨⟨step, Y, lo, hi, back, extra, net⟩, ⟨a', on.trans onward_queue, (before.frame.trans e.but before.onward.sheets b.fixed).trans e'.but on.sheets fun _ => id,
    queued_queue.trans ?_, List.forall_mem_singleton.2 ⟨StepPiece.Waits.later ⟨g, k, unfilled.later (b.onward d) (e.but (lo := 0) (hi := 0)) (.inr zero_le),
      fun x D μ v => (u x D μ v).1⟩ onward_queue (e'.but (lo := 0) (hi := 0)) (.inr zero_le), behind⟩, List.pairwise_singleton .., fun x D μ v w r z => ?_⟩, rfl, rfl, f, l⟩
  · have : L₁.mind.queued = L₀.mind.queued :=
      (congrArg (fun u j n i => u (Nat.pair j (Nat.pair n i))) (b.registers "queue" (by simp))).trans before.queue
    rw [this]; rfl
  · have v := grown.allows v
    simpa using (u x D μ v).2 w r (by simpa using before.holds x D μ (b.allows x D μ v).1 (valid_of b.le v w) _ (by simpa using z))
theorem Begins.yields {m} {facts : Oracles.V → Prop} (h : Begins A o s L m key 0 0 0 0 fun _ => facts) : YieldsStep A o s L m key 0 0 0 0 (fun _ => True) facts :=
  fun sure => by let _ := A.judge; exact hp_mono (h sure) fun _ _ _ ⟨L₁, Y, a, b, d, e, f, g, k, l, u⟩ => ⟨L₁, Y, 0, 0, a, b, d, e, f, g, k, l, fun _ _ _ => trivial,
    fun x D μ v => ⟨fun _ _ _ => sub_self _, fun w r z => by simpa using u x D μ v w r z⟩⟩
theorem hp_phase {α} {l : List α} {f : α → StateT Oracles.V V StepV} {P : α → StepPiece → Prop} {J : Oracles.V → State → Ledger → Prop}
    (taken : [Decoding] → α → Meanings → F) (sure : o.Sure s L) (start : J o s L) (each : ∀ a ∈ l, ∀ o s L, J o s L → Oracles.V.Sure o s L →
      hp A (f a) (o, s) L fun step p L' => ∃ q, Piled A o p.1 s p.2 L L' key (taken a) [q] ∧ q.step = step ∧ P a q ∧ J p.1 p.2 L') :
    hp A (l.mapM f) (o, s) L fun steps p L' => ∃ qs, Piled A o p.1 s p.2 L L' key (fun μ => (l.map (taken · μ)).sum) qs ∧ qs.map (·.step) = steps ∧
      List.Forall₂ P l qs ∧ J p.1 p.2 L' := by
  let _ := A.judge
  induction l generalizing o s L with
  | nil => exact hp_pure ⟨[], .quiet (.refl sure) fun _ => id, rfl, .nil, start⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    exact hp_then (each a (by simp) _ _ _ start sure) fun _ _ _ ⟨q, h, e, u, v⟩ => hp_then (ih h.sure v fun a m => each a (by simp [m]))
      fun _ _ _ ⟨qs, g, e', u', v'⟩ => hp_pure ⟨q :: qs, h.append g, e ▸ e' ▸ rfl, .cons u u', v'⟩

theorem stackOf_add (qs old j) : stackOf qs old (j + qs.length) = old j := by
  induction qs generalizing old j with
  | nil => rfl
  | cons q qs ih => exact (congrArg _ (by simp; omega)).trans (ih _ (j + 1))
/-- The operands of all steps and of the summands beside. -/
def joinedOf (Y : ℕ → ℕ → Hid → Values) : List StepPiece → ℕ → ℕ → Hid → Values
  | [], n => Y n
  | q :: qs, n => if n < q.step.1.length then q.Y n else joinedOf Y qs (n - q.step.1.length)
theorem gathered_eq {m : Mind} : ∀ {qs old}, m.queued = stackOf qs old → m.gathered (qs.map (·.step.1.length)) = joinedOf m.beside qs
  | [], _, _ => rfl
  | q :: qs, old, e => funext fun n => by
    have := stackOf_add qs (fun j => j.casesOn q.Y old) 0
    rw [List.map_cons, Mind.gathered, joinedOf, gathered_eq (qs := qs) e, List.length_map, e, ← zero_add qs.length]; exact this ▸ rfl
theorem right_get {α} [Inhabited α] (l l' : List α) {n} (h : l.length = n) (i) : (l ++ l')[n + i]! = l'[i]! := by simp [← h, List.getElem?_append_right]
theorem left_get {α} [Inhabited α] (l l' : List α) {i} (h : i < l.length) : (l ++ l')[i]! = l[i]! := by simp [List.getElem?_append_left h]
theorem joined {beside : List Summand.V} (Y) : ∀ qs : List StepPiece, let all := qs.map (·.step.1) ++ beside.map ([·])
    (∀ P : (ℕ → Hid → Values) → Prop, (∀ q ∈ qs, ∀ n, P (q.Y n)) → (∀ n < beside.length, P (Y n)) → ∀ n < all.flatten.length, P (joinedOf Y qs n)) ∧
    (∀ h, valueAll all.flatten (joinedOf Y qs · · h) = (qs.map fun q => valueAll q.step.1 (q.Y · · h)).sum + valueAll beside (Y · · h)) ∧
    ∀ k left, Moved all.flatten k left → ∃ own rest, (all.map List.length).splitLengths left = own ++ rest ∧ rest.length = beside.length ∧
      List.Forall₂ (fun q y => Moved q.step.1 k y) qs own ∧ Moved beside k rest.flatten ∧ ∀ h, owedAll all.flatten (joinedOf Y qs · · h) left =
        ((qs.zip own).map fun z => owedAll z.1.step.1 (z.1.Y · · h) z.2).sum + owedAll beside (Y · · h) rest.flatten
  | [] => by
    have e : (beside.map ([·])).flatten = beside := by induction beside <;> simp [*]
    simp only [List.map_nil, List.nil_append, e]
    refine ⟨fun _ _ => id, by simp [joinedOf], fun k left h => ⟨[], _, rfl, by simp, .nil, ?_⟩⟩
    rw [List.flatten_splitLengths _ _ (by rw [← List.length_flatten, e, h.left.length_eq])]; exact ⟨h, by simp [joinedOf]⟩
  | q :: qs => by
    obtain ⟨each, value, after⟩ := joined Y qs
    simp only [List.map_cons, List.cons_append, List.flatten_cons, joinedOf]
    generalize qs.map (·.step.1) ++ beside.map ([·]) = all at *
    let n := q.step.1.length
    refine ⟨fun P a b i m => ?_, fun h => ?_, fun k left moved => ?_⟩
    · split; exacts [a q (by simp) _, each P (fun x u => a x (by simp [u])) b _ (by rw [List.length_append] at m; omega)]
    · rw [List.sum_cons, add_assoc, ← value, valueAll, List.length_append, sum_range_add]
      exact congrArg₂ _ (sum_congr rfl fun i m => by rw [left_get _ _ (mem_range.1 m), if_pos (mem_range.1 m)]) (sum_congr rfl fun i _ => by rw [right_get _ _ rfl]; simp)
    have a := List.forall₂_take n moved.left; have b := List.forall₂_drop n moved.left
    rw [List.take_left' rfl] at a; rw [List.drop_left' rfl] at b
    have len : (left.take n).length = n := a.length_eq.symm
    obtain ⟨own, rest, e, size, each, side, owed⟩ := after k _ ⟨moved.drawn, b⟩
    refine ⟨left.take n :: own, rest, by rw [List.splitLengths_cons, e]; rfl, size, .cons ⟨moved.drawn, a⟩ each, side, fun h => ?_⟩
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, add_assoc, ← owed, owedAll, List.length_append, sum_range_add]
    conv_lhs => rw [← List.take_append_drop n left]
    exact congrArg₂ _ (sum_congr rfl fun i m => by rw [left_get _ _ (mem_range.1 m), left_get (left.take n) _ ((mem_range.1 m).trans_eq len.symm), if_pos (mem_range.1 m)])
      (sum_congr rfl fun i _ => by rw [right_get _ _ rfl, right_get _ _ len]; simp)
/-- The steps after the move. -/
theorem hp_after {k} {qs : List StepPiece} {own} (rest) (h : List.Forall₂ (fun q y => Moved q.step.1 k y) qs own) (sure : o'.Sure s' L')
    (after : o.After s L o' s' L') (frame : o.Frame L o' s' L') (each : ∀ q ∈ qs, q.Waits A o' s' L' key ∧ q.Behind o key)
    (apart : qs.Pairwise fun q q' => q'.hi ≤ q.lo ∨ q.hi ≤ q'.lo) :
    hp A (forIn ((qs.map (·.step)).zip (own ++ rest)) PUnit.unit fun (z : StepV × _) _ => z.1.2 z.2 >>= fun _ => pure (.yield PUnit.unit)) (o', s') L' fun _ p L'' =>
      p.1.Sure p.2 L'' ∧ o'.After s' L' p.1 p.2 L'' ∧ o.Frame L p.1 p.2 L'' ∧ s'.pending ⊆ p.2.pending ∧ Quiet o' p.1 ∧ ∀ h (D : Decoding) μ, L''.Allows h D μ → L''.valid h → ∀ r,
        o'.Holds μ s' (r + ((qs.zip own).map fun z => owedAll z.1.step.1 (z.1.Y · · h) z.2).sum) → p.1.Holds μ p.2 (r + ((qs.zip own).map fun z => z.1.back z.2 h).sum) := by
  let _ := A.judge
  induction h generalizing o' s' L' with
  | nil => exact hp_pure ⟨sure, after_refl.1, frame, fun _ => id, by simp [Quiet], fun _ _ _ _ _ _ => id⟩
  | @cons q y qs own a _ ih =>
    rw [List.map_cons, List.cons_append, List.zip_cons_cons, List.forIn_cons]
    obtain ⟨w, b⟩ := each q (by simp); rw [List.pairwise_cons] at apart
    refine hp_bind (hp_then (w.continues _ _ _ (after_refl.1.onward fun _ => id) sure (w.unfilled.elim (fun e _ _ _ u => by omega) (·.2.2)) _ _ a) ?_)
    rintro _ p L₁ ⟨u₁, u₂, u₃, u₄, u₅, u₆⟩
    have f := frame.but.trans u₄ after.sheets u₂.fixed
    refine hp_pure (hp_mono (ih u₁ (after_trans after u₂) (b.elim (fun e i y m y' m' => (f i y m y' m').imp_left fun g p a b => g p a b (by omega)) f.frame)
      (fun x m => (each x (by simp [m])).imp_left (·.later (u₂.onward u₃) u₄ (apart.1 x m))) apart.2) ?_)
    rintro _ _ _ ⟨v₁, v₂, v₃, v₄, v₅, v₆⟩
    refine ⟨v₁, after_trans u₂ v₂, v₃, List.Subset.trans u₃ v₄, by clear * - u₅ v₅; simp_all [Quiet], fun x D μ a v r z => ?_⟩
    have := u₆ x D μ (v₂.allows x D μ a).1 (valid_of v₂.le a v) _ (by rwa [List.zip_cons_cons, List.map_cons, List.sum_cons, ← add_assoc, add_right_comm] at z)
    convert v₆ x D μ a v _ (by rwa [add_right_comm] at this) using 1; simp; ring
end Readable.Direct
