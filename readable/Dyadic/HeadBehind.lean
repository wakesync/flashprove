-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The later slots repeat the texts behind a prompt (KL.Behind). -/
import Dyadic.SafeguardTokens
import Dyadic.HeadRules
import KL.ClassHears
noncomputable section
namespace Readable.Direct.Dy
set_option linter.unusedSectionVars false
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.fix.V Tensor.sized.V Tensor.scaled.V Tensor.V.val Grid.V.run
open KL KL.Spec Readable.Model Model Finset Function Behind
open Says (halfSlot)
variable [Setting] [Booked] [M : Bfloat] {E : Ends.Model} [X : Fit E] [Y : Mannered] [Guarded] {Q : Seating.V} {L : Starts}
/-- What KL.Behind.ok asks of the sizes. -/
structure Paired (E : Ends.Model) [X : Fit E] (K : Behind.Setting) : Prop where
  (ok : E.ok) (flat : E.spread = false) (rows : X.rowAxes = position) (slots : E.slots = M.slots) (prompted : M.terms.prompted = K.length)
  length : 0 < K.length ∧ 5 * (3 + E.question + K.length) ≤ E.channels
/-- What takes a tensor from the later slots to the first. -/
def Brings (E : Ends.Model) [Fit E] (f : Tensor.V → Tensor.V) : Prop := ∀ {x a} z, Is x (rowDict E) a (z.val x.W) →
  Is x (rowDict E) (f a) ((Spec.Ex.sum (halfSlot E) (.tie (var (halfSlot E)) (var E.slot) * second E z)).val x.W)
omit [Setting] [Booked] M X Y [Guarded] in
theorem lagged_val {K W e} (D : Dated (data E K) W) (so : E.ok) (flat : E.spread = false) (o : Ok e) {p q} (hp : p < 70) (hq : q < 70) :
    (lagged E K p q).val W e = if K.length ≤ e (E.row p) ∧ e (E.row q) = e (E.row p) - K.length then 1 else 0 := let ⟨_, D, s⟩ := D
  (Ex.val_congr _ _ fun n m => by simp [lagged, flat] at m; obtain rfl | rfl := m <;> exact s _ nofun nofun).trans (Behind.lagged_val D so (by simp [flat]) o hp hq)
omit [Setting] [Booked] M X Y [Guarded] in
theorem ahead_val {K W e} (D : Dated (data E K) W) (l0 : 0 < K.length) (l2 : 5 * (3 * E.many + E.question + K.length) ≤ E.channels) :
    (Behind.ahead E K).val W e = ∑ k ∈ range K.length, (if e (E.row 42) = k then 1 else 0) * E.number W.guard (3 + E.question + k) := by
  obtain ⟨W', D, s⟩ := D
  rw [show W.guard = W'.guard from funext₂ fun _ _ => s _ nofun nofun, ← Behind.ahead_val D l0 l2]
  exact Ex.val_congr _ _ fun n m => by simp [Behind.ahead, List.range_succ, Ex.total, Ex.names] at m; obtain rfl | rfl := m <;> exact s _ nofun nofun
theorem Does.repeated (S : Seated E Q L) {K} (P : Paired E K) {token closing} : Does (repeated.V Q K.length token closing) fun f l =>
    (M.slots % 2 = 0 ∧ Brings E f) ∧ Clamps l [] ∧
    Tells (fun x => Dated (data E K) x.W ∧ Is x (rowDict E) token (E.token.val x.W) ∧ Is x (rowDict E) closing (E.closing.val x.W)) l []
      (fun x => ∀ z ∈ copies E K, x.Zero z) [] fun _ => True := by
  have c : clientSlots = E.slots / 2 := by simp [clientSlots, Outline.terms, P.prompted, P.slots, Outline.slots]
  have s0 := P.ok.1.2.2.1; have len := P.length; have q := X.facts.1.1; have many := X.facts.2.2.1
  have size : positions = E.rows := by have := X.rowListed.size (E.row, X.rowAxes) (by simp); have := X.rows; simp only [P.rows, positions] at *; omega
  have deep (e) : depth E L e = e E.row := by simp [depth, Batch.start, Batch.first, P.ok.2.2.2.2.2.1.2.1]
  simp only [repeated.V, c, ← P.rows, size]
  refine .require fun h => ?_
  obtain ⟨two, -, lt⟩ := of_decide_eq_true h; replace two : E.slots = 2 * half E := P.slots.trans two
  generalize hh : axis "half_slot" (E.slots / 2) = u; generalize hi : axis "prompt_token" K.length = w
  have us : u.size = half E := hh ▸ rfl; have ws : w.size = K.length := hi ▸ rfl
  have : Name u "half_slot" := hh ▸ inferInstance; have : Name w "prompt_token" := hi ▸ inferInstance
  have : Stands (halfSlot E) [u] 84 := ⟨rfl, by simp [us]; omega⟩; have : Stands (Behind.word K) [w] 85 := ⟨rfl, by simp [ws]; omega⟩
  have V : Dict.Valid ((E.slot, [slot]) :: (Behind.word K, [w]) :: (halfSlot E, [u]) :: seatDict E) := Dict.valid _
  have br : Bare ([w] ++ X.rowAxes) := fun a m => V.bare a (by simp [Dict.axes, seatDict] at m ⊢; tauto)
  have pick {y : Atom.V} {n x D} (p : Shows y ([u] ++ [slot]) fun η => if index [slot] η = (List.range' n u.size).getD (index [u] η) 0 then 1 else 0)
      (a : (E.slot, [slot]) ∈ D) (b : (halfSlot E, [u]) ∈ D) : Is x D y fun e => if n + e (halfSlot E) = e E.slot then 1 else 0 := .shows p fun η e m => by
    simp [m.get a, m.get b, m.range u (by omega), eq_comm]
  have place {y : Atom.V} {n x D} (p : Shows y ([w] ++ X.rowAxes) fun η => if index X.rowAxes η = (List.range' n K.length).getD (index [w] η) 0 then 1 else 0)
      (a : (E.row, X.rowAxes) ∈ D) (b : (Behind.word K, [w]) ∈ D) : Is x D y fun e => if e E.row = n + e (Behind.word K) then 1 else 0 := .shows p fun η e m => by
    simp [m.get a, m.get b, ws ▸ m.range w (by omega)]
  simp only [List.range_eq_range', bind_assoc, LawfulMonad.pure_bind]
  refine .made (makes_mapOf Names.bare (by simp)) fun own ho => .made (makes_mapOf Names.bare (by simp)) fun later hl => ?_
  refine .bind (Proves.committedNumbers (E := E) (Behind.word K) (Dict.valid _)) fun prompt l0 ⟨_, c0, T0⟩ => ?_
  have fig {x : Both} (h : ∃ g, Is x [(Behind.word K, [w])] prompt g ∧ ∀ e, Ok e → 5 * (3 + M.terms.question + e (Behind.word K) + 1) ≤ E.channels →
      g e = (E.figureEx (3 + M.terms.question + e (Behind.word K))).val x.W e) : Is x [(Behind.word K, [w])] prompt fun e => E.number x.W.guard (3 + E.question + e (Behind.word K)) :=
    let ⟨g, G, val⟩ := h; G.congr fun η e m => by
      have := m.ok (Behind.word K); rw [val e m.ok (by simp at this; omega), ← number_eq, Ends.Model.numberEx_val, q]
  have sub : rowDict E ⊆ (E.slot, [slot]) :: (halfSlot E, [u]) :: seatDict E := by simp [rowDict, seatDict]
  have V1 : Dict.Valid ((E.slot, [slot]) :: (halfSlot E, [u]) :: seatDict E) := V.sub (by simp)
  have moved {x a b g} (hb : ∀ x D g, Dict.Clear (D ++ rowDict E) → Is x (D ++ rowDict E) a g →
      Is x (D ++ rowDict E) b fun e => if K.length ≤ depth E L e then g (update e E.row (e E.row - K.length)) else 0) (h : Is x (rowDict E) a g) :
      Is x ((halfSlot E, [u]) :: seatDict E) (Tensor.summed.V (later * a - own * b) [slot]) fun e => g (update e E.slot (half E + e (halfSlot E))) -
        if K.length ≤ e E.row then g (update (update e E.slot (e (halfSlot E))) E.row (e E.row - K.length)) else 0 :=
    (Is.sum E.slot (((pick hl (by simp) (by simp)).mul (h.mono sub)).sub ((pick ho (by simp) (by simp)).mul ((hb x [] g (Dict.clear _) h).mono sub))) V1).congr
      fun η e m => by
        have : e (halfSlot E) < half E := by have := m.ok (halfSlot E); simp at this; omega
        simp [deep, us, sum_sub_distrib, show half E + e (halfSlot E) < E.slots - 1 + 1 by omega, show e (halfSlot E) < E.slots - 1 + 1 by omega]
  refine .bind (Q := fun _ l => l = M.terms.start.toList.map fun s : ℕ => .rule (Tensor.fix.V prompt [w] 0 - s)) ?_ ?_
  · cases h : M.terms.start <;> simp only [Outline.terms, h, Option.toList, List.forIn_cons, List.forIn_nil] <;> peelD <;> exact .pure rfl
  rintro _ _ rfl
  refine .made (makes_mapOf br (by simp [ws])) fun ahead ha => ?_
  simp only [List.forIn_cons, List.forIn_nil]; peelD
  refine .made (S.back _ _) fun b1 h1 => ?_; peelD
  refine .made (S.back _ _) fun b2 h2 => ?_; peelD
  refine .made (makes_mapOf br (by simp [ws])) fun last hz => ?_; peelD
  refine .pure ⟨⟨by have := P.slots; omega, fun z h => ?_⟩, c0.append (c' := []) (by cases M.terms.start <;> rfl), ?_⟩
  · exact (Is.sum (halfSlot E) ((pick ho (by simp [rowDict]) (by simp)).mul ((Is.sum E.slot ((pick hl (by simp) (by simp)).mul (h.mono sub)) V1).mono
      (by simp [rowDict, seatDict]))) (V1.reorder (.swap ..))).congr fun _ _ _ => by simp [second, us, shift, Aff.val, var]
  have V2 : Dict.Valid [(halfSlot E, [u]), (E.card, X.cardAxes), (E.row 42, X.rowAxes)] :=
    ⟨by simp, V1.tail.nodup, V1.tail.bare, by simpa [seatDict] using V1.tail.size⟩
  have V3 : Dict.Valid ([(E.slot, [slot]), (E.row, X.rowAxes)] ++ [(Behind.word K, [w]), (halfSlot E, [u]), (E.card, X.cardAxes)]) :=
    V.reorder (.cons _ (List.perm_append_singleton ..).symm)
  have hs {e} (o : Ok e) : e (halfSlot E) < half E := by have := o (halfSlot E); simp at this; omega
  have near := P.flat
  have rest {H : Known} (k : ∀ x, H x → (Dated (data E K) x.W ∧ Is x (rowDict E) token (E.token.val x.W) ∧
      Is x (rowDict E) closing (E.closing.val x.W)) ∧ _) := Tells.rule (H := H) (tabs := []) (post := fun _ => True) V2
    (.sum E.row (.tie (var E.row) (var (E.row 42)) * second E E.token - lagged E K 42 40 * first E E.token) - Behind.ahead E K) (fun x h =>
      (((moved h1 (k x h).1.2.1).sub (Is.sum (Behind.word K) ((place ha (by simp [seatDict]) (by simp)).mul ((fig (k x h).2).mono (by simp))) V.tail)).pull
        (fun e => update e E.row (e (E.row 42))) fun η e m => ⟨m.range, m.ok.update (m.ok (E.row 42)), by simpa [seatDict] using m.same⟩).congr fun η e m => ?_) <|
    .rule V1.tail (second E E.closing - first E (.sum (E.row 41) (lagged E K 40 41 * E.closing 41)))
      (fun x h => ((moved h2 (k x h).1.2.2).sub (.ofNat (k := 0))).congr fun η e m => ?_) <|
    .rule V3.tail.tail (first E (.sum E.row (Behind.last E K * E.closing))) (fun x h => (Is.sums _ (((pick ho (by simp) (by simp)).mul
      (place hz (by simp) (by simp))).mul ((k x h).1.2.2.mono (by simp [rowDict]))) V3 (A := slot :: X.rowAxes) (by simp [Dict.axes])).congr fun η e m => ?_) (.nil fun _ _ => trivial)
  · have st : E.start = M.terms.start := congrArg (·.start) X.terms
    cases h : M.terms.start with
    | none => exact (T0.append (fun _ _ => trivial) (fun _ => id) (rest fun _ => id)).mono (fun _ => id) .rfl (by simp [copies, st, h]) fun _ => id
    | some s => exact (T0.append (fun _ _ => trivial) (fun _ => id) (.rule (D := []) (Dict.valid _) (E.numberEx (3 + E.question) - .num s)
        (fun x k => ((Is.fix (Behind.word K) (fig k.2) (Dict.valid _) (Nat.zero_le _)).sub .natCast).congr (by simp [Ends.Model.numberEx_val]))
        (rest fun _ => id))).mono (fun _ => id) .rfl (by simp [copies, st, h]) fun _ => id
  · have D : Dated (data E K) x.W := (k x h).1.1; have r := m.ok (E.row 42)
    rw [Ex.val_sub, ahead_val D len.1 (by rw [many]; omega), Ex.val_sum, sum_congr (s₁ := range (E.row.top + 1)) rfl fun i a => by
      have o := m.ok.update (Nat.le_of_lt_succ (mem_range.1 a))
      rw [Ex.val_sub, Ex.val_mul, Ex.val_mul, lagged_val D P.ok near o (by simp) (by simp), (Behind.halves rfl (hs o) two).1, (Behind.halves rfl (hs o) two).2]]
    have : e (E.row 42) - K.length ≤ E.rows - 1 := (Nat.sub_le ..).trans r
    simp [ite_and, this, show e (E.row 42) ≤ E.rows - 1 from r, Nat.sub_add_cancel len.1, update_comm (a := E.slot) (b := E.row)]
  · have D : Dated (data E K) x.W := (k x h).1.1
    rw [Ex.val_sub, (Behind.halves rfl (hs m.ok) two).1, (Behind.halves rfl (hs m.ok) two).2, Ex.val_sum, sum_congr rfl fun i a => by
      rw [Ex.val_mul, lagged_val D P.ok near ((m.ok.update (by have := hs m.ok; simp; omega)).update (Nat.le_of_lt_succ (mem_range.1 a))) (by simp) (by simp)]]
    have : e E.row - K.length ≤ E.rows - 1 := (Nat.sub_le ..).trans (m.ok E.row)
    simp [ite_and, this, Ends.Model.closing, X.facts.1.2, Cell.bits]
  · obtain ⟨_, D, same⟩ := (k x h).1.1
    have l (i) (a : i ≤ E.rows - 1) := D.data _ (.tail _ List.mem_cons_self) [e (Behind.word K), i] (.cons (m.ok _) (.cons a .nil))
    rw [(Behind.halves rfl (hs m.ok) two).1, Ex.val_sum]; simp only [List.map, summed]
    rw [sum_eq_single_of_mem (e (halfSlot E)) (by have := hs m.ok; simp; omega) fun _ _ n => by simp [n.symm]]
    exact sum_congr rfl fun i a => by simp [Behind.last, same ⟨.data, 0, "behind/last"⟩ nofun nofun, l i (Nat.le_of_lt_succ (mem_range.1 a))]
/-- KL.Behind.floats, by the ends. -/
def floating (E : Ends.Model) (n : ℕ) : Behind.Setting := ⟨n, 100, E.excess 100 100 0, fun j => [E.noiseValue j - E.freed j]⟩
/-- If there is a classifier: its sizes fit, its public tensors have their values, and the later slots hold the copies. -/
def Classed (E : Ends.Model) [Fit E] : Prop := ∀ n ∈ M.terms.prompted, Paired E (floating E n)
def Prompted (E : Ends.Model) (x : Both) : Prop := ∀ n ∈ E.prompted, Dated (data E (floating E n)) x.W
def TextsCopied (E : Ends.Model) (x : Both) : Prop := ∀ n ∈ E.prompted, ∀ z ∈ copies E (floating E n), x.Zero z
def FromLater (E : Ends.Model) [Fit E] (o : Option (Tensor.V → Tensor.V)) : Prop :=
  o.isSome = M.terms.prompted.isSome ∧ ∀ f ∈ o, M.slots % 2 = 0 ∧ Brings E f
theorem Proves.behind {β} (S : Seated E Q L) (c : Classed E) {token closing H C names R post} {k : _ → RV β}
    (s : ∀ x, H x → Prompted E x ∧ Is x (rowDict E) token (E.token.val x.W) ∧ Is x (rowDict E) closing (E.closing.val x.W))
    (g : ∀ o, FromLater E o → Proves H (k o) C names R post) :
    Proves H (M.terms.prompted.mapM (repeated.V Q · token closing) >>= k) C names (fun x => TextsCopied E x ∧ R x) post :=
  .bind (B := FromLater E) (P := fun _ _ => True) (names := []) (Does.optionMapM (fun n e => (Does.repeated S (c n e)).mono fun f l h =>
      ⟨⟨by simp [e], by simpa using h.1⟩, h.2.1, h.2.2.mono (fun x u => ⟨(s x u).1 n (X.prompted.trans e), (s x u).2⟩) .rfl
        (by simp [TextsCopied, X.prompted, e]) fun _ => id⟩)
    fun e => ⟨⟨by simp [e], nofun⟩, rfl, (Tells.nil fun _ _ => trivial).mono (fun _ => id) .rfl (by simp [TextsCopied, X.prompted, e]) fun _ => id⟩)
    (fun _ => id) fun o l => Does.mono (g o l) fun _ _ q => ⟨q.1, q.2.1, q.2.2.mono (fun _ => And.left) .rfl (fun _ _ => .rfl) fun _ => id⟩
def excessOf (E : Ends.Model) : Spec.Ex := E.prompted.elim (E.excess 100 100 0) fun n => excess E (floating E n)
def clearedOf (E : Ends.Model) : Spec.Ex := E.prompted.elim 0 fun n => Ends.Model.is (flag E) (E.flags - 1) * cleared E (floating E n)
/-- The findings on the bits v. -/
def flagged (E : Ends.Model) (v : Var) : Spec.Ex :=
  Ends.Model.is v 0 * (E.overRows (fun p => E.closing p * (E.rowCell "safeguard/hits" p).plane 100) - E.figureEx 1) +
    Ends.Model.is v 1 * (E.overRows (fun p => E.closing p * E.beaten p 100) - 1) +
    Ends.Model.is v 2 * (0 - 1) +
    (.sum E.pattern (.tie (var v) ⟨3, [(2, E.pattern)]⟩ * (foundEx E 0 - 1)) + .sum E.pattern (.tie (var v) ⟨4, [(2, E.pattern)]⟩ * (foundEx E 1 - 1))) +
    Ends.Model.is v v.top * (E.overRows (E.branded ·) - 1)
theorem excessOf_val {W e} (c : Classed E) (o : Ok e) (p : 0 < E.patterns) :
    (excessOf E).val W e = (flagged E (Says.flagOf E) - clearedOf E).val W e := by
  unfold excessOf clearedOf Says.flagOf
  cases h : E.prompted with
  | none => exact (excess_val o p).trans (sub_zero _).symm
  | some n =>
    have C := c n (X.prompted.symm.trans h); have flat := C.ok.2.2.2.2.2.1.2.1; have F := X.facts.2.2.2.2; have le : e (flag E) ≤ E.flags := o _
    have pick (G : ℕ → ℤ) : ∑ f ∈ range (E.flags - 1 + 1), ((if e (flag E) = f then 1 else 0) * (1 - if f = E.flags - 1 then 1 else 0) +
        (if e (flag E) = E.flags then 1 else 0) * if f = E.flags - 1 then 1 else 0) * G f =
        if e (flag E) < E.flags - 1 then G (e (flag E)) else if e (flag E) = E.flags then G (E.flags - 1) else 0 := by
      rw [sum_range_succ, sum_congr rfl (g := fun f => if e (flag E) = f then G f else 0) fun f m => by simp [(mem_range.1 m).ne]]
      simp; split_ifs <;> first | omega | simp
    have each (f) (m : f ≤ E.flags - 1) := excess_val (W := W) (o.update (v := E.flag) m) p
    have off (n) (m : E.flags - 1 ≤ n) : (n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2) ∧ ∀ a ≤ 4, ∀ G : ℕ → ℤ,
        ∑ i ∈ range (E.patterns - 1 + 1), (if n = a + 2 * i then G i else 0) = 0 :=
      ⟨by omega, fun a _ _ => sum_eq_zero fun i k => if_neg (by have := mem_range.1 k; omega)⟩
    have aff (a e) : Aff.val e ⟨a, [(2, E.pattern)]⟩ = a + 2 * e E.pattern := by simp [Aff.val]
    simp only [Option.elim, Option.isSome_some, if_true, excess, show (floating E n).excess = E.excess 100 100 0 from rfl, Ex.val_sub, Ex.val_sum]
    rw [sub_left_inj, (sum_congr rfl fun f _ => by simp).trans (pick fun f => (E.excess 100 100 0).val W (update e E.flag f))]
    split_ifs with a b <;> (try rw [each _ (by omega)]) <;>
      simp [flagged, foundEx, Ends.Model.overRows, Ends.Model.back, Ends.Model.byPosition, Ends.Model.closing,
        Ends.Model.ended, flat, C.flat, Ends.Model.figureEx_val, X.facts.1.2, X.facts.2.1.2.2.2, aff,
        off _ le_rfl]
    · simp [a.ne, (a.trans_le (Nat.sub_le ..)).ne]
    · simp [b, off _ (Nat.sub_le ..)]
    · simp [b, off _ (not_lt.1 a)]
end Readable.Direct.Dy
