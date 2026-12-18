-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps without clamps and prescribed tables, hashed numbers, and what the safeguards ask of a seating. -/
import Direct.Tells
import Direct.Twins.Safeguard
import Direct.SafeguardMath
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Function
open Finset hiding card
open Ends.Model (cell power)
variable [Setting] [Booked]
/-- m declares hashed tables and constraints that say R. -/
def Proves {α} (H : Known) (m : RV α) (C : α → Prop) (names : List Nm) (R : Known) (post : α → Known) : Prop :=
  Does m fun y l => C y ∧ Clamps l [] ∧ Tells H l names R [] (post y)
namespace Proves
variable {α β : Type} {H K R R' : Known} {m : RV α} {k : α → RV β} {C : β → Prop} {names names' : List Nm} {post : β → Known} {D :
    Dict}
theorem pure {y} (c : C y) (h : ∀ x, H x → post y x) : Proves H (pure y) C [] (fun _ => True) post := Does.pure ⟨c, rfl, .nil h⟩
theorem mono {m : RV β} (h : Proves H m C names R post) (p : names.Perm names') (r : ∀ x, H x → (R x ↔ R' x)) :
    Proves H m C names' R' post :=
  Does.mono h fun _ _ q => ⟨q.1, q.2.1, q.2.2.mono (fun _ => id) p r fun _ => id⟩
theorem know {m : RV β} (P : Known) (s : ∀ x, H x → P x) (h : Proves (fun x => H x ∧ P x) m C names R post) :
    Proves H m C names R post :=
  Does.mono h fun _ _ q => ⟨q.1, q.2.1, q.2.2.know P s⟩
theorem bind {B P} (h : Proves K m B names R P) (s : ∀ x, H x → K x)
    (g : ∀ y, B y → Proves (fun x => H x ∧ P y x) (k y) C names' R' post) : Proves H (m >>= k) C (names ++ names') (fun x => R x ∧
      R' x) post :=
  Does.bind h fun y _ p => Does.mono (g y p.1) fun _ _ q => ⟨q.1, p.2.1.append q.2.1, p.2.2.append s (fun _ => id) q.2.2⟩
theorem made {m : V α} {P} (h : Makes m P) (g : ∀ y, P y → Proves H (k y) C names R post) :
    Proves H (StateT.lift m >>= k) C names R post := Does.made h g
theorem assoc {γ} {j : γ → RV α} {m : RV γ} (h : Proves H (m >>= fun y => j y >>= k) C names R post) :
    Proves H ((m >>= j) >>= k) C names R post := h
theorem rule {a latest} {k : Unit → RV β} (V : D.Valid) (z : Spec.Ex) (s : ∀ x, H x → Is x D a (z.val x.W)) (g :
    Proves H (k ()) C names R post) :
    Proves H (rule.V a (Tensor.sized.V a true) latest >>= k) C names (fun x => x.Zero z ∧ R x) post :=
  Does.one .rule fun _ _ => Does.mono g fun _ _ q => ⟨q.1, q.2.1, q.2.2.rule V z s⟩
theorem weight {name n g} {k : Atom.V → RV β} (b : Booked.has name n g)
    (h : ∀ w : Atom.V, (w : Tensor.V).Good ∧ w.name = name → w.axes = g.flatten → Proves (fun x => H x ∧ Named x n g w) (k w) C names R post) :
    Proves H (weight.V name >>= k) C names R post :=
  Does.one .weight fun w p => Does.mono (h w ⟨p.2.1 n g (p.1 ▸ b), p.1⟩ (p.2.2 n g b)) fun _ _ q => ⟨q.1, q.2.1, q.2.2.weight p.2.1 (p.1 ▸ b)⟩
theorem hashLast {ts} {k : Unit → RV β} (g : Proves H (k ()) C names R post) : Proves H (hashLast.V ts >>= k) C names R post :=
  Does.one .hashLast fun _ _ => Does.mono g fun _ _ q => ⟨q.1, q.2.1, q.2.2.skip ⟨rfl, trivial, trivial, fun _ =>
    ⟨trivial, fun _ _ _ => trivial⟩⟩⟩
end Proves
theorem Both.lay_iff (x : Both) {c n z} : (Ends.Model.lay c n z).Hold x.W ↔ x.Bits (c, n) ∧ x.Zero (c.number 0 n - z) := by
  simp [x.hold_iff, Ends.Model.lay, and_comm]
theorem Is.plane {x D t c k} (h : Sits x D t c) (w : k < t.table.width) : Is x D (t.run k 1) ((c.plane k).val x.W) :=
  (Is.run h w).congr fun _ _ _ => by simp

variable [M : Outline]
/-- Axes that a seating sums over. -/
def scratch := ["lag1", "earlier_span", "earlier_high", "earlier_in_chunk", "earlier_quarter0", "earlier_quarter1", "earlier_request_span", "earlier_pos",
  "listed_span", "other_span", "first1", "last1", "card_before"]
def Dict.Clear (D : Dict) : Prop := D.Valid ∧ ∀ a ∈ D.axes, stem a.name ∉ scratch.map stem
theorem Dict.clear (D : Dict) {vs l} [x : Listed D vs l] (h : vs.Nodup ∧ ((l ++ scratch).map stem).Nodup := by decide +kernel) :
    D.Clear :=
  have n := List.nodup_append.1 (List.map_append ▸ h.2)
  ⟨D.valid ⟨h.1, n.1⟩, fun a m u => n.2.2 _ (x.names.sub.subset (List.mem_map_of_mem m)) _ u rfl⟩
variable (E : Ends.Model) [X : EndsFit E]
/-- What the safeguards ask of a seating under the layout L. -/
structure Seated (Q : Seating.V) (L : Starts) : Prop where
  rows : Readable.volume Q.rows = E.rows
  mark : ∀ {y : Atom.V} {n x}, n = 0 ∨ n = E.shut → Shows y position (fun η => if index position η = n then 1 else 0) →
    Is x (rowDict E) (Q.byPosition y) fun e => if depth E L e = n then 1 else 0
  pastStart : Makes Q.pastStart fun b => ∀ x, Is x (rowDict E) b fun e => if depth E L e = 0 ∧ E.start.isSome then 0 else 1
  back : ∀ a lag, Makes (Q.back a lag) fun b => ∀ x D g, Dict.Clear (D ++ rowDict E) → Is x (D ++ rowDict E) a g →
    Is x (D ++ rowDict E) b fun e => if lag ≤ depth E L e then g (update e E.row (e E.row - lag)) else 0
  total : ∀ a, Makes (Q.total a) fun b => ∀ x D g, Dict.Clear (D ++ rowDict E) → Is x (D ++ rowDict E) a g →
    Is x (D ++ rowDict E) b fun e => ∑ j ∈ range E.rows, if Fellow E L e j then g (update e E.row j) else 0
class Guarded : Prop where
  words : Booked.has "safeguard/words" ⟨.guard, 0, "safeguard/words"⟩ [guardLines, probe :: channels]
  steps : Booked.has "safeguard/steps" ⟨.guard, 0, "safeguard/steps"⟩ [ownedLines, [pattern], [state]]
variable {E} {D : Dict} {ixs : List Spec.Ix} {gs : List Axes} {more : Axes} {a : Tensor.V} {name : String} {bits : ℕ}

theorem Does.lay (n g) {axes fields} (p : Bare axes) (two : 2 ≤ axes.length) : Does (lay.V name axes fields) fun t l =>
    l = .table t n g :: fields.map (fun f => .rule (Grid.field.V t f.1 - f.2.1)) ∧ Fields t (fields.map fun f =>
      (f.1, f.2.2)) true ∧
      Grid.axes.V t = card :: axes.tail := by
  have e : axes.tail.dropLast ++ [axes.getLast!] = axes.tail := by
    obtain _ | ⟨u, _ | ⟨v, l⟩⟩ := axes <;> simp at two
    exact List.dropLast_append_getLast (l := v :: l) (by simp)
  refine .one (.table n g (by
    simp only [List.nil_append, List.append_nil, e]; exact fun a m => p a (List.mem_of_mem_tail m)))
    fun t ⟨f, c, j, al, k, s, l⟩ => ?_
  refine .bind (.forIn (fun done _ log => log = done.map fun f => .rule (Grid.field.V t f.1 - f.2.1)) rfl ?_) fun _ _ h =>
    .pure ⟨by simp [h], f, ?_⟩
  · rintro done z rest s log - rfl; exact .one .rule fun _ _ => .pure ⟨_, rfl, by simp⟩
  · simp [Grid.axes.V, Grid.place.V, c, j, al, k, s, l, e, -List.getLast!_eq_getLast?_getD]
theorem covers_row {A} (n : A.Nodup) (p : A.Perm (tokens ++ more)) (c : Covers gs more) : Covers (rowGroups E ++ gs) A := by
  have q := X.axes; have m := List.nodup_append.1 (p.nodup_iff.1 n)
  refine ⟨?_, fun a => ?_, fun a u s => ?_⟩ <;> simp only [List.flatten_append, List.mem_append, p.mem_iff, q.mem_iff] at *
  · exact List.nodup_append.2 ⟨q.nodup_iff.2 m.1, c.1, fun a u b v => m.2.2 a (q.subset u) b (c.2.1 v)⟩
  · exact Or.imp_right (@c.2.1 a)
  · exact u.imp_right (c.2.2 a · s)
theorem Covers.all {gs : List Axes} (n : gs.flatten.Nodup) : Covers gs gs.flatten := ⟨n, fun _ => id, fun _ m _ => m⟩
theorem spells_row (s : Spells D ixs gs) : Spells (D ++ rowDict E) (.on [E.card] :: .on [E.slot] :: .on [E.row] :: ixs)
    (rowGroups E ++ gs) :=
  .row (List.subset_append_right ..) (s.mono (List.subset_append_left ..))
theorem tokensWith_perm : (tokensWith more).Perm (tokens ++ more) ∧ (tokensWith more).head? = card := by
  simp only [tokensWith, tokens, position, ← List.cons_append, List.dropLast_concat, List.append_assoc]
  exact ⟨List.perm_append_comm.append_left _, rfl⟩
include X in
theorem bare_row {A} (p : A.Perm (tokens ++ more)) (b : Bare more) : Bare A := fun a m =>
  (List.mem_append.1 (p.subset m)).elim (X.named.bare a) (b a)
/-- One number a row, on axes that are those of the tokens and more. -/
theorem Does.layOne (key i) {axes : Axes} {field} (p : axes.Perm (tokens ++ more) ∧ axes.head? = card) (V :
    Dict.Valid (D ++ rowDict E)) (s : Spells D ixs gs)
    (c : Covers gs more) (b : Bare more) : Does (lay.V name axes [(field, a, bits)]) fun t l =>
      (Fields t [(field, bits)] true ∧ .table t (cell key i) (rowGroups E ++ gs) ∈ l) ∧ Clamps l [] ∧ ∀ z : Spec.Ex,
      Tells (fun x => Is x (D ++ rowDict E) a (z.val x.W)) l [cell key i] (fun x =>
        (Ends.Model.lay (E.rowCell key 40 ixs i) bits z).Hold x.W) []
        fun x => Spread x (cell key i) (rowGroups E ++ gs) t ∧ Sits x (D ++ rowDict E) t (E.rowCell key 40 ixs i) := by
  refine (Does.lay (cell key i) (rowGroups E ++ gs) (bare_row (E := E) p.1 b) (by simp [p.1.length_eq, tokens])).mono ?_
  rintro t _ ⟨rfl, f, x⟩; have w : t.table.width = bits := f.width
  rw [List.cons_head?_tail p.2] at x
  refine ⟨⟨f, by simp⟩, rfl, fun z => .mono (.table V (spells_row s) f.good (covers_row f.good.axes.1 (x ▸ p.1) c) w
    (.rule V ((E.rowCell key 40 ixs i).number 0 bits - z) (fun x h => ?_) (.nil fun _ h => h.2)) (by simp [f.hashed])) (fun _ =>
      id) .rfl
    (fun x _ => by simp [x.lay_iff]) fun _ => id⟩
  rw [f.field]; exact ((Is.run h.2.2 (by simp [offset, w])).sub h.1).congr fun _ _ _ => by simp [offset]
variable (key : String) (V : Dict.Valid (D ++ rowDict E)) (s : Spells D ixs gs)
include V s
theorem Does.layNumber (c : Covers gs more) (b : Bare more) :
    Does (layNumber.V name a bits more) fun y l => ∃ t : Grid.V, (y = t.run 0 bits ∧ t.table.width = bits) ∧ Clamps l [] ∧ ∀ z :
      Spec.Ex,
      Tells (fun x => Is x (D ++ rowDict E) a (z.val x.W)) l [cell key] (fun x =>
        (Ends.Model.lay (E.rowCell key 40 ixs) bits z).Hold x.W) []
        fun x => Sits x (D ++ rowDict E) t (E.rowCell key 40 ixs) :=
  (Does.layOne key 0 tokensWith_perm V s c b).bind fun t l ⟨f, k, h⟩ => .pure ⟨t, ⟨f.1.field _, f.1.width⟩, by
    simpa using k, fun z => by
    rw [List.append_nil]; exact ⟨(h z).1, fun x m => ((h z).2 x m).2⟩⟩
theorem Does.isNotNegative (c : Covers gs more) (b : Bare more) :
    Does (isNotNegative.V name a bits more) fun y l => Clamps l [] ∧ ∀ z : Spec.Ex,
      Tells (fun x => Is x (D ++ rowDict E) a (z.val x.W)) l [cell key]
        (fun x => (Ends.Model.lay (E.rowCell key 40 ixs) (bits + 1) (z + power bits)).Hold x.W) []
        fun x => Is x (D ++ rowDict E) y (((E.rowCell key 40 ixs).plane bits).val x.W) := by
  refine (Does.layNumber key V s c b).bind ?_
  rintro _ l ⟨t, ⟨rfl, w⟩, k, h⟩; refine .pure ⟨by simpa using k, fun z => ?_⟩
  have := (h (z + power bits)).mono (K := fun x => Is x _ a (z.val x.W)) (fun x m => m.add Is.ofNat.pow) .rfl (fun _ _ =>
    .rfl) fun _ => id
  rw [List.append_nil]; refine ⟨this.1, fun x m => ?_⟩
  show Is x _ (Tensor.plane.V _ _) _
  rw [plane_run (by omega) (by omega), zero_add]; exact .plane (this.2 x m) (by omega)
theorem Proves.isNotNegative (c : Covers gs more) (b : Bare more) (z : Spec.Ex) :
    Proves (fun x => Is x (D ++ rowDict E) a (z.val x.W)) (isNotNegative.V name a bits more) (fun _ => True) [cell key]
      (fun x => (Ends.Model.lay (E.rowCell key 40 ixs) (bits + 1) (z + power bits)).Hold x.W)
      fun y x => Is x (D ++ rowDict E) y (((E.rowCell key 40 ixs).plane bits).val x.W) :=
  (Does.isNotNegative key V s c b).mono fun _ _ h => ⟨trivial, h.1, h.2 z⟩
theorem Proves.layNumber (c : Covers gs more) (b : Bare more) (z : Spec.Ex) {β H C names R post} {k : Tensor.V → RV β}
    (h : ∀ x, H x → Is x (D ++ rowDict E) a (z.val x.W)) (g : ∀ t : Grid.V, t.table.width = bits →
      Proves (fun x => H x ∧ Sits x (D ++ rowDict E) t (E.rowCell key 40 ixs)) (k (t.run 0 bits)) C names R post) :
    Proves H (layNumber.V name a bits more >>= k) C (cell key :: names)
      (fun x => (Ends.Model.lay (E.rowCell key 40 ixs) bits z).Hold x.W ∧ R x) post :=
  (Does.layNumber key V s c b).bind fun _ _ ⟨t, ⟨e, w⟩, k, p⟩ => e ▸ Does.mono (g t w) fun _ _ q =>
    ⟨q.1, k.append q.2.1, (p z).append h (fun _ => id) q.2.2⟩
theorem Proves.marks {slots} (c : Covers gs (more ++ slots)) (b : Bare (more ++ slots)) :
    Proves (fun _ => True) (marks.V name slots more) (fun _ => True) [cell key] (·.Bits (E.rowCell key 40 ixs, 1))
      fun t x => Is x (D ++ rowDict E) (Grid.field.V t "on") (((E.rowCell key 40 ixs).plane 0).val x.W) := by
  have p : (card :: ([] ++ (slot :: Outline.spanAxes ++ more) ++ [] ++ slots ++ [Model.pos])).Perm (tokens ++
    (more ++ slots)) := by
    simpa [tokens, position] using (List.perm_append_comm (l₁ := more ++ slots) (l₂ := [Model.pos])).append_left Outline.spanAxes
  refine Does.mono (.table (cell key) (rowGroups E ++ gs) (lane := Model.pos) fun a m => bare_row (E :=
    E) p b a (List.mem_cons_of_mem _ m)) ?_
  rintro t _ ⟨rfl, f, u, j, al, k, sl, l⟩
  refine ⟨trivial, rfl, .mono (.table V (spells_row s) f.good (covers_row f.good.axes.1 ?_ c) f.width (.nil fun x h => ?_) (by
    simp [f.hashed]))
    (fun _ => id) .rfl (fun _ _ => and_iff_left trivial) fun _ => id⟩
  · simpa [Grid.axes.V, Grid.place.V, u, j, al, k, sl, l] using p
  · simp only [f.field]; exact .plane h.2.2 (by simp [f.width, offset])
end Readable.Direct
