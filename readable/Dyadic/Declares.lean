-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for dyadic values, and for the steps that declare exact constraints. -/
import Dyadic.Tells
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Finset Function Readable.Bfloat Bfloat
variable [Setting] {x : Both} {D E : Dict} {a b : Tensor.V} {f g : Env → ℚ} {A B : Axes} {v : Var} {n : Nm} {groups : List Axes}
  {ixs : List Spec.Ix} {k : ℕ}
theorem Is.equals {f} (h : Is x D a f) : Equals x D a (f ·) := ⟨h.1, fun η e m => by rw [Tensor.V.rat, h.2 η e m, map_intCast]⟩
theorem rat_sumOn {φ : Place → F} {η} : (sumOn A φ η).rat = sumOn A (fun η => (φ η).rat) η := by
  induction A generalizing η <;> simp [sumOn, *]
namespace Equals
theorem of {φ} (k : Has a x.θ φ) (s : ∀ η e, Match D η e → (φ η).rat = g e) : Equals x D a g :=
  ⟨k.1, fun η e m => (congrArg _ (k.2 η m.range)).trans (s η e m)⟩
theorem has (h : Equals x D a f) : Has a x.θ (a.val x.θ) := .self h.1
theorem of_has (h : Equals x D a f) (q : ∀ θ φ, Has a θ φ → Has b θ φ) : Equals x D b f := of (q _ _ h.has) h.2
theorem is {f : Env → ℤ} (h : Equals x D a (f ·)) : Is x D a f := ⟨h.1, fun η e m => Dya.rat_inj (by rw [map_intCast]; exact h.2 η e m)⟩
theorem congr (h : Equals x D a f) (s : ∀ η e, Match D η e → f e = g e) : Equals x D a g := ⟨h.1, fun η e m => s η e m ▸ h.2 η e m⟩
theorem mono (h : Equals x D a f) (s : D ⊆ E) : Equals x E a f := ⟨h.1, fun η e m => h.2 η e (m.mono s)⟩
theorem pull (h : Equals x D a f) (φ : Env → Env) (s : ∀ η e, Match E η e → Match D η (φ e)) : Equals x E a fun e => f (φ e) :=
  ⟨h.1, fun η e m => h.2 η _ (s η e m)⟩
theorem add (h : Equals x D a f) (h' : Equals x D b g) : Equals x D (a + b) fun e => f e + g e :=
  of (h.has.add h'.has) fun η e m => (map_add ..).trans (congrArg₂ _ (h.2 η e m) (h'.2 η e m))
theorem mul (h : Equals x D a f) (h' : Equals x D b g) : Equals x D (a * b) fun e => f e * g e :=
  of (h.has.mul h'.has) fun η e m => (map_mul ..).trans (congrArg₂ _ (h.2 η e m) (h'.2 η e m))
theorem sub (h : Equals x D a f) (h' : Equals x D b g) : Equals x D (a - b) fun e => f e - g e :=
  of (h.has.sub h'.has) fun η e m => (map_sub ..).trans (congrArg₂ _ (h.2 η e m) (h'.2 η e m))
theorem ofNat : Equals x D (OfNat.ofNat k) fun _ => k := Is.ofNat.equals
theorem two {z : ℤ} : Equals x D (two.V z) fun _ => 2 ^ z := of (.number (by simp)) fun _ _ _ => Dya.rat_cast (by simp)
theorem _root_.Readable.Direct.Dy.Equals.sum (v : Var) (h : Equals x ((v, A) :: D) a f) (V : Dict.Valid ((v, A) :: D)) :
    Equals x D (Tensor.summed.V a A) fun e => ∑ i ∈ range (v.top + 1), f (update e v i) := of (h.has.summed V.head V.proper.2.1) fun η e m => by
  rw [rat_sumOn, ← V.size _ (.head _)]; exact sumOn_index V.head m.range fun ξ r u => h.2 _ _ (m.cons V r u)
theorem sums (E : Dict) {z : Spec.Dy} (h : Equals x (E ++ D) a (z.val x.W)) (V : Dict.Valid (E ++ D)) (p : A.Perm E.axes) :
    Equals x D (Tensor.summed.V a A) ((z.sums (E.map (·.1))).val x.W) := by
  have U := V.sub (List.sublist_append_left ..)
  have v (l : List Var) e : (z.sums l).val x.W e = Spec.summed l (z.ex.val x.W) e / 2 ^ z.point := by
    induction l generalizing e <;> simp [Spec.summed, sum_div, *]; rfl
  refine of (h.has.summed (p.nodup_iff.2 U.nodup) fun a m => U.bare a (p.subset m)) fun η e m => ?_
  rw [v, rat_sumOn, sumOn_perm p, ← m.sumOn (f := fun η => 2 ^ z.point * a.rat x.θ η) V fun η e m => by simp only [h.2 η e m, Dy.val]; field_simp,
    eq_div_iff (by positivity), mul_comm]
  generalize E.axes = A; clear * -; induction A generalizing η <;> simp [sumOn, mul_sum, *]; rfl
theorem fix (v : Var) (h : Equals x ((v, A) :: D) a f) (V : Dict.Valid ((v, A) :: D)) (le : k ≤ v.top) :
    Equals x D (Tensor.fix.V a A k) fun e => f (update e v k) := by
  refine of (h.has.fix V.proper) fun η e m => ?_
  rw [rat_sumOn, sumOn_index (g := fun i => if i = k then f (update e v i) else 0) V.head m.range fun ξ r u => by
    rw [← h.2 _ _ (m.cons V r u)]; split <;> simp [Tensor.V.rat]]
  simp [V.size (v, A) List.mem_cons_self, Nat.lt_succ_of_le le]
theorem rename (h : Equals x D a f) (p : Bare A) (q : Bare B) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size)
    (m : ∀ y ∈ D, (y.1, y.2.map (newName A B)) ∈ E) : Equals x E (Tensor.rename.V a A B) f := of (h.has.rename p q s) fun η e u => h.2 _ e
  ⟨fun w z => size_newName s w ▸ u.range _ (size_newName s w ▸ z), u.ok,
    fun y z => have i := index_map (η := η) (A := y.2) _ fun w _ => size_newName s w; i.1 ▸ i.2 ▸ u.same _ (m y z)⟩
theorem shows {y : Atom.V} {φ} (h : Shows y A φ) (s : ∀ η e, Match D η e → (φ η).rat = g e) : Equals x D y g := of (h.2 _) s
end Equals
/-- The tensor is in order and is that long one. -/
def Titled (x : Both) (n : Nm) (g : List Axes) (point : ℕ) (a : Tensor.V) : Prop := a.Good ∧ Long x n g point a.rat
theorem Titled.equals (h : Titled x n groups k a) (s : Spells D ixs groups) : Equals x D a ((Spec.Dy.leaf n ixs k).val x.W) :=
  ⟨h.1, fun η e m => by simp only [h.2 η m.range, Dy.val_leaf, s η e m]⟩
macro "equals" : tactic => `(tactic| repeat' first
  | with_reducible (show Equals _ _ _ _; assumption) | with_reducible apply Equals.add | with_reducible apply Equals.sub
  | with_reducible apply Equals.mul | with_reducible exact Equals.ofNat | with_reducible exact Equals.two
  | ((with_reducible (apply Equals.mono; assumption)); simp; done))
macro "equals_at " η:ident e:ident m:ident : tactic => `(tactic| (apply Equals.congr; (· equals); intro $η $e $m))
def Both.Sized (x : Both) (q : Spec.Dy × ℕ) : Prop := ∀ e, Ok e → |q.1.val x.W e| ≤ q.2
theorem Both.exact_iff (x : Both) {R : Spec.Both} (h : R.exact.limbs = []) :
    R.Hold x.W ↔ R.plain.Hold x.W ∧ (∀ z ∈ R.exact.zero, x.Nil z) ∧ ∀ q ∈ R.exact.sized, x.Sized q :=
  ⟨fun h => ⟨fun e o => (h e o).1, fun z m e o => (h e o).2.1 z m, fun z m e o => (h e o).2.2 z m⟩,
    fun g e o => ⟨g.1 e o, fun z m => g.2.1 z m e o, fun z m => g.2.2 z m e o, by simp [h]⟩⟩
theorem both_all {l : List Spec.Both} {W} : (Spec.Both.all l).Hold W ↔ ∀ R ∈ l, R.Hold W := ⟨fun h _ => h.of_all, fun h e o =>
  ⟨hold_all.2 (List.forall_mem_map.2 fun R m e o => (h R m e o).1) e o, List.forall_mem_flatMap.2 (List.forall_mem_map.2 fun R m => (h R m e o).2.1),
    List.forall_mem_flatMap.2 (List.forall_mem_map.2 fun R m => (h R m e o).2.2), List.forall_mem_flatMap.2 (List.forall_mem_map.2 fun R m => (h R m e o).2.3)⟩⟩
theorem exactly_iff {l} : (Bf16.exactly l).Hold x.W ↔ ∀ z ∈ l, x.Nil z := (x.exact_iff rfl).trans
  ⟨(·.2.1), fun h => ⟨fun _ _ => ⟨nofun, nofun, nofun⟩, h, nofun⟩⟩

variable [Booked] {α β : Type} {H K R R' : Known} {l : Log} {names names' : List Nm} {tabs : List Tab}
theorem Tells.exact {post} (V : D.Valid) (z : Spec.Dy) (s : ∀ x, H x → Equals x D a (z.val x.W)) (h : Tells H l names R tabs post) :
    Tells H (.exact a :: l) names (fun x => x.Nil z ∧ R x) tabs post := .cons trivial (fun x k => (s x k).1)
  (fun x k _ => (and_iff_right trivial).trans (V.forall_iff fun η e m => (map_eq_zero_iff _ Dya.rat_inj).symm.trans ((s x k).2 η e m).congr_left)) (fun _ k _ _ => k) h
/-- Values get a name. -/
theorem Tells.long {post φ} (V : D.Valid) (p : Spells D ixs groups) (laid : Covers groups A) (z : Spec.Dy)
    (s : ∀ x, H x → ∀ η e, Match D η e → φ x.θ η = z.val x.W e) (grid : ∀ x, H x → ∀ e, Ok e → Bf16.Grid k (z.val x.W e))
    (h : Tells (fun x => H x ∧ Long x n groups k φ) l names R tabs post) (kind : n.kind = .long := by rfl) :
    Tells H (.long φ n groups k A :: l) (n :: names) (fun x => x.Nil (.leaf n ixs k - z) ∧ R x) tabs post := .cons (v := .long ..) ⟨laid, kind⟩ (fun _ _ => trivial)
  (fun x u _ => (and_iff_left fun _ _ => trivial).trans (V.forall_iff fun η e m => by rw [s x u η e m, Dy.val_sub, Dy.val_leaf, p η e m, sub_eq_zero, eq_comm]))
  (fun _ a _ b => ⟨a, b⟩) h fun x u η r => let ⟨e, m⟩ := V.env r; s x u η e m ▸ grid x u e m.ok
theorem grid_of_point {z : Spec.Dy} (h : z.point ≤ k) (W e) : Bf16.Grid k (z.val W e) := Bf16.Grid.mono ⟨_, rfl⟩ h
def Event.Inside : Event → Prop | .hashed .. | .taken .. | .spent _ | .batched .. => False | _ => True
omit [Booked] in
theorem Alters.append {s u w l'} (h : Alters s l u) (g : Alters u l' w) : Alters s (l ++ l') w := by
  induction h with
  | cons a _ ih => exact .cons a (ih g)
  | nil a => cases g <;> [refine .nil ?_; refine .cons ?_ ‹_›] <;> simp_all [Event.Alters]
omit [Booked] in
theorem Alters.same {s} (h : ∀ v ∈ l, v.Alters s s) : Alters s l s := by
  induction l with
  | nil => exact .nil ⟨rfl, rfl, rfl, rfl⟩
  | cons v l ih => exact .cons (h v (.head _)) (ih fun v m => h v (.tail _ m))
omit [Booked] in
theorem Clamps.inside {c} (h : Clamps l c) : ∀ v ∈ l, v.Inside ∧ ∀ s, v.Alters s s := by
  induction l generalizing c with
  | nil => nofun
  | cons v l ih => cases v <;> first | exact h.elim | exact List.forall_mem_cons.2 ⟨⟨trivial, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩,
      by first | exact ih h | exact ih h.choose_spec.choose_spec.2.1⟩
namespace Declares
variable {m : XV α} {Q Q' : α → Log → Prop}
theorem pure {y} (h : Q y []) : Declares (pure y) Q := fun _ _ _ c _ => .pure ⟨[], ⟨.nil le_rfl, .same nofun, c⟩, h⟩
theorem bind {k : α → XV β} {R} (h : Declares m Q) (g : ∀ y l, Q y l → Declares (k y) fun z l' => R z (l ++ l')) : Declares (m >>= k) R := fun s r n c p =>
  (h s r n c p).bind fun y n' _ ⟨l, a, q⟩ => (g _ l q y.1.2 y.2 n' a.2.2 fun w z => p w (a.1.weights z)).mono
    fun _ _ _ ⟨_, b, p⟩ => ⟨_, ⟨a.1.append b.1, a.2.1.append b.2.1, b.2.2⟩, p⟩
theorem mono (h : Declares m Q) (g : ∀ y l, Q y l → Q' y l) : Declares m Q' := fun s r n c p => (h s r n c p).mono fun _ _ _ ⟨l, a, q⟩ => ⟨l, a, g _ l q⟩
theorem lift {m : RV α} (h : Does m fun y l => Q y l ∧ ∀ v ∈ l, ∀ s, v.Alters s s) : Declares (StateT.lift m) Q := fun s r n c p =>
  (h r n p).bind fun _ _ _ ⟨l, a, q⟩ => .pure ⟨l, ⟨a, .same (q.2 · · s), c⟩, q.1⟩
theorem fail : Declares (StateT.lift (StateT.lift V.fail)) Q := fun _ _ _ _ _ => .fail
/-- An event that no step of the text makes. -/
theorem note (v : Event) (p : ∀ r n s, v.Step r n r n ∧ v.Alters s s) (h : Declares m fun y l => Q y (v :: l)) : Declares m Q := fun s r n c u =>
  (h s r n c u).mono fun _ _ _ ⟨l, a, q⟩ => ⟨v :: l, ⟨.cons le_rfl (p r n s).1 a.1, .cons (p r n s).2 a.2.1, a.2.2⟩, q⟩
theorem exact : Declares (exact.V a) fun _ l => l = [.exact a] := fun s _ _ c _ =>
  .pure ⟨[.exact a], ⟨.cons le_rfl ⟨trivial, rfl⟩ (.nil le_rfl), .cons (u := { s with exact := s.exact.push a }) ⟨Array.toList_push, rfl, rfl, rfl⟩ (.same nofun), c⟩, rfl⟩
theorem closeAfter {y} : Declares (closeAfter.V k y) fun _ l => l = [] := fun _ _ _ c _ => .pure ⟨_, ⟨.nil le_rfl, .nil ⟨rfl, rfl, rfl, rfl⟩, c⟩, rfl⟩
theorem placed {first values} (b : Bare A) (d : ∀ c ∈ values, Dyad c) : Declares (placed.V A first values) fun y l => l = [] ∧ y.axes = A ∧
    ∀ θ, Has y θ fun η => (if first ≤ index A η then values.getD (index A η - first) 0 else 0 : ℚ) := fun s r n c _ => by
  have fin {y : Atom.V} (h : Shows y A fun η => ((List.replicate first 0 ++ values).rightpad (Readable.volume A) 0).getD (index A η) 0) θ :
      Has y θ fun η => (if first ≤ index A η then values.getD (index A η - first) 0 else 0 : ℚ) := (h.2 θ).congr fun η _ => congrArg _ <| by
    simp only [List.rightpad, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate, List.length_append, List.length_replicate]
    split_ifs <;> first | rfl | omega | simp [List.getElem?_eq_none (show values.length ≤ index A η - first by omega)]
  unfold placed.V; show Gives (((List.lookup _ s.numbers).elim _ _ : XV _) s r) _ _
  cases e : List.lookup _ s.numbers with
  | some y =>
    obtain ⟨_, _, u, -⟩ := List.lookup_eq_some_iff.1 e; have := (c _ (u ▸ List.mem_append_right _ (.head _))).1
    exact .pure ⟨[], ⟨.nil le_rfl, .same nofun, c⟩, rfl, this.1, fin this⟩
  | none => exact (makes_exactNumbers' b n).bind fun y _ le h => .pure ⟨[], ⟨.nil le, .nil ⟨rfl, rfl, rfl, rfl⟩,
      List.forall_mem_cons.2 ⟨⟨h.1, h.2.2⟩, c⟩⟩, rfl, h.1.1, fin h.1⟩
theorem forIn {k : α → β → XV (ForInStep β)} {l : List α} {y} (I : List α → β → Log → Prop) (start : I [] y [])
    (h : ∀ done z rest s log, l = done ++ z :: rest → I done s log →
      Declares (k z s) fun r log' => ∃ s', r = .yield s' ∧ I (done ++ [z]) s' (log ++ log')) : Declares (forIn l y k) (I l) := by
  suffices ∀ rest done s log, l = done ++ rest → I done s log → Declares (ForIn.forIn rest s k) fun r log' => I l r (log ++ log') from
    this l [] y [] rfl start
  intro rest; induction rest with
  | nil => exact fun done s log e i => pure (by simpa [e] using i)
  | cons z rest ih =>
    intro done s log e i; rw [List.forIn_cons]
    exact (h _ _ _ _ _ e i).bind fun _ _ ⟨s', e', p⟩ => e' ▸ (ih _ _ _ (by simp [e]) p).mono fun _ _ => by simp
theorem mapM {k : α → XV β} {l : List α} {S : α → β → Prop} (h : ∀ y ∈ l, Declares (k y) fun z l => l = [] ∧ S y z) :
    Declares (l.mapM k) fun zs log => log = [] ∧ List.Forall₂ S l zs := by
  induction l with
  | nil => exact pure ⟨rfl, .nil⟩
  | cons y l ih =>
    rw [List.mapM_cons]; exact (h y (.head _)).bind fun _ _ p => (ih fun y m => h y (.tail _ m)).bind fun _ _ q => pure ⟨by simp [p, q], .cons p.2 q.2⟩
end Declares
/-- m declares tables and constraints that say R, and plans no stage. -/
def Yields (H : Known) (m : XV α) (C : α → Prop) (names : List Nm) (R : Known) (post : α → Known) : Prop :=
  Declares m fun y l => C y ∧ (∀ v ∈ l, v.Inside) ∧ Tells H l names R [] (post y)
namespace Yields
variable {m : XV α} {j : α → XV β} {u : XV β} {C : β → Prop} {post : β → Known}
theorem pure {y} (c : C y) (h : ∀ x, H x → post y x) : Yields H (pure y) C [] (fun _ => True) post := Declares.pure ⟨c, nofun, .nil h⟩
theorem fail : Yields H (StateT.lift (StateT.lift V.fail)) C names R post := Declares.fail
theorem mono (h : Yields H u C names R post) (p : names.Perm names') (r : ∀ x, H x → (R x ↔ R' x)) : Yields H u C names' R' post :=
  Declares.mono h fun _ _ q => ⟨q.1, q.2.1, q.2.2.mono (fun _ => id) p r fun _ => id⟩
theorem know (P : Known) (s : ∀ x, H x → P x) (h : Yields (fun x => H x ∧ P x) u C names R post) : Yields H u C names R post :=
  Declares.mono h fun _ _ q => ⟨q.1, q.2.1, q.2.2.know P s⟩
theorem bind {B P} (h : Yields K m B names R P) (s : ∀ x, H x → K x)
    (g : ∀ y, B y → Yields (fun x => H x ∧ P y x) (j y) C names' R' post) :
    Yields H (m >>= j) C (names ++ names') (fun x => R x ∧ R' x) post :=
  Declares.bind h fun y _ p => Declares.mono (g y p.1) fun _ _ q =>
    ⟨q.1, List.forall_mem_append.2 ⟨p.2.1, q.2.1⟩, p.2.2.append s (fun _ => id) q.2.2⟩
theorem assoc {γ} {i : γ → XV α} {m : XV γ} (h : Yields H (m >>= fun y => i y >>= j) C names R post) :
    Yields H ((m >>= i) >>= j) C names R post := h
theorem last (h : Yields H (u >>= Pure.pure) C names R post) : Yields H u C names R post := h
/-- A step without events. -/
theorem quiet {P : α → Prop} (h : Declares m fun y l => l = [] ∧ P y) (g : ∀ y, P y → Yields H (j y) C names R post) :
    Yields H (m >>= j) C names R post := Declares.bind h fun y _ ⟨e, p⟩ => e ▸ g y p
theorem made {m : V α} {P} (h : Makes m P) (g : ∀ y, P y → Yields H (j y) C names R post) :
    Yields H (StateT.lift (StateT.lift m) >>= j) C names R post := quiet (.lift ((Does.lift h).mono fun _ _ q => ⟨q, by simp [q.1]⟩)) g
/-- A page of the ends (Proves). -/
theorem lift {m : RV β} (h : Does m fun y l => C y ∧ Clamps l [] ∧ Tells H l names R [] (post y)) :
    Yields H (StateT.lift m) C names R post := Declares.lift (h.mono fun _ _ q =>
  ⟨⟨q.1, (q.2.1.inside · · |>.1), q.2.2⟩, (q.2.1.inside · · |>.2)⟩)
theorem closeAfter {y} {j : Unit → XV β} (g : Yields H (j ()) C names R post) : Yields H (closeAfter.V k y >>= j) C names R post :=
  quiet (P := fun _ => True) (Declares.closeAfter.mono fun _ _ q => ⟨q, trivial⟩) fun _ _ => g
theorem exact {j : Unit → XV β} (V : D.Valid) (z : Spec.Dy) (s : ∀ x, H x → Equals x D a (z.val x.W)) (g : Yields H (j ()) C names R post) :
    Yields H (exact.V a >>= j) C names (fun x => x.Nil z ∧ R x) post :=
  Declares.bind .exact fun _ _ e => e ▸ Declares.mono g fun _ _ q => ⟨q.1, List.forall_mem_cons.2 ⟨trivial, q.2.1⟩, q.2.2.exact V z s⟩
theorem exacts {as zs} (V : D.Valid) (s : List.Forall₂ (fun a (z : Spec.Dy) => ∀ x, H x → Equals x D a (z.val x.W)) as zs) :
    Yields H (as.forM exact.V) (fun _ => True) [] (fun x => (Bf16.exactly zs).Hold x.W) fun _ _ => True := by
  induction s with
  | nil => exact (pure trivial fun _ _ => trivial).mono .rfl (by simp [exactly_iff])
  | cons p _ ih => exact (exact V _ p ih).mono .rfl (by simp [exactly_iff])
/-- The tensor gets a name. -/
theorem title (V : D.Valid) (p : Spells D ixs groups) (laid : Covers groups A) (P : Proper A) (sub : a.axes ⊆ A) (z : Spec.Dy)
    (s : ∀ x, H x → Equals x D a (z.val x.W)) (grid : ∀ x, H x → ∀ e, Ok e → Bf16.Grid k (z.val x.W e))
    (h : Yields (fun x => H x ∧ Titled x n groups k a) u C names R post) (kind : n.kind = .long := by rfl) :
    Yields H u C (n :: names) (fun x => x.Nil (.leaf n ixs k - z) ∧ R x) post := Declares.note (.long a.rat n groups k A)
  (fun _ _ _ => ⟨⟨⟨P, fun _ _ _ e => congrArg Dya.rat (val_congr fun v m => e v (sub m))⟩, rfl⟩, rfl, rfl, rfl, rfl⟩) <| Declares.mono h fun _ _ q =>
    ⟨q.1, List.forall_mem_cons.2 ⟨trivial, q.2.1⟩, .long V p laid z (s · · |>.2) grid (q.2.2.mono (fun x m => ⟨m.1, (s x m.1).1, m.2⟩) .rfl (by simp) fun _ => id) kind⟩
theorem stored {name} {j : Atom.V → XV β} (p : Bare A) (g : ∀ y : Atom.V, y.axes = A → Proper A → (∀ θ f, Has a θ f → Has y θ f) →
    Yields H (j y) C names R post) : Yields H (StateT.lift (StateT.lift (stored.V name a A)) >>= j) C names R post :=
  made (fun _ => (gives_stored p).mono fun _ _ _ q => And.intro q.1 q.2.2) fun y q => g y q.1.1 q.1.2 q.2
theorem sums {name kept} {j : Tensor.V → XV β} (p : Bare A) (g : ∀ y : Atom.V, y.axes = A → Proper A → (∀ θ f, Has a θ f → Has y θ f) →
    Yields H (j y) C names R post) : Yields H (sums.V name a A kept >>= j) C names R post := quiet
  (P := fun z => ∃ y : Atom.V, z = y ∧ (y.axes = A ∧ Proper A) ∧ ∀ θ f, Has a θ f → Has y θ f)
  (fun _ _ _ c _ => (gives_stored p).bind fun y _ le q => .pure ⟨[], ⟨.nil le, .nil ⟨rfl, rfl, rfl, rfl⟩, c⟩, rfl, y, rfl, And.intro q.1 q.2.2⟩)
  fun _ ⟨y, e, q⟩ => e ▸ g y q.1.1 q.1.2 q.2
theorem weight {name} {j : Atom.V → XV β} (b : Booked.float name n groups) (g : ∀ w : Atom.V, (w : Tensor.V).Good → w.axes = groups.flatten →
    Yields (fun x => H x ∧ Titled x n groups 133 w) (j w) C names R post) : Yields H (StateT.lift (weight.V name) >>= j) C names R post := Declares.bind
  (.lift (Does.weight.mono fun _ _ q => ⟨q, by simp [q.1, Event.Alters]⟩)) fun w _ ⟨e, u, G, a⟩ => e ▸ Declares.mono (g w G (a _ _ (.inr b))) fun _ _ q =>
    ⟨q.1, List.forall_mem_cons.2 ⟨trivial, q.2.1⟩, (Tells.cons (v := .weight w) (R := fun _ => True) trivial (fun _ _ => trivial)
      (fun _ _ _ => iff_true_intro ⟨trivial, fun _ _ => trivial⟩) (fun _ k z _ => ⟨k, G, z.2 _ _ (u ▸ b)⟩) q.2.2).mono (fun _ => id) .rfl (by simp) fun _ => id⟩
end Yields
end Readable.Direct.Dy
