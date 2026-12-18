-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules that hold for soundness and for completeness alike: what is owed to the running claim, step by step. -/
import Prover.Open
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.IndexEnd
open KL Finset Direct
variable [Setting] {α β ι : Type}
abbrev SourceV := List ℕ × List (ℕ × (ℕ → F))
def vector (y : ℕ × (ℕ → F)) : ArrV := ArrV.held ⟨[y.1], onFirst fun i => onNone (y.2 i)⟩
/-- The operands follow from the source. -/
def Sourced (q : Summand.V × List Values) (y : SourceV) : Prop := q.1.byCard ∧
  List.Forall₂ (fun a b => ∀ l, InBox l (q.1.dims.map (·.size)) → a l = b l) q.2 (openOperands y.1 (y.2.map vector))
def Moved (l : List Summand.V) (o : Outcome.V) : Prop := o.point.length = (l.map Summand.rounds.V).foldl max 1 ∧
  List.Forall₂ (fun s => Left o.point (Summand.placed.V s o.point.length)) l o.left
/-- Owes x m Q: with x owed, m ends in a result and a debt that meet Q. T n is a tensor of k on (card, row, column). -/
structure Books (known : SecretV → Prop) (k : Kept.V) (T : ℕ → Values) where
  Owes {β : Type} : (Meanings → F) → OV β → (β → (Meanings → F) → Prop) → Prop
  pure {β x b} {Q : β → _ → Prop} : Q b x → Owes x (pure b) Q
  bind {α β x} {m : OV α} {f : α → OV β} {P Q} : Owes x m P → (∀ a y, P a y → Owes y (f a) Q) → Owes x (m >>= f) Q
  fail {β x} {Q : β → _ → Prop} : Owes x (lift V.fail) Q
  close (x) : Owes x (Kept.close.V k) fun _ y => y = x
  shown (x : Meanings → F) (e) : Owes (x · + e) (lift (V.addKnown e)) fun _ y => y = x
  claim (x : Meanings → F) {s} (w) : known s → Lin w → Owes (fun μ => x μ + w (s.at μ)) (lift (V.claim s w 1)) fun _ y => y = x
  rows (x : Meanings → F) (n rows lines periods len a b) : (∀ t ∈ k.tensors[n]?, t.rows = rows) → lines = rows * periods → 0 < lines → 0 < len →
    Owes (x · + ∑ card ∈ range Setting.parameters.cards, ∑ row ∈ range rows, ∑ h ∈ range periods, ∑ i ∈ range len,
      a [card, periods * row + h] * b [i] * T n [card, row, len * h + i])
      (Kept.claim.V k n ⟨[Setting.parameters.cards, lines], a⟩ ⟨[len], b⟩ none) fun _ y => y = x
  move (x : Meanings → F) (bare : Bool) (l : List Summand.V) (xs ops) : (∀ s ∈ xs, known s) → (bare → xs = []) →
    (∀ v, List.Forall₂ (Used · ·.length) l (ops v)) →
    Owes (fun μ => x μ + (l.zipWith worth (ops (xs.map (·.boxed μ)))).sum) (lift (V.ghost (Mind.onSecrets xs ops)) >>= fun _ => move.V l none bare 1)
      fun o y => o.point.length = (l.map Summand.rounds.V).foldl max 1 ∧
        List.Forall₂ (fun s => Left o.point (Summand.placed.V s o.point.length)) l o.left ∧
        y = fun μ => x μ + (o.left.zipWith rest (ops (xs.map (·.boxed μ)))).sum
  onIndex (x : Meanings → F) (l : List Summand.V) (ops src) : List.Forall₂ (Used · ·.length) l (ops T) → List.Forall₂ Sourced (l.zip (ops T)) src →
    Owes (x · + (l.zipWith worth (ops T)).sum) (lift (V.ghost (Mind.onIndex k ops)) >>= fun _ => moveOpenly.V l (Pure.pure src))
      fun o y => Moved l o ∧ y = (x · + (o.left.zipWith rest (ops T)).sum)
  openly (x : Meanings → F) (l : List Summand.V) (ops src) : List.Forall₂ (Used · ·.length) l ops → List.Forall₂ Sourced (l.zip ops) src →
    Owes (x · + (l.zipWith worth ops).sum) (lift (V.ghost (Mind.onSecrets [] fun _ => ops)) >>= fun _ => moveOpenly.V l (Pure.pure src))
      fun o y => Moved l o ∧ y = (x · + (o.left.zipWith rest ops).sum)
namespace Books
variable {known k T} (B : Books known k T)
theorem cast {x y} {m : OV α} {Q} (h : B.Owes x m Q) (e : ∀ μ, y μ = x μ) : B.Owes y m Q := funext e ▸ h
/-- m pays d, and returns a. -/
def Pays (d : Meanings → F) (m : OV α) (a : α) : Prop := ∀ x : Meanings → F, B.Owes (fun μ => x μ + d μ) m fun b y => b = a ∧ y = x
variable {B}
theorem Pays.done {a : α} : B.Pays (fun _ => 0) (Pure.pure a) a := fun _ => B.pure ⟨rfl, funext fun _ => add_zero _⟩
theorem Pays.step {d e : Meanings → F} {m : OV Unit} {f : OV α} {a} (h : ∀ x : Meanings → F, B.Owes (fun μ => x μ + d μ) m fun _ y => y = x)
    (g : B.Pays e f a) : B.Pays (fun μ => d μ + e μ) (m >>= fun _ => f) a :=
  fun x => B.bind (B.cast (h fun μ => x μ + e μ) fun _ => by ring) fun _ _ u => u ▸ g x
theorem Pays.cast {d e} {m : OV α} {a} (h : B.Pays d m a) (u : ∀ μ, e μ = d μ) : B.Pays e m a := funext u ▸ h
theorem each {l : List ι} {f : ι → Unit → OV (ForInStep Unit)} (d : ι → Meanings → F) (h : ∀ i ∈ l, B.Pays (d i) (f i ()) (.yield ()))
    (x : Meanings → F) : B.Owes (fun μ => x μ + (l.map (d · μ)).sum) (forIn l () f) fun _ y => y = x := by
  induction l with
  | nil => exact B.pure (funext fun _ => add_zero _)
  | cons i l ih =>
    rw [List.forIn_cons]
    refine B.bind (B.cast (h i (.head _) fun μ => x μ + (l.map (d · μ)).sum) fun _ => by simp; ring) ?_
    rintro _ _ ⟨rfl, rfl⟩; exact ih fun i m => h i (.tail _ m)
/-- A move with one summand for each item, and what follows. -/
theorem moves (x : Meanings → F) {y} {bare : Bool} {l : List ι} {f : ι → Summand.V} {xs} {ops : List Values → ι → List Values} {g : _ → OV β} {Q}
    (a : ∀ s ∈ xs, known s) (b : bare → xs = []) (h : ∀ v, ∀ i ∈ l, Used (f i) (ops v i).length)
    (e : ∀ μ, y μ = x μ + (l.map fun i => worth (f i) (ops (xs.map (·.boxed μ)) i)).sum)
    (next : ∀ (o : Outcome.V) n, o.left.length = l.length → (∀ q ∈ l.zip o.left, Left o.point (Summand.placed.V (f q.1) n) q.2) →
      B.Owes (fun μ => x μ + ((l.zip o.left).map fun q => rest q.2 (ops (xs.map (·.boxed μ)) q.1)).sum) (g o) Q) :
    B.Owes y (lift (V.ghost (Mind.onSecrets xs fun v => l.map (ops v))) >>= fun _ => move.V (l.map f) none bare 1 >>= g) Q := by
  rw [← bind_assoc]
  refine B.bind (B.cast (B.move x bare _ xs (fun v => l.map (ops v)) a b fun v => by simpa [List.forall₂_same] using h v) fun μ => by simp [e]) ?_
  rintro o _ ⟨-, left, rfl⟩
  rw [List.forall₂_map_left_iff] at left
  refine B.cast (next o _ left.length_eq.symm fun q m => List.forall₂_zip left m) fun μ => ?_
  rw [List.zipWith_comm, List.zipWith_map_left, ← List.map_uncurry_zip_eq_zipWith]; rfl
theorem movesOnIndex (x : Meanings → F) {y} {l : List ι} {f : ι → Summand.V} {ops} {on : ι → List Values} {g : _ → OV β} {Q src}
    (is : ops T = l.map on) (source : List.Forall₂ (fun i => Sourced (f i, on i)) l src) (h : ∀ i ∈ l, Used (f i) (on i).length) (e : ∀ μ, y μ = x μ + (l.map fun i => worth (f i) (on i)).sum)
    (next : ∀ (o : Outcome.V) n, o.left.length = l.length → (∀ q ∈ l.zip o.left, Left o.point (Summand.placed.V (f q.1) n) q.2) →
      B.Owes (x · + ((l.zip o.left).map fun q => rest q.2 (on q.1)).sum) (g o) Q) :
    B.Owes y (lift (V.ghost (Mind.onIndex k ops)) >>= fun _ => moveOpenly.V (l.map f) (Pure.pure src) >>= g) Q := by
  rw [← bind_assoc]
  refine B.bind (B.cast (B.onIndex x (l.map f) ops src (by simpa [is, List.forall₂_same] using h) (by simpa [is, List.zip_map'] using source)) fun μ => by simp [e, is]) ?_
  rintro o _ ⟨⟨-, left⟩, rfl⟩
  rw [List.forall₂_map_left_iff] at left
  refine B.cast (next o _ left.length_eq.symm fun q m => List.forall₂_zip left m) fun μ => ?_
  rw [is, List.zipWith_comm, List.zipWith_map_left, ← List.map_uncurry_zip_eq_zipWith]; rfl
end Books

theorem sum_flatMap (l : List ι) (g : ι → List α) (f : α → F) : ((l.flatMap g).map f).sum = (l.map fun i => ((g i).map f).sum).sum := by
  induction l <;> simp [*]
theorem le_foldl {a b} {l : List ℕ} (h : a ≤ b ∨ a ∈ l) : a ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simpa using h
  | cons _ _ ih => exact ih (by grind)
theorem toChunks_cons (a b c : α) (l) : (a :: b :: c :: l).toChunks 3 = [a, b, c] :: l.toChunks 3 := by
  have go (l : List α) : ∀ x y, List.toChunks.go 3 l x y = y.toList ++ List.toChunks.go 3 l x #[] := by
    induction l with
    | nil => simp [List.toChunks.go]
    | cons a l ih => intro x y; simp only [List.toChunks.go]; split; exacts [by rw [ih, ih _ (#[].push _)]; simp, ih ..]
  cases l <;> simp [List.toChunks, List.toChunks.go]
  rw [go]; rfl
theorem chunks {g : ι → List α} : ∀ {l : List ι} {left : List β}, (∀ i ∈ l, (g i).length = 3) → left.length = (l.flatMap g).length →
    (left.toChunks 3).length = l.length ∧ (∀ x ∈ left.toChunks 3, x.length = 3) ∧
      (l.flatMap g).zip left = (l.zip (left.toChunks 3)).flatMap fun q => (g q.1).zip q.2
  | [], [], _, _ => by simp [List.toChunks]
  | i :: l, left, h, e => by
    obtain ⟨a, b, c, u⟩ := List.length_eq_three.1 (h i (.head _))
    rw [List.flatMap_cons, u] at e ⊢
    obtain _ | ⟨x, _ | ⟨y, _ | ⟨z, left⟩⟩⟩ := left <;> try (simp at e; done)
    obtain ⟨p, q, r⟩ := chunks (left := left) (fun i m => h i (.tail _ m)) (by simpa using e)
    rw [toChunks_cons]; simpa [p, r, u] using q

/-! ## After a move -/
variable {point : List CoinV} {s : Summand.V} {r : Reduced.V}
theorem Left.sizes (h : Left point s r) : r.weights.map Arr.size.V = s.dims.map (·.size) := by
  simpa [Function.comp_def] using! congrArg (List.map List.prod) h.shapes
theorem Left.at (h : Left point s r) (a) {d} (e : s.dims[a]? = some d) : r.points[a]! = (point.drop d.first).take (log2 d.size) ∧
    Arr.size.V r.weights[a]! = d.size ∧ ∀ i < d.size, Reduced.eq.V r a i = eqAtV r.points[a]! i := by
  have := congrArg (·[a]?) h.sizes
  simp only [List.getElem?_map, e, Option.map_some, Option.map_eq_some_iff] at this
  obtain ⟨w, u, v⟩ := this
  simpa [h.points, e, Dim.point.V, u, v] using h.weights a d e
theorem Left.same {s' r'} (h : Left point s r) (h' : Left point s' r') (e : s.dims = s'.dims) : atPoint r = atPoint r' := funext fun x => by
  rw [atPoint, atPoint, h.sizes, h'.sizes, ← e]
  refine overAll_congr fun l m => congrArg (List.prod · * x l) (List.ext_getElem (by simp) fun a u _ => ?_)
  have lt : a < s.dims.length := by simpa [m.length_eq] using u
  have := m.get (i := a) (by simpa using u) (by simpa using lt)
  simp only [List.getElem_mapIdx]
  rw [h.weights a _ (List.getElem?_eq_getElem lt) _ (by simpa using this), h'.weights a _ ((congrArg (·[a]?) e).symm.trans (List.getElem?_eq_getElem lt))
    _ (by simpa using this)]
theorem stacked_sizes (l) : (stacked l).map (·.size) = l := List.ext_getElem (by simp [stacked]) (by simp [stacked])
theorem Left.shape {n c shape known m} (h : Left point (Summand.placed.V (unknowns.V n (c :: shape) known) m) r) :
    r.weights.map Arr.size.V = c :: shape ∧ r.coefs.length = n := by
  refine ⟨h.sizes.trans (.trans ?_ (stacked_sizes _)), h.coefs.trans (List.length_replicate ..)⟩
  simp only [Summand.placed.V, unknowns.V, if_true]; cases stacked _ <;> rfl
theorem rest_cons (h : r.coefs ≠ []) (x ops) : rest r (x :: ops) = Reduced.coef.V r 0 * atPoint r x + (r.coefs.tail.zipWith (· * atPoint r ·) ops).sum := by
  unfold rest Reduced.coef.V; cases e : r.coefs; exacts [(h e).elim, rfl]
theorem atPoint_sum : ∀ (coefs : List F) (ops : List Values),
    (coefs.zipWith (· * atPoint r ·) ops).sum = atPoint r fun is => (coefs.zipWith (· * ·) (ops.map (· is))).sum
  | [], _ | _ :: _, [] => by simp [atPoint]
  | c :: coefs, x :: ops => by
    simp only [List.zipWith_cons_cons, List.sum_cons, atPoint_sum coefs ops, List.map_cons]
    simp only [atPoint, mul_add, overAll_add, mul_left_comm _ c, overAll_mul]

end Readable.IndexEnd
