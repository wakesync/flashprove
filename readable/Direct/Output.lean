-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A private output: the reader's check passes at random coins only if its arrays are the proved tensors. -/
import Direct.Twins.Output
import Direct.BatchDraw
import Direct.Meeting
import Direct.BatchGoal
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Model Finset Function
variable [Setting] [M : Outline] {Q : Seating.V} {x : Output.V} {θ : Tabs F} {w : Vectors} {k : CoinV} {vectors : List (List CoinV)}
  {own : String → Own} {h : Holder} {sealed : Values} {s : State}

omit M in
theorem Makes.mapM {α β} {l : List α} {f : α → V β} {R} (h : ∀ a ∈ l, Makes (f a) (R a)) : Makes (l.mapM f) (List.Forall₂ R l) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih =>
    rw [List.mapM_cons]; exact (h a (by simp)).bind fun _ p => (ih fun b m => h b (by simp [m])).bind fun _ q => .pure (.cons p q)
omit M in
theorem has_added {α} {l : List α} {ts} {f : α → Place → F} (h : List.Forall₂ (fun a t => Has t θ (f a)) l ts) : Has (added.V ts) θ fun η => (l.map (f · η)).sum := by
  suffices ∀ a g, Has a θ g → Has (ts.foldl (· + ·) a) θ fun η => g η + (l.map (f · η)).sum from
    (this _ _ (Has.natCast (n := 0))).congr (by simp)
  induction h with
  | nil => exact fun _ _ p => p.congr (by simp)
  | cons p _ ih => exact fun _ _ q => (ih _ _ (q.add p)).congr (by simp [add_assoc])
omit M in
theorem makes_weights {A : Axes} (b : Bare A) {ks : List CoinV} (e : ks.map CoinV.entry = A.map w) {a g} (h : ∀ θ, Has a θ g) :
    Makes ((A.zip ks).foldlM (fun (y : Tensor.V) q => vectorOn.V [q.1] q.2.entry >>= fun v => pure (y * v)) a)
      fun y => ∀ θ, Has y θ fun η => g η * onAxes w A η := by
  induction A generalizing ks a g with
  | nil => exact .pure fun θ => (h θ).congr (by simp [onAxes])
  | cons c A ih =>
    obtain _ | ⟨k, ks⟩ := ks; · cases e
    obtain ⟨e, e'⟩ := List.cons.inj e; obtain ⟨p, b⟩ := List.forall_mem_cons.1 b
    refine Makes.bind (Q := fun y => ∀ θ, Has y θ fun η => g η * w c (η c)) ((makes_vectorOn (by simpa [Bare] using p)).bind fun v u =>
      .pure fun θ => ((h θ).mul (u.2 θ)).congr (by simp [e])) fun y u => (ih b e' u).mono fun _ u θ => (u θ).congr (by simp [onAxes, mul_assoc])
/-- What is sent, less the masks. -/
def _root_.Readable.Model.Output.V.value (x : Output.V) (Q : Seating.V) (k : ℕ → F) (w : Vectors) (θ : Tabs F) : Place → F :=
  sumOn ((x.groups.headD []).diff (Output.told.V Q x)) fun ζ =>
    (x.parts.zipIdx.map fun p => k p.2 * weighedPart w x.groups[0]! x.groups[1]! (p.1.2.2.val θ) p.1.2.1 ζ).sum
abbrev Drew (x : Output.V) (vectors : List (List CoinV)) (w : Vectors) := vectors.map (List.map CoinV.entry) = x.groups.map (List.map w)
variable (Q x) in
/-- The output is in order. -/
structure Sendable : Prop where
  (parts : ∀ p ∈ x.parts, p.2.2.Good ∧ p.2.1 ≤ x.groups.length) (groups : x.groups.length ≤ 2) (axes : Proper x.groups.flatten)
  (told : Proper (Output.told.V Q x)) (names : Proper Q.names)
  room : Readable.volume Q.names * (x.first + x.slots.size) ≤ requests.V Q
  received : ∀ t s names, InBox names (sizes Q.names) → ∃ c : ℕ → ℕ → F, ∀ told,
    Q.received t s names told = ∑ i ∈ range M.cards, ∑ j ∈ range (Readable.volume Q.apart), c i j * told i j
theorem makes_combined (G : Sendable Q x) (d : Drew x vectors w) :
    Makes (Output.combined.V Q x k vectors) fun t => ∀ θ, Has t θ (x.value Q k w θ) := by
  have sub {A} (m : A ∈ x.groups) := List.sublist_flatten_of_mem m
  have one {G : List Axes} {vs} (b : Bare G.flatten) (d : vs.map (List.map CoinV.entry) = G.map (List.map w)) :
      Makes ((G.zipWith List.zip vs).mapM (List.foldlM (fun (y : Tensor.V) (q : Axis × CoinV) =>
        vectorOn.V [q.1] q.2.entry >>= fun v => pure (y * v)) 1))
        (List.Forall₂ (fun A y => ∀ θ, Has y θ (onAxes w A)) G) := by
    induction G generalizing vs with
    | nil => exact .pure .nil
    | cons A G ih =>
      obtain _ | ⟨ks, vs⟩ := vs; · cases d
      obtain ⟨e, d⟩ := List.cons.inj d; obtain ⟨a, b⟩ := List.forall_mem_append.1 b
      rw [List.zipWith_cons_cons, List.mapM_cons]
      exact (makes_weights a e fun _ => Has.natCast (n := 1)).bind fun _ p => (ih b d).bind fun _ q => .pure (.cons (fun θ => (p θ).congr (by simp)) q)
  refine (one G.axes.2.1 d).bind fun ws p => (Makes.mapM (l := x.parts.zipIdx) (R := fun q t => ∀ θ, Has t θ fun ζ =>
    k q.2 * weighedPart w x.groups[0]! x.groups[1]! (q.1.2.2.val θ) q.1.2.1 ζ) fun q m => (makes_knownOn (A := []) nofun).bind fun y u =>
      .pure fun θ => (u.2 θ).mul ?_).bind fun ts u => .pure fun θ => (has_added (u.imp fun _ _ a => a θ)).summed ?_ ?_
  · obtain ⟨g, le⟩ := G.parts q.1 (List.fst_mem_of_mem_zipIdx m); have a := G.axes; replace g := Has.self (θ := θ) g
    generalize q.1.2.1 = n, x.groups = l at *
    obtain _ | _ | n := n; · exact g
    · obtain _ | ⟨p, _⟩ := p; · cases le
      exact (p θ).mul g
    · obtain _ | ⟨p, _ | ⟨p', _⟩⟩ := p <;> try (simp at le; done)
      exact (p θ).mul (((p' θ).mul g).summed (a.1.sublist (sub (by simp))) fun v m => a.2.1 v ((sub (by simp)).subset m))
  all_goals have : ((x.groups.headD []).diff (Output.told.V Q x)).Sublist x.groups.flatten :=
    (List.diff_sublist ..).trans (by cases x.groups <;> simp)
  exacts [G.axes.1.sublist this, fun v m => G.axes.2.1 v (this.subset m)]
theorem weighedBy_eq {G : List Axes} (n : G.flatten.Nodup) (d : vectors.map (List.map CoinV.entry) = G.map (List.map w)) (o) :
    weighedBy.V (G.zip vectors) o = weighedOwn w G o := by
  induction G generalizing vectors o with
  | nil => rfl
  | cons A G ih =>
    obtain _ | ⟨ks, vectors⟩ := vectors; · cases d
    obtain ⟨e, d⟩ := List.cons.inj d; obtain ⟨a, n, -⟩ := List.nodup_append.1 n
    refine (overAll_sizes (η := 0) a _).trans (congrArg (sumOn A · 0) (funext fun ξ => congrArg₂ _ ?_ (flat_map' ▸ ih n d _)))
    rw [onAxes, ← List.zipWith_map_left (f := CoinV.entry) (g := fun f i => f i), e]; simp
def Holder.arrays (h : Holder) (own : String → Own) : Arrays := fun name => h (own name).number
variable (Q x) in
/-- At the holder's request: its number a less what it receives of f. -/
def short (o : Arrays) (a : F) (f : Place → F) : F := ∑ s ∈ range x.slots.size, overAll (sizes Q.names) fun is =>
  o x.holder [Readable.volume Q.names * (x.first + s) + flat.V Q.names is] * (a - Q.received (x.groups ≠ []) (x.first + s) is fun c i =>
    f (indicesAt [[card], x.slots :: Q.apart] [c, Readable.volume Q.apart * s + i]))
def _root_.Readable.Model.Output.V.mine (x : Output.V) (o : Arrays) (k : ℕ → F) (w : Vectors) : F :=
  (x.parts.zipIdx.map fun p => k p.2 * weighedOwn w (x.groups.take p.1.2.1) (o p.1.1)).sum
/-- **The holder's arrays are the proved tensors**, under all coins. -/
def _root_.Readable.Model.Output.V.Told (x : Output.V) (Q : Seating.V) (θ : Tabs F) (o : Arrays) : Prop :=
  ∀ k w, short Q x o (x.mine o k w) (x.value Q k w θ) = 0
omit [Setting] M in
theorem Affine.list {α n} {l : List α} {f : α → (ℕ → F) → F} (h : ∀ a ∈ l, Affine n (f a)) : Affine n fun v => (l.map (f · v)).sum := by
  induction l with
  | nil => exact .const _
  | cons a l ih => exact (h a (by simp)).add (ih fun b m => h b (by simp [m]))
omit [Setting] M in
theorem Affine.overAll {n ns} {f : List ℕ → (ℕ → F) → F} (h : ∀ l, InBox l ns → Affine n (f l)) : Affine n fun v => overAll ns (f · v) := by
  induction ns generalizing f with
  | nil => exact h [] .nil
  | cons m ns ih => exact .sum fun i p => ih fun l q => h _ (.cons p q)
omit [Setting] M in
theorem placeAt_range {g is} : InRange (indicesAt g is) := by unfold indicesAt; split <;> rename_i h; exacts [h.choose_spec.1, .zero]
variable (G : Sendable Q x) {o o' : Arrays} {a b : F} {f g : Place → F}
include G
theorem placeAt_told {c s i} (hc : c < M.cards) (hs : s < x.slots.size) (hi : i < Readable.volume Q.apart) :
    let η := indicesAt [[card], x.slots :: Q.apart] [c, Readable.volume Q.apart * s + i]
    η card = c ∧ index (x.slots :: Q.apart) η = Readable.volume Q.apart * s + i := by
  have := exists_indices (gs := [[card], x.slots :: Q.apart]) (is := [c, Readable.volume Q.apart * s + i]) (by simpa [Output.told.V] using G.told.1)
    (.cons (hc.trans_eq (mul_one _).symm) (.cons (by rw [volume_cons]; nlinarith) .nil))
  simpa [indicesAt, dif_pos this] using this.choose_spec.2
theorem short_add : short Q x o (a + b) (fun η => f η + g η) = short Q x o a f + short Q x o b g := by
  simp only [short, ← sum_add_distrib, ← overAll_add]
  refine sum_congr rfl fun s _ => overAll_congr fun is box => ?_
  obtain ⟨c, e⟩ := G.received (x.groups ≠ []) (x.first + s) is box
  simp only [e, mul_add, sum_add_distrib]; ring
theorem Affine.short {n} {a : (ℕ → F) → F} {f : (ℕ → F) → Place → F} (p : Affine n a) (q : ∀ η, InRange η → Affine n (f · η)) :
    Affine n fun v => short Q x o (a v) (f v) := .sum fun s _ => .overAll fun is box => by
  obtain ⟨c, e⟩ := G.received (x.groups ≠ []) (x.first + s) is box
  simp only [e, mul_comm (o _ _), mul_comm (c _ _), sub_eq_add_neg, neg_eq_neg_one_mul (Finset.sum ..), mul_comm (-1 : F)]
  exact (p.add ((Affine.sum fun _ _ => .sum fun _ _ => (q _ placeAt_range).mul _).mul _)).mul _
theorem check_eq_short (d : Drew x vectors w) {sent : LeafV} (right : ∀ η, InRange η → sent [η card, index (x.slots :: Q.apart) η] =
    x.value Q k w θ η + f η) (read : String → LeafV) : Output.atHolder.V Q x read (fun s names => a + (x.parts.zipIdx.map fun p =>
      k p.2 * weighedBy.V ((x.groups.zip vectors).take p.1.2.1) (read p.1.1)).sum - Q.received (x.groups ≠ []) (x.first + s) names
        fun c i => sent [c, Readable.volume Q.apart * s + i]) =
      short Q x (read ·) (x.mine (read ·) k w) (x.value Q k w θ) + short Q x (read ·) a f := by
  rw [← short_add G]
  refine sum_congr rfl fun s m => overAll_congr fun is box => congrArg _ (congrArg₂ _ ((add_comm ..).trans (congrArg (· + a) ?_)) ?_)
  · refine congrArg _ (List.map_congr_left fun p _ => congrArg _ ?_)
    rw [List.zip, List.take_zipWith]; exact weighedBy_eq (take_nodup G.axes.1) (by rw [List.map_take, List.map_take, d]) _
  · obtain ⟨c, e⟩ := G.received (x.groups ≠ []) (x.first + s) is box
    simp only [e]; refine sum_congr rfl fun i p => sum_congr rfl fun j q => congrArg _ ?_
    obtain ⟨u, v⟩ := placeAt_told G (mem_range.1 p) (mem_range.1 m) (mem_range.1 q)
    rw [← right _ placeAt_range, u, v]
theorem two_sub : (x.groups[0]! ++ x.groups[1]!).Sublist x.groups.flatten := by
  generalize x.groups = l; obtain _ | ⟨a, _ | ⟨b, _⟩⟩ := l <;> simp [default]
theorem wp_draw [Judge] {all : List Holder} (c : Catches all (requests.V Q * (42 + verdicts))) (m : Holder → F) :
    wp (Output.draw.V Q x) s fun y s' => (∃ u o, s' = s.at u o) ∧ y.1.size = x.parts.length ∧ ∃ w, Drew x y.2 w ∧ ∀ h ∈ all, let o := h.arrays own
      short Q x o (x.mine o y.1 w) (x.value Q y.1 w θ) + m h = 0 → x.Told Q θ o := by
  let gap h k w := short Q x (h.arrays own) (x.mine (h.arrays own) k w) (x.value Q k w θ) + m h
  have lt q (m : q ∈ x.parts.zipIdx) : q.2 < x.parts.length := by simpa using List.snd_lt_add_of_mem_zipIdx m
  unfold Output.draw.V; wp_steps
  refine wp_mono (c _ _ (fun h w k => gap h k w) fun h w => (Affine.short G (.list fun q m => (Affine.entry (lt q m)).mul _)
    fun _ => .sumOn (fun _ _ => .list fun q m => (Affine.entry (lt q m)).mul _) _).add (.const _)) ?_
  rintro k _ ⟨⟨u, o, rfl⟩, size, luck⟩
  wp_use wp_groups c (P := fun h => gap h k) (T := fun h => x.Told Q θ (h.arrays own)) G.axes.1 (fun h w a m => ?_) fun h m z k w => ?_
  · have p := G.axes.2.2 a m
    refine (Affine.short G (.list fun q _ => ?_) fun _ => .sumOn (fun _ r => .list fun q _ => ?_) _).add (.const _) <;> simp only [mul_comm (k _)]
    exacts [(Affine.weighedOwn (take_nodup G.axes.1) p).mul _, (Affine.weighedPart (G.axes.1.sublist (two_sub G)) p r).mul _]
  · have a := luck h m z w 0; have z := short_add G (o := h.arrays own) (a := 0) (b := 0) (f := fun _ => 0) (g := fun _ => 0)
    have e : x.value Q 0 w θ = fun _ => 0 := funext fun _ => by simp [Output.V.value, sumOn_zero]
    simp only [gap, e, Output.V.mine, Pi.zero_apply, zero_mul, List.map_const', List.sum_replicate, smul_zero, add_zero] at a z
    linear_combination luck h m ‹_› w k - a - z
  · rintro ks _ ⟨⟨u, o, rfl⟩, w, d, caught⟩
    refine wp_pure ⟨⟨u, o, rfl⟩, size, w, d, fun h m z => caught h m fun w' e => ?_⟩
    have a := List.forall_mem_append.1 fun a m => e a ((two_sub G).subset m)
    simpa only [gap, Output.V.mine, Output.V.value, weighedPart_congr a.1 a.2,
      weighedOwn_congr fun a m => e a ((List.take_sublist ..).flatten.subset m)] using z
theorem _root_.Readable.Model.Output.V.Told.congr {θ'} (h : x.Told Q θ o) (e : ∀ p ∈ x.parts, ∀ i ∈ Tensor.reads.V p.2.2, θ i = θ' i)
    (a : ∀ i < Readable.volume Q.names * (x.first + x.slots.size), o' x.holder [i] = o x.holder [i])
    (b : ∀ p ∈ x.parts, ∀ l, InBox l ((x.groups.take p.2.1).map Readable.volume) → o' p.1 l = o p.1 l) : x.Told Q θ' o' := fun k w => by
  have u : x.value Q k w θ' = x.value Q k w θ := congrArg (sumOn _) (funext fun _ => congrArg List.sum (List.map_congr_left fun p m => by
    have m := List.fst_mem_of_mem_zipIdx m; rw [show p.1.2.2.val θ = p.1.2.2.val θ' from funext fun _ => (G.parts _ m).1.val_reads (e _ m)]))
  have v : x.mine o' k w = x.mine o k w := congrArg List.sum (List.map_congr_left fun p m => congrArg _ (by
    rw [weighedOwn_eq (take_nodup G.axes.1) 0, weighedOwn_eq (take_nodup G.axes.1) 0]
    refine sumOn_congr .zero fun ξ r _ => congrArg _ (b _ (List.fst_mem_of_mem_zipIdx m) _ ?_)
    simpa [InBox, List.forall₂_same, -List.map_take] using fun A n => index_lt r (volume_pos fun v c =>
      G.axes.2.2 v (List.mem_flatten.2 ⟨A, List.mem_of_mem_take n, c⟩))))
  rw [u, v, ← h k w]
  refine sum_congr rfl fun s m => (overAll_sizes (η := 0) G.names.1 _).trans (.trans (sumOn_congr .zero fun ξ r _ => ?_) (overAll_sizes G.names.1 _).symm)
  have := index_lt r G.names.volume_pos; have := mem_range.1 m
  have := Nat.mul_le_mul_left (Readable.volume Q.names) (show x.first + s + 1 ≤ x.first + x.slots.size by omega)
  rw [a _ (by rw [flat_map']; nlinarith)]
end Readable.Direct
