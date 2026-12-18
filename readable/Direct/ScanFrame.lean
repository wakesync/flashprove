-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes of a scan, and what its partial sums are. -/
import Direct.ScanSteps
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Scan
open Direct hiding bare
open List hiding keys
open Menu Hybrid Model
variable [M : Outline] [B : Bounds] {m : View} {P A L : Axes}
/-- A token with its group, and a head in its group. -/
def seat : Axes := [card, slot, Model.span, { B.group with masks := [] }, pos]
def members : Axes := bare mixerHeads.tail
def turn : Axis → Axis := newName (text ++ keys) (keys ++ text)
abbrev every (P : Axes) : Axes := P ++ seat ++ members ++ [window] ++ keys ++ states ++ headChannels ++ [side] ++ [edge] ++ spanDigits
variable (m P) in
structure Frame : Prop where
  (all : Proper (every P)) (spans : M.spanAxes = [Model.span]) (slot : { m.slot with masks := [] } = slot)
  (switch : ∀ k ∈ m.slot.masks, k.switch.isSome) (big : ∀ v ∈ [m.slot, B.group, B.member], 1 < v.size)
/-- L has the axes with masks. -/
def Masked (A L : Axes) : Prop := (∀ v ∈ A, v.masks = [] ∨ v ∈ L) ∧ L ⊆ A
macro "masked" : tactic => `(tactic| simp [Masked, wordAxes, byPart, View.tokens, position, mixerHeads, headChannels, states, plain, card, cardAxis,
  Model.span, pos, window, axis, or_imp, forall_and, *])
theorem unmasked_rest : Unmasked (every []) := by
  cases e : far <;> simp [Unmasked, seat, members, bare, keys, keyChunks, chunkAxes, e, spanDigits, keySpan, spanAxis, Model.key, side, edge, slot] <;> masked
namespace Frame
variable (φ : Frame m P)
include φ
theorem words : bare (wordAxes m A) = [card, Model.slot, Model.span] ++ bare A ++ [pos] := by
  simp [wordAxes, View.tokens, position, φ.spans, bare, φ.slot]; exact ⟨rfl, rfl, rfl⟩
theorem tokens : bare (m.tokens ++ A) = [card, Model.slot, Model.span, pos] ++ bare A := by
  simp [View.tokens, position, φ.spans, bare, φ.slot]; exact ⟨rfl, rfl, rfl⟩
theorem proper (n : ∀ v, A.count v ≤ (every P).count v) : Proper A := φ.all.of_sub
  (nodup_iff_count_le_one.2 fun v => (n v).trans (nodup_iff_count_le_one.1 φ.all.1 v)) fun v k => count_pos_iff.1 ((count_pos_iff.2 k).trans_le (n v))
theorem text_eq : text = chunkAxes ++ [Model.span, pos] := by rw [text, position, φ.spans]; rfl
theorem text_le v : text.count v ≤ seat.count v := by
  rw [φ.text_eq, chunkAxes, seat]; split <;> simp only [bare, map, count_append, count_hit, count_nil] <;> [skip; omega]
  change _ + (hit Model.slot v + _) + _ ≤ _; omega
theorem sizes : sizes text = sizes keys := by
  rw [φ.text_eq, keys, keyChunks, Readable.sizes, Readable.sizes, map_append, map_append, map_map]; rfl
theorem pairs : Proper (text ++ keys) ∧ Proper (keys ++ text) := by
  constructor <;> exact φ.proper (by apart φ.all.1 φ.text_le)
theorem swap : Swap turn text keys seat ∧ ∀ v ∉ keys, newName text keys v = turn v := swap_newName (φ.proper (by apart φ.all.1)).1
  (by apart φ.all.1 φ.text_le) φ.pairs.1.1.of_append_left φ.sizes
theorem heads : bare (wordAxes m mixerHeads) ~ seat ++ members := perm_iff_count.2 <| by
  rw [φ.words, seat, show bare mixerHeads = _ :: members from rfl]; apart φ.all.1
theorem groups : bare (wordAxes m [B.group]) = seat := φ.words
theorem windowed : bare (wordAxes m (mixerHeads ++ [window])) ~ seat ++ members ++ [window] := perm_iff_count.2 <| by
  rw [φ.words, seat, show bare (mixerHeads ++ _) = _ :: members ++ [window] from rfl]; apart φ.all.1
theorem stated : bare (m.tokens ++ B.group :: states) ~ seat ++ states := perm_iff_count.2 <| by
  rw [φ.tokens, seat, show bare (B.group :: states) = _ :: states from rfl]; apart φ.all.1
theorem channels : bare (m.tokens ++ mixerHeads ++ headChannels) ~ seat ++ members ++ headChannels := perm_iff_count.2 <| by
  rw [append_assoc, φ.tokens, seat, show bare (mixerHeads ++ _) = _ :: members ++ headChannels from rfl]; apart φ.all.1
theorem plain : Unmasked P := fun v k => (φ.all.2.1 v (by simp [k])).2
theorem parted : bare (byPart m P) ~ P ++ seat ++ members := by
  have := φ.heads; rw [byPart, bare_append, show bare (card :: P) = card :: bare P from rfl, φ.plain.bare, append_assoc]
  exact perm_middle.symm.trans (this.append_left _)
end Frame
variable [Setting] {η ξ : Place} {a b : Tensor.V} {x y z k W : Atom.V} {f : Tabs F → Place → F} {θ : Tabs F}
variable (m) in
abbrev two : Axes := [m.slot, B.group]
variable (m) in
abbrev three : Axes := [m.slot, B.group, B.member]
theorem Masked.alive (h : Masked A L) : Alive A η ↔ Alive L η := ⟨(·.sub h.2), fun l v i => (h.1 v i).elim (by simp [·]) (l v)⟩
theorem Masked.fitted (h : Masked A L) : Fitted A ↔ Fitted L := ⟨(·.sub h.2), fun l v i => (h.1 v i).elim (by simp [·]) (l v)⟩
theorem On.all (h : On x A f) (k : Masked A L) : All x fun θ η => ind (Alive L η) * f θ η := by simpa only [k.alive] using h.2
namespace Frame
variable (φ : Frame m P)
include φ
theorem many (h : Masked A L) (s : L ⊆ three m := by simp) : ∀ v ∈ A, 1 < v.size ∨ v.masks = [] := fun v i => (h.1 v i).symm.imp_left fun j => φ.big v (s j)
theorem reads_two : Reads (fun η => ind (Alive (two m) η)) seat := fun _ _ e =>
  congrArg _ (propext (alive_congr fun v i => e v (by revert v; simp [bare, seat, φ.slot])))
theorem reads_three : Reads (fun η => ind (Alive (three m) η)) (seat ++ members) := fun _ _ e =>
  congrArg _ (propext (alive_congr fun v i => e v (by revert v; simp [bare, seat, members, mixerHeads, φ.slot])))
/-- A token and its keys have the same switch and head. -/
theorem turned (u : Fitted (three m)) (r : InRange η) : ∃ s g g' h : Prop, (Alive (two m) η ↔ s ∧ g) ∧ (Alive (three m) η ↔ s ∧ g ∧ h) ∧
    (Alive (two m) (η ∘ turn) ↔ s ∧ g') ∧ (Alive (three m) (η ∘ turn) ↔ s ∧ g' ∧ h) ∧ (Alive [B.group] (η ∘ turn) ↔ g') ∧ (¬far → (g' ↔ g)) := by
  have s : Alive [m.slot] (η ∘ turn) ↔ Alive [m.slot] η := by
    simp only [Alive, forall_mem_singleton]; refine forall₂_congr fun k i => ?_
    obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 (φ.switch k i); have := φ.big m.slot (by simp)
    have v {ξ} (r : InRange ξ) := (u _ (by simp) k i).2 q e _ (r { m.slot with masks := [] } (by dsimp only; omega))
    rw [Mask.On, Mask.On, v r, v (φ.swap.1.range r)]
  have h : Alive [B.member] (η ∘ turn) ↔ Alive [B.member] η := alive_congr fun v i => congrArg η
    (φ.swap.1.fixed (B := members) (by apart φ.all.1) v (by simp_all [members, mixerHeads, bare]))
  have c {v A ξ} : Alive (v :: A) ξ ↔ Alive [v] ξ ∧ Alive A ξ := alive_append (A := [v])
  refine ⟨_, _, _, _, c, c.trans (and_congr_right' c), c.trans (and_congr_left' s), c.trans (and_congr s (c.trans (and_congr_right' h))), .rfl,
    fun n => alive_congr fun v i => congrArg η (φ.swap.1.fixes v ?_)⟩
  have := φ.all.1; rw [every, seat] at this; rw [φ.text_eq, chunkAxes, if_neg n]; revert v; rw [bare, map_singleton]; apart this
theorem earlier (h : One a f) (s : ∀ v ∈ a.axes, v ∉ keys) : One (earlier.V a) fun θ η => f θ (η ∘ turn) :=
  have p := forall_mem_append.1 φ.pairs.1.2.1
  (One.rename ⟨h.1, fun _ => .self h.2.fair⟩ p.1 p.2 φ.sizes).imp_right (·.congr fun θ η r =>
    (val_congr fun v i => congrArg η (φ.swap.2 v (s v i))).trans ((h.2 θ).2 _ (φ.swap.1.range r)))
theorem later (h : Own W) : One (later.V W) fun θ η => (W : Tensor.V).val θ (η ∘ turn) :=
  h.rename φ.pairs.1.2.1 φ.pairs.2.2.1 (by have := φ.sizes; simp only [Readable.sizes, map_append] at *; rw [this])
end Frame
/-- x is in order and has no other axes. -/
def In (a : Tensor.V) (A : Axes) : Prop := Own a ∧ ∀ v ∈ a.axes, v ∈ A
theorem In.reads (h : In a A) : Reads (a.val θ) A := Scan.reads h.2
theorem makes_fits {just most} (u : Unmasked P) : Makes (fits.V m P just most) fun _ => Frame m P ∧
    (∀ q ∈ just, Atom.sized.V q.1 = q.2) ∧ ∀ q ∈ most, q.1.axes ⊆ bare q.2 := Makes.require.mono fun _ h => by
  obtain ⟨p, spans, s, switch, big, just, most⟩ := of_decide_eq_true h
  obtain ⟨n, p⟩ := of_decide_eq_true p; have s := head_eq_of_cons_eq s
  have e : P ++ bare (wordAxes m mixerHeads) ++ window :: side :: edge :: keys ++ headChannels ++ states ++ spanDigits ~ every P := perm_iff_count.2 fun v => by
    rw [show bare (wordAxes m mixerHeads) = [card, slot, Model.span] ++ (_ :: members) ++ [pos] by
      simp [wordAxes, View.tokens, position, spans, bare, s, members, mixerHeads]; exact ⟨rfl, rfl, rfl, rfl⟩, every, seat]
    simp only [count_append, count_hit, count_nil]; omega
  replace p v k := of_decide_eq_true (all_eq_true.1 p v (e.symm.subset k))
  refine ⟨⟨⟨e.nodup_iff.1 n, fun v k => ⟨(p v k).2, ?_⟩, fun v k => (p v k).1⟩, spans, s, all_eq_true.1 switch, by simpa [← s] using big⟩,
    fun q k => of_decide_eq_true (all_eq_true.1 just q k), fun q k => sub_of (all_eq_true.1 most q k)⟩
  simp only [every, append_assoc] at k; exact (mem_append.1 k).elim (u v) fun k => unmasked_rest v (by simpa only [every, append_assoc, nil_append])
theorem Frame.within (φ : Frame m P) (g : x.Good) (s : x.axes ⊆ A) (p : A ~ L) (t : L ⊆ every P := by apart φ.all.1) : In x L :=
  ⟨own_atom g φ.all.2.1 fun _ i => t (p.subset (s i)), fun _ i => p.subset (s i)⟩
theorem Frame.fix (φ : Frame m P) (g : z.Good) (s : z.axes ⊆ bare (side :: (m.tokens ++ B.group :: states))) (n) :
    In (Tensor.fix.V z [side] n) (seat ++ states) :=
  have h := φ.within g s (φ.stated.cons side); have p : Proper [side] := φ.proper (by apart φ.all.1)
  ⟨h.1.fix p, fun v i => have := (mem_fix p.2.1).1 i; (mem_cons.1 (h.2 v this.1)).resolve_left (by simpa using this.2)⟩
theorem unmasked_partOf (g : x.Good) : Unmasked (partOf.V x) := forall_mem_singleton.2 <| by
  rw [getElem!_def]; cases e : x.axes[1]?; exacts [rfl, (g.fine.axes _ (mem_of_getElem? e)).2]
theorem axes_sub (g : x.Good) (e : Atom.sized.V x = A) : x.axes ⊆ bare A := e ▸ g.fine.bare ▸ Subset.refl _
local notation "⟪" a "⟫" => Tensor.V.val _ a
local notation "pairs" => [window] ++ keys
variable (m) in
def Means (way : ℕ) (x y z k W : Atom.V) (Q : Prop) (A : Axes) (f : Tabs F → Place → F) : Prop :=
  Makes (meaning.V m way x y z k W) fun q => Q ∧ q.2 = A ∧ All q.1 f
theorem Frame.windows (φ : Frame m P) (g : W.Good) (s : W.axes ⊆ bare (window :: keys ++ wordAxes m mixerHeads)) : In W (pairs ++ (seat ++ members)) :=
  φ.within g s (by rw [bare_append, (φ.proper (A := window :: keys) (by apart φ.all.1)).2.1.unmasked.bare]; exact φ.heads.append_left _)
theorem Frame.atKey (φ : Frame m P) (hx : In x A) (hk : In k (seat ++ members ++ [window])) (hb : In (Tensor.fix.V z [side] 0) (seat ++ states))
    (s : ∀ v ∈ A, v ∉ keys) : One (atKey.V x z k) fun θ η =>
      (k : Tensor.V).val θ (η ∘ turn) * (Tensor.fix.V z [side] 0).val θ (η ∘ turn) * (x : Tensor.V).val θ (η ∘ turn) :=
  φ.earlier ((hk.1.mul hb.1).mul hx.1) (by simp only [mem_mul]; apart φ.all.1 hx.2 hk.2 hb.2 s)
variable (g : ∀ a ∈ [x, y, z, k, W], a.Good)
include g
theorem means_reach : Means m 4 x y z k W (Frame m [] ∧ Atom.sized.V y = wordAxes m mixerHeads ∧ In y (seat ++ members) ∧ In z (seat ++ members) ∧
    In W (pairs ++ (seat ++ members))) (wordAxes m (mixerHeads ++ [window])) fun θ => sumOn keys fun η =>
      (W : Tensor.V).val θ (η ∘ turn) * ((y : Tensor.V).val θ (η ∘ turn) * (z : Tensor.V).val θ (η ∘ turn)) := by
  simp only [forall_mem_cons] at g; obtain ⟨-, gy, gz, -, gW, -⟩ := g
  refine (makes_fits (by simp [Unmasked])).bind fun _ ⟨φ, a, b⟩ => ?_; simp only [forall_mem_cons] at a b
  have hy := φ.within gy (axes_sub gy a.1) φ.heads; have hz := φ.within gz b.1 φ.heads; have hW := φ.windows gW b.2.1
  exact (makes_over ((φ.later hW.1).mul (φ.earlier (hy.1.mul hz.1) (by simp only [mem_mul]; apart φ.all.1 hy.2 hz.2))).2 (φ.proper (by apart φ.all.1))).bind
    fun _ q => .pure ⟨⟨φ, a.1, hy, hz, hW⟩, rfl, q.2⟩
theorem means_value : Means m 1 x y z k W (Frame m [] ∧ Atom.sized.V x = m.tokens ++ mixerHeads ++ headChannels ∧ In x (seat ++ members ++ headChannels) ∧
    In y (seat ++ members) ∧ (∀ n, In (Tensor.fix.V z [side] n) (seat ++ states)) ∧ In k (seat ++ members ++ [window]) ∧ In W (pairs ++ (seat ++ members)))
    (m.tokens ++ mixerHeads ++ headChannels) fun θ η => (y : Tensor.V).val θ η * (x : Tensor.V).val θ η + sumOn (pairs ++ states) (fun η => (W : Tensor.V).val θ η *
      ((k : Tensor.V).val θ (η ∘ turn) * (Tensor.fix.V z [side] 0).val θ (η ∘ turn) * (x : Tensor.V).val θ (η ∘ turn)) * (Tensor.fix.V z [side] 1).val θ η) η := by
  simp only [forall_mem_cons] at g; obtain ⟨gx, gy, gz, gk, gW, -⟩ := g
  refine (makes_fits (by simp [Unmasked])).bind fun _ ⟨φ, a, b⟩ => ?_; simp only [forall_mem_cons] at a b
  have hx := φ.within gx (axes_sub gx a.1) φ.channels; have hy := φ.within gy b.1 φ.heads; have hz := φ.fix gz b.2.1
  have hk := φ.within gk b.2.2.1 φ.windowed; have hW := φ.windows gW b.2.2.2.1
  exact (makes_over ((hW.1.mul (φ.atKey hx hk (hz 0) (by apart φ.all.1))).mul (hz 1).1).2 (φ.proper (by apart φ.all.1))).bind
    fun _ q => .pure ⟨⟨φ, a.1, hx, hy, hz, hk, hW⟩, a.1, all_two (hy.1.mul hx.1).2 q.2⟩
/-- What the sums by parts know of their tensors. -/
structure ByPart (m : View) (x y k W : Atom.V) : Prop where
  (φ : Frame m (partOf.V x)) (sized : Atom.sized.V x = byPart m (partOf.V x)) (x' : In x (partOf.V x ++ seat ++ members))
  (y' : In y (partOf.V x ++ seat ++ members)) (k' : In k (seat ++ members ++ [window])) (W' : In W (pairs ++ (seat ++ members)))
theorem makes_byPart : Makes (fits.V m (partOf.V x) [(x, byPart m (partOf.V x)), (k, wordAxes m (mixerHeads ++ [window]))] [(y, x.axes),
    (z, side :: (m.tokens ++ B.group :: states)), (W, window :: keys ++ wordAxes m mixerHeads)]) fun _ =>
    ByPart m x y k W ∧ In (Tensor.fix.V z [side] 0) (seat ++ states) := by
  simp only [forall_mem_cons] at g; obtain ⟨gx, gy, gz, gk, gW, -⟩ := g
  refine (makes_fits (unmasked_partOf gx)).mono fun _ ⟨φ, a, b⟩ => ?_; simp only [forall_mem_cons] at a b
  exact ⟨⟨φ, a.1, φ.within gx (axes_sub gx a.1) φ.parted, φ.within gy b.1 (by rw [← gx.fine.bare, bare_bare, a.1]; exact φ.parted),
    φ.within gk (axes_sub gk a.2.1) φ.windowed, φ.windows gW b.2.2.1⟩, φ.fix gz b.2.1 0⟩
theorem means_states : Means m 2 x y z k W (ByPart m x y k W ∧ In (Tensor.fix.V z [side] 0) (seat ++ states)) (m.tokens ++ B.group :: states) fun θ =>
    sumOn (partOf.V x ++ members ++ [window] ++ keys) fun η => (y : Tensor.V).val θ η * (W : Tensor.V).val θ η *
      ((k : Tensor.V).val θ (η ∘ turn) * (Tensor.fix.V z [side] 0).val θ (η ∘ turn) * (x : Tensor.V).val θ (η ∘ turn)) :=
  (makes_byPart g).bind fun _ ⟨h, hz⟩ => by
    have φ := h.φ
    have e : bare (partOf.V x ++ mixerHeads.tail ++ window :: keys) = partOf.V x ++ members ++ [window] ++ keys := by
      rw [bare_append, bare_append, φ.plain.bare, (φ.proper (A := window :: keys) (by apart φ.all.1)).2.1.unmasked.bare, append_assoc _ [_]]; rfl
    exact (makes_sumOver ((h.y'.1.mul h.W'.1).mul (φ.atKey h.x' h.k' hz (by apart φ.all.1))).2 (e ▸ φ.proper (by apart φ.all.1))).bind
      fun _ q => .pure ⟨⟨h, hz⟩, rfl, e ▸ q.2⟩
theorem means_keys {way} (ne : way ≠ 4 ∧ way ≠ 1 ∧ way ≠ 2) : Means m way x y z k W (ByPart m x y k W ∧ Atom.sized.V z = wordAxes m [B.group] ∧ In z seat)
    (byPart m (partOf.V x)) fun θ => sumOn (pairs) fun η => (k : Tensor.V).val θ η * (W : Tensor.V).val θ (η ∘ turn) *
      ((y : Tensor.V).val θ (η ∘ turn) * (z : Tensor.V).val θ (η ∘ turn)) := by
  unfold Means meaning.V; simp only [ne, if_false]
  refine (makes_byPart g).bind fun _ ⟨h, _⟩ => Makes.require.bind fun _ e => ?_
  have φ := h.φ; have e := of_decide_eq_true e; have gz := g z (by simp); have hz := φ.within gz (axes_sub gz e) (.of_eq φ.groups)
  exact (makes_over ((h.k'.1.mul (φ.later h.W'.1)).mul (φ.earlier (h.y'.1.mul hz.1) (by simp only [mem_mul]; apart φ.all.1 h.y'.2 hz.2))).2
    (φ.proper (by apart φ.all.1))).bind fun _ q => .pure ⟨⟨h, e, hz⟩, h.sized, q.2⟩
theorem Means.partialSum' {way Q name} (h : Means m way x y z k W Q A f) (u : Q → Fitted A ∧ ∀ v ∈ A, 1 < v.size ∨ v.masks = []) :
    Makes (partialSum.V m name way x y z k W) fun s => (Q ∧ On s A f) ∧ ¬s.Numbers := h.bind fun _ ⟨q, e, all⟩ =>
  (e ▸ makes_stored all (u q).1 (u q).2).bind fun _ ⟨p, a, b⟩ => .pure ⟨⟨q, e ▸ p.1, e ▸ p.2.marked a b g⟩, nofun⟩
theorem Means.partialSum {way Q name} (h : Means m way x y z k W Q A f) (u : Q → Fitted A ∧ ∀ v ∈ A, 1 < v.size ∨ v.masks = []) :
    Makes (partialSum.V m name way x y z k W) fun s => Q ∧ On s A f := (h.partialSum' g u).mono fun _ => And.left
end Readable.Scan
