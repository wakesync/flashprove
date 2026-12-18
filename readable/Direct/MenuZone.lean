-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The zones of a class: bounded axes, kinds of blocks and their tokens. -/
import Direct.MenuFamily
import Direct.TensorBounds
import Direct.ClassBooking
import Direct.Twins.MenuBlocks
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu Function
variable [Setting] {Z : Zone} {x : Both} {D : Dict} {A C : Axes} {p : Prop} {name mask layer family kind : String} {n : ℕ} {l : List String}
  {a : Tensor.V} {y u : Atom.V} {f : Env → ℤ} {v : Var} {k : Nm} {g : List Axes} {ixs : List Spec.Ix}

/-! ## Masks by name -/
def Lit (mask : String) (i : ℕ) : Prop := (maskNamed mask 0).On i
/-- The mask reads its n words, which are a run of ones. -/
class Limit (mask : String) (n : ℕ) : Prop where
  (words : ∀ i < n, maskValue (maskNamed mask n).words i = wordOf ("mask/" ++ mask) i) (fits : (maskNamed mask n).Fits n)
def boundedOf (name : String) (n : ℕ) (mask := name) : Axis := { axis name n with masks := [maskNamed mask n] }
@[simp] theorem bare_bounded : Readable.bare (boundedOf name n mask :: A) = axis name n :: Readable.bare A := rfl
omit [Setting] in
@[simp] theorem bare_axis : Readable.bare (axis name n :: A) = axis name n :: Readable.bare A := rfl
theorem Limit.word [h : Limit mask n] {i} (lt : i < n) : wordOf ("mask/" ++ mask) i = ind (Lit mask i) := (h.words i lt).symm.trans (h.fits.value lt)
theorem makes_bounded [Fact Sane] : Makes (bounded.V name n mask) fun a => a = boundedOf name n mask ∧ Limit mask n :=
  makes_newMask.bind fun _ ⟨e, h, q⟩ => .pure (by subst e; exact ⟨rfl, h.2, q⟩)
/-- Axes with bounds by name, and their masks in a layer. -/
def limits (layer : String) : List (String × String) :=
  ["d0", "head_byte", "query", "head0", "expert0", "routed0_groups", "group", "member0", "key_head", "query0", "pick", "expert", "m0", "s0_groups",
    "wide_head0", "wide_expert", "wide_group"].map (fun s => (s, s)) ++
  [("other_wide_head0", "wide_head0"), ("upper", "group"), ("keyupper", "group"),
    ("n0", layer ++ "/dense"), ("n0_groups", layer ++ "/dense_groups"), ("byte", layer ++ "/bytes"),
    ("wide_dense", layer ++ "/wide/dense"), ("wide_dense_groups", layer ++ "/wide/dense_groups"), ("wide_rank", layer ++ "/wide/chosen")]
def limited : List String := (limits "").map (·.1)
/-- **The zone of a kind** in a layer. -/
def zoneAt (layer : String) (up : Prop) : Zone := ⟨up, fun v i => ∀ m ∈ (limits layer).lookup v.name, Lit m i⟩
/-- On all entries of the axes with these names. -/
def Zone.without (Z : Zone) (off : List String) : Zone := { Z with live v i := v.name ∉ off → Z.live v i }
class KindZone (Z : Zone) : Prop where
  free : ∀ v, v.name ∉ limited → ∀ i, Z.live v i
instance zone1 : KindZone (zoneAt layer p) := ⟨fun v h i m k => (h (by
  obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 k
  exact show v.name ∈ (limits layer).map (·.1) by simp [e])).elim⟩
instance zone2 [h : KindZone Z] : KindZone (Z.and p) := ⟨h.1⟩
instance zone3 [h : KindZone Z] : KindZone (Z.without l) := ⟨fun v m i _ => h.1 v m i⟩
instance zone4 : KindZone .everywhere := ⟨fun _ _ _ => trivial⟩
theorem KindZone.all [KindZone Z] (A) [Names A l] (h : ∀ s ∈ limited, stem s ∉ l.map stem := by decide +kernel) : ∀ u ∈ A, ∀ i, Z.live u i := fun u m => free u fun c =>
  h _ c ((Names.sub (A := A)).subset (List.mem_map_of_mem m))
theorem KindZone.marks [KindZone Z] (A) [Names A l] (h : ∀ s ∈ limited, stem s ∉ l.map stem := by decide +kernel) : Z.Marks A := .bare Names.bare (all A h)
theorem marks_bounded [Limit mask n] (h : (limits layer).lookup name = some mask := by rfl) (big : 1 < n := by decide) :
    (zoneAt layer p).Marks [boundedOf name n mask] := ⟨⟨⟨List.forall_mem_singleton.2 (List.forall_mem_singleton.2 Limit.fits), List.forall_mem_singleton.2 rfl⟩,
    List.forall_mem_singleton.2 (.inl big)⟩, fun _ => List.forall_mem_singleton.2 fun i _ => by
    simp only [zoneAt, boundedOf, axis, h, Option.mem_def, Option.some.injEq, forall_eq', List.forall_mem_singleton]; rfl⟩
theorem Zone.Marks.without [Z.Marks A] (h : ∀ a ∈ A, a.name ∉ l) : (Z.without l).Marks A := 
  ⟨sized Z, fun u a m i lt => (imp_iff_right (h a m)).trans (same (Z := Z) u a m i lt)⟩
theorem Zone.without_free {u : Axis} (h : u.name ∈ l) (i) : (Z.without l).live u i := (absurd h ·)
theorem Zone.inside_without : Z.Inside (Z.without l) D := fun h => ⟨h, fun _ _ _ _ k _ => k⟩
theorem Zone.without_inside (h : ∀ u ∈ D.axes, u.name ∉ l) : (Z.without l).Inside Z D := fun k => ⟨k, fun u m _ _ j => j (h u m)⟩
theorem zoneAt_inside {q} (h : p → q) : (zoneAt layer p).Inside (zoneAt layer q) D := fun k => ⟨h k, fun _ _ _ _ => id⟩
theorem zoneAt_and {q} : (zoneAt layer p).and q = zoneAt layer (p ∧ q) := rfl
/-! Names of bare axes. -/
instance (priority := low) zone5 [h : Names A l] : Names (Readable.bare A) l := by rwa [bare_eq h.bare]
instance zone6 [Names (Readable.bare A) l] : Names (Readable.bare (boundedOf name n mask :: A)) (name :: l) := by rw [bare_bounded]; infer_instance
instance zone7 {u s} [h : Name u s] [Names (Readable.bare A) l] : Names (Readable.bare (u :: A)) (s :: l) := by
  rw [show Readable.bare (u :: A) = u :: Readable.bare A from congrArg (· :: _) (unmask h.bare.2)]; infer_instance
instance zone8 {l'} [Names (Readable.bare A) l] [Names (Readable.bare C) l'] : Names (Readable.bare (A ++ C)) (l ++ l') := by rw [bare_append]; infer_instance
/-- For variables and axes of fixed sizes. -/
macro "stands" : term => `((⟨rfl, by first | rfl | decide +kernel⟩ : Stands _ _ _))

/-! ## Words -/
abbrev Both.Reads (x : Both) (k : Nm) (r : Menu.Reading) : Prop := r.Holds wordOf (x.W k)
theorem digits_groups {η} (r : InRange η) (p : ∀ A ∈ g, 0 < Readable.volume A) : InBox (g.map (index · η)) (g.map Readable.volume) ∧
    digits.V ((g.map (index · η)).zip (g.map Readable.volume)) = index g.flatten η ∧ (g.map Readable.volume).prod = Readable.volume g.flatten := by
  induction g with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons A g ih =>
    obtain ⟨a, b, c⟩ := ih fun B m => p B (.tail _ m)
    exact ⟨.cons (index_lt r (p A (.head _))) a, by rw [List.map_cons, List.map_cons, digitsV_cons _ _ a, b, c, List.flatten_cons, index_append],
      by simp only [List.map_cons, List.prod_cons, c, List.flatten_cons, volume_append]⟩
theorem Zoned.told (h : ShowsOn y A fun η => wordOf name (index (Readable.bare A) η)) {shape} (r : x.Reads k (.flat name shape)) (s : Spells D ixs g)
    (e : g.map Readable.volume = shape ∧ ∀ η, InRange η → index g.flatten η = index (Readable.bare A) η) (o : Z.Lights D (Bounds' A))
    (pos : 0 ∉ shape := by decide) :
    Zoned Z x D y ((Spec.Ex.leaf k ixs).val x.W) := .shows h o fun η d m _ => by
  obtain ⟨rfl, e⟩ := e
  have q := digits_groups m.range fun A k => Nat.pos_of_ne_zero fun z => pos (z ▸ List.mem_map_of_mem k)
  rw [Ex.val_leaf, s η d m, r _ q.1, ← e η m.range, ← q.2.1]; rfl
/-- The first two indices change places. -/
theorem Zoned.told' (h : ShowsOn y A fun η => wordOf name (index (Readable.bare A) η)) {shape} (r : x.Reads k (.flat name shape true)) (s : Spells D ixs g)
    (e : g.map Readable.volume = shape ∧ (swapped true g).flatten = Readable.bare A) (o : Z.Lights D (Bounds' A)) : Zoned Z x D y ((Spec.Ex.leaf k ixs).val x.W) := 
  .shows h o fun η d m _ => by
    obtain ⟨rfl, e⟩ := e
    have z : ∀ B ∈ swapped true g, 0 < Readable.volume B := fun B k => List.prod_pos (List.forall_mem_map.2 fun a j =>
      h.1.1.1.2.2.2 a (e ▸ List.mem_flatten.2 ⟨B, k, j⟩))
    have q := (digits_groups m.range z).2.1
    rw [Ex.val_leaf, s η d m, r _ (digits_groups m.range fun B k => z B ?_).1, ← e, ← q] <;> rcases g with _ | ⟨_, _ | _⟩ <;> first | rfl | exact k | skip
    exact (List.Perm.swap ..).subset k
/-- Entries that are dealt to cards. -/
theorem Zoned.dealt {b c : Axis} (h : ShowsOn y [b, c] fun η => wordOf name (index (Readable.bare [b, c]) η)) (r : x.Reads k (.dealt name c.size b.size))
    (m : (v, Readable.bare [c, b]) ∈ D) (o : Z.Lights D (Bounds' [b, c])) : Zoned Z x D y ((Spec.Ex.leaf k [.on [v]]).val x.W) := 
  .shows h o fun η d u _ => by
    have P := h.1.1.1.2.2.2; have a := u.range _ (P _ (.head _)); have e := u.range _ (P _ (.tail _ (.head _)))
    have i : d v = b.size * η { c with masks := [] } + η { b with masks := [] } := by simpa [Readable.bare, index] using u.get m
    dsimp only at a e
    rw [Ex.val_leaf, show vals d [.on [v]] = [d v] by simp, r _ (by nlinarith), i, Nat.mul_add_mod, Nat.mod_eq_of_lt a, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a]
    simp [Readable.bare, index]
/-- A public tensor without axes, and no number. -/
def Single' (a : Tensor.V) : Prop := a.axes = [] ∧ Tensor.reads.V a = [] ∧ Tensor.number?.V a = none ∧ a.terms ≠ []
theorem makes_words {bits} (b : Sized A) (le : bits ≤ 48) :
    Makes (wordsOf.V name A bits) fun a => ∃ y : Atom.V, a = y ∧ ShowsOn y A fun η => wordOf name (index (Readable.bare A) η) := by
  unfold wordsOf.V; rw [if_pos le]; exact (showsOn_told b).bind fun y h => .pure ⟨y, rfl, h.2⟩
theorem number_atom {l} : Tensor.number?.V ⟨A, ⟨1, [(y, C)]⟩ :: l⟩ = none := Option.eq_none_iff_forall_ne_some.2 fun _ h => by simpa using number?_some h
theorem sized_nil : Sized [] := ⟨nofun, nofun⟩
theorem single_told (h : ShowsOn y [] fun η => wordOf name (index (Readable.bare []) η)) : Single' y ∧ ∀ θ, Has y θ fun _ => wordOf name 0 :=
  ⟨⟨h.1.1.1.1, List.eq_nil_iff_forall_not_mem.2 (by simp [mem_reads, h.1.2]), number_atom, nofun⟩, (h.shows nofun).2⟩
theorem val_wordOf {i key names e} (r : x.Reads ⟨.weight, i, key⟩ (.single names)) :
    names.foldr (wordOf · 0 + 2 ^ 48 * ·) 0 = ((Ints.wordOf i key).val x.W e : F) := by
  rw [Ints.wordOf, Ex.val_sum, Int.cast_sum, show Ints.eight.top + 1 = 8 from rfl, Finset.sum_congr rfl (g := fun j => if j = 0 then _ else 0) fun j m =>
    .trans (by simp [Ints.weight]) (r j (Finset.mem_range.1 m))]; simp
theorem val_word {i key e} (r : x.Reads ⟨.weight, i, key⟩ (.flat name [1])) : wordOf name 0 = ((KL.Menu.word i key).val x.W e : F) :=
  (r [0] (.cons one_pos .nil)).symm
theorem makes_short {bits} (le : bits ≤ 48) : Makes (wordsOf.V name [] bits) fun a => Single' a ∧ ∀ x D i key,
    (x.Reads ⟨.weight, i, key⟩ (.single [name]) → Is x D a ((Ints.wordOf i key).val x.W)) ∧
    (x.Reads ⟨.weight, i, key⟩ (.flat name [1]) → Is x D a ((KL.Menu.word i key).val x.W)) := (makes_words sized_nil le).mono fun _ ⟨_, e, h⟩ =>
  have h := single_told h; e ▸ ⟨h.1, fun x _ _ _ => ⟨fun r => .of (h.2 _) fun _ _ _ => .trans (by simp) (val_wordOf r), fun r => .of (h.2 _) fun _ _ _ => val_word r⟩⟩
theorem makes_long {bits} (lt : 48 < bits) : Makes (wordsOf.V name [] bits) fun a => Single' a ∧ ∀ x D i key,
    (x.Reads ⟨.weight, i, key⟩ (.single [name ++ "/low", name ++ "/high"]) → Is x D a ((Ints.wordOf i key).val x.W)) ∧ ∀ key',
    (x.Reads ⟨.weight, i, key⟩ (.flat (name ++ "/low") [1]) → x.Reads ⟨.weight, i, key'⟩ (.flat (name ++ "/high") [1]) →
      Is x D a fun e => (KL.Menu.word i key).val x.W e + 2 ^ 48 * (KL.Menu.word i key').val x.W e) := by
  unfold wordsOf.V; rw [if_neg lt.not_ge]
  refine (showsOn_told sized_nil).bind fun y h => (showsOn_told sized_nil).bind fun u k => .pure ?_
  have a := single_told h.2; have b := single_told k.2; have v θ := (a.2 θ).add ((Has.ofNat (n := 2)).pow (n := 48) |>.mul (b.2 θ))
  refine ⟨?_, fun x _ _ _ => ⟨fun r => .of (v _) fun _ _ _ => .trans (by simp) (val_wordOf r), fun _ r r' => .of (v _) fun _ e _ => ?_⟩⟩
  · have no {a : Tensor.V} {t φ} (z : a.axes = []) : Tensor.form?.V a ≠ some (t, φ) := fun e => by cases z.symm.trans (axes_of_form e)
    obtain ⟨c, q⟩ : Numeral ((2 : Tensor.V) ^ 48) := Numeral.ofNat.pow
    have z : ((2 : Tensor.V) ^ 48 * u).axes = [] := List.eq_nil_iff_forall_not_mem.2 fun w => by rw [mem_mul, axes_of_number q, b.1.1]; simp
    have r : Tensor.reads.V ((2 : Tensor.V) ^ 48 * u) = [] := by
      obtain ⟨_, _, _, ⟨e, -⟩ | ⟨e, -⟩, -⟩ | e := mul_cases ((2 : Tensor.V) ^ 48) u
      exacts [(no (axes_of_number q) e).elim, (no b.1.1 e).elim, by
        rw [e]; obtain o | ⟨o, -⟩ := number?_some q <;> simp [o, united, Tensor.reads.V, TermOf.times.V, TermOf.renamed.V, k.2.1.2]]
    generalize (2 : Tensor.V) ^ 48 * u = w at z r
    obtain ⟨_, _, e, -⟩ | ⟨_, _, _, ⟨e, -⟩ | ⟨e, -⟩, -⟩ | ⟨_, e, -⟩ | ⟨_, _, _, _, e, -⟩ | e := add_cases y w
    exacts [(nomatch a.1.2.2.1.symm.trans e), (no a.1.1 e).elim, (no z e).elim, (nomatch a.1.2.2.1.symm.trans e), (no a.1.1 e).elim,
      e ▸ ⟨by rw [a.1.1, z]; rfl, by simpa [List.eq_nil_iff_forall_not_mem, mem_reads, h.2.1.2] using r, number_atom, nofun⟩]
  · rw [val_word (e := e) r, val_word (e := e) r']; push_cast; rfl
theorem bit_val {z : ℤ} (small : 2 * |z| < Spec.prime) (h : (z : F) = ind p) : z = if p then 1 else 0 :=
  cast_inj small (by split <;> norm_num) (by rw [h, ind]; split <;> simp)
theorem Zone.Marks.lit [h : Z.Marks [boundedOf name n mask]] (up : Z.up) {i} (lt : i < n) : Z.live (axis name n) i ↔ Lit mask i :=
  (h.same up _ (.head _) i fun _ => lt).trans List.forall_mem_singleton
/-- A mask entry by entry, on axes of which one has a bound. -/
theorem Gate.cycle [Limit mask n] [Z.Marks [boundedOf name n mask]] {turns grain} (r : x.Reads k (.cycle ("mask/" ++ mask) turns n grain))
    (size : Readable.volume A = turns ∧ Readable.volume C = grain) (free : ∀ u ∈ A ++ C, ∀ i, Z.live u i) :
    Gate Z v (A ++ axis name n :: C) ((Spec.Ex.leaf k [.on [v]]).val x.W) := fun up η e m => by
  obtain ⟨rfl, rfl⟩ := size; obtain ⟨i, z⟩ := m.same _ (.head _); simp only [volume_append, volume_cons, index_append, index] at i z
  have p : 0 < Readable.volume A * (n * Readable.volume C) := z ▸ Nat.succ_pos _
  have a := index_lt m.range (Nat.pos_of_mul_pos_right p); have p := Nat.pos_of_mul_pos_left p
  have b : η (axis name n) < n := m.range _ (Nat.pos_of_mul_pos_right p); have c := index_lt m.range (Nat.pos_of_mul_pos_left p)
  have j : e v / Readable.volume C % n = η (axis name n) := by
    rw [i, show (axis name n).size = n from rfl, mul_comm n, mul_assoc, ← add_assoc, ← mul_add, Nat.mul_add_div (by omega), Nat.div_eq_of_lt c, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt b]
  rw [Ex.val_leaf, show vals e [.on [v]] = [e v] by simp, bit_val (x.small ..) ((r _ (by rw [mul_assoc]; exact z ▸ Nat.lt_succ_of_le (m.ok v))).trans (by rw [j]; exact Limit.word b))]
  rw [List.forall_mem_append] at free
  simp +contextual only [Zone.Along, List.forall_mem_append, List.forall_mem_cons, free, implies_true, true_and, and_true, Zone.Marks.lit (mask := mask) up b]
/-- The mask of 4 parts of 64 groups. -/
def Both.Split (x : Both) (k : Nm) (mask : String) : Prop := ∀ j < 256, x.W k [j] = if Lit mask (j / 64) ∧ Lit (mask ++ "_groups") (j % 64) then 1 else 0
theorem Gate.split {name' mask'} [Z.Marks [boundedOf name 4 mask, boundedOf name' 64 mask']] (r : x.Split k mask) (e : mask' = mask ++ "_groups") :
    Gate Z v [axis name 4, axis name' 64] ((Spec.Ex.leaf k [.on [v]]).val x.W) := fun up η d m => by
  subst e; have i := m.get (.head _); have a : η (axis name 4) < 4 := m.range _ (by decide : 0 < 4); have b : η (axis name' 64) < 64 := m.range _ (by decide : 0 < 64)
  have s {C} := Zone.Marks.sub (Z := Z) (A := [boundedOf name 4 mask, boundedOf name' 64 (mask ++ "_groups")]) (B := [C])
  replace i : d v = 64 * η (axis name 4) + η (axis name' 64) := by simpa [index, axis] using i
  rw [Ex.val_leaf, show vals d [.on [v]] = [d v] by simp, r _ (by omega), show d v / 64 = η (axis name 4) by omega,
    show d v % 64 = η (axis name' 64) by omega]
  simp only [Zone.Along, List.forall_mem_cons, (s (C := boundedOf name 4 mask) (by simp)).lit up a,
    (s (C := boundedOf name' 64 (mask ++ "_groups")) (by simp)).lit up b]; simp
theorem Gate.masked {K : Masks} (h : Gate Z v A ((Spec.Ex.leaf k [.on [v]]).val x.W)) (e : (K.find v).map (·.2) = some k := by rfl) :
    Gate Z v A ((K.masked v 1).val x.W) := by
  obtain ⟨q, c, rfl⟩ := Option.map_eq_some_iff.1 e; intro up η d m; rw [← h up η d m, Masks.masked, c]; simp
theorem makes_narrowed {b : Axis} (s : Sized [b]) (m : { b with masks := [] } ∈ a.axes) : Makes (narrowed.V a b) fun c => (∀ u, u ∈ c.axes ↔ u ∈ a.axes) ∧
    (a.Fair → ∀ u m, c.Bears u m → a.Bears u m ∨ Bounds' [b] u m) ∧ ∀ θ φ, Val a θ φ → Val c θ fun η => ind (Alive [b] η) * φ η := by
  unfold narrowed.V; split
  · exact .pure ⟨fun _ => .rfl, fun _ _ _ => .inl, fun θ φ h => h.congr fun η _ => by simp [Alive, List.isEmpty_iff.1 ‹_›]⟩
  refine (showsOn_marking s).bind fun y h => .pure ⟨fun u => mem_mul.trans (or_iff_left_of_imp fun k => ?_),
    fun G u q k => (bears_mul G (h.2 0).1 k).imp_right h.1.1.bears.1, fun θ φ k => (k.mul' (h.2 θ) (.inr (.inl ?_))).congr fun _ _ => by simp [mul_comm]⟩
  · rw [show (y : Tensor.V).axes = _ from h.1.1.1.1] at k; exact List.mem_singleton.1 k ▸ m
  · exact List.eq_nil_iff_forall_not_mem.2 (by simp [mem_reads, h.1.2])
theorem makes_sparse (b : Bare A) {q} : Makes (sparse.V A q) fun a => ∃ y : Atom.V, a = y ∧ y.reads = [] ∧ Shows y A fun η => if q (index A η) then 1 else 0 := 
  (showsOn_marking b.sized).bind fun y h => .pure ⟨{ y with bulk := _ }, rfl, h.1.2, by simpa only [bare_eq b] using (h.shows b).bulk⟩

/-! ## Tokens and channels -/
variable [M : Outline]
def channelTail : Axes := [axis "d1" 2, axis "d2" 2, axis "d3" 2, axis "d4" 2, axis "d" 32]
instance zone9 : Names channelTail ["d1", "d2", "d3", "d4", "d"] := by unfold channelTail; infer_instance
theorem makes_streamChannels [Fact Sane] : Makes streamChannels.V fun A => A = boundedOf "d0" 16 :: channelTail ∧ Limit "d0" 16 := makes_bounded.bind fun _ h => .pure ⟨h.1 ▸ rfl, h.2⟩
/-- The sizes of the layers' batch. -/
class Classy (B : outParam Batch) : Prop where
  (cards : B.cards = M.cards ∧ M.cards = 8) (slots : B.slots = M.slots ∧ 1 < M.slots) (spans : B.spans = M.spans ∧ 1 < M.spans)
  (spanAxes : M.spanAxes = [span]) (channels : M.channels = boundedOf "d0" 16 :: channelTail) (wide : Limit "d0" 16)
attribute [instance] Classy.wide
variable {B : Batch} [S : Classy B]
include S
theorem Classy.position : position = [span, pos] := congrArg (· ++ [Model.pos]) S.spanAxes
instance zone10 : Names position ["span", "pos"] := by rw [S.position]; infer_instance
instance zone11 : Names tokens ["card", "slot", "span", "pos"] := by unfold tokens; infer_instance
instance zone12 : Names (Readable.bare channels) ["d0", "d1", "d2", "d3", "d4", "d"] := by rw [S.channels, channelTail]; infer_instance
instance classCard : Stands B.card [card] 0 := ⟨rfl, by simp [Batch.card, card, cardAxis, S.cards]⟩
instance classSlot : Stands B.slot [slot] 1 := ⟨rfl, by have := S.slots; simp [Batch.slot, slot, axis]; omega⟩
instance classSpan : Stands B.span [span] 2 := ⟨rfl, by have := S.spans; simp [Batch.span, span, axis]; omega⟩
theorem volume_channels : Readable.volume (Readable.bare channels) = 8192 := by rw [S.channels]; simp [channelTail, boundedOf, axis]
instance classChannel : Stands KL.Menu.channel (Readable.bare channels) 6 := ⟨rfl, volume_channels⟩
abbrev tokDict (B : Batch) : Dict := [(B.slot, [slot]), (B.card, [card]), (B.span, [span]), (Spec.pos, [pos])]
instance classSeats : Seats B where
  dict := tokDict B
  groups := [[card], [slot], position]
  listed := have x : Listed (tokDict B) _ _ := inferInstance
    ⟨x.vars, ⟨x.names.sub.trans (List.Sublist.map _ (by decide +kernel)), x.names.bare⟩, x.size⟩
  spells := S.position ▸ .one (by simp) (.one (by simp) (.two (A := [span]) (B := [pos]) (by simp) (by simp) .nil))
  axes := by simp [tokens]
  spans := ⟨by rw [S.spanAxes]; exact .cons_cons _ (List.nil_sublist _), by rw [S.spanAxes]; exact Names.bare⟩
instance (priority := high) zone13 : Listed (Seats.dict B) [1, 0, 2, 3] ["slot", "card", "span", "pos"] := inferInstanceAs (Listed (tokDict B) _ _)
theorem tok_axes : (Seats.dict B).axes.Perm tokens := by rw [tokens, S.position]; exact .swap ..
theorem covers_tok {more : List Axes} (nodup : A.Nodup) (p : A.Perm (tokens ++ more.flatten)) : Covers (Seats.groups B ++ more) A := by
  have q : (Seats.groups B ++ more).flatten.Perm A := by rw [List.flatten_append]; exact (Seats.axes.append_right _).trans p.symm
  exact ⟨q.nodup_iff.2 nodup, q.subset, fun _ m _ => q.symm.subset m⟩
omit S in
theorem spells_each {vs : List Var} (E : Dict) (e : vs = E.vars) (s : E ⊆ D) : Spells D (Nemotron.each vs) (E.map (·.2)) := by
  subst e; induction E with
  | nil => exact .nil
  | cons q E ih => exact .one (s (.head _)) (ih fun _ m => s (.tail _ m))
theorem spells_with {vs : List Var} (E : Dict) (e : vs = E.vars) (s : E ++ Seats.dict B ⊆ D) :
    Spells D (Nemotron.tok B vs) (Seats.groups B ++ E.map (·.2)) := (Seats.spells.mono fun _ m => s (List.mem_append_right _ m)).append
  (spells_each E e fun _ m => s (List.mem_append_left _ m))
instance zone14 : (zoneAt layer p).Marks channels := by
  have := marks_bounded (layer := layer) (p := p) (name := "d0") (mask := "d0") (n := 16); have := KindZone.marks (Z := zoneAt layer p) channelTail
  rw [S.channels]; exact inferInstanceAs ((zoneAt layer p).Marks ([boundedOf "d0" 16] ++ channelTail))
instance zone15 [KindZone Z] : Z.Marks tokens := KindZone.marks _
instance zone16 [KindZone Z] : Z.Marks position := KindZone.marks _
theorem Fit'.tokens [KindZone Z] {K : Masks} (s : ∀ e, Ok e → K.switch.val x.W e = if Z.up then 1 else 0)
    (no : ∀ q ∈ K.axes, 5 < q.1.name := by decide) : Fit' K Z x (Seats.dict B) := by
  have n (v : Var) (h : v.name ≤ 5) : K.find v = none := List.find?_eq_none.2 fun q m => by have := no q m; simp; omega
  exact .free (.free (.free (.free ⟨s, nofun⟩ (n _ (by decide)) (KindZone.all _)) (n _ (by simp [Batch.span])) (KindZone.all _)) (n _ (by simp [Batch.card])) (KindZone.all _))
    (n _ (by simp [Batch.slot])) (KindZone.all _)
theorem gate_channels [KindZone Z] [Z.Marks channels] (r : x.Reads KL.Menu.wide.name (.cycle "mask/d0" 1 16 512)) :
    Gate Z v (Readable.bare channels) ((Spec.Ex.leaf KL.Menu.wide.name [.on [v]]).val x.W) := by
  have : Z.Marks [boundedOf "d0" 16] := .sub (A := channels) (by simp [S.channels])
  rw [S.channels]; exact .cycle (A := []) (C := channelTail) (name := "d0") (mask := "d0") (n := 16) r ⟨rfl, rfl⟩ (KindZone.all _)
/-- The zone of the streams. -/
theorem inside_channels [Z.Marks channels] : Z.Inside (.of True channels) D := fun up => ⟨trivial, fun _ _ i lt h m ⟨w, k, e, c⟩ =>
  (Zone.Marks.same up w k i fun _ => by subst e; exact lt).1 (e ▸ h) m c⟩

/-! ## Kinds -/
omit S
def switchOf (m : Menu.View) (n : ℕ) : Mask := let s := m.switch.switch.get!; ⟨s!"{s.1}/{n}", n, { s.2 with step := 0 }, s⟩
def kindView (layer family kind : String) : Menu.View := let name := s!"{layer}/{family}/{kind}"; let m : Menu.View := ⟨name, maskNamed name 1, slot⟩
  { m with slot := { slot with masks := [switchOf m M.slots] } }
omit M in
def Up (layer family kind : String) : Prop := Lit s!"{layer}/{family}/{kind}" 0
omit M in
abbrev Switch (layer family kind : String) : Prop := Limit s!"{layer}/{family}/{kind}" 1
theorem makes_view [Fact Sane] : Makes (view.V layer family kind) fun m => m = kindView layer family kind ∧ Switch layer family kind := 
  makes_newMask.bind fun _ ⟨e, h, q⟩ => .pure (by subst e; exact ⟨rfl, h.2, q⟩)
omit M in
theorem switch_val [Switch layer family kind] (r : x.Reads k (.flat s!"mask/{s!"{layer}/{family}/{kind}"}" [1])) (e) :
    (Spec.Ex.leaf k [.num 0]).val x.W e = if Up layer family kind then 1 else 0 := 
  bit_val (x.small ..) ((r [0] (.cons one_pos .nil)).trans (Limit.word one_pos))
/-- The kind m is on if the zone is. -/
class Inner (Z : Zone) (m : Menu.View) : Prop extends KindZone Z where
  (bare : { m.slot with masks := [] } = slot) (marks : Z.Marks [m.slot])
  switch : ∀ n, (switchOf m n).Fits n ∧ (Z.up → ∀ i, (switchOf m n).On i)
/-- And only then. -/
class Kinded (Z : Zone) (m : Menu.View) : Prop extends Inner Z m where
  switched : Z.Switched [m.slot]
attribute [instance] Inner.marks
/-- A weight's axes: the first with a bound, or else the first, takes the switch. -/
def laidOn (m : Menu.View) (A : Axes) : Axes := let i := (A.findIdx? (·.masks ≠ [])).getD 0
  A.set i { A[i]! with masks := A[i]!.masks ++ [switchOf m A[i]!.size] }
def kindShape (m : Menu.View) (path : String) (rows columns : Axes) (bytes : ℕ) : Model.Shape :=
  ⟨path, (laidOn m (rows ++ columns)).take rows.length, (laidOn m (rows ++ columns)).drop rows.length, 8 * bytes⟩
variable {m m' : Menu.View}
theorem shape_eq {path rows columns bytes} : Menu.View.shape.V m path rows columns bytes = pure (kindShape m path rows columns bytes) := rfl
@[simp] theorem bare_laidOn : Readable.bare (laidOn m A) = Readable.bare A := List.ext_getElem (by simp [laidOn]) fun j _ lt => by
  simp only [laidOn, Readable.bare, List.getElem_map, List.getElem_set]; split; swap; · rfl
  subst j; rw [getElem!_pos A _ (by simpa using lt)]
theorem mem_laidOn {w} (k : w ∈ laidOn m A) : w ∈ A ∨ ∃ u ∈ A, w = { u with masks := u.masks ++ [switchOf m u.size] } ∧
    (u.masks ≠ [] ∨ u ∈ A.head? ∧ ∀ a ∈ A, a.masks = []) := by
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem k
  simp only [laidOn, List.getElem_set, List.length_set] at lt ⊢; split; swap; · exact .inl (List.getElem_mem _)
  subst j; refine .inr ⟨_, List.getElem_mem lt, by rw [getElem!_pos A _ lt], ?_⟩
  generalize e : A.findIdx? _ = o at lt; cases o with
  | none => exact .inr ⟨by cases A; exacts [(nomatch lt), rfl], by simpa using List.findIdx?_eq_none_iff.1 e⟩
  | some i => obtain ⟨_, q, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e; exact .inl (by simpa using q)
theorem Zone.Marks.each (h : ∀ u ∈ A, Z.Marks [u]) : Z.Marks A :=
  ⟨⟨⟨fun u k => (h u k).sized.1.1 u (.head _), fun u k => (h u k).sized.1.2 u (.head _)⟩, fun u k => (h u k).sized.2 u (.head _)⟩,
    fun o u k => (h u k).same o u (.head _)⟩
theorem marks_laidOn [Inner Z m] [Z.Marks A] (big : (∃ a ∈ A, a.masks ≠ []) ∨ ∀ a ∈ A.head?, 1 < a.size) : Z.Marks (laidOn m A) := .each fun w k => by
  have one u (j : u ∈ A) : Z.Marks [u] := .sub (A := A) (by simpa)
  obtain j | ⟨u, j, rfl, c⟩ := mem_laidOn k; · exact one w j
  have := one u j; refine .switch ?_ (Inner.switch (Z := Z) _).1 fun o i _ => (Inner.switch _).2 o i
  exact c.elim ((Zone.Marks.sized Z).2 u j).resolve_right fun c => big.elim (fun ⟨a, b, d⟩ => (d (c.2 a b)).elim) (· u c.1)
theorem switch_on {i} : (switchOf m n).On i ↔ (switchOf m 0).On 0 := by simp [switchOf, Mask.On, maskValue]
theorem alive_laidOn {η} (ne : A ≠ []) (h : Alive (laidOn m A) η) : (switchOf m 0).On 0 := by
  refine switch_on.1 (h _ (List.mem_set ?_ _) _ (List.mem_append_right _ (.head _)))
  cases e : A.findIdx? _ with
  | none => exact List.length_pos_iff.2 ne
  | some i => exact (List.findIdx?_eq_some_iff_getElem.1 e).1
theorem switch_kindView : (switchOf (kindView layer family kind) n).On 0 ↔ Up layer family kind := by simp [switchOf, kindView, maskNamed, Up, Lit, Mask.On, maskValue]
theorem slot_free : slot.name ∉ limited := show "slot" ∉ _ by decide +kernel
theorem Inner.size [h : Inner Z m] : m.slot.size = M.slots := congrArg (·.size) h.bare
theorem Inner.renamed [h : Inner Z m] (name) : Inner Z { m with name } := { h with }
theorem Kinded.renamed [h : Kinded Z m] (name) : Kinded Z { m with name } := { h with }
instance zone17 [h : Inner Z m] : Inner (Z.and p) m := { h with marks := inferInstance, switch n := (h.switch n).imp_right fun k u => k u.1 }
instance zone18 [h : Inner Z m] : Inner (Z.without l) m := { h with
  free v k i _ := h.free v k i
  marks := ⟨h.marks.sized, fun u => List.forall_mem_singleton.2 fun i lt => .trans (by
    have := h.free slot slot_free i; rw [h.bare]; exact iff_of_true (fun _ => this) this) (h.marks.same u _ (.head _) i lt)⟩ }
instance zone19 [h : Kinded Z m] : Kinded (Z.without l) m := ⟨h.switched⟩
include S
theorem inner_view [KindZone Z] [Switch layer family kind] (h : Z.up → Up layer family kind) : Inner Z (kindView layer family kind) := 
  have s n : (switchOf (kindView layer family kind) n).Fits n ∧ (Z.up → ∀ i, (switchOf (kindView layer family kind) n).On i) :=
    ⟨(Mask.Fits.switched Limit.fits one_pos rfl).1, fun u _ => switch_on.2 (switch_kindView.2 (h u))⟩
  have := KindZone.marks (Z := Z) [slot]
  { bare := rfl, switch := s, marks := .switch (u := slot) S.slots.2 (s _).1 fun u i _ => (s _).2 u i }
theorem kinded_view [KindZone Z] [Switch layer family kind] (h : Z.up ↔ Up layer family kind) : Kinded Z (kindView layer family kind) := 
  { inner_view h.1 with switched _ _ a := h.2 (switch_kindView.1 (switch_on.1 (a _ (.head _) _ (.head _)))) }
instance zone20 {place} [Switch layer family kind] : Kinded (zoneAt place (Up layer family kind)) (kindView layer family kind) := kinded_view .rfl
theorem Inner.big [h : Inner Z m] : m.slot.name = "slot" ∧ 1 < m.slot.size := ⟨congrArg (·.name) h.bare, (congrArg (·.size) h.bare).symm ▸ S.slots.2⟩
section
variable [I : Inner Z m]
include I
theorem Inner.tokens : Readable.bare m.tokens = tokens := by
  rw [Menu.View.tokens, Model.tokens, ← I.bare, ← bare_eq (Names.bare (A := position))]; simp [Readable.bare, card, cardAxis]
instance zone21 : Z.Marks m.tokens := have := KindZone.marks (Z := Z) [card]; inferInstanceAs (Z.Marks ([card] ++ ([m.slot] ++ position)))
theorem lights_tokens [Z.Marks A] (s : ∀ u ∈ Readable.bare A, u ∈ D.axes ∨ ∀ i, Z.live u i) : Z.Lights D (Bounds' (m.tokens ++ A)) := 
  Zone.lights fun u k => by rw [bare_append, Inner.tokens (Z := Z)] at k; exact (List.mem_append.1 k).elim (.inr <| KindZone.all _ (by decide +kernel) u ·) (s u)
/-- A stored tensor on tokens T of any kind. -/
theorem own_axes {T} (b : Bordered u (T ++ A)) (t : T = tokens ∨ ∃ m' : Menu.View, T = m'.tokens ∧ m'.slot.name = "slot")
    (other : ∀ w ∈ A, w.name ≠ "slot") : replaced (Atom.sized.V u) [m.slot] = m.tokens ++ A := by
    have n := (Inner.big (Z := Z) (m := m)).1
    have k : replaced A [m.slot] = A := (List.map_congr_left fun w j => by simp [n, (other w j).symm]).trans (List.map_id _)
    rw [b.2.1, replaced, List.map_append, ← replaced, ← replaced, k]
    obtain rfl | ⟨m', rfl, n'⟩ := t <;> simp [replaced, Model.tokens, Menu.View.tokens, S.position, card, cardAxis, slot, span, Model.pos, axis, *]
theorem makes_own' : Makes (Menu.View.own.V m u) fun y => ∀ T A, Bordered u (T ++ A) → (u : Tensor.V).Fair → (T = tokens ∨ ∃ m' : Menu.View, T = m'.tokens ∧ m'.slot.name = "slot") →
    (∀ w ∈ A, w.name ≠ "slot") → Stores y (m.tokens ++ A) u := by
  by_cases G : (u : Tensor.V).Fair
  · exact fun _ => (gives_localTo (fair_atom.1 G).1.fine.masks I.marks.sized.1.1).mono fun _ _ _ k _ _ b _ t o => own_axes (Z := Z) (m := m) b t o ▸ ⟨k.1, k.2.2⟩
  · exact .bind .require fun _ _ _ => gives_numbered.mono fun _ _ _ _ _ _ _ g => (G g).elim
theorem makes_own {T} (b : Bordered u (T ++ A)) (G : (u : Tensor.V).Fair) (t : T = tokens ∨ ∃ m' : Menu.View, T = m'.tokens ∧ m'.slot.name = "slot")
    (other : ∀ w ∈ A, w.name ≠ "slot") : Makes (Menu.View.own.V m u) (Stores · (m.tokens ++ A) u) := (makes_own' (Z := Z)).mono fun _ h => h T A b G t other
theorem here_axes (G : a.Fair) (s : ∀ u ∈ a.axes, u.name = "slot" → u = slot) : let L := (Tensor.sized.V a false).map fun u => if u.name = "slot" then m.slot else u
    Readable.bare L = a.axes ∧ Fitted L := by
  refine ⟨.trans ?_ (G.bare (all := false)), List.forall_mem_map.2 fun u k => ?_⟩
  · rw [Readable.bare, List.map_map]; refine List.map_congr_left fun u k => ?_
    dsimp only [comp]; split; exacts [I.bare.trans (s _ (G.bare ▸ mem_bare k) ‹_›).symm, rfl]
  · split; exacts [I.marks.sized.1.1 _ (.head _), G.fitted u k]
theorem slot_on (up : Z.up) : ∀ q ∈ m.slot.masks, ∀ i < M.slots, q.On i := fun q k i lt =>
  (I.marks.same up _ (.head _) i fun _ => (congrArg (·.size) I.bare).symm ▸ lt).1 (I.bare ▸ I.free slot slot_free i) q k
theorem val_here {θ φ} (h : Val a θ φ) (s : ∀ u ∈ a.axes, u.name = "slot" → u = slot) : Val (Menu.View.here.V m a) θ fun η =>
    ind (Alive (many ((Tensor.sized.V a false).map fun u => if u.name = "slot" then m.slot else u)) η) * φ η := by
  have := here_axes (Z := Z) (m := m) h.1 s; unfold Menu.View.here.V; split
  · exact h.congr fun η r => by rw [← h.sum r, (List.isEmpty_iff (l := a.terms)).1 ‹_›]; simp
  · exact h.named (this.1 ▸ h.1.axes) this.2 fun _ k _ => this.1 ▸ k
theorem Zoned.here (h : Eqs Z x D a f) (o : Z.Lights D fun u q => u.name ≠ "slot" ∧ a.Shares u q) (s : ∀ u ∈ a.axes, u.name = "slot" → u = slot) :
    Zoned Z x D (Menu.View.here.V m a) f := by
  have := here_axes (Z := Z) (m := m) h.1 s; unfold Menu.View.here.V; split
  · exact ⟨h, fun _ _ _ ⟨_, _, k, _⟩ => by simp [List.isEmpty_iff.1 ‹_›] at k⟩
  refine h.named (this.1 ▸ h.1.axes) this.2 (fun _ k _ => this.1 ▸ k) ?_
  rintro up _ q ⟨_, k, rfl, c⟩ i lt z; obtain ⟨w, j, rfl⟩ := List.mem_map.1 k
  split at c <;> rename_i e <;> simp only [e, if_true, if_false] at lt z
  exacts [slot_on up q c i (lt.trans_eq I.size), o up { w with masks := [] } q ⟨e, h.1.bounds.1 ⟨w, j, rfl, c⟩⟩ i lt z]
theorem axes_here (G : a.Fair) (s : ∀ u ∈ a.axes, u.name = "slot" → u = slot) : (Menu.View.here.V m a).axes = a.axes := by
  unfold Menu.View.here.V; split; exacts [rfl, (here_axes (Z := Z) G s).1]
theorem Off.here {P} (h : Off x a P) (s : ∀ u ∈ a.axes, u.name = "slot" → u = slot) : Off x (Menu.View.here.V m a) P := 
  have k := val_here (Z := Z) (m := m) (.self (θ := x.θ) h.1) s; ⟨k.1, fun η r q => (k.2 η r).trans (mul_eq_zero_of_right _ (h.2 η r q))⟩
theorem showsOn_on : ∃ y : Atom.V, Menu.View.on.V m = y ∧ ShowsOn y [m.slot] fun _ => 1 := 
  ⟨_, rfl, showsOn_ones I.marks.sized.1 (zero_lt_one.trans (Inner.big (Z := Z)).2) (by decide) (.inr (Inner.big (Z := Z)).2)⟩
end
variable [Kinded Z m]
/-- With the masks of a second kind. -/
theorem Kinded.both [J : Inner Z m'] : Kinded Z { m with slot.masks := m.slot.masks ++ m'.slot.masks } :=
  have I : Kinded Z m := ‹_›; have e : m'.slot.size = m.slot.size := (congrArg (·.size) J.bare).trans (congrArg (·.size) I.bare).symm
  { I with
    switched η r a := I.switched η r (List.forall_mem_singleton.2 fun q k => a _ (.head _) q (List.mem_append_left _ k))
    marks := ⟨⟨⟨List.forall_mem_singleton.2 (List.forall_mem_append.2 ⟨I.marks.sized.1.1 _ (.head _), e ▸ J.marks.sized.1.1 _ (.head _)⟩),
      List.forall_mem_singleton.2 (I.marks.sized.1.2 m.slot (.head _))⟩, List.forall_mem_singleton.2 (.inl I.big.2)⟩,
      fun u => List.forall_mem_singleton.2 fun i lt => (I.marks.same u _ (.head _) i lt).trans (List.forall_mem_append.trans (and_iff_left fun q k =>
        slot_on u q k i ((lt (zero_lt_one.trans I.big.2)).trans_eq I.size))).symm⟩ }
theorem spans_tokens [Z.Marks A] (s : ∀ u, (u ∈ Readable.bare A ↔ u ∈ D.axes) ∨ ∀ i, Z.live u i) : Z.Spans D (m.tokens ++ A) := 
  Zone.spans ((Kinded.switched (m := m)).mono (by simp [Menu.View.tokens])) fun u => by
    rw [bare_append, Inner.tokens (Z := Z), List.mem_append]
    by_cases k : u ∈ tokens; exacts [.inr (KindZone.all _ (by decide +kernel) u k), by simpa [k] using s u]
/-- For the axes of a table or a stored tensor of the kind, in any order. -/
theorem spans_kind [Z.Marks A] (E : Dict) (p : (Readable.bare A).Perm E.axes) (q : C.Perm (m.tokens ++ A)) : Z.Spans (E ++ Seats.dict B) C := by
  have : Z.Marks C := .sub q.subset
  refine Zone.spans_perm ((Kinded.switched (m := m)).mono fun _ k => q.symm.subset (by simp_all [Menu.View.tokens])) ((q.map _).trans ?_)
  rw [← Readable.bare, bare_append, Inner.tokens (Z := Z), Dict.axes, List.flatMap_append]
  exact List.perm_append_comm.trans (p.append tok_axes.symm)
theorem Off.here' (G : a.Fair) (s : slot ∈ a.axes ∧ ∀ u ∈ a.axes, u.name = "slot" → u = slot) : Off x (Menu.View.here.V m a) fun _ => ¬Z.up := by
  have k := val_here (Z := Z) (m := m) (.self (θ := x.θ) G) s.2
  refine ⟨k.1, fun η r q => (k.2 η r).trans (mul_eq_zero_of_left (ind_neg fun l => q (Kinded.switched (m := m) η r (l.sub ?_))) _)⟩
  obtain ⟨w, j, e⟩ := List.mem_map.1 (G.bare (all := false) ▸ s.1)
  simpa [many, (Inner.big (Z := Z) (m := m)).2] using ⟨w, j, (absurd (congrArg (·.name) e) ·)⟩
theorem Eqs.on {Y} {γ : Env → ℤ} (s : ∀ e, Ok e → γ e = if Z.up then 1 else 0) : Eqs Y x D (Menu.View.on.V m) γ := by
  obtain ⟨y, e, h⟩ := showsOn_on (Z := Z) (m := m)
  refine e ▸ ⟨(h.2 0).1, fun η d k _ => ((h.2 _).2 η k.range).trans ?_⟩
  beta_reduce; rw [s d k.ok, mul_one, show Alive _ η = Z.up from propext ⟨Kinded.switched η k.range, fun u => ?_⟩, ind]; · split <;> simp
  exact (Zone.Marks.along u k.range).1 (List.forall_mem_singleton.2 (by dsimp only; rw [Inner.bare Z]; exact KindZone.free slot slot_free _))
omit [Kinded Z m] in
theorem Does.streamTable [Booked] (k) {T} (t : Fitted T ∧ T.head? = some card) : Does (streamTable.V name T) fun t l => l = [.table t k g] ∧ Coded t T := by
  obtain _ | ⟨_, T⟩ := T <;> cases t.2
  have F : Fitted channels := (Zone.Marks.sized (zoneAt "" True)).1.1
  unfold streamTable.V
  refine (Does.tableOn k g ?_ ?_).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.1.trans ?_⟩ <;> simp only [S.channels] at F ⊢
  · exact (fitted_append.2 ⟨t.1, F⟩).sub (by simp [channelTail])
  · exact List.forall_mem_singleton.2 rfl
  · simp [channelTail]
end Readable.Direct
