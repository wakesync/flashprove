-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Requests that share slots. -/
import Direct.Twins.Sharing
import Direct.Seating
import Direct.SeatedAlone
import KL.BridgePacked
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Function
open Finset hiding card
section
variable [Setting] [M : Outline] {θ : Tabs F} {a : Tensor.V} {y : Atom.V} {f : Place → F} {A : Axes} {η : Place} {τ : ℕ → ℕ → ℕ → ℕ}

theorem newName_one (u v : Axis) : η ∘ newName [u] [v] = update η u (η v) := by
  funext w; by_cases e : w = u <;> simp [newName, e, beq_false_of_ne]
def entryAxis := spanAxis s!"entry{M.spans}"
def listedAxis := spanAxis s!"listed_span{M.spans}"
instance [S : Slotted] : Name entryAxis "entry" := ⟨by
  have n : "entry" ++ toString M.spans ≠ "entry" ++ "0" := fun e => S.spans.ne' (Nat.repr_injective (n := 0) ((String.append_right_inj "entry").1 e))
  show stem ("entry" ++ toString M.spans) = _; simp [stem]; exact (absurd · n), rfl, rfl⟩
instance : Name listedAxis "listed_span" := .of_stem "listed_span" _ fun s => by
  unfold stem; rw [String.toList_append, show "listed_span".toList = ['l', 'i', 's', 't', 'e', 'd', '_', 's', 'p', 'a', 'n'] by decide +kernel]; simp
instance (priority := low) {s} : Name (spanAxis s) s := ⟨rfl, rfl, rfl⟩
theorem Name.ne (u v : Axis) {s t} [x : Name u s] [z : Name v t] (h : stem s ≠ stem t := by decide +kernel) : u ≠ v :=
  fun e => h (x.same ▸ z.same ▸ e ▸ rfl)
/-- A span other than the token's. -/
structure Other (u : Axis) : Prop where
  (size : u.size = M.spans) (bare : Bare [u]) (card : card ≠ u) (slot : slot ≠ u) (span : span ≠ u)
theorem Other.of (u) {s} [Name u s] (size : u.size = M.spans := by rfl)
    (h : stem "card" ≠ stem s ∧ stem "slot" ≠ stem s ∧ stem "span" ≠ stem s := by decide +kernel) : Other u :=
  ⟨size, Names.bare, Name.ne _ _ h.1, Name.ne _ _ h.2.1, Name.ne _ _ h.2.2⟩
abbrev target (τ : ℕ → ℕ → ℕ → ℕ) (η : Place) := τ (η card) (η slot) (η span)
/-- y leads from each span of a slot to one that isn't later. -/
structure LeadsTo (y : Atom.V) (τ : ℕ → ℕ → ℕ → ℕ) : Prop where
  shows : Shows y (spans ++ [entryAxis]) fun η => if η entryAxis = target τ η then 1 else 0
  le : ∀ a s j, τ a s j ≤ j
  plain : y.reads = [] ∧ ∃ e, y.kind = .map 3 e
variable [S : Slotted]
theorem LeadsTo.onto (h : LeadsTo y τ) {u} (o : Other u) : Has (Sharing.onto.V y u) θ fun η => if η u = target τ η then 1 else 0 := by
  have e := Other.of entryAxis
  have := (h.shows.2 θ).rename (A := [entryAxis]) (B := [u]) Names.bare o.bare (by simp [o.size, e.size])
  simp only [newName_one] at this
  simpa [Sharing.onto.V, h.shows.1, spans, target, e.card, e.slot, e.span] using this
theorem LeadsTo.lt (h : LeadsTo y τ) (r : InRange η) : target τ η < M.spans := (h.le ..).trans_lt (r span S.spans)
theorem LeadsTo.read' (h : LeadsTo y τ) {φ} (z : Has a θ φ) (n : ∀ v ∈ a.axes, stem v.name ≠ stem "listed_span") :
    Has (Sharing.read.V y a) θ fun η => φ (update η span (target τ η)) := by
  have o := Other.of listedAxis
  have := ((h.onto o).mul (z.rename (A := [span]) (B := [listedAxis]) Names.bare o.bare (by simp; rfl))).summed (List.nodup_singleton _) o.bare
  refine ⟨this.1, fun η r => (this.2 η r).trans ?_⟩
  have lt := h.lt r
  simp only [sumOn, newName_one, target, update_self, update_of_ne o.card, update_of_ne o.slot, update_of_ne o.span, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_range, o.size, lt, if_true]
  rw [← z.2 _ ((r.update lt).update lt), ← z.2 _ (r.update lt)]
  refine z.1.val_congr fun v m => ?_
  have : v ≠ listedAxis := fun e => n v m (e ▸ Name.same)
  by_cases e : v = span <;> simp [e, this]
theorem LeadsTo.read (h : LeadsTo y τ) {z φ} (s : Shows z A φ) (n : ∀ v ∈ A, stem v.name ≠ stem "listed_span") :
    Has (Sharing.read.V y z) θ fun η => φ (update η span (target τ η)) := h.read' (s.2 θ) (s.1 ▸ n)
omit M S in
theorem makes_map' {B} (b : Bare (A ++ B)) {v : ℕ → ℕ} (k : y.axes = A ++ B ∧ y.parts = [] ∧ (∀ m ∈ y.masks, m = []) ∧ y.beside = [] ∧
    y.onLimb = none ∧ y.reach = 92) {e} (m : y.kind = .map A.length e)
    (h : Proper (A ++ B) → ∀ η, InRange η → e ((A ++ B).map η) = if index B η = v (index A η) then 1 else 0) :
    Makes (Atom.numbered.V y) fun z => (z.reads = y.reads ∧ z.kind = y.kind) ∧
      Shows z (A ++ B) fun η => if index B η = v (index A η) then 1 else 0 := fun _ =>
  gives_numbered.mono fun _ _ _ ⟨id, _, l, u⟩ => by
    obtain ⟨k, k1, k2, k4, k5, k6⟩ := k; have p : Proper y.axes := ⟨l.1, k ▸ b, l.2.1⟩; have z := unmasked_masked (A := y.axes) k2
    subst u
    exact ⟨⟨rfl, rfl⟩, k, fun θ => Has.atom p rfl (fun w => ⟨p.1, w, z.fitted, k5, k6.le, fun z => absurd k1 z,
      fun θ θ' _ => funext fun _ => by simp only [atom_val_eq, m, Kind.V.val], by simp only [m, k]; exact oneHot_index (k ▸ p) (h (k ▸ p)),
      fun _ => by funext c is; simp only [Atom.V.core, m, atom_val_eq], nofun⟩) (by simp [k1]) ⟨k4, z⟩
      fun η r => by rw [← h (k ▸ p) η r, ← k]; simp only [m]; rfl⟩
omit S in
theorem makes_once' (b : Bare A) : Makes (Sharing.once.V a A) fun y => (y.axes = A ∧ y.reads = []) ∧ ∀ f, (∀ θ, Val a θ f) → Shows y A f := fun _ =>
  .bind .require fun _ _ _ k => gives_numbered.mono fun y _ _ ⟨id, _, l, e⟩ => by
    simp only [Atom.laid.V, b.unmasked.bare, within, decide_eq_true_eq, List.all_eq_true] at k l e
    have p : Proper A := ⟨l.1, b, l.2.1⟩
    have z : Unmasked (masked A (A.map (·.masks))) := unmasked_masked (List.forall_mem_map.2 fun v m => (b v m).2)
    refine e ▸ ⟨⟨rfl, rfl⟩, fun f h => ⟨rfl, fun θ => Has.atom p rfl (fun u => ⟨p.1, u, z.fitted, rfl, le_rfl,
      fun _ θ η _ => ?_, fun θ θ' _ => ?_, trivial, fun _ => ?_, nofun⟩) (h θ).1.terms ⟨rfl, z⟩
      fun η r => (h θ).sumVal b (fun v m _ => k.2 v m) r⟩⟩
    · exact atom_val_eq.trans (congrArg₂ _ ((ind_pos z.opened).trans (ind_pos (Unmasked.alive z).many).symm) sumVal_assign)
    · funext is; simp only [atom_val_eq, Kind.V.val]; exact congrArg _ ((h θ).1.sumVal_reads (by simp [k.1]))
    · funext c is; simp only [Atom.V.core, atom_val_eq]
omit S in
theorem makes_once (h : ∀ θ, Has a θ f) (b : Bare A) : Makes (Sharing.once.V a A) (Shows · A f) :=
  (makes_once' b).mono fun _ k => k.2 f fun θ => (h θ).val

variable [Packing] (L : Starts)
/-- The maps of the layout L. -/
structure LaidOut (Y : Sharing.V) : Prop where
  first : LeadsTo Y.first (slotBatch.first L)
  depth : LeadsTo Y.depth fun a s j => j - slotBatch.first L a s j
  listed : ∀ a < M.cards, ∀ s < M.slots, ∀ j < M.spans, ∀ i < M.spans, Y.listed [flat.V spans [a, s, j], i] = if i = slotBatch.first L a s j then 1 else 0
/-- The batch's layout lists the first spans of L. -/
def SpansListed : Prop := ∀ r < Readable.volume spans,
  (Setting.layout false).getD r 0 = slotBatch.first L (r / M.spans / M.slots) (r / M.spans % M.slots) (r % M.spans)
variable {L} {Y : Sharing.V}
theorem slot_digits {a s j} (hs : s < M.slots) (hj : j < M.spans) : let r := M.slots * M.spans * a + (M.spans * s + j)
    r / M.spans / M.slots = a ∧ r / M.spans % M.slots = s ∧ r % M.spans = j := by
  rw [show M.slots * M.spans * a + (M.spans * s + j) = M.spans * (M.slots * a + s) + j by ring]
  simp [Nat.mul_add_div S.spans, Nat.mul_add_div S.slots, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, hs, hj]
theorem makes_sharing (h : SpansListed L) : Makes sharing.V (LaidOut L) := by
  refine (makes_given_pick (l := Setting.layout false)).bind fun y k => ?_
  replace h r x i z := (k r x i z).trans (by rw [h r x])
  generalize e : (fun r => slotBatch.first L (r / M.spans / M.slots) (r / M.spans % M.slots) (r % M.spans)) = v
  simp only [congrFun e] at h
  have lt r : v r < M.spans := e ▸ Batch.first_le.trans_lt (Nat.mod_lt _ S.spans)
  have one r (m : r < Readable.volume spans) k (g : ℕ → ℕ) : ∑ i ∈ range M.spans, ∑ b ∈ range k, (if i = g b then (1 : F) else 0) * y [r, i] =
      ∑ b ∈ range k, if v r = g b then 1 else 0 := by
    rw [sum_congr rfl fun i x => by rw [h r m i (mem_range.1 x)]]; simp [lt]
  have at' {η} (r : InRange η) := slot_digits (a := η card) (r slot S.slots) (r span S.spans)
  have ix η : index spans η = M.slots * M.spans * η card + (M.spans * η slot + η span) := by simp [spans, index]; rfl
  have map (w : ℕ → ℕ) (test : List ℕ → ℕ → F) (t : ∀ η, InRange η → test ((spans ++ [entryAxis]).map η) (v (index spans η)) =
      if η entryAxis = w (index spans η) then 1 else 0) {up low : Values}
      (u : ∀ r < Readable.volume spans, ∀ a < ceilDiv M.spans 8, up [r, a] = ∑ b ∈ range 8, if v r = 8 * a + b then 1 else 0)
      (l : ∀ r < Readable.volume spans, ∀ b < 8, low [r, b] = ∑ a ∈ range (ceilDiv M.spans 8), if v r = 8 * a + b then 1 else 0)
      (p : Proper (spans ++ [entryAxis])) η (r : InRange η) : let i := (spans ++ [entryAxis]).map η
      ∑ a ∈ range (ceilDiv M.spans 8), ∑ b ∈ range 8, test i (8 * a + b) * up [flat.V spans i, a] * low [flat.V spans i, b] =
        if index [entryAxis] η = w (index spans η) then 1 else 0 := by
    have q := index_lt (A := spans) r (by have := p.volume_pos; rw [volume_append] at this; exact Nat.pos_of_mul_pos_right this)
    have := lt (index spans η); have hi : v (index spans η) / 8 < ceilDiv M.spans 8 := by unfold ceilDiv; omega
    have lo := Nat.mod_lt (v (index spans η)) (show 0 < 8 by decide)
    simp only [List.map_append, flat_map, index_one, ← t η r]
    rw [sum_eq_single_of_mem _ (mem_range.2 hi) fun a m n => sum_eq_zero fun b _ => by
        rw [u _ q a (mem_range.1 m), sum_eq_zero fun c k => if_neg (by have := mem_range.1 k; omega), mul_zero, zero_mul],
      sum_eq_single_of_mem _ (mem_range.2 lo) fun b m n => by
        rw [l _ q b (mem_range.1 m), sum_eq_zero fun c k => if_neg (by have := mem_range.1 m; omega), mul_zero],
      u _ q _ hi, l _ q _ lo, sum_eq_single_of_mem _ (mem_range.2 lo) fun c k n => if_neg (by omega),
      sum_eq_single_of_mem _ (mem_range.2 hi) fun c k n => if_neg (by omega)]
    simp [Nat.div_add_mod]
  have b : Bare (spans ++ [entryAxis]) := by unfold spans; exact Names.bare
  have box {r a n k} (x : r < n) (z : a < k) : In [r, a] (tops [n, k]) := .cons (Nat.le_sub_one_of_lt x) (.cons (Nat.le_sub_one_of_lt z) .nil)
  refine Makes.bind (.pure (Q := fun up : LeafV => ∀ r < _, ∀ a < _, up [r, a] = ∑ b ∈ range 8, if v r = 8 * a + b then 1 else 0)
      fun r x a z => (if_pos (box x z)).trans (one r x _ (8 * a + ·)))
    fun up u => Makes.bind (.pure (Q := (up = ·)) rfl) fun _ eu => eu ▸ Makes.bind
      (.pure (Q := fun low : LeafV => ∀ r < _, ∀ a < _, low [r, a] = ∑ b ∈ range (ceilDiv M.spans 8), if v r = 8 * b + a then 1 else 0)
      fun r x a z => (if_pos (box x z)).trans (one r x _ (8 * · + a)))
    fun low l => Makes.bind (.pure (Q := (low = ·)) rfl) fun _ el => el ▸ ?_
  refine Makes.bind (makes_map' b ?_ (by rfl) (map v (fun i b => if i[3]! = b then 1 else 0) (fun η r => rfl) u l)) fun first s => ?_
  · exact ⟨rfl, rfl, nofun, rfl, rfl, rfl⟩
  refine Makes.bind (makes_map' b (v := fun r => r % M.spans - v r) ?f (by rfl)
    (map (fun r => r % M.spans - v r) (fun i b => if i[2]! = b + i[3]! then 1 else 0) (fun η r => ?_) u l))
    fun depth t => .pure ⟨⟨s.2.of fun _ η r => ?_, fun _ _ _ => Batch.first_le, s.1.1, _, s.1.2⟩,
      ⟨t.2.of fun _ η r => ?_, fun _ _ _ => Nat.sub_le .., t.1.1, _, t.1.2⟩, fun a x s z j k i m => ?_⟩
  case f => exact ⟨rfl, rfl, nofun, rfl, rfl, rfl⟩
  · have : v (index spans η) ≤ η span := by rw [← e, ix]; simp only [at' r]; exact Batch.first_le
    show (if η span = _ + η entryAxis then _ else _) = _
    rw [ix, (at' r).2.2, ← ix]; exact if_congr (by omega) rfl rfl
  · simp only [← e, ix, at' r, index_one]
  · simp only [← e, ix, at' r, index_one]
  · rw [show flat.V spans [a, s, j] = M.slots * M.spans * a + (M.spans * s + j) by
      show M.spans * (M.slots * (M.cards * 0 + a) + s) + j = _; ring, h _ _ i m, ← e]
    · simp only [slot_digits z k]
    · show _ < M.cards * (M.slots * (M.spans * 1)); nlinarith [Nat.mul_le_mul_left (M.slots * M.spans) x, Nat.mul_le_mul_left M.spans z]
theorem LaidOut.placing (h : LaidOut L Y) : Placing L (Sharing.seating.V Y) := by
  have apart : ∀ v ∈ position, stem v.name ≠ stem "listed_span" := fun v m e =>
    absurd ((Names.sub (A := position)).subset (List.mem_map_of_mem m)) (by rw [e]; decide +kernel)
  refine ⟨fun s n _ => h.depth.read s n, fun s => (makes_once (fun _ => h.depth.read s apart) ?_).bind fun _ t => .pure t.2, fun {y ψ n} s => ?_⟩
  · unfold tokens; exact Names.bare
  refine Makes.bind (Makes.bind (makes_marking Names.bare) fun z t => makes_once (fun θ => ?_) Names.bare) fun _ t => .pure t.2
  have k := Other.of (axis "keyspan" M.spans)
  have := ((s.2 θ).mul (h.first.read t (by simp only [List.forall_mem_cons, span, axis]; simp; decide +kernel))).summed
    (A := [span, axis "keyspan" M.spans]) (Names.nodup _) Names.bare
  refine ⟨this.1, fun η r => (this.2 η r).trans (sumOn_congr r fun ξ q _ => ?_)⟩
  have lt : ξ (axis "keyspan" M.spans) < M.spans := q _ S.spans
  simp [index, k.span.symm, k.size, Nat.mul_add_div S.spans, Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt]; rfl
theorem LaidOut.total (h : LaidOut L Y) : Makes (Sharing.total.V Y a) fun b => ∀ θ f, Has a θ f → Has b θ fun η => ∑ j ∈ range M.spans,
    if slotBatch.first L (η card) (η slot) j = firstSpan L η then f (update (update η (spanAxis "other_span") j) span j) else 0 := by
  have o := Other.of (spanAxis "other_span"); have w := Other.of (spanAxis "listed_span")
  have ne := Name.ne (spanAxis "other_span") (spanAxis "listed_span"); have c := Name.ne card span; have s := Name.ne slot span
  have size : ∀ p ∈ [span].zip [spanAxis "other_span"], p.1.size = p.2.size := by simp; rfl
  refine Makes.bind (Makes.bind (makes_once (fun θ => ((h.first.onto w).mul ((h.first.onto w).rename Names.bare o.bare size)).summed (List.nodup_singleton _) w.bare)
    (by unfold spans; exact Names.bare)) fun z t => .pure (Q := (∀ θ, Has · θ _)) t.2) fun z t => .pure fun θ f u => ?_
  have := ((t θ).mul (u.rename Names.bare o.bare size)).summed (List.nodup_singleton _) o.bare
  refine ⟨this.1, fun η r => (this.2 η r).trans (sum_congr rfl fun j m => ?_)⟩
  have : slotBatch.first L (η card) (η slot) j < M.spans := Batch.first_le.trans_lt (mem_range.1 m)
  simp only [sumOn, newName_one]
  simp [target, o.card, o.slot, o.span, w.card, w.slot, w.span, w.span.symm, ne, c, s, w.size, this]; rfl
theorem LaidOut.seated {E} [I : InSlots E] (h : LaidOut L Y) : Seated E (Sharing.seating.V Y) L := by
  have ne := Name.ne Model.pos span
  have at' {D η e} (m : Match (D ++ rowDict E) η e) : (e E.card = η card ∧ e E.slot = η slot) ∧
      e E.row = 32 * η span + η Model.pos ∧ η Model.pos < 32 :=
    ⟨⟨(m.get (slot_sub (by simp [slotDict]))).trans index_one, (m.get (slot_sub (by simp [slotDict]))).trans index_one⟩,
      by rw [← m.row, position_eq]; simp [index]; exact .inl rfl, m.range _ (by decide)⟩
  have d {D η e} (m : Match (D ++ rowDict E) η e) : index position (seat L η) = Direct.depth E L e := by
    obtain ⟨⟨a, b⟩, c, k⟩ := at' m; have : firstSpan L η ≤ η span := Batch.first_le
    rw [Direct.depth, Batch.start, a, b, c, I.batch, show (32 * η span + η Model.pos) / 32 = η span by omega, position_eq]
    show 32 * 1 * seat L η span + (1 * seat L η Model.pos + 0) = _ - 32 * firstSpan L η
    simp only [seat, update_self, update_of_ne ne]; omega
  have apart {A l} [x : Names A l] (n : stem "listed_span" ∉ l.map stem := by decide +kernel) : ∀ v ∈ A, stem v.name ≠ stem "listed_span" :=
    fun v m e => n (e ▸ x.sub.subset (List.mem_map_of_mem m))
  refine ⟨volume_position, fun _ s => .of (h.placing.byPosition s apart _) fun η e m => by simp [d (D := []) m],
    (makes_marking Names.bare).bind fun y s => .pure fun x => .of (h.placing.byPosition s apart _) fun η e m => ?_,
    fun a lag => makes_backInSlot fun y x D _ s => .of (h.placing.byPosition s apart _) fun η e m => ?_,
    fun a => h.total.mono fun b t x D g c u => .of (t _ _ (u.has.summed (List.nodup_singleton _) Names.bare)) fun η e m => ?_⟩
  · rw [comp, d (D := []) m, show M.terms.start = E.start from (congrArg (·.start) I.terms).symm]; cases E.start <;> simp
  · have : seat L η (axis "lag1" 1) = 0 := (update_of_ne (Name.ne _ span) ..).trans (Nat.lt_one_iff.1 (m.range _ Nat.one_pos))
    simp [index_append, d m, this, show (axis "lag1" 1).size = 1 from rfl]
  obtain ⟨⟨ca, sl⟩, ro, k⟩ := at' m; have o := Other.of (spanAxis "other_span")
  rw [I.length, mul_comm, sum_digits, Int.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have fellow p (lt : p ∈ range 32) : Fellow E L e (32 * j + p) ↔ slotBatch.first L (η card) (η slot) j = firstSpan L η := by
    have := mem_range.1 lt
    rw [Fellow, ca, sl, ro, I.batch, show (32 * η span + η Model.pos) / 32 = η span by omega, show (32 * j + p) / 32 = j by omega]; rfl
  rw [sum_congr rfl fun p lt => if_congr (fellow p lt) rfl rfl]
  split; swap; · simp
  rw [Int.cast_sum]
  refine sum_congr rfl fun p lt => ?_
  have r := m.range.update (v := spanAxis "other_span") (mem_range.1 hj)
  have m' : Match (D ++ slotDict E) (update η (spanAxis "other_span") j) e := ⟨r, m.ok, fun q y => have z := m.same q (slot_sub y)
    ⟨z.1.trans (index_congr fun a n => (update_of_ne (fun w : a = _ => c.2 a (List.mem_flatMap.2 ⟨q, slot_sub y, n⟩)
      (by rw [w]; show stem "other_span" ∈ _; decide +kernel)) ..).symm), z.2⟩⟩
  have := m'.cons (c.1.perm row_first) ((r.update (v := span) (mem_range.1 hj)).update (v := Model.pos) (mem_range.1 lt)) fun a z => by
    simp only [position_eq, List.mem_cons, List.not_mem_nil, or_false, not_or] at z; rw [update_of_ne z.2, update_of_ne z.1]
  rw [sumOn, u.2 _ _ (this.mono row_first.subset), position_eq]; simp [index, ne.symm]; rfl
end
variable [Setting] [M : Model] [S : Short]
theorem listing_of_fits {T : Klv.Papers} {b} (fit : T.Fits b) (e : Setting.layout false = Klv.Papers.entries b) (B : batch = Bridge.packedBatch T)
    (n : Readable.volume spans = T.slots) : SpansListed (Bridge.starts T b) := fun r lt => by
  have s : M.spans = T.spans := congrArg (·.spans) B; have t : M.slots = T.slots / T.spans / 8 := congrArg (·.slots) B
  show _ = batch.first _ (r / M.spans / M.slots) (r / M.spans % M.slots) (r % M.spans)
  rw [B, s, t, Bridge.first_entry T fit _ (Nat.mod_lt _ (s ▸ S.spans)), Nat.div_add_mod, Nat.div_add_mod, if_pos (n ▸ lt), e]
  exact (Array.getElem!_eq_getD ..).symm
end Readable.Direct
