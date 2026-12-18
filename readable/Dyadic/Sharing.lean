-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Requests that share slots. -/
import Dyadic.Twins.Seatings
import Dyadic.Seating
import Dyadic.SeatedAlone
import KL.BridgePacked
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Model Model Function
open Finset hiding card
variable [Setting] [M : Bfloat] {θ : Tabs F} {a : Tensor.V} {y : Atom.V} {f : Place → F} {A : Axes} {η : Place} {τ : ℕ → ℕ → ℕ → ℕ}

theorem newName_one (u v : Axis) : η ∘ newName [u] [v] = update η u (η v) := by
  funext w; by_cases e : w = u <;> simp [newName, e, beq_false_of_ne]
def entryAxis := spanAxis s!"entry{M.spans}"
def listedAxis := spanAxis s!"listed_span{M.spans}"
instance : Name entryAxis "entry" := .of_stem "entry" _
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
theorem LeadsTo.onto (h : LeadsTo y τ) {u} (o : Other u) : Has (Sharing.onto.V y u) θ fun η => if η u = target τ η then 1 else 0 := by
  have e := Other.of entryAxis
  have := (h.shows.2 θ).rename (A := [entryAxis]) (B := [u]) Names.bare o.bare (by simp [o.size, e.size])
  simp only [newName_one] at this
  simpa [Sharing.onto.V, h.shows.1, spans, target, e.card, e.slot, e.span] using this
variable [S : Short]
theorem LeadsTo.lt (h : LeadsTo y τ) (r : InRange η) : target τ η < M.spans := (h.le ..).trans_lt (r span S.spans)
theorem LeadsTo.read (h : LeadsTo y τ) {φ} (z : Has a θ φ) (n : ∀ v ∈ a.axes, stem v.name ≠ stem "listed_span") :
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
def Once (y : Atom.V) : Prop := y.kind = .pending ∧ Tensor.V.Good ⟨y.axes, y.parts⟩
omit S in
theorem makes_once (h : ∀ θ, Has a θ f) (b : Bare A) : Makes (Sharing.once.V a A) (fun y => Once y ∧ Shows y A f) := fun _ =>
  .bind .require fun _ _ _ k => gives_numbered.mono fun y _ _ ⟨id, _, l, e⟩ => by
    simp only [Atom.laid.V, b.unmasked.bare, within, decide_eq_true_eq, List.all_eq_true] at k l e
    have p : Proper A := ⟨l.1, b, l.2.1⟩
    refine e ▸ ⟨⟨rfl, p, (h 0).1.terms, fun s m f u v w c => k.2 v ((h 0).1.free s m f u v w c)⟩, rfl, fun θ => Has.atom p rfl (fun u => ⟨p.1, u, List.forall_mem_map.2 fun v m => (u v m).2, rfl, rfl, rfl, rfl,
      fun _ θ η _ => atom_val_eq.trans sumVal_assign, fun θ θ' _ => ?_, trivial, fun _ => ?_, nofun⟩) (h θ).1.terms
      fun η r => (h θ).sumVal b (fun v m _ => k.2 v m) r⟩
    · funext is; simp only [atom_val_eq, Kind.V.val]; exact (h θ).1.sumVal_reads (by simp [k.1])
    · funext c is; simp only [Atom.V.core, atom_val_eq]

variable (L : Starts)
/-- The maps of the layout L. -/
structure LaidOut (Y : Sharing.V) : Prop where
  first : LeadsTo Y.first (batch.first L)
  depth : LeadsTo Y.depth fun a s j => j - batch.first L a s j
  listed : ∀ a < M.cards, ∀ s < M.slots, ∀ j < M.spans, ∀ i < M.spans, Y.listed [flat.V spans [a, s, j], i] = if i = batch.first L a s j then 1 else 0
/-- The batch's layout lists the first spans of L. -/
def SpansListed : Prop := ∀ r < Readable.volume spans,
  (Setting.layout false).getD r 0 = batch.first L (r / M.spans / M.slots) (r / M.spans % M.slots) (r % M.spans)
variable {L} {Y : Sharing.V}
theorem slot_digits {a s j} (hs : s < M.slots) (hj : j < M.spans) : let r := M.slots * M.spans * a + (M.spans * s + j)
    r / M.spans / M.slots = a ∧ r / M.spans % M.slots = s ∧ r % M.spans = j := by
  rw [show M.slots * M.spans * a + (M.spans * s + j) = M.spans * (M.slots * a + s) + j by ring]
  simp [Nat.mul_add_div S.spans, Nat.mul_add_div S.slots, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, hs, hj]
theorem listing_of_fits {T : Klv.Papers} {b} (fit : T.Fits b) (e : Setting.layout false = Klv.Papers.entries b) (B : batch = Bridge.packedBatch T)
    (n : Readable.volume spans = T.slots) : SpansListed (Bridge.starts T b) := fun r lt => by
  have s : M.spans = T.spans := congrArg (·.spans) B; have t : M.slots = T.slots / T.spans / 8 := congrArg (·.slots) B
  rw [B, s, t, Bridge.first_entry T fit _ (Nat.mod_lt _ (s ▸ S.spans)), Nat.div_add_mod, Nat.div_add_mod, if_pos (n ▸ lt), e]
  exact (Array.getElem!_eq_getD ..).symm
/-- The other list has the depths. -/
def DepthsListed : Prop := ∀ r < Readable.volume spans, (Setting.layout true).getD r 0 = r % M.spans - (Setting.layout false).getD r 0
theorem depths_of_fits {T : Klv.Papers} {b} (fit : T.Fits b) (e : Setting.layout false = Klv.Papers.entries b) (s : M.spans = T.spans)
    (d : Setting.layout true = (Klv.Papers.entries b).mapIdx fun j x => j % T.spans - x) (n : Readable.volume spans = T.slots) :
    DepthsListed := fun r lt => by
  have : r < (Klv.Papers.entries b).size := by have := fit.1; rw [if_neg (s ▸ S.spans.ne')] at this; simp [Klv.Papers.entries]; omega
  simp [d, e, s, this]
theorem makes_sharing (h : SpansListed L) {u} :
    Makes (V.given [Readable.volume spans, M.spans] (.first u) >>= (sharedBy.V · pure)) (LaidOut L) := by
  refine (makes_given_pick (l := Setting.layout false)).bind fun y k => ?_
  replace h r x i z := (k r x i z).trans (by rw [h r x])
  generalize e : (fun r => batch.first L (r / M.spans / M.slots) (r / M.spans % M.slots) (r % M.spans)) = v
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
  have held {a : ArrV} {l k} {g : ℕ → ℕ} {c} (i : In l (tops a.shape)) (e : a l = ∑ b ∈ range k, if c = g b then 1 else 0)
      (inj : Injective g := by intro _ _ h; simp at h; omega) :
      LeafV.of ⟨⟨a.shape, clip (tops a.shape) a.toP⟩, none⟩ l = ∑ b ∈ range k, if c = g b then 1 else 0 := by
    simp only [LeafV.of, clip, if_pos i, ArrV.toP, comp, e, sum_boole]
    rw [← Int.cast_natCast, map_intCast, least_signed, signed_of]
    have : #{b ∈ range k | c = g b} ≤ 1 := card_le_one.2 fun _ x _ y => inj ((mem_filter.1 x).2.symm.trans (mem_filter.1 y).2)
    rw [Nat.abs_cast]; omega
  refine Makes.bind (.pure (Q := fun up : LeafV => ∀ r < _, ∀ a < _, up [r, a] = ∑ b ∈ range 8, if v r = 8 * a + b then 1 else 0)
      fun r x a z => held (box x z) (one r x _ (8 * a + ·)))
    fun up u => Makes.bind (.pure (Q := (up = ·)) rfl) fun _ eu => eu ▸ Makes.bind
      (.pure (Q := fun low : LeafV => ∀ r < _, ∀ a < _, low [r, a] = ∑ b ∈ range (ceilDiv M.spans 8), if v r = 8 * b + a then 1 else 0)
      fun r x a z => held (box x z) (one r x _ (8 * · + a)))
    fun low l => Makes.bind (.pure (Q := (low = ·)) rfl) fun _ el => el ▸ ?_
  refine Makes.bind (makes_map b ?_ (by rfl) (map v (fun i b => if i[3]! = b then 1 else 0) (fun η r => rfl) u l)) fun first s => ?_
  · exact ⟨rfl, rfl, nofun, rfl, rfl, rfl, rfl⟩
  refine Makes.bind (makes_map b (v := fun r => r % M.spans - v r) ?plain (by rfl)
    (map (fun r => r % M.spans - v r) (fun i b => if i[2]! = b + i[3]! then 1 else 0) (fun η r => ?_) u l))
    fun depth t => .pure ⟨⟨s.of fun _ η r => ?_, fun _ _ _ => Batch.first_le⟩, ⟨t.of fun _ η r => ?_, fun _ _ _ => Nat.sub_le ..⟩, fun a x s z j k i m => ?_⟩
  case plain => exact ⟨rfl, rfl, nofun, rfl, rfl, rfl, rfl⟩
  · have : v (index spans η) ≤ η span := by rw [← e, ix]; simp only [at' r]; exact Batch.first_le
    show (if η span = _ + η entryAxis then _ else _) = _
    rw [ix, (at' r).2.2, ← ix]; exact if_congr (by omega) rfl rfl
  · simp only [← e, ix, at' r, index_one]
  · simp only [← e, ix, at' r, index_one]
  · rw [show flat.V spans [a, s, j] = M.slots * M.spans * a + (M.spans * s + j) by
      show M.spans * (M.slots * (M.cards * 0 + a) + s) + j = _; ring, h _ _ i m, ← e]
    · simp only [slot_digits z k]
    · show _ < M.cards * (M.slots * (M.spans * 1)); nlinarith [Nat.mul_le_mul_left (M.slots * M.spans) x, Nat.mul_le_mul_left M.spans z]
theorem LeadsTo.foreign (h : LeadsTo Y.first (batch.first L)) {ψ n} : let tile := axis "tile" n; let keys := axis "keyspan" M.spans
    Shows y [tile, span, keys] ψ → Makes (Sharing.foreign.V Y y [tile] keys) fun z => Once z ∧
      Shows z [card, slot, tile] (sumOn [span, keys] fun η => ψ η * if η keys < firstSpan L η then 1 else 0) := fun s => by
  refine Makes.bind (makes_marking Names.bare) fun z t => makes_once (fun θ => ?_) Names.bare
  have k := Other.of (axis "keyspan" M.spans)
  have := ((s.2 θ).mul (h.read (t.2 θ) (by rw [show Tensor.V.axes z = _ from t.1]; simp only [List.forall_mem_cons, span, axis]; simp; decide +kernel))).summed
    (A := [span, axis "keyspan" M.spans]) (Names.nodup _) Names.bare
  refine ⟨this.1, fun η r => (this.2 η r).trans (sumOn_congr r fun ξ q _ => ?_)⟩
  have lt : ξ (axis "keyspan" M.spans) < M.spans := q _ S.spans
  simp [index, k.span.symm, k.size, Outline.spans, Nat.mul_add_div S.spans, Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt]; rfl
theorem LaidOut.placing (h : LaidOut L Y) : Placing L (Sharing.seating.V Y) :=
  ⟨h.depth.read, fun s _ => (h.first.foreign s).bind fun _ t => .pure t.2.2⟩
theorem LaidOut.total (h : LaidOut L Y) : Makes (Sharing.total.V Y a) fun b => ∀ θ f, Has a θ f → Has b θ fun η => ∑ j ∈ range M.spans,
    if batch.first L (η card) (η slot) j = firstSpan L η then f (update (update η (spanAxis "other_span") j) span j) else 0 := by
  have o := Other.of (spanAxis "other_span"); have w := Other.of (spanAxis "listed_span")
  have ne := Name.ne (spanAxis "other_span") (spanAxis "listed_span"); have c := Name.ne card span; have s := Name.ne slot span
  have size : ∀ p ∈ [span].zip [spanAxis "other_span"], p.1.size = p.2.size := by simp; rfl
  refine Makes.bind (Makes.bind (makes_once (fun θ => ((h.first.onto w).mul ((h.first.onto w).rename Names.bare o.bare size)).summed (List.nodup_singleton _) w.bare)
    (by unfold spans; exact Names.bare)) fun z t => .pure (Q := (∀ θ, Has · θ _)) t.2.2) fun z t => .pure fun θ f u => ?_
  have := ((t θ).mul (u.rename Names.bare o.bare size)).summed (List.nodup_singleton _) o.bare
  refine ⟨this.1, fun η r => (this.2 η r).trans (sum_congr rfl fun j m => ?_)⟩
  have : batch.first L (η card) (η slot) j < M.spans := Batch.first_le.trans_lt (mem_range.1 m)
  simp only [sumOn, newName_one]
  simp [target, o.card, o.slot, o.span, w.card, w.slot, w.span, w.span.symm, ne, c, s, w.size, this]; rfl
omit S in
theorem LaidOut.seated [S : Suits] (h : LaidOut L Y) : Seated ends (Sharing.seating.V Y) L := by
  have ne := Name.ne Model.pos span
  have at' {D η e} (m : Match (D ++ rowDict ends) η e) : (e ends.card = η card ∧ e ends.slot = η slot) ∧
      e ends.row = 32 * η span + η Model.pos ∧ η Model.pos < 32 :=
    ⟨⟨(m.get (slot_sub (by simp [slotDict]))).trans index_one, (m.get (slot_sub (by simp [slotDict]))).trans index_one⟩,
      by rw [← m.row, position_eq]; simp [index]; exact .inl rfl, m.range _ (by decide)⟩
  have d {D η e} (m : Match (D ++ rowDict ends) η e) : index position (seat L η) = Direct.depth ends L e := by
    obtain ⟨⟨a, b⟩, c, k⟩ := at' m; have : firstSpan L η ≤ η span := Batch.first_le
    rw [Direct.depth, Batch.start, a, b, c, show (32 * η span + η Model.pos) / 32 = η span by omega, position_eq]
    show 32 * 1 * seat L η span + (1 * seat L η Model.pos + 0) = _ - 32 * firstSpan L η
    simp only [seat, update_self, update_of_ne ne]; omega
  have apart {A l y φ} (s : Shows y A φ) [x : Names A l] (n : stem "listed_span" ∉ l.map stem := by decide +kernel) :
      ∀ v ∈ y.axes, stem v.name ≠ stem "listed_span" := fun v m e => n (e ▸ x.sub.subset (List.mem_map_of_mem (s.1 ▸ m)))
  refine ⟨S.terms, volume_position, fun _ s => .of (h.placing.byPosition (s.2 _) (apart s)) fun η e m => by simp [d (D := []) m],
    (makes_marking Names.bare).bind fun y s => .pure fun x => .of (h.placing.byPosition (s.2 _) (apart s)) fun η e m => ?_,
    fun a lag => makes_backInSlot fun y x D _ s => .of (h.placing.byPosition (s.2 _) (apart s)) fun η e m => ?_,
    fun a => h.total.mono fun b t x D g c u => .of (t _ _ (u.has.summed (List.nodup_singleton _) Names.bare)) fun η e m => ?_⟩
  · rw [comp, d (D := []) m, show Outline.terms.start = ends.start from rfl]; cases ends.start <;> simp
  · have : seat L η (axis "lag1" 1) = 0 := (update_of_ne (Name.ne _ span) ..).trans (Nat.lt_one_iff.1 (m.range _ Nat.one_pos))
    simp [index_append, d m, this, show (axis "lag1" 1).size = 1 from rfl]
  obtain ⟨⟨ca, sl⟩, ro, k⟩ := at' m; have o := Other.of (spanAxis "other_span")
  rw [show ends.rows = M.spans * 32 from mul_comm .., sum_digits, Int.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have fellow p (lt : p ∈ range 32) : Fellow ends L e (32 * j + p) ↔ batch.first L (η card) (η slot) j = firstSpan L η := by
    have := mem_range.1 lt
    rw [Fellow, ca, sl, ro, show (32 * η span + η Model.pos) / 32 = η span by omega, show (32 * j + p) / 32 = j by omega]; rfl
  rw [sum_congr rfl fun p lt => if_congr (fellow p lt) rfl rfl]
  split; swap; · simp
  rw [Int.cast_sum]
  refine sum_congr rfl fun p lt => ?_
  have r := m.range.update (v := spanAxis "other_span") (mem_range.1 hj)
  have m' : Match (D ++ slotDict) (update η (spanAxis "other_span") j) e := ⟨r, m.ok, fun q y => have z := m.same q (slot_sub y)
    ⟨z.1.trans (index_congr fun a n => (update_of_ne (fun w : a = _ => c.2 a (List.mem_flatMap.2 ⟨q, slot_sub y, n⟩)
      (by rw [w]; show stem "other_span" ∈ _; decide +kernel)) ..).symm), z.2⟩⟩
  have := m'.cons (c.1.perm row_first) ((r.update (v := span) (mem_range.1 hj)).update (v := Model.pos) (mem_range.1 lt)) fun a z => by
    simp only [position_eq, List.mem_cons, List.not_mem_nil, or_false, not_or] at z; rw [update_of_ne z.2, update_of_ne z.1]
  rw [sumOn, u.2 _ _ (this.mono row_first.subset), position_eq]; simp [index, ne.symm]; rfl
theorem makes_layoutMap {x b} (e : ∀ s, listed s (.pick (Setting.layout b)) = listed s (x (.replicate M.spans 0)))
    (h : ∀ a < M.cards, ∀ s < M.slots, ∀ j < M.spans, (Setting.layout b).getD (M.slots * M.spans * a + (M.spans * s + j)) 0 = τ a s j)
    (le : ∀ a s j, τ a s j ≤ j) : Makes (Bfloat.layoutMap.V x) (LeadsTo · τ) := by
  have k := makes_given_pick (n := Readable.volume spans) (m := M.spans) (l := Setting.layout b)
  have ix η : index spans η = M.slots * M.spans * η card + (M.spans * η slot + η span) := by simp [spans, index]; rfl
  simp only [V.given, Direct.V.given, e] at k
  refine Makes.bind k fun y k => Makes.mono (makes_map (A := spans) (B := [entryAxis])
    (by unfold spans; exact Names.bare) (v := ((Setting.layout b).getD · 0)) ?_ (by rfl) fun p η r => ?_) fun y s => ⟨s.of fun _ η r => ?_, le⟩
  · exact ⟨rfl, rfl, nofun, rfl, rfl, rfl, rfl⟩
  · rw [List.map_append, flat_map, index_one]
    exact k _ (index_lt r (by have := p.volume_pos; rw [volume_append] at this; exact Nat.pos_of_mul_pos_right this)) _ (r entryAxis S.spans)
  · rw [index_one, ix, h _ (r card (S.cards.symm ▸ by decide : 0 < M.cards)) _ (r slot S.slots) _ (r span S.spans)]
omit M S in
theorem makes_inLimbs (o : Once y) (s : Shows y A f) (h : ∀ η, InRange η → ∃ z : ℤ, f η = z ∧ |z| < 2 ^ 445) :
    Makes (Bfloat.inLimbs.V y) (∀ θ, Has · θ f) := by
  obtain ⟨rfl, s⟩ := s; have p := o.2.axes
  refine makes_evaluable.bind fun _ k => Makes.bind (m := exactOn.V _ _ _) (makes_exactOn p.2.1 (bits := 64 * 7) fun _ _ => modest_limbs ..) fun z t =>
    .pure fun θ => (t.2 θ).congr fun η r => ?_
  obtain ⟨n, e, lt⟩ := h η r
  refine e ▸ ArrV.limbs_digits (in_sizes p.2.2 r).1 (e ▸ array_val (θ := θ) ⟨o.2, fun η r => ?_⟩ p.2.1 (fun _ m _ => m) k r) lt
  rw [← (s θ).2 η r, val_atom, atom_val_eq, o.1]; exact sumVal_assign.symm
omit S in
/-- **The seatings of the ends and of the layers.** -/
theorem makes_seatings [S : Suits] (h : M.packed → SpansListed L ∧ DepthsListed) : Makes Bfloat.seatings.V fun y =>
    (Seated ends y.1 L ∧ Placing L y.2) ∧ if M.packed then ∃ Y, LaidOut L Y ∧ y.1 = Sharing.seating.V Y else y.1 = alone.V := by
  unfold Bfloat.seatings.V; cases p : M.packed
  · exact .pure ⟨⟨seated_alone p L, placing_alone L p⟩, rfl⟩
  obtain ⟨h, d⟩ := h p
  have lt {a s j} (x : a < M.cards) (z : s < M.slots) (k : j < M.spans) : M.slots * M.spans * a + (M.spans * s + j) < Readable.volume spans := by
    show _ < M.cards * (M.slots * (M.spans * 1)); nlinarith [Nat.mul_le_mul_left (M.slots * M.spans) x, Nat.mul_le_mul_left M.spans z]
  have first a x s z j k := (h _ (@lt a s j x z k)).trans (by simp only [slot_digits z k] : _ = batch.first L a s j)
  refine Makes.bind (m := _ >>= (sharedBy.V · pure)) (makes_sharing h) fun Y u => Makes.bind (makes_layoutMap (fun _ => rfl) first fun _ _ _ => Batch.first_le) fun a v =>
    Makes.bind (makes_layoutMap (τ := fun a s j => j - batch.first L a s j) (fun _ => rfl) (fun a x s z j k => ?_) fun _ _ _ => Nat.sub_le ..)
    fun b w => .pure ⟨⟨u.seated, w.read, fun {_ ψ _} s bit => (LeadsTo.foreign (Y := ⟨_, a, b⟩) v s).bind fun _ t =>
      makes_inLimbs t.1 t.2 fun η _ => ?_⟩, Y, u, rfl⟩
  · rw [d _ (lt x z k), first a x s z j k, (slot_digits z k).2.2]
  have n : M.spans ≤ 256 := by have := Slotted.broad.2.2.2.2; simp only at this; omega
  have add {k} {g : ℕ → F} (h : ∀ i, ∃ z : ℕ, g i = z ∧ z ≤ k) : ∃ z : ℕ, ∑ i ∈ range M.spans, g i = z ∧ z ≤ 256 * k := by
    choose z e le using h
    exact ⟨∑ i ∈ range M.spans, z i, by simp [e], (sum_le_card_nsmul _ _ k fun i _ => le i).trans (by simp; gcongr)⟩
  have one ξ c [Decidable c] : ∃ z : ℕ, (ψ ξ * if c then 1 else 0) = z ∧ z ≤ 1 := by
    split; swap; · exact ⟨0, by simp⟩
    obtain e | e := bit ξ; exacts [⟨0, by simp [e]⟩, ⟨1, by simp [e]⟩]
  exact let ⟨z, e, le⟩ := add fun _ => add fun _ => one ..; ⟨z, e.trans (Int.cast_natCast z).symm, by rw [Nat.abs_cast]; omega⟩
end Readable.Direct.Dy
