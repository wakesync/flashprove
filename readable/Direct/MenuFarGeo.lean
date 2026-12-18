-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- State space blocks by groups: axes, earlier tokens and windows. -/
import Direct.MenuMambaNear
import Direct.MenuFarMarks
import Direct.Twins.MenuFarHybrid
import KL.ReachMambaPlace
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Function
open Finset hiding card
open KL.Menu (Depth)
open KL.Super.Hybrid (head Source)
open KL.Reach (Deal room)
open KL.Reach.MambaRules (keyUp keySlot wider datum_val)
open Nemotron (tok cell)
open Nemotron.Axis (keyspan)
open Readable.Menu.Far (upper)
open Scan (windowAt)
local notation "up" => KL.Reach.MambaRules.up
variable [Setting] [M : Outline] [Depth] [C : Classy room] [Deal] (i : ℕ)
@[reducible] def farBounds : Hybrid.Bounds := Far.byGroups (B := superBounds)
attribute [local instance] farBounds SuperCut.cut
abbrev keyUpper : Axis := axis "keyupper" M.cards
abbrev keySeat : Axis := axis "keyslot" M.slots
instance : Name upper "upper" := ⟨rfl, rfl, rfl⟩
include C
theorem upper_size : upper.size = 8 ∧ keyUpper.size = 8 ∧ keySeat.size = 2 := ⟨deal_sizes.1, deal_sizes.1, deal_sizes.2.1⟩
instance : Stands up [upper] 210 := ⟨rfl, by simp [upper_size]⟩
instance : Stands keyUp [keyUpper] 211 := ⟨rfl, by simp [upper_size]⟩
instance : Stands keySlot [keySeat] 212 := ⟨rfl, by simp [upper_size]⟩
abbrev upD : Var × Axes := (up, [upper])
abbrev farKeys : Dict := (keyUp, [keyUpper]) :: (keySlot, [keySeat]) :: nearKeys room
omit C in
def toFar (v : Var) : Var := if v = up then keyUp else if v = room.slot then keySlot else toKey room v
theorem toFar_other {v : Var} (h : v.name ∉ [1, 2, 3, 210]) : toFar v = v := by
  unfold toFar; rw [if_neg, if_neg, toKey_other _ (by simp_all)] <;> rintro rfl <;> simp at h
omit C in
theorem toFar_text : toFar up = keyUp ∧ toFar room.slot = keySlot ∧ toFar room.span = keyspan room ∧ toFar Spec.pos = Nemotron.Axis.key ∧ toFar room.card = room.card := by decide
variable (ok : Deal.ok)
include ok
omit C in
theorem is_far : Hybrid.far = true := decide_eq_true (show 1 < Deal.n by rcases ok with h | h | h | h <;> omega)
omit C in
theorem chunks_far : chunkAxes = [upper, slot] ∧ keyChunks = [keyUpper, keySeat] := by unfold keyChunks chunkAxes; rw [if_pos (is_far ok)]; exact ⟨rfl, rfl⟩
theorem text_far : text = [upper, slot, span, pos] ∧ keys = [keyUpper, keySeat, keySpan, Model.key] := by
  unfold text keys; rw [(chunks_far ok).1, (chunks_far ok).2, C.position]; exact ⟨rfl, rfl⟩
@[reducible] def geoFar : @Geo _ _ _ _ (far i) C := by
  refine @Geo.mk _ _ _ _ (far i) C farKeys toFar (is_far ok).symm ?_ ?_ ⟨rfl, rfl⟩ inferInstance rfl (text_far ok).2.symm ?_ (fun v => ?_) (fun v => toFar_other) ?_
    (fun fs e n => ?_) (fun fs => ?_) (List.cons_ne_nil _ _)
  · show (max (Deal.n * positions) 1024 - 1).size = 10 + wider ∧ wider ≤ 7 ∧ (true = false → wider ≤ 3)
    rw [far_axes.2.2.2.2.2.2, wider]; rcases ok with h | h | h | h <;> rw [h] <;> decide
  · exact ⟨.cons _ (.refl _), Names.wider (A := [upper]) (l := ["upper"]), List.forall_mem_singleton.2 (Stands.size (v := up) (A := [upper]))⟩
  · rw [(text_far ok).1, (text_far ok).2]; exact ⟨inferInstance, rfl⟩
  · unfold toFar toKey; split_ifs <;> subst_vars <;> rfl
  · have n := Names.nodup [card, upper, slot, span, pos]
    have b : moved card = card ∧ moved upper = keyUpper ∧ moved slot = keySeat ∧ moved span = keySpan ∧ moved pos = Model.key := by
      rw [moved, (text_far ok).1, (text_far ok).2]; simp at n; simp [newName, List.lookup, beq_false_of_ne, n, Ne.symm]
    show ∀ y ∈ upD :: tokDict room, _ ∈ farKeys ++ upD :: tokDict room
    simp [b, toFar_text]
  · have : ∀ v ∈ fs, toFar v = v := fun v m => toFar_other (n v m)
    show vals e (Reach.MambaRules.earlier fs) = vals _ (tok room (up :: fs))
    simp +contextual [Reach.MambaRules.earlier, tok, Batch.token, Nemotron.each, vals, toFar_text, Ix.val, radix, Aff.val, num, this]
  · show Spec.varsOf (Reach.MambaRules.earlier fs) ⊆ Reach.MambaRules.keys ++ Spec.varsOf (tok room (up :: fs))
    frees [Reach.MambaRules.earlier, Free.token, Reach.MambaRules.keys]
omit ok C in
theorem closedFar : @Closed _ (far i) := by
  refine @Closed.mk _ (far i) (fun key fs => ?_) ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨?_, fun k => ?_⟩
  · show (Reach.MambaRules.mine i key fs).free ⊆ Spec.varsOf (tok room (up :: fs))
    frees [Reach.MambaRules.mine, Reach.MambaRules.owned, Super.matrix, Free.token]
  all_goals exact of_decide_eq_true (by computes)

/-! ## What lies behind a token -/
omit ok C in
theorem makes_equal {a b : Axis} (p : Bare [a, b]) : Makes (Far.equal.V a b) fun y => y.axes = [a, b] ∧ Tensor.reads.V y = [] ∧
    ∀ x D u v, (u, [a]) ∈ D → (v, [b]) ∈ D → Is x D y fun e => if e u = e v then 1 else 0 :=
  (makes_farMarks p).bind fun y h => .pure ⟨h.1.2, by simp [Tensor.reads.V, h.1.1], fun x D u v j k => h.2 x D _ fun η e m => by
    have := m.lt (List.mem_flatMap.2 ⟨_, k, .head _⟩)
    simp [index, ← m.axis _ _ j, ← m.axis _ _ k, Nat.mul_add_div (Nat.zero_lt_of_lt this), Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]⟩
omit ok C in
theorem makes_identity {a b : Axis} (p : Bare [a, b]) : Makes (Far.identity.V a b) fun y => y.axes = [a, b] ∧ Tensor.reads.V y = [] ∧
    ∀ x D u v, (u, [a]) ∈ D → (v, [b]) ∈ D → Is x D y fun e => if e u = e v then 1 else 0 :=
  (makes_farMap (A := [a]) p).bind fun y h => .pure ⟨h.1.2, by simp [Tensor.reads.V, h.1.1], fun x D u v j k => h.2 x D _ fun η e m => by
    have := m.lt (List.mem_flatMap.2 ⟨_, j, .head _⟩)
    simp [← m.axis _ _ j, ← m.axis _ _ k, this, eq_comm]⟩
omit ok in
theorem counted_at {a s} (h : a ≤ 7 ∧ s ≤ 1) : Far.counted[2 * a + s]! = Reach.MambaRules.counted a s ∧ Far.chunk (2 * a + s) = Deal.chunk a s := by
  have e : (2 * a + s) / 2 = a ∧ (2 * a + s) % 2 = s := by omega
  have : 2 * a + s < 8 * 2 := by omega
  simp [Far.counted, Far.seat, far_axes, List.getElem?_range this, Far.chunk, e, Reach.MambaRules.counted, mul_comm Deal.n, -Nat.mul_add_mod_self_left]
variable {i} [Booked] {K : Masks} {Z : Zone} {H : Known} {x : Both} {hots : List Tensor.V}
abbrev behindDict : Dict := farKeys ++ upD :: Seats.dict room
/-- The taps of a convolution. -/
def RecentFar (H : Known) (b : Behind.V) : Prop := ∀ x, H x →
  Is x ((Nemotron.Axis.tap, [tap]) :: behindDict) b.recent ((Reach.MambaRules.back "scan/recent" [Nemotron.Axis.tap]).val x.W)
open KL.Mamba (truth) in
open KL.Reach.MambaRules (paired) in
theorem makes_behindFar (d : ∀ x, H x → Based Reach.MambaRules.data x.W) :
    Makes (Far.behind.V (B := superBounds)) fun b => (∀ i (K : Masks), @Behinds _ _ _ _ (far i) C (geoFar i ok) K H b) ∧ RecentFar H b := by
  unfold Far.behind.V; simp only [(chunks_far ok).2, List.getElem!_cons_zero, List.getElem!_cons_succ]
  have size := far_axes; have size' := upper_size
  refine (makes_equal Names.bare).bind fun a1 ⟨_, _, h1⟩ => (makes_equal Names.bare).bind fun a2 ⟨_, _, h2⟩ => (makes_identity Names.bare).bind fun a3 ⟨_, _, h3⟩ =>
    (makes_farMap Names.bare).bind fun a4 ⟨_, h4⟩ => (makes_farMarks Names.bare).bind fun a5 ⟨_, h5⟩ => (makes_farMarks Names.bare).bind fun a6 ⟨_, h6⟩ =>
    (makes_farMarks Names.bare).bind fun a7 ⟨_, h7⟩ => (makes_farMarks Names.bare).bind fun a8 ⟨_, h8⟩ => ?_
  simp only [bind_assoc, pure_bind]
  refine (makes_farMarks Names.bare).bind fun b1 ⟨_, k1⟩ => (makes_farMarks Names.bare).bind fun b2 ⟨_, k2⟩ => (makes_farMarks Names.bare).bind fun b3 ⟨_, k3⟩ =>
    (makes_farMarks Names.bare).bind fun b4 ⟨_, k4⟩ => (makes_farMarks Names.bare).bind fun c1 ⟨_, l1⟩ => (makes_farMarks Names.bare).bind fun c2 ⟨_, l2⟩ =>
    (makes_numbers' Names.bare).bind fun c3 ⟨l3, _⟩ => (makes_counting Names.bare).bind fun c4 l4 => .pure ?_
  have at' {D η e} (m : Match D η e) (s : behindDict ⊆ D) : (η upper = e up ∧ η slot = e room.slot ∧ η span = e room.span ∧ η pos = e Spec.pos) ∧
      (η keyUpper = e keyUp ∧ η keySeat = e keySlot ∧ η keySpan = e (keyspan room) ∧ η Model.key = e Nemotron.Axis.key) ∧
      (e up ≤ 7 ∧ e room.slot ≤ 1 ∧ e room.span ≤ 255 ∧ e Spec.pos ≤ 31) ∧ e keyUp ≤ 7 ∧ e keySlot ≤ 1 ∧ e (keyspan room) ≤ 255 ∧ e Nemotron.Axis.key ≤ 31 := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨m.ok _, m.ok _, m.ok _, m.ok _⟩, m.ok _, m.ok _, m.ok _, m.ok _⟩ <;> exact m.axis _ _ (s (by simp [Seats.dict]))
  have both x (hx : H x) D (s : behindDict ⊆ D) {name more} {u v : Atom.V} (p : Is x D u ((datum name (more ++ [Spec.pos, Nemotron.Axis.key])).val x.W))
      (q : Is x D v ((datum (name ++ "_across") (more ++ [Spec.pos, Nemotron.Axis.key])).val x.W)) :
      Is x D (a1 * a2 * a3 * u + (a1 * a2 * a4 * a5 + a6 * a7 * a8) * v) ((Reach.MambaRules.back name more).val x.W) := by
    have d := d x hx
    have e1 := h1 x D up keyUp (s (by simp)) (s (by simp)); have e3 := h3 x D room.span (keyspan room) (s (by simp [Seats.dict])) (s (by simp))
    have e2 := (h2 x D room.slot keySlot (s (by simp [Seats.dict])) (s (by simp))).congr (g := (datum "scan/eye" [room.slot, keySlot]).val x.W) fun _ e m => by
      rw [datum_val d m.ok _ _ _]; simp [truth]
    have e4 := h4 x D ((datum "scan/span_before" [room.span, keyspan room]).val x.W) fun η e m => by
      have := at' m s; rw [datum_val d m.ok _ _ _]; simp [truth, this, deal_sizes, Nat.lt_succ_of_le this.2.2.1.2.2.1]
    have e5 := h5 x D ((datum "scan/later_span" [room.span]).val x.W) fun η e m => by rw [datum_val d m.ok _ _ _]; simp [truth, at' m s]
    have e6 := h6 x D ((datum "scan/follows" [up, room.slot, keyUp, keySlot]).val x.W) fun η e m => by
      have := at' m s; rw [datum_val d m.ok _ _ _]
      have z : index [upper, slot, keyUpper, keySeat] η / 16 = 2 * e up + e room.slot ∧ index [upper, slot, keyUpper, keySeat] η % 16 = 2 * e keyUp + e keySlot := by
        simp [index, size, size', this]; omega
      have p := counted_at ⟨this.2.2.1.1, this.2.2.1.2.1⟩; have q := counted_at ⟨this.2.2.2.1, this.2.2.2.2.1⟩
      simp [paired, truth, size, size', z, ← p.1, ← p.2, ← q.1]
    have e7 := h7 x D ((datum "scan/first_span" [room.span]).val x.W) fun η e m => by rw [datum_val d m.ok _ _ _]; simp [truth, at' m s]
    have e8 := h8 x D ((datum "scan/last_span" [keyspan room]).val x.W) fun η e m => by rw [datum_val d m.ok _ _ _]; simp [truth, at' m s, deal_sizes]
    exact ((((e1.mul e2).mul e3).mul p).add (((((e1.mul e2).mul e4).mul e5).add ((e6.mul e7).mul e8)).mul q)).congr fun _ _ _ => by simp [Reach.MambaRules.back]
  have s32 : pos.size = 32 ∧ Model.key.size = 32 := ⟨rfl, rfl⟩
  refine ⟨fun i K => letI := far i; letI := geoFar i ok
    ⟨fun x hx => both x hx behindDict (fun _ => id) (k3 x _ _ fun η e m => ?_) (k4 x _ _ fun η e m => ?_), fun x hx => ?_, .pure fun x hx => ?_⟩,
    fun x hx => both x hx _ (List.subset_cons_self ..) (k1 x _ _ fun η e m => ?_) (k2 x _ _ fun η e m => ?_)⟩
  iterate 2
    have := at' m fun _ => id
    refine (datum_val (d x hx) m.ok _ [Spec.pos, Nemotron.Axis.key] _).trans ?_
    have z : (32 * e Spec.pos + e Nemotron.Axis.key) / 32 % 32 = e Spec.pos ∧ (32 * e Spec.pos + e Nemotron.Axis.key) % 32 = e Nemotron.Axis.key := by omega
    simp only [truth, index, this, s32, List.nil_append, volume_cons, volume_nil, mul_one, one_mul, add_zero, z]; simp
  · show Is x (upD :: Seats.dict room) _ (Reach.MambaRules.opens.val x.W)
    refine ((l1 x _ ((datum "scan/opens" [up, room.slot]).val x.W) fun η e m => ?_).mul (l2 x _ (fun e => if Nemotron.row room e = 0 then 1 else 0) fun η e m => ?_)).congr
      fun _ _ _ => by simp [Reach.MambaRules.opens, Nemotron.row]
    · rw [datum_val (d x hx) m.ok _ _ _]
      simp [truth, index, size, m.axis up upper (.head _), m.axis room.slot slot (by simp [Seats.dict]), counted_at ⟨m.ok up, m.ok room.slot⟩]
    · simp [C.position, index, s32, Nemotron.row, m.axis room.span span (by simp [Seats.dict]), m.axis Spec.pos pos (by simp [Seats.dict])]
  · show Is x (upD :: Seats.dict room) _ (Reach.MambaRules.numbered.val x.W)
    refine ((Is.shows l3 (g := (datum "scan/rows" [up, room.slot]).val x.W) fun η e m => ?_).add
      (Is.shows l4 (g := (datum "mamba/count_rows" [room.span, Spec.pos]).val x.W) fun η e m => ?_)).congr fun _ _ _ => by simp [Reach.MambaRules.numbered]
    · have z := counted_at ⟨m.ok up, m.ok room.slot⟩
      have : 2 * e up + e room.slot < Far.counted.length := by have : e up ≤ 7 := m.ok _; have : e room.slot ≤ 1 := m.ok _; simp [Far.counted, Far.seat, size]; omega
      rw [datum_val (d x hx) m.ok _ _ _]
      simp [index, size, m.axis up upper (.head _), m.axis room.slot slot (by simp [Seats.dict]), ← z.1, List.getElem?_eq_getElem this, ← List.map_eq_flatMap, mul_comm (8192 : F)]
    · rw [datum_val (d x hx) m.ok _ _ _]
      simp [C.position, index, s32, m.axis room.span span (by simp [Seats.dict]), m.axis Spec.pos pos (by simp [Seats.dict])]
  iterate 2
    have := at' m (List.subset_cons_self ..); have : e Nemotron.Axis.tap ≤ 3 := m.ok _
    refine (datum_val (d x hx) m.ok _ [Nemotron.Axis.tap, Spec.pos, Nemotron.Axis.key] _).trans ?_
    have z : let j := 1024 * e Nemotron.Axis.tap + (32 * e Spec.pos + e Nemotron.Axis.key)
      j / 32 % 32 = e Spec.pos ∧ j % 32 = e Nemotron.Axis.key ∧ j / 1024 = e Nemotron.Axis.tap := by omega
    simp only [truth, index, List.cons_append, List.nil_append, volume_cons, volume_nil, mul_one, one_mul, add_zero, Nat.reduceMul, m.axis Nemotron.Axis.tap tap (.head _), *]
    simp; omega
open KL.Mamba (truth) in
open KL.Reach.MambaRules (paired counted marked) in
open KL.Super.MambaRules (high) in
theorem windows_far (d : Based Reach.MambaRules.data x.W) (no : K.Lacks [14, 68, 69]) : letI := far i; letI := geoFar i ok
    ∀ [Zn Z], Hots i Z x hots → Windows K Z x hots := by
  let _ := far i; let G := geoFar i ok
  intro _ hh η e m iz
  let uD : Var × Axes := (Reach.MambaRules.upper, [axis "upper_span" (ceilDiv M.spans 32)]); let hD : Var × Axes := (high, [axis "high_span" 32])
  have : Stands uD.1 uD.2 68 := ⟨rfl, by simp [uD, axis, deal_sizes]; rfl⟩
  have V := Dict.valid ([markD] ++ ([edgeD] ++ (G.keyed ++ onHeads [windowD])))
  have V' := Dict.valid ([markD] ++ ([edgeD, uD, hD] ++ (G.keyed ++ onHeads [windowD])))
  have size := far_axes; have size' := upper_size
  have g (key top f) (hm : (⟨.data, 0, key⟩, [top, 31], truth f) ∈ Reach.MambaRules.small := by in_small) :
      ∀ a ≤ top, ∀ b ≤ 31, x.W ⟨.data, 0, key⟩ [a, b] = if f a b 0 then 1 else 0 := fun a _ b _ => d.data _ (List.mem_append_right _ hm) _ (by simp; omega)
  have seat {D ξ ε} (y : Match D ξ ε) (s : G.keyed ⊆ D) : Far.counted[index keyChunks ξ]! = counted (ε keyUp) (ε keySlot) ∧ index keyChunks ξ = 2 * ε keyUp + ε keySlot := by
    have : index keyChunks ξ = 2 * ε keyUp + ε keySlot := by
      simp [(chunks_far ok).2, index, size', y.axis keyUp keyUpper (s (.head _)), y.axis keySlot keySeat (s (.tail _ (.head _)))]
    exact ⟨this ▸ (counted_at ⟨y.ok keyUp, y.ok keySlot⟩).1, this⟩
  have past : Scan.pastAt η = ((K.sums Reach.MambaRules.past).val x.W e : ℤ) := by
    have m : Match (farKeys ++ upD :: (head, hA) :: windowD :: Seats.dict room) η e := m
    have own : index chunkAxes η = 2 * e up + e room.slot := by simp [(chunks_far ok).1, index, size, m.axis up upper, m.axis room.slot slot (by simp [Seats.dict])]
    have k := seat m (List.subset_append_left ..); have c := KL.Reach.MambaRules.counts ok
    have a := c.1 _ (m.ok up) _ (m.ok room.slot); have b := c.1 _ (m.ok keyUp) _ (m.ok keySlot)
    have eq : 2 * e keyUp + e keySlot = 2 * e up + e room.slot ↔ counted (e keyUp) (e keySlot) = counted (e up) (e room.slot) := by
      have : e keySlot ≤ 1 := m.ok _; have : e room.slot ≤ 1 := m.ok _
      exact ⟨fun h => by rw [show e keyUp = e up by omega, show e keySlot = e room.slot by omega], fun h => by rw [h] at b; rw [b.2.1.symm.trans a.2.1, b.2.2.symm.trans a.2.2]⟩
    show _ = (((_ + _ * (datum "mamba/less_span" [keyspan room, room.span] + datum "mamba/same_span" [keyspan room, room.span] *
      datum "mamba/up_to" [Nemotron.Axis.key, Spec.pos]) : Spec.Ex).val x.W e : ℤ) : F)
    simp only [Ex.val_add, Ex.val_mul, Masks.sums_leaf, datum]; simp only [← datum.eq_1]
    rw [datum_val d m.ok _ _ _, datum_val d m.ok _ _ _, datum_val d m.ok _ _ _, datum_val d m.ok _ _ _, datum_val d m.ok _ _ _, Scan.pastAt, if_pos (is_far ok)]
    show Scan.truth (decide (Far.counted[index keyChunks η]! < Far.counted[index chunkAxes η]!)) + _ = _
    rw [k.1, k.2, own, (counted_at ⟨m.ok up, m.ok room.slot⟩).1]
    simp [Scan.truth, truth, paired, eq, m.axis (keyspan room) keySpan, m.axis Nemotron.Axis.key Model.key, m.axis room.span span (by simp [Seats.dict]),
      m.axis Spec.pos pos (by simp [Seats.dict])]
  have w := m.get (v := Super.MambaRules.window) (A := [window]) (by simp); rw [index_one] at w
  have w1 : e Super.MambaRules.window ≤ 1 := m.ok _
  have same (k) : K.sums (Reach.MambaRules.ahead i k) = Reach.MambaRules.ahead i k := by
    have a (v) (h : v.name ∈ [14, 68, 69] := by simp) {z} : K.masked v z = z := Masks.masked_none (no.find h)
    simp [Reach.MambaRules.ahead, marked, datum, a Nemotron.Axis.mark, a Reach.MambaRules.upper (.tail _ (.head _)), a high]
  let sign (e : Env) : ℤ := [-1, 0, 1, -1].getD (2 * e Super.MambaRules.window + e Super.Axis.edge) 0
  have signs {D ξ ε} (y : Match D ξ ε) (s : [windowD, edgeD] ⊆ D) : ([-1, 0, 1, -1] : List ℤ).getD (index [window, edge] ξ) 0 = sign ε := by
    have a := y.get (s (.head _)); have b := y.get (s (.tail _ (.head _))); rw [index_one] at a b
    rw [show [window, edge] = [window] ++ [edge] from rfl, index_append, index_one, index_one, ← a, ← b]; rfl
  let top (k name) := marked i k 0 name [keyUp, keySlot]
  let inner (k) := Spec.Ex.tie (var (keyspan room)) (radix [uD.1, high]) * (top k "scan/same_top" * (marked i k 1 "super/less_upper" [uD.1] +
    marked i k 1 "super/same_upper" [uD.1] * (marked i k 2 "mamba/less" [high] + marked i k 2 "super/same_high" [high] * marked i k 3 "mamba/less" [Nemotron.Axis.key])))
  have last : windowed K x e = ([1, 0] : List ℤ).getD (e Super.MambaRules.window) 0 * (K.sums Reach.MambaRules.past).val x.W e +
      (∑ k ∈ range 2, sign (update e Super.Axis.edge k) * ((inner k).sums [uD.1, high]).val x.W e + ∑ k ∈ range 2, sign (update e Super.Axis.edge k) * (top k "scan/less_top").val x.W e) := by
    have a k : (K.sums (Scene.ahead k)).val x.W e = (top k "scan/less_top").val x.W e + ((inner k).sums [uD.1, high]).val x.W e := congrArg (·.val x.W e) (same k)
    unfold windowed; simp only [a]; show (if _ then (K.sums Reach.MambaRules.past).val x.W e - _ else _) = _
    obtain z | z := Nat.le_one_iff_eq_zero_or_eq_one.1 w1 <;>
      simp [sign, sum_range_succ, z, update_of_ne (show Super.MambaRules.window ≠ Super.Axis.edge by decide), -Ex.sums_cons] <;> ring
  have c : ¬M.spans ≤ 32 := by simp [deal_sizes]
  rw [last]; unfold windowAt; unfold Hots at hh; unfold edgeDigits at hh ⊢
  simp only [is_far ok, past, ← w, if_neg c, if_true, Bool.toNat_true, List.map, List.length, List.range_succ, List.range_zero, List.nil_append, List.cons_append, spanDigits,
    List.getElem!_cons_zero, List.getElem!_cons_succ] at hh ⊢
  obtain _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩⟩ := hh
  have chunk {D ξ ε n c} (name) (p : ℕ → ℕ → Bool) (U : Dict.Valid ([markD] ++ D)) (s : G.keyed ++ onHeads [edgeD] ⊆ D) (y : Match D ξ ε) (j : Z.In D ξ)
      (hm : (⟨.data, 0, name⟩, [7, 1, 31], truth fun a s b => p (counted a s) b) ∈ Reach.MambaRules.small := by in_small) :=
    digit_by (n := n) (c := c) (A := keyChunks) (own := Hybrid.Bounds.order) (p := p) (z := datum name [keyUp, keySlot, Nemotron.Axis.mark]) h0 U
      (List.Subset.trans (List.subset_append_right ..) s) y j fun ξ ε y => by
        rw [datum_val d y.ok _ _ _ hm, show Hybrid.Bounds.order = Far.counted from rfl, (seat y (List.subset_append_of_subset_right _ (List.Subset.trans (List.subset_append_left ..) s))).1]; rfl
  simp only [List.zip_cons_cons, List.zip_nil_left, Scan.aheads, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  rw [Int.cast_add, Int.cast_mul, Int.cast_add]; refine congrArg₂ _ rfl (congrArg₂ _ ?_ ?_)
  · refine (m.sumOn' (E := [edgeD, uD, hD]) V'.tail (g := fun e => sign e * (inner (e Super.Axis.edge)).val x.W e) fun ξ ε y u => ?_).trans ?_
    · have j := In.append (KindZone.all ([edge] ++ ([axis "upper_span" _] ++ ([axis "high_span" 32] ++ [])))) iz V'.tail u
      have a := y.get (v := keyspan room) (A := [keySpan]) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))); rw [index_one] at a
      have b := (y.radix (E := [uD, hD]) (by part_of)).1
      have s : (Nemotron.Axis.key, [Model.key]) :: onHeads [edgeD] ⊆ [edgeD, uD, hD] ++ (G.keyed ++ onHeads [windowD]) :=
        List.cons_subset.2 ⟨.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), by part_of⟩
      have s0 : onHeads [edgeD] ⊆ [edgeD, uD, hD] ++ (G.keyed ++ onHeads [windowD]) := List.Subset.trans (List.subset_cons_self ..) s
      have s1 := (List.cons_subset (a := uD)).2 ⟨List.Mem.tail _ (.head _), s0⟩; have s2 := (List.cons_subset (a := hD)).2 ⟨List.Mem.tail _ (.tail _ (.head _)), s0⟩
      rw [chunk "scan/same_top" (· = ·) V' (by part_of) y j]
      rw [digit_near uD.1 _ h1 V' s1 y j (g "super/less_upper" _ fun a b _ => a < b), digit_near uD.1 _ h1 V' s1 y j (g "super/same_upper" _ fun a b _ => a = b),
        digit_near high _ h2 V' s2 y j (g "mamba/less" _ fun a b _ => a < b), digit_near high _ h2 V' s2 y j (g "super/same_high" _ fun a b _ => a = b),
        digit_near Nemotron.Axis.key _ h3 V' s y j (g "mamba/less" _ fun a b _ => a < b), signs y (by part_of), ← a]
      simp only [show index [axis "upper_span" (ceilDiv M.spans 32), axis "high_span" 32] ξ = _ from b.symm]
      have e k n z vs : markedBy i k n (KL.Mamba.known z [[vs], [Nemotron.Axis.mark]]) = marked i k n z [vs] := rfl
      have e' k z : markedBy i k 0 (datum z [keyUp, keySlot, Nemotron.Axis.mark]) = top k z := rfl
      simp [inner, e, e']; split <;> ring
    · refine congrArg _ (sum_congr rfl fun k _ => ?_)
      rw [← val_away (v := Super.Axis.edge) (j := k) (z := (inner k).sums _) (of_decide_eq_true (by computes))]
      have n (u : Var) (m : u.name ∈ [68, 69] := by simp) : Super.MambaRules.window ≠ u ∧ Super.Axis.edge ≠ u := by constructor <;> rintro rfl <;> simp at m
      simp only [summed, List.map, sign, update_of_ne (n uD.1 (.head _)).1, update_of_ne (n uD.1 (.head _)).2, update_of_ne (n high).1, update_of_ne (n high).2, update_self, hD, ← mul_sum]; rfl
  · refine (m.sumOn' (E := [edgeD]) V.tail (g := fun e => sign e * (top (e Super.Axis.edge) "scan/less_top").val x.W e) fun ξ ε y u => ?_).trans ?_
    · have j := In.append (KindZone.all ([edge] ++ [])) iz V.tail u
      rw [chunk "scan/less_top" (· < ·) V (by part_of) y j]; rw [signs y (by part_of)]
      simp; exact .inl rfl
    · simp [summed, fun k => val_away (W := x.W) (e := e) (v := Super.Axis.edge) (j := k) (z := top k "scan/less_top") (of_decide_eq_true (by computes))]
theorem marking_far {m} [Kit K] (d : ∀ x, H x → Based Reach.MambaRules.data x.W) : letI := far i; letI := geoFar i ok
    ∀ [Zn Z] [Kinded Z m], Marking K Z H m i := marking_by_groups (geoFar i ok) d
end Readable.Direct.Mamba
