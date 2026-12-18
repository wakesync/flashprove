-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A layout's sizes by tests that go through each list once. -/
import Direct.LaidKey
import Consts.Apart
import Consts.Str
open KL Readable Model
namespace Consts
inductive Keyed (α : Type) | nil | node (l : Keyed α) (k : ℕ) (x : α) (r : Keyed α)
namespace Keyed
variable {α : Type}
noncomputable def put (T : Keyed α) (k : ℕ) (x : α) : Keyed α := T.rec (node nil k x nil) fun l j y r a b => Bool.rec (node a j y r) (node l j y b) (j.ble k)
noncomputable def find (T : Keyed α) (k : ℕ) : Option α := T.rec none fun _ j y _ a b => Bool.rec (Bool.rec a b (j.ble k)) (some y) (j.beq k)
noncomputable def of (key : α → ℕ) (l : List α) : Keyed α := l.rec nil fun x _ T => T.put (key x) x
theorem find_put {T : Keyed α} {k j x y} (h : (T.put k x).find j = some y) : y = x ∨ T.find j = some y := by
  have f l i (z : α) r : find (node l i z r) j = bif i.beq j then some z else bif i.ble j then r.find j else l.find j := by unfold find; dsimp only; cases i.beq j <;> cases i.ble j <;> rfl
  induction T with
  | nil => erw [f] at h; revert h; cases k.beq j <;> cases k.ble j <;> rintro ⟨⟩ <;> exact .inl rfl
  | node l i z r a b =>
    rw [show put (node l i z r) k x = bif i.ble k then node l i z (r.put k x) else node (l.put k x) i z r by unfold put; dsimp only; cases i.ble k <;> rfl] at h
    revert h; cases i.ble k <;> simp only [cond_true, cond_false, f] <;> cases i.beq j <;> cases i.ble j <;> first | exact a | exact b | exact .inr
theorem find_mem {key k y} : ∀ {l : List α}, (of key l).find k = some y → y ∈ l
  | [], h => nomatch h | _ :: _, h => (find_put h).elim (· ▸ .head _) fun h => .tail _ (find_mem h)
end Keyed
abbrev Named := String × Spec.Nm × List ℕ
noncomputable def code (s : String) : ℕ := (numberOf (bytes s)).mod 2305843009213693951
noncomputable def book (names : List Named) := Keyed.of (code ·.1.1) names.zipIdx
/-- Spot.fits at a given placement, but for the oracle's own test. -/
def sized (x : Spot) (t : Placement) (cards : ℕ) : Bool :=
  (x.groups.flatten = x.head ++ x.lines ++ x.entries ++ x.limbs ∧ x.groups.map (KL.volume <| KL.tops ·) = x.sizes) ∧ (0 ∉ x.rows ++ x.columns ++ x.limb ∧ x.rows.length + x.columns.length + x.limb.length < 64) ∧
  (x.rows.prod = cards * t.rows ∧ x.columns.prod ≤ t.pitch) ∧ (0 < x.form → x.rows.head? = cards) ∧ x.form ≤ 1
def before (s t : Placement) : Prop := s.first + s.rows * s.pitch ≤ t.first
instance : DecidableRel before := fun _ _ => Nat.decLe ..
variable (B : Keyed (Named × ℕ)) (limb : List ℕ) (cards run rows : ℕ)
noncomputable def oracleOk (q : (String × List Shape) × Kept) : Bool := let k := q.2
  (k.fits cards run 1 ∧ k.first + cards * k.rows ≤ rows ∧ q.1.2.length = k.tensors.length ∧ ∀ p ∈ List.range k.parts.length, (k.tensors.filter (·.part.beq p)).IsChain before) &&
  (q.1.2.zip k.tensors).all fun y => (B.find (code y.1.name)).any fun n => (numberOf (bytes n.1.1)).beq (numberOf (bytes y.1.name)) && sized { spot n.1.2.1 y.1 n.1.2.2 k 0 with limb } y.2 cards
noncomputable def place (s : String) : ℕ := (B.find (code s)).elim 0 (·.2)
variable {B limb cards run rows}
theorem fitting {names filed} {layout : List Kept} (each : (filed.zip layout).all (oracleOk (book names) limb cards run rows) = true) (own : names.zipIdx.all (fun q => (place (book names) q.1.1).beq q.2) = true)
    (once : fresh (((outline filed).flatten.map (·.1)).map (place (book names))) 0 = true) (kinds : fresh ((names.map (·.2.1)).map nameCode) 0 = true)
    (rest : filed.length = layout.length ∧ names.length ≤ (outline filed).flatten.length ∧ layout.Pairwise fun x y => x.first + cards * x.rows ≤ y.first ∨ y.first + cards * y.rows ≤ x.first) :
    Fitting names filed layout limb cards run rows := by
  have nodup : (names.map (·.1)).Nodup := .of_map (place (book names)) (by
    rw [← List.zipIdx_map_fst 0 names, List.map_map, List.map_map, List.zipIdx_map_fst, List.map_congr_left (g := Prod.snd) fun q m => by exact Nat.eq_of_beq_eq_true (List.all_eq_true.1 own q m), List.zipIdx_map_snd]; exact List.nodup_range')
  replace once := (fresh_ok once).1.of_map; replace kinds := apart kinds
  simp only [List.all_eq_true, oracleOk, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at each
  have at' q (m : q ∈ filed.zip layout) x i (u : (x, i) ∈ q.1.2.zipIdx) : i < q.2.tensors.length ∧ ∃ n, (x.name, n) ∈ names ∧ sized { spot n.1 x n.2 q.2 0 with limb } q.2.tensors[i]! cards := by
    obtain ⟨⟨-, -, len, -⟩, h⟩ := each q m; obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 u)
    obtain ⟨n, f, e, s⟩ := h (q.1.2[i], q.2.tensors[i]) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
    exact ⟨len ▸ lt, n.1.2, bytes_inj (numberOf_inj (Nat.eq_of_beq_eq_true e)) ▸ List.fst_mem_of_mem_zipIdx (Keyed.find_mem f), by rwa [getElem!_pos q.2.tensors i (len ▸ lt)]⟩
  have sub : ((spotsOf names filed layout limb).map (·.1)).Sublist ((outline filed).flatten.map (·.1)) := by
    rw [outline, ← List.map_fst_zip (l₁ := filed) rest.1.le, List.map_map, ← List.flatMap_def, List.map_flatMap, List.map_fst_zip rest.1.le, spotsOf, List.map_flatMap]
    refine List.Sublist.flatMap_right _ fun ⟨⟨_, o⟩, k⟩ _ => ?_
    dsimp only [Function.comp]; rw [List.map_map]; conv_rhs => rw [← List.zipIdx_map_fst 0 o, List.map_map]
    induction o.zipIdx with
    | nil => exact .slnil
    | cons x l ih => rw [List.filterMap_cons]; cases names.lookup x.1.name; exacts [.cons _ ih, .cons_cons _ ih]
  refine ⟨fun q m => ?_, decide_eq_true ⟨List.all_eq_true.2 (List.forall_mem_map.2 fun q m => ?_), List.pairwise_map.2 (.and ?_ (List.pairwise_flatMap.2 ⟨fun ⟨⟨_, o⟩, k⟩ m => ?_, ?_⟩))⟩, nodup,
    (((once.subperm fun s m => ?_).perm_of_length_le (by simpa only [List.length_map] using rest.2.1)).symm)⟩
  · simp only [spotsOf, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at m; obtain ⟨⟨⟨_, o⟩, k⟩, m, ⟨x, i⟩, u, n, v, rfl⟩ := m
    obtain ⟨lt, n', w, s⟩ := at' _ m x i u; obtain rfl : n' = n := congrArg (·.2) (List.inj_on_of_nodup_map nodup w (mem_lookup v) rfl)
    obtain ⟨a, b, c, d, e⟩ := of_decide_eq_true s; exact decide_eq_true ⟨a, b, c, ⟨lt, (each _ m).1.1⟩, d, fun h => absurd h (not_lt.2 e)⟩
  · simp only [spotsOf, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at m; obtain ⟨⟨⟨_, o⟩, k⟩, m, ⟨x, i⟩, u, n, v, rfl⟩ := m
    exact decide_eq_true (each _ m).1.2.1
  · exact (List.pairwise_map.1 (once.sublist sub)).imp_of_mem fun a b n e => n (congrArg (·.1) (List.inj_on_of_nodup_map kinds (spotsOf_named a).1 (spotsOf_named b).1 e))
  · refine List.pairwise_filterMap.2 ((show o.zipIdx.Pairwise (·.2 < ·.2) from List.pairwise_map.1 (List.zipIdx_map_snd .. ▸ List.pairwise_lt_range')).imp_of_mem ?_)
    rintro ⟨x, i⟩ ⟨y, j⟩ a b lt _ u _ v; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 u; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 v
    have hi := (at' _ m x i a).1; have hj := (at' _ m y j b).1; obtain ⟨⟨f, -, -, c⟩, -⟩ := each _ m
    refine .inr (.inr ⟨rfl, or_iff_not_imp_left.2 fun e => .inl ?_⟩)
    change ¬k.tensors[i]!.part ≠ k.tensors[j]!.part at e; change before k.tensors[i]! k.tensors[j]!; rw [getElem!_pos k.tensors i hi, getElem!_pos k.tensors j hj] at *
    obtain ⟨_, p, -⟩ := (Option.any_eq_true ..).1 ((of_decide_eq_true f).2.2 _ (List.getElem_mem hi)).2
    have : Trans before before before := ⟨fun a b => by unfold before at *; omega⟩
    exact List.pairwise_iff_getElem.1 (List.pairwise_filter.1 (List.isChain_iff_pairwise.1 (c _ (List.mem_range.2 (List.getElem?_eq_some_iff.1 p).1)))) i j hi hj lt (Nat.beq_refl _) (not_not.1 e ▸ Nat.beq_refl _)
  · refine (List.pairwise_map.1 (List.map_snd_zip (l₁ := filed) rest.1.ge ▸ rest.2.2)).imp ?_
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h _ a _ b; obtain ⟨_, -, a⟩ := List.mem_filterMap.1 a; obtain ⟨_, -, b⟩ := List.mem_filterMap.1 b
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 b; exact h.imp_right .inl
  · rw [outline, ← List.map_fst_zip (l₁ := filed) rest.1.le] at m
    simp only [List.mem_map, List.mem_flatten] at m; obtain ⟨_, ⟨_, ⟨_, ⟨q, m, rfl⟩, rfl⟩, u⟩, rfl⟩ := m; obtain ⟨x, y, rfl⟩ := List.mem_map.1 u
    obtain ⟨i, u⟩ := List.mem_iff_getElem?.1 y; obtain ⟨-, n, w, -⟩ := at' q m x i (List.mk_mem_zipIdx_iff_getElem?.2 u); exact List.mem_map_of_mem w
theorem model_fits [M : Model] (h : Fitting weightNames filedOracles modelLayout [] M.cards (M.rowLength / M.cards) (M.cards * modelFrame.rows.sum)) (k : decide (outline modelOracles = outline filedOracles ∧
    extents modelOracles = extents filedOracles ∧ ∀ o ∈ modelOracles ++ filedOracles, ∀ x ∈ o.2, ∀ a ∈ x.rows ++ x.columns, a.masks = []) = true) : modelFits :=
  decide_eq_true ⟨⟨List.all_eq_true.2 h.fits, h.apart⟩, of_decide_eq_true k, h.nodup, (of_decide_eq_true k).1 ▸ h.all⟩
open Bfloat in
theorem float_fits [M : Bfloat] {words more oracles} (h : Fitting (weightNames words more) oracles (layout oracles) [4] M.cards (M.rowLength / 4 / M.cards) (M.cards * (stackFrame oracles).rows.sum)) : fits words more oracles :=
  decide_eq_true ⟨⟨List.all_eq_true.2 (List.forall_mem_map.2 h.fits), h.apart⟩, h.nodup, h.all⟩
/-- The stock safeguard, with room in a line of this width. -/
def Stock (t : Ends.Terms) (vocabulary width : ℕ) : Prop := (t.heats = 0 ∧ t.members = 0 ∧ t.pool = 0 ∧ t.test = {}) ∧ t.anchored ∧ t.vocabulary = vocabulary ∧ 5 * (3 + t.question + t.prompted.getD 0) ≤ width
def stock (vocabulary : ℕ) : Ends.Terms := ⟨{ question := 0, anchored := true }, vocabulary, 0, 0⟩
theorem guard_fits [O : Outline] {v A} (s : Stock O.terms v (volume channels)) (h : @guardFits ⟨stock v, O.cards, 0, 0, layers, channels, embeddingLines, [], A⟩) : guardFits := by
  obtain ⟨⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩ := O; obtain ⟨⟨-, -, -, ⟨⟩⟩, a, -, b⟩ := s; obtain ⟨c, d, e, f, -⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨c, d, e, f, a, rfl, b⟩
theorem lines : volume (cutLines 262144 8 4) = 8 * 64 * 16 * 32 := by kern
open Klv Ends Bridge
abbrev tenAt (S : Ten.Settings) (row : ℕ) : Readable.Model := { settings := S, terms := stock S.dims.tokens, cards := 8, slots := 0, spans := 0, rowLength := row, symbols := 0 }
abbrev floatAt (Z : Bf16.Frame) (row : ℕ) : Bfloat := { frame := Z, terms := stock 262144, cards := 8, slots := 0, spans := 0, atOnce := 0, rowLength := row, symbols := 0 }
abbrev idle (M : Readable.Model) : Readable.Model := { M with terms := stock dims.tokens, slots := 0, spans := 0, symbols := 0, unshown := [], packed := false, spanAxes := [axis "span" 0] }
theorem idle_fits (M : Readable.Model) : @modelFits (idle M) = modelFits ∧ @evenlyCut (idle M) = evenlyCut := by
  have a : @modelOracles (idle M) = modelOracles := rfl
  have b : @filedOracles (idle M) = filedOracles := rfl
  have c : @weightNames (idle M) = weightNames := rfl
  have d : @modelLayout (idle M) = modelLayout := by unfold modelLayout; rw [a]; rfl
  have e : (@modelFrame (idle M)).rows = modelFrame.rows := by unfold modelFrame; rw [d]; rfl
  exact ⟨by unfold modelFits modelSpots; rw [a, b, c, d, e]; rfl, rfl⟩
variable {x : Inputs} {passes K X L N H} {A : Asides} (h : key x passes = .ok K) (e : x.texts = .ok X) (lay : L ∈ X.layout) (door : A.batch.door.lets True) {n : ℕ}
/-- **The sizes at a key in integers**, from those at no batch. -/
theorem ten_fits {S} (fit : let _ := tenAt S x.rowLength; modelFits ∧ guardFits ∧ evenlyCut) (s : Stock x.terms S.dims.tokens S.dims.width) (slots spans) :
    let _ : Readable.Model := { x with settings := S, cards := 8, spans, slots }; modelFits ∧ guardFits ∧ evenlyCut := by
  intro M; have k := (idle_fits M).2.symm.trans fit.2.2
  exact ⟨(idle_fits M).1.symm.trans fit.1, guard_fits (O := _) ((of_decide_eq_true k).1.symm ▸ s :) fit.2.1, k⟩
include h e lay door
section
variable {S} (fit : let _ := tenAt S x.rowLength; modelFits ∧ guardFits ∧ evenlyCut) (s : Stock x.terms S.dims.tokens S.dims.width) (t : TenTests (byLayer n (tenShapes S)) S) (ok : S.ok ∧ S.full)
include fit s t ok
theorem placed_ten (U : x.lineup = .ten S) : WellLaid (K.papers N H A) ⟨L, x.lineup⟩ := by
  have F := in_frames h e N H A door; have f := ten_fits fit s; rw [Inputs.texts, U] at e; cases e; cases lay; rw [U]
  exact InFrames.ten (M := _) F (f ..) t ok ⟨s.1.1, s.2.2.1⟩
theorem placed_every {l P k} (U : x.lineup = .every ⟨S, l⟩ P k) (far : Every.full S) : WellLaid (K.papers N H A) ⟨L, x.lineup⟩ := by
  have F := in_frames h e N H A door; have f := ten_fits fit s; rw [Inputs.texts, U] at e; cases e; cases lay; rw [U]
  exact InFrames.every (M := _) F (f ..) t ok ⟨s.1.1, s.2.2.1⟩ far
end
variable {Z k} (s : Stock x.terms 262144 Z.width) (cut : let _ := floatAt Z x.rowLength; guardFits ∧ volume channels = Z.width ∧ 0 < Z.width) (small : gains Z)
include s cut small
section
variable (fit : let _ := floatAt Z x.rowLength; Bfloat.fits (Bf16.words Z) [] Bfloat.oracles) (t : FloatTests (byLayer n (setShapes (base Z 64 16).sets)) (base Z 64 16))
include fit t
theorem placed_exact (U : x.lineup = .exact Z 64 16 k) : let T := K.papers N H A; (∀ W ∈ x.lineup.whole (unshared T ⟨L, x.lineup⟩) T.terms.toManner, W.ok) → WellLaid T ⟨L, x.lineup⟩ := by
  have F := in_frames h e N H A door; rw [Inputs.texts, U] at e; cases e; cases lay; rw [U]
  obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩ := x; obtain ⟨⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, -, ⟨⟩, -⟩ := id s
  refine InFrames.exact (M := _) F (guard_fits (O := _) (cut.2.1.symm ▸ s :) cut.1) small lines fit t ?_
  rw [pairAt, F.terms]; exact List.forall_mem_singleton.2 (@Matches.mk (_) _ rfl rfl ((Nat.sub_add_cancel cut.2.2).trans cut.2.1.symm) lines.symm rfl rfl (show 8 * 64 * 16 * 32 = 262144 from rfl))
theorem placed_far {P} (U : x.lineup = .far Z 64 16 k P) (plain : x.terms.clamps = false ∧ x.terms.prompted = none) : let T := K.papers N H A; let L : Setup := ⟨L, x.lineup⟩
    (∀ W ∈ x.lineup.distant (unshared T L) T.terms.toManner, W.ok) → WellLaid T L ∧ ∃ w : (T.guarded (pairMeaning T L)).model.Weights, L.lineup.hushed (L.at .weight w.1 w.1) := by
  have F := in_frames h e N H A door; rw [Inputs.texts, U] at e; cases e; cases lay; rw [U]
  obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩ := x; obtain ⟨⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, -, ⟨⟩, -⟩ := id s; obtain ⟨⟨⟩, ⟨⟩⟩ := plain
  refine InFrames.far (M := _) F (guard_fits (O := _) (cut.2.1.symm ▸ s :) cut.1) small lines fit t ?_
  rw [pairAt, F.terms]; exact List.forall_mem_singleton.2 (@Matches.mk (_) _ rfl rfl ((Nat.sub_add_cancel cut.2.2).trans cut.2.1.symm) lines.symm rfl rfl (show 8 * 64 * 16 * 32 = 262144 from rfl))
end
theorem placed_hybrid {S} (U : x.lineup = .hybrid Z S 64 16 k)
    (fit : let _ : Mixed := { floatAt Z x.rowLength with sizes := S }; let m := volume Mixed.tenants.rows; Bfloat.fits (S.plan Z).shapes [("all/tenants", [m])] Mixed.oracles ∧ m = Bf16.Mix.Sizes.bits Z ∧ Z.mix = [] ∧ Z.bound = false)
    (t : MixTests (byLayer n (setShapes ((base Z 64 16).sets ++ (S.laid Z).sets))) (base Z 64 16) (S.laid Z)) (tidy : S.tidy Z) : let T := K.papers N H A; let L : Setup := ⟨L, x.lineup⟩
    x.lineup.suits (unshared T L) → (∀ Y ∈ x.lineup.blend (unshared T L) T.terms.toManner, Y.toWhole.ok) → WellLaid T L := by
  have F := in_frames h e N H A door; rw [Inputs.texts, U] at e; cases e; cases lay; rw [U]
  obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩ := x; obtain ⟨⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, -, ⟨⟩, -⟩ := id s
  refine InFrames.hybrid (M := _) F (guard_fits (O := _) (cut.2.1.symm ▸ s :) cut.1) small lines fit.2 fit.1 t tidy ?_
  rw [pairAt, F.terms]; exact List.forall_mem_singleton.2 (@Matches.mk (_) _ rfl rfl ((Nat.sub_add_cancel cut.2.2).trans cut.2.1.symm) lines.symm rfl rfl (show 8 * 64 * 16 * 32 = 262144 from rfl))
end Consts
