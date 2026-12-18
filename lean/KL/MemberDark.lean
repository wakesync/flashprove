-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberDark.lean: a member switches on no kind that its frame leaves out. -/
import KL.MemberLined
import KL.MemberWithinKit
import KL.ReadFrame
import KL.ReadInts
import KL.MemberGeneralOf
import KL.MemberHybridSeated
namespace KL.Menu
open Spec Narrow Eval
open Dsl (Value Model mayHave)
attribute [-instance] Depth.plain
attribute [local instance] Depth.reach
variable {σ : String → Value} {forms ts : List Value} {t : Value}
def Bare (a : Value) : Prop := ¬a matches .choice .. | .once ..
theorem unfolded_admits : ∀ {s : Value}, Admits σ s t → ∃ a ∈ s.unfolded, Bare a ∧ Admits σ a t
  | .choice .., h => by rw [Admits] at h; exact h.elim (fun h => (unfolded_admits h).imp fun _ => .imp_left (List.mem_append_left _)) fun h => (unfolded_admits h).imp fun _ => .imp_left (List.mem_append_right _)
  | .once _ x, h => by rw [Admits] at h; exact unfolded_admits (s := x) h.2
  | .atom _, h | .node .., h | .list _, h | .byLayer _, h | .size .., h | .upTo .., h | .secret, h | .automaton .., h | .times .., h => ⟨_, .head _, nofun, h⟩
/-- All that admits t passes. -/
def Tells (t : Value) (p : Value → Bool) : Prop := ∀ σ a, Bare a → Admits σ a t → p a
theorem tells_node {n} (h : t.isNode n) : Tells t (·.isNode n) := fun σ a b k => by
  cases t <;> try cases h
  rcases a with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [Admits, Bare, IsConstant, Value.parts, Value.isNode]
theorem tells_word {n} (h : t = .word n) (no : n ≠ "all" := by decide) : Tells t (·.isWord n) := fun σ a b k => by
  rcases a with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [Admits, Bare, IsConstant, Value.parts, Value.isWord]
theorem tells_int {n : ℕ} (h : t = .int n) : Tells t (·.may n) ∧ (0 < n → Tells t fun x => 0 < x.most ∨ x = .secret) := by
  refine ⟨fun σ a b k => ?_, fun z σ a b k => ?_⟩ <;> rcases a with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [Admits, Bare, IsConstant, Value.parts, Value.may, Value.most] <;> omega
def noded : Value → List String → Bool | _, [] => true | t, k :: l => t matches .node .. ∧ noded (t.field k) l
theorem down_path : ∀ {path : List String} {l : List Value} {t}, noded t path → (∃ a ∈ l, Bare a ∧ Admits σ a t) → ∃ a ∈ path.foldl (fun l key => l.flatMap (·.field key |>.unfolded)) l, Bare a ∧ Admits σ a (path.foldl (·.field ·) t)
  | [], _, _, _, h => h
  | k :: r, _, .node n _, c, ⟨a, m, b, h⟩ => down_path (path := r) (of_decide_eq_true c).2 <| by
    have := tells_node (n := n) (by simp [Value.isNode]) σ a b h; cases a <;> try cases this
    exact (unfolded_admits ((node_admits h).2.2 k)).imp fun _ => .imp_left fun u => List.mem_flatMap.2 ⟨_, m, u⟩
/-- The forms of a layer admit these blocks. -/
def Taken (forms ts : List Value) : Prop := (∃ l, .list l ∈ forms ∧ l.length = ts.length) ∧ ∀ t ∈ ts, ∃ σ, ∃ b ∈ forms.flatMap (·.items.flatMap (·.alternatives)), Bare b ∧ Admits σ b t
theorem Taken.some (h : Taken forms ts) : decide (forms ≠ []) := decide_eq_true (List.ne_nil_of_mem h.1.choose_spec.1)
theorem Taken.has (h : Taken forms ts) (m : t ∈ ts) {name path p} (k : Tells (path.foldl (·.field ·) t) p := by exact fun _ _ _ _ => rfl) (n : (t.isNode name && noded t path) = true := by computes) : mayHave forms name path p := by
  obtain ⟨σ, b, u, x, y⟩ := h.2 t m; rw [Bool.and_eq_true] at n; obtain ⟨a, v, z⟩ := down_path n.2 ⟨b, List.mem_singleton_self _, x, y⟩
  exact List.any_eq_true.2 ⟨b, u, decide_eq_true ⟨tells_node n.1 σ b x y, List.any_eq_true.2 ⟨a, v, k σ a z.1 z.2⟩⟩⟩
theorem super_text {far Z n y j} (T : Taken forms ((Hybrid.layer far Z n y j).map Hybrid.scheme.written)) (f) : let on k : Prop := Super.Hybrid.lit y j k
    List.Forall₂ (fun (p : Prop) (b : Bool) => p → b) [True, ¬on "through", on "through", ¬on "through" ∧ ¬on "wide", ¬on "through" ∧ on "wide", on "attention", ¬on "attention", ¬on "attention" ∧ ¬on "three_bytes", ¬on "attention" ∧ on "three_bytes"] (Dsl.Scheme.hybrid.kinds f forms).2 := by
  simp only [Hybrid.layer, Hybrid.first, Hybrid.last, Bool.not_eq_true] at T ⊢
  generalize Super.Hybrid.lit y j "through" = a, Super.Hybrid.lit y j "wide" = b, Super.Hybrid.lit y j "attention" = c, Super.Hybrid.lit y j "three_bytes" = d at *
  refine .cons (fun _ => T.some) (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))))
  · rintro rfl; exact T.has (.head _)
  · rintro rfl; obtain ⟨l, x, u⟩ := T.1; exact List.any_eq_true.2 ⟨_, x, decide_eq_true u⟩
  iterate 2 rintro ⟨rfl, rfl⟩; exact T.has (.head _) (tells_word (by computes))
  iterate 2 · rintro rfl; cases a; exacts [T.has (.tail _ (.head _)), T.has (.head _)]
  all_goals rintro ⟨rfl, rfl⟩; cases a; exacts [T.has (.tail _ (.head _)) (tells_int (by computes)).1, T.has (.head _) (tells_int (by computes)).1]
theorem wide_text [Reach] [Z : Broad.Shape] {x y} (T : Taken forms [(General.attentionOf x y).written, (General.tiledOf y).written]) (f) : let on k := Broad.lit y k = 1
    List.Forall₂ (fun (p : Prop) (b : Bool) => p → b) [True, ¬on "experts", on "experts", on "q", on "k", on "o", on "down"] (Dsl.Scheme.general.kinds f forms).2 := by
  refine .cons (fun _ => T.some) (.cons (fun z => ?_) (.cons (fun z => ?_) (.cons (fun z => ?_) (.cons (fun z => ?_) (.cons (fun z => ?_) (.cons (fun z => ?_) .nil)))))) <;>
    simp only [General.attentionOf, General.tiledOf, General.headScale, General.outScale, z, if_true, if_false] at T
  · exact T.has (.tail _ (.head _)) (tells_int (by computes)).1
  · exact T.has (.tail _ (.head _)) ((tells_int (n := Z.k + 1) (by computes)).2 Z.k.succ_pos)
  iterate 3 exact T.has (.head _) (tells_node (by computes))
  exact T.has (.tail _ (.head _)) (tells_node (by computes))
theorem lit_of {α} {q : α → Prop} {z : Prop} {l ps bs} (h : List.Forall₂ (fun a p => q a → z ∧ p) l ps) (n : l.length = bs.length) (k : z → List.Forall₂ (fun (p : Prop) (b : Bool) => p → b) ps bs) {r : α → Prop} : List.Forall₂ (fun a (b : Bool) => r a → q a → b) l bs :=
  List.forall₂_iff_get.2 ⟨n, fun _ u v _ x => have := h.get u (h.length_eq ▸ u) x; (k this.1).get _ v this.2⟩
theorem bit_of_mem {j} : ∀ {l : List ℕ}, j ∈ l → (l.foldr (2 ^ · ||| ·) 0).testBit j
  | _ :: _, .head _ => by simp | _ :: _, .tail _ m => by simp [bit_of_mem m]
variable {spec : Dsl.Spec} [P : Depth] {D : Llama.Dial} {w : Tensors} {family : Model} {parts p}
def Owner.kinds : Owner → List String
  | .ints => ["block", "plain", "experts", "near", "far"] | .super => ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"] | _ => ["block", "plain", "experts", "q", "k", "o", "down"]
omit P in
theorem kinds_are : ∀ q ∈ kindNames.zipIdx, q = ("all/identity", 0) ∨ ∃ x ∈ [(Owner.ints, 1), (.super, 6), (.wide, 15)], ownerOf ("mask/" ++ q.1) = x.1 ∧ ∃ y ∈ x.1.kinds.zipIdx, q.2 = x.2 + y.2 ∧ "mask/" ++ q.1 = "mask/" ++ x.1.word ++ "/" ++ y.1 ∧
    (q.1 ∉ ["ints/near", "ints/far"] → y.1 ∉ ["near", "far"]) := by decide +kernel
variable (h : spec.framed = .ok (.menu P D)) (s : fulfilled D) (m : family ∈ spec.families) (c : piles layers p family)
include h s
theorem Housed.chosen {who S} {read : Tensors → Network S} {N} (H : Housed D who read N parts w) (has : who.Present) : Chosen (nearby D) w (familyOf D who) ∧ (familyOf D who).Format w := by
  have y := framed_parted h; have n := near_format s H.format.1; obtain ⟨F, C⟩ := Menu.chosen (plain_nearby (near_suited s).1 y).ok n.1; have m := (mem_present (D := D) y).2 ⟨who, has, rfl⟩
  exact ⟨(C.others _ m).resolve_right (fun z => one_ne_zero (H.lit.symm.trans (name_of (D := D) who ▸ z))) ▸ C, n.2 _ m⟩
include m c
theorem dark_of {who S} {read : Tensors → Network S} {N} (H : Housed D who read N parts w) (has : who.Present) (a : (read w).Instantiates family) {f : ℕ → List S.Block} (e : (read w).layers = (List.range (depth w)).map f)
    (first : ∀ forms, (who, (S.numerics.kinds Depth.far forms).1) ∈ [(Owner.ints, 1), (.super, 6), (.wide, 15)])
    (on : ∀ i < layers, ∀ forms, (i < depth w → Taken forms ((f i).map S.written)) → List.Forall₂ (fun k (b : Bool) => Depth.far ∨ k ∉ ["near", "far"] → w (i + 1) ("mask/" ++ who.word ++ "/" ++ k) [0] ≠ 0 → b) who.kinds (S.numerics.kinds Depth.far forms).2) : Dark w := fun i k u => by
  obtain ⟨u, near⟩ := List.mem_filter.1 u; unfold lacking at u; split at u; · cases u
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ‹_›; obtain ⟨⟨-, -, deep⟩, ⟨far, -⟩, -⟩ := framed_sizes h
  have kinds : Depth.kinds = spec.kinds := by obtain ⟨_, _, _, e, -⟩ := Dsl.Spec.framed_ok h; cases e; unfold Depth.kinds Dsl.Spec.graded; cases spec.far <;> rfl
  rw [kinds] at u; obtain x | x : spec.kinds = _ ∨ spec.kinds = _ := ite_eq_or_eq .. <;> rw [x] at u; · cases u
  have lt : i < layers := by by_contra g; simp [← deep, not_lt.1 g] at u
  simp only [Nat.succ_sub_one, List.getElem?_map, List.getElem?_range (deep ▸ lt), Option.map_some, Option.elim_some, List.mem_map, List.mem_filter, decide_eq_true_eq] at u
  obtain ⟨q, ⟨named, off⟩, rfl⟩ := u; refine by_contra fun z => off (bit_of_mem ?_)
  obtain ⟨⟨name, -⟩, σ, a, -⟩ := a; obtain ⟨-, x, v, g, most, a⟩ := piles_ok c a; simp only [e, List.length_map, List.length_range, List.getElem_map, List.getElem_range] at g most a
  obtain rfl | ⟨o, r, own, y, t, place, key, n⟩ := kinds_are q named
  · have := (H.chosen h s has).1.skip i lt; refine List.mem_append_left _ (by rw [if_pos (.inr ?_)]; exact .head _)
    refine le_trans (List.min?_getD_le_of_mem (List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, m, v⟩))) (le_trans ?_ (not_lt.1 fun l => z (this.trans (if_pos l))))
    cases x <;> first | exact g.elim | exact g.le | exact g.1
  have := layers_le; obtain rfl : o.1 = who := by_contra fun ne => z (congrFun (H.others _ (by clear * - r; revert o; decide) ne _ _ ((owner_low (by omega) _).trans own)) _)
  have all := on i lt (family.layerForms i) fun l => by
    have sub : (layerAt x i).alternatives ⊆ family.layerForms i := fun b k => List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨v, decide_eq_true (l.trans_le most)⟩, by cases x <;> exact k⟩
    obtain ⟨bs, b1, b2, ⟨r, b3⟩, -⟩ := blocks_admit (a i l).1 (a i l).2
    refine ⟨⟨r, sub b3.1, b3.2⟩, fun t k => ⟨σ, ?_⟩⟩; obtain ⟨b, j, k⟩ := forall₂_right b2 t k; obtain ⟨j, ⟨_, _, rfl⟩, -⟩ := b1 b j
    obtain ⟨_, j, r⟩ := List.mem_flatMap.1 j; exact ⟨_, List.mem_flatMap.2 ⟨_, sub j, r⟩, nofun, k⟩
  obtain ⟨j, t⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 t)
  have b := all.get j (all.length_eq ▸ j) (by simpa only [List.get_eq_getElem, t] using (of_decide_eq_true near).imp_right n) (by simpa only [List.get_eq_getElem, t, ← key] using z)
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, m, List.mem_filterMap.2 ⟨(true, q.2), ?_, rfl⟩⟩)
  have one : (S.numerics.kinds Depth.far (family.layerForms i)).1 = o.2 := by have := first (family.layerForms i); generalize (S.numerics.kinds _ _).1 = n at this; simp only [List.mem_cons, List.not_mem_nil, or_false] at r this; rcases r with rfl | rfl | rfl <;> simpa using this
  rw [name, ← far, one, place, List.mk_add_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem (all.length_eq ▸ j)]; exact congrArg _ b
theorem dark_ints {N} (H : Housed D .ints (Transformer.readInts · D) N parts w) (has : Depth.ints) (a : N.Instantiates family) : Dark w := by
  refine dark_of h s m c H has (H.admitted (fun _ => rfl) _ a) rfl (fun _ => .head _) fun i lt forms T => ?_
  have C := (H.chosen h s has).1; have d : w (i + 1) "mask/ints/block" [0] = _ := C.deep.2 (i + 1) lt; have b := (C.tidy _ C.mem).parts i lt _ (.head _)
  have v (k) (e : kept (intsParts D) .weight k := by computes) : (intsParts D).seen w (i + 1) k = w (i + 1) k := kept.see (W := ofWeights w) e _
  have n (f : Depth.far) := ((further_of s f H.format.1).1.1 has).split i lt; obtain ⟨⟨-, x, -⟩, ⟨far, -⟩, -⟩ := framed_sizes h; rw [Dsl.Spec.far, ← x] at far
  simp only [Family.on, Family.key, name_of, Owner.word, String.reduceAppend, List.map, List.sum_cons, List.sum_nil, List.forall_mem_cons] at b ⊢
  have e1 := v "mask/ints/experts"; have e2 := v "mask/ints/far"; generalize (intsParts D).seen w = y at *
  refine .cons (fun _ z => ?_) (.cons (fun _ z => ?_) (.cons (fun _ z => ?_) (.cons (fun f z => ?_) (.cons (fun f z => ?_) .nil)))) <;> simp only [String.reduceAppend] at z
  · exact (T (by omega)).some
  iterate 2 refine (T (by omega)).has (.tail _ (.head _)) (n := ?_); simp only [Transformer.scheme, Transformer.feedOf, e1]; split <;> first | omega | computes
  all_goals
    replace f := f.resolve_right (by decide); replace n := n f; rw [f, eq_comm, decide_eq_true_eq] at far; dsimp only at n
    refine decide_eq_true ⟨f, (T (by omega)).has (.head _) ?_⟩; simp only [Transformer.scheme, Transformer.attentionOf, e2]
  · rw [if_neg (c := _ ∨ _) (by omega)]; exact tells_node (by computes)
  · rw [if_pos (c := _ ∨ _) (by omega)]; exact tells_word (by computes)
theorem dark_super {N context} (H : Housed D .super (Hybrid.opened context) N parts w) (has : Depth.super) (a : N.Instantiates family) : Dark w := by
  obtain ⟨y, Z, cut, -, e⟩ := Hybrid.opened_is (w := w) (context := context) (framed_parted h)
  refine dark_of h s m c H has (H.admitted (fun _ => rfl) _ a) (congrArg (·.layers) e) (fun _ => .tail _ (.head _)) fun i lt forms T => lit_of (l := Owner.super.kinds) ?_ (by rfl) fun l => super_text (T l) _
  have C := (H.chosen h s has).1; have d : w (i + 1) "mask/super/layer" [0] = _ := C.deep.2 (i + 1) lt; have b : ∀ q ∈ [(_, [_, _]), (_, [_, _]), (_, [_, _]), (_, [_, _])], _ := (C.tidy _ C.mem).parts i lt
  have v : ∀ k ∈ ["through", "wide", "attention", "three_bytes"], Super.Hybrid.lit y (i + 1) k ↔ w (i + 1) ("mask/super/" ++ k) [0] = 1 := fun k u => by
    rw [Super.Hybrid.lit, (cut _ _ _ (by revert k; decide +kernel)).1 fun q x => by simp]; exact decide_eq_true_iff
  simp only [Owner.kinds, Family.on, Family.key, name_of, Owner.word, String.reduceAppend, List.map, List.sum_cons, List.sum_nil, List.forall_mem_cons, List.forall₂_cons, List.Forall₂.nil, and_true] at b v ⊢
  simp only [v] at ⊢; clear v; generalize w (i + 1) "mask/super/layer" [0] = xlayer, w (i + 1) "mask/super/state_space" [0] = xstate_space, w (i + 1) "mask/super/through" [0] = xthrough, w (i + 1) "mask/super/narrow" [0] = xnarrow, w (i + 1) "mask/super/wide" [0] = xwide, w (i + 1) "mask/super/attention" [0] = xattention, w (i + 1) "mask/super/experts" [0] = xexperts, w (i + 1) "mask/super/two_bytes" [0] = xtwo_bytes, w (i + 1) "mask/super/three_bytes" [0] = xthree_bytes at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
theorem dark_wide {N} (H : Housed D .wide General.read N parts w) (has : Depth.broad) (a : N.Instantiates family) : Dark w := by
  refine dark_of h s m c H has (H.admitted (fun _ => rfl) _ a) rfl (fun _ => .tail _ (.tail _ (.head _))) fun i lt forms T => lit_of (l := Owner.wide.kinds) ?_ (by rfl) fun l => wide_text (Z := _) (T l) _
  obtain ⟨C, f⟩ := H.chosen h s has; have d : w (i + 1) "mask/wide/block" [0] = _ := C.deep.2 (i + 1) lt; have b : ∀ q ∈ [("block", ["plain", "experts"]), ("q", ["q"]), ("k", ["k"]), ("o", ["o"]), ("down", ["down"])], _ := (C.tidy _ C.mem).parts i lt
  have o : ∀ k ∈ ["q", "k", "o", "down"], Broad.lit (broadParts.seen w (i + 1)) k = 1 → Broad.lit (broadParts.seen w (i + 1)) "block" = 1 := (General.own (near_suited s).1 has (C.tidy _ C.mem) f (i + 1) lt).2.2.1
  have v : ∀ k ∈ Owner.wide.kinds, Broad.lit (broadParts.seen w (i + 1)) k = w (i + 1) ("mask/wide/" ++ k) [0] := fun k u =>
    congrFun (kept.see (K := broadParts) (kind := .weight) (W := ofWeights w) (by revert k; exact of_decide_eq_true (by computes)) _) _
  simp only [Owner.kinds, Family.on, Family.key, name_of, Owner.word, String.reduceAppend, List.map, List.sum_cons, List.sum_nil, List.forall_mem_cons, List.forall₂_cons, List.Forall₂.nil, and_true] at b v o ⊢
  simp only [v] at o ⊢; clear v; generalize w (i + 1) "mask/wide/block" [0] = xblock, w (i + 1) "mask/wide/plain" [0] = xplain, w (i + 1) "mask/wide/experts" [0] = xexperts, w (i + 1) "mask/wide/q" [0] = xq, w (i + 1) "mask/wide/k" [0] = xk, w (i + 1) "mask/wide/o" [0] = xo, w (i + 1) "mask/wide/down" [0] = xdown at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
end KL.Menu
