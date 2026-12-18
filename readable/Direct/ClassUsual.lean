-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The common rules of a class, written out, and what words give of them. -/
import Direct.ClassWindow
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec
open KL (Var Env Ok)
open KL.Menu (Depth)
local notation "𝔽" => Direct.F
/-- What the common rules read of a family. -/
def lean (name whole : String) (parts : List (String × List String)) (masks : List KL.Menu.Mask) (own : ℕ → List KL.Menu.Mask)
    (needs : ℕ → List (String × KL.Menu.Mask)) (heads : ℕ) (squares : KL.Spec.Ex) : KL.Menu.Family :=
  ⟨name, whole, parts, (·.casesOn masks own), fun i => needs (i - 1), (0, []), [], .replicate heads (0, []), fun _ => [], fun _ _ => [], fun _ _ => {},
    fun _ _ => 0, fun _ _ => 0, [], {}, fun _ => True, 0, 0, 0, squares, [], [], fun _ _ => {}, fun _ => {}, none, 0, none⟩
def outer (F : KL.Menu.Family) := lean F.name F.whole F.parts (F.masks 0) (fun i => F.masks (i + 1)) (fun i => F.needs (i + 1)) F.head.length F.squares
theorem common_outer [Depth] (fs : List KL.Menu.Family) : KL.Menu.common (fs.map outer) = KL.Menu.common fs := by
  have l : KL.Menu.layerOnce (fs.map outer) = KL.Menu.layerOnce fs := funext fun i => by simp only [KL.Menu.layerOnce, List.flatMap_map, List.map_map]; rfl
  have m F i : (outer F).masks i = F.masks i := by cases i <;> rfl
  have h F : (outer F).head.length = F.head.length := List.length_replicate
  simp only [KL.Menu.common, KL.Menu.both, KL.Menu.masks, KL.Menu.switches, KL.Menu.rooms, KL.Menu.byFamily, l, List.flatMap_map, List.map_map, comp_def, m, h]; rfl
def mask (i : ℕ) (key : String) (n grain name : ℕ) : KL.Menu.Mask := ⟨i, "mask/" ++ key, ⟨n * grain - 1, name⟩, grain⟩
def usual (far : Bool) (grain : ℕ) : List KL.Menu.Family :=
  let d := mask 0 "d0" 16 512 6; let two i key := [mask (i + 1) key 4 1 95, mask (i + 1) (key ++ "_groups") 64 1 96]; let l := KL.Menu.word 0 "model/wide" + 27649
  let q := mask 0 "query" 16 1 11; let h := mask 0 "head0" 8 4 12; let r := mask 0 "routed0" 64 1 16; let e := mask 0 "expert0" 16 4 40
  let s := [mask 0 "group" 8 1 8, mask 0 "member0" 8 2 9, mask 0 "query0" 4 4 17, mask 0 "key_head" 32 1 16, mask 0 "pick" 24 1 23, mask 0 "expert" 64 1 22,
    mask 0 "m0" (8192 / grain) grain 24, mask 0 "s0" 32 256 25]
  let h' := mask 0 "wide_head0" 32 2 170; let r' := mask 0 "wide_group" 64 1 16; let e' := mask 0 "wide_expert" 32 8 173; let k i := mask (i + 1) "wide/chosen" 8 1 174
  [lean "ints" "block" (("block", ["plain", "experts"]) :: if far then [("block", ["near", "far"])] else []) [q, h, r, e] (two · "dense")
      (fun i => (d :: q :: h :: two i "dense").map ("block", ·) ++ [("experts", e), ("experts", r)]) 1 (4096 * l * l),
    lean "super" "layer" [("layer", ["state_space", "through"]), ("state_space", ["narrow", "wide"]), ("layer", ["attention", "experts"]), ("experts", ["two_bytes", "three_bytes"])]
      s (fun i => [mask (i + 1) "bytes" 3 1 37]) (fun _ => ["layer", "state_space", "state_space", "attention", "attention", "experts", "experts", "experts", "experts"].zip (d :: s)) 3
      (5152900 * .sum KL.Menu.channel KL.Menu.wide.on),
    lean "wide" "block" (("block", ["plain", "experts"]) :: ["q", "k", "o", "down"].map fun k => (k, [k])) [h', r', e'] (fun i => two i "wide/dense" ++ [k i])
      (fun i => (d :: h' :: two i "wide/dense").map ("block", ·) ++ [e', r', k i].map ("experts", ·)) 1 (if far then 0 else 4096 * (l * l + 33554432))]
variable [d : Depth]
open KL.Menu KL in
theorem families_usual {c spans} (u : Usual c spans) : (KL.Menu.families ⟨some c⟩).map outer = usual Depth.far Depth.grain := by
  have g : Super.Hybrid.grained = fun m => if m.grain = 128 then { m with grain := Depth.grain } else m := rfl
  obtain ⟨⟨a, b, w⟩, ⟨p, -⟩, q, r, -⟩ := u
  cases f : d.far <;> rcases r with r | r <;>
  simp only [KL.Menu.families, nearby, dealt, Reach.families, Option.elim, a, b, w, p, f, Bool.not_false, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, outer, KL.Menu.super, leaner, pickParts, superParts, Reach.super, Reach.leaner, Reach.pickParts, Reach.superParts,
    Family.inParts, Family.placing, Super.Hybrid.family, Super.Hybrid.Far.family, g, q, r] <;> refine Eq.trans ?_ rfl <;> same_terms
theorem common_usual {c spans} (u : Usual c spans) : KL.Menu.common (KL.Menu.families ⟨some c⟩) = KL.Menu.common (usual Depth.far Depth.grain) :=
  (common_outer _).symm.trans (congrArg _ (families_usual u))
variable [Setting] {W : KL.Spec.World} {key name : String} {i n g : ℕ}
/-- The rules' mask reads the text's. -/
structure Masking (W : KL.Spec.World) (i : ℕ) (key name : String) (n g : ℕ) : Prop where
  (bound : Bound name n) (raw : ∀ j < n, W ⟨.weight, i, "mask/" ++ key⟩ [j] = wordOf ("mask/" ++ name) j)
  star : ∀ j < n * g, W ⟨.weight, i, "mask/" ++ key ++ "*"⟩ [j] = wordOf ("mask/" ++ name) (j / g)
theorem Reads.row {x} (h : Reads W x (.flat name [n])) (j) (lt : j < n) : W x [j] = wordOf name j := by simpa [swapped, digits.V] using h [j] (by simpa [InBox])
theorem masking {l} (b : Bound name n) (m : (key, name, n, g) ∈ l) (h : ∀ q ∈ maskReadings l, Reads W ⟨.weight, i, q.1⟩ q.2) : Masking W i key name n g :=
  ⟨b, (h _ (List.mem_flatMap.2 ⟨_, m, .head _⟩)).row, fun j lt => by
    simpa [toString, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (mul_comm n g ▸ lt))] using h _ (List.mem_flatMap.2 ⟨_, m, .tail _ (.head _)⟩) j (by simpa)⟩
variable (f : Filing) (t : Told W.weights)
include f t
theorem masking_model (m : (key, name, n, g) ∈ modelMasks) : Masking W 0 key name n g :=
  masking (f.model _ m) m fun q k => (t.model (by simp only [modelReadings, List.mem_append]; simp [k])).1
theorem masking_layer (lt : i < KL.Menu.layers) (m : (key, n) ∈ layerMasks) : Masking W (i + 1) key (s!"layer{i}" ++ ("/" ++ key)) n 1 :=
  masking (f.layer i lt _ m) (List.mem_map.2 ⟨_, m, by simp [toString, String.append_assoc]⟩) fun q k =>
    (t.layer lt (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ k)))).1
/-- A switch is a bit, and its word. -/
def Switching (W : KL.Spec.World) (i : ℕ) (place family kind : String) : Prop := let x : 𝔽 := W ⟨.weight, i, "mask/" ++ family ++ "/" ++ kind⟩ [0]
  wordOf ("mask/" ++ s!"{place}/{family}/{kind}") 0 = x ∧ (x = 0 ∨ x = 1)
omit f t in
theorem switching {l place family ks kind} (b : Switch place family kind) (m : (family, ks) ∈ l) (o : kind ∈ ks)
    (h : ∀ q ∈ switchReadings place l, Reads W ⟨.weight, i, q.1⟩ q.2) : Switching W i place family kind := by
  have e := (h _ (List.mem_flatMap.2 ⟨_, m, List.mem_map_of_mem o⟩)).row 0 one_pos
  refine ⟨e.symm, ?_⟩; rw [e.trans (b.word one_pos), ind]; split <;> simp
theorem switching_start : ∀ family ∈ ["ints", "super", "wide"], Switching W 0 "start" family "family" := fun _ m =>
  switching (f.owner _ m) (List.mem_map_of_mem (f := (·, ["family"])) m) (.head _) fun q k => (t.model (by simp only [modelReadings, List.mem_append]; simp only [k, or_true, true_or])).1
theorem switching_layer (lt : i < KL.Menu.layers) : ∀ q ∈ kinds, ∀ kind ∈ q.2, Switching W (i + 1) s!"layer{i}" q.1 kind := fun _ m _ o =>
  switching (f.switch i lt _ m _ o) m o fun _ k => (t.layer lt (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ k)))).1
omit f t
theorem Masking.run (h : Masking W i key name n g) : ∃ k, ∀ j < n, wordOf ("mask/" ++ name) j = if j < k then 1 else 0 :=
  h.bound.fits.1.imp fun _ e j lt => by rw [← h.bound.words j lt, e j lt, ind]; congr
def Ruled (W : KL.Spec.World) (m : KL.Menu.Mask) : Prop := ∀ a ∈ KL.Menu.bitRule m.on :: m.rules, Nought a W
theorem Masking.rules (h : Masking W i key name n g) (p : 1 < n ∧ 0 < g) {v} : Ruled W (mask i key n g v) := by
  obtain ⟨k, run⟩ := h.run; set m := mask i key n g v
  have : 0 < n * g := Nat.mul_pos (by omega) p.2
  have top : m.coarse.top = n - 1 := by simp only [m, mask, KL.Menu.Mask.coarse]; rw [Nat.sub_add_cancel this, Nat.mul_div_cancel _ p.2]
  simp only [Ruled, KL.Menu.Mask.rules, List.forall_mem_cons, Nought]
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, nofun⟩
  all_goals have a : e m.coarse < n := by have := he m.coarse; omega
  · have lt : e m.axis < n * g := by have : e m.axis ≤ n * g - 1 := he m.axis; omega
    have := (h.star _ lt).trans (run _ (Nat.div_lt_of_lt_mul (mul_comm n g ▸ lt)))
    simp only [KL.Menu.bitRule, KL.Menu.Mask.on, Ex.val_sub, Ex.val_mul, Ex.val_leaf, vals_cons, Ix.val_one, vals_nil]; push_cast; erw [this]; split <;> simp
  · have b : e m.fine < g := by have : e m.fine ≤ g - 1 := he m.fine; omega
    have := h.star (g * e m.coarse + e m.fine) (by nlinarith); rw [Nat.mul_add_div p.2, Nat.div_eq_of_lt b, add_zero, ← h.raw _ a] at this
    simp only [KL.Menu.Mask.raw, Ex.val_sub, Ex.val_leaf, vals_cons, Ix.val_one, vals_nil, KL.Nemotron.val_two, show m.fine.top + 1 = g from Nat.sub_add_cancel p.2]
    push_cast; exact sub_eq_zero.2 this
  · have b : e m.before ≤ m.coarse.top - 1 := he m.before
    have := val_ahead (k := 1) (u := m.before) (v := m.coarse) (x := m.raw (.on [m.coarse])) (W := W) nofun (by show 1 + (m.coarse.top - 1) ≤ _; omega) he
    rw [Ex.val_mul, show Ex.val W (.sum ..) e = _ from this]
    simp only [KL.Menu.Mask.raw, Ex.val_sub, Ex.val_leaf, vals_cons, Ix.val_one, vals_nil, update_self, Ex.val_one]; push_cast
    erw [h.raw _ (by omega), h.raw _ (by omega), run _ (by omega), run _ (by omega)]; split_ifs <;> simp; omega
  · simp only [KL.Menu.Mask.raw, Ex.val_sub, Ex.val_mul, Ex.val_leaf, vals_cons, Ix.val_one, vals_nil, Ix.val_num]; push_cast
    erw [h.raw _ a, h.raw _ (by omega), run _ a, run _ (by omega)]; split_ifs <;> simp; omega
include f t in
theorem masks_hold {c spans} (u : Usual c spans) : ∀ m ∈ KL.Menu.masks (usual Depth.far Depth.grain), Ruled W m := by
  have a q (m : q ∈ modelMasks) v := (masking_model f t (key := q.1) m).rules (v := v) (by
    revert q; rcases u.grain with r | r <;> simp [modelMasks, r, u.picks])
  simp only [modelMasks, List.forall_mem_cons, u.picks] at a
  refine List.forall_mem_cons.2 ⟨a.1 6, List.forall_mem_cons.2 ⟨a.2.1 28, List.forall_mem_flatMap.2 fun | 0, _ => ?_ | i + 1, m => ?_⟩⟩
  swap; have b q (k : q ∈ layerMasks) v := (masking_layer f t (by simpa using m) (key := q.1) k).rules (v := v) (by revert q; decide)
  simp only [layerMasks, List.forall_mem_cons] at b
  all_goals simp [usual, lean, *]
end Readable.Menu.Said
