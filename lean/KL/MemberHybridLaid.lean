-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberHybridLaid.lean: a network of int_hybrid in bounds and within the frame pays what its family owes, and is read again. -/
import KL.MemberHybrid
import KL.MemberHost
namespace KL.Eval.Hybrid
open Finset Allow.HybridFormat Allow.ClassFormat
open Conditions (Everywhere live)
open Conditions.Hybrid (Sizes ranges Allows)
open Spec (Tensors)
open Menu (Depth layers tokens Has Outer Owed Off lone' owner ownerOf Mask begins)
open Super.Hybrid (Shape key family)
variable [Depth] {Z : Sizes} {N : Network scheme} {l : List Block} {y w : Tensors} {i : ℕ} {κ : ℤ}
theorem own_high : own Z N (256 + (i + 1)) = layerOf Z (layerAt N i) := funext fun _ => (if_pos (by omega)).trans (by rw [show 256 + (i + 1) - 257 = i by omega])
theorem own_model {x} (m : x ∈ modelWords Z (Ends.eps N.ends)) : own Z N 0 x.1 = x.2 := congrArg (·.getD 0) (lookup_of (by simp [modelWords, scalars, counts]) m)
theorem own_switch (hi : i < 256) {x} (m : x ∈ switchWords (layerAt N i)) : own Z N (i + 1) x.1 = x.2 := (if_neg (by omega)).trans (congrArg (·.getD 0) (lookup_of (by simp [switchWords, allKinds]) m))
theorem own_live {k x} (h : own Z N i k x ≠ 0) : (∃ j, i = 256 + (j + 1) ∧ ∃ b ∈ layerAt N j, ∃ f ∈ b.kind.tag.forms Z, f.key = k ∧ List.Forall₂ (· < ·) x f.sizes) ∨
    i = 0 ∧ (k, own Z N i k) ∈ modelWords Z (Ends.eps N.ends) ∨ ∃ j, i = j + 1 ∧ (k, own Z N i k) ∈ switchWords (layerAt N j) := by
  unfold own at *; split_ifs at * with a b; · exact .inl ⟨_, by omega, layerOf_live h⟩
  all_goals cases e : List.lookup k _ <;> rw [e] at h <;> [exact absurd rfl h; skip]
  exacts [.inr (.inl ⟨b, mem_lookup e⟩), .inr (.inr ⟨_, by omega, mem_lookup e⟩)]
section
omit [Depth]
theorem blocks_nil (c : ¬i < N.layers.length) : layerAt N i = [] := List.getD_eq_default _ _ (not_lt.1 c)
theorem blocks_at (c : i < N.layers.length) : layerAt N i = N.layers[i] := List.getD_eq_getElem _ _ c
theorem blocks_mem {b} (m : b ∈ layerAt N i) : i < N.layers.length ∧ b ∈ N.layers.flatten := by
  by_cases c : i < N.layers.length; exacts [⟨c, List.mem_flatten.2 ⟨_, List.getElem_mem c, blocks_at c ▸ m⟩⟩, nomatch blocks_nil c ▸ m]
theorem formed (b : Held N) (i) : Formed (layerAt N i) := by
  by_cases c : i < N.layers.length; exacts [.inr (blocks_at c ▸ b.1.2 _ (List.getElem_mem c)), .inl (blocks_nil c)]
theorem blocks_ne (b : Held N) (c : i < N.layers.length) : layerAt N i ≠ [] := fun z => by have := b.1.2 _ (List.getElem_mem c); rw [← blocks_at c, z] at this; revert this; decide
theorem ones {n x} : |leading n x| ≤ 1 ∧ (leading n x ≠ 0 → x.getD 0 0 < n) := by unfold leading; split <;> [split; skip] <;> simp [*]
end
theorem cuts_self : Cuts w w := fun _ _ _ _ => ⟨fun _ => rfl, id⟩
variable (W : Fits Z N)
include W
theorem sees (c : Cuts y w) (h : Has w .super (own Z N)) (i k) (o : owner i k = .super ∧ k ≠ "*") : y i k = own Z N i k := funext fun x => by
  rw [← h i k o.1]; by_cases z : w i k x = 0; · rw [z, (c i k x o.2).2 z]
  refine (c i k x o.2).1 fun q n => ?_; rw [h i k o.1] at z
  obtain ⟨j, rfl, b, m, f, a, rfl, u⟩ | ⟨rfl, m⟩ | ⟨_, rfl, m⟩ := own_live z; · exact (cut_inside W.under a u).2 q n
  all_goals generalize own Z N _ k = f at *; replace n := cuts_are n
  · have u := W.under; have p := W.picks; have := picks_le; simp only [Under, cutRooms, neurons] at u
    simp only [modelWords, scalars, counts, List.map, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, String.reduceAppend] at m
    obtain m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m := m <;> obtain ⟨rfl, rfl⟩ := m <;> simp at n <;> (subst n; have := ones.2 z; dsimp only; omega)
  exact absurd n (by have := List.mem_map_of_mem (f := (·.1)) m; revert this; clear * -; simp +contextual [switchWords, allKinds, or_imp])
variable (b : Held N)
include b
theorem block_ok {B} (m : B ∈ layerAt N i) : let v := layerOf Z (layerAt N i); let t := B.kind.tag; let far := decide (8192 < Ends.context N.ends)
    (B.Same Z.width (t.read Z far v) ∧ t.Sized Z far) ∧ Ranged true (t.forms Z) v ∧ t.Allowed Z v ∧ Shut v t.key := by
  have z := W.sized B (blocks_mem m).2; have k := W.width ▸ b.2.2.2 B (blocks_mem m).2; have r := Block.reread z k (layerOf_at (formed b i) B m)
  have s := z.sized k ⟨(W.steps ("s0", Z.shared, 256) (by simp [counts])).2, fun a c => W.stepped.2 B (blocks_mem m).2 a (of_decide_eq_true c)⟩
  exact ⟨⟨r.1, s⟩, (Tag.read_iff r.2 s).1 (r.1.written k).2⟩
theorem layer_range {k x} (h : layerOf Z (layerAt N i) k x ≠ 0) : ∃ g ∈ everyForm widest, g.key = k ∧ layerOf Z (layerAt N i) k x ∈ g.range := by
  obtain ⟨B, m, f, a, rfl, u⟩ := layerOf_live h; obtain ⟨g, c, d, e, -⟩ := Tag.under (W.under.trans cut_under) f a
  exact ⟨g, c, d, by rw [Form.range, e]; exact (block_ok W b m).2.1 f a (.inl rfl) x u⟩
theorem wide_is : 0 < Z.width ∧ Z.width ≤ 8192 ∧ 512 ∣ Z.width := by have m := b.2.2.1.2.1; rw [mem_Icc] at m; have := W.width; have := W.stepped.1; omega
theorem numbers_fit : ∀ x ∈ (scalars Z (Ends.eps N.ends)).zip [14, 48, 21, 33], 0 ≤ x.1.2 ∧ x.1.2 < 2 ^ x.2 := by
  have := wide_is W b; have := W.eps; have := b.2.2.1.1; simp only [IsUnsigned, Set.mem_Ico] at *; simp [scalars]; omega
theorem own_tiny : Menu.Tiny (own Z N) := fun i k x => by
  suffices |own Z N i k x| ≤ 2 ^ 48 by rw [Spec.prime_val]; omega
  by_cases z : own Z N i k x = 0; · simp [z]
  have one (v) (h : |v| ≤ 2 ^ 48) : |lone' v x| ≤ 2 ^ 48 := by unfold lone'; split; exacts [h, by simp]
  have run (n) : |leading n x| ≤ 2 ^ 48 := ones.1.trans (by norm_num)
  obtain ⟨j, rfl, -⟩ | ⟨rfl, m⟩ | ⟨_, rfl, m⟩ := own_live z
  · rw [own_high] at *; obtain ⟨g, a, -, c⟩ := layer_range W b z; have := (widest_forms g a).2.2; exact abs_le.2 ⟨by have := c.1; omega, by have := c.2; omega⟩
  all_goals refine (show ∀ q : String × (List ℕ → ℤ), q ∈ _ → |q.2 x| ≤ 2 ^ 48 from ?_) _ m
  · have := numbers_fit W b; simp only [scalars, List.zip_cons_cons, List.forall_mem_cons] at this
    simp only [modelWords, scalars, List.forall_mem_append, List.forall_mem_cons, List.map, List.forall_mem_flatMap, run, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨one _ ?_, one _ ?_, one _ ?_, one _ ?_, one _ ?_⟩ <;> exact abs_le.2 (by omega)
  simp only [switchWords, List.forall_mem_cons, List.forall_mem_map, run, true_and]; exact fun _ _ => one _ (by split <;> simp)
variable (a : Has w .all (outer N κ).tensors) (h : Has w .super (own Z N))
include h
omit b in
theorem switch_is (c : Cuts y w) (hi : i < layers) : ∀ k ∈ allKinds, y (i + 1) ("mask/super/" ++ k) [0] = if k ∈ kinds (layerAt N i) then 1 else 0 := fun k m => by
  have := Menu.layers_le
  rw [sees W c h _ _ ⟨(Menu.owner_low (by omega) _).trans (by revert k; decide +kernel), by revert k; decide +kernel⟩, own_switch (by omega) (.tail _ (.tail _ (List.mem_map_of_mem m)))]; rfl
omit b in
theorem model_is (c : Cuts y w) : ∀ x ∈ modelWords Z (Ends.eps N.ends), y 0 x.1 = x.2 := fun x m => by
  rw [sees W c h _ _ (by revert x; simp only [modelWords, scalars, counts, List.map, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.forall_mem_cons]; decide +kernel), own_model m]
omit b in
theorem layer_is (c : Cuts y w) {t : Tag} {far} (z : t.Sized Z far) {Y} (g : Agrees Z Y) : (t.read Z far (layerOf Z (layerAt N i))).Same Z.width (t.read Y far (y (256 + (i + 1)))) := by
  rw [(Tag.agrees g z).1]; exact Tag.same fun f m x u => by rw [sees W c h _ _ ⟨Menu.owner_high .., (cut_inside W.under m u).1⟩, own_high]
include a
theorem sizes_agree : Agrees Z (sizes (seen w)) ∧ live (seen w 0 "mask/pick*") 32 = Z.picks := by
  have m := model_is W h (seen_cuts w); have u := W.under.trans cut_under; have := W.picks; have := picks_le; have := wide_is W b; have e := W.eps
  have d : seen w 0 "mask/d0*" = leading Z.width := by rw [plain_keys (seen_cuts w) 0 _ (.head _), a _ _ (by decide +kernel), ← W.width]; simp [Outer.tensors, outer, Outer.of]
  simp only [modelWords, scalars, counts, List.map, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.forall_mem_cons, String.reduceAppend, Under, widest, Set.mem_Ico] at m u e
  simp (disch := omega) only [Agrees, sizes, List.forall_mem_cons, String.reduceAppend, m, d, live_leading, lone', List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega
attribute [local irreducible] Mask.live in
/-- **The network is read again**, through any view. -/
theorem same_read (c : Cuts y w) {S} (s : @sizesOf S = sizes (seen w)) : Same N (read (8192 < Ends.context N.ends) S y tokens (Ends.context N.ends) w) := by
  have g := (sizes_agree W b a h).1; have v := wide_is W b; have m := model_is W h c
  have wd : Menu.width w = Ends.d_model N.ends := a.width (show Ends.d_model N.ends ≤ _ ∧ _ ∣ Ends.d_model N.ends from W.width ▸ v.2)
  simp only [modelWords, scalars, List.map, List.cons_append, List.forall_mem_cons, String.reduceAppend] at m
  rw [← W.width] at v
  refine ⟨⟨?_, fun u p k q => ?_, fun u p k q => ?_, fun u p => ?_⟩, List.forall₂_iff_get.2 ⟨((List.length_map _).trans (List.length_range.trans (a.depth W.depth))).symm, fun i p q => ?_⟩⟩
  · have : w 0 "model/gain" [0] = Ends.scale N.ends := a.word (k := "gain") (by simp [outer, Outer.of])
    simp only [read, ends, Super.Hybrid.firstLeast, m, lone', wd, W.vocab, this, Int.emod_add_mul_ediv]
  iterate 3 rw [W.vocab] at p; have e := a.ends p; simp only [read, ends, wd, e.1, e.2.2, outer, Outer.of] at e ⊢; rotate_left
  · have hi := p.trans_le W.depth; have sw := switch_is W h c hi; have ok {B} (m : B ∈ layerAt N i) := (block_ok W b m).1
    have f := formed b i; have ne := blocks_ne b p
    have r {B} (m : B ∈ layerAt N i) := (ok m).1.trans (layer_is (i := i) W h c (ok m).2 g)
    refine (congrArg₂ (@List.Forall₂ Block Block _) (blocks_at p).symm (show _ = layer _ S (Menu.width w) y (i + 1) from (List.getElem_map _).trans (by rw [List.getElem_range]))).mpr ?_
    rw [wd, W.width, show layer _ S Z.width y _ = _ by rw [← g.1.1, ← s, layer_eq, s]]
    simp only [allKinds, List.forall_mem_cons] at sw; simp only [lit, key_is, sw]
    generalize layerAt N i = l at f ne r
    obtain rfl | ⟨b, u | ⟨_ | _, u⟩, rfl | ⟨a, _ | _, x, rfl⟩⟩ := f.cases <;> first | exact absurd rfl ne | simpa [kinds, Tag.names, *] using @r
  · rw [if_pos ⟨p, by omega⟩, if_pos q]
  · rw [e.2.1 _ _ ((Nat.mod_lt _ v.1).trans_le v.2.1), if_pos ⟨Nat.div_lt_of_lt_mul (mul_comm 3 _ ▸ q), Nat.mod_lt _ v.1⟩, Nat.div_add_mod]
  · by_cases c : Ends.unused N.ends u <;> simp [c]
theorem allowed : Allows layers Depth.picks.1 (seen w) := by
  have c := seen_cuts w; have g := sizes_agree W b a h; have m := model_is W h c; have n := numbers_fit W b; have e := W.eps
  simp only [modelWords, scalars, List.map, List.cons_append, List.forall_mem_cons, List.zip_cons_cons] at m n
  refine ⟨by simp only [List.forall_mem_cons, m, lone', n, and_self, true_and]; nofun, fun _ => by simp only [m, lone', g.1.1.1, e.1, and_self], g.2 ▸ W.picks, fun i hi => ?_⟩
  have sw := switch_is W h c hi; have := Menu.layers_le
  have v : ∀ k ≠ "*", seen w (256 + (i + 1)) k = layerOf Z (layerAt N i) k := fun k s => by rw [sees W c h _ _ ⟨Menu.owner_high .., s⟩, own_high]
  have ok {B} (m : B ∈ layerAt N i) : B.kind.tag.Allowed (sizes (seen w)) (seen w (256 + (i + 1))) ∧ Shut (seen w (256 + (i + 1))) B.kind.tag.key := by
    obtain ⟨⟨r, z⟩, -, -, s⟩ := block_ok W b m
    replace s : Shut (seen w (256 + (i + 1))) B.kind.tag.key := by rwa [Shut, v, v] <;> rcases B.kind.tag with (_ | _) | _ | _ <;> simp [Tag.key, Super.Mamba.last]
    exact ⟨(Tag.agrees g.1 z).2 ((Tag.read_iff (all := true) (fun j u => (s j u).1) z).1 ((r.trans (layer_is W h c z ⟨⟨rfl, rfl⟩, fun _ _ _ => rfl⟩)).written (W.width ▸ b.2.2.2 B (blocks_mem m).2)).2).2.1, s⟩
  refine ⟨fun k s lo hi m x _ => ?_, ?_⟩
  · have := (by decide +kernel : ∀ x ∈ ranges, x.1 ≠ "*" ∧ x.2.2.1 ≤ 0 ∧ 0 ≤ x.2.2.2) _ m
    dsimp only; rw [v k this.1]; by_cases z : layerOf Z (layerAt N i) k x = 0; · rw [z]; exact this.2
    obtain ⟨g, a, rfl, c⟩ := layer_range W b z; rwa [Form.range, ← (widest_forms g a).2.1 _ m rfl] at c
  have by' : seen w (i + 1) "mask/bytes*" = _ := (sees W c h _ _ ⟨(Menu.owner_low (by omega) _).trans (by decide +kernel), by decide⟩).trans (own_switch (by omega) (.tail _ (.head _)))
  simp only [allKinds, List.forall_mem_cons] at sw; simp only [List.forall_mem_cons, sw, by']
  have f := formed b i; generalize layerAt N i = l, seen w (256 + (i + 1)) = v, sizes (seen w) = Y at f ok; clear * - f ok
  obtain rfl | ⟨b, u | ⟨_ | _, u⟩, rfl | ⟨a, _ | _, x, rfl⟩⟩ := f.cases <;> simp [*, Tag.Allowed, Tag.key, Shut, Super.Mamba.last] at ok <;> simp +contextual [kinds, pieces, leading, Tag.names, *] <;> tauto
theorem given : List.Forall₂ (Gives w) (Menu.wide :: Menu.super.masks 0) [Z.width, Z.groups, Z.heads, Z.queries, Z.keyHeads, Z.picks, Z.experts, Z.neurons, Z.shared] := by
  have m := model_is W h cuts_self; have u := W.under; have := W.picks; have := picks_le; have := Depth.picks_pos; have s := W.steps; have v := wide_is W b
  simp only [modelWords, scalars, counts, List.map, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.forall_mem_cons, String.reduceAppend, Under, cutRooms] at m u s
  rw [(super_masks 0).1]; refine .cons (by rw [← W.width] at v ⊢; exact a.wide v.2) ?_
  iterate 8 refine .cons (gives_run (by simp only [s]) (by dsimp only; omega) (by simp only [s]) (by simp only [String.reduceAppend, m]) (by simp only [m])) ?_
  exact .nil
theorem lighted : Lit Menu.super w True N.layers.length := by
  have c := cuts_self (w := w); have m0 := model_is W h c _ (.head _); have all := given W b a h; have v := wide_is W b; have := Menu.layers_le
  have on (i k) : Menu.super.on i w k = w i ("mask/super/" ++ k) [0] := congrArg (w i · [0]) (key_is k)
  have lead (i) (hi : i < layers) : w (i + 1) ("mask/super/" ++ "layer") [0] = if i < N.layers.length then 1 else 0 := by
    rw [switch_is W h c hi _ (.head _)]; refine if_congr ⟨fun m => by_contra fun z => by simp [blocks_nil z, kinds] at m, fun p => ?_⟩ rfl rfl
    have ne := blocks_ne b p
    obtain z | ⟨b, u | ⟨_, u⟩, z | ⟨a, _, x, z⟩⟩ := (formed b i).cases <;> first | exact absurd z ne | simp [kinds, Tag.names, *]
  refine ⟨?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rintro (_ | i) hi x k
    · obtain ⟨j, p, rfl⟩ := List.getElem_of_mem (List.mem_cons_of_mem Menu.wide k); exact ⟨_, all.get p (all.length_eq ▸ p)⟩
    rw [(super_masks i).2.1, List.mem_singleton] at k; subst k
    have e (x) (m) (o) := (h _ _ ((Menu.owner_low (by omega) _).trans o)).trans (own_switch (i := i) (x := x) (by omega) m)
    exact ⟨_, gives_run one_pos (by unfold pieces; dsimp only; split_ifs <;> omega) (one_dvd _) (e _ (.tail _ (.head _)) (by dsimp only; decide +kernel)) ((e _ (.head _) (by dsimp only; decide +kernel)).trans (by simp))⟩
  · rintro (_ | i) hi ⟨-, k⟩; exacts [(on ..).trans (congrFun m0 _), (on ..).trans ((lead i hi).trans (if_pos k))]
  · rintro (_ | i) hi k; exacts [absurd ⟨trivial, Nat.zero_le _⟩ k, (on ..).trans ((lead i hi).trans (if_neg fun z => k ⟨trivial, z⟩))]
  all_goals have sw := switch_is W h c hi; have f := formed b i; have ok {B} (m : B ∈ layerAt N i) := (block_ok W b m).1.2; simp only [allKinds, List.forall_mem_cons] at sw
  · simp only [show Menu.super.parts = family.parts from rfl, family, on, List.forall_mem_cons, List.map, sw]
    generalize layerAt N i = l at f; clear * - f
    obtain rfl | ⟨b, u | ⟨_ | _, u⟩, rfl | ⟨a, _ | _, x, rfl⟩⟩ := f.cases <;> simp [kinds, Tag.names, *]
  replace all := all.imp fun _ _ => Gives.live
  rw [(super_masks 0).1] at all; simp only [List.forall₂_cons] at all
  simp only [(super_masks _).2.2, List.zip_cons_cons, on, List.forall_mem_cons, sw, all]
  generalize layerAt N i = l at f ok; clear * - f ok v
  obtain rfl | ⟨b, u | ⟨_ | _, u⟩, rfl | ⟨a, _ | _, x, rfl⟩⟩ := f.cases <;> simp [*, Tag.Sized] at ok <;> simp [kinds, Tag.names, *] <;> omega
theorem thin : Menu.Thin Menu.super .super w := fun n k x o z => by
  have c := cuts_self (w := w); have all := given W b a h; have := Menu.layers_le; have := W.depth; have z' := z; rw [h n k o] at z'
  obtain ⟨i, rfl, B, m, f, u, rfl, v⟩ | ⟨rfl, m⟩ | ⟨i, rfl, m⟩ := own_live z'
  · have hi := (blocks_mem m).1.trans_le W.depth; have sw := switch_is W h c hi
    let P (e : Menu.Extent) (s : ℕ) := ∀ j < s, e.Open w j
    suffices ∃ y ∈ Menu.superUses (i + 1), ∃ e, (f.key, e) ∈ y.2 ∧ w (i + 1) ("mask/" ++ y.1) [0] ≠ 0 ∧ List.Forall₂ P e f.sizes by
      obtain ⟨y, p, e, q, r, s⟩ := this
      exact .inr (.inr (.inr ⟨i, hi, rfl, y, p, e, q, r, List.forall₂_iff_get.2 ⟨s.length_eq.trans v.length_eq.symm, fun j p q => s.get p (s.length_eq ▸ p) _ (v.get q _)⟩⟩))
    have p0 (s) : P (.all s) s := fun _ => id
    have p1 : P (.masked (i + 1) "mask/bytes*" 3) (pieces (layerAt N i)) := fun j q => ⟨by unfold pieces at q; split_ifs at q <;> omega, by
      rw [h _ _ ((Menu.owner_low (by omega) _).trans (by decide +kernel)), show own Z N (i + 1) "mask/bytes*" = _ from own_switch (by omega) (.tail _ (.head _))]; simp [leading, q]⟩
    replace all := all.imp (S := fun m s => P (.masked m.layer (m.key ++ "*") (m.axis.top + 1)) s) fun _ _ g j q => ⟨q.trans_le g.1, by rw [(g.2.2 j (q.trans_le g.1)).1, if_pos q]; decide⟩
    have p2 : P (.masked 0 "mask/m0*" (neurons + 1)) Z.neurons → P (.masked 0 "mask/m0*" (8192 / Depth.grain * Depth.grain)) Z.neurons := fun g j q => ⟨by
      obtain ⟨p, r, e⟩ : 0 < Depth.grain ∧ Depth.grain ∣ Z.neurons := W.steps ("m0", Z.neurons, Depth.grain) (by simp [counts])
      refine q.trans_le (e.trans_le ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le p).2 ((mul_comm ..).trans_le (e ▸ W.under.2.2.2.2.2.2.1.trans few_neurons)))))), (g j q).2⟩
    rw [(super_masks 0).1] at all; simp only [List.forall₂_cons, Menu.wide, Menu.channel, String.reduceAppend, Nat.reduceAdd, allKinds, List.forall_mem_cons] at all sw
    replace p2 := p2 all.2.2.2.2.2.2.2.1
    have on : (∀ k ∈ B.kind.tag.names, k ∈ kinds (layerAt N i)) ∧ ∀ t, B.kind.tag = .moe t → pieces (layerAt N i) = if t then 3 else 2 := by
      have f := formed b i; generalize layerAt N i = l at f m; clear * - f m; revert B
      obtain rfl | ⟨b, u | ⟨_ | _, u⟩, rfl | ⟨a, _ | _, x, rfl⟩⟩ := f.cases <;> simp [kinds, pieces, Tag.names, *]
    clear_value P; generalize B.kind.tag = t at u on; clear * - u on sw all p0 p1 p2; revert f
    rcases t with (_ | _) | _ | (_ | _) <;> simp [Tag.names] at on <;> simp_all [Tag.forms, mambaForms, attentionForms, moeForms, closing, Menu.superUses, Super.Mamba.last]
  all_goals generalize own Z N _ k = f at *
  · obtain m | m := List.mem_append.1 m
    · obtain m | m := List.mem_cons.1 m; · cases m; exact .inr (.inl ⟨by omega, Menu.lone_ne z', .inl (.head _)⟩)
      obtain ⟨q, u, e⟩ := List.mem_map.1 m; cases e
      exact .inr (.inr (.inl ⟨by omega, _, .head _, [1], by revert u; simp +contextual [scalars, or_imp], (congrFun (model_is W h c _ (.head _)) _).trans_ne one_ne_zero, by simp [Menu.lone_ne z']⟩))
    have k' (μ : Mask) (s) (u : μ ∈ Menu.super.masks 0) (g : Gives w μ s) : (k, f) ∈ [(μ.key ++ "*", leading s), (μ.key, leading (s / μ.grain))] → ∃ μ ∈ Menu.super.masks 0, ∃ j, x = [j] ∧ (k = μ.key ∧ j ≤ μ.coarse.top ∨ k = μ.key ++ "*" ∧ j ≤ μ.axis.top) := by
      rintro (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> obtain ⟨j, q, rfl⟩ := Menu.leading_ne z'; · exact ⟨μ, u, j, rfl, .inr ⟨rfl, Nat.le_of_lt_succ (q.trans_le g.1)⟩⟩
      have := Nat.div_le_div_right (c := μ.grain) g.1
      exact ⟨μ, u, j, rfl, .inl ⟨rfl, by unfold Mask.coarse; dsimp only; omega⟩⟩
    rw [(super_masks 0).1] at all k' ⊢; simp only [List.forall₂_cons, counts, List.flatMap_cons, List.mem_append, List.flatMap_nil, List.not_mem_nil, or_false] at all m
    obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := all
    refine .inl ⟨rfl, ?_⟩; obtain m | m | m | m | m | m | m | m := m
    exacts [k' _ _ (by simp) a1 m, k' _ _ (by simp) a2 m, k' _ _ (by simp) a3 m, k' _ _ (by simp) a4 m, k' _ _ (by simp) a5 m, k' _ _ (by simp) a6 m, k' _ _ (by simp) a7 m, k' _ _ (by simp) a8 m]
  have deep {k} (u : k ∈ kinds (layerAt N i)) : i < layers := by_contra fun q => by simp [blocks_nil (show ¬i < N.layers.length by omega), kinds] at u
  have bytes (z : leading (pieces (layerAt N i)) x ≠ 0) : i + 1 ≤ layers ∧ w (i + 1) ("mask/" ++ "super/experts") [0] ≠ 0 ∧ List.Forall₂ (· < ·) x [3] := by
    obtain ⟨j, q, rfl⟩ := Menu.leading_ne z
    have e : "experts" ∈ kinds (layerAt N i) ∧ j < 3 := by
      have f := formed b i; generalize layerAt N i = l at f q; clear * - f q
      obtain rfl | ⟨b, u | ⟨_ | _, u⟩, rfl | ⟨a, _ | _, x, rfl⟩⟩ := f.cases <;> simp [kinds, pieces, Tag.names, *] at q ⊢ <;> omega
    exact ⟨deep e.1, ((switch_is W h c (deep e.1) "experts" (by decide)).trans (if_pos e.1)).trans_ne one_ne_zero, by simp [e.2]⟩
  obtain _ | ⟨_, _ | ⟨_, m⟩⟩ := m
  · exact .inr (.inr (.inl ⟨(bytes z').1, _, .head _, _, .head _, (bytes z').2⟩))
  · exact .inr (.inr (.inl ⟨(bytes z').1, _, .head _, _, .tail _ (.head _), (bytes z').2⟩))
  obtain ⟨q, u, e⟩ := List.mem_map.1 m; cases e; obtain rfl := Menu.lone_ne z'
  exact .inr (.inl ⟨deep (by simpa [lone'] using z'), rfl, .inl (key_is q ▸ List.mem_map_of_mem (f := key) u)⟩)
omit a h
variable {B} (p : Menu.parted Menu.superParts family B ∧ Menu.parted Menu.pickParts Menu.leaner B)
include p
/-- **The family's debts.** -/
theorem owed : ∃ κ, Owed (outer N κ) Menu.super .super (own Z N) := by
  have v := W.width ▸ wide_is W b
  obtain ⟨κ, f⟩ := (W.vocab ▸ b.2.2.1.2).fits (d := N.layers.length) (Menu.roots_some v.2.1) (τ := 0) (by simp [IsUnsigned]) ⟨List.length_pos_iff.2 b.1.1, W.depth⟩ v.2.2
  exact ⟨κ, own_tiny W b, rfl, fun _ => lighted W b, fun _ s a h T => (format_iff p T s).2 (allowed W b a h),
    fun w a => by have e := (Menu.squares_are ⟨none⟩ (a.wide v.2).runs).2.1; dsimp only at e; rw [e, a.width v.2]; exact f, fun _ => ⟨fun _ _ => ⟨nofun, nofun⟩, nofun⟩⟩
omit W b in
theorem off_super : Off Menu.super .super := fun _ s h T => (format_iff p T s).2 (off fun i k o => h i k (by
  unfold owner; split; · rfl
  exact (by decide +kernel : ∀ k ∈ _, ownerOf k = .super) k (of_decide_eq_true (o.resolve_left ‹_›))))
end KL.Eval.Hybrid
