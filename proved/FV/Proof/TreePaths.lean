-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- tree_paths.rs against KL.File.paths and KL.File.fours. -/
import FV.Gen.Funs
import FV.Proof.TreeKit
open Aeneas Aeneas.Std Result fv Tie FV.ByteIo FV.Hash FV.Distinct FV.TreeMath FV.TreeKit
open Quick.Run (L L_toByteArray L_append)
open KL.File (Known cut L_cut)
open KL.Hash (blake)
namespace FV.TreePaths

/-- Places with their nodes. -/
def known (places : List Usize) (nodes : List (Std.Array U8 32#usize)) : Known := (nums places).zip (nodes.map (arr ·.val))

theorem known_places {places nodes} (h : places.length = nodes.length) : (known places nodes).map (·.1) = nums places :=
  List.map_fst_zip (by simp [h])

theorem known_map {places nodes} {f : ℕ → ByteArray} (h : nodes.map (bytes ·.val) = (nums places).map fun i => L (f i)) :
    places.length = nodes.length ∧ known places nodes = (nums places).map fun i => (i, f i) :=
  ⟨by simpa using (congrArg List.length h).symm, by rw [known, map_arr h, ← List.zip_map' (f := fun i => i), List.map_id']⟩

/-- For each slot: 1 + the index of its place in the list, or 0 if the list lacks it. -/
def Seated (slots places : List ℕ) (seats : List Usize) : Prop := seats.length = slots.length ∧
  ∀ (s : ℕ) e p, seats[s]? = some e → slots[s]? = some p → if e.val = 0 then p ∉ places else places[e.val - 1]? = some p

theorem seat_spec (K : Usize) (places ranks : Slice Usize) (n : Usize) {above : List ℕ} (apart : above.Nodup) (hn : n.val = above.length)
    (ranked : Ranked ((nums places.val).map (· / K.val)) above (nums ranks.val)) :
    tree_paths.seat K places ranks n ⦃ seats => (nums places.val).Nodup ∧ Seated (slots K.val above) (nums places.val) seats.val ⦄ok := by
  unfold tree_paths.seat
  ob o_mul _ _ => m hm
  ob oo (alloc.vec.from_elem_spec _ _ _ rfl) => empty ⟨he, -⟩
  refine for_inv (fun i s => ((nums places.val).take i).Nodup ∧ Seated (slots K.val above) ((nums places.val).take i) s.val)
    ⟨.nil, by simp [he, hm, hn, slots_length], fun s e p h _ => ?_⟩ ?_
  · simp [List.eq_of_mem_replicate (he ▸ List.mem_of_getElem? h)]
  rintro i seats - - ⟨nodup, len, inv⟩
  unfold tree_paths.seat_loop.body
  for_next lt
  swap
  · rw [List.take_of_length_le (by simpa using lt)] at nodup inv
    oend; exact ⟨nodup, len, inv⟩
  rename_i j hj
  ob o_sidx _ _ => r hr
  ob o_mul _ _ => kr hkr
  ob o_sidx _ _ => p hp
  ob o_rem _ _ => c ⟨k0, hc⟩
  ob o_add _ _ => slot hs
  ob o_vidx _ _ => old ho
  ob o_assert _ => _ rfl
  ob o_add _ _ => entry hentry
  ob o_vidxm _ _ => ⟨_, put⟩ ⟨-, hput⟩
  oend
  have at' : (slots K.val above)[slot.val]? = some p.val := by
    rw [hs, hkr, hc, slots_get (Nat.mod_lt _ (by omega)) (i := p.val / K.val) (ranked_get ranked (i := i.val) (by simp [hp]) (by simp [hr])),
      Nat.div_add_mod]
  have new : p.val ∉ (nums places.val).take i.val := by simpa using inv _ _ _ ho at'
  have size : ((nums places.val).take i.val).length = i.val := by simpa using lt.le
  refine ⟨lt, hj, rfl, ?_⟩
  simp only [take_snoc (l := nums places.val) (i := i.val) (x := p.val) (by simp [hp]), hput]
  generalize (nums places.val).take i.val = before at *
  refine ⟨by simpa using nodup.concat new, by simpa using len, fun s e q h hq => ?_⟩
  by_cases same : slot.val = s
  · subst same
    cases at'.symm.trans hq
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ho).1] at h
    cases h; simp [hentry, ← size]
  · have other : q ≠ p.val := fun e => same (List.getElem?_inj (List.getElem?_eq_some_iff.1 at').1 (slots_nodup _ apart) |>.1 (by rw [at', hq, e]))
    rw [List.getElem?_set_ne same] at h
    have := inv s e q h hq
    split <;> rename_i z
    · simpa [z, other] using this
    · exact get_append (by simpa [z] using this) _

theorem children_spec (K : Usize) (proof : Slice U8) (pos width : Usize) (places : Slice Usize) (nodes : Slice (Std.Array U8 32#usize))
    (len : places.val.length = nodes.val.length) : tree_paths.children K proof pos width places nodes ⦃ above text pos' =>
    let node p := L (child (arr proof.val) K.val width.val (known places.val nodes.val) pos.val p)
    (nums places.val).Nodup ∧ nums above.val = parents K.val (nums places.val) ∧
    pos'.val = pos.val + 32 * (missing K.val width.val (nums places.val)).length ∧ pos'.val ≤ proof.val.length ∧
    bytes text.val = (slots K.val (nums above.val)).flatMap node ∧ ∀ p ∈ slots K.val (nums above.val), (node p).length = 32 ⦄ok := by
  unfold tree_paths.children
  ob o_assert _ => _ fits
  ob firsts_spec _ _ => ⟨above, ranks⟩ ⟨ha, ranked⟩
  ob seat_spec _ _ _ _ (above := nums above.val) (ha ▸ KL.File.once_each _) (by simp) (by simpa only [o_deref] using ranked) => seats ⟨apart, size, seated⟩
  ob o_any _ => _ -
  have kp := known_places len
  change _ = parents _ _ at ha
  set node := fun p => L (child (arr proof.val) K.val width.val (known places.val nodes.val) pos.val p) with hnode
  set S := slots K.val (nums above.val) with hS
  let I (done : List ℕ) (s : Usize × alloc.vec.Vec U8) := s.1.val = pos.val + 32 * (done.filter (lacks width.val (nums places.val))).length ∧
    s.1.val ≤ proof.val.length ∧ bytes s.2.val = done.flatMap node ∧ ∀ p ∈ done, (node p).length = 32
  refine ospec_bind (P := I S) ?_ fun ⟨o, text⟩ h => (ospec_ok _).2 ⟨apart, ha, by rw [missing, ← ha]; exact h⟩
  refine for_inv (fun i => I (S.take i)) (by simpa [I] using fits) ?_
  rintro s ⟨o, text⟩ - - inv
  unfold tree_paths.children_loop.body
  for_next lt
  swap
  · oend; rwa [List.take_of_length_le (by simpa [size] using lt)] at inv
  rename_i j hj
  obtain ⟨p, hp⟩ : ∃ p, S[s.val]? = some p := ⟨_, List.getElem?_eq_getElem (by simpa [size] using lt)⟩
  obtain ⟨ho, ofits, ht, all⟩ := inv
  dsimp only at ho ofits ht
  have next (o' : Usize) (text' : alloc.vec.Vec U8) (d : List U8) (e : text'.val = text.val ++ d) (hd : node p = bytes d) (n : d.length = 32)
      (ho' : o'.val = o.val + if lacks width.val (nums places.val) p then 32 else 0) (le : o'.val ≤ proof.val.length) :
      I (S.take (s.val + 1)) (o', text') := by
    rw [take_snoc hp]
    refine ⟨?_, le, by simp [e, ht, hd], List.forall_mem_append.2 ⟨all, by simp [hd, n]⟩⟩
    simp only [ho', ho, List.filter_append, List.filter_cons, List.filter_nil]; split <;> simp; omega
  ob o_vidx _ _ => entry he
  have seat := seated _ _ _ he hp
  split <;> rename_i z
  · rw [if_neg (by simpa using z)] at seat
    ob o_sub _ _ => i ⟨-, hi⟩
    ob o_sidx _ _ => d hd
    simp only [lift, bind_tc_ok]
    ob TreeKit.o_extend _ _ => text' ht'
    oend
    have m : (p, arr d.val) ∈ known places.val nodes.val :=
      List.mem_of_getElem? (i := i.val) (List.getElem?_zip_eq_some.2 ⟨hi ▸ seat, by simp [hd]⟩)
    exact ⟨lt, hj, rfl, next _ _ d.val (by simpa using ht') ((congrArg L (child_known _ (kp ▸ apart) m)).trans (L_arr _)) (by simp)
      (by rw [lacks, decide_eq_false fun h => h.2 (List.mem_of_getElem? seat)]; rfl) ofits⟩
  rw [if_pos (by simpa using z)] at seat
  ob o_div _ _ => r ⟨k0, hr⟩
  ob o_vidx _ _ => i hi
  ob o_mul _ _ => ki hki
  ob o_rem _ _ => c ⟨-, hc⟩
  ob o_add _ _ => q hq
  have same : q.val = p := by
    have := slots_get (Nat.mod_lt s.val (Nat.pos_of_ne_zero k0)) (l := nums above.val) (r := r.val) (i := i.val) (by simp [hi])
    rw [hr, Nat.div_add_mod, ← hS, hp] at this
    rw [hq, hki, hc, Option.some.inj this]
  split <;> rename_i w <;> rw [UScalar.lt_equiv, same] at w
  · ob o_add _ _ => o' ho'
    ob o_srange' _ _ => d ⟨-, le, hd⟩
    ob TreeKit.o_extend _ _ => text' ht'
    oend
    replace ho' : o'.val = o.val + 32 := ho'
    dsimp only at le hd
    rw [show o'.val - o.val = 32 by omega] at hd
    refine ⟨lt, hj, rfl, next _ _ d.val ht' ?_ (by simp [hd]; omega) (by rw [lacks, decide_eq_true ⟨w, seat⟩]; exact ho') le⟩
    simp only [hnode]
    rw [child_read _ (kp ▸ seat) w (s := s.val) (by rw [kp, ← ha]; exact hp), kp, ← ha, ← hS, ← ho, L_cut, L_arr, hd, bytes_take, bytes_drop]
  · simp only [lift, bind_tc_ok]
    ob TreeKit.o_extend _ _ => text' ht'
    oend
    exact ⟨lt, hj, rfl, next _ _ (.replicate 32 0#u8) (by simpa using ht') ((congrArg L (child_beyond _ (kp ▸ seat) w)).trans ((L_toByteArray _).trans rfl)) rfl
      (by rw [lacks, decide_eq_false fun h => w h.1]; rfl) ofits⟩

theorem twos_spec (proof : Slice U8) (pos width : Usize) (places : Slice Usize) (nodes : Slice (Std.Array U8 32#usize))
    (len : places.val.length = nodes.val.length) : tree_paths.twos proof pos width places nodes ⦃ above hashed pos' =>
    above.val.length = hashed.val.length ∧ ∀ height,
    KL.File.climb (blake true) (arr proof.val) (height + 1) width.val (known places.val nodes.val) pos.val =
      KL.File.climb (blake true) (arr proof.val) height ((width.val + 1) / 2) (known above.val hashed.val) pos'.val ⦄ok := by
  unfold tree_paths.twos
  ob children_spec _ _ _ _ _ _ len => ⟨above, text, pos'⟩ ⟨apart, ha, hpos, fits, ht, all⟩
  simp only [show (2#usize).val = 2 from rfl] at ha hpos ht all
  have kp := known_places len
  have step height := climb_succ (blake true) (arr proof.val) (width := width.val) (o := pos.val) height (kp ▸ apart) (by rwa [kp, ← hpos, size_arr])
  rw [kp, ← hpos, ← ha] at step
  generalize child _ 2 _ _ _ = node at step ht all
  have pair i (m : i ∈ nums above.val) c (lt : c < 2) := all (2 * i + c) (List.mem_flatMap.2 ⟨i, m, List.mem_map_of_mem (List.mem_range.2 lt)⟩)
  ob runs_of (l := nums above.val) (f := fun i => L (node (2 * i)) ++ L (node (2 * i + 1)))
    (by rw [o_deref, ht, slots, List.flatMap_assoc]; simp [List.range_succ])
    (fun i m => List.length_append.trans (congrArg₂ (· + ·) (pair i m 0 (by omega)) (pair i m 1 (by omega)))) (by decide) => hashed hh
  let up (mend : Prop) [Decidable mend] i := if mend ∧ ¬ 2 * i + 1 < width.val then L (node (2 * i)) else H (L (node (2 * i)) ++ L (node (2 * i + 1)))
  refine ospec_bind (P := fun r : alloc.vec.Vec _ => r.val.map (fun d : Std.Array U8 32#usize => bytes d.val) = (nums above.val).map (up True)) ?_ fun r hr => ?_
  · refine for_inv (fun n r => ∀ j : ℕ, (r.val.map fun d : Std.Array U8 32#usize => bytes d.val)[j]? = ((nums above.val)[j]?).map (up (j < n)))
      (fun j => by rw [hh, List.getElem?_map]; simp [up]) fun n r _ _ inv => ?_
    unfold tree_paths.twos_loop.body
    for_next lt
    swap
    · oend
      refine List.ext_getElem? fun j => (inv j).trans ?_
      by_cases c : j < n.val
      · simp [up, c]
      · simp [List.getElem?_eq_none (l := above.val) (i := j) (by simp at lt; omega)]
    rename_i n' hn
    ob o_vidx _ _ => i hi
    ob o_div _ _ => half ⟨-, hhalf⟩
    replace hhalf : half.val = width.val / 2 := hhalf
    have other j (ne : n.val ≠ j) : up (j < n.val + 1) = up (j < n.val) := by simp only [up, show j < n.val + 1 ↔ j < n.val by omega]
    split <;> rename_i c <;> simp only [ge_iff_le, UScalar.le_equiv] at c
    · ob o_mul _ _ => o ho
      ob take_spec _ _ _ => alone ⟨-, hal⟩
      ob o_vidxm _ _ => ⟨_, put⟩ ⟨old, hput⟩
      oend
      refine ⟨lt, hn, rfl, fun j => ?_⟩
      rw [hput, List.map_set]
      by_cases same : n.val = j
      · subst same
        have := run_get all (slots_get (k := 2) (c := 0) (by omega) (l := nums above.val) (r := n.val) (i := i.val) (by simp [hi]))
        rw [← ht, show (2 * n.val + 0) * 32 = o.val by simp [ho]; omega] at this
        rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 old).1)]
        simp [hi, up, hal, this, show width.val ≤ 2 * i.val + 1 by omega]
      · rw [List.getElem?_set_ne same, other j same, inv]
    · oend
      refine ⟨lt, hn, rfl, fun j => (inv j).trans ?_⟩
      by_cases same : n.val = j
      · simp [← same, hi, up, show ¬ width.val ≤ 2 * i.val + 1 by omega]
      · rw [other j same]
  obtain ⟨n, k⟩ := known_map (f := fun i => if 2 * i + 1 < width.val then blake true (node (2 * i) ++ node (2 * i + 1)) else node (2 * i))
    (hr.trans (List.map_congr_left fun i _ => by simp only [up, true_and, ite_not, apply_ite L, L_blake, L_append]))
  oend
  exact ⟨n, fun height => k ▸ step height⟩

@[step] theorem all_below_spec (places : Slice Usize) (width : Usize) :
    tree_paths.all_below places width ⦃ _ => ∀ p ∈ nums places.val, p < width.val ⦄ok := by
  refine for_inv0 (fun i => ∀ p ∈ places.val.take i, p.val < width.val) (by simp) fun i _ _ inv => ?_
  unfold tree_paths.all_below_loop.body
  for_next lt
  · ob o_sidx _ _ => p hp
    ob o_assert _ => _ low
    oend
    exact ⟨lt, ‹_›, rfl, take_snoc hp ▸ List.forall_mem_append.2 ⟨inv, List.forall_mem_singleton.2 low⟩⟩
  · oend
    rw [List.take_of_length_le (by simpa using lt)] at inv
    exact List.forall_mem_map.2 inv

@[step] theorem all_root_spec (nodes : Slice (Std.Array U8 32#usize)) (root : Std.Array U8 32#usize) :
    tree_paths.all_root nodes root ⦃ _ => ∀ d ∈ nodes.val, d.val = root.val ⦄ok := by
  refine for_inv0 (fun i => ∀ d ∈ nodes.val.take i, d.val = root.val) (by simp) fun i _ _ inv => ?_
  unfold tree_paths.all_root_loop.body
  for_next lt
  · ob o_sidx _ _ => p hp
    ob o_same _ _ => b hb
    ob o_assert _ => _ yes
    oend
    exact ⟨lt, ‹_›, rfl, take_snoc hp ▸ List.forall_mem_append.2 ⟨inv, List.forall_mem_singleton.2 (hb yes)⟩⟩
  · oend
    rwa [List.take_of_length_le (by simpa using lt)] at inv

@[step] theorem fours_spec (proof : Slice U8) (pos width : Usize) (places : Slice Usize) (nodes : Slice (Std.Array U8 32#usize))
    (len : places.val.length = nodes.val.length) : tree_paths.fours proof pos width places nodes ⦃ above hashed pos' =>
    KL.File.fours (blake true) (arr proof.val) (known places.val nodes.val) pos.val = some (known above.val hashed.val, pos'.val) ⦄ok := by
  unfold tree_paths.fours
  ob o_rem _ _ => r ⟨-, hr⟩
  ob o_assert _ => _ rfl
  ob all_below_spec _ _ => _ low
  ob children_spec _ _ _ _ _ _ len => ⟨above, text, pos'⟩ ⟨-, ha, hpos, fits, ht, all⟩
  simp only [show (4#usize).val = 4 from rfl] at ha hpos ht all
  have kp := known_places len
  have step := fours_eq (blake true) (arr proof.val) (width := width.val) (o := pos.val) (kp ▸ low) (Nat.dvd_of_mod_eq_zero hr.symm)
    (by rwa [kp, ← hpos, size_arr])
  rw [kp, ← hpos, ← ha] at step
  generalize child _ 4 _ _ _ = node at step ht all
  have four i (m : i ∈ nums above.val) c (lt : c < 4) := all (4 * i + c) (List.mem_flatMap.2 ⟨i, m, List.mem_map_of_mem (List.mem_range.2 lt)⟩)
  ob runs_of (l := nums above.val) (f := fun i => L (node (4 * i) ++ node (4 * i + 1) ++ node (4 * i + 2) ++ node (4 * i + 3)))
    (by rw [o_deref, ht, slots, List.flatMap_assoc]; simp [List.range_succ])
    (fun i m => by
      simp only [L_append, List.length_append]
      rw [four i m 1 (by omega), four i m 2 (by omega), four i m 3 (by omega), ← Nat.add_zero (4 * i), four i m 0 (by omega)]; rfl)
    (by decide) => hashed hh
  simp only [← L_blake] at hh
  oend
  exact step.trans (by rw [(known_map hh).2])

/-- If the Rust returns, Lean's check of the paths passes and ends at the same position. -/
@[step] theorem paths_spec (proof : Slice U8) (pos width : Usize) (root : Std.Array U8 32#usize) (places : alloc.vec.Vec Usize)
    (nodes : alloc.vec.Vec (Std.Array U8 32#usize)) : tree_paths.paths proof pos width root places nodes ⦃ pos' =>
    KL.File.paths (blake true) (arr proof.val) width.val (arr root.val) (known places.val nodes.val) pos.val = some ((), pos'.val) ⦄ok := by
  unfold tree_paths.paths
  ob o_assert _ => _ len
  ob all_below_spec _ _ => _ low
  replace len : places.val.length = nodes.val.length := by simpa using congrArg UScalar.val len
  let climb (w : ℕ) := KL.File.climb (blake true) (arr proof.val) (Nat.clog 2 w) w
  refine ospec_bind (P := fun r : Usize × alloc.vec.Vec _ => ∃ top, climb width.val (known places.val nodes.val) pos.val = some (known top r.2.val, r.1.val)) ?_ ?_
  · refine loop_inv (fun s => s.2.2.1.val.length = s.2.2.2.val.length ∧
      climb width.val (known places.val nodes.val) pos.val = climb s.2.1.val (known s.2.2.1.val s.2.2.2.val) s.1.val) ⟨len, rfl⟩ ?_
    rintro ⟨o, w, ps, ds⟩ ⟨len, inv⟩
    dsimp only at len inv ⊢
    unfold tree_paths.paths_loop.body
    split <;> rename_i c <;> simp only [gt_iff_lt, UScalar.lt_equiv, show (1#usize).val = 1 from rfl] at c
    · ob twos_spec _ _ _ _ _ (by simpa only [o_deref] using len) => ⟨ps', ds', o'⟩ ⟨len', step⟩
      ob o_div _ _ => half ⟨-, hh⟩
      ob o_sub _ _ => w' ⟨-, hw⟩
      oend
      replace hh : half.val = w.val / 2 := hh
      simp only [o_deref] at step
      refine ⟨len', inv.trans ?_⟩
      simp only [climb]
      rw [Nat.clog_of_two_le (by omega) c, step, show w'.val = (w.val + 1) / 2 by omega]; rfl
    · oend
      refine ⟨ps.val, inv.trans ?_⟩
      simp only [climb]
      rw [Nat.clog_of_right_le_one (by omega)]; rfl
  rintro ⟨o, ds⟩ ⟨top, e⟩
  simp only [uncurry_apply_pair]
  ob all_root_spec _ _ => _ all
  oend
  simp only [o_deref] at low all
  have g1 : (known places.val nodes.val).all (·.1 < width.val) = true :=
    List.all_eq_true.2 fun q m => decide_eq_true (low _ (List.of_mem_zip m).1)
  have g2 : (known top ds.val).all (KL.File.same ·.2 (arr root.val)) = true := List.all_eq_true.2 fun q m => by
    obtain ⟨d, m, e⟩ := List.mem_map.1 (List.of_mem_zip m).2
    rw [← e, all d m]; exact decide_eq_true rfl
  simp only [climb] at e
  simp only [KL.File.paths, guard, g1, if_true, Bind.bind, StateT.bind, pure, StateT.pure, Option.bind_some, e, g2]

end FV.TreePaths
