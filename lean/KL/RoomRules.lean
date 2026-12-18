-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RoomRules.lean: labels, and sets on marked entries. -/
import KL.More2
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {book : Book} {facts : List Fact} {m : Starred} {j k : Var} {as : List Var}
theorem fewOnes_sound {M m d d' vs} : Sound G σ ρ now ((Rule.fewOnes M m d d' vs).apply book facts) :=
  sound_when fun ⟨h1, h2, h3⟩ => by
    props
    intro hc hM hm e he r _
    obtain ⟨n, n0, n1, hn⟩ := hm _ (In.env he vs)
    choose! t t0 t1 ht using fun i (hi : i < d.top + 1) => hM (i :: vs.map e) (.cons (Nat.le_of_lt_succ hi) (In.env he vs))
    have s := holds_leaf hc he; have big := Big.low (p := p); have a := he.lt d; have b := h2 ▸ he.lt d'
    simp only [sumT_cons, sumT_nil, val_bound, hn] at s
    rw [sum_congr rfl (g := fun i => (t i : ZMod p)) fun i hi => by simp [map_update h1, ht i (mem_range.1 hi)], Int.cast_one, one_mul, add_zero, ← Int.cast_sum, ZMod.intCast_eq_intCast_iff_dvd_sub] at s
    have u : ∑ i ∈ range (d.top + 1), t i ≤ d.top + 1 := by { simpa using sum_le_sum (s := range (d.top + 1)) fun i hi => t1 i (mem_range.1 hi) }; have v := sum_nonneg (s := range (d.top + 1)) fun i hi => t0 i (mem_range.1 hi)
    have z := Int.eq_zero_of_abs_lt_dvd s (by rw [abs_lt]; omega)
    have := t0 _ a; have := t1 _ a; have := t0 _ b
    by_cases c : e d = e d'
    · rcases show t (e d) = 0 ∨ t (e d) = 1 by omega with x | x <;> simp [← c, ht _ a, x]
    have := add_le_sum (fun i hi => t0 i (mem_range.1 hi)) (mem_range.2 a) (mem_range.2 b) c
    rcases show t (e d) = 0 ∨ t (e d') = 0 by omega with x | x <;> simp [c, ht _ a, ht _ b, x]
theorem withinBoth_sound {a shape lo hi lo' hi'} : Sound G σ ρ now ((Rule.withinBoth a shape lo hi lo' hi').apply book facts) :=
  sound_when fun _ => by
    props
    intro h h' l hl
    obtain ⟨n, _, _, x⟩ := h l hl; obtain ⟨n', _, _, y⟩ := h' l hl; have := Big.low (p := p)
    have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (x.symm.trans y)) (by rw [abs_lt]; omega)
    exact ⟨n, by omega, by omega, x⟩
theorem amongRun_sound {a shape V v lo} : Sound G σ ρ now ((Rule.amongRun a shape V v lo).apply book facts) :=
  sound_some <| by
    props
    intro h0 h1 h l hl
    have run (k) (hk : k ≤ v.top + 1) : σ V [k] = lo + k := by
      induction k with
      | zero => simpa using holds_equal.1 h0 _ ok_zero ρ (.refl _ _)
      | succ k ih => simpa [ih (by omega), add_assoc, add_comm 1 k] using holds_equal.1 h1 _ (ok_zero.update (v := v) (i := k) (by omega)) ρ (.refl _ _)
    obtain ⟨n, x, y, z⟩ := h l hl
    obtain ⟨k, rfl⟩ := Int.le.dest x
    exact ⟨k, by omega, by rw [z, run k (by omega)]; simp⟩
theorem digits_hot (f : ℕ → ℕ → ZMod p) : ∀ (xs : List Var) (n : ℕ), (∀ x ∈ xs, x.top = 1) → (∀ i < n + xs.length, f i 0 = 1 ∧ f i 1 = 0 ∨ f i 0 = 0 ∧ f i 1 = 1) →
    ∃ y < volume (tops xs), ∀ e, Ok e → ((xs.zipIdx n).map fun x => f x.2 (e x.1)).prod = if (radix xs).val e = y then 1 else 0
  | [], _, _, _ => ⟨0, by simp, by simp⟩
  | x :: xs, n, t, h => by
    obtain ⟨y, a, b⟩ := digits_hot f xs (n + 1) (fun _ m => t _ (.tail _ m)) fun i hi => h i (by simp; omega)
    have u := t x (.head _)
    rcases h n (by simp) with c | c <;> [refine ⟨y, by simp [u]; omega, fun e he => ?_⟩; refine ⟨volume (tops xs) + y, by simp [u]; omega, fun e he => ?_⟩] <;> have := radix_lt he xs <;>
      rcases show e x = 0 ∨ e x = 1 by have := he x; omega with z | z <;> simp [b e he, z, c] <;> omega
theorem labelled_sound {L E d q q' b xs} : Sound G σ ρ now ((Rule.labelled L E d q q' b xs).apply book facts) :=
  sound_when fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => by
    simp only [Props.add, oneEach, List.append_nil, List.nil_append]
    props
    intro hL h0 hz
    have key (s) (hs : s ≤ d.top) : ∃ y < q.top + 1, ∀ i < q.top + 1, σ L [s, i] = if i = y then 1 else 0 := by
      obtain ⟨y, a, c⟩ := digits_hot (fun i x => σ E [s, i, x]) xs 0 h7 fun i hi => by
        have he := (ok_zero.update (v := d) hs).update (v := b) (i := i) (by omega)
        have u := holds_equal.1 h0 _ he ρ (.refl _ _); have v := hz _ he ρ (.refl _ _)
        simp [h3] at u v; rcases v with v | v <;> rw [v] at u
        exacts [.inr ⟨v, by linear_combination u⟩, .inl ⟨by linear_combination u, v⟩]
      refine ⟨y, h6 ▸ a, fun i hi => ?_⟩
      obtain ⟨e, he, x⟩ := all_flat (groups := [[d], xs]) (l := [s, i]) (by simpa using h1) (.cons (by simpa using hs) (.cons (by dsimp only; omega) .nil))
      simp at x
      rw [← x.2, ← c e he]; simpa [prodF, comp_def, ← x.1] using holds_equal.1 hL e he ρ (.refl _ _)
    refine ⟨⟨fun e he r _ => ?_, fun e he r _ => ?_⟩, fun l hl => ?_⟩
    · obtain ⟨y, -, c⟩ := key _ (he d); simp [c _ (he.lt q), c _ (h5 ▸ he.lt q')]; split_ifs <;> simp_all
    · obtain ⟨y, a, c⟩ := key _ (he d); simp only [cube_nil, sumT_cons, sumT_nil, val_bound]
      rw [sum_congr rfl (g := fun i => if i = y then 1 else 0) fun i hi => by simp [h2, c i (mem_range.1 hi)]]; simp [a]
    obtain _ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩ := hl
    obtain ⟨y, -, c⟩ := key _ a
    rw [c _ (Nat.lt_succ_of_le b)]; split; exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
theorem countWithin_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {pre parts V top c} : Sound G σ ρ now ((Rule.countWithin pre parts V top c).apply book facts) :=
  sound_when fun h => by
    props
    intro l hl
    rw [show σ c = _ from hf _ h, countsF, countF, clip]
    split_ifs; exacts [⟨_, Int.natCast_nonneg _, Nat.cast_le.2 (List.count_le_length.trans_eq (bag_length ..)), (Int.cast_natCast _).symm⟩, ⟨0, by simp⟩, ⟨0, by simp⟩]
/-- An entry counts with its factor, or is star with the factor 1. -/
theorem marked_val (ok : m.fits j k as) (h : ∀ c ∈ m.claims j k as, c.Holds σ ρ now) {i a} (hi : In (i :: a) (tops (j :: as))) : ((∀ u ≤ m.s.v.top, (σ m.s.c (a ++ [u])).val < 2 ^ (k.top + 1)) ∧
    prodBox [k.top, m.s.v.top] (fun l => σ m.s.N (i :: a ++ l)) = ((tallied (σ m.s.V) (fun v => σ m.s.c (a ++ v)) m.s.v.top).map (σ m.s.x [i] - ·)).prod) ∧ ∀ q ∈ m.marks, ∀ l, In l (tops q.vs) →
      σ q.g (a ++ l) = 1 ∧ σ q.F (i :: a ++ l) = σ m.s.x [i] - σ q.a (a ++ l) ∨ σ q.g (a ++ l) = 0 ∧ σ q.F (i :: a ++ l) = 1 ∧ σ q.a (a ++ l) = m.star := by
  obtain ⟨h3, h4, h5⟩ := of_decide_eq_true ok
  have := joined_val (s := { m.s with parts := [] }) h3 h4 nofun (fun c x => h c (List.mem_append_left _ x)) hi
  refine ⟨⟨this.1, this.2.2⟩, fun q hq => all_app (h5 q hq) (P := fun a l => σ q.g (a.tail ++ l) = 1 ∧ σ q.F (a ++ l) = σ m.s.x [a.headD 0] - σ q.a (a.tail ++ l) ∨
    σ q.g (a.tail ++ l) = 0 ∧ σ q.F (a ++ l) = 1 ∧ σ q.a (a.tail ++ l) = m.star) (fun e he => ?_) _ hi⟩
  have z c x := h c (List.mem_append_right _ (List.mem_flatMap_of_mem hq x))
  simp only [List.forall_mem_cons] at z
  have u := holds_leaf z.1 he; have v := holds_leaf z.2.2.1 he
  rcases holds_bits.1 z.2.1 e he with c | c <;> simp only [List.map_append] at c <;> simp [c] at u v ⊢
  exacts [⟨u, v⟩, u.trans (by ring)]
theorem even_iff {all : List Starred} {l} : (bag σ l (all.flatMap (·.marks.map fun q => (q.F, tops q.vs)))).prod = (bag σ l (all.map fun m => (m.s.N, [k.top, m.s.v.top]))).prod ↔
    (all.map fun m => (m.marks.map fun q => prodBox (tops q.vs) fun y => σ q.F (l ++ y)).prod).prod = (all.map fun m => prodBox [k.top, m.s.v.top] fun y => σ m.s.N (l ++ y)).prod := by
  simp only [bag_prod, List.flatMap_def, List.prod_flatten, List.map_map, comp_def, List.map_flatten]
theorem prod_pow_sum {α} (x : ZMod p) {f g : α → ZMod p} {n : α → ℕ} : ∀ l : List α, (∀ a ∈ l, f a * x ^ n a = g a) → (l.map f).prod * x ^ (l.map n).sum = (l.map g).prod
  | [], _ => by simp
  | a :: l, h => by simp only [List.map_cons, List.prod_cons, List.sum_cons, ← h a (.head _), ← prod_pow_sum x l fun b m => h b (.tail _ m)]; ring
theorem byMarked_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {all w} : Sound G σ ρ now ((Rule.byMarked all j k as w).apply book facts) :=
  sound_when fun ⟨h1, h2, h3, h4, h5⟩ ⟨hc, h⟩ => ⟨nofun, List.forall_mem_map.2 fun s hs a ha => by
    have val m (hm : m ∈ all) {i} (hi : i < 2) := marked_val (h5 m hm).1 (fun c x => hc c (List.mem_flatMap_of_mem hm (List.mem_append_left _ x))) (.cons (show i ≤ j.top by omega) ha)
    let n (m : Starred) := (m.marks.map fun q => ((box (tops q.vs)).map fun l => if σ q.g (a ++ l) = 1 then 0 else 1).sum).sum
    have more m (hm : m ∈ all) : (∀ v ≤ m.s.v.top, σ m.V' [v] = σ m.s.V [v] ∧ σ m.c' (a ++ [v]) = σ m.s.c (a ++ [v])) ∧ σ m.V' [m.s.v.top + 1] = m.star ∧ (σ m.c' (a ++ [m.s.v.top + 1])).val = n m ∧ n m < 2 ^ w := by
      have z c x := hc c (List.mem_flatMap_of_mem hm (List.mem_append_right _ x))
      simp only [Starred.longer, List.forall_mem_cons] at z
      obtain ⟨-, nd, nq⟩ := of_decide_eq_true (h5 m hm).1
      have lt : n m < 2 ^ w := lt_of_le_of_lt (by
        rw [Starred.parts, Parts.size, List.map_map]; exact List.sum_le_sum fun q _ => (List.sum_le_card_nsmul _ 1 (List.forall_mem_map.2 fun _ _ => by split <;> omega)).trans (by simp [box_length])) (h5 m hm).2
      refine ⟨fun v hv => all_app (nd.sublist (l₁ := as ++ [m.s.v]) (by simp)) (P := fun a l => σ m.V' l = σ m.s.V l ∧ σ m.c' (a ++ l) = σ m.s.c (a ++ l))
        (fun e he => ⟨holds_same.1 z.1 e he, by simpa using holds_same.1 z.2.2.1 e he⟩) a ha _ (.cons hv .nil), by simpa using holds_equal.1 z.2.1 _ ok_zero ρ (.refl _ _), ?_, lt⟩
      obtain ⟨e, he, rfl, -⟩ := In.exists_env (nd.sublist (l₁ := as) (by simp)) ha ok_zero
      have big := Big.low (p := p); have := Nat.pow_le_pow_right two_pos h4
      rw [← ZMod.val_cast_of_lt (show n m < p by omega)]
      refine congrArg _ ((show _ = _ by simpa using holds_equal.1 z.2.2.2.1 e he ρ (.refl _ _)).trans ?_)
      simp only [n, sumT, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Nat.cast_list_sum]
      refine congrArg _ (List.map_congr_left fun q hq => ?_)
      have nd := List.nodup_append.1 (nq q hq).of_cons
      have one := sumOver_box nd.2.1 (fun l => σ q.g (as.map e ++ l)) e; have all := sumOver_box nd.2.1 (fun _ => (1 : ZMod p)) e
      rw [← sumOver_congr (f := prodF σ ρ [leaf q.g (as ++ q.vs)]) _ he fun u _ x => by simp [List.map_congr_left fun v y => x v fun c => nd.2.2 v y v c rfl]] at one
      simp only [comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.val, one, show prodF σ ρ [] = fun _ => 1 from rfl, all, Nat.cast_list_sum, List.map_map, Int.cast_one, one_mul, add_zero,
        ← List.sum_map_mul_left, ← List.sum_map_add]
      exact congrArg _ (List.map_congr_left fun l hl => by rcases (val m hm two_pos).2 q hq l (mem_box.1 hl) with c | c <;> simp [c.1])
    refine hf _ h1 a ha (List.forall_mem_map.2 fun m hm v hv => ?_) (fun i hi => ?_) _ (List.mem_map_of_mem hs)
    · rcases (show v ≤ m.s.v.top + 1 from hv).lt_or_eq with c | rfl
      exacts [((more m hm).1 v (by omega)).2 ▸ ((val m hm two_pos).1.1 v (by omega)).trans_le (Nat.pow_le_pow_right two_pos h3), (more m hm).2.2.1 ▸ (more m hm).2.2.2]
    have ev := congrArg (· * (all.map fun m => (σ m.s.x [i] - m.star) ^ n m).prod) (even_iff.1 (h _ (.head _) _ (.cons (show i ≤ j.top by omega) ha)))
    simp only [← List.prod_map_mul] at ev
    rw [List.map_map, List.map_map]
    refine (congrArg _ (List.map_congr_left fun m hm => ?_)).trans (ev.trans (congrArg _ (List.map_congr_left fun m hm => ?_)))
    · simp only [comp_def, prod_bag, Starred.parts, List.map_map]
      exact (prod_pow_sum _ _ fun q hq => prod_pow_sum _ _ fun l hl => by rcases (val m hm hi).2 q hq l (mem_box.1 hl) with c | c <;> simp only [List.cons_append] at c <;> simp [c]).symm
    rw [(val m hm hi).1.2, comp_apply]; dsimp only [tallied]
    rw [List.range_succ (n := m.s.v.top + 1), List.flatMap_append, List.flatMap_congr (l := List.range _) fun v hv => by
      rw [← ((more m hm).1 v (Nat.le_of_lt_succ (List.mem_range.1 hv))).1, ← ((more m hm).1 v (Nat.le_of_lt_succ (List.mem_range.1 hv))).2]]
    simp [more m hm]⟩
theorem markedBack_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {all} : Sound G σ ρ now ((Rule.markedBack all j k as).apply book facts) :=
  sound_when fun h1 ⟨hc, hd⟩ => ⟨nofun, List.forall_mem_singleton.2 <| by
    rintro _ (_ | @⟨i, _, a, _, hi, ha⟩)
    refine even_iff.2 (congrArg _ (List.map_congr_left fun m hm => ?_))
    obtain ⟨c0, ok, few, near⟩ := h1 m hm
    have val := marked_val ok (fun c x => hc c (List.mem_flatMap_of_mem hm (List.mem_append_left _ x))) (.cons hi ha)
    have d := List.forall_mem_cons.1 fun c x => hd c (List.mem_flatMap_of_mem hm x)
    have out v (hv : v ≤ m.s.v.top) : σ m.s.V [v] ≠ m.star := fun c => by
      obtain ⟨n, n0, n1, e⟩ := d.1 _ (.cons hv .nil); have := Big.low (p := p)
      have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (e.symm.trans c)) (by rw [abs_lt]; omega); omega
    have inside q (hq : q ∈ m.marks) l (hl : In l (tops q.vs)) (g : σ q.g (a ++ l) = 1) : ∃ v ≤ m.s.v.top, σ q.a (a ++ l) = σ m.s.V [v] := by
      rw [all_app ((of_decide_eq_true ok).2.2 q hq).of_cons (P := fun a l => σ q.g (a ++ l) = 1 → σ q.a (a ++ l) = σ q.b (a ++ l)) (fun e he g => by
        simpa [g, add_neg_eq_zero] using hc _ (List.mem_flatMap_of_mem hm (List.mem_append_right _ (List.mem_map_of_mem hq))) e he ρ (.refl _ _)) a ha l hl g]
      exact d.2 _ (List.mem_map_of_mem hq) _ (by simpa [tops] using List.rel_append ha hl)
    have perm := count_core (L := (bag σ a m.parts).filter (· ≠ (m.star : ZMod p))) (V := σ m.s.V) (c := fun v => σ m.s.c (a ++ v)) (top := m.s.v.top) (((List.length_filter_le ..).trans_eq (bag_length ..)).trans_lt few) (fun y hy => by
      simp only [List.mem_filter, bag, Starred.parts, List.flatMap_map, List.mem_flatMap, List.mem_map, decide_eq_true_eq] at hy
      obtain ⟨⟨q, hq, l, hl, rfl⟩, ne⟩ := hy
      exact inside q hq l (mem_box.1 hl) ((val.2 q hq l (mem_box.1 hl)).resolve_right fun c => ne c.2.2).1) fun v hv => by
      simp only [show σ m.s.c = _ from hf _ c0, countsF, show (tops as).length = a.length from ha.length_eq.symm, List.take_left', List.drop_left']
      rw [countF, clip_inside (.cons hv .nil), List.count_filter (by simpa using out v hv)]; congr
    rw [val.1.2, tallied, ← (perm.map _).prod_eq, show ∀ L : List (ZMod p), ((L.filter (· ≠ (m.star : ZMod p))).map (σ m.s.x [i] - ·)).prod = (L.map fun y : ZMod p => if y = m.star then 1 else σ m.s.x [i] - y).prod from
      fun L => by induction L <;> simp_all [List.filter_cons]; split <;> simp_all, prod_bag, Starred.parts, List.map_map]
    refine congrArg _ (List.map_congr_left fun q hq => prodBox_congr fun l hl => ?_)
    rcases val.2 q hq l hl with c | c
    · obtain ⟨v, hv, e⟩ := inside q hq l hl c.1; exact c.2.trans (if_neg (e ▸ out v hv)).symm
    · exact c.2.1.trans (if_pos c.2.2).symm⟩
end KL.RulesKit
