-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RunTermOk.lean: the evaluator gives the terms' value, whatever steps are chosen. -/
import KL.RunTerm
import KL.RunSound
set_option linter.unusedSectionVars false
namespace KL.Run
open Finset Function
variable {F : Type} [CommRing F] [Loops F] [Loops.Ok F] [DecidableEq F] {e : Env}

@[simp] theorem inB_iff : ∀ {l shape : List ℕ}, inB l shape ↔ In l shape
  | [], [] => by simp [inB]
  | _ :: _, _ :: _ => by simp [inB, inB_iff]
  | [], _ :: _ => by simp [inB]
  | _ :: _, [] => by simp [inB]
theorem unflat_flat {l shape : List ℕ} (h : In l shape) : unflat shape (flat shape l) = l := by
  induction h with
  | nil => rfl
  | cons _ h ih =>
    have := flat_lt h
    rw [flat, unflat, mul_comm, Nat.mul_add_div (volume_pos _), Nat.mul_add_mod, Nat.mod_eq_of_lt this, ih, Nat.div_eq_of_lt this]; rfl
theorem flatAff_val : ∀ (shape : List ℕ) (as : List Aff), (flatAff shape as).val e = flat shape (as.map (Aff.val e))
  | [], _ => by simp [flatAff, flat]
  | _ :: _, [] => by simp [flatAff, flat]
  | _ :: ns, a :: as => by simp [flatAff, flat, flatAff_val ns as, mul_comm]
theorem in_most (he : Ok e) : ∀ {as : List Aff} {shape}, In (as.map Aff.most) shape → In (as.map (Aff.val e)) shape
  | [], _, h => h
  | a :: _, _, .cons h h' => .cons ((a.val_le he).trans h) (in_most he h')
theorem unflat_most (he : Ok e) (as : List Aff) : unflat (as.map Aff.most) ((flatAff (as.map Aff.most) as).val e) = as.map (Aff.val e) := by
  rw [flatAff_val, unflat_flat (in_most he (List.forall₂_refl _))]
theorem flat_unflat : ∀ {shape j}, j < volume shape → In (unflat shape j) shape ∧ flat shape (unflat shape j) = j
  | [], _, h => ⟨.nil, by simp at h; simp [flat, h]⟩
  | _ :: ns, j, h => have p := flat_unflat (Nat.mod_lt j (volume_pos ns))
    ⟨.cons (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))) p.1, by rw [unflat, flat, p.2, Nat.div_add_mod']⟩
theorem envAt_ok {params l} (hn : params.Nodup) (hl : In l (tops params)) : Ok (envAt params l) ∧ (∀ v ∉ params, envAt params l v = 0) ∧ params.map (envAt params l) = l := by
  obtain ⟨e, he, rfl, -⟩ := hl.exists_env hn ok_zero
  have h0 : ∀ v ∉ params, envAt params (params.map e) v = 0 := fun v hv => by simp [envAt, List.idxOf_eq_length hv]
  exact ⟨fun v => by by_cases hv : v ∈ params; exacts [(envAt_map e hv).trans_le (he v), (h0 v hv).trans_le v.top.zero_le], h0, List.map_congr_left fun v => envAt_map e⟩
theorem lt_above {v} : ∀ {vs : List Var}, v ∈ vs → v.name < above vs
  | _ :: _, .head _ => (Nat.lt_succ_self _).trans_le (le_max_left ..)
  | _ :: _, .tail _ h => (lt_above h).trans_le (le_max_right ..)
theorem take_out (he : Ok e) (bs) {g f : Env → F} (h : ∀ e', Ok e' → (∀ v ∉ bs, e' v = e v) → g e' = g e) : sumOver bs (fun e => g e * f e) e = g e * sumOver bs f e := by
  rw [← sumOver_mul]; exact sumOver_congr _ he fun e' a b => by rw [h e' a b]
theorem sumOver_list {α : Type} (bs) (f : α → Env → F) : ∀ l : List α, (l.map fun a => sumOver bs (f a) e).sum = sumOver bs (fun e => (l.map (f · e)).sum) e
  | [] => by simp
  | a :: l => by simp [sumOver_add, sumOver_list bs f l]

/-! ## Tables of parts -/
def Summand.val (e : Env) (q : Summand F) : F := sumOver q.1 (prodN q.2) e
theorem steps_val (he : Ok e) (lazy hole) : ∀ fuel (q : Summand F), (steps lazy hole fuel q).val e = q.val e
  | 0, _ => rfl
  | fuel + 1, q => by
    unfold steps; split
    · rename_i h
      obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨r, k, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
      refine (steps_val he lazy hole fuel _).trans (List.foldlRecOn (motive := (Summand.val e · = _)) _ _ (Go.sound he k) fun r ih g _ => ?_)
      cases w : Go.apply r.1 r.2 g; exacts [ih, (Go.sound he w).trans ih]
    · rfl
theorem nil_val {q : Summand F} (h : q.2.any Node.nil) : q.val e = 0 := by
  obtain ⟨⟨k, x, y⟩, m, h⟩ := List.any_eq_true.1 h
  refine (congrArg (sumOver q.1 · e) (funext fun e => List.prod_eq_zero (List.mem_map.2 ⟨_, m, ?_⟩))).trans (sumOver_zero ..)
  cases k <;> simp_all [Node.nil, Node.val, Kind.at]
/-- The table has n entries, and x at j. -/
def Has (n j : ℕ) (x : F) : Option (Array F) → Prop | none => x = 0 | some a => a.size = n ∧ a[j]? = some x
variable {n j : ℕ} {x y : F} {acc : Option (Array F)}
theorem Has.plus {d} (h : Has n j x acc) (h' : Has n j y (some d)) : Has n j (x + y) (plus acc d) := by
  cases acc with
  | none => rwa [show x = 0 from h, zero_add]
  | some a => exact ⟨by simp [h.1, h'.1], by simp [Array.getElem?_zipWith, h.2, h'.2]⟩
theorem Has.full (h : Has n j x acc) (hj : j < n) : Has n j x (some (match (generalizing := false) acc with | none => .replicate n 0 | some a => a)) := by
  cases acc; exacts [⟨by simp, by simp [hj, show x = 0 from h]⟩, h]
theorem has_table (he : Ok e) {us} (h0 : ∀ v ∉ us, e v = 0) (q : Summand F) : Has (volume (tops us)) (flat (tops us) (us.map e)) (q.val e) (some (table us q.1 q.2)) :=
  ⟨table_size .., (table_get he ..).trans (congrArg (some <| sumOver _ _ ·) (funext fun u => by split_ifs with h; exacts [rfl, (h0 u h).symm]))⟩
theorem Has.finish {hole : Var} (h : Has (hole.top + 1) j x acc) (hj : j ≤ hole.top) (q : Summand F) : Has (hole.top + 1) j (x + q.val (update (fun _ => 0) hole j)) (finish hole q acc) := by
  have tb := h.plus (by simpa [flat] using has_table (ok_zero.update hj) (us := [hole]) (fun v hv => update_of_ne (by simpa using hv) ..) q)
  unfold Run.finish
  split; · rwa [nil_val ‹_›, add_zero]
  generalize ending _ _ = z
  dsimp only; split; swap; · exact tb
  rename_i out w ns ht
  split; swap; · exact tb
  rename_i c
  obtain ⟨rfl, c1, c2, c3, c4⟩ := c
  have v : q.val (update (fun _ => 0) hole j) = sumOver z.2 (fun e => (if out.val e = j then 1 else 0) * prodN ns e) fun _ => 0 := by
    rw [sumOver_perm _ (List.isPerm_iff.1 c4)]
    refine (sumOver_ext _ _ fun e' g => by rw [tieAt_val ht, val_var, g _ c2, update_self]).trans (sumOver_env (out.vars ++ ns.flatMap Node.vars) (fun a b g => ?_) _ _ _ fun u m _ => update_of_ne ?_ ..)
    · rw [out.congr fun u m => g u (by simp [m]), prodN_env ns fun n m u m' => g u (List.mem_append_right _ (List.mem_flatMap.2 ⟨n, m, m'⟩))]
    · rintro rfl
      rcases List.mem_append.1 m with m | m; · exact c1 m
      obtain ⟨n, m, m'⟩ := List.mem_flatMap.1 m; simpa [has_iff.2 m'] using c3 n m
  have sc {a} (h : Has (hole.top + 1) j x (some a)) : Has (hole.top + 1) j (x + q.val (update (fun _ => 0) hole j)) (some (scatter z.2 out ns a)) :=
    ⟨.trans (eq_of_forall_ge_iff fun i => by simp only [← Array.getElem?_eq_none_iff, scatter_get, Option.map_eq_none_iff]) h.1, by rw [scatter_get, h.2, v]; rfl⟩
  have sc := sc (h.full (Nat.lt_succ_of_le hj))
  split; swap; · exact sc
  rename_i d a b _
  split; swap; · exact sc
  rename_i c
  obtain ⟨d1, d2, d3, d4, d5⟩ := c
  obtain ⟨l1, l2⟩ := flat_unflat (shape := tops z.2) (j := j) (by omega)
  obtain ⟨e, he, l3, -⟩ := l1.exists_env d3 ok_zero
  have r : (radix z.2).val e = j := by rw [val_radix, l3, l2]
  have := landing he d3 (vs := []) (by simp) fun e => d.getD ((radix z.2).val e) 0
  rw [List.append_nil, sumOver_nil, r] at this
  refine h.plus ⟨d4, ?_⟩
  rw [v, sumOver_env z.2 (fun a b g => ?_) _ _ e fun u m m' => absurd m m', this]; · simp [show j < d.size by omega]
  simp only [prodN, List.map, List.prod_singleton, Node.val, Kind.at, Aff.same_val d2, Aff.same_val d1, (radix z.2).congr (e := a) (e' := b) (by simpa using g)]
section
variable (he : Ok e) {params : List Var} (h0 : ∀ v ∉ params, e v = 0)
include he h0
theorem Has.addPart (h : Has (volume (tops params)) (flat (tops params) (params.map e)) x acc) (q : Summand F) :
    Has (volume (tops params)) (flat (tops params) (params.map e)) (x + q.val e) (addPart params acc q) := by
  have tb := h.plus (has_table he h0 q)
  unfold Run.addPart
  split; · rwa [nil_val ‹_›, add_zero]
  split
  · rename_i c; rw [List.isEmpty_iff, List.isEmpty_iff] at c; obtain ⟨c, rfl⟩ := c; rwa [c] at tb
  split; · exact tb
  dsimp only; split; swap; · exact tb
  rename_i c
  have lt := flat_lt (in_map he params)
  generalize hh : Var.mk _ _ = hole
  have fresh (v) (m : v ∈ params ++ q.1 ++ q.2.flatMap Node.vars) : v ≠ hole := fun g => by have := lt_above m; rw [g, ← hh] at this; exact lt_irrefl _ this
  have top : volume (tops params) = hole.top + 1 := by rw [← hh]; simp only; omega
  have k := ok_zero.update (show flat (tops params) (params.map e) ≤ hole.top by omega)
  rw [top] at h ⊢
  convert h.finish (by omega) _ using 2
  rw [steps_val k, Summand.val, ← landing he c.1 c.2]
  refine (sumOver_env (g := fun e' => (if (radix params).val e' = (radix params).val e then 1 else 0) * prodN q.2 e') (params ++ q.2.flatMap Node.vars) (fun a b g => ?_) _ _ _ fun u m m' => ?_).trans (sumOver_congr _ k fun e' a g => ?_)
  · rw [(radix params).congr (e := a) (e' := b) fun u m => g u (List.mem_append_left _ (by simpa using m)), prodN_env q.2 fun n m u m' => g u (List.mem_append_right _ (List.mem_flatMap.2 ⟨n, m, m'⟩))]
  · rw [update_of_ne (fresh u (by simp only [List.mem_append] at *; tauto)), h0 u fun g => m' (List.mem_append_left _ g)]
  · simp [prodN_cons, Node.val, Kind.at, norm_val a, g hole fun m => fresh _ (List.mem_append_left _ m) rfl, val_radix e]
theorem Has.fold : ∀ (qs : List (Summand F)) {x acc}, Has (volume (tops params)) (flat (tops params) (params.map e)) x acc →
    Has (volume (tops params)) (flat (tops params) (params.map e)) (x + (qs.map (·.val e)).sum) (qs.foldl (Run.addPart params) acc)
  | [], _, _, h => by simpa using h
  | q :: qs, _, _, h => by simpa [add_assoc] using Has.fold qs (h.addPart he h0 q)
theorem has_lay (qs : List (Summand F)) : Has (volume (tops params)) (flat (tops params) (params.map e)) (qs.map (·.val e)).sum (some (lay params qs)) := by
  have one (c) := Has.fold he h0 c (x := (0 : F)) (acc := none) rfl
  have flat (n fuel) (l : List (Summand F)) : (chunks n fuel l).flatten = l := by induction fuel generalizing l <;> unfold chunks <;> [simp; split <;> simp [*]]
  have all (cs : List (List (Summand F))) (x acc) (h : Has (volume (tops params)) (KL.flat (tops params) (params.map e)) x acc) : Has (volume (tops params)) (KL.flat (tops params) (params.map e)) (x + (cs.flatten.map (·.val e)).sum)
      ((cs.map fun c => Task.spawn (prio := .max) fun _ => c.foldl (Run.addPart params) none).foldl (fun a t => match t.get with | none => a | some d => plus a d) acc) := by
    induction cs generalizing x acc with
    | nil => simpa using h
    | cons c cs ih =>
      rw [List.flatten_cons, List.map_append, List.sum_append, ← add_assoc]
      refine ih _ _ ?_
      have := one c
      simp only [Task.spawn, zero_add] at this ⊢
      split <;> rename_i g <;> rw [g] at this; exacts [by rwa [show _ = (0 : F) from this, add_zero], h.plus this]
  unfold lay
  refine Has.full ?_ (flat_lt (in_map he params))
  split; exacts [by have := all (chunks (qs.length / 48 + 1) 48 qs) 0 none rfl; rwa [flat, zero_add] at this, by simpa only [zero_add] using one qs]
end

/-! ## Terms as parts -/
theorem Rep.node_val (he : Ok e) (r : Rep F) (as) : (r.node as).val e = r.val (as.map (Aff.val e)) := by
  have any : Node.val e ⟨.fn fun j => r.val (unflat (as.map Aff.most) j), flatAff (as.map Aff.most) as, num 0⟩ = r.val (as.map (Aff.val e)) := congrArg r.val (unflat_most he as)
  have last : (as.getLastD (num 0)).val e = (as.map (Aff.val e)).getLastD 0 := by simpa using (List.getLastD_map (f := Aff.val e) (l := as) (a := num 0)).symm
  unfold Rep.node; dsimp only
  split <;> (try split) <;> first | exact any | rfl | (have := inB_iff.2 (in_most he (inB_iff.1 ‹_›)); simp only [Node.val, Kind.at, Rep.val, flatAff_val, this, last, if_true]; try rfl)
theorem View.node_val (he : Ok e) (s : View F) : ∀ f : Factor, (s.node f).val e = f.1.val s.σ s.ρ (f.2.map (Aff.val e))
  | (.leaf _, _) => Rep.node_val he ..
  | (.power _, as) => by simp only [View.node, Node.val, Kind.at, power_eq, unflat_most he, Head.val]; cases as <;> simp [View.σ]
  | (.vec k, as) => by
    have := (as.getD 0 (num 0)).val_le he
    have g : (as.map (Aff.val e)).getD 0 0 = (as.getD 0 (num 0)).val e := by cases as <;> simp
    simp only [View.node, Node.val, Head.val, View.ρ, g]; split; swap; · rfl
    simp only [Kind.at, Array.getD, dif_pos (this.trans_lt ‹_›)]
  | (.pow _ _, _) => by simp [View.node, Node.val, Kind.at, power_eq]
  | (.bit _ _, as) => by cases as <;> simp [View.node, Node.val, Kind.at, Head.val, Nat.shiftRight_eq_div_pow]
  | (.tie _, as) => by rcases as with _ | ⟨_, _ | _⟩ <;> simp [View.node, Node.val, Kind.at, Head.val, Nat.shiftRight_eq_div_pow]
theorem prodN_sub (he : Ok e) (s) (ns : List (Node F)) : prodN (ns.map (Node.sub s)) e = prodN ns fun v => (s v).val e := by simp only [prodN, List.map_map, comp_def, sub_val he]
theorem arg_env {as : List Aff} {e'} (h : ∀ a ∈ as, ∀ v ∈ a.vars, e v = e' v) (i) : (as.getD i (num 0)).val e = (as.getD i (num 0)).val e' := Aff.congr _ fun v m => by
  rw [List.getD_eq_getElem?_getD] at m; cases g : as[i]? <;> rw [g] at m; exacts [(nomatch m), h _ (List.mem_of_getElem? g) v m]
theorem inst_val (he : Ok e) {params as n} (h : ∀ a ∈ as, ∀ v ∈ Aff.vars a, v.name < n) (q : Summand F) : (q.inst params as n).val e = q.val (envAt params (as.map (Aff.val e))) := by
  suffices ∀ bs : List Var, bs ⊆ q.1 → ∀ e e' : Env, Ok e → (∀ u ∉ bs, e' u = if u ∈ q.1 then e ⟨u.top, n + q.1.idxOf u⟩ else (as.getD (params.idxOf u) (num 0)).val e) →
      sumOver (bs.map fun v => ⟨v.top, n + q.1.idxOf v⟩) (prodN (q.inst params as n).2) e = sumOver bs (prodN q.2) e' from
    this _ (fun _ h => h) e _ he fun _ hu => by rw [if_neg hu]; exact List.getD_map as (num 0) (Aff.val e)
  intro bs; induction bs with
  | nil => exact fun _ e e' he g => (prodN_sub he ..).trans (congrArg _ (funext fun v => by rw [g v (by simp)]; split_ifs <;> simp))
  | cons w bs ih =>
    refine fun hb e e' he g => sum_congr rfl fun i hi => ih (fun w hw => hb (by simp [hw])) _ _ (he.update (Nat.le_of_lt_succ (mem_range.1 hi))) fun u hub => ?_
    by_cases huw : u = w
    · subst huw; simp [hb List.mem_cons_self]
    · rw [update_of_ne huw, g u (by simp [huw, hub])]
      split_ifs with hu
      · exact (update_of_ne (fun x => huw ((List.idxOf_inj hu).1 (by simpa using congrArg Var.name x))) ..).symm
      · exact arg_env (fun a m v m' => (update_of_ne (fun x => by have := h a m v m'; rw [x] at this; simp at this) ..).symm) _
theorem View.expand_val (s : View F) : ∀ (fs : List Factor) (n beside), (∀ v ∈ varsOf fs, v.name < n) →
    (∀ q ∈ s.expand fs n beside, ∀ v ∈ q.1, n ≤ v.name) ∧ ∀ e, Ok e → ((s.expand fs n beside).map (·.val e)).sum = prodF s.σ s.ρ fs e
  | [], _, _, _ => by simp [View.expand, Summand.val, prodN, prodF]
  | f :: fs, n, beside, h => by
    have h1 (a) (m : a ∈ f.2) (v) (m' : v ∈ a.vars) := h v (mem_varsOf.2 ⟨f, .head _, a, m, m'⟩)
    have h2 (v) (m : v ∈ varsOf fs) := h v (List.mem_append_right _ m)
    have plain : let l := (s.expand fs n beside).map fun q => ((q.1, (s.node f).sub var :: q.2) : Summand F)
        (∀ q ∈ l, ∀ v ∈ q.1, n ≤ v.name) ∧ ∀ e, Ok e → (l.map (Summand.val e)).sum = prodF s.σ s.ρ (f :: fs) e := by
      obtain ⟨i1, i2⟩ := s.expand_val fs n beside h2
      have m (e) (he : Ok e) : ((s.node f).sub var).val e = f.1.val s.σ s.ρ (f.2.map (Aff.val e)) := by simpa [sub_val he] using s.node_val he f
      refine ⟨List.forall_mem_map.2 i1, fun e he => ?_⟩
      rw [prodF_cons, ← i2 e he, ← List.sum_map_mul_left, List.map_map, ← m e he]
      exact congrArg _ (List.map_congr_left fun q k => take_out he q.1 (g := fun e => ((s.node f).sub var).val e) (f := prodN q.2) fun e' he' g => by
        rw [m e he, m e' he', List.map_congr_left fun a b => a.congr fun v c => g v fun d => (h1 a b v c).not_ge (i1 q k v d)])
    unfold View.expand; dsimp only
    split; swap; · exact plain
    split; swap; · exact plain
    split; swap; · exact plain
    rename_i id hf _ g hg c
    obtain ⟨i1, i2⟩ := s.expand_val fs (n + (g.parts.map (·.1.length)).foldr max 0) (beside * g.parts.length) fun v m => (h2 v m).trans_le (Nat.le_add_right ..)
    generalize s.expand fs (n + _) _ = rest at i1 i2
    have low (q : Summand F) (v) (m : v ∈ (q.inst g.params f.2 n).1) : n ≤ v.name := by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact Nat.le_add_right ..
    refine ⟨fun q m v k => ?_, fun e he => ?_⟩
    · obtain ⟨p, -, m⟩ := List.mem_flatMap.1 m
      obtain ⟨r, m', rfl⟩ := List.mem_map.1 m
      exact (List.mem_append.1 k).elim (low p v) fun k => (Nat.le_add_right ..).trans (i1 r m' v k)
    have hl := in_most he (inB_iff.1 c.1)
    obtain ⟨k1, k2, k3⟩ := envAt_ok g.nodup hl
    have t := (has_lay k1 k2 g.parts).2
    rw [prodF_cons, hf, Head.val_leaf, View.σ, hg, Rep.val, if_pos (inB_iff.2 hl), g.ok, Array.getD_eq_getD_getElem?, ← k3, t, Option.getD_some, ← List.sum_map_mul_right, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine congrArg _ (List.map_congr_left fun q m => ?_)
    rw [← inst_val he h1, comp, List.map_map, mul_comm, Summand.val, ← take_out he _ fun e' _ k => prodF_env _ fun v b => k v fun d => (h2 v b).not_ge (low q v d)]
    simp only [comp_def, Summand.val, sumOver_append, sumOver_list]
    refine sumOver_congr _ he fun e' he' _ => ?_
    rw [← i2 e' he', mul_comm, ← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun r k => (congrArg (sumOver r.1 · e') (funext fun _ => prodN_append ..)).trans (take_out he' _ fun e'' he'' p => ?_))
    refine (prodN_sub he'' ..).trans (.trans (congrArg _ (funext fun v => ?_)) (prodN_sub he' ..).symm)
    split_ifs with b
    · have := List.idxOf_lt_length_of_mem b; have := le_foldr_max (List.mem_map_of_mem (f := (·.1.length)) m)
      simpa using p _ fun d => by have := i1 r k _ d; simp only at *; omega
    · exact arg_env (fun a b v c => p v fun d => by have := i1 r k _ d; have := h1 a b v c; omega) _
theorem View.parts_val (he : Ok e) (s : View F) (params ts) : ((s.parts params ts).map (·.val e)).sum = sumT s.σ e ts s.ρ := by
  rw [View.parts, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  have c (ns : List (Node F)) : prodN (if t.coef = 1 then ns else ⟨.look #[IntCast.intCast t.coef], num 0, num 0⟩ :: ns) = fun e => t.coef * prodN ns e := funext fun e => by
    split_ifs with h; exacts [by simp [h], (prodN_cons ..).trans (by simp [Node.val, Kind.at])]
  simp only [comp_def, List.map_map, Summand.val, c, sumOver_mul, sumOver_append, List.sum_map_mul_left, sumOver_list]
  exact congrArg _ (sumOver_congr _ he fun e' he' _ => (s.expand_val t.fs _ _ fun v m => lt_above (List.mem_append_right _ m)).2 e' he')
theorem View.table_size (s : View F) (params ts) : (s.table params ts).size = volume (tops params) := (has_lay ok_zero (fun _ _ => rfl) _).1
/-- **The table holds the terms' value.** -/
theorem View.table_env (he : Ok e) {params} (h0 : ∀ v ∉ params, e v = 0) (s : View F) (ts) :
    (s.table params ts)[flat (tops params) (params.map e)]? = some (sumT s.σ e ts s.ρ) := s.parts_val he params ts ▸ (has_lay he h0 _).2
/-- **A defined leaf is that of its body.** -/
theorem View.define_val (s : View F) {params} (hn : params.Nodup) (ts) : (s.define params ts).val = bodyVal s.σ s.ρ params [] ts := funext fun l => by
  unfold View.define bodyVal clip
  split <;> refine if_ctx_congr inB_iff (fun hl => ?_) (fun _ => rfl) <;> obtain ⟨k1, k2, k3⟩ := envAt_ok hn hl <;> rw [Array.getD_eq_getD_getElem?]
  · have nil (qs : List (Summand F)) : ((qs.filter (!·.2.any Node.nil)).map (·.val (envAt params l))).sum = (qs.map (·.val (envAt params l))).sum := by
      induction qs with
      | nil => rfl
      | cons q qs ih => rw [List.filter_cons]; split; exacts [by simp [ih], by rw [ih, List.map_cons, List.sum_cons, nil_val (by simp_all), zero_add]]
    have t (qs : List (Summand F)) := (has_lay k1 k2 qs).2
    rw [k3] at t
    refine (congrArg (·.getD 0) (t _)).trans ?_
    simp only [Option.getD_some, nil, List.map_map, comp_def, steps_val k1, s.parts_val k1]; rfl
  · exact congrArg (·.getD 0) (k3 ▸ s.table_env k1 k2 ts)
/-- The table, entry by entry. -/
theorem View.table_list (s : View F) {params} (hn : params.Nodup) (ts) : (s.table params ts).toList = (box (tops params)).map fun l => sumT s.σ (envAt params l) ts s.ρ :=
  List.ext_getElem? fun j => by
    by_cases h : j < volume (tops params)
    · obtain ⟨a, b⟩ := flat_unflat h
      obtain ⟨k1, k2, k3⟩ := envAt_ok hn a
      rw [← b, List.getElem?_map, box_flat a, Array.getElem?_toList]; have := s.table_env k1 k2 ts; rwa [k3] at this
    · rw [List.getElem?_eq_none (by simpa [table_size] using h), List.getElem?_eq_none (by simpa [box_length] using h)]
theorem Store.eval_env (he : Ok e) {params} (h0 : ∀ v ∉ params, e v = 0) (s : Store F) (ts) :
    (s.eval params ts)[flat (tops params) (params.map e)]? = some (sumT s.σ e (ts.map (·.1)) s.ρ) := s.view.table_env he h0 _
end KL.Run
