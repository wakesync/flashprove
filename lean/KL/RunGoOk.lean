-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RunGoOk.lean: steps keep a summand's value. -/
import KL.RunGo
import KL.RunLoops
import KL.Algebra
set_option linter.unusedSectionVars false
namespace KL.Run
open Finset Function
variable {F : Type} [CommRing F] [Loops F] [Loops.Ok F] {e : Env}

def Node.val (e : Env) (n : Node F) : F := n.k.at (n.x.val e) (n.y.val e)
def prodN (ns : List (Node F)) (e : Env) : F := (ns.map (Node.val e)).prod
theorem prodN_cons (n : Node F) (ns) : prodN (n :: ns) e = n.val e * prodN ns e := List.prod_cons
theorem prodN_env (ns : List (Node F)) {e' : Env} (h : ∀ n ∈ ns, ∀ v ∈ n.vars, e v = e' v) : prodN ns e = prodN ns e' :=
  congrArg List.prod (List.map_congr_left fun n hn => by
    rw [Node.val, n.x.congr fun v hv => h n hn v (List.mem_append_left _ hv), n.y.congr fun v hv => h n hn v (List.mem_append_right _ hv)]; rfl)
def off (vs : List Var) (e : Env) (a : Aff) : ℕ := a.val fun u => if u ∈ vs then 0 else e u
def cur (vs : List Var) (e : Env) (n : Node F) : Cur F := ⟨n.k, off vs e n.x, off vs e n.y, strides n.x n.y vs⟩
theorem off_cons (v : Var) (vs) (i) (a : Aff) : off (v :: vs) e a + (if v ∈ vs then 0 else a.weight v) * i = off vs (update e v i) a := by
  obtain ⟨c, ms⟩ := a
  simp only [off, Aff.val, Aff.weight, add_assoc, add_right_inj]
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← ih]
    by_cases h : m.2 = v <;> by_cases h' : v ∈ vs <;> simp [h, h'] <;> ring
theorem cur_at (v : Var) (vs) (i) (n : Node F) : (cur (v :: vs) e n).at i = cur vs (update e v i) n := by
  simp only [cur, Cur.at, Cur.dx, Cur.dy, strides, List.headD_cons, List.tail_cons, ← off_cons]
  split <;> rfl
theorem nest_cur (ns : List (Node F)) : ∀ (vs : List Var) (e : Env), nest (tops vs) (ns.map (cur vs e)) = sumOver vs (prodN ns) e
  | [], e => by simp [nest, tops, sumOver, prodN, comp_def, Cur.get, cur, off]; rfl
  | v :: vs, e => by
    simp only [tops, List.map_cons, nest, sumOver, List.map_map, comp_def, cur_at]
    exact sum_congr rfl fun i _ => nest_cur ns vs _
theorem fold_cur (ns : List (Node F)) (vs) (e : Env) : ∀ (us : List Var) (e₀ : Env), (us.map e).foldl (fun cs i => cs.map (Cur.at i)) (ns.map (cur (us ++ vs) e₀)) =
    ns.map (cur vs fun u => if u ∈ us then e u else e₀ u)
  | [], _ => by simp
  | u :: us, e₀ => by
    simp only [List.map_cons, List.foldl_cons, List.cons_append, List.map_map, comp_def, cur_at, fold_cur ns vs e us]
    congr 2; funext w; by_cases h : w = u <;> simp [h]
theorem in_map (he : Ok e) : ∀ us : List Var, In (us.map e) (tops us)
  | [] => .nil
  | u :: us => .cons (he u) (in_map he us)
theorem curs_eq (vs) (ns : List (Node F)) : curs vs ns = ns.map (cur vs fun _ => 0) := by simp [curs, cur, off, Aff.val]
theorem table_size (us vs) (ns : List (Node F)) (tasks) : (table us vs ns tasks).size = volume (tops us) := by
  rw [← Array.length_toList, table, team_eq, ite_self, fill_eq]; simp [box_length]
theorem table_get (he : Ok e) (us vs) (ns : List (Node F)) (tasks) :
    (table us vs ns tasks)[flat (tops us) (us.map e)]? = some (sumOver vs (prodN ns) fun u => if u ∈ us then e u else 0) := by
  rw [← Array.getElem?_toList, table, team_eq, ite_self, fill_eq, curs_eq]
  simp [box_flat (in_map he us), fold_cur, nest_cur]
@[simp] theorem tied_val (a b : Aff) : (tied a b : Node F).val e = if a.val e = b.val e then 1 else 0 := rfl
theorem scatter_get (vs out) (ns : List (Node F)) (acc) (j : ℕ) :
    (scatter vs out ns acc)[j]? = acc[j]?.map (· + sumOver vs (fun e => (if out.val e = j then 1 else 0) * prodN ns e) fun _ => 0) := by
  have : ((strides out (num 0) vs).map (·.1)).map (·, 0) = strides out (num j) vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [strides, List.map_cons, ih]; split <;> rfl
  rw [scatter, strew_eq, one_mul, lands, this, show (⟨.tie 0, out.c, j, strides out (num j) vs⟩ : Cur F) :: curs vs ns = curs vs (tied out (num j) :: ns) from rfl, curs_eq, nest_cur]
  rfl
theorem ins_sum (m) : ∀ l, ((ins m l).map fun m => m.1 * e m.2).sum = m.1 * e m.2 + (l.map fun m => m.1 * e m.2).sum
  | [] => rfl
  | n :: l => by rw [ins]; split <;> simp_all [ins_sum m l] <;> ring
theorem norm_val (he : Ok e) (a : Aff) : a.norm.val e = a.val e := by
  simp only [Aff.norm, Aff.val, add_right_inj]
  induction a.ms with
  | nil => rfl
  | cons m l ih =>
    rw [List.foldr_cons]; split
    · have := he m.2; rcases ‹_ ∨ _› with h | h <;> simp_all
    · simp [ins_sum, ih]
theorem has_iff {n : Node F} {v} : n.has v ↔ v ∈ n.vars := by simp [Node.has, Node.vars, Aff.vars]
theorem val_env (n : Node F) {e'} (h : ∀ v ∈ n.vars, e v = e' v) : n.val e = n.val e' := by simpa [prodN] using prodN_env [n] (by simpa using h)
theorem val_free {n : Node F} {v} (h : ¬ n.has v) (i) : n.val (update e v i) = n.val e := val_env n fun u hu => update_of_ne (by rintro rfl; exact h (has_iff.2 hu)) ..
theorem sub_val (he : Ok e) (s) (n : Node F) : (n.sub s).val e = n.val fun v => (s v).val e := by simp only [Node.sub, Node.val, norm_val he, Aff.val_sub]
theorem prodN_put (he : Ok e) (v a) (ns : List (Node F)) : prodN (ns.map (Node.put v a)) e = prodN ns (update e v (a.val e)) := by
  simp only [prodN, List.map_map]; congr 2; funext n
  simp only [comp, Node.put]; split
  · rw [sub_val he]; congr 1; funext u; by_cases h : u = v <;> simp [h]
  · exact (val_free ‹_› _).symm
theorem prodN_fresh {ns : List (Node F)} {w} (h : ∀ n ∈ ns, !n.has w) (v i j) : prodN ns (update (update e w i) v j) = prodN ns (update e v j) :=
  prodN_env _ fun n hn u hu => by
    have : u ≠ w := by rintro rfl; simpa [has_iff.2 hu] using h n hn
    by_cases g : u = v <;> simp [g, this]
theorem prodN_append (ns ms : List (Node F)) : prodN (ns ++ ms) e = prodN ns e * prodN ms e := by simp [prodN]
theorem prodN_parts (p) (ns : List (Node F)) : prodN ns e = prodN (ns.partition p).1 e * prodN (ns.partition p).2 e := by
  rw [← prodN_append, List.partition_eq_filter_filter]; exact ((List.filter_append_perm p ns).map _).prod_eq.symm
theorem val_upd (a : Aff) (v i) : a.val (update e v i) = a.val (update e v 0) + a.weight v * i := by
  have h (i) := off_cons (e := e) v [] i a
  simp only [off, List.not_mem_nil, if_false] at h
  rw [← h i, ← h 0]; rfl
theorem val_only {a : Aff} {v} (h : a.vars ⊆ [v]) (i) : a.val (update e v i) = a.c + a.weight v * i := by
  rw [val_upd, a.congr (e' := fun _ => 0) fun u hu => by rw [List.mem_singleton.1 (h hu), update_self]]; simp [Aff.val]
theorem ofTens_val (t : Tens F) (x ns) : prodN (ofTens t x ns) e = t.at (x.val e) * prodN ns e := by
  cases t; exacts [(one_mul _).symm, prodN_cons .., prodN_cons ..]
theorem asTens_val {v} {l : List (Node F)} {q} (h : asTens v l = some q) : prodN l e = q.1.at (q.2 + e v) := by
  unfold asTens at h
  split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
  · subst h; rfl
  all_goals obtain ⟨rfl, rfl⟩ := h; simp [prodN, Node.val, Kind.at, Tens.at, Aff.val]
theorem pushAll_nat (f : ℕ → ℕ) {n i : ℕ} (h : i < n) : (pushAll f n 0 #[]).getD i 0 = f i := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, pushAll_eq]; simp [h]
theorem gather_val (he : Ok e) {places x v} : ∀ {ns l : List (Node F)}, ns.mapM (Node.gather places x v) = some l → prodN l e = prodN ns (update e v (places.getD (x.val e) 0))
  | [], _, h => by cases h; rfl
  | n :: ns, l, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨m, hm, l, hl, rfl⟩ := h
    rw [prodN_cons, prodN_cons, gather_val he hl]
    congr 1
    have hx := Nat.lt_succ_of_le (x.val_le he)
    simp only [Node.gather] at hm
    split at hm
    · cases hm; exact (val_free (by simpa using ‹(!n.has v) = true›) _).symm
    split at hm <;> rename_i h2
    · cases hm
      simp only [covers, List.mem_singleton, forall_eq, decide_eq_true_eq, Node.vars, List.mem_append] at h2
      rw [Node.val, Node.val, val_only fun u hu => by simp [h2 u (.inl hu)], val_only fun u hu => by simp [h2 u (.inr hu)]]
      exact pushAll_get _ hx
    · split at hm <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at hm
      · obtain ⟨h, rfl⟩ := hm; simp only [Node.val, ‹n.k = _›, Kind.at, pushAll_get _ hx, val_only h.2, n.x.val_update h.1]
      · obtain ⟨h, rfl⟩ := hm; simp only [Node.val, ‹n.k = _›, Kind.at, pushAll_nat _ hx, val_only h.2, n.y.val_update h.1]
      · subst hm; simp only [Node.val, ‹n.k = _›, Kind.at, viaAt, norm_val he, Aff.val_sub]
        rw [val_upd]; congr 3; funext u; by_cases g : u = v <;> simp [g]

theorem pulls_perm {α : Type} : ∀ {js : List ℕ} {l : List α} {q}, pulls js l = some q → l.Perm (q.1 ++ q.2)
  | [], _, _, h => by cases h; rfl
  | j :: js, l, q, h => by
    simp only [pulls, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, r, hr, rfl⟩ := h
    exact (pull_perm hp).trans ((pulls_perm hr).cons _)
theorem prodN_pulls {js} {ns : List (Node F)} {q} (h : pulls js ns = some q) : prodN ns = fun e => prodN q.2 e * prodN q.1 e := funext fun e => by
  rw [prodN, ((pulls_perm h).map _).prod_eq, mul_comm]; simp [prodN]
theorem eqCoins_val {low x} : ∀ {ns : List (Node F)} {cs}, eqCoins low x ns = some cs → bitsVal cs (x.val e / 2 ^ low) = prodN ns e
  | [], _, h => by cases h; rfl
  | ⟨k, x', y⟩ :: ns, cs, h => by
    cases k <;> simp only [eqCoins, Option.bind_eq_some_iff, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨cs, h, ⟨rfl, rfl⟩, rfl⟩ := h
    rw [prodN_cons, ← eqCoins_val h, bitsVal, Nat.div_div_eq_div_mul, ← pow_add, ← Nat.shiftRight_eq_div_pow]; rfl
theorem prodN_pull {j} {ns : List (Node F)} {q} (h : pull j ns = some q) : prodN ns e = q.1.val e * prodN q.2 e := ((pull_perm h).map _).prod_eq.trans List.prod_cons
theorem tieAt_val {j} {ns : List (Node F)} {q} (h : tieAt j ns = some q) (e) : prodN ns e = (if q.1.val e = q.2.1.val e then 1 else 0) * prodN q.2.2 e := by
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> cases h
  rw [prodN_pull hr, Node.val, ‹r.1.k = _›]; rfl
theorem within_last (he : Ok e) {bound vs b} {rest : List (Node F)} (h : without bound vs rest = some b) {ws} {f g : Env → F}
    (hn : (∀ n ∈ rest, ∀ v ∈ n.vars, v ∉ vs) → ∀ e, Ok e → sumOver ws f e = sumOver vs g e) : sumOver (b ++ ws) f e = sumOver bound g e := by
  simp only [without, Option.ite_none_right_eq_some, Option.some.injEq, List.isPerm_iff] at h
  obtain ⟨⟨h1, h2⟩, rfl⟩ := h
  rw [sumOver_perm _ h1, sumOver_append, sumOver_append]
  exact sumOver_congr _ he fun e he _ => hn (fun n hn v hv h => by simpa [has_iff.2 hv] using h2 n hn v h) e he
theorem replace (he : Ok e) {bound vs b} {rest : List (Node F)} (h : without bound vs rest = some b) (n : Node F) (f : Env → F)
    (hn : ∀ e, Ok e → n.val e = sumOver vs f e) : sumOver b (prodN (n :: rest)) e = sumOver bound (fun e => prodN rest e * f e) e :=
  b.append_nil ▸ within_last he h fun h2 e he => by
    rw [sumOver_mul_left _ _ _ _ fun e' h => prodN_env _ fun n hn v hv => h v (h2 n hn v hv), sumOver_nil, prodN_cons, hn e he, mul_comm]
theorem covers_env {vs} {ns : List (Node F)} (h : covers vs ns) (e e' : Env) (h' : ∀ u ∈ vs, e u = e' u) : prodN ns e = prodN ns e' :=
  prodN_env _ fun n hn v hv => h' v (of_decide_eq_true h n hn v hv)
/-- The sum of what lands at the number of an index. -/
theorem landing (he : Ok e) {us vs : List Var} (hn : us.Nodup) (h : ∀ u ∈ us, u ∉ vs) (f : Env → F) :
    sumOver (us ++ vs) (fun e' => (if (radix us).val e' = (radix us).val e then 1 else 0) * f e') e = sumOver vs f e := by
  have out (e') := sumOver_mul_left vs (fun e' => if (radix us).val e' = (radix us).val e then (1 : F) else 0) f e' fun e'' g => by
    rw [(radix us).congr fun v hv => g v (h v (by simpa using hv))]
  rw [sumOver_append, sumOver_single hn he fun e' he' _ ⟨v, hv, g⟩ => by rw [out, if_neg fun c => g (radix_inj he' he c v hv), zero_mul], out]; simp
end KL.Run
