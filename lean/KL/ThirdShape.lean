-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdShape.lean: weights in G on pairs of a binary root's words, read in E through their bits and summed under two folds. -/
import KL.ThirdMap
import KL.BinSum
namespace KL.Third
open HashCore Finset Function Late Run

/-- What a factor reads: the bit, the word, and the element as a product. -/
abbrev Bits := Aff × Aff × List (Node Y)
def prodY (ns : List (Node Y)) (e : Env) : Y := ns.foldr (fun n a => n.k.at (n.x.val e) (n.y.val e) * a) 1
theorem prodY_eq (ns e) : prodY ns e = prodN ns e := by induction ns <;> simp_all [prodY, prodN, Node.val]
def colY (v : Var) (ns : List (Node Y)) : Array Y := .ofFn (n := v.top + 1) fun i => prodY ns (only v i)
@[specialize] def across (k : Env → Array Ef → Array Ef) : List Var → Env → Array Ef → Array Ef
  | [], e, out => k e out
  | v :: vs, e, out => loop (fun n => across k vs (update e v n)) 0 out (v.top + 1)
/-- The variables: of pages, of runs, of the column in its run, of the pair in its column, of the weight's word and bit, of the pair's word, and of the folds. -/
structure Plan where
  (outs : List Var) (b j s w i : Var) (h r' r : Level) (x y : Aff) (f : Factor) (eta : List Factor)
def Plan.job (P : Plan) : Job := ⟨[P.h, P.r', P.r, (P.w, []), (P.i, [])], (.tie 0, [P.x, P.y]) :: P.f :: P.eta⟩
def Plan.start (P : Plan) : Aff := ⟨P.y.c, P.outs.map fun v => (P.y.weight v, v)⟩
def Plan.unit (P : Plan) : ℕ := if P.j.top ≠ 0 then (P.r.1.top + 1) * (P.r'.1.top + 1) else if P.s.top ≠ 0 then P.r.1.top + 1 else 2
/-- The factors on s, j, b and the pages. -/
def cut (P : Plan) (ns : List (Node Y)) : List (Node Y) × List (Node Y) × List (Node Y) × List (Node Y) :=
  let a := ns.partition (·.has P.s); let b := a.2.partition (·.has P.j); let c := b.2.partition (·.has P.b); (a.1, b.1, c.1, c.2)
def Plan.fine (P : Plan) (u : Var) (t : Term) (q : Bits) : Bool := let A := P.r.1.top + 1; let B := P.r'.1.top + 1; let c := cut P q.2.2
  fits [u] t (P.outs ++ [P.b, P.j, P.s]) P.job ∧ P.job.fine u ∧ like P.x 0 [(A * B, u), (A, P.r'.1), (1, P.r.1)] ∧
  like P.y P.y.c (P.start.ms ++ [(P.y.weight P.b, P.b), (A, P.j), (2, P.s), (1, P.h.1)]) ∧ like q.1 0 [(1, P.i)] ∧ like q.2.1 0 [(1, P.w)] ∧ P.i.top = 63 ∧ P.w.top = 1 ∧ P.h.1.top = 1 ∧
  (∀ v ∈ varsOf P.eta, v = P.w ∨ v = P.i) ∧ covers [P.s] c.1 ∧ covers [P.j] c.2.1 ∧ covers [P.b] c.2.2.1 ∧ covers P.outs c.2.2.2 ∧
  2 ∣ A ∧ 2 * (P.s.top + 1) ≤ A ∧ P.j.top < B ∧ P.unit ∣ P.y.c ∧ P.unit ∣ P.y.weight P.b ∧ ∀ v ∈ P.outs, P.unit ∣ P.y.weight v
@[noinline] def runs (t : @& Map) (A B : ℕ) (one two : Bool) (pairs m : @& Array Ef) (c : @& Array Y) (n w p : ℕ) (g : Y) (out : Array Ef) : Array Ef :=
  loop (fun i out => let p := p + w * i; let x := t.at (g * c.getD i 0); let x := if one then mul (val pairs (p % A)) x else x
    addAt out (p / (A * B)) (if two then mul (val m (p / A % B)) x else x)) 0 out n
def pairsOf (A : ℕ) (H m : Array Ef) : Array Ef := .ofFn (n := A) fun p => add (mul (val H 0) (val m p)) (mul (val H 1) (val m (p + 1)))
variable (S : Src)
def Plan.into (P : Plan) (ns : List (Node Y)) (out : Array Ef) : Array Ef :=
  let A := P.r.1.top + 1; let B := P.r'.1.top + 1; let c := cut P ns; let H := col S P.h; let m := col S P.r; let m' := col S P.r'
  let pairs := pairsOf A H m
  let t := stage (tabs (S.table [P.w, P.i] [⟨1, [], P.eta⟩])) (P.s.top + 1) (fun k => if P.s.top = 0 then 1 else val pairs (2 * k)) (colY P.s c.1)
  let t := stage t (P.j.top + 1) (fun k => if P.j.top = 0 then 1 else val m' k) (colY P.j c.2.1)
  let b := colY P.b c.2.2.1; let y := P.start
  across (fun e => runs t A B (P.s.top = 0) (P.j.top = 0) pairs m' b (P.b.top + 1) (P.y.weight P.b) (y.val e) (prodY c.2.2.2 e)) P.outs (fun _ => 0) out
/-- The untrusted choice. -/
def plan (u : Var) (t : Term) (f : Factor) (q : Bits) : Option Plan := (t.fs.find? fun g => g.1 = .tie 0 ∧ (u.top = 0 ∨ u ∈ varsOf [g])).map fun tie =>
  let x := tie.2.getD 0 (num 0); let y := tie.2.getD 1 (num 0); let n := Run.above (u :: t.bound ++ t.vars); let d (i : ℕ) : Var := ⟨0, n + i⟩
  let L := Aff.live x t.bound; let r := L.getLastD (d 0); let r' := L.dropLast.getLastD (d 1); let A := r.top + 1; let ys := Aff.live y t.bound
  let alone (v : Var) : Bool := covers [v] (q.2.2.filter (·.has v))
  let i := q.1.vars.headD (d 2); let w := q.2.1.vars.headD (d 3); let h := ys.getLastD (d 4)
  let fit (U : ℕ) (vs : List Var) : Bool := U ∣ y.c ∧ ∀ v ∈ ys, v ∈ vs ∨ U ∣ y.weight v
  let s := (ys.find? fun v => y.weight v = 2 ∧ alone v ∧ fit A [v, h]).getD (d 5)
  let j := (ys.find? fun v => y.weight v = A ∧ alone v ∧ v.top ≤ r'.top ∧ fit (A * (r'.top + 1)) [v, s, h]).getD (d 6)
  let b := (least (2 ^ 40 - ·.top) (ys.filter fun v => v ∉ [h, s, j] ∧ alone v)).getD (d 7)
  let fs := (t.fs.erase tie).erase f; let reads (vs : List Var) (g : Factor) : Bool := vs.any (· ∈ varsOf [g])
  ⟨t.bound.filter (· ∉ [b, j, s, w, i, h, r', r]), b, j, s, w, i, (h, fs.filter (!reads [w, i, r', r] ·)), (r', fs.filter (reads [r'])), (r, fs.filter (reads [r])), x, y, f, fs.filter (reads [w, i])⟩
def switched (sw : Factor → Option Bits) (u : Var) (t : Term) : Option (Array Ef → Array Ef) :=
  match t.fs.findSome? fun f => (sw f).map (f, ·) with
  | some (f, q) => match plan u t f q with
    | some P => if P.f = f ∧ P.fine u t q then some (P.into S q.2.2) else none
    | none => none
  | none => none

theorem loop_lt {f} {g : ℕ → Ef} {p} (n) : ∀ i out, (∀ j < i + n, ∀ out, val (f j out) p = val out p + g j) → val (loop f i out n) p = val out p + ∑ j ∈ range n, g (i + j) := by
  induction n with
  | zero => simp [loop]
  | succ n ih => intro i out h; rw [loop, ih _ _ fun j hj => h j (by omega), h i (by omega), sum_range_succ', add_assoc, add_comm (g i)]; simp [add_assoc, add_comm 1]
theorem across_val {k} {g : Env → Ef} {u p} (h : ∀ e, Ok e → ∀ out, val (k e out) p = val out p + g (update e u p)) : ∀ (vs : List Var) (e out), u ∉ vs → Ok e →
    val (across k vs e out) p = val out p + sumOver vs g (update e u p)
  | [], e, out, _, he => h e he out
  | v :: vs, e, out, hu, he => by
    rw [List.mem_cons, not_or] at hu
    rw [across, loop_lt (g := fun n => sumOver vs g (update (update e v n) u p)) _ _ _ fun n hn out => across_val h vs _ out hu.2 (he.update (by omega)), sumOver_cons]
    simp only [zero_add, update_comm hu.1]
theorem addAt_at (out q x p) : val (addAt out q x) p = val out p + if p = q then x else 0 := by
  rw [addAt_val, Pi.add_apply]; simp only [Pi.smul_apply, shift_apply, unit]; split_ifs <;> first | omega | simp
theorem runs_val (t A B one two pairs m c n w z g out p) : val (runs t A B one two pairs m c n w z g out) p = val out p + ∑ i ∈ range n, if p = (z + w * i) / (A * B) then
    (if two then val m ((z + w * i) / A % B) else 1) * ((if one then val pairs ((z + w * i) % A) else 1) * t.at (g * c.getD i 0)) else 0 := by
  rw [runs, loop_lt (g := fun i => if p = (z + w * i) / (A * B) then (if two then val m ((z + w * i) / A % B) else 1) * ((if one then val pairs ((z + w * i) % A) else 1) * t.at (g * c.getD i 0)) else 0)]
  · simp only [zero_add]
  · intro i _ out; simp only [addAt_at]; cases one <;> cases two <;> simp
theorem places {A B z a c h s j : ℕ} (pA : 0 < A) (pB : 0 < B) (a2 : 2 ∣ A) (as : 2 * (s + 1) ≤ A) (aj : j < B) (d : 2 ∣ z % A ∧ (s ≠ 0 → z % A = 0) ∧ (j ≠ 0 → z / A % B = 0)) (ha : a ≤ j) (hc : c ≤ s) (hh : h < 2) :
    (z + (A * a + (2 * c + h))) / (A * B) = z / (A * B) ∧ (z + (A * a + (2 * c + h))) / A % B = z / A % B + a ∧ (z + (A * a + (2 * c + h))) % A = z % A + 2 * c + h := by
  have := Nat.mod_lt z pA; have := Nat.mod_lt (z / A) pB
  have a1 := same_run (L := A) (x := z) (s := 2 * c + h) (by omega)
  have a2 := same_run (L := B) (x := z / A) (s := a) (by omega)
  rw [show z + (A * a + (2 * c + h)) = z + (2 * c + h) + A * a by ring, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ pA, Nat.add_mul_mod_self_left, a1.1, a1.2, a2.1, a2.2, add_assoc]; simp
theorem weigh {s j x y : ℕ} (f g : ℕ → Ef) (X : ℕ → ℕ → Ef) (hs : s ≠ 0 → x = 0) (hj : j ≠ 0 → y = 0) : (if j = 0 then g y else 1) * ((if s = 0 then f x else 1) *
    ∑ a ∈ range (j + 1), (if j = 0 then 1 else g a) * ∑ c ∈ range (s + 1), (if s = 0 then 1 else f (2 * c)) * X a c) = ∑ a ∈ range (j + 1), ∑ c ∈ range (s + 1), g (y + a) * f (x + 2 * c) * X a c := by
  by_cases c : s = 0 <;> by_cases c' : j = 0 <;> simp [c, c', hs, hj, mul_sum, mul_assoc, mul_left_comm]
theorem pairsOf_val {A n} (H m) (h : n < A) : val (pairsOf A H m) n = val H 0 * val m n + val H 1 * val m (n + 1) := by simp [Late.val, pairsOf, h]
theorem landing {A B u P : ℕ} (m m' : ℕ → Ef) (hA : 0 < A) (hB : 0 < B) (x : Ef) :
    ∑ r' ∈ range B, m' r' * ∑ r ∈ range A, m r * ((if A * B * u + (A * r' + r) = P then 1 else 0) * x) = if u = P / (A * B) then m' (P / A % B) * m (P % A) * x else 0 := by
  have key (r' r) (h' : r' < B) (h : r < A) : A * B * u + (A * r' + r) = P ↔ u = P / (A * B) ∧ r' = P / A % B ∧ r = P % A := by
    rw [← Nat.div_div_eq_div_mul, mul_assoc, ← add_assoc, ← mul_add]
    constructor
    · rintro rfl; rw [(div_add h).1, (div_add h).2, (div_add h').1, (div_add h').2]; simp
    · rintro ⟨rfl, rfl, rfl⟩; rw [Nat.div_add_mod, Nat.div_add_mod]
  rw [sum_congr rfl fun r' h' => congrArg _ (sum_congr rfl fun r h => by rw [if_congr (key r' r (mem_range.1 h') (mem_range.1 h)) rfl rfl])]
  split
  · rw [sum_eq_single (P / A % B) (by simp +contextual) (by simp [Nat.mod_lt _ hB]), sum_eq_single (P % A) (by simp +contextual) (by simp [Nat.mod_lt _ hA])]; simp [*, mul_assoc]
  · simp [*]
theorem lin_words (img a) : lin img a = ∑ w ∈ range 2, ∑ i ∈ range 64, if a.bit (64 * w + i) then img (64 * w + i) else 0 := by
  rw [← sum_range_mul fun n => if a.bit n then img n else 0, sum_range_succ, a.bit_ge le_rfl, lin_apply]; simp
theorem col_at (v : Var) {ns} (h : covers [v] ns) {e} (he : Ok e) : (colY v ns).getD (e v) 0 = prodN ns e := by
  have := he v
  simp only [colY, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, show e v < v.top + 1 by omega, dif_pos, Option.getD_some, prodY_eq]
  exact @covers_env Y _ _ loops _ _ h _ _ (by simp [only])
variable {S} {τ : Leaves Ef} {ρ : Coins Ef} (ok : S.Fine τ ρ)
include ok in
theorem Plan.add_val {P : Plan} {u t q} (fine : P.fine u t q)
    (hf : ∀ e, Ok e → q.1.val e < 64 → q.2.1.val e ≤ 1 → P.f.1.val τ ρ (P.f.2.map (Aff.val e)) = if (prodN q.2.2 e).g.bit (64 * q.2.1.val e + q.1.val e) then 1 else 0)
    (out) {p} (hp : p ≤ u.top) : val (P.into S q.2.2 out) p = val out p + t.val τ ρ (only u p) := by
  obtain ⟨fit, jf, hx, hy, hi, hw, ti, tw, th, hv, cs, cj, cb, co, a2, as, aj, u0, ub, uo⟩ := of_decide_eq_true fine
  obtain ⟨hn, hl⟩ := of_decide_eq_true jf
  have nd := (of_decide_eq_true fit).2.1
  simp only [Plan.job, Job.term, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append, List.not_mem_nil, not_or, or_false, forall_eq, or_imp, forall_and,
    List.singleton_append] at nd
  generalize hA : P.r.1.top + 1 = A at *
  generalize hB : P.r'.1.top + 1 = B at *
  have pA : 0 < A := by omega
  have pB : 0 < B := by omega
  set ψ := lin (val (S.table [P.w, P.i] [⟨1, [], P.eta⟩]))
  have split (e) : prodN q.2.2 e = prodN (cut P q.2.2).2.2.2 e * prodN (cut P q.2.2).2.2.1 e * prodN (cut P q.2.2).2.1 e * prodN (cut P q.2.2).1 e := by
    rw [@prodN_parts Y _ _ loops e (·.has P.s) q.2.2, @prodN_parts Y _ _ loops e (·.has P.j) (List.partition _ _).2, @prodN_parts Y _ _ loops e (·.has P.b) (List.partition _ (List.partition _ _).2).2]; simp only [cut]; ring
  have same (e e' : Env) (h : ∀ v ∈ P.outs ++ [P.b, P.j, P.s], e v = e' v) : prodN q.2.2 e = prodN q.2.2 e' ∧ P.start.val e = P.start.val e' := by
    simp only [List.forall_mem_append, List.forall_mem_cons] at h
    rw [split, split, @covers_env Y _ _ loops _ _ co e e' h.1, @covers_env Y _ _ loops _ _ cb e e' (by simp [h]), @covers_env Y _ _ loops _ _ cj e e' (by simp [h]), @covers_env Y _ _ loops _ _ cs e e' (by simp [h])]
    exact ⟨rfl, Aff.congr _ (by simpa [Plan.start, Aff.vars] using h.1)⟩
  have cell (e) (he : Ok e) : P.job.term.val τ ρ e = ∑ h ∈ range 2, val (col S P.h) h * let z := P.start.val e + (P.y.weight P.b * e P.b + (A * e P.j + (2 * e P.s + h)))
      if e u = z / (A * B) then val (col S P.r') (z / A % B) * val (col S P.r) (z % A) * ψ (prodN q.2.2 e).g else 0 := by
    have e1 (e) (he : Ok e) : prodF τ ρ P.job.last e = (if A * B * e u + (A * e P.r'.1 + e P.r.1) = P.start.val e + (P.y.weight P.b * e P.b + (A * e P.j + (2 * e P.s + e P.h.1))) then 1 else 0) *
        ((if (prodN q.2.2 e).g.bit (64 * e P.w + e P.i) then 1 else 0) * val (S.table [P.w, P.i] [⟨1, [], P.eta⟩]) (64 * e P.w + e P.i)) := by
      have := he P.i; have := he P.w
      have t := ok.table [P.w, P.i] [⟨1, [], P.eta⟩] (fun v => if v = P.w ∨ v = P.i then e v else 0) (fun v => by dsimp only; split <;> simp [he v]) (by simp +contextual)
      simp only [Plan.job, prodF_cons, List.map_cons, List.map_nil, Head.val_tie]
      rw [hf e he (by rw [like_val hi he]; simp; omega) (by rw [like_val hw he]; simp; omega), like_val hx he, like_val hy he, like_val hi he, like_val hw he,
        prodF_env (e' := fun v => if v = P.w ∨ v = P.i then e v else 0) _ fun v m => (if_pos (hv v m)).symm]
      simp [flat, ti, mul_comm (e P.w)] at t
      simp [t, Plan.start, Aff.val, add_assoc]
    rw [show P.job.term.val τ ρ e = Late.nest S P.job.lv _ e by simpa [Term.val, Job.term] using nest_eq ok e1 P.job.lv e he hn.of_cons hl]
    simp only [Plan.job, Late.nest, th, hA, hB, tw, ti]
    refine sum_congr rfl fun h _ => congrArg _ ?_
    rw [← landing _ _ pA pB]
    refine sum_congr rfl fun r' _ => congrArg _ (sum_congr rfl fun r _ => congrArg _ ?_)
    have k (w i) := same (update (update (update (update (update e P.h.1 h) P.r'.1 r') P.r.1 r) P.w w) P.i i) e (by
      simp only [List.forall_mem_append, List.forall_mem_cons]; exact ⟨fun v m => by simp [update_of_ne, nd, m], by simp [update_of_ne, nd]⟩)
    simp only [k]
    rw [lin_words, mul_sum]
    refine sum_congr rfl fun w m => ?_
    rw [col_nil ok _ (by rwa [tw]), one_mul, mul_sum]
    refine sum_congr rfl fun i m => ?_
    rw [col_nil ok _ (by rwa [ti]), one_mul]
    simp [update_of_ne, nd]
  rw [← fits_val fit (only_ok hp), sumOver_append]
  obtain ⟨F1, f1, g1⟩ := at_stage (at_tabs (S.table [P.w, P.i] [⟨1, [], P.eta⟩])) (P.s.top + 1) (fun k => if P.s.top = 0 then 1 else
    val (pairsOf A (col S P.h) (col S P.r)) (2 * k)) (colY P.s (cut P q.2.2).1)
  obtain ⟨F2, f2, g2⟩ := at_stage f1 (P.j.top + 1) (fun k => if P.j.top = 0 then 1 else val (col S P.r') k) (colY P.j (cut P q.2.2).2.1)
  simp only [Plan.into, hA, hB]
  refine across_val (fun e he out => ?_) _ _ _ (by simp [nd]) ok_zero
  rw [runs_val, sumOver_cons]
  refine congrArg _ (sum_congr rfl fun i mi => ?_)
  have d : P.unit ∣ P.start.val e + P.y.weight P.b * i := by
    refine Nat.dvd_add (Nat.dvd_add u0 (List.dvd_sum fun x m => ?_)) (ub.mul_right _)
    simp only [Plan.start, List.map_map, List.mem_map] at m
    obtain ⟨v, m, rfl⟩ := m; exact (uo v m).mul_right _
  have d1 : 2 ∣ (P.start.val e + P.y.weight P.b * i) % A ∧ (P.s.top ≠ 0 → (P.start.val e + P.y.weight P.b * i) % A = 0) ∧ (P.j.top ≠ 0 → (P.start.val e + P.y.weight P.b * i) / A % B = 0) := by
    generalize P.start.val e + _ = z at d
    rw [Plan.unit, hA, hB] at d
    split_ifs at d with c c'
    · obtain ⟨z, rfl⟩ := d; simp [mul_assoc, Nat.mul_div_cancel_left _ pA]
    · obtain ⟨z, rfl⟩ := d; simp [c]
    · exact ⟨(Nat.dvd_mod_iff a2).2 d, fun h => absurd h c', fun h => absurd h c⟩
  rw [f2, g2]
  simp only [g1]
  simp only [sumOver_cons, sumOver_nil, decide_eq_true_eq]
  have E (a c) (ha : a ∈ range (P.j.top + 1)) (hc : c ∈ range (P.s.top + 1)) : P.job.term.val τ ρ (update (update (update (update e u p) P.b i) P.j a) P.s c) =
      if p = (P.start.val e + P.y.weight P.b * i) / (A * B) then val (col S P.r') ((P.start.val e + P.y.weight P.b * i) / A % B + a) *
        val (pairsOf A (col S P.h) (col S P.r)) ((P.start.val e + P.y.weight P.b * i) % A + 2 * c) *
        ψ ((prodY (cut P q.2.2).2.2.2 e * (colY P.b (cut P q.2.2).2.2.1).getD i 0).g * ((colY P.j (cut P q.2.2).2.1).getD a 0).g * ((colY P.s (cut P q.2.2).1).getD c 0).g) else 0 := by
    rw [mem_range] at mi ha hc
    have o := (((he.update hp).update (v := P.b) (i := i) (by omega)).update (v := P.j) (i := a) (by omega)).update (v := P.s) (i := c) (by omega)
    have out (v) (m : v ∈ P.outs) : update (update (update (update e u p) P.b i) P.j a) P.s c v = e v := by
      simp [update_of_ne, nd, m, show v ≠ u from fun g => nd.1.1.1 (g ▸ m)]
    rw [cell _ o, split, ← col_at _ cb o, ← col_at _ cj o, ← col_at _ cs o, @covers_env Y _ _ loops _ _ co _ e out, Aff.congr P.start (e' := e) (by simpa [Plan.start, Aff.vars] using out), prodY_eq]
    have z (h) (hh : h < 2) := places (h := h) (a := a) (c := c) pA pB a2 as aj d1 (by omega) (by omega) hh
    simp only [update_of_ne, nd, sum_range_succ, add_assoc, update_self, not_false_eq_true, ne_eq, Y.g_mul] at z ⊢
    have z0 := z 0 (by omega); have z1 := z 1 (by omega)
    simp only [add_zero] at z0 ⊢
    simp only [z0, z1, sum_range_zero, pairsOf_val _ _ (z0.2.2 ▸ Nat.mod_lt _ pA), add_assoc]
    split <;> ring
  rw [sum_congr rfl fun a ha => sum_congr rfl fun c hc => E a c ha hc]
  split; swap; · simp
  exact weigh _ _ _ d1.2.1 d1.2.2
include ok in
theorem switched_val {sw : Factor → Option Bits} (hs : ∀ f q, sw f = some q → ∀ e, Ok e → q.1.val e < 64 → q.2.1.val e ≤ 1 →
    f.1.val τ ρ (f.2.map (Aff.val e)) = if (prodN q.2.2 e).g.bit (64 * q.2.1.val e + q.1.val e) then 1 else 0) {u t g} (h : switched S sw u t = some g) (out) (p) (hp : p ≤ u.top) :
    val (g out) p = val out p + t.val τ ρ (only u p) := by
  unfold switched at h
  split at h; swap; cases h
  split at h; swap; cases h
  split at h; swap; cases h
  rename_i f q e _ P _ c
  obtain ⟨f', -, e⟩ := List.exists_of_findSome?_eq_some e
  obtain ⟨q', e, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  cases h
  exact P.add_val ok c.2 (c.1 ▸ hs _ _ e) out hp
end KL.Third
