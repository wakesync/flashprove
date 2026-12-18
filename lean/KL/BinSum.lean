-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinSum.lean: a sum over E, card by card: an untrusted choice sorts each term into a shape. -/
import KL.BinShape
namespace KL.Late
open HashCore Finset Function

def fix (ks : List Var) (f : Env) (v : Var) : Aff := if v ∈ ks then num (f v) else var v
def Job.put (ks : List Var) (f : Env) (J : Job) : Job := ⟨J.lv.map fun l => (l.1, subAll (fix ks f) l.2), subAll (fix ks f) J.last⟩
def unroll (s : Src) (u : Var) (C : Cache s) : List Var → Job → Array Ef → Array Ef
  | [], J, out => J.add s u C out
  | v :: js, J, out => loop (fun n => unroll s u C js (J.put [v] fun _ => n)) 0 out (v.top + 1)
/-- The term is the job summed over js. -/
def fits (params : List Var) (t : Term) (js : List Var) (J : Job) : Bool := t.coef % 2 = 1 ∧ (params ++ (js ++ J.term.bound)).Nodup ∧
  ((js ++ J.term.bound).filter (·.top ≠ 0)).isPerm (t.bound.filter (·.top ≠ 0)) ∧ J.term.fs.isPerm t.fs

/-! ## The choice -/

def Aff.live (a : Aff) (bound : List Var) : List Var := ((a.norm.ms.filter (·.2 ∈ bound)).mergeSort (·.1 ≥ ·.1)).map (·.2)
/-- Deals the factors to the variables: home takes those of no variable, away those of outer variables alone. -/
def deal (bound vs : List Var) (home away : Var) (fs last : List Factor) : List Var × Job :=
  let owner (f : Factor) := let own := (varsOf [f]).filter (·.top ≠ 0); (own.find? (· ∈ vs)).getD (if own.isEmpty then home else away)
  (bound.filter (· ∉ vs), ⟨vs.map fun v => (v, fs.filter (owner · = v)), last⟩)
/-- The value of an opening under coins for the bits of the place. -/
def valuing (s : Src) (u : Var) (t : Term) : Option (List Var × Job) := t.fs.findSome? fun f => match f with
  | (.leaf id, [x, y]) => let fs := (t.fs.erase f).mergeSort fun a b => match a.1, b.1 with | .bit _ i, .bit _ j => i ≤ j | .bit .., _ => false | _, _ => true
    let d (i : ℕ) : Var := ⟨0, u.name + 1 + i⟩
    ((Aff.live x t.bound).find? fun i => fs.any fun g => g.1 matches .bit .. ∧ g.2 = [var i]).bind fun i => let r := ((Aff.live x t.bound).erase i).headD (d 0); let v := (Aff.live y t.bound).headD (d 1)
      if id % 8 = 4 then some (deal t.bound [v, r, i] r r fs [f]) else if id % 8 = 7 then
        fs.findSome? fun M => (s.pick M).map fun p => deal t.bound [(Aff.live p.2.1 t.bound).getLastD (d 2), v, r, i] r r (fs.erase M) [f, M] else none
  | _ => none
def choose (s : Src) (params : List Var) (u : Var) (t : Term) : Option (List Var × Job) := if s.scalar then (valuing s u t).filter fun q => q.1 = [] ∧ q.2.fine u else if t.fs.any s.odd then some ([], ⟨t.bound.map (·, []), t.fs⟩) else
  ((t.fs.find? (u ∈ varsOf [·])).orElse fun _ => t.fs.find? (·.1 = .tie 0)).bind fun f =>
  let fs := t.fs.erase f; let n := Run.above (params ++ t.bound ++ t.vars); let d (i : ℕ) : Var := ⟨0, n + i⟩
  let hot (vs : List Var) := fs.findSome? fun M => (s.pick M).bind fun p => ((Aff.live p.2.2 vs).head?).map fun v => (M, v, (Aff.live p.2.1 t.bound).getLastD (d 4))
  Option.filter (fun q => 4096 < volume (tops (params ++ t.bound)) ∧ volume (tops q.1) ≤ 512 ∧ volume (tops params.dropLast) ≤ 64 ∧ (q.2.put (params.dropLast ++ q.1) fun _ => 0).fine u) <| match f with
  | (.tie 0, [x, y]) => if extTop = 1 then none else
    let L := Aff.live x t.bound; let A := Aff.live y t.bound; let r := L.getLastD (d 0); let r' := L.dropLast.getLastD (d 1)
    some <| (hot A).elim (let j := A.getLastD (d 2); let A := A.dropLast; let a := A.dropLast.getLastD (d 3)
        if L.length ≤ 1 ∧ A.all (·.top ≤ 2) then deal t.bound [j, r] r r fs [f] else deal t.bound [a, A.getLastD (d 4), j, r', r] j a fs [f])
      fun (M, v, q) => let j := (A.erase v).getLastD (d 2); deal t.bound [q, v, j, r', r] j q (fs.erase M) [f, M]
  | (.leaf id, x :: xs) => let r := (Aff.live x t.bound).getLastD (d 0)
    if id % 8 = 4 then some (deal t.bound [r] r r fs [f]) else if id % 8 = 7 then
      (hot (xs.flatMap (Aff.live · t.bound))).map fun (M, v, q) => deal t.bound [q, v, r] r r (fs.erase M) [f, M] else none
  | _ => none

def sorted (s : Src) (params : List Var) (u : Var) (t : Term) : Option (List Var × Job) := (choose s params u t).filter fun q => fits params t q.1 q.2
/-- Each card's table over u, and that of all other terms. -/
structure Laid where
  (n : ℕ) (cards : Array (Array Ef)) (rest : Array Ef)
def Laid.get (x : @& Laid) (i : ℕ) : Ef := let a := val (x.cards.getD (i / x.n) #[]) (i % x.n); if x.rest.isEmpty then a else add a (val x.rest i)
theorem Laid.get_eq (x : Laid) (i) : x.get i = val (x.cards.getD (i / x.n) #[]) (i % x.n) + val x.rest i := by unfold get; split <;> simp_all
def lay (s : Src) (ks : List Var) (u : Var) (ts : List Term) : Laid :=
  let all := ts.map fun t => (t, sorted s (ks ++ [u]) u t)
  let jobs := (all.filterMap (·.2)).map fun q => (q, cache s (q.2.put (ks ++ q.1) fun _ => 0))
  let others := (all.filter (·.2.isNone)).map (·.1)
  ⟨u.top + 1, .map Task.get <| .ofFn (n := if jobs.isEmpty then 0 else volume (tops ks)) fun k => .spawn (prio := .max) fun _ =>
      jobs.foldl (fun out q => unroll s u q.2 q.1.1 (q.1.2.put ks (envAt ks (Run.unflat (tops ks) k))) out) #[],
    if others.isEmpty then #[] else s.table (ks ++ [u]) others⟩

variable {s : Src} {τ : Leaves Ef} {ρ : Coins Ef} (ok : s.Fine τ ρ)
def given (ks : List Var) (f e : Env) : Env := fun v => if v ∈ ks then f v else e v
theorem sumOver_given {ks f} (g : Env → Ef) : ∀ (bs : List Var) (e), (∀ v ∈ bs, v ∉ ks) → sumOver bs (fun e => g (given ks f e)) e = sumOver bs g (given ks f e)
  | [], _, _ => rfl
  | b :: bs, e, h => sum_congr rfl fun i _ => by
    rw [sumOver_given g bs _ fun v hv => h v (by simp [hv])]
    congr 1; funext v
    by_cases q : v = b
    · simp [given, q, h b (by simp)]
    · simp [given, q]
@[simp] theorem put_bound (J : Job) (ks f) : (J.put ks f).term.bound = J.term.bound := by simp [Job.put, Job.term]
theorem put_val (J : Job) {ks} (f e) (h : ∀ v ∈ J.term.bound, v ∉ ks) : (J.put ks f).term.val τ ρ e = J.term.val τ ρ (given ks f e) := by
  have : (J.put ks f).term.fs = subAll (fix ks f) J.term.fs := by simp [Job.put, Job.term, subAll, List.flatMap_map, List.map_flatMap]
  rw [Term.val, Term.val, put_bound, this, ← sumOver_given _ _ _ h]
  refine congrArg (_ * sumOver _ · e) (funext fun e => ?_)
  rw [prodF_sub]; congr 1; funext v; simp only [fix, given]; split <;> simp
theorem loop_at {f} {g : ℕ → Ef} {p} (h : ∀ i out, val (f i out) p = val out p + g i) (n) : ∀ i out, val (loop f i out n) p = val out p + ∑ j ∈ range n, g (i + j) := by
  induction n with
  | zero => simp [loop]
  | succ n ih => intro i out; rw [loop, ih, h, sum_range_succ', add_assoc, add_comm (g i)]; simp [add_assoc, add_comm 1]
include ok in
theorem unroll_val (u C) {i} (hi : i ≤ u.top) : ∀ (js : List Var) (J : Job) (out), (js ++ J.term.bound).Nodup →
    val (unroll s u C js J out) i = val out i + sumOver js (J.term.val τ ρ ·) (only u i)
  | [], J, out, _ => J.add_val ok u C out hi
  | v :: js, J, out, h => by
    rw [List.cons_append, List.nodup_cons, List.mem_append, not_or] at h
    rw [unroll, loop_at fun n out => unroll_val u C hi js (J.put [v] fun _ => n) out (by simpa using h.2), sumOver_cons]
    refine congrArg _ (sum_congr rfl fun n _ => ?_)
    simp only [put_val J (ks := [v]) _ _ fun w hw m => h.1.2 (List.mem_singleton.1 m ▸ hw)]
    rw [sumOver_given (ks := [v]) (J.term.val τ ρ ·) _ _ fun w hw m => h.1.1 (List.mem_singleton.1 m ▸ hw)]
    congr 1; funext w; simp [given, update_apply]
theorem sumOver_live (g : Env → Ef) : ∀ (bs : List Var) (e), Ok e → sumOver (bs.filter (·.top ≠ 0)) g e = sumOver bs g e
  | [], _, _ => rfl
  | b :: bs, e, he => by
    by_cases h : b.top = 0
    · have : update e b 0 = e := update_eq_self_iff.2 (by have := he b; omega)
      rw [List.filter_cons_of_neg (by simpa), sumOver_live g bs e he, sumOver_cons, h, zero_add, sum_range_one, this]
    · rw [List.filter_cons_of_pos (by simpa)]
      exact sum_congr rfl fun i hi => sumOver_live g bs _ (he.update (Nat.le_of_lt_succ (mem_range.1 hi)))
theorem fits_val {params t js J e} (h : fits params t js J) (he : Ok e) : sumOver js (J.term.val τ ρ ·) e = t.val τ ρ e := by
  obtain ⟨h1, -, h2, h3⟩ := of_decide_eq_true h
  have : (t.coef : Ef) = 1 := by rw [← Int.emod_add_mul_ediv t.coef 2, h1]; simp [Ef.two_eq_zero]
  rw [Term.val, this, one_mul, ← sumOver_live _ t.bound _ he, ← sumOver_perm _ (List.isPerm_iff.1 h2), sumOver_live _ _ _ he, sumOver_append,
    ← show prodF τ ρ J.term.fs = prodF τ ρ t.fs from funext fun e => prodF_perm (List.isPerm_iff.1 h3)]
  simp [Term.val, Job.term]
theorem flat_last : ∀ {l shape : List ℕ} (i n), In l shape → flat (shape ++ [n]) (l ++ [i]) = (n + 1) * flat shape l + i
  | [], [], _, _, _ => by simp [flat]
  | _ :: l, _ :: shape, i, n, .cons _ h => by simp [flat, flat_last i n h, volume]; ring
include ok in
theorem lay_get {ks u e} (he : Ok e) (h0 : ∀ v ∉ ks ++ [u], e v = 0) (ts) :
    (lay s ks u ts).get (flat (tops (ks ++ [u])) ((ks ++ [u]).map e)) = sumT τ e ts ρ := by
  have i1 := Run.in_map he ks
  have hu := he u
  have e1 : given ks (envAt ks (ks.map e)) (only u (e u)) = e := funext fun v => by
    by_cases a : v ∈ ks
    · simp [given, a, envAt_map]
    · by_cases b : v = u <;> simp [given, only, a, b, h0 v]
      exact fun c => absurd (b ▸ c) a
  have e2 (l : List Term) : val (if l.isEmpty then #[] else s.table (ks ++ [u]) l) (flat (tops (ks ++ [u])) ((ks ++ [u]).map e)) = sumT τ e l ρ := by
    cases l; exacts [rfl, ok.table _ _ _ he h0]
  have e3 (l : List Term) (out) : val ((((l.map fun t => (t, sorted s (ks ++ [u]) u t)).filterMap (·.2)).map fun q => (q, cache s (q.2.put (ks ++ q.1) fun _ => 0))).foldl
      (fun out q => unroll s u q.2 q.1.1 (q.1.2.put ks (envAt ks (ks.map e))) out) out) (e u) + sumT τ e (((l.map fun t => (t, sorted s (ks ++ [u]) u t)).filter (·.2.isNone)).map (·.1)) ρ =
      val out (e u) + sumT τ e l ρ := by
    induction l generalizing out with
    | nil => rfl
    | cons t l ih =>
      rcases h : sorted s (ks ++ [u]) u t with _ | q
      · simp only [List.map_cons, h, List.filterMap_cons, List.filter_cons, Option.isNone_none, if_true, sumT_cons]
        linear_combination ih out
      · have f := (Option.filter_eq_some_iff.1 h).2
        have n := (of_decide_eq_true f).2.1
        have d (v) (hv : v ∈ q.1 ++ q.2.term.bound) (m : v ∈ ks) : False := List.disjoint_of_nodup_append n (List.mem_append_left _ m) hv
        simp only [List.map_cons, h, List.filterMap_cons, List.filter_cons, Option.isNone_some, List.foldl_cons, sumT_cons, Bool.false_eq_true, if_false]
        rw [ih, unroll_val ok u _ hu _ _ _ (by simpa using n.of_append_right)]
        simp only [put_val q.2 _ _ fun v hv => d v (List.mem_append_right _ hv)]
        rw [sumOver_given (q.2.term.val τ ρ ·) _ _ fun v hv => d v (List.mem_append_left _ hv), e1, fits_val f he, add_assoc]
  have e4 := e3 ts #[]
  simp only [Laid.get_eq, lay, e2]
  rw [show tops (ks ++ [u]) = tops ks ++ [u.top] from List.map_append, List.map_append, List.map_singleton, flat_last _ _ i1, Nat.mul_add_div u.top.succ_pos, Nat.div_eq_of_lt (by omega),
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), add_zero]
  generalize List.map _ (List.filterMap _ _) = jobs at e4 ⊢
  cases jobs
  · simpa using e4
  · simpa [flat_lt i1, Task.spawn, Run.unflat_flat i1] using e4
include ok in
theorem lay_scalar (n ts) : (lay { s with scalar := true } [] ⟨0, n⟩ ts).get 0 = sumT τ (fun _ => 0) ts ρ :=
  lay_get (s := { s with scalar := true }) (ks := []) (e := fun _ => 0) ⟨ok.table, ok.pick, ok.four, ok.seven, ok.more⟩ ok_zero (fun _ _ => rfl) ts
end KL.Late
