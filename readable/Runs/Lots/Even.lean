-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Reach
import KL.LotsOk
/- KL/Even with its guide and Bridge.lower, on lists and numbers that the kernel evaluates. -/
set_option linter.unusedSectionVars false
namespace KL.Ev
open Finset Function _root_.KL.Even
/-- Tests of equality without casts. -/
scoped instance (priority := high) : DecidableEq Aff := fun a b => decidable_of_iff (a.c = b.c ∧ a.ms.map (fun m => (m.1, m.2.top, m.2.name)) = b.ms.map fun m => (m.1, m.2.top, m.2.name))
  ⟨fun h => congrArg₂ Aff.mk h.1 (List.map_injective_iff.2 (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simpa using h) h.2), fun h => h ▸ ⟨rfl, rfl⟩⟩
scoped instance (priority := high) : DecidableEq Term := fun a b => decidable_of_iff (a.coef = b.coef ∧ a.bound = b.bound ∧ a.fs = b.fs) (by cases a; cases b; simp)
section
variable {F : Type} [CommRing F] {σ : Leaves F} {ρ : Coins F} {e : Env}
def mix (a b : ℕ) : ℕ := Nat.mod (Nat.mul (Nat.add a 1350851717672992089) (Nat.add (Nat.add (Nat.mul a 3) b) 558545864083284007)) 2305843009213693951
def hashV (v : Var) : ℕ := mix v.top v.name
def hashA (a : Aff) : ℕ := a.ms.foldl (fun h m => mix (mix h m.1) (hashV m.2)) a.c
def hashH : Head → ℕ | .leaf i => i + 2 | _ => 1
def hashF (f : Factor) : ℕ := f.2.foldl (fun h a => mix h (hashA a)) (hashH f.1)
def tidyF (f : Factor) : Factor := match f with
  | (.tie n, [a, b]) => let a := tidyA a; let b := tidyA b; if hashA a ≤ hashA b then (.tie n, [a, b]) else (.tie n, [b, a])
  | f => (f.1, f.2.map tidyA)
theorem tidyF_val (f : Factor) : (tidyF f).1.val σ ρ ((tidyF f).2.map (Aff.val e)) = f.1.val σ ρ (f.2.map (Aff.val e)) := by
  unfold tidyF; split
  · dsimp only; split_ifs <;> simp [Head.val, tidyA_val, eq_comm]
  · simp [comp_def, tidyA_val]
def sorted {α : Type} (key : α → ℕ) : List α → List α
  | [a] => [a]
  | [a, b] => if key a ≤ key b then [a, b] else [b, a]
  | l => ((l.map fun a => (key a, a)).insertionSort fun a b => a.1 ≤ b.1).map (·.2)
theorem sorted_perm {α : Type} (key : α → ℕ) (l : List α) : (sorted key l).Perm l := by
  unfold sorted; split
  · rfl
  · split_ifs; exacts [.rfl, .swap ..]
  · simpa [comp_def] using (List.perm_insertionSort (fun a b => a.1 ≤ b.1) (l.map fun a => (key a, a))).map (·.2)
theorem prodF_tidy (fs : List Factor) : prodF σ ρ (fs.map tidyF) = prodF σ ρ fs := funext fun e => by simp [prodF, comp_def, tidyF_val]
def tidy (t : Term) : Term := ⟨t.coef, sorted hashV t.bound, sorted hashF (t.fs.map tidyF)⟩
theorem tidy_val (t : Term) : (tidy t).val σ ρ e = t.val σ ρ e := by
  simp only [tidy, Term.val, sumOver_perm _ (sorted_perm _ _), ← prodF_tidy t.fs]
  congr 2; exact funext fun e => prodF_perm (sorted_perm _ _)

/-! ## Like terms add up -/
def hashT (t : Term) : ℕ := t.fs.foldl (fun h f => mix h (hashF f)) (t.bound.foldl (fun h v => mix h (hashV v)) 3)
def emit (p : ℕ) (t : Term) (acc : List Term) : List Term :=
  let c := if t.coef.natAbs < 2 ^ 62 then t.coef else t.coef.bmod p; if c = 0 then acc else ⟨c, t.bound, t.fs⟩ :: acc
def gather (p : ℕ) (t : Term) (acc : List Term) : List Term → List Term
  | [] => emit p t acc
  | u :: us => if u.fs = t.fs ∧ u.bound = t.bound then gather p ⟨t.coef + u.coef, t.bound, t.fs⟩ acc us else gather p u (emit p t acc) us
def collect (p : ℕ) (ts : List Term) : List Term := gather p ⟨0, [], []⟩ [] (sorted hashT ts)
theorem collect_val {p : ℕ} {σ : Leaves (ZMod p)} {ρ} (ts : List Term) : sumT σ e (collect p ts) ρ = sumT σ e ts ρ := by
  have a (t acc) : sumT σ e (emit p t acc) ρ = t.val σ ρ e + sumT σ e acc ρ := by
    have : (((if t.coef.natAbs < 2 ^ 62 then t.coef else t.coef.bmod p : ℤ)) : ZMod p) = t.coef := by
      split_ifs; rfl; exact (ZMod.intCast_eq_intCast_iff' ..).2 Int.bmod_emod
    unfold emit; dsimp only; generalize (if t.coef.natAbs < 2 ^ 62 then t.coef else t.coef.bmod p) = c at *
    split_ifs with h
    · simp [Term.val, ← this, h]
    · simp [Term.val, this]
  have b (us : List Term) : ∀ t acc, sumT σ e (gather p t acc us) ρ = t.val σ ρ e + sumT σ e acc ρ + sumT σ e us ρ := by
    induction us with
    | nil => simp [gather, a]
    | cons u us ih => intro t acc; unfold gather; split_ifs with h <;> simp [Term.val, *] <;> ring
  simp [collect, b, sumT_perm (sorted_perm _ _)]

end
section
variable {p : ℕ} {σ : Leaves (ZMod p)} {e : Env} {i : ℕ}
/-- Something is said of an index and a sum of terms, at the places where cond is a given number. -/
structure Eqn where
  cond : Option Aff
  head : List Aff
  terms : List Term
deriving DecidableEq, Repr
def At (i : ℕ) (cond : Option Aff) (e : Env) : Prop := Ok e ∧ ∀ a ∈ cond, a.val e = i
def Eqn.Holds (σ : Leaves (ZMod p)) (i : ℕ) (P : List ℕ → ZMod p → Prop) (q : Eqn) : Prop := ∀ e, At i q.cond e → P (q.head.map (Aff.val e)) (sumT σ e q.terms 0)
/-- By leaf, its values at the heads. -/
def Defs := List (ℕ × Eqn)
def Defs.getD (D : Defs) (id : ℕ) (_ : List Eqn) : List Eqn := (List.filter (Nat.beq ·.1 id) D).map (·.2)
def Defs.Hold (σ : Leaves (ZMod p)) (i : ℕ) (D : Defs) : Prop := ∀ id, ∀ d ∈ D.getD id [], d.Holds σ i (σ id · = ·)
theorem Defs.hold {D : List (ℕ × Eqn)} (h : ∀ q ∈ D, q.2.Holds σ i (σ q.1 · = ·)) : Defs.Hold σ i D := fun _ _ m => by
  obtain ⟨q, u, rfl⟩ := List.mem_map.1 m; obtain ⟨m, k⟩ := List.mem_filter.1 u; exact Nat.eq_of_beq_eq_true k ▸ h q m

abbrev Cuts := List (Var × List Var)
def Cuts.run (cs : Cuts) (v : Var) : List Var := (cs.lookup v).getD [v]
inductive Act
  | factor (j : ℕ) (r : Rw) | axis (v : Var) (r : Rw) | solve (j : ℕ) (v : Var) (a : Aff) (keep : Bool)
  | cut (cs : Cuts) | uncut (t : Term) (cs : Cuts) | unfold (j k : ℕ) (ps : List (Var × Aff)) (n : ℕ) | once (j k : ℕ) (ps : List (Var × Aff))
/-- The factor that the leaf absorbs. -/
def Eqn.absorbs (d : Eqn) (id : ℕ) : Option Factor := match d.terms with | [⟨1, [], [f, g]⟩] => if f = (.leaf id, d.head) then some g else none | _ => none
def Eqn.square (d : Eqn) (id : ℕ) : Bool := (d.absorbs id).isSome
def beside (ps : List (Var × Aff)) (g : Factor) (fs : List Factor) : Option Factor := fs.find? fun f => f.1 = g.1 ∧ f.2.map tidyA = g.2.map fun a => tidyA (a.sub (subBy ps))
def Act.apply (D : Defs) (cond : Option Aff) (t : Term) : Act → Option (List Term)
  | .factor j r => (pull j t.fs).bind fun q => r.apply ⟨t.coef, t.bound, q.1 :: q.2⟩
  | .axis v r => if v ∈ t.bound then r.apply ⟨t.coef, t.bound.erase v ++ [v], t.fs⟩ else none
  | .solve j v a keep => (pull j t.fs).bind fun q => let fs := subAll (update var v a) q.2
      if q.1 = (.tie 0, [var v, a]) ∨ q.1 = (.tie 0, [a, var v]) then if keep then some [⟨t.coef, t.bound, q.1 :: fs⟩] else
        if v ∈ t.bound ∧ v ∉ a.vars ∧ a.most ≤ v.top then some [⟨t.coef, t.bound.erase v, fs⟩] else none else none
  | .cut cs => (re var cs.run t).map ([·])
  | .uncut t' cs => (re var cs.run t').bind fun u => if tidy u = tidy t then some [t'] else none
  | .unfold j k ps n => (pull j t.fs).bind fun q => match q.1.1 with
    | .leaf id => (D.getD id [])[k]?.bind fun d => let s := subBy ps; let rest : Term := ⟨t.coef, t.bound, q.2⟩
        if (∀ x ∈ ps, x.2.most ≤ x.1.top) ∧ d.head.map (fun a => tidyA (a.sub s)) = q.1.2.map tidyA ∧
          ∀ g ∈ d.cond, ∃ c ∈ cond, tidyA (g.sub s) = tidyA c ∧ ∀ v ∈ t.bound, v ∉ c.vars
        then (d.terms.mapM (re s fun v => [moved n v])).bind fun bs => if ∀ b ∈ bs, ∀ v ∈ b.bound, v ∉ rest.vars then some (bs.map rest.inside) else none else none
    | _ => none
  | .once j k ps => (pull j t.fs).bind fun q => match q.1.1 with
    | .leaf id => (D.getD id [])[k]?.bind fun d => ((d.absorbs id).bind (beside ps · q.2)).bind fun g =>
        if (∀ x ∈ ps, x.2.most ≤ x.1.top) ∧ d.head.map (fun a => tidyA (a.sub (subBy ps))) = q.1.2.map tidyA ∧
          ∀ g ∈ d.cond, ∃ c ∈ cond, tidyA (g.sub (subBy ps)) = tidyA c ∧ ∀ v ∈ t.bound, v ∉ c.vars then some [⟨t.coef, t.bound, q.1 :: q.2.erase g⟩] else none
    | _ => none
theorem val_perm {F} [CommRing F] {σ : Leaves F} {ρ c bs bs' fs fs'} (h : List.Perm bs bs') (h' : List.Perm fs fs') : Term.val σ ρ e ⟨c, bs, fs⟩ = Term.val σ ρ e ⟨c, bs', fs'⟩ := by
  simp only [Term.val, sumOver_perm _ h]; congr 2; exact funext fun _ => prodF_perm h'
theorem tidy_eq {a b : Aff} (h : tidyA a = tidyA b) (e) : a.val e = b.val e := by rw [← tidyA_val, h, tidyA_val]
theorem Act.sound {D : Defs} (hD : D.Hold σ i) {cond t ts} {x : Act} (h : x.apply D cond t = some ts) (he : At i cond e) : sumT σ e ts 0 = t.val σ 0 e := by
  have last {v} (h : v ∈ t.bound) : t.bound.Perm (t.bound.erase v ++ [v]) := (List.perm_cons_erase h).trans (List.perm_append_singleton ..).symm
  cases x <;> simp only [apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Option.map_eq_some_iff] at h
  case factor => obtain ⟨q, hq, h⟩ := h; rw [Rw.sound h he.1]; exact val_perm .rfl (pull_perm hq).symm
  case axis => rw [Rw.sound h.2 he.1]; exact val_perm (last h.1).symm .rfl
  case cut => obtain ⟨u, hu, rfl⟩ := h; simpa using re_var hu
  case uncut => obtain ⟨u, hu, h, rfl⟩ := h; rw [← tidy_val t, ← h, tidy_val, re_var hu]; simp
  case solve j v a keep =>
    obtain ⟨q, hq, h1, h⟩ := h
    have tie (x : Env) : q.1.1.val σ 0 (q.1.2.map (Aff.val x)) = if x v = a.val x then 1 else 0 := by rcases h1 with h | h <;> simp [h, Head.val, eq_comm]
    rw [show t.val σ 0 e = Term.val σ 0 e ⟨t.coef, t.bound, q.1 :: q.2⟩ from val_perm .rfl (pull_perm hq)]
    split_ifs at h with _ c <;> cases h
    · refine Term.val_fs (σ := σ) (ρ := 0) ⟨t.coef, t.bound, q.1 :: q.2⟩ he.1 fun x _ => ?_
      simp only [prodF_cons, tie, prodF_sub, val_update_var]
      split_ifs with c
      · simp [← c]
      · simp
    · rw [val_perm (last c.1) .rfl]
      simp only [sumT_cons, sumT_nil, add_zero, Term.val, sumOver_append]
      refine congrArg _ (sumOver_congr _ he.1 fun x hx _ => ?_)
      simp [sumOver, tie, prodF_sub, val_update_var, a.val_update c.2.1, Nat.lt_succ_of_le ((a.val_le hx).trans c.2.2)]
  case unfold j k ps n =>
    obtain ⟨q, hq, h⟩ := h
    split at h
    swap; · cases h
    rename_i id hid
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨d, hd, ⟨h1, h2, h3⟩, bs, hb, h4, rfl⟩ := h
    rw [sumT_inside _ _ fun b m v a c => h4 b m v c a, show t.val σ 0 e = Term.val σ 0 e ⟨t.coef, t.bound, q.1 :: q.2⟩ from val_perm .rfl (pull_perm hq)]
    refine congrArg _ (sumOver_congr _ he.1 fun x hx hx' => ?_)
    rw [sumT_mapM (fun _ _ h => re_val h x) hb, prodF_cons, mul_comm, hid, ← hD id d (List.mem_of_getElem? hd) _ ⟨subBy_ok h1 hx, fun g hg => ?_⟩]
    · have := congrArg (List.map (Aff.val x)) h2
      simp only [List.map_map, comp_def, tidyA_val, Aff.val_sub] at this
      exact congrArg (σ id · * _) this
    · obtain ⟨c, hc, a, b⟩ := h3 g hg
      rw [← Aff.val_sub, tidy_eq a, ← he.2 c hc]
      exact c.congr fun v hv => hx' v fun m => b v m hv
  case once j k ps =>
    obtain ⟨q, hq, h⟩ := h
    split at h
    swap; · cases h
    rename_i id hid
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨d, hd, g, ⟨f, h1, hg⟩, ⟨h2, h3, h0⟩, rfl⟩ := h
    obtain ⟨h4, h5⟩ := of_decide_eq_true (List.find?_some hg :)
    unfold Eqn.absorbs at h1; split at h1; swap; · cases h1
    rename_i h6
    obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h1
    rw [show t.val σ 0 e = Term.val σ 0 e ⟨t.coef, t.bound, q.1 :: q.2⟩ from val_perm .rfl (pull_perm hq)]
    rw [sumT_cons, sumT_nil, add_zero]
    refine congrArg (_ * ·) (sumOver_congr _ he.1 fun x hx hx' => ?_)
    have a := congrArg (List.map (Aff.val x)) h3; have b := congrArg (List.map (Aff.val x)) h5
    have c := hD id d (List.mem_of_getElem? hd) _ ⟨subBy_ok h2 hx, fun g hg => by
      obtain ⟨c, hc, a, b⟩ := h0 g hg
      rw [← Aff.val_sub, tidy_eq a, ← he.2 c hc]; exact c.congr fun v hv => hx' v fun m => b v m hv⟩
    simp only [List.map_map, comp_def, tidyA_val, Aff.val_sub] at a b
    simp only [h6, sumT_cons, sumT_nil, Term.val, sumOver, prodF_cons, prodF_nil, Int.cast_one, one_mul, mul_one, add_zero, a] at c
    rw [prodF_cons, prodF_cons, prodF_perm (List.perm_cons_erase (List.mem_of_find?_eq_some hg)), prodF_cons, h4, hid, b, ← mul_assoc]
    exact congrArg (· * _) c

/-- Free axes take values. -/
def Eqn.sub (s : Var → Aff) (q : Eqn) : Option Eqn :=
  (q.terms.mapM (re s ([·]))).map fun ts => ⟨q.cond.map fun a => tidyA (a.sub s), q.head.map fun a => tidyA (a.sub s), ts.map tidy⟩
variable {P : List ℕ → ZMod p → Prop} {q q' : Eqn}
theorem sumT_tidy (ts : List Term) : sumT σ e (ts.map tidy) 0 = sumT σ e ts 0 := sumT_map _ _ fun t _ => tidy_val t
theorem Eqn.sub_at {s} (h : q.sub s = some q') (e) : ((∀ a ∈ q'.cond, a.val e = i) ↔ ∀ a ∈ q.cond, a.val (fun v => (s v).val e) = i) ∧
    q'.head.map (Aff.val e) = q.head.map (Aff.val fun v => (s v).val e) ∧ sumT σ e q'.terms 0 = sumT σ (fun v => (s v).val e) q.terms 0 := by
  obtain ⟨ts, a, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨by cases q.cond <;> simp [tidyA_val, Aff.val_sub], by simp [tidyA_val, Aff.val_sub], by rw [sumT_tidy, sumT_mapM (fun _ _ h => re_val h e) a]⟩
def Eqn.inst (ps : List (Var × Aff)) (q : Eqn) : Option Eqn := if ∀ x ∈ ps, x.2.most ≤ x.1.top then q.sub (subBy ps) else none
theorem Eqn.Holds.inst {ps} (h : q.Holds σ i P) (c : q.inst ps = some q') : q'.Holds σ i P := fun e he => by
  obtain ⟨a, b⟩ := Option.ite_none_right_eq_some.1 c
  obtain ⟨x, y, z⟩ := Eqn.sub_at (σ := σ) (i := i) b e
  rw [y, z]; exact h _ ⟨subBy_ok a he.1, x.1 he.2⟩
def Cuts.ok (cs : Cuts) : Prop := (cs.flatMap (·.2)).Nodup ∧ ∀ c ∈ cs, volume (tops c.2) = c.1.top + 1
instance (cs : Cuts) : Decidable cs.ok := by unfold Cuts.ok; infer_instance
theorem Cuts.le {cs : Cuts} (h : cs.ok) (he : Ok e) : Ok fun v => (radix (cs.run v)).val e := fun v => by
  unfold Cuts.run; dsimp only; cases c : cs.lookup v with
  | none => simpa using he v
  | some l => have := radix_lt he l; have := h.2 (v, l) (by obtain ⟨a, b, rfl, -⟩ := List.lookup_eq_some_iff.1 c; simp); simp at *; omega
theorem Cuts.onto : ∀ {cs : Cuts}, cs.ok → Ok e → ∃ e', Ok e' ∧ ∀ v l, cs.lookup v = some l → (radix l).val e' = e v
  | [], _, he => ⟨e, he, by simp⟩
  | (u, r) :: cs, h, he => by
    obtain ⟨a, b, c⟩ := List.nodup_append.1 h.1
    obtain ⟨x, hx, d⟩ := onto (cs := cs) ⟨b, fun c m => h.2 c (by simp [m])⟩ he
    obtain ⟨y, hy, f, g⟩ := exists_radix a (e u) (by rw [h.2 (u, r) (by simp)]; exact Nat.lt_succ_of_le (he u)) x hx
    refine ⟨y, hy, fun v l m => ?_⟩
    rw [List.lookup_cons] at m; split at m
    · cases m; simp_all
    · rw [← d v l m]; refine Aff.congr _ fun w hw => g w fun k => c w k w (List.mem_flatMap.2 ⟨(v, l), ?_, vars_radix l ▸ hw⟩) rfl
      obtain ⟨a, b, rfl, -⟩ := List.lookup_eq_some_iff.1 m; simp
/-- Every free axis becomes a run of new ones. -/
def Eqn.cut (cs : Cuts) (q : Eqn) : Option Eqn := let has (bound : List Var) (a : Aff) : Bool := a.ms.all fun m => (cs.lookup m.2).isSome || m.2 ∈ bound
  let ps := cs.map fun c => (c.1, radix c.2)
  if cs.ok ∧ q.cond.all (has []) ∧ q.head.all (has []) ∧ q.terms.all fun t => t.fs.all fun f => f.2.all (has t.bound) then q.sub (subBy ps) else none
theorem Eqn.cut_iff {cs} (c : q.cut cs = some q') : q'.Holds σ i P ↔ q.Holds σ i P := by
  obtain ⟨⟨a, h1, h2, h3⟩, b⟩ := Option.ite_none_right_eq_some.1 c
  have s (e v) : (subBy (cs.map fun c => (c.1, radix c.2)) v).val e = (radix (cs.run v)).val e := by
    clear * -; unfold subBy Cuts.run; induction cs with
    | nil => simp
    | cons c cs ih => rw [List.map_cons, List.lookup_cons, List.lookup_cons]; split <;> simp_all
  refine ⟨fun h e he => ?_, fun h e he => ?_⟩
  · obtain ⟨e', ok, k⟩ := Cuts.onto a he.1
    obtain ⟨x, y, z⟩ := Eqn.sub_at (σ := σ) (i := i) b e'
    have k (v) (hv : (cs.lookup v).isSome) : (subBy (cs.map fun c => (c.1, radix c.2)) v).val e' = e v := by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hv; rw [s, Cuts.run, hl]; exact k v l hl
    have k' (a : Aff) (ha : a.ms.all fun m => (cs.lookup m.2).isSome || m.2 ∈ ([] : List Var)) := a.congr fun v hv => k v (by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hv; simpa using List.all_eq_true.1 ha m hm)
    have := h e' ⟨ok, x.2 fun a ha => (k' a (by rw [Option.mem_def.1 ha] at h1; exact h1)).trans (he.2 a ha)⟩
    rwa [y, z, List.map_congr_left fun a ha => k' a (List.all_eq_true.1 h2 a ha), sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun t ht v hv => k v ?_] at this
    obtain ⟨hv, nb⟩ := Term.mem_free.1 hv
    obtain ⟨f, hf, a, ha, hv⟩ := mem_varsOf.1 hv
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hv
    simp only [List.all_eq_true] at h3
    simpa [nb] using h3 t ht f hf a ha m hm
  · obtain ⟨x, y, z⟩ := Eqn.sub_at (σ := σ) (i := i) b e
    rw [y, z]; exact h _ ⟨by simpa only [s] using Cuts.le a he.1, x.1 he.2⟩

/-! Values are worked out before they are passed on. -/
section
variable {α β : Type}
def firmN (n : ℕ) (k : ℕ → β) : β := match n with | 0 => k 0 | m + 1 => k m.succ
def firmL (f : α → (α → β) → β) : List α → (List α → β) → β | [], k => k [] | x :: l, k => f x fun x => firmL f l fun l => k (x :: l)
def firmV (v : Var) (k : Var → β) : β := firmN v.top fun t => firmN v.name fun n => k ⟨t, n⟩
def firmA (a : Aff) (k : Aff → β) : β := firmN a.c fun c => firmL (fun m k => firmN m.1 fun w => firmV m.2 fun v => k (w, v)) a.ms fun ms => k ⟨c, ms⟩
def firmF (f : Factor) (k : Factor → β) : β := firmL firmA f.2 fun l => match f.1 with | .leaf i => firmN i fun i => k (.leaf i, l) | .tie i => firmN i fun i => k (.tie i, l) | h => k (h, l)
def firm (t : Term) (k : Term → β) : β := firmL firmV t.bound fun b => firmL firmF t.fs fun fs => match t.coef with | .ofNat n => firmN n fun n => k ⟨.ofNat n, b, fs⟩ | .negSucc n => firmN n fun n => k ⟨.negSucc n, b, fs⟩
theorem firmN_eq (n) (k : ℕ → β) : firmN n k = k n := by cases n <;> rfl
theorem firmL_eq {f : α → (α → β) → β} (h : ∀ x k, f x k = k x) : ∀ l k, firmL f l k = k l | [], _ => rfl | _ :: l, _ => by rw [firmL, h, firmL_eq h l]
theorem firmV_eq (v) (k : Var → β) : firmV v k = k v := by simp only [firmV, firmN_eq]
theorem firm_eq (t) (k : Term → β) : firm t k = k t := by
  have a x (k : Aff → β) : firmA x k = k x := by rw [firmA, firmN_eq, firmL_eq fun _ _ => by simp only [firmN_eq, firmV_eq]]
  have f x (k : Factor → β) : firmF x k = k x := by obtain ⟨h, _⟩ := x; rw [firmF, firmL_eq a]; cases h <;> simp only [firmN_eq]
  obtain ⟨c, _, _⟩ := t; rw [firm, firmL_eq firmV_eq, firmL_eq f]; cases c <;> simp only [firmN_eq]
def firmC (cs : Cuts) (k : Cuts → β) : β := firmL (fun c k => firmV c.1 fun v => firmL firmV c.2 fun l => k (v, l)) cs k
theorem firmC_eq (cs) (k : Cuts → β) : firmC cs k = k cs := firmL_eq (fun _ _ => by rw [firmV_eq, firmL_eq firmV_eq]) ..
end
/-- The untrusted choices. -/
structure Guide where
  act : Defs → Option Aff → Term → Option Act
  names : Term → Cuts
  split : Defs → Eqn → Cuts
variable (G : Guide) (m : ℕ) (D : Defs)
def grow (cond : Option Aff) : ℕ → List Term → Term → List Term
  | 0, acc, t => t :: acc
  | n + 1, acc, t => firm t fun t => match (G.act D cond t).bind (·.apply D cond t) with
    | none => t :: acc
    | some ts => ts.foldl (grow cond n) acc
def Eqn.expand : ℕ → Eqn → Eqn
  | 0, q => q
  | n + 1, q => let a : Eqn := ⟨q.cond, q.head, q.terms.foldl (grow G D q.cond 400) []⟩; firmC (G.split D a) fun cs =>
      if cs = [] then a else match a.cut cs with | none => a | some b => expand n b
def Eqn.settle (q : Eqn) : Eqn := ⟨q.cond, q.head, firmL firm (q.terms.map fun t => firmC (G.names t) fun cs => firm (if t.bound = [] then t else (re var cs.run t).getD t) tidy) (collect m)⟩
def Eqn.opened (q : Eqn) : Eqn := (q.expand G D 9).settle G m
variable {G D}
theorem grow_val (hD : D.Hold σ i) {cond} (he : At i cond e) (n) : ∀ ts acc, sumT σ e (List.foldl (grow G D cond n) acc ts) 0 = sumT σ e ts 0 + sumT σ e acc 0 := by
  induction n with
  | zero => intro ts; induction ts <;> simp_all [grow, add_assoc, add_left_comm]
  | succ n ih =>
    intro ts; induction ts with
    | nil => simp
    | cons t ts ih' =>
      intro acc; rw [List.foldl_cons, ih', grow, firm_eq]; split
      · simp [add_assoc, add_left_comm]
      · rename_i us h; obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.1 h; rw [ih, Act.sound hD hx he]; simp [add_assoc, add_left_comm]
theorem holds_terms {ts} (h : ∀ e, At i q.cond e → sumT σ e ts 0 = sumT σ e q.terms 0) : Eqn.Holds σ i P ⟨q.cond, q.head, ts⟩ ↔ q.Holds σ i P :=
  forall₂_congr fun e he => by rw [h e he]
theorem Eqn.expand_iff (hD : D.Hold σ i) (n) : ∀ q : Eqn, (q.expand G D n).Holds σ i P ↔ q.Holds σ i P := by
  induction n with
  | zero => exact fun _ => .rfl
  | succ n ih =>
    intro q
    have a := holds_terms (P := P) (q := q) fun e he => (grow_val (G := G) hD he 400 q.terms []).trans (add_zero _)
    unfold expand; dsimp only; rw [firmC_eq]; split_ifs; exact a
    split; exact a
    rename_i b h; rw [ih, cut_iff h, a]
theorem Eqn.settle_iff : (q.settle G p).Holds σ i P ↔ q.Holds σ i P := holds_terms fun e _ => by
  rw [firmL_eq firm_eq, collect_val]; refine sumT_map _ _ fun t _ => ?_
  rw [firmC_eq, firm_eq, tidy_val]; split_ifs; rfl
  cases h : re var (G.names t).run t; rfl; exact re_var h
theorem Eqn.opened_iff (hD : D.Hold σ i) : (q.opened G p D).Holds σ i P ↔ q.Holds σ i P := settle_iff.trans (expand_iff hD _ _)
end
abbrev Ask := Var × ℕ
inductive Fit | yes (ps : List (Var × Aff)) | cut (l : List Ask) | no
/-- The axis u of weight m reaches over the limit, and can be cut there. -/
def across (limit : ℕ) (m : ℕ × Var) : Option Ask := let s := m.2.top + 1
  if 0 < m.1 ∧ m.1 < limit ∧ limit < m.1 * s ∧ limit % m.1 = 0 ∧ s % (limit / m.1) = 0 then some (m.2, limit / m.1) else none
def fitGo : List (ℕ × Var) → ℕ → List (ℕ × Var) → List (Var × Aff) → List Ask → Bool → List (Var × Aff) × List Ask × Bool
  | [], c, ms, ps, as, ok => (ps, as, ok && c == 0 && ms.all (·.2.top == 0))
  | (w, v) :: ws, c, ms, ps, as, ok => let (mine, rest) := ms.partition (·.1 % w == 0); let d : Aff := ⟨c / w, mine.map fun m => (m.1 / w, m.2)⟩
    if d.most ≤ v.top then fitGo ws (c % w) rest ((v, d) :: ps) as ok else fitGo ws (c % w) rest ps (mine.filterMap (across (w * (v.top + 1))) ++ as) false
/-- Values of the head's axes that give the arguments. -/
def fit (head args : List Aff) : Fit := Id.run do
  if head.length ≠ args.length ∨ (head.zip args).any fun q => q.1.ms = [] ∧ (q.1.c ≠ q.2.c ∨ q.2.ms.any (·.2.top ≠ 0)) ∨ q.2.c < q.1.c then return .no
  let mut (ps, as, ok) : List (Var × Aff) × List Ask × Bool := ([], [], true)
  for (h, a) in head.zip args do
    match h.ms with
    | [(1, v)] => if a.most ≤ h.c + v.top then ps := (v, ⟨a.c - h.c, a.ms⟩) :: ps else ok := false
    | ms =>
      let (live, dead) := ms.partition (·.2.top ≠ 0)
      (ps, as, ok) := fitGo (sortBy (fun x y => y.1 ≤ x.1) live) (a.c - h.c) (tidyA a).ms (dead.map (·.2, num 0) ++ ps) as ok
  return if ok then .yes ps else if as = [] then .no else .cut as

inductive Next | act (a : Act) | ask (l : List Ask) | done
def topName (t : Term) : ℕ := t.fs.foldl (fun n f => f.2.foldl (fun n a => a.ms.foldl (fun n m => max n (m.2.name + 1)) n) n) (t.bound.foldl (fun n v => max n (v.name + 1)) (2 ^ 50))
def occurs (v : Var) (fs : List Factor) : Bool := fs.any fun f => f.2.any fun a => a.ms.any (·.2 = v)
def asking (t : Term) (l : List Ask) : Next := match l.find? (·.1 ∈ t.bound) with
  | some (u, k) => let n := topName t; .act (.cut [(u, [⟨(u.top + 1) / k - 1, n⟩, ⟨k - 1, n + 1⟩])])
  | none => .ask l
def less (a b : Aff) : Aff := ⟨a.c - b.c, a.ms.filterMap fun m => let w := m.1 - b.weight m.2; if w = 0 then none else some (w, m.2)⟩
def alone (a : Aff) : Option Var := match a with | ⟨0, [(1, v)]⟩ => some v | _ => none
def onTie (t : Term) (j : ℕ) (x y : Aff) : Next := Id.run do
  let a := tidyA x; let b := tidyA y; let (a, b) := (less a b, less b a)
  if a ≠ x ∨ b ≠ y then return .act (.factor j (.retie a b))
  if a.most < b.c ∨ b.most < a.c then return .act (.factor j .vanish)
  if a.most = 0 ∧ b.most = 0 then return .act (.factor j .untie)
  for (l, r) in [(a, b), (b, a)] do
    if let some v := alone l then if v ∈ t.bound ∧ r.most ≤ v.top then return .act (.solve j v r false)
  for B in sortBy (· ≤ ·) (((a.ms ++ b.ms).map (·.1)).filter (1 < ·)).eraseDups do
    let low (z : Aff) := z.ms.filter (·.1 % B ≠ 0); let most (z : Aff) := z.c % B + ((low z).map fun m => match across B m with | some q => m.1 * (q.2 - 1) | none => m.1 * m.2.top).sum
    if most a < B ∧ most b < B then
      let as := (low a ++ low b).filterMap (across B)
      let high (z : Aff) : Aff := ⟨z.c / B, (z.ms.filter (·.1 % B = 0)).map fun m => (m.1 / B, m.2)⟩
      return if as = [] then .act (.factor j (.digits B (high a) ⟨a.c % B, low a⟩ (high b) ⟨b.c % B, low b⟩)) else asking t as
  return .done
def joined (t : Term) : Option Act := t.bound.findSome? fun u => t.bound.findSome? fun v =>
  if u ≠ v ∧ t.fs.all fun f => f.2.all fun a => a.weight u = (v.top + 1) * a.weight v then let w : Var := ⟨(u.top + 1) * (v.top + 1) - 1, topName t⟩
    some (.uncut ⟨t.coef, w :: (t.bound.erase u).erase v, subAll (fun x => if x = u then num 0 else if x = v then var w else var x) t.fs⟩ [(w, [u, v])]) else none
def next (D : Defs) (t : Term) : Next := Id.run do
  for v in t.bound do
    if v.top = 0 then return .act (.axis v .single)
    if ¬ occurs v t.fs then return .act (.axis v .count)
  for f in t.fs do if let (.tie 0, [x, y]) := f then for v in [x, y].filterMap alone do if v.top + 1 ∈ [384, 640, 768, 896] ∧ v ∈ t.bound ∧ x.most = y.most then  -- Both sides may have cuts that don't nest.
    for g in t.fs do if let .leaf id := g.1 then for d in D.getD id [] do if let .cut l := fit d.head g.2 then if let some q := l.find? (·.1 = v) then return asking t [q]
  let mut j := 0
  for f in t.fs do
    if let (.tie 0, [x, y]) := f then if (x.ms ++ y.ms).all (·.2 ∈ t.bound) then match onTie t j x y with | .done => pure () | n => return n
    j := j + 1
  j := 0
  for f in t.fs do
    if let (.tie 0, [x, y]) := f then match onTie t j x y with | .done => pure () | n => return n
    j := j + 1
  j := 0
  let mut best : Option (ℕ × Act) := none; let mut late : Option Act := none
  for f in t.fs do
    if let .leaf id := f.1 then
      let mut k := 0
      for d in D.getD id [] do
        match fit d.head f.2 with
        | .yes ps =>
          if (d.terms.take 1).any (·.fs.any fun g => g.1 = f.1 ∧ g.2.map tidyA = d.head.map tidyA) then
            if ((d.absorbs id).bind (beside ps · (t.fs.eraseIdx j))).isSome ∧ (d.cond = none ∨ (f.2.headD (num 0)).vars.all (· ∉ t.bound)) then
              if (D.getD id []).any fun d => (d.absorbs id).any (·.1 = f.1) then return .act (.once j k ps) else late := some (.once j k ps)
            k := k + 1; continue
          let n := d.terms.length
          if n ≤ 1 then return .act (.unfold j k ps (topName t))
          if best.all (n < ·.1) then best := some (n, .unfold j k ps (topName t))
          break
        | .cut l => if d.square id then k := k + 1 else return asking t l
        | .no => k := k + 1
    j := j + 1
  if let (none, some a) := (best, late) then return .act a
  for v in t.bound do
    if best.isNone ∧ (t.fs.any fun f => f.2.length = 4 ∧ (f.2.getD 2 (num 0)).weight v = 1) ∧ t.fs.any fun f => f.1 ≠ .tie 0 ∧ f.2.getLast?.any fun a => a.c ≠ 0 ∧ (a.ms = [(1, v)] ∨ f.2.length = 1 ∧ a.weight v = 1) then
      return .act (.axis v (.cut ⟨0, topName t⟩ ⟨v.top - 1, topName t + 1⟩))
  if let (none, [v], [(.leaf _, [a, b, c, d])]) := (best, t.bound, t.fs) then if v.top < 16 ∧ c.ms.filter (·.1 ≤ 16) = [(1, v)] ∧ ¬ occurs v [(.tie 0, [a, b, d])] then
    return .act (.axis v (.cut ⟨0, topName t⟩ ⟨v.top - 1, topName t + 1⟩))
  if best.isNone then for (f, k) in t.fs.zipIdx do
    if let (.tie 0, [a, b]) := f then for (l, r) in [(a, b), (b, a)] do
      if let some v := alone l then if r.ms = [] ∧ occurs v (t.fs.eraseIdx k) then return .act (.solve k v r true)
  let alone := t.bound.findSome? fun v => if v.top < 20000 ∧ (8 ≤ v.top ∨ t.fs.any fun f => f.2.length = 1 ∧ f.2.any (·.c ≠ 0)) then
    if t.fs.countP (occurs v [·]) = 1 ∧ t.fs.any fun f => f.2.length = 1 ∧ occurs v [f] then
      let k := if t.fs.any fun f => f.2.length = 1 ∧ occurs v [f] ∧ f.2.any (·.c ≠ 0) then (v.top - 1) / 2 else 0; some (Act.axis v (.cut ⟨k, topName t⟩ ⟨v.top - 1 - k, topName t + 1⟩)) else none else none
  return match best.map (·.2) <|> joined t <|> alone with | some a => .act a | none => .done
def affs (q : Eqn) (f : List Var → Aff → List Var → List Var) : List Var :=
  q.terms.foldl (fun l t => t.fs.foldl (fun l x => x.2.foldl (fun l a => f t.bound a l) l) l) ((q.cond.toList ++ q.head).foldl (fun l a => f [] a l) [])
def Eqn.free (q : Eqn) : List Var := (affs q fun bound a l => a.ms.foldl (fun l m => if m.2 ∈ l ∨ m.2 ∈ bound then l else m.2 :: l) l).reverse
def split (D : Defs) (q : Eqn) : Cuts := Id.run do
  let asks := q.terms.foldl (fun l t => match next D t with | .ask a => a.foldl (fun l x => if x ∈ l then l else x :: l) l | _ => l) []
  let free := q.free
  if asks = [] ∧ (q.head ≠ [] ∨ free.all (·.top ≠ 0)) then return []
  let mut n := free.foldl (fun n v => max n (v.name + 1)) (2 ^ 45)
  let mut cs := []
  for v in free do
    let (run, last) := (sortBy (· ≤ ·) ((asks.filter (·.1 = v)).map (·.2) ++ [v.top + 1])).foldl (fun (r : List ℕ × ℕ) k => if r.2 < k ∧ k % r.2 = 0 then (k / r.2 :: r.1, k) else r) ([], 1)
    cs := (v, if run = [last] ∨ run = [] ∧ q.head ≠ [] then [v] else run.mapIdx fun i s => ⟨s - 1, n + i⟩) :: cs
    n := n + run.length
  return cs

/-- Names by how an axis is used. -/
def names (t : Term) : Cuts := (sorted (fun v => t.fs.foldl (fun h f => f.2.foldl (fun h a => let w := a.weight v; bif Nat.beq w 0 then h else h + mix w a.c) h) v.top) t.bound).mapIdx fun i v => (v, [⟨v.top, 2 ^ 50 + i⟩])
def guide : Guide := ⟨fun D _ t => match next D t with | .act a => some a | _ => none, names, split⟩
open Spec hiding least
open Bridge
def lower (m : ℕ) (N : Names) : Ex → List Term → Option (List Term)
  | .num c, acc => some (⟨c, [], []⟩ :: acc)
  | .leaf n ixs, acc => (N.id n).map fun i => one (.leaf i, ixs.map affOf) :: acc
  | .tie a b, acc => some (one (.tie 0, [a, b]) :: acc)
  | .add a b, acc => (lower m N b acc).bind (lower m N a)
  | .sum v a, acc => (lower m N a []).map fun A => A.map (fun t => ⟨t.coef, v :: t.bound, t.fs⟩) ++ acc
  | .mul (.num c) b, acc => (lower m N b []).map fun B => B.map (fun t => ⟨c * t.coef, t.bound, t.fs⟩) ++ acc
  | .mul a b, acc => (lower m N a []).bind fun A => (lower m N b []).bind fun B => let n := above (A ++ B)
      ((collect m A).mapM (re var ([moved n ·]))).bind fun A => ((collect m B).mapM (re var ([moved (2 * n) ·]))).bind fun B => (times A B).map (· ++ acc)
variable {p : ℕ} [Big p] {N : Names} {U : Nm → List ℕ → ZMod p} {σ τ : Leaves (ZMod p)}
theorem lower_at (H : ∀ n j, N.id n = some j → τ j = U n) : ∀ (a : Ex) {acc ts} (e : Env), lower p N a acc = some ts → sumT τ e ts 0 = a.val (least U) e + sumT τ e acc 0
  | .num c, _, _, e, h => by cases h; simp [Ex.val]
  | .leaf n ixs, _, _, e, h => by
    obtain ⟨j, a, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [sumT_cons, val_one, Head.val, H _ _ a, affOf_vals]; simp [Ex.val, least]
  | .tie a b, _, _, e, h => by cases h; simp [Ex.val, Head.val]
  | .add a b, _, _, e, h => by
    obtain ⟨x, c, d⟩ := Option.bind_eq_some_iff.1 h
    rw [lower_at H a e d, lower_at H b e c]; simp [Ex.val, add_assoc]
  | .sum v a, _, _, e, h => by
    obtain ⟨A, c, rfl⟩ := Option.map_eq_some_iff.1 h
    have := sumT_inside (σ := τ) (ρ := 0) (e := e) ⟨1, [v], []⟩ A (by simp [Term.vars])
    simp only [sumT_append, Ex.val, Int.cast_sum, add_left_inj]
    refine .trans (congrArg (sumT _ e · 0) (List.map_congr_left fun t _ => by simp [Term.inside])) (this.trans ?_)
    simp [sumOver, lower_at H a _ c]
  | .mul a b, _, _, e, h => by
    by_cases c : ∃ c, a = .num c
    · obtain ⟨c, rfl⟩ := c
      obtain ⟨B, k, rfl⟩ := Option.map_eq_some_iff.1 h
      have := sumT_inside (σ := τ) (ρ := 0) (e := e) ⟨c, [], []⟩ B (by simp [Term.vars])
      rw [sumT_append]; congr 1; refine this.trans ?_; simp [lower_at H b e k, Ex.val]
    rw [lower.eq_7 _ _ _ _ _ fun x k => c ⟨x, k⟩] at h
    simp only [ Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, h1, B, h2, A', h3, B', h4, C, h5, rfl⟩ := h
    rw [sumT_append, times_val h5, sumT_mapM (fun _ _ => re_var) h3, sumT_mapM (fun _ _ => re_var) h4, collect_val, collect_val, lower_at H a e h1, lower_at H b e h2]
    simp [Ex.val]
theorem lower_val (a : Ex) {acc ts} (e : Env) : lower p N a acc = some ts → sumT (plus N U σ) e ts 0 = a.val (least U) e + sumT (plus N U σ) e acc 0 := lower_at (fun _ _ => plus_id) a e
end KL.Ev
