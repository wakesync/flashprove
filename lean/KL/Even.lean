-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Even.lean: a normal form of equations on terms. An untrusted guide picks the steps, and each keeps the meaning. -/
import KL.EvenTerm
set_option linter.unusedSectionVars false
namespace KL.Even
open Finset Function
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
abbrev Defs := Std.HashMap ℕ (List Eqn)
def Defs.Hold (σ : Leaves (ZMod p)) (i : ℕ) (D : Defs) : Prop := ∀ id, ∀ d ∈ D.getD id [], d.Holds σ i (σ id · = ·)
def Defs.add (D : Defs) (id : ℕ) (d : Eqn) : Defs := D.insert id (D.getD id [] ++ [d])
theorem Defs.Hold.add {D : Defs} (h : D.Hold σ i) {id} {d : Eqn} (hd : d.Holds σ i (σ id · = ·)) : (D.add id d).Hold σ i := fun k x hx => by
  rw [Defs.add, Std.HashMap.getD_insert] at hx
  split_ifs at hx with c
  · obtain rfl : id = k := by simpa using c
    rcases List.mem_append.1 hx with a | a
    exacts [h _ _ a, by simp_all]
  · exact h _ _ hx
theorem Defs.hold_empty : Defs.Hold σ i {} := by simp [Defs.Hold]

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

/-- The untrusted choices. -/
structure Guide where
  act : Defs → Option Aff → Term → Option Act
  names : Term → Cuts
  split : Defs → Eqn → Cuts
  merge : Eqn → Eqn × Cuts
variable (G : Guide) (m : ℕ) (D : Defs)
def grow (cond : Option Aff) : ℕ → List Term → Term → List Term
  | 0, acc, t => t :: acc
  | n + 1, acc, t => match (G.act D cond t).bind (·.apply D cond t) with
    | none => t :: acc
    | some ts => ts.foldl (grow cond n) acc
def Eqn.expand : ℕ → Eqn → Eqn
  | 0, q => q
  | n + 1, q => let a : Eqn := ⟨q.cond, q.head, q.terms.foldl (grow G D q.cond 400) []⟩; let cs := G.split D a
      if cs = [] then a else match a.cut cs with | none => a | some b => expand n b
def Eqn.settle (q : Eqn) : Eqn := ⟨q.cond, q.head, collect m (q.terms.map fun t => tidy (if t.bound = [] then t else (re var (G.names t).run t).getD t))⟩
def Eqn.opened (q : Eqn) : Eqn := (q.expand G D 9).settle G m
def Eqn.even (q : Eqn) : Eqn := let a := q.opened G m D; let b := G.merge a; if b.1.cut b.2 = some a then b.1.settle G m else a
variable {G D}
theorem grow_val (hD : D.Hold σ i) {cond} (he : At i cond e) (n) : ∀ ts acc, sumT σ e (List.foldl (grow G D cond n) acc ts) 0 = sumT σ e ts 0 + sumT σ e acc 0 := by
  induction n with
  | zero => intro ts; induction ts <;> simp_all [grow, add_assoc, add_left_comm]
  | succ n ih =>
    intro ts; induction ts with
    | nil => simp
    | cons t ts ih' =>
      intro acc; rw [List.foldl_cons, ih', grow]; split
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
    unfold expand; dsimp only; split_ifs; exact a
    split; exact a
    rename_i b h; rw [ih, cut_iff h, a]
theorem Eqn.settle_iff : (q.settle G p).Holds σ i P ↔ q.Holds σ i P := holds_terms fun e _ => by
  rw [collect_val]; refine sumT_map _ _ fun t _ => ?_
  rw [tidy_val]; split_ifs; rfl
  cases h : re var (G.names t).run t; rfl; exact re_var h
theorem Eqn.opened_iff (hD : D.Hold σ i) : (q.opened G p D).Holds σ i P ↔ q.Holds σ i P := settle_iff.trans (expand_iff hD _ _)
theorem Eqn.even_iff (hD : D.Hold σ i) : (q.even G p D).Holds σ i P ↔ q.Holds σ i P := by
  unfold even; dsimp only; split_ifs with h
  exacts [by rw [settle_iff, ← cut_iff h, opened_iff hD], opened_iff hD]
end KL.Even
