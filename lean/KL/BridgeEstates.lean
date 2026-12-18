-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeEstates.lean: under the masks of given words, a layout with tidy lines holds all tensors in the format. -/
import KL.BridgeOnto
import KL.BridgeFind
import KL.Estates
import KL.SpecGates
set_option linter.unusedSectionVars false
namespace KL.Bridge
open Finset Function _root_.KL.Even Spec Ends

def proper (laid : List Entry) : List Entry := laid.filter (·.n.key ≠ "tidy")
/-- It lies in tiles or under masks. -/
def Entry.gated (x : Entry) : Bool := x.body.any fun t => 1 < (ids [t]).length
def thrice (m : ℕ) (D : Defs) (q : Eqn) : Eqn := ((q.opened guide m D).opened guide m D).opened guide m D
def Entry.opened (m : ℕ) (x : Entry) : Eqn := thrice m {} ⟨none, x.groups.map radix, x.body⟩
/-- The indices run over all of the axes. -/
def Entry.spans (x : Entry) (ixs : List Ix) : Bool := let gs := ixs.map fun | .on vs => vs | _ => []
  ixs.map affOf = gs.map radix ∧ gs.flatten.Nodup ∧ gs.map (volume <| tops ·) = x.groups.map (volume <| tops ·)
def digit (two : Bool) (c x : ℤ) : ℤ := if two then if c = 1 then x - 65536 * ((x + 32896) / 65536) else (x + 32896) / 65536 else x
structure Item where
  (x : Entry) (head : List Aff) (t : Term) (s : Plot) (two : Bool) (range : Option (ℤ × ℤ))
def Item.cover (i : Item) : Entry := ⟨{ i.x.n with key := i.x.n.key ++ if i.t.coef = 1 then "/cover" else "/cover'" }, i.head.map byWeight, [⟨1, i.t.bound, i.s.fs⟩]⟩
def Item.keeps (i : Item) (q : ℤ × ℤ) : Bool := (q.1 ≤ 0 ∧ 0 ≤ q.2) ∧ if i.two ∧ i.t.coef = 1 then q.1 ≤ -32896 ∧ 32639 ≤ q.2 else i.range.any fun r => q.1 ≤ digit i.two i.t.coef r.1 ∧ digit i.two i.t.coef r.2 ≤ q.2
def itemsOf (P : Estates) (m : ℕ) (once : Rules) (x : Entry) : List Item := let o := x.opened m; let r := (once.within.find? fun q => q.1 = x.n ∧ x.spans q.2.1).map (·.2.2)
  o.terms.filterMap fun t => (P.plot t).map (⟨x, o.head, t, ·, o.terms.length = 2, r⟩)
def absorbers (R : Rules) : List (Nm × List Ix × Nm × List Ix) := R.zero.filterMap fun
  | .add (.leaf n ixs) (.mul (.num (-1)) (.mul (.leaf n' ixs') (.leaf g jx))) => if n = n' ∧ ixs.map affOf = ixs'.map affOf ∧ g.kind = .weight then some (n, ixs, g, jx) else none | _ => none
/-- Where the tensor may differ from 0. -/
def reasons (abs : List (Nm × List Ix × Nm × List Ix)) (uses : List (Nm × List Ix × Gates)) (x : Entry) : List (List Ix × Gates) := match abs.find? fun q => q.1 = x.n ∧ x.spans q.2.1 with
  | some q => [(q.2.1, (abs.filter fun u => u.1 = x.n ∧ u.2.1.map affOf = q.2.1.map affOf).map (·.2.2))] | none => (uses.filter (·.1 = x.n)).map (·.2)
def namesOf (l : List Entry) : Names := let at' := Std.HashMap.ofList (l.map (·.n)).zipIdx; ⟨(l.map (·.n)).toArray, (at'.getD · 0)⟩
def nilBy (P : Estates) (m : ℕ) (N : Names) (D : Defs) (a : Ex) : Bool := (lower m N a []).any fun ts => let o := (thrice m D ⟨none, [], ts⟩).terms; (∀ i ∈ ids o, i < far) ∧ P.still m o 0 0
/-- **The closed list**: a line reads fixed words alone, or bounds one place no closer than the format bounds its owner. -/
def closed (P : Estates) (m : ℕ) (span : ℕ → ℤ × ℤ → Bool) (q : Said) : Bool := let o := (thrice m {} q.1).terms
  P.still m o q.2.1 q.2.2 || P.ranged m span o q.2.1 q.2.2 || o.any fun t => q.2 = (0, 0) ∧ o.Perm [⟨1, [], t.fs ++ t.fs⟩, ⟨-1, [], t.fs⟩] ∧ P.ranged m span [⟨1, [], t.fs⟩] 0 1
/-- One word, whose range may lack 0. -/
def lone (P : Estates) (m : ℕ) (arr : Array Item) (q : Said) : Bool := let ts := (thrice m {} q.1).terms
  (∀ t ∈ ts, t.free = []) ∧ ((ts.head?.bind P.plot).bind fun s => (P.owner s.a s.b).bind (arr[· - 2]?)).any fun i => (i.x.opened m).terms = ts ∧ i.range.any fun r => q.2.1 ≤ r.1 ∧ r.2 ≤ q.2.2
def estateFaults (P : Estates) (m : ℕ) (shape : List ℕ) (laid : List Entry) (zeros : List (List Aff)) (once rules : Rules) (made : Nm → Option ℕ) (idle : Nm → Bool := fun _ => false) : List String :=
  let all := freed (proper laid); let base := all.filter (made ·.n = none); let gates := base.filter (·.n.gate)
  let items := (par (itemsOf P m once) (base.filter (!·.n.gate))).flatten; let arr := items.toArray; let zs := once.zero.toArray
  let E := laid ++ items.map (·.cover); let N := namesOf (all ++ items.map (·.cover)); let D := Defs.addAll {} (par (entryDef N E (· = wts)) N.all.toList).reduceOption
  let abs := absorbers once; let uses := (par (·.behind []) rules.zero).flatten
  need ((P.apart ∧ 0 < P.W ∧ shape.length = 2 ∧ P.r.width ≤ shape.getD 0 0 + 1 ∧ P.r.last ≤ shape.getD 1 0) ∧
    ∀ a ∈ zeros, let r := a.getD 1 (num 0); (r.most < P.r.first ∨ P.r.first < r.c) ∧ ∀ x ∈ P.all.toList, x.2.2 = 1 ∨ x.2.1 < P.W * r.c ∨ P.W * (r.most + 1) ≤ x.1) (fun _ => "estates") ++
  (par (fun q => need (closed P m (fun k r => arr[k]?.any (·.keeps r)) q ∨ 0 < q.2.1 ∧ lone P m arr q) fun _ => s!"a tidy line {q.2} {showE toString (thrice m {} q.1)}") (neat laid)).flatten ++
  (par (fun (i, k) => need (P.placed shape k (i.s, i.head) ∧ (∀ h ∈ i.head, ∀ v ∈ h.vars, v ∉ i.t.bound) ∧ if i.x.gated then
      (entryDef N E (· = wts) i.cover.n).any (fun d => d.2.head.map tidyA = i.head.map tidyA ∧ d.2.terms = i.cover.body) ∧ (idle i.x.n ∨ reasons abs uses i.x ≠ []) ∧ (reasons abs uses i.x).all fun u =>
        u.2.all (fun g => g.1.kind = .weight ∧ onAxes gates g.1 g.2) ∧ nilBy P m N D (u.2.foldr (fun g a => .leaf g.1 g.2 * a) (1 - .leaf i.cover.n u.1))
      else P.r.keeps m [⟨1, i.t.bound, i.s.fs⟩, ⟨-1, [], []⟩] 0 0) fun _ => s!"places of {i.x.n.layer}:{i.x.n.key}") items.zipIdx).flatten ++
  (par (fun x => need ((laid.find? (·.n = x.n)).any (fun y => y.groups = x.groups ∧ y.body = x.body) ∧ (entryDef N E (· = wts) x.n).isSome ∧ (match made x.n with
      | some k => zs[k]?.any fun a => nilBy P m N D a ∧ (match a with | .add (.leaf n ixs) b => n = x.n ∧ x.spans ixs ∧ insideEx base b ∧ b.names.all (·.kind = .weight) | _ => false : Bool)
      | none => let o := (x.opened m).terms; if x.n.gate then o.all fun t => P.kept t.fs = t.fs else o.all (P.plot · ≠ none) ∧ o.map (·.coef) ∈ [[1], [1, 65536], [65536, 1]] : Bool)) fun _ => s!"{x.n.layer}:{x.n.key}") all).flatten
/-- Untrusted: the rules that the layout makes true, and who owns what. -/
def aliases (m : ℕ) (laid : List Entry) (once : Rules) : Std.HashMap Nm ℕ := let N := namesOf (proper laid); let D := Defs.addAll {} (par (entryDef N laid (· = wts)) N.all.toList).reduceOption
  .ofList (par (fun | (a@(.add (.leaf n _) b), k) => if n.kind = .weight ∧ ¬ n.gate ∧ n ∉ b.names ∧ b.names.all (·.kind = .weight) ∧ nilBy ⟨⟨0, 1, #[], 1, 1⟩, 1, #[]⟩ m N D a then some (n, k) else none | _ => none) once.zero.zipIdx).reduceOption
def survey (r : FewRows) (m : ℕ) (shape : List ℕ) (laid : List Entry) (once : Rules) (made : Nm → Option ℕ) : Estates :=
  let of (l : List (ℕ × ℕ × ℕ)) : Estates := ⟨r, (shape.headD 0 + 1) / 8, (l.mergeSort (·.1 ≤ ·.1)).foldl (fun a x => match a.back? with
    | some y => if x.1 ≤ y.2.1 ∨ x.1 = y.2.1 + 1 ∧ x.2.2 = y.2.2 ∧ 1 < y.2.2 then a.pop.push (y.1, max x.2.1 y.2.1, max x.2.2 y.2.2) else a.push x | none => a.push x) #[]⟩
  let hull (k : ℕ) (a b : Aff) := let h := (of []).hull a b; (h.1, h.2.1, k)
  let words (k : ℕ) (ts : List Term) := ts.flatMap fun t => t.fs.filterMap fun | (.leaf _, [a, b]) => let a := ((of []).number t.fs a).getD a; if b = num r.first ∧ ((of []).hull a b).2.2 then some (hull k a b) else none | _ => none
  let lines := par (thrice m {} ·.1 |>.terms) (neat laid); let all := freed (proper laid)
  let P := of ((of (lines.flatMap (words 0) ++ (par (fun x => words (if x.n.gate ∨ x.gated then 0 else 1) (x.opened m).terms) all).flatten)).all.toList.filter (·.2.2 = 0))
  let hulls (k : ℕ) (s : Plot) := ((P.pieces s).getD []).map fun q => let x := Estates.piece s q.1; hull k x.1 x.2
  of (P.all.toList ++ (par (fun (i, k) => hulls (k + 2) i.s) (par (itemsOf P m once) (all.filter fun x => made x.n = none ∧ ¬ x.n.gate)).flatten.zipIdx).flatten ++ (par (·.flatMap fun t => (P.plot t).elim [] (hulls 1)) lines).flatten)

variable {p : ℕ} [Big p] {x : Entry} {e : Env}
theorem thrice_iff {σ : Leaves (ZMod p)} {D : Defs} (hD : D.Hold σ 0) {q : Eqn} {Q} : (thrice p D q).Holds σ 0 Q ↔ q.Holds σ 0 Q := ((Eqn.opened_iff hD).trans (Eqn.opened_iff hD)).trans (Eqn.opened_iff hD)
theorem axes_iff {l} : List.Forall₂ (· ≤ ·) l (tops x.axes) ↔ List.Forall₂ (fun g i => i < volume (tops g)) x.groups l := by
  have this (g) : 0 < volume (tops g) := (Nat.zero_le _).trans_lt (radix_lt ok_zero g)
  simp only [List.forall₂_iff_get, Entry.axes, tops, List.length_map, List.length_mapIdx, List.get_eq_getElem, List.getElem_map, List.getElem_mapIdx, eq_comm (a := l.length)]
  exact and_congr_right fun _ => forall_congr' fun i => ⟨fun h a b => Nat.lt_of_le_pred (this _) (h b a), fun h a b => Nat.le_pred_of_lt (h b a)⟩
theorem Entry.spanned {ixs l} (c : x.spans ixs) (h : List.Forall₂ (· ≤ ·) l (tops x.axes)) : ∃ e, Ok e ∧ vals e ixs = l := by
  obtain ⟨a, b, c⟩ := of_decide_eq_true c
  obtain ⟨e, he, rfl⟩ := exists_groups (List.forall₂_map_left_iff.1 (c ▸ List.forall₂_map_left_iff (R := fun n i => i < n).2 (axes_iff.1 h))) b
  exact ⟨e, he, by rw [← a, affOf_vals]⟩
theorem val_inside {all} {V W : World} (h : ∀ x ∈ all, ∀ l, List.Forall₂ (· ≤ ·) l (tops x.axes) → V x.n l = W x.n l) : ∀ (a : Ex) {e}, insideEx all a → (∀ n ∈ a.names, n.kind = .weight) → Ok e → a.val V e = a.val W e
  | .leaf n _, _, u, k, he => by obtain ⟨x, m, rfl, y⟩ := (of_decide_eq_true u).resolve_left (not_not.2 (k n (.head _))); exact h x m _ (vals_le he y)
  | .add a b, _, u, k, he | .mul a b, _, u, k, he => by
    simp only [insideEx, Bool.and_eq_true, Ex.names, List.forall_mem_append] at u k; simp only [Ex.val, val_inside h a u.1 k.1 he, val_inside h b u.2 k.2 he]
  | .sum v a, _, u, k, he => sum_congr rfl fun i m => val_inside h a u k (he.update (Nat.le_of_lt_succ (mem_range.1 m)))
  | .num _, _, _, _, _ | .tie .., _, _, _, _ => rfl
attribute [local irreducible] thrice in
/-- **Beside the words r, any tensors in the format** that have their masks, and zeros where no rule reads. -/
theorem estates_ok {P : Estates} {shape laid zeros once rules made off} (pr : (p : ℤ) = prime) (c : estateFaults P p shape laid zeros once rules made off = []) {W : World} (small : ∀ n l, 2 * |W n l| < prime) (hold : once.Hold W)
    (same : Agree ((proper laid).filter (·.n.gate)) (tensors .weight laid fun l => (P.r.entry l : ZMod p)) W.weights) (idle : ∀ x ∈ freed (proper laid), x.gated → ¬ x.n.gate → ∀ l, W x.n l ≠ 0 → rules.Reads W.weights x.n l) :
    ∃ w : List ℕ → ZMod p, clip shape w = w ∧ Tidy (neat laid) w ∧ Agree (proper laid) (tensors .weight laid w) W.weights ∧ ∀ e, Ok e → ∀ a ∈ zeros, w (a.map (Aff.val e)) = 0 := by
  simp only [estateFaults, List.append_eq_nil_iff, par_eq, List.flatten_eq_nil_iff, List.forall_mem_map, need_nil, decide_eq_true_eq] at c
  generalize hi : List.flatten (List.map (itemsOf P p once) _) = items at c
  generalize namesOf _ = N, hE : laid ++ _ = E at c
  obtain ⟨⟨⟨⟨⟨apart, pos, len, wide, high⟩, zero⟩, tidy⟩, places⟩, each⟩ := c
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 len
  have item {i} (m : i ∈ items) : (i.x ∈ freed (proper laid) ∧ ¬ i.x.n.gate) ∧ ∀ r ∈ i.range, ∀ l, List.Forall₂ (· ≤ ·) l (tops i.x.axes) → r.1 ≤ W i.x.n l ∧ W i.x.n l ≤ r.2 := by
    simp only [← hi, itemsOf, List.mem_flatten, List.mem_map, List.mem_filter, exists_exists_and_eq_and, List.mem_filterMap, Option.map_eq_some_iff] at m
    obtain ⟨x, m, _, -, _, -, rfl⟩ := m
    refine ⟨⟨m.1.1, by simpa using m.2⟩, fun r k l hl => ?_⟩
    obtain ⟨q, j, rfl⟩ := Option.map_eq_some_iff.1 k; obtain ⟨n, s⟩ := of_decide_eq_true (List.find?_some j :)
    obtain ⟨e, he, rfl⟩ := Entry.spanned s hl; exact n ▸ (hold e he).within q (List.mem_of_find?_eq_some j)
  obtain ⟨w, fix, put, rest⟩ := Estates.settled (p := p) apart (cs := items.map fun i => (i.s, i.head)) (by rw [List.zipIdx_map]; exact List.forall_mem_map.2 fun q m => (places q m).1)
    fun k l => items[k]?.elim 0 fun i => if List.Forall₂ (· ≤ ·) l (tops i.x.axes) then digit i.two i.t.coef (W i.x.n l) else 0
  have free l (n : w l ≠ 0) : ∃ k ≠ 1, P.Owns k l := (em _).elim (⟨0, nofun, ·⟩) fun u => let ⟨_, k, _, o, _⟩ := (rest l u).resolve_left n; ⟨k + 2, nofun, o⟩
  let U (v : List ℕ → ℤ) := read E fun _ l => (v l : ZMod p)
  have low {v : List ℕ → ℤ} {ts e} (h : ∀ i ∈ ids ts, i < far) : sumT (plus N (U v) fun _ l => (v l : ZMod p)) e ts 0 = sumT (fun _ l => (v l : ZMod p)) e ts 0 := sumT_congr _ (fun j m => plus_low (h j m)) (fun _ _ => rfl) fun _ _ _ _ => rfl
  have def' (v) {n q} (h : entryDef N E (· = wts) n = some q) := entryDef_holds (U := U v) (σ := fun _ l => (v l : ZMod p)) (i := 0) h rfl fun j k => plus_low (of_decide_eq_true k ▸ by decide)
  have reads (v) {n q} (h : entryDef N E (· = wts) n = some q) (e) (he : Ok e) : U v n (q.2.head.map (Aff.val e)) = sumT (fun _ l => (v l : ZMod p)) e q.2.terms 0 := by
    have := def' v h e; simp only [entryDef, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨j, a, x, -, ⟨-, -, d⟩, rfl⟩ := h
    rw [← low fun i m => of_decide_eq_true (List.all_eq_true.1 d i m) ▸ by decide]; exact (congrFun (plus_id a) _).symm.trans (this ⟨he, nofun⟩)
  have nil {a} (h : nilBy P p N (Defs.addAll {} (N.all.toList.map (entryDef N E (· = wts))).reduceOption) a) (e) (he : Ok e) : prime ∣ a.val (least (U w)) e := by
    obtain ⟨ts, k, h⟩ := (Option.any_eq_true ..).1 h; obtain ⟨i, h⟩ := of_decide_eq_true h
    have := (thrice_iff (q := ⟨none, [], ts⟩) (Q := Nil) (Defs.hold_empty.addAll fun q m => let ⟨_, _, m⟩ := List.mem_map.1 (List.reduceOption_mem_iff.1 m); def' w m)).1
      (fun e he => let ⟨n, a, b, s⟩ := Estates.still_ok fix he.1 h; (low i).trans (s.trans (by rw [le_antisymm b a, Int.cast_zero]))) e ⟨he, nofun⟩
    rwa [Nil, lower_val _ e k, sumT_nil, add_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, pr] at this
  have kind {x} (m : x ∈ freed (proper laid)) : x.n = ⟨.weight, x.n.layer, x.n.key⟩ := by rw [← (of_decide_eq_true (List.mem_filter.1 m).2).1]
  have own {x} (m : x ∈ freed (proper laid)) : (∀ v, tensors .weight laid (fun l => (v l : ZMod p)) x.n.layer x.n.key = least (U v) x.n) ∧ ∀ Q : List ℕ → Prop,
      (∀ e, Ok e → (∀ v, U v x.n ((x.opened p).head.map (Aff.val e)) = sumT (fun _ l => (v l : ZMod p)) e (x.opened p).terms 0) → Q ((x.opened p).head.map (Aff.val e))) → ∀ l, List.Forall₂ (· ≤ ·) l (tops x.axes) → Q l := by
    obtain ⟨f, d, -⟩ := each x m; obtain ⟨y, f, g⟩ := (Option.any_eq_true ..).1 f; obtain ⟨g, g'⟩ := of_decide_eq_true g; obtain ⟨q, d⟩ := Option.isSome_iff_exists.1 d
    have f' : E.find? (·.n = x.n) = y := by rw [← hE, List.find?_append, f]; rfl
    refine ⟨fun v => funext fun l => by simp only [tensors, least, U, read, ← kind m, f, f'], fun Q h l hl => ?_⟩
    have r v := reads v d; simp only [entryDef, f', Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, exists_eq_left', g, g'] at d
    obtain ⟨j, -, ⟨n, -⟩, rfl⟩ := d; obtain ⟨e, he, rfl⟩ := exists_groups (axes_iff.1 hl) n
    exact (thrice_iff (σ := 0) Defs.hold_empty (q := ⟨none, _, x.body⟩) (Q := fun h _ => Q h)).1 (fun e he => h e he.1 fun v =>
      (thrice_iff Defs.hold_empty (q := ⟨none, _, x.body⟩) (Q := (U v x.n · = ·))).2 (fun e he => r v e he.1) e he) e ⟨he, nofun⟩
  have gate : ∀ x ∈ ((freed (proper laid)).filter (made ·.n = none)).filter (·.n.gate), ∀ l, List.Forall₂ (· ≤ ·) l (tops x.axes) → least (U w) x.n l = W x.n l := fun x m l hl => by
    simp only [List.mem_filter, decide_eq_true_eq] at m; obtain ⟨⟨m, n⟩, g⟩ := m
    have k := (each x m).2.2; simp only [n, g, if_true, List.all_eq_true, decide_eq_true_eq] at k
    rw [kind m, ← show _ = W ⟨.weight, _, _⟩ l from same x (List.mem_filter.2 ⟨List.mem_filter.2 ⟨(List.mem_filter.1 m).1, g⟩, (List.mem_filter.1 m).2⟩) l hl, (own m).1, ← kind m]
    exact (own m).2 (fun l => least (U w) x.n l = least (U P.r.entry) x.n l) (fun e he h => congrArg ZMod.valMinAbs (((h w).trans (congrArg List.sum (List.map_congr_left fun t i =>
      congrArg (_ * ·) (sumOver_congr _ he fun y hy _ => k t i ▸ Estates.fixed_val fix hy _)))).trans (h _).symm)) l hl
  have unit {n : ℤ} (s : 2 * |n| < prime) (d : prime ∣ n) : n = 0 := Int.eq_zero_of_abs_lt_dvd d (by omega)
  have prime' : Prime prime := pr ▸ Nat.prime_iff_prime_int.1 Big.prime
  have cover (i) (m : i ∈ items) (e) (he : Ok e) (hl : List.Forall₂ (· ≤ ·) (i.head.map (Aff.val e)) (tops i.x.axes)) (n : W i.x.n (i.head.map (Aff.val e)) ≠ 0) (f : i.s.fs = P.kept i.t.fs) :
      sumOver i.t.bound (prodF (fun _ l => (P.r.entry l : ZMod p)) 0 i.s.fs) e = 1 := by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem m; have c := (places (i, k) (List.mem_zipIdx_iff_getElem?.2 hk)).2.2
    dsimp only at c; split_ifs at c with g; swap
    · obtain ⟨n, a, b, s⟩ := FewRows.keeps_ok c he; simpa [Term.val, le_antisymm b a, add_neg_eq_zero] using s
    simp only [Option.any_eq_true, List.all_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨d, hd, h, t⟩, -, c⟩ := c
    obtain ⟨u, j, x, hx, v, o⟩ : ∃ u ∈ reasons (absorbers once) (rules.zero.map (·.behind [])).flatten i.x, ∃ x, Ok x ∧ vals x u.1 = i.head.map (Aff.val e) ∧ u.2.Open W.weights x := by
      unfold reasons; split; swap
      · obtain ⟨q, a, b, r⟩ := idle _ (item m).1.1 g (item m).1.2 _ n; exact ⟨q.2, List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true b⟩), r⟩
      rename_i q a; obtain ⟨x, hx, v⟩ := Entry.spanned (of_decide_eq_true (List.find?_some a :)).2 hl
      refine ⟨_, .head _, x, hx, v, List.forall_mem_map.2 fun u j z => n ?_⟩
      obtain ⟨j, s⟩ := List.mem_filter.1 j; obtain ⟨s, s'⟩ := of_decide_eq_true s; obtain ⟨y, j', b⟩ := List.mem_filterMap.1 j
      split at b; swap; · cases b
      obtain ⟨⟨rfl, r, b'⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 b
      rw [World.weights, ← b'] at z
      rw [← v, ← affOf_vals, ← s', affOf_vals, ← s]; exact unit (small ..) (by simpa [Ex.val, z] using (hold x hx).zero _ j')
    have : prime ∣ (1 - Ex.leaf i.cover.n u.1).val (least (U w)) x := by
      have z := nil (c u j).2 x hx; have c := (c u j).1; generalize u.2 = gs at o z c
      induction gs with
      | nil => exact z
      | cons g gs ih => exact ih (fun _ m => o _ (.tail _ m)) ((prime'.dvd_or_dvd z).resolve_left fun y => o g (.head _) (by
          rw [val_inside gate (.leaf g.1 g.2) (c g (.head _)).2 (List.forall_mem_singleton.2 (c g (.head _)).1) hx] at y; rw [World.weights, ← (c g (.head _)).1]; exact unit (small ..) y)) fun _ m => c _ (.tail _ m)
    rw [← pr, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Ex.val_sub, Ex.val_leaf, v, least, show i.head.map (Aff.val e) = d.2.head.map (Aff.val e) by
      simpa [comp_def, tidyA_val] using congrArg (List.map (Aff.val e)) h.symm, reads w hd e he, t] at this
    rw [← sumOver_congr _ he fun y hy _ => f ▸ Estates.fixed_val fix hy _]; symm; simpa [Item.cover, Term.val, sub_eq_zero] using this
  have base : ∀ x ∈ (freed (proper laid)).filter (made ·.n = none), ∀ l, List.Forall₂ (· ≤ ·) l (tops x.axes) → least (U w) x.n l = W x.n l := fun x m l hl => by
    by_cases g : x.n.gate; · exact gate x (List.mem_filter.2 ⟨m, g⟩) l hl
    have k := (each x (List.mem_filter.1 m).1).2.2; simp only [of_decide_eq_true (List.mem_filter.1 m).2, g, if_false, decide_eq_true_eq, List.all_eq_true, Bool.false_eq_true] at k
    refine (own (List.mem_filter.1 m).1).2 (fun l => List.Forall₂ (· ≤ ·) l (tops x.axes) → least (U w) x.n l = W x.n l) (fun e he h hl => ?_) l hl hl
    have term (t) (j : t ∈ (x.opened p).terms) : t.val (fun _ l => (w l : ZMod p)) 0 e = (t.coef * digit ((x.opened p).terms.length = 2) t.coef (W x.n ((x.opened p).head.map (Aff.val e))) : ℤ) := by
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (k.1 t j)
      obtain ⟨r, i⟩ : ∃ r, ⟨x, (x.opened p).head, t, s, (x.opened p).terms.length = 2, r⟩ ∈ items := ⟨_, hi ▸ List.mem_flatten.2 ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨m, by simpa using g⟩), List.mem_filterMap.2 ⟨t, j, by rw [hs]; rfl⟩⟩⟩
      obtain ⟨n, hn⟩ := List.getElem?_of_mem i; have z := (List.mem_zipIdx_iff_getElem? (x := (_, n))).2 hn
      rw [Term.val, Int.cast_mul, sumOver_congr (g := fun y => (digit ((x.opened p).terms.length = 2) t.coef (W x.n ((x.opened p).head.map (Aff.val e))) : ZMod p) * prodF (fun _ l => (P.r.entry l : ZMod p)) 0 s.fs y) _ he fun y hy u => ?_, sumOver_mul]
      · by_cases o : W x.n ((x.opened p).head.map (Aff.val e)) = 0; · simp [o, digit]
        rw [cover _ i e he hl o (by unfold Estates.plot at hs; split at hs <;> cases hs; rfl), mul_one]
      rw [Estates.plot_val fix hy hs, mul_comm]
      refine mul_eq_mul_right_iff.2 ((em _).symm.imp_left fun o => congrArg _ ((put (_, n) (List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_map, hn]; rfl)) y hy o).trans ?_))
      simp only [hn, Option.elim, List.map_congr_left fun h i => Aff.congr h fun v j => u v ((places _ z).2.1 h i v j), if_pos hl]
    rw [least, h, sumT, List.map_congr_left term]; refine .trans (congrArg _ ?_) (least_cast (p := p) (pr ▸ small x.n _))
    generalize (x.opened p).terms = ts at k
    rcases ts with _ | ⟨t, _ | ⟨t', _ | _⟩⟩ <;> simp at k
    · simp [k.2, digit]
    rcases k.2 with k | k <;> simp [k, digit]
  refine ⟨fun l => w l, funext fun l => ?_, fun q m e he => ?_, fun x m l hl => ?_, fun e he x m => by_contra fun n => ?_⟩
  · refine ite_eq_left_iff.2 fun n => .symm (.trans (congrArg Int.cast ((em _).elim (fun o => (fix l o).trans (if_neg fun u => n ?_)) fun o => (rest l o).resolve_right (n ·.1))) Int.cast_zero)
    obtain ⟨_, _, rfl⟩ := List.length_eq_two.1 u.1; exact .cons (Nat.le_of_lt_succ (u.2.2.2.trans_le wide)) (.cons (u.2.2.1.trans high) .nil)
  · have rest' l (o : ¬ P.Owns 0 l) : w l = 0 ∨ ∃ k, P.Owns (k + 2) l ∧ ∀ q, items.toArray[k]?.any (·.keeps q) → q.1 ≤ w l ∧ w l ≤ q.2 := (rest l o).imp_right fun ⟨_, k, y, o, v⟩ => ⟨k, o, fun q s => by
      obtain ⟨i, hk, s⟩ := (Option.any_eq_true ..).1 s; rw [List.getElem?_toArray] at hk; obtain ⟨z, s⟩ := of_decide_eq_true s
      rw [v, hk, Option.elim]; split_ifs with u; swap; · exact z
      split_ifs at s with t; · simp only [digit, t, if_true]; omega
      obtain ⟨r, hr, s⟩ := (Option.any_eq_true ..).1 s; have := (item (List.mem_of_getElem? hk)).2 r hr y u; replace s := of_decide_eq_true s
      unfold digit at s ⊢; split_ifs at s ⊢ <;> first | omega | exact absurd ⟨‹_›, ‹_›⟩ t⟩
    refine (thrice_iff Defs.hold_empty (q := q.1) (Q := fun _ (s : ZMod p) => ∃ n : ℤ, q.2.1 ≤ n ∧ n ≤ q.2.2 ∧ s = n)).1 (fun e he => ?_) e ⟨he, by obtain ⟨_, -, k⟩ := List.mem_filterMap.1 m; obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; nofun⟩
    obtain c | ⟨-, c⟩ := tidy q m; swap
    · simp only [lone, decide_eq_true_eq, Option.any_eq_true, Option.bind_eq_some_iff, List.getElem?_toArray] at c
      obtain ⟨z, i, ⟨_, -, _, -, k⟩, s, r, u, c⟩ := c; replace k := List.mem_of_getElem? k; have j := item k
      refine (own j.1.1).2 (fun l => List.Forall₂ (· ≤ ·) l (tops i.x.axes) → _) (fun y _ h hl => ?_) _ (List.forall₂_refl _) (List.forall₂_refl _)
      have := j.2 r u _ hl; refine ⟨_, c.1.trans this.1, this.2.trans c.2, ?_⟩
      rw [← base _ (by
        simp only [← hi, itemsOf, List.mem_flatten, List.mem_map, exists_exists_and_eq_and, List.mem_filterMap, Option.map_eq_some_iff] at k
        obtain ⟨x, m, _, -, _, -, rfl⟩ := k; exact (List.mem_filter.1 m).1) _ hl, least, ZMod.coe_valMinAbs, h, s]
      exact sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun t a v b => by simp [z t a] at b
    simp only [closed, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at c
    rcases c with (c | c) | ⟨t, -, z, o, c⟩
    exacts [Estates.still_ok fix he.1 c, Estates.ranged_ok apart fix rest' he.1 c, by
      obtain ⟨n, a, b, s⟩ := Estates.ranged_ok apart fix rest' he.1 c; simp [Term.val] at s
      exact ⟨0, by simp [z], by simp [z], by rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp [sumT_perm o, Term.val, s]⟩]
  · rw [(own m).1, World.weights, ← kind m]
    cases k : made x.n; · exact base x (List.mem_filter.2 ⟨m, decide_eq_true k⟩) l hl
    have c := (each x m).2.2; simp only [k, Option.any_eq_true, decide_eq_true_eq, List.getElem?_toArray] at c
    obtain ⟨y, j, z, c⟩ := c; split at c; swap; · cases c
    simp only [decide_eq_true_eq, List.all_eq_true] at c
    obtain ⟨rfl, s, i, k⟩ := c; obtain ⟨e, he, rfl⟩ := Entry.spanned s hl
    have := dvd_sub (nil z e he) ((hold e he).zero _ (List.mem_of_getElem? j)); simp only [Ex.val, val_inside base _ i k he, add_sub_add_right_eq_sub] at this
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd this (by have := small x.n (vals e ‹_›); have := least_small pr (U w x.n (vals e ‹_›)); unfold least; grind))
  obtain ⟨k, o, y, j, rfl, u⟩ := free (x.map (Aff.val e)) fun z => n (by simp [z])
  have := Nat.mul_le_mul_left P.W ((x.getD 1 (num 0)).val_le he); have := Nat.mul_le_mul_left P.W ((x.getD 1 (num 0)).c_le e); have := Nat.mod_lt ((x.map (Aff.val e)).getD 0 0) pos
  rw [show (x.map (Aff.val e)).getD 1 0 = _ from List.getD_map x (num 0) (Aff.val e)] at u; have := (x.getD 1 (num 0)).val_le he; have := (x.getD 1 (num 0)).c_le e
  rw [Estates.pos, if_neg (by have := (zero x m).1; omega)] at u; have := ((zero x m).2 y j).resolve_left o; rw [Nat.mul_succ] at this; omega
end KL.Bridge
