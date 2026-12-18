-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeOnto.lean: one committed word holds any tensors on the layout's axes. -/
import KL.BridgeBlank
import KL.SpecLate
set_option linter.unusedSectionVars false
namespace KL.Bridge
open Finset Function _root_.KL.Even Spec Ends

def Entry.axes (x : Entry) : List Var := x.groups.mapIdx fun k g => ⟨volume (tops g) - 1, far + 2 + k⟩
/-- The weights that a layout names. -/
def freed (laid : List Entry) : List Entry := laid.filter fun x => x.n.kind = .weight ∧ x.n.key ≠ "unused"
def «twin» (n : Nm) : Nm := { n with kind := .data }
def twins (laid : List Entry) : Names := let all := ((freed laid).flatMap fun x => [x.n, «twin» x.n]).toArray; let key (n : Nm) := (n.kind == .data, n.layer, n.key)
  let at' : Std.HashMap _ ℕ := .ofList (all.toList.map key).zipIdx; ⟨all, fun n => at'.getD (key n) 0⟩
/-- Untrusted: each free tensor at its places. -/
def scatter (shape : List ℕ) (laid : List Entry) (word : List Term) (d : ℕ) : List Term := let N := twins laid
  let place (c : ℤ) (t : Term) : Term := ⟨c * t.coef, t.free.eraseDups ++ t.bound, t.fs.flatMap fun f => match f with
    | (.leaf i, [a, b]) => if i < far then [(.tie 0, [var (col shape), a]), (.tie 0, [var (row shape), b])] else [f] | f => [f]⟩
  (if d = 0 then [] else word.map (place d)) ++ (freed laid).flatMap fun x => x.body.map fun t => place 1 ⟨t.coef, t.bound, (.leaf (far + N.number («twin» x.n)), x.groups.map radix) :: t.fs⟩
def ontoFaults (m : ℕ) (shape : List ℕ) (laid : List Entry) (word : List Term) (d : ℕ) (zeros : List (List Aff)) (N : Names) (body : List Term) : List String :=
  let A : Stage := ⟨guide, m, N, [], laid, word, d, {}, {}, [], #[], {}⟩; let D := Defs.add {} wts ⟨none, [var (col shape), var (row shape)], body⟩
  let nil (D : Defs) (ts : List Term) : Bool := (((Eqn.opened keen m D ⟨none, [], ts⟩).opened keen m D).opened guide.trimming m D).terms = []
  need (shape.length = 2 ∧ (∀ i ∈ ids body, far ≤ i ∧ ∀ n ∈ N.all[i - far]?, n.kind = .data) ∧ (∀ t ∈ body, t.free ⊆ [col shape, row shape]) ∧ (∀ i ∈ ids word, i < far) ∧ nil D (⟨-d, [], []⟩ :: word) ∧ ∀ a ∈ zeros, nil D [one (.leaf wts, a)]) (fun _ => "the word") ++
  (par (fun x => need (x.axes.Nodup ∧ (lower m N (.leaf x.n (x.axes.map (.on [·])) - .leaf («twin» x.n) (x.axes.map (.on [·]))) []).any (nil (D.addAll (A.laidDef x.n).toList))) fun _ => s!"{x.n.layer}:{x.n.key}") (freed laid)).flatten
/-- The tensors are equal on the axes of all that the layout names. -/
def Agree (laid : List Entry) (a b : Tensors) : Prop := ∀ x ∈ freed laid, ∀ l, List.Forall₂ (· ≤ ·) l (tops x.axes) → a x.n.layer x.n.key l = b x.n.layer x.n.key l
/-- The rows hold any small tensors. -/
def Onto (p : ℕ) (shape : List ℕ) (laid : List Entry) (word : List Term) (d : ℕ) (zeros : List (List Aff)) : Prop := ∀ [Big p] (T : Tensors), (∀ i k l, 2 * |T i k l| < prime) → ∃ w : List ℕ → ZMod p, clip shape w = w ∧
    Agree laid (tensors .weight laid w) T ∧ ∀ e, Ok e → sumT (fun _ => w) e word 0 = d ∧ ∀ a ∈ zeros, w (a.map (Aff.val e)) = 0
def ontoBy (door : Door) (m : ℕ) (shape : List ℕ) (laid : List Entry) (word : List Term) (d : ℕ) (zeros : List (List Aff)) : List String :=
  door.spares (Onto m shape laid word d zeros) (ontoFaults m shape laid word d zeros (twins laid) (scatter shape laid word d))

variable {p : ℕ} [Big p]
theorem least_small (pr : (p : ℤ) = prime) (x : ZMod p) : 2 * |x.valMinAbs| < prime := by
  have := ZMod.valMinAbs_mem_Ioc x; rw [pr] at this; obtain ⟨a, b⟩ := this; norm_num [Spec.prime] at *; cases abs_cases x.valMinAbs <;> omega
theorem based_in {W : World} {D : Data} (small : ∀ n l, 2 * |W n l| < prime) (one : (D.map (·.1)).Nodup) (h : ∀ q ∈ D, q.1.kind = .data ∧ allIn q.2.1 fun l => |q.2.2 l| ≤ 2 ^ 126) : ∃ V, Spec.Based D V ∧ ∀ n, n.kind ≠ .data → V n = W n := by
  refine ⟨fun n l => if n.kind = .data then ((D.find? (·.1 = n)).map fun q => if In l q.2.1 then q.2.2 l else 0).getD 0 else W n l, ⟨fun n l => ?_, fun q m l hl => ?_⟩, fun n k => funext fun _ => if_neg k⟩
  · split_ifs; swap; · exact small ..
    cases f : D.find? (·.1 = n) <;> simp only [Option.map, Option.getD, prime_val]; · decide
    split_ifs with c; exacts [by have := of_decide_eq_true (allIn_at (h _ (List.mem_of_find?_eq_some f)).2 c); omega, by decide]
  · obtain ⟨q', f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun x => x.1 = q.1).2 ⟨q, m, by simp⟩)
    obtain rfl : q' = q := List.inj_on_of_nodup_map one (List.mem_of_find?_eq_some f) m (by simpa using List.find?_some f)
    simp [(h _ m).1, f, show In l q'.2.1 from hl]
theorem onto_ok {shape laid word d zeros N body} (pr : (p : ℤ) = prime) (c : ontoFaults p shape laid word d zeros N body = []) (T : Tensors) (small : ∀ i k l, 2 * |T i k l| < prime) : ∃ w : List ℕ → ZMod p, clip shape w = w ∧
    Agree laid (tensors .weight laid w) T ∧ ∀ e, Ok e → sumT (fun _ => w) e word 0 = d ∧ ∀ a ∈ zeros, w (a.map (Aff.val e)) = 0 := by
  simp only [ontoFaults, List.append_eq_nil_iff, par_eq, List.flatten_eq_nil_iff, List.forall_mem_map, need_nil, decide_eq_true_eq, Option.any_eq_true] at c
  obtain ⟨⟨len, high, free, lw, cw, cz⟩, c⟩ := c
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 len
  let A : Stage := ⟨guide, p, N, (freed laid).map fun x => («twin» x.n, [], T x.n.layer x.n.key), laid, word, d, {}, {}, [], #[], {}⟩
  let w : List ℕ → ZMod p := clip [a, b] fun l => sumT (plus N (values A [] (fun _ => 0) fun _ => 0) fun _ => 0) (envAt [col [a, b], row [a, b]] l) body 0
  set U := values A [] (fun _ => 0) fun _ => w
  have hD := Defs.hold_empty.add (σ := plus N U fun _ => w) (i := 0) (id := wts) (d := ⟨.none, [var (col [a, b]), var (row [a, b])], body⟩) fun e he => by
    rw [plus_low (show wts < far by decide)]
    refine (if_pos (show In [_, _] [a, b] from .cons ((val_var _ _).trans_le (he.1 (col [a, b]))) (.cons ((val_var _ _).trans_le (he.1 (row [a, b]))) .nil))).trans ?_
    refine sumT_congr _ (fun j m => ?_) (fun _ _ => rfl) fun t m v hv => by simpa using envAt_map e (free t m hv)
    obtain ⟨u, v⟩ := high j m
    simp only [plus, if_neg (not_lt.2 u)]; cases k : N.all[j - far]?; exacts [rfl, by simp [U, values, v _ k, A]]
  have nil {D ts} (hD : D.Hold (plus N U fun _ => w) 0) (h : (((Eqn.opened keen p D ⟨.none, [], ts⟩).opened keen p D).opened guide.trimming p D).terms = []) (e) (he : Ok e) : sumT (plus N U fun _ => w) e ts 0 = 0 := (Eqn.opened_iff (q := ⟨.none, [], ts⟩) hD).1 ((Eqn.opened_iff hD).1 ((Eqn.opened_iff hD).1 (nil_of_terms h))) e ⟨he, nofun⟩
  refine ⟨w, funext fun l => by unfold w clip; split_ifs <;> rfl, fun x m l hl => ?_, fun e he => ⟨?_, fun x m => ?_⟩⟩
  · obtain ⟨nd, ts, y, z⟩ := c x m; obtain ⟨e, he, rfl⟩ := exists_env nd hl
    have := nil (hD.addAll (fun q m => laid_all (A := A) (fun _ _ => rfl) [x.n] q (List.mem_filterMap.2 ⟨_, .head _, Option.mem_toList.1 m⟩))) z e he
    have k : x.n.kind = .weight := (of_decide_eq_true (List.mem_filter.1 m).2).1
    have v : datum A.data («twin» x.n) = T x.n.layer x.n.key := by
      obtain ⟨q, u⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨_, List.mem_map_of_mem (f := fun x : Entry => («twin» x.n, ([] : List ℕ), T x.n.layer x.n.key)) m, beq_self_eq_true _⟩)
      obtain ⟨x', -, r⟩ := List.mem_map.1 (show («twin» x.n, q) ∈ _ from let ⟨_, _, a, _⟩ := List.lookup_eq_some_iff.1 u; a ▸ List.mem_append_right _ (.head _)); obtain ⟨a, rfl⟩ := Prod.mk.inj r
      rw [datum, u, show x.n.layer = x'.n.layer from (congrArg Nm.layer a :).symm, show x.n.key = x'.n.key from (congrArg Nm.key a :).symm]; rfl
    rw [lower_val _ e y, sumT_nil, add_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, pr, Ex.val_sub] at this
    have s : least U («twin» x.n) (x.axes.map e) = T x.n.layer x.n.key (x.axes.map e) := by
      change ((datum A.data («twin» x.n) _ : ℤ) : ZMod p).valMinAbs = _
      have := small x.n.layer x.n.key (x.axes.map e); rw [v]; exact (ZMod.valMinAbs_spec ..).2 ⟨rfl, by rw [pr]; cases abs_cases (T x.n.layer x.n.key (x.axes.map e)) <;> constructor <;> omega⟩
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (show prime ∣ least U ⟨.weight, _, _⟩ _ - _ by simpa [vals, comp_def, s, ← k] using this) ?_)
    have := small x.n.layer x.n.key (x.axes.map e); have := ZMod.valMinAbs_mem_Ioc (U ⟨.weight, x.n.layer, x.n.key⟩ (x.axes.map e)); rw [pr] at this
    obtain ⟨a, b⟩ := this; change |(U ⟨.weight, _, _⟩ _).valMinAbs - _| < _; rw [abs_lt]; cases abs_cases (T x.n.layer x.n.key (x.axes.map e)) <;> omega
  · have := nil hD cw e he
    rw [sumT_cons, sumT_congr (σ' := fun _ => w) _ (fun j m => plus_low (lw j m)) (fun _ _ => rfl) fun _ _ _ _ => rfl] at this
    symm; simpa [neg_add_eq_zero] using this
  · simpa [Head.val, plus_low (show wts < far by decide)] using nil hD (cz x m) e he

/-! ## Rules that read weights within these axes -/
def onAxes (all : List Entry) (n : Nm) (ixs : List Ix) : Bool := n.kind ≠ .weight ∨ ∃ x ∈ all, x.n = n ∧ List.Forall₂ (· ≤ ·) (ixs.map Ix.top) (tops x.axes)
def insideEx (all : List Entry) : Ex → Bool
  | .leaf n ixs => onAxes all n ixs
  | .add a b | .mul a b => insideEx all a && insideEx all b
  | .sum _ a => insideEx all a
  | _ => true
def withinAxes (laid : List Entry) (R : Rules) (sets : List Among) : Bool := let all := freed laid
  R.zero.all (insideEx all) ∧ R.bits.all (·.1.table.kind ≠ .weight) ∧ R.within.all (fun q => onAxes all q.1 q.2.1) ∧ sets.all fun q => onAxes all ⟨.weight, q.layer, q.key⟩ (q.ixs ++ [.num 3])
theorem agree_passes {laid R sets D a b} (c : withinAxes laid R sets) (h : Agree laid a b) (small : ∀ i k l, 2 * |a i k l| < prime) (hD : ∀ q ∈ D, q.1.kind = .data) (s : ∀ q ∈ sets, q.Holds b) : R.Passes D b → R.Passes D a ∧ ∀ q ∈ sets, q.Holds a := by
  rintro ⟨W, B, rfl, H⟩
  simp only [withinAxes, decide_eq_true_eq, List.all_eq_true] at c
  let V : World := fun n => if n.kind = .weight then a n.layer n.key else W n
  have at' {n ixs l} (u : onAxes (freed laid) n ixs) (v : List.Forall₂ (· ≤ ·) (ixs.map Ix.top) = List.Forall₂ (· ≤ ·) (ixs.map Ix.top) → ∀ s, List.Forall₂ (· ≤ ·) (ixs.map Ix.top) s → List.Forall₂ (· ≤ ·) l s) : V n l = W n l := by
    by_cases k : n.kind = .weight; swap; · simp [V, k]
    obtain ⟨x, m, rfl, y⟩ := (of_decide_eq_true u).resolve_left (not_not.2 k)
    simp only [V, k, if_true]; rw [h x m l (v rfl _ y), World.weights, ← k]
  have ex : ∀ (x : Ex) e, insideEx (freed laid) x → Ok e → x.val V e = x.val W e := fun x => by
    induction x with
    | leaf n ixs => exact fun e u he => at' u fun _ _ => vals_le he
    | add x y p q | mul x y p q => intro e u he; simp only [insideEx, Bool.and_eq_true] at u; simp only [Ex.val, p e u.1 he, q e u.2 he]
    | sum v x p => exact fun e u he => sum_congr rfl fun i m => p _ u (he.update (Nat.le_of_lt_succ (mem_range.1 m)))
    | _ => exact fun _ _ _ => rfl
  refine ⟨⟨V, ⟨fun n l => by unfold V; split; exacts [small .., B.small ..], fun q m l hl => by simp only [V, hD q m, reduceCtorEq, if_false]; exact B.data q m l hl⟩, rfl, fun e he =>
    ⟨fun x m => ex x e (c.1 x m) he ▸ (H e he).zero x m, fun q m => by simpa only [Cell.bits, V, if_neg (c.2.1 q m)] using (H e he).bits q m, fun q m => at' (c.2.2.1 q m) (fun _ _ => vals_le he) ▸ (H e he).within q m⟩⟩, fun q m e he => ?_⟩
  obtain ⟨x, u, v, y⟩ := s q m e he
  refine ⟨x, u, v, fun j l => (at' (n := ⟨.weight, q.layer, q.key⟩) (c.2.2.2 q m) fun _ s z => ?_).trans (y j l)⟩
  have := vals_le he (ixs := q.ixs ++ [.num 3]) z
  rw [vals_append, ← List.forall₂_reverse_iff, List.reverse_append] at this; rw [← List.forall₂_reverse_iff, List.reverse_append]
  generalize s.reverse = s at this ⊢; cases this with | cons p q => exact .cons (le_trans (Nat.le_of_lt_succ l) p) q
theorem ontoBy_ok {door shape laid word d zeros} (pr : (p : ℤ) = prime) (c : ontoBy door p shape laid word d zeros = []) : Onto p shape laid word d zeros :=
  (Door.spares_nil.1 c).elim (·.2) fun c T => onto_ok pr c.2 T
end KL.Bridge
