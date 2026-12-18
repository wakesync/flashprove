-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowWideSkeleton.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowWideWorld
import KL.AllowLayers
import KL.AllowClassKind
import KL.BroadPass
/-! The wide family's one-time rules have advice if their inequalities hold at the live sizes. -/
set_option linter.unusedSectionVars false
namespace Allow.WideEq
open KL KL.Spec KL.Ints KL.Broad Finset Function Allow.WideRooms
open KL.Nemotron (each vals_each)
open Llama (pA cA member)
open Sized (channel dense group told capped)
/-- The kernel's computation, for short and long requests. -/
elab "reaches" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some d := (← Lean.getLCtx).findDecl? fun d => if d.type.isConstOf ``Reach then some d else none | throwError "no reach"
  let #[s] ← g.cases d.fvarId | throwError "no fields"
  return (← s.mvarId.cases s.fields[0]!.fvarId!).toList.map (·.mvarId)
macro "kinds" : tactic => `(tactic| (reaches <;> computes))
/-- The same without the class, which these rules don't read: a kernel computes numbers fast in closed terms only. -/
elab "unclassed" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some d := (← Lean.getLCtx).findDecl? fun d => if d.type.isConstOf ``Menu.Depth then some d else none | return [g]
  let t ← Lean.instantiateMVars (← g.getType)
  let closed := t.replaceFVar d.toExpr (Lean.mkApp (Lean.mkConst ``Menu.Depth.mk) (Lean.mkConst ``Menu.Grade.plain))
  let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar closed
  g.assign (← Lean.Meta.mkExpectedTypeHint (← Lean.Meta.mkExpectedTypeHint m closed) t)
  return [m.mvarId!]
macro "closedKinds" : tactic => `(tactic| (reaches <;> unclassed <;> refine of_decide_eq_true ?_ <;> computes))
attribute [local instance] Llama.Dial.plain
variable [Reach] [Menu.Depth]
variable {U : World} {i : ℕ} {e : Env}
def sw (g : Ex) (q : Room) : Room := { q with a := g * q.a }
structure Lines where
  (key cap : String) (G : List (List ℤ)) (axes : List Var)
section
variable [Z : Shape] (i)
def Lines.room (x : Lines) : Room := let y := held i (x.key ++ "/ints_gauge") (each (x.axes ++ [gaugeAxis x.G.length, channel]))
  ⟨x.key ++ "/limbs0", x.axes, 7, wordOf i x.cap - (y * y).sums [gaugeAxis x.G.length, channel]⟩
def Lines.rule (x : Lines) : Ex := (capped i 1 x.cap x.G x.axes x.key).zero.headD 0
def blockLines : List Lines := ["q", "k", "v"].map (⟨·, "words/cap", gaugeFinest, Q⟩) ++ ["gate", "up"].map (⟨·, "words/inner_cap", gaugeFine, [dense, member]⟩)
def routedLines : List Lines := ["routed_gate", "routed_up"].map (⟨·, "words/inner_cap", gaugeFine, [expert, group, member]⟩)
def firstRooms : List Room := firsts.flatMap fun r => let x := weight i r.key (each r.axes); [⟨r.key ++ "/limbs0", r.axes, 4, x - .num r.least⟩, ⟨r.key ++ "/limbs1", r.axes, 4, .num r.most - x⟩]
def inBlockRooms : List Room := firstRooms i ++ blockLines.map (·.room i) ++ blockRooms i
def blockZeros : List Ex := (.sum angles (wordAt i "pick" [angles]) + single i "still" - 1) :: curveZeros i "" dense
def gauges (xs : List Lines) : Rules := { zero := xs.map (·.rule i) }
end
def hard (key : String) : Bool := key ∈ ["outer/longest", "q/over", "q/under", "k/over", "k/under", "first_k/limbs0", "first_k/limbs1", "first_v/limbs0", "first_v/limbs1"] ++
  ["", "routed_"].flatMap fun h => ["curve/up", "curve/grain", "curve/far", "curve/over", "curve/under"].map (h ++ ·)
/-- No slack is negative, and those that intervals don't bound fit their limbs. -/
def Fine (U : World) (qs : List Room) : Prop := ∀ q ∈ qs, ∀ e, Ok e → 0 ≤ q.a.val U e ∧ (hard q.key → q.a.val U e < 128 ^ q.limbs)
def Zeros (U : World) (l : List Ex) : Prop := ∀ a ∈ l, ∀ e, Ok e → a.val U e = 0
def bare : Masks := ⟨[], 1, fun _ => false⟩
def tieZeros (i : ℕ) : List Ex := if i = 0 then (ties 0).zero else normedKinds.flatMap fun k => [inBlock i k, switch i k * single i ("plain_" ++ k)]
section
attribute [local instance] rooms
def copies (i : ℕ) : List (Masks × Room) := let c key us n (more : Ex) : Room := ⟨key ++ "/copy", us, n, weight i ("words/" ++ key) (each us) + more⟩
  (under (part i) 1, c "routed_silu" [group, three, planeAxis] 4 (pow2 24)) ::
  (c "silu" [dense, three, planeAxis] 4 (pow2 24) :: ["q", "k"].flatMap fun k => [c k [hA, Wide.yA, cA] 3 0, c (k ++ "_weights") Q 4 0, c (k ++ "_least") Q 3 0]).map (under (whole i) 1, ·)
def tested (i : ℕ) : List (Masks × Room) := (bounds i).map (under (whole i) 1, sw (awake i) ·) ++ if i = 0 then [] else
  (inBlockRooms i).map (under (whole i) (awake i), ·) ++ [secondLine i].map (under (whole i) (switch i "o"), sw (awake i) ·) ++
  [routedLine i].map (under (part i) (switch i "experts"), sw (awake i) ·) ++ (routedLines.map (·.room i)).map (under (part i) (switch i "experts"), ·) ++
  (shareRooms i).map (under (part i) 1, sw (switch i "experts") ·) ++ normedKinds.flatMap fun k => (normRooms i k).map (bare, sw (switch i k) ·)
def items (i : ℕ) := tested i ++ if i = 0 then [] else copies i
def remaining (i : ℕ) : Rules := .all ([{ zero := tieZeros i }, .all ((Broad.singles i).map (told i)), .all ((ranges i).map (·.rules i))] ++ if i = 0 then [] else
  [(under (whole i) (awake i)).rules { zero := blockZeros i }, (under (part i) (switch i "experts")).rules { zero := flatZeros i }, { within := (heads i).map (·.limbs i) }])
def table (i : ℕ) : Allow.WideRooms.Table := ([0, i].flatMap (fun j => (ranges j).map fun r => (⟨.weight, j, r.key⟩, tops r.axes, r.least, r.most)) ++
  (Menu.wide :: family.masks 0 ++ family.masks i).map (fun m => (m.name, [m.axis.top], 0, 1)) ++ (Menu.numbers.take 5).map (fun q => (⟨.weight, 0, "model/" ++ q.1⟩, [0], 0, 2 ^ q.2 - 1)) ++
  (family.lead i :: if i = 0 then [] else "experts" :: normedKinds).map (fun k => (⟨.weight, i, "mask/wide/" ++ k⟩, [0], 0, 1)),
  (Broad.singles i).map fun q => (wordOf i ("words/" ++ q.1), 0, 2 ^ q.2 - 1))
def easy (i : ℕ) (x : Masks × Room) : Bool := x.1.fine x.2.a && (hard x.2.key || (interval (table i) (x.1.sums x.2.a)).2 < 128 ^ x.2.limbs)
def keys : List String := (items 0 ++ items 1).map (·.2.key)
def plainZeros (K : Masks) (l : List Ex) : Bool := K.takes { zero := l } && l.all fun | .add a _ => (K.head a).isNone | _ => true
def hasGauges (K : Masks) (i : ℕ) (xs : List Lines) : Bool := K.takes (gauges i xs) && sub (K.rules (gauges i xs)) (defRules i (onceAt i))
theorem ok_one : Allow.WideRooms.ok keys 1 (items 1) := by closedKinds
theorem sub_one : sub (onceAt 1) (.all (remaining 1 :: defRules 1 (onceAt 1) :: (items 1).map (rulesOf 1))) := by closedKinds
theorem defs_one : (defsOf (onceAt 1)).all fun d => d.1 ∉ keys && d.1 ∉ rootKeys && d.2.2.free.all (· ∈ d.2.1) && d.2.2.names.all (·.kind = .weight) := by closedKinds
theorem splits_one : splits keys 1 (onceAt 1) (items 1) (remaining 1) := by
  simp only [splits, Bool.and_eq_true]
  exact ⟨⟨⟨⟨ok_one, sub_one⟩, by closedKinds⟩, by closedKinds⟩, defs_one⟩
theorem table_eq (j) : table (j + 1) = Allow.Layers.table j (table 1) := by kinds
/-- What the tests by intervals read of a room. -/
def tests (x : Masks × Room) : String × ℕ × Ex := (x.2.key, x.2.limbs, x.1.sums x.2.a)
theorem tests_at {j} {l l' : List (Masks × Room)} (P : String → ℕ → ℤ × ℤ → Prop) (e : l'.map tests = l.map fun x => (x.2.key, x.2.limbs, Allow.Layers.ex j (x.1.sums x.2.a)))
    (h : ∀ x ∈ l, P x.2.key x.2.limbs (interval (table 1) (x.1.sums x.2.a))) : ∀ x ∈ l', P x.2.key x.2.limbs (interval (table (j + 1)) (x.1.sums x.2.a)) := fun x m => by
  obtain ⟨y, k, q⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := tests) m)
  simp only [tests, Prod.mk.injEq] at q
  rw [← q.1, ← q.2.1, ← q.2.2, table_eq, Allow.Layers.interval_eq]; exact h y k
theorem checked : ∀ i, splits keys i (onceAt i) (items i) (remaining i) ∧ (tested i).all (easy i) ∧ (∀ r ∈ ranges i, r.limbs = 0) ∧ (i ≠ 0 →
    (∀ x ∈ copies i, let r := interval (table i) (x.1.sums x.2.a); 0 ≤ r.1 ∧ r.2 < 128 ^ x.2.limbs) ∧
    (plainZeros (under (whole i) (awake i)) (blockZeros i) && plainZeros (under (part i) (switch i "experts")) (flatZeros i) &&
    hasGauges (under (whole i) (awake i)) i blockLines && hasGauges (under (part i) (switch i "experts")) i routedLines)) := by
  rintro (_ | j)
  · exact ⟨by closedKinds, by closedKinds, by closedKinds, nofun⟩
  have e : defRules (j + 1) (onceAt (j + 1)) = Allow.Layers.rules j (defRules 1 (onceAt 1)) := by kinds
  refine ⟨Allow.Layers.wide_splits splits_one (by kinds) (by kinds) (by kinds) (by kinds), List.all_eq_true.2 fun x m => ?_, fun r m => ?_,
    fun _ => ⟨tests_at (l := copies 1) (fun _ n r => 0 ≤ r.1 ∧ r.2 < 128 ^ n) (by kinds) (by closedKinds), ?_⟩⟩
  · exact Bool.and_eq_true_iff.2 ⟨List.all_eq_true.1 (by kinds : (tested (j + 1)).all (fun x => x.1.fine x.2.a) = true) x m,
      tests_at (l := tested 1) (fun k n r => (hard k || decide (r.2 < 128 ^ n)) = true) (by kinds) (by closedKinds) x m⟩
  · exact of_decide_eq_true (List.all_eq_true.1 (by kinds : (ranges (j + 1)).all (·.limbs = 0) = true) r m)
  · simp only [hasGauges, Bool.and_eq_true]
    exact ⟨⟨⟨by kinds, by kinds⟩, by kinds, Allow.Layers.wide_sub (R := (under (whole 1) (awake 1)).rules (gauges 1 blockLines)) (by closedKinds) (by kinds) e⟩,
      by kinds, Allow.Layers.wide_sub (R := (under (part 1) (switch 1 "experts")).rules (gauges 1 routedLines)) (by closedKinds) (by kinds) e⟩
end
/-- Two of the tests that the verifier runs on the files. -/
class Served : Prop where
  fits : ∃ B, Broad.fits B
  tame : Broad.tame
theorem fits_ok [s : Served] : Broad.fits s.fits.choose := s.fits.choose_spec
theorem tame_ok [Served] : Broad.tame := Served.tame
theorem natural_more (Z : Shape) (i) : let a := (under (whole (i + 1)) 0).sized (Z.top Z.n); let b := (under (part (i + 1)) 0).sized (Z.top Z.r)
    (@inBlockRooms (i + 1) rooms).map (.to a) = inBlockRooms (i + 1) ∧ (@blockZeros (i + 1) rooms).map (.to a) = blockZeros (i + 1) ∧
    (@gauges (i + 1) rooms (@blockLines rooms)).to a = gauges (i + 1) blockLines ∧ (@gauges (i + 1) rooms (@routedLines rooms)).to b = gauges (i + 1) routedLines ∧
    ((@routedLines rooms).map (@Lines.room (i + 1) rooms)).map (.to b) = routedLines.map (·.room (i + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> computes
/-- The ranges and single numbers of a layer. -/
structure Basic (U : World) (i : ℕ) : Prop where
  told : ∀ q ∈ Broad.singles i, (told i q).Hold U
  ranges : ∀ r ∈ @ranges _ i rooms, r.Holds (U.weights i)
theorem table_holds (b : Based boundData U) (T : family.Tidy U.weights) (hi : i ≤ Menu.layers) (h0 : Basic U 0) (h : Basic U i) : (table i).Holds U := by
  have one {l : List ℕ} (hl : List.Forall₂ (· ≤ ·) l [0]) : l = [0] := by obtain _ | ⟨p, _ | _⟩ := hl; rw [Nat.le_zero.1 p]
  refine ⟨?_, List.forall_mem_map.2 fun q m e => ?_⟩
  · simp only [table, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap]
    refine ⟨⟨⟨fun j m => by rcases List.mem_pair.1 m with rfl | rfl; exacts [h0.ranges, h.ranges], ?_⟩, fun q m l hl => ?_⟩, fun k m l hl => ?_⟩
    · have k (m : Menu.Mask) (r : m.Runs U.weights) l (hl : List.Forall₂ (· ≤ ·) l [m.axis.top]) : 0 ≤ U m.name l ∧ U m.name l ≤ 1 := by
        obtain _ | ⟨p, _ | _⟩ := hl; rw [show U m.name _ = _ from r.2 _ p]; split <;> simp
      exact ⟨List.forall_mem_cons.2 ⟨k _ T.width.1, fun m u => k m (T.masks 0 (Nat.zero_le _) m u)⟩, fun m u => k m (T.masks i hi m u)⟩
    · rw [one hl]; exact (T.words q (List.mem_of_mem_take m)).imp_right Int.le_sub_one_of_lt
    · rw [one hl]; change 0 ≤ family.on i U.weights k ∧ family.on i U.weights k ≤ 1
      rcases List.mem_cons.1 m with rfl | m; · have := T.lead i hi; omega
      split_ifs at m with z; · cases m
      have a := (kind T hi z).2.2
      rcases List.mem_cons.1 m with rfl | m; exacts [by have := a.1; omega, by have := a.2.2 k m; omega]
  · rw [val_wordOf]; exact (Sized.told_word b (h.told q m) (by revert q; unfold Broad.singles; split_ifs <;> decide)).imp_right Int.le_sub_one_of_lt
/-- What is left of a layer's rules, given the gauged lines. -/
structure Plain (U : World) (i : ℕ) (Z : Shape) : Prop where
  ties : Zeros U (tieZeros i)
  bounds : family.on i U.weights (family.lead i) = 1 → Fine U (bounds i)
  block : i ≠ 0 → family.on i U.weights (family.lead i) = 1 → (gauges i blockLines).Hold U → Fine U (inBlockRooms i) ∧ Zeros U (blockZeros i)
  second : i ≠ 0 → family.on i U.weights "o" = 1 → Fine U [secondLine i]
  routed : i ≠ 0 → family.on i U.weights "experts" = 1 → (gauges i routedLines).Hold U → Fine U [routedLine i] ∧ Fine U (routedLines.map (·.room i)) ∧ Fine U (shareRooms i) ∧ Zeros U (flatZeros i)
  normed : i ≠ 0 → ∀ k ∈ normedKinds, family.on i U.weights k = 1 → Fine U (normRooms i k)
theorem to_id : ∀ a : Ex, a.to (fun v => v) = a := by
  intro a; induction a with
  | num => rfl
  | leaf n ixs => simp only [Ex.to]; congr 1; exact (List.map_congr_left fun x _ => by cases x <;> simp [Ix.to]).trans (List.map_id _)
  | tie => simp [Ex.to, Aff.to]
  | add a b p q | mul a b p q => simp only [Ex.to, p, q]
  | sum v a p => simp only [Ex.to, p]
attribute [local irreducible] Menu.Mask.live
theorem format_of {T root : Tensors} (tidy : family.Tidy T) (small : ∀ i k l, 2 * |T i k l| < prime)
    (h : ∀ U, Ready T root (Menu.layers + 1) onceAt U → ∀ i ≤ Menu.layers, Basic U i ∧ @Plain _ _ U i (shape i U.weights)) : family.Format T := by
  refine passes (n := Menu.layers + 1) (root := root) (keys := keys) (xs := items) (others := remaining) small (fun i _ => (checked i).1) fun U r i lt => ?_
  have hi : i ≤ Menu.layers := by omega
  obtain ⟨B, P⟩ := h U r i hi; have b := r.based
  obtain rfl := r.weights
  have iv (a : Ex) {e} := interval_ok b (table_holds b tidy hi (h U r 0 (by omega)).1 B) a (e := e)
  obtain ⟨-, ez, lim, rest⟩ := checked i
  have lead : family.on i U.weights (family.lead i) = 0 ∨ family.on i U.weights (family.lead i) = 1 := (tidy.lead i hi).imp_right (·.1)
  have live {K : Masks} {n} {qs : List Room} (L : K.Lives n U) (f : Fine U (qs.map (.to (K.sized n)))) {q} (m : q ∈ qs) :
      (easy i (K, q) → Good K q U) ∧ ∀ k, family.on i U.weights k = 1 → easy i (K, sw (switch i k) q) → Good K (sw (switch i k) q) U := by
    have f := f _ (List.mem_map_of_mem m)
    have go (p : Room) (kk : p.key = q.key) (ll : p.limbs = q.limbs) (v : ∀ e, (p.a.to (K.sized n)).val U e = (q.a.to (K.sized n)).val U e) (z : easy i (K, p)) : Good K p U := by
      simp only [easy, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at z
      exact .live L z.1 (fun e he => v e ▸ (f e he).1) (z.2.symm.imp (fun x e he => (iv _ he).2.trans_lt x) fun x e he => by rw [v, ll]; exact (f e he).2 (kk ▸ x :))
    exact ⟨go q rfl rfl fun _ => rfl, fun k u => go _ rfl rfl fun e => by change family.on i U.weights k * _ = _; rw [u, one_mul]⟩
  have zero {K q k} (u : family.on i U.weights k = 0) : Good K (sw (switch i k) q) U := .zero fun _ => u
  have off {ms q k} (u : family.on i U.weights k = 0) : Good (under ms (switch i k)) q U := .off fun _ => u
  have zs {ms k l} (p : plainZeros (under ms (switch i k)) l) (u : family.on i U.weights k = 0 ∨ family.on i U.weights k = 1 ∧ ∃ n, (under ms (switch i k)).Lives n U ∧ Zeros U (l.map (.to ((under ms 0).sized n)))) :
      ((under ms (switch i k)).rules { zero := l }).Hold U := by
    simp only [plainZeros, Bool.and_eq_true, List.all_eq_true] at p
    have no {P : Nm × List Ix → Prop} a b (m : Ex.add a b ∈ l) q (x : q ∈ (under ms (switch i k)).head a) : P q := by have := p.2 _ m; simp_all
    rcases u with u | ⟨u, n, L, z⟩
    exacts [Masks.hold_off (K := under ms (switch i k)) (W := U) (fun _ _ => u) no nofun nofun, Masks.hold_back L (fun _ _ => u) p.1 (fun e he => ⟨fun a m => by rw [z a m e he]; exact dvd_zero _, nofun, nofun⟩) no nofun nofun]
  have first : ∀ R ∈ [({ zero := tieZeros i } : Rules), .all ((Broad.singles i).map (told i)), .all ((@ranges _ i rooms).map (·.rules i))], R.Hold U := by
    simp only [List.forall_mem_cons]
    refine ⟨fun e he => ⟨fun a m => by rw [P.ties a m e he]; exact dvd_zero _, nofun, nofun⟩, .all (List.forall_mem_map.2 B.told), .all (List.forall_mem_map.2 fun r m e he => ?_), nofun⟩
    simp only [Range.rules, lim r m, if_true]
    exact ⟨nofun, nofun, List.forall_mem_singleton.2 (by rw [vals_each]; exact B.ranges r m _ (Ok.tops he _))⟩
  have bound q (m : q ∈ @bounds _ i rooms) (z : easy i (under (whole i) 1, sw (awake i) q)) : Good (under (whole i) 1) (sw (awake i) q) U := lead.elim zero fun u =>
    (live (whole_lives tidy hi u 1) (by have := P.bounds u; rwa [← (natural_rooms (shape i U.weights) i).1] at this) m).2 _ u z
  rw [List.all_eq_true] at ez
  obtain _ | j := i
  · exact ⟨fun x m => by
      have m : x ∈ tested 0 := by simpa [items] using m
      have z := ez x m
      obtain ⟨q, m', rfl⟩ := List.mem_map.1 ((List.mem_append.1 m).resolve_right nofun)
      exact bound q m' z, .all (List.forall_mem_append.2 ⟨first, nofun⟩)⟩
  have h0 := Nat.succ_ne_zero j
  obtain ⟨cp, rest⟩ := rest h0
  simp only [hasGauges, Bool.and_eq_true] at rest
  obtain ⟨⟨⟨z1, z2⟩, g1⟩, g2⟩ := rest
  obtain ⟨n1, n2, n3, n4, n5⟩ := natural_more (shape (j + 1) U.weights) j
  have n6 := (natural_rooms (shape (j + 1) U.weights) j).2.2.1.2; obtain ⟨n7, n8⟩ := (natural_rooms (shape (j + 1) U.weights) (j + 1)).2.2.2
  obtain ⟨n8, n9⟩ := List.cons.inj n8
  have block u := P.block h0 u (n3 ▸ Masks.hold (whole_lives tidy hi u (awake (j + 1))) (fun _ _ => u) g1.1 (hold_sub g1.2 (r.defs _ lt)))
  have routed u := P.routed h0 u (n4 ▸ Masks.hold (part_lives tidy hi h0 u (switch (j + 1) "experts")) (fun _ _ => u) g2.1 (hold_sub g2.2 (r.defs _ lt)))
  rw [← n1, ← n2] at block; rw [← n5, ← n7, ← n9, ← n8] at routed
  obtain ⟨ex, -, ns⟩ := (kind tidy hi h0).2.2
  refine ⟨List.forall_mem_append.2 ⟨?_, fun x m e he => .inr ⟨(cp x m).1.trans (iv _ he).1, (iv _ he).2.trans_lt (cp x m).2⟩⟩, .all (List.forall_mem_append.2 ⟨first, ?_⟩)⟩
  · suffices k : ∀ x ∈ tested (j + 1), easy (j + 1) x → Good x.1 x.2 U from fun x m => k x m (ez x m)
    rw [tested, if_neg h0]
    simp only [List.forall_mem_append, List.forall_mem_flatMap]
    refine ⟨List.forall_mem_map.2 bound, ⟨⟨⟨⟨List.forall_mem_map.2 fun q m z => lead.elim off fun u => (live (whole_lives tidy hi u (awake (j + 1))) (block u).1 m).1 z, List.forall_mem_map.2 fun q m z => ?_⟩,
      List.forall_mem_map.2 fun q m z => ex.elim off fun x => lead.elim zero fun u => (live (qs := [@routedLine (j + 1) rooms]) (part_lives tidy hi h0 x (switch (j + 1) "experts")) (routed x).1 m).2 _ u z⟩,
      List.forall_mem_map.2 fun q m z => ex.elim off fun x => (live (part_lives tidy hi h0 x (switch (j + 1) "experts")) (routed x).2.1 m).1 z⟩,
      List.forall_mem_map.2 fun q m z => ex.elim zero fun x => (live (part_lives tidy hi h0 x 1) (routed x).2.2.1 m).2 _ x z⟩,
      fun k mk => List.forall_mem_map.2 fun q m z => (ns k mk).elim zero fun u => (live (K := bare) (n := 0) nofun (List.forall_mem_map.2 fun q m e he => ?_) m).2 _ u z⟩
    · exact (ns "o" (by simp)).elim off fun x => lead.elim zero fun u => (live (whole_lives tidy hi u (switch (j + 1) "o")) (by have := P.second h0 x; rwa [← n6] at this) m).2 _ u z
    · have := P.normed h0 k mk u q m e he; rwa [← to_id q.a] at this
  · rw [if_neg h0]; simp only [List.forall_mem_cons]
    refine ⟨zs z1 (lead.imp_right fun u => ⟨u, _, whole_lives tidy hi u _, (block u).2⟩), zs z2 (ex.imp_right fun u => ⟨u, _, part_lives tidy hi h0 u _, (routed u).2.2.2⟩), fun e he => ⟨nofun, nofun, fun q m => ?_⟩, nofun⟩
    have k k (m : k ∈ rootKeys) l : 0 ≤ U ⟨.cell, j + 1, k⟩ l ∧ U ⟨.cell, j + 1, k⟩ l ≤ 127 := by rw [r.roots _ lt k m]; omega
    rcases List.mem_pair.1 m with rfl | rfl; exacts [k "q/root" (by simp) _, k "k/root" (by simp) _]
end Allow.WideEq
