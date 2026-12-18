-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuParts.lean: a family in a class whose neurons lie in parts pays its debts if it does so in the plain class. -/
import KL.SpecParts
namespace KL.Menu
open Finset Function Spec Nemotron
open Ints (three)
variable (K : Menu.Parts) (F : Family) (B : Batch)
def Mask.inParts (m : Mask) : List Mask := if K.split m.name then [K.parts m.layer, K.groups m.layer] else [{ m with axis := K.short m.axis }]
def has [Depth] (i : ℕ) : Bool := i ≤ layers ∧ ∃ m ∈ F.masks i, K.split m.name ∧ m.layer = i
/-- The function reads the weights as K.seen shows them. Untrusted: masks under other names, and the names of axes. -/
def Family.inParts [Depth] (masks : List String) (axes : List (Var × String)) : Family := { F with
  masks i := (F.masks i).flatMap (·.inParts K), needs i := (F.needs i).flatMap fun q => (q.2.inParts K).map (q.1, ·)
  data B := K.renamed (F.data B), tabs B i := (F.tabs B i).map K.tab, rules B i := K.rules (F.rules B i), nowEx B i := K.ex (F.nowEx B i), laterEx B i := K.ex (F.laterEx B i)
  onceData := K.renamed F.onceData, once := K.rules F.once, Format w := F.Format (K.seen w)
  code w := F.code (K.seen w), now w := F.now (K.seen w), later w := F.later (K.seen w), headAt w := F.headAt (K.seen w), squares := K.ex F.squares
  keys := F.keys.map (K.key .cell), onceKeys := F.onceKeys.map (K.key .cell), promised B i := .all [K.rules (F.promised B i), K.halves (has K F) (F.rules B i)]
  ownHead := F.ownHead.map fun h B => K.ex (h B), fixed := F.fixed.map fun q => (K.key .weight q.1, q.2)
  naming B := let N := F.naming B; {
    name n := if n.key ∈ masks then some (n.key ++ "_groups", 0) else if (n.key.dropEnd 1).toString ∈ masks then some ((n.key.dropEnd 1).toString ++ "_groups*", 0)
      else if ¬K.own then N.name n else if n.key.startsWith "wide/" ∧ n.kind ≠ .data then N.name { n with key := (n.key.drop 5).toString } else none
    axes := axes ++ N.axes.map fun q => (K.short q.1, q.2) } }
def leavesOf : Ex → List (Nm × List Ix) → List (Nm × List Ix) | .leaf n ixs, l => (n, ixs) :: l | .add a b, l | .mul a b, l => leavesOf a (leavesOf b l) | .sum _ a, l => leavesOf a l | _, l => l
/-- Untrusted: the index that moves in each cell. -/
def Family.spots (kind := Kind.cell) : Std.HashMap String (ℕ × ℕ) := .ofList ((((F.rules ⟨8, 1, 32, false⟩ 1 ++ F.once).claims.map (·.1)).foldr leavesOf []).filterMap fun (n, ixs) =>
  if n.kind ≠ kind then none else ixs.zipIdx.findSome? fun | (.on [v], k) => if v = K.flat ∨ K.short v ≠ v then some (n.key, k, (K.short v).top) else none | _ => none)
def Family.placing : Parts := let S := F.spots K; { K with cells := (S[·]?) }
variable [Depth]
def kept (kind : Kind) (k : String) : Bool := K.key kind k = k ∧ K.spot ⟨kind, 0, k⟩ = none ∧ ¬K.split ⟨kind, 0, k⟩
def maskOk (m : Mask) : Bool := if K.split m.name then m.axis.top = 255 ∧ m.grain = 1 else K.name m.name = m.name ∧ let t := (K.short m.axis).top; K.spot m.name = none ∧ K.short m.axis = m.axis ∨ K.spot m.name = some (0, t) ∧ t ≠ 255 ∧ t ≤ m.axis.top
def closed (a : Ex) : Bool := K.fit (has K F) 0 a ∧ (a.free ++ (K.ex a).free).all K.plain
/-- The rules suit the parts. -/
def parted : Bool := let h := has K F
  (K.ok ∧ (∀ k ∈ wide.name.key :: "model/capped" :: numbers.map ("model/" ++ ·.1) ++ ("family" :: F.whole :: F.parts.flatMap fun q => q.1 :: q.2).map F.key, kept K .weight k) ∧
    (∀ k ∈ ["stream", "stream/x", "stream/features", "embedded"], kept K .cell k) ∧ (∀ q ∈ F.fixed, K.spot ⟨.weight, 0, q.1⟩ = none ∧ ¬K.split ⟨.weight, 0, q.1⟩) ∧
    (∀ q ∈ F.data B ++ F.onceData, q.1.kind = .data) ∧ ∀ q ∈ tileData B ++ B.layout (fun _ _ _ => false), q.1.kind = .data ∧ q.1.key ∉ K.data) ∧
  (K.takes h F.once ∧ (closed K F F.squares ∧ ∀ n ∈ F.squares.names, n.kind = .weight) ∧ ∀ x ∈ F.ownHead, closed K F (x B)) ∧
  ∀ i ≤ layers, ((∀ m ∈ F.masks i, maskOk K m) ∧ ∀ q ∈ F.needs i, maskOk K q.2 ∧ kept K .weight (F.key q.1)) ∧ (K.takes h (F.rules B i) ∧ K.takes h (F.promised B i)) ∧ (closed K F (F.nowEx B i) ∧ closed K F (F.laterEx B i)) ∧
    ∀ t ∈ F.tabs B i, (K.whole t.own ∧ ∀ n ∈ t.cell.table :: t.inner, n.kind = .cell) ∧ ∀ a ∈ t.own.claims.map (·.1) ++ (List.range t.width).map t.cell.plane, K.fit h i a
variable {K F B} {W U : World} {w : Tensors} {ms ax}
local notation "G" => F.inParts K ms ax
omit [Depth] in
theorem kept.see {kind k} (c : kept K kind k) (i) : K.see W ⟨kind, i, k⟩ = W ⟨kind, i, k⟩ := funext fun l => by
  obtain ⟨a, b, c⟩ := of_decide_eq_true c
  rw [Parts.see, if_neg (by exact c), show K.spot ⟨kind, i, k⟩ = none from b, Parts.name, a]
omit [Depth] in
theorem mask_seen {m : Mask} (c : maskOk K m) : ((∀ x ∈ m.inParts K, 0 < x.live w) → 0 < m.live (K.seen w)) ∧ ((∀ x ∈ m.inParts K, x.Runs w) → m.Runs (K.seen w)) := by
  unfold maskOk at c; unfold Mask.inParts Mask.Runs
  have v (j) : K.seen w m.layer m.name.key [j] = K.see (ofWeights w) m.name [j] := rfl
  split_ifs at c ⊢ with s <;> obtain ⟨a, b⟩ := of_decide_eq_true c
  · simp only [Parts.see, if_pos s, List.headD_cons] at v
    have : m.live (K.seen w) = (K.parts m.layer).live w * (K.groups m.layer).live w := by
      have le : (K.parts m.layer).live w * (K.groups m.layer).live w ≤ 4 * 64 := Nat.mul_le_mul ((card_filter_le ..).trans_eq (card_range _)) ((card_filter_le ..).trans_eq (card_range _))
      refine (congrArg _ (Finset.ext fun j => ?_)).trans (card_range _)
      rw [mem_filter, v, mem_range, mem_range, a]; change _ ∧ (if j < (K.parts m.layer).live w * (K.groups m.layer).live w then _ else _) = _ ↔ _; split_ifs <;> omega
    rw [this, b]; exact ⟨fun h => Nat.mul_pos (h _ (.head _)) (h _ (.tail _ (.head _))), fun _ => ⟨one_dvd _, fun j _ => v j⟩⟩
  simp only [List.forall_mem_singleton]
  obtain ⟨x, y⟩ | ⟨x, y, z⟩ := b <;> simp only [Parts.see, if_neg s, x, a] at v
  · rw [y, show m.live (K.seen w) = m.live w by simp only [Mask.live, v]; rfl]; exact ⟨id, .imp_right fun h j p => (v j).trans (h j p)⟩
  simp only [if_neg y, List.getD_cons_zero, List.modify_id] at v
  have le : Mask.live { m with axis := K.short m.axis } w ≤ (K.short m.axis).top + 1 := (card_filter_le ..).trans_eq (card_range _)
  rw [show m.live (K.seen w) = Mask.live { m with axis := K.short m.axis } w from congrArg _ (Finset.ext fun j => by
    rw [mem_filter, v, mem_filter, mem_range, mem_range]; split_ifs; exacts [and_congr_left' (by dsimp only; omega), iff_of_false (by simp) fun h => by have := h.1; dsimp only at this; omega])]
  exact ⟨id, .imp_right fun h j _ => (v j).trans (by split_ifs with p q q; exacts [(h j p).trans (if_pos q), (h j p).trans (if_neg q), by omega, rfl])⟩
variable (c : parted K F B)
include c
theorem word_seen {k} (m : k ∈ wide.name.key :: "model/capped" :: numbers.map ("model/" ++ ·.1) ++ ("family" :: F.whole :: F.parts.flatMap fun q => q.1 :: q.2).map F.key) (i) : K.seen w i k = w i k := kept.see ((of_decide_eq_true c).1.2.1 k m) i
theorem on_seen {k} (m : k ∈ "family" :: F.whole :: F.parts.flatMap fun q => q.1 :: q.2) (i) : F.on i (K.seen w) k = F.on i w k := congrFun (word_seen c (List.mem_append_right _ (List.mem_map_of_mem m)) i) _
theorem lead_seen (i) : F.on i (K.seen w) (F.lead i) = F.on i w (F.lead i) := on_seen c (by unfold Family.lead; split <;> simp) i
theorem width_seen : width (K.seen w) = width w := by simp only [Mask.live, word_seen c (.head _)]
theorem number_seen {q} (m : q ∈ numbers) : K.seen w 0 ("model/" ++ q.1) = w 0 ("model/" ++ q.1) := word_seen c (List.mem_append_left _ (.tail _ (.tail _ (List.mem_map_of_mem m)))) 0
theorem tidy_seen (T : (G).Tidy w) : F.Tidy (K.seen w) := have k := (of_decide_eq_true c).2.2; {
  width := by simpa only [Mask.Runs, width_seen c, word_seen c (.head _)] using T.width
  masks i hi m x := (mask_seen ((k i hi).1.1 m x)).2 fun y z => T.masks i hi y (List.mem_flatMap.2 ⟨m, x, z⟩)
  lead i hi := by rw [lead_seen c, on_seen c (.head _)]; exact T.lead i hi
  parts i hi q m := by
    have o (k) (x : k ∈ q.1 :: q.2) := on_seen c (w := w) (.tail _ (.tail _ (List.mem_flatMap.2 ⟨q, m, x⟩))) (i + 1)
    rw [o _ (.head _), List.map_congr_left fun k x => o k (.tail _ x)]; exact (T.parts i hi q m).imp_right fun h k x => o k (.tail _ x) ▸ h k x
  needs i hi q m u := have a := (k _ hi).1.2 q m; (mask_seen a.1).1 fun y z => T.needs i hi (q.1, y) (List.mem_flatMap.2 ⟨q, m, List.mem_map_of_mem z⟩) ((congrFun (kept.see (W := ofWeights w) a.2 _) _).symm.trans u)
  words q m := number_seen c m ▸ T.words q m
  roots := by rw [width_seen c, show K.seen w 0 "model/wide" = _ from number_seen c (.head _), show K.seen w 0 "model/half_root" = _ from number_seen c (.tail _ (.head _))]; exact T.roots }
theorem deep_seen {d} (D : (G).Deep w d) : F.Deep (K.seen w) d := D.imp_right fun h i hi => (lead_seen c i).trans (h i hi)
omit c in
theorem shows (T : (G).Tidy W.weights) (h : ∀ n l, n.kind = .weight ∨ K.Alive n l → U n l = K.see W n l := by exact fun _ _ _ => rfl) : K.Shows (has K F) W U := ⟨h, fun i x => by
  obtain ⟨hi, m, a, b, rfl⟩ := of_decide_eq_true x
  have y (z) (p : z ∈ m.inParts K) := T.masks _ hi z (List.mem_flatMap.2 ⟨m, a, p⟩)
  rw [Mask.inParts, if_pos b] at y; exact ⟨y _ (.head _), y _ (.tail _ (.head _))⟩⟩
section
variable (S : K.Shows (has K F) W U) (small : (∀ n l, 2 * |W n l| < prime) → ∀ n l, 2 * |U n l| < prime)
include S
omit c in
theorem weights_seen : U.weights = K.seen W.weights := funext₃ fun _ _ l => S.1 _ l (.inl rfl)
theorem cell_seen {k} (i) (m : k ∈ ["stream", "stream/x", "stream/features", "embedded"] := by simp) : U ⟨.cell, i, k⟩ = W ⟨.cell, i, k⟩ := have a := (of_decide_eq_true c).1.2.2.1 k m
  (funext fun l => S.1 _ l (.inr (by rw [Parts.Alive, show K.spot ⟨.cell, i, k⟩ = none from (of_decide_eq_true a).2.1]; nofun))).trans (kept.see a i)
theorem bits_seen (i e) : (stream B i).bits U e = (stream B i).bits W e := funext fun _ => congrFun (cell_seen c S i) _
omit S in
theorem fixed_seen {q} (m : q ∈ F.fixed) : K.seen w 0 q.1 = w 0 (K.key .weight q.1) := funext fun l => by
  have := (of_decide_eq_true c).1.2.2.2.1 q m
  show K.see _ ⟨.weight, 0, q.1⟩ l = _; rw [Parts.see, if_neg this.2, this.1]; rfl
theorem streamed_seen (h : (G).Streamed B W) : F.Streamed B U := fun i hi e he => by
  have f (j x y) : F.feature (K.seen W.weights) j x y = (G).feature W.weights j x y := by
    unfold Family.feature Family.inParts; cases z : F.fixed; exacts [rfl, by simp only [fixed_seen c z, Option.map]]
  simp only [bits_seen c S, weights_seen S, width_seen c, f, Menu.x, Menu.features, Ex.val_leaf, cell_seen c S (k := "stream/x") i, cell_seen c S (k := "stream/features") i]; exact h i hi e he
include small
omit c in
theorem based_own {D} (k : ∀ q ∈ D, q.1.kind = .data) (b : Based (K.renamed D) W) : Based D U :=
  ⟨small b.small, fun q m l hl => by rw [S.1 _ _ (.inr (by simp [Parts.Alive, Parts.spot, k q m])), Parts.see_data (k q m)]; exact b.data _ (List.mem_map_of_mem m) l hl⟩
theorem based_seen {L} (b : Based (tileData B ++ (G).data B ++ B.layout L) W) : Based (tileData B ++ F.data B ++ B.layout L) U := by
  obtain ⟨a, k⟩ := (of_decide_eq_true c).1.2.2.2.2
  replace k : ∀ q ∈ tileData B ++ B.layout L, q.1.kind = .data ∧ q.1.key ∉ K.data := by unfold Batch.layout at *; split_ifs at * <;> simpa only [List.forall_mem_append, List.forall_mem_cons] using k
  simp only [List.forall_mem_append] at a k
  have n {D : Data} (k : ∀ q ∈ D, q.1.kind = .data ∧ q.1.key ∉ K.data) : K.renamed D = D := (List.map_congr_left fun q m => by simp [Parts.name, Parts.key, (k q m).2, if_pos (k q m).1]).trans (List.map_id _)
  refine based_own S small (by simp only [List.forall_mem_append]; exact ⟨⟨fun q m => (k.1 q m).1, a.1⟩, fun q m => (k.2 q m).1⟩) ?_
  rwa [Parts.renamed, List.map_append, List.map_append, ← Parts.renamed, n k.1, ← Parts.renamed, ← Parts.renamed, n k.2]
end
theorem alive_seen : alive (K.seen w) = alive w := funext₂ fun _ _ => by rw [alive, width_seen c]; rfl
theorem headed (h : F.Headed B) : (G).Headed B := fun x m' L W e b T f up r S he l => by
  obtain ⟨y, m, rfl⟩ := Option.mem_map.1 m'
  have k := of_decide_eq_true c; have s := shows (U := K.see W) T
  have := h y m L (K.see W) e (based_seen c s Parts.small b) (tidy_seen c T) f ((on_seen c (.head _) 0).trans up) (Parts.hold k.1.1 s (k.2.2 0 (Nat.zero_le _)).2.1.1 r) (streamed_seen c s S) he (l.trans_eq (width_seen c).symm)
  rw [Parts.val_plain k.1.1 s (of_decide_eq_true (k.2.1.2.2 y m))]
  simp only [bits_seen c s, weights_seen s, alive_seen c] at this; exact this
theorem steady (h : F.Steady) : (G).Steady := fun x m' w T f j hj => by
  obtain ⟨q, m, rfl⟩ := Option.mem_map.1 m'
  have := h q m _ (tidy_seen c T) f j hj; rwa [fixed_seen c m] at this
theorem one_seen (h : F.Forced B) (L i) (hi : i ≤ layers) : ∀ t ∈ (G).tabs B i, t.One (tileData B ++ (G).data B ++ B.layout L) fun w => (G).Tidy w ∧ (G).Format w := have k := of_decide_eq_true c; List.forall_mem_map.2 fun t m W W' e he b b' f same r r' j hj => by
    obtain ⟨⟨x, y⟩, z⟩ := (k.2.2 i hi).2.2.2 t m
    have off (n) (p : n ∉ t.cell.table :: t.inner) : W' (K.name n) = W (K.name n) := same _ fun q => by
      obtain ⟨⟨_, _, _⟩, g, u⟩ := List.mem_map.1 (show _ ∈ (t.cell.table :: t.inner).map K.name from q)
      obtain ⟨⟩ := y _ g; obtain ⟨_, _, _⟩ := n; obtain ⟨rfl, rfl, u⟩ := Nm.mk.inj u; obtain ⟨⟩ := Parts.key_inj u; exact p g
    have eq : W'.weights = W.weights := funext₂ fun _ _ => same _ fun q => by
      obtain ⟨_, g, u⟩ := List.mem_map.1 (show _ ∈ (t.cell.table :: t.inner).map K.name from q); exact nomatch (y _ g).symm.trans (congrArg Nm.kind u :)
    have s := shows (U := K.see W) f.1; have s' := shows (W := W') (U := K.see W') (ms := ms) (ax := ax) (by rw [eq]; exact f.1)
    obtain ⟨e', ok, p⟩ := Parts.lift k.1.1 W.weights i he
    have v a m := Parts.val_ex k.1.1 s a (z a m) p; have v' a m := Parts.val_ex k.1.1 s' a (z a m) (e := e) (e' := e') (by rwa [eq])
    simp only [List.forall_mem_append, List.forall_mem_map, List.mem_range, Cell.plane, Parts.ex, Parts.split, y _ (.head _), reduceCtorEq, false_and, decide_false, if_false] at v v'
    exact (v'.2 j hj).trans ((h.one L i hi t m (K.see W) (K.see W') e' ok (based_seen c s Parts.small b) (based_seen c s' Parts.small b') ⟨tidy_seen c f.1, f.2⟩ (fun n p => funext fun l => by simp only [Parts.see, eq, off n p])
      (Rules.at_claims.2 fun a m => by rw [← v.1 a m]; exact (Parts.at_rules x).1 r a m) (Rules.at_claims.2 fun a m => by rw [← v'.1 a m]; exact (Parts.at_rules x).1 r' a m) j hj).trans (v.2 j hj).symm)
attribute [local irreducible] Mask.live Parts.place in
theorem Family.Forced.inParts (h : F.Forced B) : (G).Forced B := have k := of_decide_eq_true c; {
  head := headed c h.head, steady := Menu.steady c h.steady
  format W b T r := have s := shows (U := K.see W) T; h.format (K.see W) (based_own s Parts.small (fun q m => k.1.2.2.2.2.1 q (List.mem_append_right _ m)) b) (tidy_seen c T) (Parts.hold k.1.1 s k.2.1.1 r)
  quiet W e T i hi z := by
    have s := shows (U := K.see W) T; have x := (k.2.2 i hi).2.2.1
    exact (h.quiet (K.see W) e (tidy_seen c T) i hi ((lead_seen c i).trans z)).imp (Parts.val_plain k.1.1 s (of_decide_eq_true x.1) e).trans (Parts.val_plain k.1.1 s (of_decide_eq_true x.2) e).trans
  forces L W u a s n d x b T f D r S hu e he := by
    have z := shows (U := K.see W) T
    have := h.forces L (K.see W) u a s n d x (based_seen c z Parts.small b) (tidy_seen c T) f (deep_seen c D) (fun i hi => Parts.hold k.1.1 z (k.2.2 i hi).2.1.1 (r i hi)) (streamed_seen c z S) (by rw [embedded, cell_seen c z 0]; exact hu) e he
    intro o v t i hi
    have y := (k.2.2 i (hi.trans D.1)).2.2.1
    replace this := this i hi
    rw [← Parts.val_plain k.1.1 z (of_decide_eq_true y.1), ← Parts.val_plain k.1.1 z (of_decide_eq_true y.2), bits_seen c z, weights_seen z, width_seen c] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  one := one_seen c h }
theorem back_seen (s : K.Shows (has K F) W U) {i} (hi : i ≤ layers) (h : (F.rules B i).Hold U ∧ (F.promised B i).Hold U) : ((G).rules B i).Hold W ∧ ((G).promised B i).Hold W :=
  have k := of_decide_eq_true c; have a := Parts.back k.1.1 s (k.2.2 i hi).2.1.1 h.1
  ⟨a, .all (List.forall_mem_cons.2 ⟨Parts.back k.1.1 s (k.2.2 i hi).2.1.2 h.2, List.forall_mem_singleton.2 (Parts.halved s a)⟩)⟩
theorem Family.Total.inParts (h : F.Total B) : (G).Total B := have k := of_decide_eq_true c; {
  head := headed c h.head, steady := Menu.steady c h.steady
  once w T f := (Parts.fills w (h.once _ (tidy_seen c T) f) (Q' := fun W => Based (K.renamed F.onceData) W → _) fun W U r a small q b => have s := shows (r ▸ T) a
    Parts.back k.1.1 s k.2.1.1 (q (based_own s small (fun q m => k.1.2.2.2.2.1 q (List.mem_append_right _ m)) b) (r ▸ weights_seen s))).imp fun _ p a b => p b a
  off w T f z := Parts.fills w (h.off _ (tidy_seen c T) f ((on_seen c (.head _) 0).trans z)) fun W U r a _ q i hi => have s := shows (r ▸ T) a
    back_seen c s hi (q (r ▸ weights_seen s) i hi)
  small x m w u d T f D hu t ht j hj := by
    obtain ⟨y, m, -⟩ := Option.mem_map.1 m
    exact alive_seen c ▸ h.small y m _ u d (tidy_seen c T) f (deep_seen c D) hu t ht j ((width_seen c).symm ▸ hj)
  range w u d T f D hu t ht := by
    have := h.range _ u d (tidy_seen c T) f (deep_seen c D) hu t ht
    rw [← F.squares.val_congr (W' := K.see (ofWeights w)) _ (fun ⟨_, _, _⟩ m => by obtain ⟨⟩ := k.2.1.2.1.2 _ m; rfl), ← Parts.val_plain k.1.1 (shows (W := ofWeights w) T) (of_decide_eq_true k.2.1.2.1.1),
      capped, word_seen c (.tail _ (.head _)), show K.seen w 0 "model/head_cap" = _ from number_seen c (q := ("head_cap", 44)) (by simp [numbers])] at this
    simp only [Family.length, width_seen c, alive_seen c, Family.inParts, Option.isSome_map] at this ⊢; exact this
  live L w u d T f D hu := (Parts.fills w (h.live L _ u d (tidy_seen c T) f (deep_seen c D) hu) (Q' := fun W => Based _ W → _ → (G).Streamed B W → _ → _) fun W U r a small q b x S y i hi => have s := shows (r ▸ T) a
    back_seen c s hi (q (based_seen c s small b) (r ▸ weights_seen s) (by rw [embedded, cell_seen c s 0]; exact x) (streamed_seen c s S) (by simp only [bits_seen c s, width_seen c]; exact y) i hi)).imp fun _ p a b => p b a }
end KL.Menu
