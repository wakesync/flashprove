-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysFiled.lean: the safeguard's one-time proof shows that public patterns have the steps of a file (plan/filed.py). -/
import KL.BridgeKlv
import KL.SaysSpelled
namespace KL.Says
open Finset Function Spec Ends Model Bridge Klv _root_.KL.Even
/-- A file with a block of so many times 128 bytes for each card, the leaves of its four bytes in a word, the public patterns, and the committed rows on a card. -/
structure Filed where
  (file : ByteArray) (block room : ℕ) (ids shown : List ℕ) (signed : Bool) (patterns rows : ℕ)
namespace Filed
variable (F : Filed) (S : Model)
def step (p k v : ℕ) : ℕ := Word.digitOf F.file (8 * (k % 4)) 8 (32 * F.block * (v / (S.lines / 8)) + (16 * (F.patterns * (v % (S.lines / 8)) + p) + k / 4))
def worth (u : ℕ) : ℤ := if F.signed ∧ 128 ≤ u then u - 256 else u
def Hold (g : Tensors) : Prop := ∀ p ∈ F.shown, ∀ k < 64, ∀ v < S.lines, g 0 "safeguard/steps" [v, p, k] = F.worth (F.step S p k v)
abbrev top : ℕ := 8 * F.block * 32 - 1
def data : Spec.Data := (List.range 4).map fun b => (datum "steps/byte" b, [F.top, 255], fun l => if l.getD 1 0 = Word.digitOf F.file (8 * b) 8 (l.headD 0) then 1 else 0)
def free : Bridge.Free := F.ids.mapIdx fun b id => (datum "steps/byte" b, id, [⟨F.top, 0⟩, ⟨255, 1⟩])
abbrev token (n : ℕ) : Var := ⟨n - 1, 70⟩
abbrev line : Var := ⟨F.room / 64 - 1, 70⟩
abbrev run (n : ℕ) : Var := ⟨15, n⟩
abbrev quad : Var := ⟨7, 71⟩
abbrev byte : Var := ⟨3, 72⟩
abbrev value : Var := ⟨255, 73⟩
abbrev gate : Var := ⟨F.top, 74⟩
abbrev wide : ℕ := F.room * 128 / F.rows
abbrev deck : Var := ⟨F.rows - 1, 77⟩
abbrev col : Var := ⟨F.wide - 1, 66⟩
def rules : Rules := S.shapeRules ++ { zero := [(if F.shown.length = F.patterns then 1 else .leaf (datum "steps/open") [.on [run 75, run 76]]) * .leaf (kept "safeguard/step_rows") [.on [S.card], .on [F.line, run 75, run 76, quad, byte]] - .total ((List.range 4).map fun b => is byte b *
    .sum F.gate (.tie (var F.gate) ⟨0, [(32 * F.block, S.card), (2048, F.line), (128, run 75), (8, run 76), (1, quad)]⟩ * counting value (.leaf (datum "steps/byte" b) [.on [F.gate], .on [value]]))),
  .leaf (kept "safeguard/steps") [.on [S.card, token (S.lines / 8)], .on [S.pattern], .on [state]] - .sum F.deck (.sum F.col (.tie ⟨0, [(F.wide, F.deck), (1, F.col)]⟩ ⟨0, [(64 * F.patterns, token (S.lines / 8)), (64, S.pattern), (1, state)]⟩ * .leaf (kept "safeguard/step_rows") [.on [S.card], .on [F.deck, F.col]]))] }
def counts : Spec.Data := [(datum "ends/range" 255, [255], fun l => F.worth (l.headD 0)), (datum "steps/open", [255], fun l => if l.headD 0 / 2 % F.patterns ∈ F.shown then 1 else 0)]
def ok : Prop := S.cards = 8 ∧ (S.patterns = F.patterns ∧ (F.shown.length = F.patterns ∨ F.patterns ∣ 128)) ∧ S.lines % 8 = 0 ∧ F.patterns * (S.lines / 8) ≤ 2 * F.room ∧ F.room ≤ F.block ∧ (F.room % 64 = 0 ∧ F.rows * F.wide = F.room * 128) ∧ ∀ p ∈ F.shown, p < F.patterns
instance decides : Decidable (F.ok S) := by unfold ok; infer_instance
variable {F S}
theorem holds (ok : S.ok) (h : F.ok S) {W} (D : Spec.Based (F.counts ++ F.data) W) (H : (F.rules S).Hold W) : F.Hold S W.weights := fun p m k hk v hv => by
  obtain ⟨G, H⟩ := Model.hold_append H; obtain ⟨cards, ⟨two, mask⟩, even, a, b, ⟨nd, cut⟩, few⟩ := h; have hp := few p m
  have r := (shaped S ok G).2.1 v hv p (by omega) k hk
  obtain ⟨c, hc, j, hj, rfl⟩ : ∃ c < 8, ∃ j < S.lines / 8, v = S.lines / 8 * c + j := ⟨_, Nat.div_lt_of_lt_mul (by omega), _, Nat.mod_lt _ (by omega), (Nat.div_add_mod ..).symm⟩
  have o := (ok_zero.update (v := S.card) (i := c) (by simp only; omega)).update (v := S.pattern) (i := p) (by simp only; omega)
  have := Nat.mul_le_mul_left F.patterns hj; rw [Nat.mul_succ] at this; obtain ⟨u, hu⟩ : ∃ u, u = F.patterns * j + p := ⟨_, rfl⟩
  have x := (H _ (((((o.update (v := F.line) (i := u / 128) (by simp only; omega)).update (v := run 75) (i := u % 128 / 8) (by simp only; omega)).update (v := run 76) (i := 2 * (u % 8) + k / 32) (by simp only; omega)).update
    (v := quad) (i := k % 32 / 4) (by simp only; omega)).update (v := byte) (i := k % 4) (by simp only; omega))).zero _ (.head _)
  have y := (H _ ((o.update (v := token (S.lines / 8)) (i := j) (by simp only; omega)).update (v := state) (i := k) (by simp only; omega))).zero _ (.tail _ (.head _))
  have one (n : F.shown.length ≠ F.patterns) : W (datum "steps/open") [16 * (u % 128 / 8) + (2 * (u % 8) + k / 32)] = 1 := (D.2 _ (.tail _ (.head _)) _ (.cons (by omega) .nil)).trans (if_pos (by rw [List.headD, show (16 * (u % 128 / 8) + (2 * (u % 8) + k / 32)) / 2 = u % 128 by omega, Nat.mod_mod_of_dvd _ (mask.resolve_left n), hu, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]; exact m))
  have lt : 32 * F.block * c + (16 * u + k / 4) ≤ F.top := by have := Nat.mul_le_mul_left (32 * F.block) (show c ≤ 7 by omega); unfold top; omega
  have d (n) : Word.digitOf F.file (8 * (k % 4)) 8 n < 256 := Nat.mod_lt _ (by omega)
  have z (n) (hn : n ≤ F.top) : ∑ u ∈ range 256, W (datum "ends/range" 255) [u] * W (datum "steps/byte" (k % 4)) [n, u] = F.worth (Word.digitOf F.file (8 * (k % 4)) 8 n) := sum_one (v := value) (g := F.worth) (Nat.le_of_lt_succ (d n)) fun u hu => by
    rw [D.2 _ (.head _) _ (.cons hu .nil), D.2 _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 (Nat.mod_lt k four_pos))))) _ (.cons hn (.cons hu .nil)), mul_comm]; rfl
  rw [Ex.val_sub, Ex.val_mul, show Ex.val W (ite ..) _ = 1 by split; exacts [rfl, by simpa [Ix.val_on] using one ‹_›], one_mul] at x
  have decks (f : ℕ → ℤ) (n) (hn : n < F.rows * F.wide) : ∑ r ∈ range (F.rows - 1 + 1), ∑ q ∈ range (F.wide - 1 + 1), (if F.wide * r + q = n then f (F.wide * r + q) else 0) = f n := by
    have w := Nat.pos_of_mul_pos_left (hn.trans_le' n.zero_le); have w' := Nat.pos_of_mul_pos_right (hn.trans_le' n.zero_le); rw [Nat.sub_add_cancel w, Nat.sub_add_cancel w']
    rw [sum_eq_single_of_mem (n / F.wide) (mem_range.2 (Nat.div_lt_of_lt_mul (mul_comm F.rows _ ▸ hn))) fun r _ ne => sum_eq_zero fun q m => if_neg fun e => ne (by rw [← e, Nat.mul_add_div w, Nat.div_eq_of_lt (mem_range.1 m), add_zero]),
      sum_eq_single_of_mem (n % F.wide) (mem_range.2 (Nat.mod_lt _ w)) fun q _ ne => if_neg fun e => ne (by have := Nat.div_add_mod n F.wide; omega), Nat.div_add_mod, if_pos rfl]
  have wide : F.wide - 1 + 1 = F.wide := Nat.sub_add_cancel (Nat.pos_of_mul_pos_left (a := F.rows) (by omega))
  simp [counting, comp_def, sum_map_range, Ix.val_on] at x y
  simp [Aff.val, show 64 * F.patterns * j + (64 * p + k) = 64 * u + k by rw [hu]; ring, lt, z _ lt, Nat.mod_lt, size_eq hj, show 2048 * (u / 128) + (128 * (u % 128 / 8) + (8 * (2 * (u % 8) + k / 32) + k % 32 / 4)) = 16 * u + k / 4 by omega,
    show 8192 * (u / 128) + (512 * (u % 128 / 8) + (32 * (2 * (u % 8) + k / 32) + (4 * (k % 32 / 4) + k % 4))) = 64 * u + k by omega] at x y
  rw [show (∑ r ∈ range (F.rows - 1 + 1), ∑ q ∈ range (F.wide - 1 + 1), _) = _ from (by simpa only [wide] using decks (W (Model.kept "safeguard/step_rows") [c, ·]) (64 * u + k) (by omega))] at y
  rw [step, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, add_zero, ← hu]
  have := d (32 * F.block * c + (16 * u + k / 4)); unfold sunk at r; refine near_eq (by simpa [World.weights] using dvd_add y x) ?_ ?_ <;> unfold worth <;> split_ifs at * <;> omega
variable (F S) (T : Papers) (L : Layout) (H : Hints)
/-- The safeguard's one-time program has these rules on its first branch's tensors. -/
def side (free : Bridge.Free) (D : Spec.Data) (R : Rules) : List String :=
  partFaults guide T.pair.modulus (L.safeguard 0) { T.guard.part with laws := [] } (publicOf T.guard.part (Bridge.listed T.guard.data)) H free (fun _ => wts) [] [(D, [], R)]
def faults : List String := need (S.ok ∧ F.ok S ∧ F.ids.length = 4 ∧ ∀ q ∈ F.free, q.2.1 ∈ T.guard.part.book.base ∧ T.guard.part.data.lookup q.2.1 = some [F.top, 255] ∧
    (match (Bridge.listed T.guard.data).lookup q.2.1 with | some (.digit a low width) => decide (a = F.file ∧ low = 8 * q.1.layer ∧ width = 8) | _ => false : Bool)) (fun _ => "the file of steps") ++
  side T L H F.free F.counts (F.rules S)
variable {F S T L H}
theorem passes {Gr free D E A} (c : side T L H free D A = []) (g : (∀ q ∈ free, q.2.1 ∈ T.guard.part.book.base) ∧ Gives (T.guard.data.leaves T.guard.part) free E) (σ : Leaves (ZMod HashCore.F128.p128))
    (k : ∀ j ∈ T.guard.part.book.base, σ j = T.guard.data.leaves T.guard.part j) (R) (m : R ∈ T.guard.part.rules) (r : R.Holds Gr σ 0 0) : A.Passes (D ++ E) (tensors .guard (L.laid.getD 0 []) (σ wts)) := by
  let B : Branch := ⟨fun _ => True, D, A, [], [], {}, fun _ _ _ => True, fun _ _ _ _ _ => True⟩
  obtain ⟨b, x, -, y, z⟩ := (part_ok (Gr := { Gr with Format := fun w => Gr.Format w ∧ Branched (L.safeguard 0) [B] w }) (bs := [B]) (f := fun b => (b.onceData, [], b.once)) c (pub_leaves _ _) prime_eq
    (show 1 < _ by decide) (by simp [Layout.safeguard]) (fun _ k => ⟨k.2, absurd rfl⟩) g.1 g.2 nofun).2 σ k R m
    ⟨r.1, fun d m => by have := r.2 d m; cases d <;> first | exact this | exact ⟨this, _, by simp [Layout.branch, Layout.safeguard]; rfl, trivial⟩⟩
  rw [show (L.safeguard 0).branch (σ wts) = 0 by simp [Layout.branch, Layout.safeguard]] at x y z
  cases x; exact ⟨_, y, tensors_safeguard L 0 (σ wts), z⟩
theorem gives (c : F.faults S T L H = []) : (∀ q ∈ F.free, q.2.1 ∈ T.guard.part.book.base) ∧ Gives (T.guard.data.leaves T.guard.part) F.free F.data := by
  simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c; obtain ⟨⟨-, -, four, each⟩, -⟩ := c
  have is q (m : q ∈ F.free) : T.guard.data.leaves T.guard.part q.2.1 = fun l => ↑(Datum.val [F.top, 255] (.digit F.file (8 * q.1.layer) 8) l) := by
    obtain ⟨-, s, c⟩ := each q m; split at c; swap; cases c
    obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true c; rw [pub_leaves _ _ _ _ (Maps.publicOf_at ‹_›), s]; rfl
  refine ⟨fun q m => (each q m).1, List.forall_mem_map.2 fun b m => ⟨rfl, ?_⟩, fun q m => ⟨fun a x y => ?_, ?_⟩⟩
  · obtain ⟨i, j, u, v, e⟩ : ∃ i j u v, F.ids = [i, j, u, v] := by match F.ids, four with | [_, _, _, _], _ => exact ⟨_, _, _, _, rfl⟩
    simp only [free, e, List.mapIdx_cons, List.mapIdx_nil, List.forall_mem_cons] at is ⊢; have := List.mem_range.1 m
    interval_cases b <;> refine ⟨_, rfl, ?_⟩ <;> rintro _ (_ | ⟨h1, _ | ⟨h2, _ | _⟩⟩) <;> simp [is, Datum.val, In, flat, volume, h1, h2] <;> split <;> decide
  · rw [is q m]; clear * -; simp [Datum.val, In, flat, volume]; split_ifs <;> first | rfl | omega
  · obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 m; nofun
theorem forced {Gr} (c : F.faults S T L H = []) (σ : Leaves (ZMod HashCore.F128.p128)) (k : ∀ j ∈ T.guard.part.book.base, σ j = T.guard.data.leaves T.guard.part j) (R) (m : R ∈ T.guard.part.rules) (r : R.Holds Gr σ 0 0) :
    F.Hold S (tensors .guard (L.laid.getD 0 []) (σ wts)) :=
  have a := List.append_eq_nil_iff.1 c; have b := of_decide_eq_true (need_nil.1 a.1); let ⟨_, x, y, z⟩ := passes a.2 (gives c) σ k R m r; y ▸ holds b.1 b.2.1 x z
end Filed
end KL.Says
