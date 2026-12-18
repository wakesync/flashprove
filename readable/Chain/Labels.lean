-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The labels and sums of pairs are those of the rules. -/
import Chain.Fill
import Chain.Seats
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open KL KL.Spec KL.Far Finset Model Function
open Bf16 (exactly zeros)
theorem rtake_two {α} {a b : α} {l} : List.rtake (l ++ [a, b]) 2 = [a, b] := by simp [List.rtake]
variable [M : Far] [S : Seated] {P : Pairs} {W : World} {i j : ℕ} {e : Env}
local notation "K" => Readable.Far.setting
local notation "Z" => Bfloat.frame
variable (P W i) in
/-- A layer with all that its definitions fill. -/
structure Filled : Prop where
  (known : Known K slotted default W) (needs : (needs K Z slotted i).Hold W) (hot : Hot K Z slotted i W)
  (held : (heldRules K Z slotted i).Hold W) (of : P.Of W i)
namespace Filled
variable (F : Filled P W i) (o : Ok e)
local notation "x" => pairAt i e
local notation "Opens" => Open K Z slotted default W i e
include F
theorem bounding : (bounding K Z slotted i).Hold W := F.needs.of_all (.tail _ (.tail _ (.head _)))
theorem defined : (defined K Z slotted i).Hold W := F.needs.of_all (.tail _ (.tail _ (.tail _ (.head _))))
include o
theorem gate (t : Pair.Tiled x) : P.gate x = if Opens then 1 else 0 := by
  obtain ⟨-, f, l⟩ := on_bits S.ok o F.bounding; rw [(F.of F.held e o t).1]; rw [tiled_at o] at t
  have : Same slotted e → ¬Earlier slotted default e := fun s q => by have := q.2; rw [s.1, s.2] at this; omega
  by_cases q : Same slotted e <;> rcases f with f | f <;> rcases l with l | l <;> simp_all [Open, Alive, S.flat]
theorem on_iff : P.On x ↔ Opens := ⟨fun h => by simpa using (F.gate o h.1).symm.trans h.2, fun h =>
  have t := (tiled_at o).2 (h.2.2.imp_right (·.1)); ⟨t, (F.gate o t).trans (if_pos h)⟩⟩
/-- **The one-hots pick the labels**, which lie in their ranges. -/
theorem picks (G : Opens) : Picks K Z slotted W i e (P.label x) ∧ ∀ j < Setting.pushes K, 1 ≤ P.lifted x j ∧
    P.lifted x j ≤ (pushOf j).count := by
  have k := F.known; have a := Seats.ok.fixed (B := slotted) S.flat default
  obtain ⟨Q, hQ⟩ := reads k.toFixed (s := queries Z slotted i) (low_channel (by simp)) (.inl rfl) (F.needs.of_all (.head _))
  obtain ⟨R, hR⟩ := reads k.toFixed (s := keys Z slotted i) (low_channel (by simp)) (.inr rfl)
      (F.needs.of_all (.tail _ (.head _)))
  obtain ⟨u, p⟩ := exists_picks S.ok o k F.defined; obtain ⟨g, hg, one⟩ := (on_bits S.ok o F.bounding).1.one_hot G.2.1
  have d := (F.of F.held e o ((F.on_iff o).2 G).1).2 Q R (fun e o => (hQ e o).toCoded) fun e o => (hR e o).toCoded
  simp only [sum_hot hg one] at d
  have l j := labels (j := j) S.ok o k a F.needs hQ hR p hg one G
  have r j (h : j < Setting.pushes K) : ∃ n < (pushOf j).count, (ofPush Z slotted i j "pairs/b").val W e = n := by
    have := (tame S.ok o k F.bounding a hQ hR hg one G).range S.ok u h; have := push_sizes S.ok h
    exact ⟨_, by unfold pushOf; omega, (l j h).trans (Int.toNat_of_nonneg (by omega)).symm⟩
  choose! b lt is using r
  have val j h : ((b j + 1 : ℕ) : Direct.F).val = b j + 1 := ZMod.val_cast_of_lt <|
    ((Nat.succ_le_of_lt (lt j h)).trans (push_sizes S.ok h).2.2.2.2.2).trans_lt (by decide)
  have lab j (h : j < Setting.pushes K) : labelIn j (b j + 1 : ℕ) = u j := by
    have s := (push_sizes S.ok h).1; have := lt j h; rw [labelIn, val j h]; unfold pushOf at *
    cases c : u j; swap
    · have := (is j h).symm.trans ((p j h).1 _ c); rw [if_pos (by omega)]; congr; omega
    refine if_neg fun m => ?_
    have z := (p j h).2 e (num (b j + 1 - (Setting.push K j).lift)) rfl (fun _ => rfl) (by simp; omega)
    have y := F.hot j h _ (o.update (v := label K j) (i := b j) (by simp; omega))
      (by simpa [ofPush, onPair, cell, pairIx, keyIx] using is j h)
    rw [hotAt, val_readAt (by simp) fun _ _ => rfl, c] at z
    simp [show (Setting.push K j).lift - 1 + (b j + 1 - (Setting.push K j).lift) = b j by omega, y] at z; omega
  have up n j (h : j < Setting.pushes K) (le : 66 ≤ n + j) : liftedBy (P.d x) n j = (b j + 1 : ℕ) := by
    induction n generalizing j with
    | zero => unfold Setting.pushes at h; split at h <;> omega
    | succ n ih =>
      have s := (push_sizes S.ok h).1; have := (is j h).symm.trans (l j h)
      rw [liftedBy, d j h, List.map_congr_left (g := phiOf K u) fun k m => ?_, ← Int.cast_natCast (b j + 1),
          ← Int.cast_natCast (pushOf j).lift, ← Int.cast_add, ← Int.cast_sub]
      · congr 1; rw [Nat.cast_succ, this, labelOf, Nat.cast_pred s]; ring
      have : j < k ∧ k < Setting.pushes K := by unfold Setting.serving Setting.pushes at *; split_ifs at * <;> simp at m <;> omega
      rw [phiOf, ih k this.2 (by omega), lab k this.2]; rfl
  have lift j (h : j < Setting.pushes K) : P.lifted x j = b j + 1 := by rw [Pairs.lifted, up _ j h (by omega), val j h]
  exact ⟨fun j h => by rw [Pairs.label, lift j h, lab j h]; exact p j h, fun j h => lift j h ▸ ⟨Nat.le_add_left .., lt j h⟩⟩
theorem inTable_iff (h : j < Setting.pushes K) :
    let f := inTable K Z slotted i j; let G := (Far.gate Z slotted i ·); let y := pushOf j
    Spec.prime ∣ (G "" - if j = 0 then G "0" * f y.labels + G "1" * f y.others else G "" * f y.labels).val W e ↔
        (P.On x → P.InTable x j) := by
  intro f G y; obtain ⟨a, b, c⟩ := KL.Far.gates S.ok o F.known F.bounding F.defined; have s := push_sizes S.ok h
  rw [F.on_iff o]; by_cases g : Opens; swap; · split <;> simp [G, a, b, c, truth, g]
  have u n (n0 : 0 < n) (m : y.lift - 1 + n ≤ y.count) : Spec.prime ∣ 1 - (f n).val W e ↔ ∃ k ∈ P.label x j, k < n := by
    rw [show (f n).val W e = _ from Eq.trans (by simp [f, inTable]) ((F.picks o g).1.sum h n0 m (f := 1) fun _ _ => (rfl :
        Ex.val W 1 _ = _))]
    cases P.label x j <;> simp only [Option.elim] <;> (try split) <;> simp_all [Spec.prime]
  rw [Pairs.InTable, later_at o]
  by_cases q : Later K slotted e <;> split <;> subst_vars <;>
    simp [G, truth, u y.labels s.2.1 s.2.2.2.1, u y.others s.2.2.1 s.2.2.2.2.1, y, *]
variable (T : (tabled K Z slotted i).Hold W)
include T
theorem low (k) (hk : k < Setting.octaves K) : W ⟨.cell, i, "pairs/low"⟩ (vals e (pairIx Z slotted) ++ [k]) = P.low x k := by
  rw [Pairs.low, F.on_iff o, later_at o]; split; swap; · exact low_none S.ok o F.known F.needs T ‹_› k hk
  rename_i G; have g := (KL.Far.gates S.ok o F.known F.bounding F.defined).2.2; rw [truth, if_pos G] at g
  have p := ((F.picks o G.1).1 0 (by unfold Setting.pushes; split <;> omega)).2
  generalize P.label x 0 = u at p
  refine Eq.trans (by simp [pairIx, keyIx]) (stored_is F.known.small T (o.update (v := octave (Setting.octaves K))
      (Nat.le_sub_one_of_lt hk)) (.head _) ?_ ?_)
  · rw [Ex.val_sum, sum_congr rfl (g := fun m => if u = some (256 * k + m) then (curve.getD m 0 : ℤ) else 0) fun m hm => ?_]
    · cases u; · simp
      simp only [Option.some.injEq, Option.elim, step_top, sum_cut (show 0 < 256 by omega), eq_comm (a := k)]; split <;> rfl
    have hm : m < 256 := mem_range.1 hm
    rw [Ex.val_mul, Ex.val_mul, p _ _ (by simp [pairIx, keyIx]) (by simp)
      (by unfold Setting.octaves at hk; simp only [Setting.push]; split_ifs at * <;> simp <;> omega),
      show (Far.gate Z slotted i "0").val W _ = 1 by simpa [Far.gate, onPair, cell, pairIx, keyIx] using g]
    simp [datum, F.known.lo k (Nat.le_sub_one_of_lt hk) m hm, mul_comm]
  · rcases u with _ | n; · simp
    have := curve_in (n % 256) (by omega); simp only [Option.elim]; rw [abs_le]; split <;> omega
theorem implicit {hi first n c p} (hn : 0 < n ∧ first + n ≤ Setting.octaves K) (h : ∀ k < n, W ⟨.long, 0, hi⟩ [k] =
    2 ^ (n - 1 - k))
    (w : curves[c]! = (List.range n).map (fun k => 2 ^ (n - 1 - k)) ∧ (curves.take c).flatten.length = first) {y :
        Spec.Dy} {v : ℕ → ℤ}
    (hy : ∀ t < bands * g, ∀ k, y.val W (update (keyed e t) (listed n) k) = v t / 2 ^ p) :
    (implicit K Z slotted i hi first n y).val W e = P.implicit c i (Pair.head x) (Pair.row x) v / 2 ^ (179 + p) := by
  rw [Far.implicit, sum_keyed, Pairs.implicit, Int.cast_sum, sum_div]; refine sum_congr rfl fun t m => ?_
  rw [octaves_val hn (hy t (mem_range.1 m)) (F.low (keyed_ok o (mem_range.1 m)) T) h, Pairs.weight, w.1, w.2, pairAt_keyed,
    div_mul_div_comm, pow_add, Int.cast_mul, List.length_map, List.length_range]
  congr 3; push_cast; exact sum_congr rfl fun k m => by simp [mem_range.1 m, mul_comm, pairAt]
omit o
theorem summed (hi : ∀ q ∈ (longData K Z slotted).rtake 2, ∀ l, List.Forall₂ (· ≤ ·) l q.2.1 → W q.1 l = q.2.2 l)
    (seen : ∀ e, Ok e → ∀ z ∈ (sums K Z slotted i).take 1, z.val W e = 0) :
    P.Summed W i ↔ ∀ e, Ok e → ∀ z ∈ (sums K Z slotted i).tail, z.val W e = 0 := forall₂_congr fun e o => by
  rw [longData, rtake_two, List.forall_mem_cons, List.forall_mem_singleton] at hi
  have oc : 0 + 168 ≤ Setting.octaves K := by unfold Setting.octaves; split <;> omega
  have a {y v p} := F.implicit o T (y := y) (v := v) (p := p) (c := 0) ⟨by omega,
      oc⟩ (fun k m => hi.1 [k] (by simp; omega)) ⟨rfl, rfl⟩
  have b (t : isTotal) := F.implicit o T (y := 1) (v := 1) (p := 0) (c := 1) (first := 168) ⟨by omega,
      by simp [Setting.octaves, t]⟩
    (fun k (m : k < 8) => hi.2 [k] (by simp; omega)) (by simp [curves, t]) (by simp)
  have c := a (y := seenAt Z i (keyIx slotted)) (v := seenIn W i (pairAt i e).head (2 * e Bf16.pair + e Bf16.side))
      (p := 133) fun t m k => by
    have := seen _ (atKey_ok (B := slotted) (keyed_ok o m)) _ (.head _); rw [Dy.val_sub, sub_eq_zero] at this
    refine Eq.trans (by simp [seenAt, Bf16.channel, keyIx, keyed, atKey, Nemotron.row]) (this.trans ?_)
    rw [Dy.val_sum, seenIn, Int.cast_sum, sum_div, Bf16.Frame.source_top, Nat.sub_add_cancel S.ok.1.2.2.2.2.1]
    refine sum_congr rfl fun g _ => ?_
    rw [Dy.val_mul, Dy.val_whole, val_picked, Int.cast_mul, mul_div_assoc]
    simp [Bf16.Site.value, Bf16.Site.part, Dy.val_leaf, values, Bf16.site, Bf16.channel, atKey, keyed, withKey, pairAt,
        Nemotron.row,
      Nat.div_add_mod]
    exact .inl rfl
  simp only [Far.sums, List.cons_append, List.tail_cons, List.forall_mem_cons, Dy.val_sub, sub_eq_zero, c, a (y := 1) (v := 1)
      (p := 0) (by simp)]
  refine and_congr (by simp [Dy.val, Far.total, Bf16.long, Dy.leaf]) (and_comm.trans (and_congr (by simp [Dy.val, mix,
      Bf16.long, Dy.leaf]) ?_))
  split; swap; · simp [*]
  simp only [List.nil_append, List.forall_mem_singleton, Dy.val_sub, sub_eq_zero, b ‹_›]
  simp [Dy.val, revived, Bf16.long, Dy.leaf, *]
end Filled
variable (k : Known K slotted default W) (hi : ∀ q ∈ (longData K Z slotted).rtake 2, ∀ l,
    List.Forall₂ (· ≤ ·) l q.2.1 → W q.1 l = q.2.2 l)
  (of : ∀ i < layers, P.Of W i)
include k of
/-- **The held tables' constraints bound the labels.** -/
theorem tame_of (h : ∀ i < layers, (heldRules K Z slotted i).Hold W) : P.Tame := fun x m t => by
  obtain ⟨V, same, k, all⟩ := exists_fill S.ok k; obtain ⟨e, o, u⟩ := exists_pairAt m; have h := (held_congr same).1.2 (h _ m.1)
  have F : Filled P V x.layer := ⟨k, (all _).2.1 h, (all _).1.1, h, (pairs_congr same).1.2 (of _ m.1)⟩
  rw [← u] at t ⊢; rw [F.gate o t]; split; exacts [.inr ⟨rfl, (F.picks o ‹_›).2⟩, .inl rfl]
include hi
/-- **Soundness.** -/
theorem pairRules_of (h : ∀ i < layers, (heldRules K Z slotted i).Hold W ∧ (tieRules K Z slotted i).Hold W ∧ P.Summed W i) (t :
    P.Tabled) :
    ∃ V, (∀ n, ¬Unkept n → V n = W n) ∧ Known K slotted default V ∧ ∀ i < layers, ∀ R ∈ pairRules K Z slotted i, R.Hold V := by
  obtain ⟨V, same, k, all⟩ := exists_fill S.ok k; refine ⟨V, same, k, fun i lt => ?_⟩
  obtain ⟨⟨hot, low, seen⟩, n, tie⟩ := all i; obtain ⟨a, b, c⟩ := h i lt; replace a := (held_congr same).1.2 a
  have F : Filled P V i := ⟨k, n a, hot, a, (pairs_congr same).1.2 (of i lt)⟩
  have T : (tabled K Z slotted i).Hold V := fun e o => ⟨List.forall_mem_cons.2 ⟨(low e o).zero _ (.head _),
      List.forall_mem_map.2 fun j m =>
    have m := List.mem_range.1 m; (F.inTable_iff o m).2 (t _ (inside_at o lt) · j m)⟩, nofun, nofun⟩
  have s := (F.summed T (fun q m => same q.1 ?_ ▸ hi q m) fun e o => zeros (seen e o)).1 ((pairs_congr same).2.2 c)
  · have plain {R : Rules} (h : R.Hold V) : Both.Hold { plain := R } V := fun e o => ⟨h e o, nofun, nofun, nofun⟩
    refine List.forall_mem_cons.2 ⟨plain F.needs, List.forall_mem_cons.2 ⟨plain T,
        List.forall_mem_append.2 ⟨tie ((held_congr same).2.2 b),
      List.forall_mem_cons.2 ⟨plain fun e o => ⟨fun z m => ?_, nofun, nofun⟩, List.forall_mem_singleton.2 fun e o =>
        ⟨⟨nofun, nofun, nofun⟩, List.forall_mem_cons.2 ⟨zeros (seen e o) _ (.head _), s e o⟩, nofun, nofun⟩⟩⟩⟩⟩
    exact (a.of_all (.tail _ (.tail _ (.head _))) e o).zero z (List.mem_append_right _ (List.mem_append_right _ m))
  · clear * - m; revert q; rw [longData, rtake_two]; simp [Unkept]
/-- **The way back.** -/
theorem of_pairRules (h : ∀ i < layers, (∀ R ∈ pairRules K Z slotted i, R.Hold W) ∧ (hotSums K Z slotted i).Hold W) :
    P.Tabled ∧ ∀ i < layers, P.Summed W i := by
  have part i lt n {R} (m : (pairRules K Z slotted i)[n]? = some R) := (h i lt).1 R (List.mem_of_getElem? m)
  have F i lt : Filled P W i := have n e o := (part i lt 0 rfl e o).plain
    ⟨k, n, hot_of S.ok k n (h i lt).2, held_of n (part i lt 4 rfl), of i lt⟩
  refine ⟨fun x m h j lt => ?_, fun i lt => have s e o := zeros (part i lt 5 rfl e o); ((F i lt).summed (fun e o => (part i lt
      1 rfl e o).plain) hi
    fun e o z m => s e o z (List.mem_of_mem_take m)).2 fun e o z m => s e o z (List.mem_of_mem_tail m)⟩
  obtain ⟨e, o, u⟩ := exists_pairAt m; rw [← u] at h ⊢
  exact ((F _ m.1).inTable_iff o lt).1 ((part _ m.1 1 rfl e o).plain.zero _ (.tail _ (List.mem_map.2 ⟨j, List.mem_range.2 lt,
      rfl⟩))) h
end Readable.Chain
