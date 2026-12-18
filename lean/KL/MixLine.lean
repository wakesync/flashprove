-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixLine.lean: the frame with all kinds, by its sizes. -/
import KL.MixBody
import KL.MixTotal
import KL.MixExpertsTotal
import KL.MixExpertsForced
import KL.MixScanTop
import KL.MixTenants
import KL.PinKinds
import KL.MixTightTotal
namespace KL.Bf16.Mix
open Spec
/-- The sizes beside those of the exact function. -/
structure Sizes where
  (pool chosen latent picked shared heads groups : ℕ)
namespace Sizes
variable (S : Sizes) (Z : Frame) (B : Batch)
def list : List ℕ := [S.pool, S.chosen, S.latent, S.picked, S.shared, S.heads, S.groups]
def scan : Scan := ⟨S.heads, S.groups⟩
def experts : Experts := ⟨S.pool, S.chosen, S.latent, S.picked, S.shared⟩
@[noinline] def plan : Plan := ⟨Z, [S.scan.part Z], [S.experts.part Z]⟩
instance : Decidable (Z.ok B) := by unfold Frame.ok; infer_instance
def single (s : Site) : List Tenant := [(s, some (0, s.entry.second.width))]
def double (s s' : Site) : List Tenant := let n := s.entry.second.width; let w := n + s'.entry.second.width; [(s, some (0, w)), (s', some (n, w))]
/-- Attention or state space, and gated neurons or several experts. -/
def homes : List Home := let K := S.scan; let E := S.experts; (List.range Z.layers).flatMap fun i => let on (keys : List String) := ((S.plan Z).shapes i).filter (·.1 ∈ keys)
  [⟨i, 2 * i, false, on ["q", "k", "v", "awake"], fun B => single (queries Z B i) ++ double (keys Z B i) (values Z B i) ++ single (@scores Z B i B.reach) ++ [(mixes Z B i, none)]⟩,
   ⟨i, 2 * i, true, on ["scan_z", "scan_x", "scan_bc", "scan_x_bias", "scan_bc_bias"], fun B => single (K.gates B i) ++ double (K.xGates B i) (K.xs B i) ++ double (K.bcGates B i) (K.lows B i) ++ [(K.outs B i, none)]⟩,
   ⟨i, 2 * i + 1, false, on ["gate", "up", "routed_gate", "routed_up"], fun B => [false, true].flatMap fun r => double (gateSite Z B i r) (neuronSite Z B i r)⟩,
   ⟨i, 2 * i + 1, true, on ["shared_up", "picked_up"], fun B => single (E.commons B i) ++ single (E.squares B i)⟩]
def bits : ℕ := (2 * Z.layers + 7) / 8 * 8
/-- **The body**: all kinds in each layer, as tenants. -/
def bare : Core := (S.plan Z).core.housed (bits Z) (S.homes Z)
def core : Core := (S.bare Z).pinned (Z.kindRules S.chosen)
def spare (_ : ℕ) (key : String) (l : List ℕ) : ℤ := if key = "scan_numbers" then if l = [0, 0, 2] then S.scan.members * 2 ^ 11 else if l = [1, 0, 1] then S.scan.members * 2 ^ 55 else 0 else if key = "live" ∧ l = [0, 1] then 2 ^ 69 else 0
@[noinline] def tight : Tight := ⟨Z, S.scan.part Z, S.experts.part Z, S.spare⟩
/-- The homes in blocks that have both kinds. -/
def lodged : List Home := (S.homes Z).filter fun H => ((S.tight Z).kind H.layer).both (H.bit % 2)
def sparse : Core := if S.lodged Z = [] then (S.tight Z).core else (S.tight Z).core.housed (bits Z) (S.lodged Z)
/-- **The body as it is laid**: in each layer the kinds that the frame names. -/
def laid : Core := if Z.mix = [] then S.core Z else (S.sparse Z).pinned (Z.kindRules S.chosen)
/-- The weights, with plain ones for the kinds that aren't laid. -/
def filled (w : Tensors) : Tensors := if Z.mix = [] then w else (S.tight Z).filled w
def known (i : ℕ) : Both := .all (if Z.mix = [] then [@Plan.layerRules (S.plan Z) B i B.reach, @Plan.layerMore (S.plan Z) B i B.reach] else [@Tight.layerRules (S.tight Z) B i B.reach, @Tight.layerMore (S.tight Z) B i B.reach])
def ok : Bool := (Z.ok B ∧ S.scan.ok ∧ S.experts.ok) ∧ (Z.alone = [] ∧ (Z.mix ≠ [] → (S.tight Z).ok B)) ∧ ∀ H ∈ S.lodged Z, H.layer < Z.layers ∧ H.fine B (bits Z) (S.known Z B H.layer)
def vacant (C : Core) : Bool := ∀ H ∈ S.lodged Z, ∀ q ∈ H.reads, H.layer < Z.layers ∧ q.1 ∈ idleKeys ∨ ∃ x ∈ C.blank, x.1 = ⟨.weight, H.layer, q.1⟩ ∧ x.2.2 = 0 ∧ x.2.1.Nodup
def tidy : Bool := let C := if Z.mix = [] then (S.plan Z).core else (S.tight Z).core
  (if Z.mix = [] then (S.plan Z).tidy else (S.tight Z).tidy) && (((C.housed (bits Z) (S.lodged Z)).once.reads (frameKeys ++ C.onceKeys) [] && S.vacant Z C) &&
    ((S.laid Z).once.reads (frameKeys ++ C.onceKeys) [] && ∀ i < Z.layers, Z.pinAt i 2 ≤ S.chosen ∧ (0 < Z.pinAt i 3 → Z.pinAt i 2 ≤ Z.pinAt i 3)))
theorem list_inj : Function.Injective list := fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h => by simpa [list] using h
variable {S Z B} {nb ne na q st}
theorem all_lodged (e : Z.mix = []) : S.lodged Z = S.homes Z := List.filter_eq_self.2 fun H _ => by simp [Tight.kind, Kind.of, Kind.both, tight, Frame.hasScan, Frame.hasHeads, Frame.hasGated, Frame.hasMany, Frame.kind, e]; split <;> decide
theorem laid_probed (w) : (S.laid Z).probed w = (S.core Z).probed (S.filled Z w) := by unfold laid filled sparse; split_ifs <;> rfl
theorem laid_data : (S.laid Z).data B ⊆ (S.core Z).data B := by
  have k : (S.tight Z).core.data B ⊆ (S.core Z).data B := List.append_subset.2 ⟨List.subset_append_left .., fun _ m => let ⟨P, a, b⟩ := List.mem_flatMap.1 m; List.mem_append_right _ (List.mem_flatMap.2 ⟨P, Tight.under_parts a, b⟩)⟩
  unfold laid sparse; split_ifs; exacts [.refl _, k, k]
theorem unsparse {X w} (F : ((S.sparse Z).pinned (Z.kindRules S.chosen)).Format X w) : (S.tight Z).core.Format X w := by
  replace F := Core.unpinned F; unfold sparse at F; split at F; exacts [F, Core.unhoused F]
def read (j : ℕ) (other : Bool) : List String := if j = 0 then if other then ["scan_z", "scan_x", "scan_bc", "scan_x_bias", "scan_bc_bias"] else ["q", "k", "v", "awake"] else if other then ["shared_up", "picked_up"] else ["gate", "up", "routed_gate", "routed_up"]
abbrev missed (k : Kind) (s : String) : Bool := decide (s ∈ secondKeys ∧ ¬k.halves ∨ s ∈ headKeys ∧ ¬k.attends ∨ s ∈ gatedKeys ∧ ¬k.gates ∨ s ∈ scanKeys ∧ ¬k.scans ∨ s ∈ manyKeys ∧ ¬k.picks)
theorem sides {k : Kind} {j o s} (two : j < 2) (m : s ∈ read j o) : (k.both j → (missed k s || decide (s = "all/tenants")) = false) ∧ s ∉ ["all/tenants", "numbers2", "sources", "turn_q", "turn_k", "scan_numbers", "live"] := by
  obtain ⟨a, b, c, d⟩ := k; exact (by decide +kernel : ∀ j < 2, ∀ o, ∀ s ∈ read j o, ∀ a b c d, (Kind.both ⟨a, b, c, d⟩ j → (missed ⟨a, b, c, d⟩ s || decide (s = "all/tenants")) = false) ∧ s ∉ ["all/tenants", "numbers2", "sources", "turn_q", "turn_k", "scan_numbers", "live"]) j two o s m a b c d
theorem side {k : Kind} {j o s} (two : j < 2) (m : s ∈ read j o) (c : ¬k.both j) (r : missed k s = false) (mix : k.mixes) : k.usual j = !o := by
  obtain ⟨a, b, x, d⟩ := k; exact (by decide +kernel : ∀ j < 2, ∀ o, ∀ s ∈ read j o, ∀ a b c d, ¬Kind.both ⟨a, b, c, d⟩ j → missed ⟨a, b, c, d⟩ s = false → Kind.mixes ⟨a, b, c, d⟩ → Kind.usual ⟨a, b, c, d⟩ j = !o) j two o s m a b x d c r mix
variable (h : S.ok Z B) (hB : B.broad)
include h
theorem sound : (S.plan Z).Forced B := have h := (of_decide_eq_true h).1; ⟨h.1, List.forall_mem_singleton.2 (Scan.forced h.2.1), List.forall_mem_singleton.2 (Experts.forced h.2.2)⟩
theorem lone (i) : Z.hidden i = 0 := by simp [Frame.hidden, (of_decide_eq_true h).2.1.1]
theorem spares : (S.tight Z).Spare := by
  have k := (of_decide_eq_true h).1; have few : S.scan.members < 256 := (Nat.div_le_self ..).trans_lt (of_decide_eq_true k.2.1).2.2.2
  refine ⟨fun i key n => funext fun l => by simp at n; simp [tight, spare, n], fun i key l => by simp only [tight, spare]; rw [prime_val]; split_ifs <;> (rw [abs_of_nonneg (by positivity)]; omega),
    fun i W s y => ⟨s, List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun x m => ?_⟩⟩, fun i W p s y => ⟨s, List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun x m => ?_⟩⟩,
    ⟨⟨by simp [tight, Scan.part, scanKeys], rfl⟩, by simp [tight, Scan.part], by simp [tight, Experts.part]⟩, fun w x t d => ⟨fun z => by simp [tight, Scan.part, Scan.output, line, z], fun z z' => by simp [tight, Experts.part, Experts.added, line, z, z']⟩⟩
  · have : W ⟨.weight, i, "scan_numbers"⟩ = S.spare i "scan_numbers" := y _ (by decide)
    refine ⟨fun e o => ?_, fun l n => by rw [this, spare, if_pos rfl, if_neg (by rintro rfl; exact n (by simp [tops, Nemotron.Axis.limb])), if_neg (by rintro rfl; exact n (by simp [tops, Nemotron.Axis.limb]))]⟩
    simp [this, spare, Scan.is]; split_ifs <;> simp_all
  · have : W ⟨.weight, i, x.1⟩ = 0 := (y x.1 (by clear * - m; revert x; simp [Scan.shapes, Scan.matrices, scanKeys])).trans (funext fun l => by clear * - m; revert x; simp [Scan.shapes, Scan.matrices, tight, spare])
    simp [this]
  · have : W ⟨.weight, i, "live"⟩ = S.spare i "live" := y _ (by decide)
    refine ⟨fun e o => ?_, fun l n => by rw [this, spare, if_neg (by decide), if_neg (by rintro ⟨-, rfl⟩; exact n (by simp [tops, Nemotron.Axis.limb]))]⟩
    simp [show S.experts.fewest Z i = 1 by replace p : Z.pinAt i 2 ≤ 1 := p; unfold Experts.fewest; omega, this, spare, Ends.Model.is, Ex.val_upTo]; split_ifs <;> simp_all
  have : W ⟨.weight, i, x.1⟩ = 0 := (y x.1 (by clear * - m; revert x; simp [manyKeys])).trans (funext fun l => by clear * - m; revert x; simp [tight, spare])
  simp [this]
theorem sparing (e : Z.mix ≠ []) : (S.tight Z).Forced B := have k := of_decide_eq_true h; ⟨⟨k.2.1.2 e, spares h, lone h⟩, sound h, Scan.total k.1.2.1 k.1.1.2.1, Experts.total k.1.2.2⟩
omit h in
/-- **The filled weights have the format of all kinds.** -/
theorem whole (h : Z.mix ≠ [] → S.ok Z B) {w} (F : (S.laid Z).Format ⟨Z, B, nb, ne, na, q, st⟩ w) : (S.core Z).Format ⟨Z, B, nb, ne, na, q, st⟩ (S.filled Z w) := by
  unfold laid filled at *; split at F <;> rename_i e; · rwa [if_pos e]
  rw [if_neg e]; have t := sparing (h e) e; obtain ⟨sets, U, D, same, R⟩ := t.whole (unsparse F)
  obtain ⟨kinds, -⟩ := Tight.ok_is t.1.1; obtain ⟨old, V, -, rfl, R'⟩ := F
  have up (n f) : (Ex.upTo n f).names = (List.range n).flatMap fun k => (f k).names := by unfold Ex.upTo Ex.total; induction List.range n <;> simp_all [Ex.names]
  have add (a b : Ex) : (a * b).names = a.names ++ b.names ∧ (a - b).names = a.names ++ b.names ∧ (1 : Ex).names = [] := ⟨rfl, rfl, rfl⟩
  have at' (i key) : U ⟨.weight, i, key⟩ = (S.tight Z).filled V.weights i key := congrFun₂ same i key
  have lodge (c : S.lodged Z ≠ []) : (bitsOf (bits Z)).Holds V.weights ∧ ∀ H ∈ S.lodged Z, ∀ a ∈ H.once, ∀ x, Ok x → prime ∣ a.val V x := by
    unfold sparse at old R'; rw [if_neg c] at old R'
    exact ⟨old _ (List.mem_append_right _ (.head _)), fun H m a k x o => ((((R'.of_all (.tail _ (.head _))).of_all (.head _)).of_all (.tail _ (.head _))) x o).zero a (List.mem_flatMap.2 ⟨H, m, k⟩)⟩
  have home {i j} (hi : i < Z.layers) (two : j < 2) : ∃ H ∈ S.homes Z, H.layer = i ∧ H.bit % 2 = j := by
    interval_cases j; exacts [⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, .head _⟩, rfl, by simp⟩, ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, .tail _ (.tail _ (.head _))⟩, rfl, by simp⟩]
  refine ⟨List.forall_mem_append.2 ⟨fun x m => sets x (List.mem_append_left _ m), List.forall_mem_cons.2 ⟨fun x o => ?_, fun x m => sets x (List.mem_append_right _ m)⟩⟩, U, D, same,
    .all (List.forall_mem_cons.2 ⟨R.of_all (.head _), List.forall_mem_singleton.2 (.all (List.forall_mem_cons.2 ⟨.all (List.forall_mem_cons.2 ⟨R.of_all (.tail _ (.head _)), List.forall_mem_singleton.2 fun x o => ⟨?_, nofun, nofun⟩⟩),
      List.forall_mem_singleton.2 fun x o => ⟨List.forall_mem_flatMap.2 fun i m a k => ?_, nofun, nofun⟩⟩))⟩)⟩
  · simp only [bitsOf, Nemotron.vals_each, List.map, List.cons_append, List.nil_append, Tight.filled, if_true, List.headD_cons, List.tail_cons, List.cons.injEq, and_true]
    split <;> rename_i c
    · obtain ⟨H, m, a, b⟩ := home c.1 (Nat.mod_lt _ two_pos); simpa [bitsOf] using (lodge (List.ne_nil_of_mem (List.mem_filter.2 ⟨m, a ▸ b ▸ c.2⟩))).1 x o
    exact ⟨_, by split <;> norm_num, Tight.bit_has _ ⟨rfl, rfl, rfl⟩, fun k hk => Tight.bit_limbs _ hk⟩
  · refine List.forall_mem_flatMap.2 fun H m => List.forall_mem_map.2 fun y u => ?_
    obtain ⟨i, hi, m'⟩ := List.mem_flatMap.1 m; replace hi := List.mem_range.1 hi; have mix := (kinds i hi).1
    have bit (j) (two : j < 2) : (2 * i + j) / 2 = i ∧ (2 * i + j) % 2 = j := by omega
    have is (j) (two : j < 2) (c : ¬((S.tight Z).kind i).both j) : prime ∣ (Bf16.Whole.counted 0 "all/tenants" [.num (2 * i + j)] 0).val U x - if ((S.tight Z).kind i).usual j then 1 else 0 := by
      simp only [Bf16.Whole.counted, Ex.val_upTo, Finset.sum_range_succ, Ex.val_mul, Ex.val_num, Ex.val_leaf, at', Tight.filled, vals, List.map, Ix.val, List.cons_append, List.nil_append, List.headD_cons, bit j two, c]
      cases ((S.tight Z).kind i).usual j <;> simp <;> decide +kernel
    have none {key} (c : (S.tight Z).lacks ⟨.weight, i, key⟩) (n : key ∉ ["all/tenants", "numbers2", "sources", "turn_q", "turn_k", "scan_numbers", "live"]) : U ⟨.weight, i, key⟩ = 0 :=
      (at' ..).trans ((Tight.filled_spare c fun m => n (by revert m; simp; tauto)).trans (t.1.2.1.zero _ _ fun m => n (by revert m; simp; tauto)))
    have L : H.layer = i ∧ ∃ j < 2, H.bit = 2 * i + j ∧ y.1 ∈ read j H.other := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m'
      rcases m' with rfl | rfl | rfl | rfl <;> have := of_decide_eq_true (List.mem_filter.1 u).2; exacts [⟨rfl, 0, two_pos, rfl, by simpa [read] using this⟩, ⟨rfl, 0, two_pos, rfl, by simpa [read] using this⟩, ⟨rfl, 1, one_lt_two, rfl, by simpa [read] using this⟩, ⟨rfl, 1, one_lt_two, rfl, by simpa [read] using this⟩]
    obtain ⟨rfl, j, two, b, key⟩ := L; generalize hk : (S.tight Z).kind H.layer = k at *
    have has := @Tight.lacks_eq (S.tight Z) H.layer y.1 .weight; rw [hk] at has
    by_cases c : k.both j
    · have := (lodge (List.ne_nil_of_mem (List.mem_filter.2 ⟨m, by rw [hk, b, (bit j two).2]; exact c⟩))).2 H (List.mem_filter.2 ⟨m, by rw [hk, b, (bit j two).2]; exact c⟩) _ (List.mem_map_of_mem u) x o
      have g : U ⟨.weight, H.layer, y.1⟩ = V ⟨.weight, H.layer, y.1⟩ := (at' ..).trans (Tight.filled_has (by rw [Tight.gone, has]; exact (sides two key).1 c))
      have v : (Bf16.Whole.counted 0 "all/tenants" [.num H.bit] 0).val U x = (Bf16.Whole.counted 0 "all/tenants" [.num H.bit] 0).val V x := by
        simp [Bf16.Whole.counted, Ex.val_upTo, at', Tight.filled, b, bit j two, hk, c, show H.layer < (S.tight Z).Z.layers from hi, World.weights]
      unfold Home.vacant Home.read at this ⊢; split at this <;> rename_i r <;> simpa [r, v, g] using this
    cases r : (S.tight Z).lacks ⟨.weight, H.layer, y.1⟩
    · have w := is j two c; rw [← b] at w; rw [has] at r
      refine Dvd.dvd.mul_right ?_ _; unfold Home.vacant
      have : k.usual j = !H.other := side two key c r mix
      rw [this] at w; cases e' : H.other <;> simp [e'] at w ⊢; exacts [dvd_sub_comm.1 w, w]
    simp [Home.read, none r (sides (k := k) two key).2]
  have := ((R'.of_all (.tail _ (.head _))).of_all (.tail _ (.head _)) x o).zero a (List.mem_flatMap.2 ⟨i, m, k⟩)
  have c : ((S.tight Z).kind i).picks := by_contra fun c => by have := (kinds i (List.mem_range.1 m)).2.2.2 c; simp [Frame.kindPins, show Z.pinAt i 3 = 0 from this.2, show ¬1 < Z.pinAt i 2 from not_lt.2 this.1] at k
  have y : U ⟨.weight, i, "live"⟩ = V ⟨.weight, i, "live"⟩ := (at' ..).trans (Tight.filled_has (by simp [Tight.gone, Tight.lacks_eq, c, secondKeys, headKeys, gatedKeys, scanKeys]))
  rwa [a.val_congr x (W := V) (W' := U) (by revert a; simp +contextual [Frame.kindPins, Bf16.Whole.counted, up, add, Ex.names, or_imp, forall_and, y])]
omit h in
/-- The bits name kinds that the frame has, and a layer without a second block adds nothing there. -/
theorem named (h : Z.mix ≠ [] → S.ok Z B) (w) {i} (hi : i < Z.layers) : let T := numbers (S.filled Z w); (if T 0 "all/tenants" [2 * i] = 1 then Z.hasHeads i else Z.hasScan i) ∧
    if Z.hasGated i ∨ Z.hasMany i then (if T 0 "all/tenants" [2 * i + 1] = 1 then Z.hasGated i else Z.hasMany i) = true else ∀ x d, gatedSum Z (T i) x d + S.experts.added Z (T i) x d = 0 := by
  intro T; by_cases e : Z.mix = []; · simp [Frame.hasScan, Frame.hasHeads, Frame.hasGated, Frame.hasMany, Frame.kind, e, show Nat.testBit 15 0 ∧ Nat.testBit 15 1 ∧ Nat.testBit 15 2 ∧ Nat.testBit 15 3 by decide]
  have t := sparing (h e) e; have mix := ((Tight.ok_is t.1.1).1 i hi).1
  have bit (j) (two : j < 2) (c : ¬((S.tight Z).kind i).both j) : T 0 "all/tenants" [2 * i + j] = if ((S.tight Z).kind i).usual j then 1 else 0 := by
    have : (2 * i + j) / 2 = i ∧ (2 * i + j) % 2 = j := by omega
    simp only [T, filled, if_neg e, numbers_eq, Spec.limbed, Finset.sum_range_succ, Tight.filled, if_true, List.cons_append, List.nil_append, List.headD_cons, this, c]
    cases ((S.tight Z).kind i).usual j <;> simp <;> norm_num
  have none {key} (c : (S.tight Z).lacks ⟨.weight, i, key⟩) (n : key ∉ ["all/tenants", "numbers2", "sources", "turn_q", "turn_k", "scan_numbers", "live"]) : T i key = 0 := funext fun l => by
    simp only [T, filled, if_neg e]; rw [numbers_eq, (Tight.filled_spare c fun m => n (by revert m; simp; tauto)).trans (t.1.2.1.zero _ _ fun m => n (by revert m; simp; tauto))]; simp [Spec.limbed]
  have a := bit 0 two_pos; have b := bit 1 one_lt_two; have l := @Tight.lacks_eq (S.tight Z) i
  simp only [Tight.kind, Kind.of, Kind.both, Kind.usual, Kind.mixes, Kind.halves, show (S.tight Z).Z = Z from rfl, add_zero, if_true, one_ne_zero, if_false] at a b mix l
  refine ⟨by revert a mix; cases Z.hasHeads i <;> cases Z.hasScan i <;> simp +contextual, ?_⟩
  split <;> rename_i c; · revert b c; cases Z.hasGated i <;> cases Z.hasMany i <;> simp +contextual
  rw [not_or] at c; intro x d
  simp [gatedSum, Experts.added, line, none (key := "down") (by simp [l, c, gatedKeys]) (by simp), none (key := "routed_down") (by simp [l, c, gatedKeys]) (by simp), none (key := "latent_out") (by simp [l, c, manyKeys]) (by simp), none (key := "shared_down") (by simp [l, c, manyKeys]) (by simp)]
omit h in
theorem filled_ends {w key} (m : key ∈ lastingKeys) : S.filled Z w 0 key = w 0 key := by
  unfold filled; split; · rfl
  exact Tight.filled_has (by rw [Tight.gone, ← Tight.core_lacks, Core.keeps m]; revert key; decide)
include hB
theorem forced : (S.laid Z).Forced ⟨Z, B, nb, ne, na, q, st⟩ := by
  unfold laid sparse; split_ifs with e; exacts [(Plan.forced (sound h) (lone h) hB).housed.pinned, (Tight.forced (sparing h e) hB).pinned, (Tight.forced (sparing h e) hB).housed.pinned]
omit h hB in
theorem under {C : Core} {n l} {W : World} : (Ends.Lies (C.housed n l).blank W → Ends.Lies C.blank W) ∧ ((∀ x ∈ (C.housed n l).sets, x.Holds W.weights) → ∀ x ∈ C.sets, x.Holds W.weights) :=
    ⟨(·.mono (List.subset_cons_self ..)), fun s x m => s x (.tail _ m)⟩
omit h hB in
theorem keys {C : Core} {n l R} (p : ((C.housed n l).pinned R).once.reads (frameKeys ++ C.onceKeys) []) : ((C.housed n l).pinned R).once.reads (frameKeys ++ (C.housed n l).onceKeys) [] := p
theorem total (t : S.tidy Z) : (S.laid Z).Total ⟨Z, B, nb, ne, na, q, st⟩ := by
  obtain ⟨k, -, l⟩ := of_decide_eq_true h; obtain ⟨t, r⟩ := Bool.and_eq_true_iff.1 t; obtain ⟨r, p⟩ := Bool.and_eq_true_iff.1 r; obtain ⟨r, z⟩ := Bool.and_eq_true_iff.1 r; obtain ⟨p, free⟩ := Bool.and_eq_true_iff.1 p; replace z := of_decide_eq_true z
  have picks {W : World} {i} (hi : i < Z.layers) (y : Ends.Lies (S.experts.blank Z i) W) (L : Among.Holds ⟨i, "live", Nemotron.each [Experts.turn], 0, 1, 0⟩ W.weights) : Z.Picks S.chosen W.weights i := by
    have f := of_decide_eq_true free i hi; have c : S.chosen ≤ 32 := k.2.2.1.2.2.1
    have live {p} (hp : p ≤ 31) : numbers W.weights i "live" [p] = if p < S.experts.fewest Z i then 1 else 0 := by
      have := Experts.blank_live (E := S.experts) (Z := Z) (i := i) y p
      simp [numbers_eq, Spec.limbed, Finset.sum_range_succ, this _ hp]; split <;> norm_num
    exact ⟨fun a => ⟨L, by omega, (live (by omega)).trans (if_pos (by unfold Experts.fewest experts; dsimp only; omega))⟩, fun a b => ⟨L, (live (by omega)).trans (if_neg (by unfold Experts.fewest experts; dsimp only; omega))⟩⟩
  have part {C : Core} {f g : ℕ → Both} {a b c} (x : C.rules B = .all (a :: b :: (List.range Z.layers).map f)) (y : C.more B = .all (c :: (List.range Z.layers).map g)) (e : ∀ i, S.known Z B i = .all [f i, g i]) (L) (r : (C.rules B).Hold L ∧ (C.more B).Hold L) (H) (m : H ∈ S.lodged Z) :
      (S.known Z B H.layer).Hold L := have u := List.mem_range.2 (l H m).1
    e _ ▸ .all (List.forall_mem_cons.2 ⟨(x ▸ r.1).of_all (.tail _ (.tail _ (List.mem_map_of_mem u))), List.forall_mem_singleton.2 ((y ▸ r.2).of_all (.tail _ (List.mem_map_of_mem u)))⟩)
  unfold laid at p ⊢; by_cases e : Z.mix = [] <;> simp only [e, if_true, if_false] at t r z p ⊢
  · refine .pinned ?_ p fun W y s V v => Frame.picks_pass k.2.2.1.2.2.1 fun i hi => v ▸ picks hi (y.mono fun _ m => .tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, .tail _ (List.mem_flatMap.2 ⟨_, .tail _ (.head _), m⟩)⟩))
      (s _ (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by simp [plan, Plan.parts, Part.sets, Experts.part, Experts.shapes, Experts.span]⟩)))
    rw [bare, ← all_lodged e]
    exact (Plan.total (sound h) ⟨t, List.forall_mem_singleton.2 (Scan.total k.2.1 k.1.2.1), List.forall_mem_singleton.2 (Experts.total k.2.2)⟩ (lone h) hB).housed (R := S.known Z B) (part rfl rfl fun _ => by rw [known, if_pos e]) (l · · |>.2) r rfl z
  have T := Tight.total (nb := nb) (ne := ne) (na := na) (q := q) (sb := st) (sparing h e) t hB
  have keeps (W : World) (y : Ends.Lies (S.tight Z).core.blank W) (s : ∀ x ∈ (S.tight Z).core.sets, x.Holds W.weights) (V : World) (v : V.weights = W.weights) : (Z.kindRules S.chosen).Hold V := Frame.picks_pass k.2.2.1.2.2.1 fun i hi => v ▸ by
    by_cases c : ((S.tight Z).kind i).picks; swap
    · have := ((Tight.ok_is (sparing h e).1.1).1 i hi).2.2.2 c; exact ⟨fun a => absurd a (not_lt.2 this.1), fun a => absurd a (by rw [show Z.pinAt i 3 = 0 from this.2]; simp)⟩
    have m : S.experts.part Z ∈ ((S.tight Z).at i).parts := List.mem_append_right _ (by simp only [Tight.plan, c, if_true]; exact .head _)
    exact picks hi (y.mono fun _ u => Tight.mem_layers hi (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, m, u⟩))) (s _ (Tight.mem_layers hi (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, m, by simp [Part.sets, Experts.part, Experts.shapes, Experts.span]⟩))))
  unfold sparse at p ⊢; split_ifs at p ⊢; · exact T.pinned p keeps
  exact (T.housed (R := S.known Z B) (part rfl rfl fun _ => by rw [known, if_neg e]) (l · · |>.2) r (by simp [Tight.core_lacks, Tight.lacks_eq, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys]) z).pinned (keys p)
    fun W y s => keeps W (under.1 y) (under.2 s)
end Sizes
end KL.Bf16.Mix
