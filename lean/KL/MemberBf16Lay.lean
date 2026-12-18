-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Lay.lean: the numbers by which a network lies in a bf16 frame, and that they are lawful. -/
import KL.MemberBf16PadMixed
import KL.MemberBf16Plain
import KL.EvalBoundsBf16
namespace KL.Eval.Bf16
open Finset
open KL.Bf16 (Layer Frame Finite Bit Normed Grid)
open KL.Bf16.Mix (Sizes)
/-- One block of each kind. Those that a layer lacks are blank. -/
structure Seat where
  (first second : RMSNorm) (attends gated : Bool) (A : Attention) (M : Mamba2) (G : MoE) (L : LatentMoE) (row : ℕ)
def Seat.block (s : Seat) (k : ℕ) : Block := if k = 0 then ⟨s.first, if s.attends then .attention s.A else .mamba2 s.M⟩ else ⟨s.second, if s.gated then .moe s.G else .latentMoE s.L⟩
/-- The first r neurons, and the rest as the one expert. -/
def MLP.halves (M : MLP) (r : ℕ) : MoE := let k := M.hidden - r
  ⟨1, k, true, 0, vec 1 fun _ => vec k (M.gate <| r + ·), vec 1 fun _ => vec k (M.up <| r + ·), vec 1 fun _ => vec M.down.size fun d => vec k (M.down d <| r + ·), { M with hidden := min M.hidden r }⟩
theorem MLP.halves_apply (M : MLP) (r n u d) : (M.halves r).apply n u d = M.apply n u d := by
  simp only [MoE.apply, MLP.apply, MLP.halves, linear, vec_get, dotQ, if_true, mul_one]
  rcases le_total M.hidden r with h | h; · simp [h]
  rw [min_eq_right h, ← sum_range_add (fun k => roundBf16 (silu (∑ i ∈ range n, u i * M.gate k i) * ∑ i ∈ range n, u i * M.up k i) * M.down d k), Nat.add_sub_cancel' h]
open Classical in
noncomputable def piece (m : ℕ) (P : ℚ → Prop) (x : ℚ) (j : ℕ) : ℚ := if h : IsSum m P x ∧ j < m then h.1.choose j else 0
theorem finite_zero : Finite 0 := ⟨0, 0, by simp⟩
theorem piece_ok {m P x j} : Finite (piece m P x j) ∧ (P 0 → P (piece m P x j)) := by
  unfold piece; split_ifs with h; exacts [have := h.1.choose_spec.1 j h.2; ⟨this.1, fun _ => this.2⟩, ⟨finite_zero, id⟩]
theorem IsSum.piece {m P x} (h : IsSum m P x) : ∑ j ∈ range m, piece m P x j = x := (sum_congr rfl fun _ k => dif_pos ⟨h, mem_range.1 k⟩).trans h.choose_spec.2.symm
def on₁ (f : ℕ → ℚ) : List ℕ → ℚ | [a] => f a | _ => 0
def on₂ (f : ℕ → ℕ → ℚ) : List ℕ → ℚ | [a, b] => f a b | _ => 0
def on₃ (f : ℕ → ℕ → ℕ → ℚ) : List ℕ → ℚ | [a, b, c] => f a b c | _ => 0
def on₄ (f : ℕ → ℕ → ℕ → ℕ → ℚ) : List ℕ → ℚ | [a, b, c, d] => f a b c d | _ => 0
section
variable {P : ℚ → Prop} (z : P 0)
include z
theorem all₁ {f} (h : ∀ a, P (f a)) (l) : P (on₁ f l) := by unfold on₁; split; exacts [h _, z]
theorem all₂ {f} (h : ∀ a b, P (f a b)) (l) : P (on₂ f l) := by unfold on₂; split; exacts [h .., z]
theorem all₃ {f} (h : ∀ a b c, P (f a b c)) (l) : P (on₃ f l) := by unfold on₃; split; exacts [h .., z]
theorem all₄ {f} (h : ∀ a b c d, P (f a b c d)) (l) : P (on₄ f l) := by unfold on₄; split; exacts [h .., z]
theorem when {p : Prop} [Decidable p] {x} (h : p → P x) : P (if p then x else 0) := by split; exacts [h ‹_›, z]
end
def cut₁ (n : ℕ) (w : Vec ℚ) (a : ℕ) : ℚ := if a < n then w a else 0
def cut₂ (m n : ℕ) (w : Mat ℚ) (a b : ℕ) : ℚ := if a < m then cut₁ n (w a) b else 0
def cut₃ (k m n : ℕ) (w : Cube ℚ) (a b c : ℕ) : ℚ := if a < k then cut₂ m n (w a) b c else 0
theorem InBf16₁.cut {n w} (h : InBf16₁ n w) (a) : Finite (cut₁ n w a) := when finite_zero (h a)
theorem InBf16₂.cut {m n w} (h : InBf16₂ m n w) (a b) : Finite (cut₂ m n w a b) := when finite_zero fun k => (h a k).cut b
theorem InBf16₃.cut {k m n w} (h : InBf16₃ k m n w) (a b c) : Finite (cut₃ k m n w a b c) := when finite_zero fun k => (h a k).cut b c
def bit (p : Prop) [Decidable p] : ℚ := if p then 1 else 0
theorem bit_ok {p : Prop} [Decidable p] : Finite (bit p) ∧ Bit (bit p) := by unfold bit; split; exacts [⟨⟨1, 0, by simp⟩, .inr rfl⟩, ⟨finite_zero, .inl rfl⟩]
abbrev Counts (y : ℚ) : Prop := 0 ≤ y ∧ IsMultiple 64 y
noncomputable def RMSNorm.numbers (N : RMSNorm) (n : ℕ) : List ℕ → ℚ := on₂ fun k => piece 4 Counts (if k = 0 then N.divisor n else N.eps / 2 ^ 64)
noncomputable def split (rows : ℕ) (T : RotaryTable) : List ℕ → ℚ := on₄ fun t i k j => if t < rows then piece 2 (|·| ≤ 7) (if k = 0 then (T t i).1 else (T t i).2) j else 0
namespace Attention
variable (A : Attention) (Z : Frame) (K : ℕ)
abbrev ratio : ℕ := A.heads / A.kv_heads
/-- The place of head h, the head at place p (none from A.heads on), and the key head that place p reads. -/
def place (h : ℕ) : ℕ := if Z.groups then h % A.ratio * K + h / A.ratio else h
def head (p : ℕ) : ℕ := if Z.groups then if p % K < A.kv_heads ∧ p / K < A.ratio then p % K * A.ratio + p / K else A.heads else p
def source (p : ℕ) : ℕ := if Z.groups then p % K else if p < A.heads then A.group p else 0
end Attention
variable (Z : Frame) (S : Sizes) (E : Ends) (K : ℕ) (s : ℕ → Seat)
/-- **The numbers.** -/
noncomputable def lay (i : ℕ) : Layer := let n := E.d_model; let A := (s i).A; let M := (s i).M; let G := (s i).G; let L := (s i).L; let H := A.heads; let h := A.head Z K; let m := M.heads / M.groups
  let side (k : ℕ) := if k = 0 then M.B else M.C; fun
  | "gain1" => on₁ (cut₁ n (s i).first.gain) | "gain2" => on₁ (cut₁ n (s i).second.gain) | "last/gain" => on₁ (cut₁ n E.norm.gain)
  | "numbers1" => (s i).first.numbers n | "numbers2" => (s i).second.numbers n | "last/numbers" => E.norm.numbers n | "scan_numbers" => M.norm.numbers M.size
  | "embedding/lines" => on₂ (cut₂ E.vocab n E.embedding) | "head/lines" => on₂ (cut₂ E.vocab n E.head) | "head/unused" => on₁ fun v => bit (E.used_tokens ≤ v)
  | "q" => on₃ fun p => cut₃ H 128 n A.q (h p) | "k" => on₃ (cut₃ A.kv_heads 128 n A.k) | "v" => on₃ (cut₃ A.kv_heads 128 n A.v) | "o" => on₃ fun d p => cut₃ n H 128 A.o d (h p)
  | "sources" => on₂ fun p g => bit (g = A.source Z K p) | "heard" => on₂ fun p g => bit (h p < H ∧ g = A.source Z K p) | "awake" => on₁ fun p => bit (h p < H)
  | "turn_q" => split E.context (A.pos.rotaryTables E.context).1 | "turn_k" => split E.context (A.pos.rotaryTables E.context).2
  | "dense" => on₂ fun _ _ => bit G.normalize | "router" => on₂ fun e => cut₂ G.experts n G.router (if e < G.experts then e else 0)
  | "gate" => on₂ (cut₂ G.shared.hidden n G.shared.gate) | "up" => on₂ (cut₂ G.shared.hidden n G.shared.up) | "down" => on₂ (cut₂ n G.shared.hidden G.shared.down)
  | "routed_gate" => on₃ fun e d k => cut₃ G.experts G.hidden n G.gate e k d | "routed_up" => on₃ fun e d k => cut₃ G.experts G.hidden n G.up e k d | "routed_down" => on₃ fun e k d => cut₃ G.experts n G.hidden G.down e d k
  | "all/tenants" => on₁ fun j => bit (if j % 2 = 0 then (s (j / 2)).attends else (s (j / 2)).gated)
  | "scan_x" => on₃ (cut₃ M.groups M.size n M.x.proj) | "scan_x_taps" => on₃ (cut₃ M.groups M.size 4 M.x.taps) | "scan_x_bias" => on₂ (cut₂ M.groups M.size M.x.bias)
  | "scan_bc" => on₄ fun k => cut₃ M.groups 128 n (side k).proj | "scan_bc_taps" => on₄ fun k => cut₃ M.groups 128 4 (side k).taps | "scan_bc_bias" => on₃ fun k => cut₂ M.groups 128 (side k).bias
  | "scan_z" => on₃ (cut₃ M.groups M.size n M.z) | "scan_step" => on₃ (cut₃ M.groups m n M.step) | "scan_out" => on₃ (cut₃ n M.groups M.size M.out)
  | "scan_gain" => on₂ fun g c => cut₁ (M.groups * M.size) M.norm.gain (g * M.size + c) | "scan_bias" => on₂ (cut₂ M.groups m M.step_bias) | "scan_skip" => on₂ (cut₂ M.groups m M.skip)
  | "scan_rate" => on₃ fun g h => piece 4 (fun y => |y| ≤ 128 ∧ IsMultiple 20 y) (cut₂ M.groups m M.rate g h)
  | "sorter" => on₂ (cut₂ L.experts n L.router) | "latent_in" => on₂ (cut₂ L.latent n L.latent_in) | "latent_out" => on₂ (cut₂ n L.latent L.latent_out)
  | "shared_up" => on₂ (cut₂ L.shared_hidden n L.shared_up) | "shared_down" => on₂ (cut₂ n L.shared_hidden L.shared_down)
  | "picked_up" => on₃ fun e l k => cut₃ L.experts L.hidden L.latent L.up e k l | "picked_down" => on₃ fun e k l => cut₃ L.experts L.latent L.hidden L.down e l k
  | "bonus" => on₂ fun e j => if e < L.experts then piece 4 (fun _ => True) (L.selection_bias e) j else -255 * 2 ^ 120
  | "live" => on₁ fun p => bit (p < L.top_k) | "scale" => on₁ fun p => if p < L.top_k then L.gain / 2 ^ 64 else 0 | "lift" => on₁ fun _ => L.shared_gain / 2 ^ 64
  | "latent_gain" => on₁ (cut₁ n L.latent_input_gain) | "shared_gain" => on₁ (cut₁ n L.shared_input_gain)
  | _ => 0
def RMSNorm.Fits (N : RMSNorm) : Prop := N.InBounds E.d_model Z.width ∧ if Z.narrow then N.dim = none ∧ N.eps = E.norm.eps else N.dim ≠ none
/-- A layer's blocks keep their ranges and have room. -/
structure Seat.Fits (i : ℕ) (s : Seat) : Prop where
  norms : s.first.Fits Z E ∧ s.second.Fits Z E
  lines : InBf16₃ s.A.heads 128 E.d_model s.A.q ∧ InBf16₃ s.A.kv_heads 128 E.d_model s.A.k ∧ InBf16₃ s.A.kv_heads 128 E.d_model s.A.v ∧ InBf16₃ E.d_model s.A.heads 128 s.A.o
  heads : if Z.groups then s.A.kv_map = none ∧ s.A.kv_heads ∣ s.A.heads ∧ s.A.kv_heads ≤ K ∧ s.A.ratio * K ≤ Z.heads else s.A.heads ≤ Z.heads ∧ s.A.kv_heads ≤ Z.sources ∧ ∀ h < s.A.heads, s.A.group h < s.A.kv_heads
  row : (Z.fixes ≠ [] → s.row < Z.rows.length) ∧ (i < Z.layers → Z.pinAt i 1 ≠ 0 → (Z.pinAt i 1).testBit s.row ∧ s.row < Z.rows.length)
  gated : (s.G.InBounds E.d_model ∧ s.G.experts ≤ Z.experts) ∧ (if Z.hidden i = 0 then s.G.hidden ≤ Z.neurons ∧ s.G.shared.hidden ≤ Z.neurons else s.G.hidden = 0 ∧ s.G.shared.hidden ≤ Z.hidden i) ∧
    (Z.routers → s.G.normalize → s.G.router = 0) ∧ (i < Z.layers → Z.pinAt i 0 < 2 → Z.hidden i = 0 → s.G.normalize.toNat = Z.pinAt i 0)
  scan : s.M.InBounds E.d_model ∧ s.M.heads = S.heads ∧ s.M.groups = S.groups
  latent : (s.L.InBounds E.d_model S.pool ∧ s.L.experts ≤ S.pool ∧ s.L.hidden ≤ S.picked ∧ s.L.shared_hidden ≤ S.shared ∧ s.L.latent = S.latent) ∧ s.L.top_k ≤ S.chosen
  vacant : (if s.attends then s.M.z = 0 ∧ ∀ C ∈ [s.M.x, s.M.B, s.M.C], C = ⟨0, 0, 0⟩ else s.A.heads = 0 ∧ s.A.kv_heads = 0) ∧ if s.gated then s.L.hidden = 0 ∧ s.L.shared_hidden = 0 else s.G.hidden = 0 ∧ s.G.shared.hidden = 0
structure Fits : Prop where
  ends : E.InBounds Z.width ∧ E.norm.Fits Z E
  sizes : Z.width < 2 ^ 14 ∧ 0 < Z.sources
  keys : Z.groups ∨ Z.keyHeads ≠ [] → 0 < K ∧ K ≤ min Z.heads Z.sources
  pinned : (Z.least ≤ E.d_model ∧ (Z.epsilon ≠ 0 → Z.narrow ∧ E.norm.eps = Z.epsilon)) ∧ (Z.used ≠ 0 → E.used_tokens = Z.used) ∧ (Z.keyHeads ≠ [] → K ∈ Z.keyHeads)
  seats : ∀ i, (s i).Fits Z S E K i
variable {Z S E K s}
theorem width_sum {n : ℕ} (h : n < 2 ^ 16) : IsSum 4 Counts n := by
  refine ⟨fun j => if j = 0 then (n / 256 * 256 : ℕ) else if j = 1 then (n % 256 : ℕ) else 0, fun j _ => ?_, by simp only [sum_range_succ]; norm_num; norm_cast; omega⟩
  have c (k : ℕ) : Counts k := ⟨k.cast_nonneg, k * 2 ^ 64, by norm_num⟩
  dsimp only; split_ifs
  exacts [⟨⟨(n / 256 : ℕ), 8, abs_le.2 (by omega), by omega, by omega, by rw [Int.cast_natCast]; norm_num⟩, c _⟩, ⟨⟨(n % 256 : ℕ), 0, abs_le.2 (by omega), by omega, by omega, by rw [Int.cast_natCast]; norm_num⟩, c _⟩, ⟨finite_zero, by simpa using c 0⟩]
theorem RMSNorm.InBounds.sums {N : RMSNorm} {g n B} (h : N.InBounds g B) (few : n < 2 ^ 16) : ∑ j ∈ range 4, N.numbers n [0, j] = N.divisor n ∧ ∑ j ∈ range 4, N.numbers n [1, j] = N.eps / 2 ^ 64 :=
  ⟨IsSum.piece (by unfold RMSNorm.divisor; rw [if_pos rfl]; split; exacts [width_sum few, (h.2.2 _ ‹_›).1]), h.2.1.1.piece⟩
theorem RMSNorm.InBounds.normed {N : RMSNorm} {g n B} (h : N.InBounds g B) (few : n < 2 ^ 16) (le : 1 ≤ n ∧ n ≤ B) : Normed B (N.numbers n) := by
  have z : Counts 0 := ⟨le_rfl, 0, by simp⟩
  refine ⟨all₂ (P := Counts) z fun _ _ => piece_ok.2 z, ?_⟩; rw [(h.sums few).1, (h.sums few).2]
  have e := mem_Icc.1 h.2.1.2; obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' (le.1.trans le.2); rw [Nat.add_sub_cancel] at e; qify at e
  refine ⟨?_, by gcongr; exact e.1, by rw [div_le_iff₀ (by positivity)]; push_cast; linarith [e.2]⟩
  unfold RMSNorm.divisor; split; · exact ⟨by exact_mod_cast le.1, by exact_mod_cast le.2⟩
  have := mem_Icc.1 (h.2.2 _ ‹_›).2; qify at this
  exact ⟨by rw [le_div_iff₀ (by positivity)]; linarith [this.1], by rw [div_le_iff₀ (by positivity)]; push_cast; linarith [this.2]⟩
namespace Fits
variable (F : Fits Z S E K s)
include F
theorem finite (i key) : ∀ l, Finite (lay Z E K s i key l) := by
  obtain ⟨⟨n₁, n₂⟩, ⟨q, k, v, o⟩, -, -, ⟨⟨⟨-, r, ⟨g, u, d⟩, e⟩, -⟩, -⟩, ⟨⟨-, ⟨nm, -⟩, ⟨x, b, c⟩, ⟨m₁, m₂, m₃⟩, ⟨m₄, m₅⟩, -⟩, -⟩, ⟨⟨⟨-, f, -, ⟨l₁, l₂⟩, ⟨l₃, l₄, l₅⟩, ⟨l₆, l₇⟩, l₈, l₉⟩, -⟩, -⟩, -⟩ := F.seats i
  obtain ⟨⟨-, n₃, e₁, e₂, -⟩, -⟩ := F.ends; have z := finite_zero
  have sd (j : ℕ) : (if j = 0 then (s i).M.B else (s i).M.C).InBounds (s i).M.groups 128 E.d_model := by split; exacts [b, c]
  have p (m P x j) := (piece_ok (m := m) (P := P) (x := x) (j := j)).1
  unfold lay; dsimp only; split
  exacts [all₁ z n₁.1.1.cut, all₁ z n₂.1.1.cut, all₁ z n₃.1.cut, all₂ z fun _ => p _ _ _, all₂ z fun _ => p _ _ _, all₂ z fun _ => p _ _ _, all₂ z fun _ => p _ _ _, all₂ z e₁.cut, all₂ z e₂.cut, all₁ z fun _ => bit_ok.1,
    all₃ z fun _ => q.cut _, all₃ z k.cut, all₃ z v.cut, all₃ z fun _ _ => o.cut _ _, all₂ z fun _ _ => bit_ok.1, all₂ z fun _ _ => bit_ok.1, all₁ z fun _ => bit_ok.1,
    all₄ z fun _ _ _ _ => when z fun _ => p .., all₄ z fun _ _ _ _ => when z fun _ => p .., all₂ z fun _ _ => bit_ok.1, all₂ z fun _ => r.cut _, all₂ z g.cut, all₂ z u.cut, all₂ z d.cut,
    all₃ z fun _ _ _ => InBf16₃.cut (fun a y => (e a y).1) .., all₃ z fun _ _ _ => InBf16₃.cut (fun a y => (e a y).2.1) .., all₃ z fun _ _ _ => InBf16₃.cut (fun a y => (e a y).2.2) .., all₁ z fun _ => bit_ok.1,
    all₃ z x.1.cut, all₃ z x.2.1.cut, all₂ z x.2.2.cut, all₄ z fun j => (sd j).1.cut, all₄ z fun j => (sd j).2.1.cut, all₃ z fun j => (sd j).2.2.cut, all₃ z m₁.cut, all₃ z m₂.cut, all₃ z m₃.cut,
    all₂ z fun _ _ => nm.1.cut _, all₂ z m₄.cut, all₂ z m₅.cut, all₃ z fun _ _ => p _ _ _, all₂ z l₃.cut, all₂ z l₄.cut, all₂ z l₅.cut, all₂ z l₆.cut, all₂ z l₇.cut, all₃ z fun _ _ _ => l₈.cut .., all₃ z fun _ _ _ => l₉.cut ..,
    all₂ z fun _ _ => by split; exacts [p .., ⟨-255, 120, by norm_num⟩], all₁ z fun _ => bit_ok.1, all₁ z fun _ => when z fun _ => (f _ (.head _)).1, all₁ z fun _ => (f _ (.tail _ (.head _))).1, all₁ z l₁.cut, all₁ z l₂.cut, fun _ => z]
theorem source_lt (i p) : (s i).A.source Z K p < Z.sources := by
  have := (F.seats i).heads; unfold Attention.source; split_ifs at this ⊢ with g h
  exacts [have k := F.keys (.inl g); (Nat.mod_lt _ k.1).trans_le (k.2.trans (min_le_right ..)), (this.2.2 p h).trans_le this.2.1, F.sizes.2]
theorem norms : ∀ q ∈ Z.norms, ∃ N : RMSNorm, N.Fits Z E ∧ lay Z E K s q.1 q.2 = N.numbers E.d_model := by
  simp only [Frame.norms, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons]
  exact ⟨fun i _ => ⟨⟨_, (F.seats i).norms.1, rfl⟩, ⟨_, (F.seats i).norms.2, rfl⟩, nofun⟩, ⟨_, F.ends.2, rfl⟩, nofun⟩
theorem few : E.d_model < 2 ^ 16 ∧ 1 ≤ E.d_model ∧ E.d_model ≤ Z.width := by have := mem_Icc.1 F.ends.1.1.1; have := F.sizes.1; omega
theorem lawful {X : KL.Bf16.Whole} (z : X.Z = Z) : X.Lawful (lay Z E K s) E.d_model K E.used_tokens (s · |>.row) := by
  subst z; have b : Bit 0 := .inl rfl; have few := F.few; have u := mem_Icc.1 F.ends.1.1.2
  have thin (t : X.Z.narrow) (q : ℕ × String) (m : q ∈ X.Z.norms) : ∑ j ∈ range 4, lay X.Z E K s q.1 q.2 [0, j] = E.d_model ∧ ∑ j ∈ range 4, lay X.Z E K s q.1 q.2 [1, j] = E.norm.eps / 2 ^ 64 := by
    obtain ⟨N, f, e⟩ := F.norms q m; have := f.2; rw [if_pos t] at this; rw [e, (f.1.sums few.1).1, (f.1.sums few.1).2, RMSNorm.divisor, this.1, this.2]; exact ⟨rfl, rfl⟩
  have mute (i h) (a : ¬(s i).A.head X.Z K h < (s i).A.heads) : (∀ g, lay X.Z E K s i "heard" [h, g] = 0) ∧ ∀ d c, lay X.Z E K s i "o" [d, h, c] = 0 := ⟨fun g => if_neg (a ·.1), fun d c => when (P := (· = 0)) rfl fun _ => if_neg a⟩
  refine ⟨F.finite, fun q m => ?_, fun i => ?_, fun i _ h _ => ⟨_, F.source_lt i h, fun _ => rfl⟩, ⟨u.1, fun v => ⟨rfl, fun a c => when (P := (· = 0)) rfl fun y => when (P := (· = 0)) rfl (F.ends.1.2.2.2.2 v (mem_Ico.2 ⟨a, y⟩) c)⟩⟩, fun _ i => ?_,
    fun f i => (F.seats i).row.1 f, fun _ i _ h _ => (em _).imp (fun a g => if_congr (and_iff_right a) rfl rfl) (mute i h), fun g => ⟨F.keys (.inl g), fun i _ h _ => (em _).imp (fun a => ?_) fun a => (mute i h a).symm⟩, fun r i _ d => ?_,
    fun t => ⟨fun q m => ⟨(thin t q m).1, (thin t q m).2.trans (thin t (0, "last/numbers") (by simp [Frame.norms])).2.symm⟩, fun d a => ?_⟩,
    ⟨F.pinned.1.1, fun e => ?_⟩, fun a => by rw [F.pinned.2.1 a], fun a => ⟨F.pinned.2.2 a, F.keys (.inr a)⟩, fun i hi => ⟨fun a => ?_, (F.seats i).row.2 hi⟩⟩
  · obtain ⟨N, f, e⟩ := F.norms q m; exact e ▸ f.1.normed few.1 few.2
  · simp only [List.forall_mem_cons]; exact ⟨all₂ b fun _ _ => bit_ok.2, all₂ b fun _ _ => bit_ok.2, all₂ b fun _ _ => bit_ok.2, nofun⟩
  · have z (T) : ∀ l, |split E.context T l| ≤ 7 := all₄ (P := (|·| ≤ 7)) (by simp) fun _ _ _ _ => when (P := (|·| ≤ 7)) (by simp) fun _ => (piece_ok (P := (|·| ≤ 7))).2 (by simp)
    simp only [List.forall_mem_cons]; exact ⟨z _, z _, nofun⟩
  · have k := (F.seats i).heads; have p := (F.keys (.inl g)).1; unfold Attention.head at a; rw [if_pos g] at a k; split_ifs at a with c; swap; · omega
    exact ⟨(Nat.div_lt_iff_lt_mul p).1 (c.2.trans_le ((Nat.le_div_iff_mul_le p).2 k.2.2.2)), if_pos (if_pos g).symm⟩
  · have := (F.seats i).gated.2.2.1 r (by by_contra c; exact zero_ne_one ((if_neg c).symm.trans d))
    exact all₂ (P := (· = 0)) rfl fun _ _ => by simp [this, cut₂, cut₁]
  · have := not_lt.2 a; exact ⟨fun v => when (P := (· = 0)) rfl fun _ => if_neg this, fun i => ⟨fun _ _ => if_neg this, fun _ => ⟨if_neg this, fun _ => when (P := (· = 0)) rfl fun _ => if_neg this⟩⟩⟩
  · rw [← (F.pinned.1.2 e).2]; exact (thin (F.pinned.1.2 e).1 (0, X.Z.firstNorm) (by unfold Frame.firstNorm Frame.norms; split <;> simp; omega)).2
  · intro y; rw [← (F.seats i).gated.2.2.2 hi a y]; show bit _ = _; cases (s i).G.normalize <;> simp [bit]
omit F in
theorem tenant (i) : lay Z E K s 0 "all/tenants" [2 * i] = bit (s i).attends ∧ lay Z E K s 0 "all/tenants" [2 * i + 1] = bit (s i).gated := by
  constructor <;> show bit _ = _ <;> simp [Nat.mul_add_div]
theorem mixed (ok : S.scan.ok) (picks : ∀ i < Z.layers, Z.pinAt i 2 ≤ (s i).L.top_k ∧ (0 < Z.pinAt i 3 → (s i).L.top_k ≤ Z.pinAt i 3)) : S.Lawful Z (lay Z E K s) E.d_model (s · |>.L.top_k) := by
  have b : Bit 0 := .inl rfl; have one (x : Bool) : (bit x = 1 ↔ x) ∧ bit x = x.toNat := by cases x <;> simp [bit]
  refine ⟨⟨all₁ b fun _ => bit_ok.2, fun _ => all₁ b fun _ => bit_ok.2⟩, fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, fun _ i => ?_, picks⟩
  · have := (F.seats i).vacant; simp only [tenant i, fun x => (one x).1]
    refine this.imp (fun h => ?_) fun h => ?_ <;> split_ifs at h ⊢ <;> simp only [List.forall_mem_cons] at h ⊢ <;> and_intros <;>
      first | exact List.forall_mem_nil _ | (funext l; first | apply all₁ (P := (· = 0)) rfl | apply all₂ (P := (· = 0)) rfl | apply all₃ (P := (· = 0)) rfl | apply all₄ (P := (· = 0)) rfl) <;> simp [h, cut₁, cut₂, cut₃, bit]
  · obtain ⟨⟨-, ⟨n, d, e⟩, -, -, -, r⟩, u, v⟩ := (F.seats i).scan; obtain ⟨-, p, -, q⟩ := of_decide_eq_true ok
    have m : S.scan.frame.width = (s i).M.size := by rw [Mamba2.size, u, v]; rfl
    have few : (s i).M.size < 2 ^ 16 ∧ 1 ≤ (s i).M.size := by have := Nat.div_le_self S.heads S.groups; rw [Mamba2.size, u, v]; change 0 < S.heads / S.groups at p; change S.heads < 256 at q; omega
    have y := n.sums few.1; have z : |(0 : ℚ)| ≤ 128 ∧ IsMultiple 20 0 := ⟨by simp, 0, by simp⟩
    rw [m]; refine ⟨⟨n.normed few.1 ⟨few.2, le_rfl⟩, y.1.trans (by rw [RMSNorm.divisor, d]), y.2.symm ▸ ?_⟩, all₃ (P := fun y => |y| ≤ 128 ∧ IsMultiple 20 y) z fun _ _ _ => (piece_ok (P := fun y => |y| ≤ 128 ∧ IsMultiple 20 y)).2 z, fun g h => ?_⟩
    · change 2 ^ 44 * (s i).M.size ≤ _ at e; qify at e; linarith
    have := when (P := fun x => |x| ≤ 128 ∧ IsSum 4 (fun y => |y| ≤ 128 ∧ IsMultiple 20 y) x) ⟨z.1, 0, fun _ _ => ⟨finite_zero, z⟩, by simp⟩ (p := g < _) fun a => when (P := fun x => |x| ≤ 128 ∧ IsSum 4 _ x) ⟨z.1, 0, fun _ _ => ⟨finite_zero, z⟩, by simp⟩ (r g a h)
    exact this.2.piece.symm ▸ this.1
  · obtain ⟨⟨⟨t, f, -⟩, -⟩, c⟩ := (F.seats i).latent; have t := (mem_Icc.1 t).1
    have e : lay Z E K s i "scale" [0] = (s i).L.gain / 2 ^ 64 := if_pos t
    have k (x : ℕ) (h : x < 2 ^ 120) : (0 : ℚ) ≤ x / 2 ^ 64 ∧ (x : ℚ) / 2 ^ 64 < 2 ^ 56 ∧ Grid 64 (x / 2 ^ 64) := ⟨by positivity, by qify at h; linarith, x, rfl⟩
    simp only [List.forall_mem_cons, e] at f ⊢; exact ⟨⟨t, c⟩, ⟨k _ f.1.2, k _ f.2.1.2, nofun⟩, fun p => ⟨rfl, rfl, rfl⟩⟩
  · simp only [List.forall_mem_cons]
    exact ⟨fun d l a => by rcases l with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> first | rfl | exact if_neg a.not_gt, fun d l a => by rcases l with _ | ⟨_, _ | _⟩ <;> first | rfl | exact if_neg a.not_gt,
      fun d l a => by rcases l with _ | ⟨_, _ | _⟩ <;> first | rfl | exact if_neg a.not_gt, nofun⟩
end Fits
end KL.Eval.Bf16
