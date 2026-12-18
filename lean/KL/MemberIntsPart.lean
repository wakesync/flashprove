-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberIntsPart.lean: a member's layer in the frame. -/
import KL.MemberIntsHalf
namespace KL.Eval.Transformer
open Finset KL.Eval.Int Allow.DenseEq
open Ints (Layer word)
open Conditions (Everywhere innerOver IsSingle)
/-- The bounds, with the frame's steps. -/
def _root_.KL.Eval.Int.Shared.Held (S : Shared) (E : Ends) : Prop := let n := rowsFor E.context
  (S.kvHeads ∈ Icc 1 32 ∧ 4 ∣ S.kvHeads ∧ S.ratio ∈ Icc 1 16 ∧ S.experts ≤ 512 ∧ 32 ∣ S.experts ∧ S.expertGroups ≤ 64) ∧ RootsFit E.dModel S.ω S.ρ ∧ IsUnsigned 14 S.τ ∧
  ∀ p < 64, RotationFits n (S.turn p) (S.amplitude p) ∧ ∀ t < n, let z := angles n (S.turn p) (S.amplitude p) t; z.1 ^ 2 + z.2 ^ 2 ≤ S.τ ^ 2
/-- A layer with its helpers, and P parts of G groups. -/
structure Part where
  (A : Attention) (W : AttentionWeights) (B : FeedForward) (mlp : MLPWeights) (router : Mat ℤ) (experts : Vec MLPWeights) (H : Helpers) (own routed : Half) (ε g L : ℤ) (P G : ℕ)
def Takes (ε g L e : ℤ) (b c : ℕ) (ℓ : ℤ) : Prop := (IsUnsigned 90 ε ∧ IsUnsigned 44 g ∧ IsUnsigned b L) ∧ e ^ 2 ≤ ε ∧ ℓ ^ 2 + ε < L ^ 2 ∧ L < 2 ^ b ∧ g * L < 2 ^ 32 * (2 ^ c - 1)
theorem takes_of {ε g e b c ℓ} (h : NormTakes ε g e b c ℓ) : ∃ L, Takes ε g L e b c ℓ := let ⟨x, y, z, L, u, v, w⟩ := h; ⟨L, ⟨x, y, u⟩, z, v, u.2, w⟩
def closing (ε g L : ℤ) : List (String × ℕ × ℤ) := [("outer_eps", 90, ε), ("gain", 44, g), ("longest", 56, L)]
theorem Takes.types {ε g L e b c ℓ} (h : Takes ε g L e b c ℓ) (le : b ≤ 56) : ∀ s ∈ closing ε g L, IsUnsigned s.2.1 s.2.2 := by
  simp only [closing, List.forall_mem_cons]; exact ⟨h.1.1, h.1.2.1, ⟨h.1.2.2.1, h.1.2.2.2.trans_le (pow_le_pow_right₀ one_le_two le)⟩, nofun⟩
namespace Part
variable (X : Part) (S : Shared) (E : Ends)
def blocks : List Int.Block := [.attention X.A X.W, .feedForward X.B X.mlp X.router X.experts]
def groups : ℕ := if X.B.routed.isSome then S.expertGroups else 0
structure Ok : Prop where
  form : X.A.Fixed E.context ∧ X.A.Shaped ∧ X.A.Placed S E.context
  heads : X.A.Fits X.W X.H S E
  cap : IsUnsigned 44 X.H.κ' ∧ X.H.κ' * ((S.ρ + 15362) ^ 2 + 225 * E.dModel) ≤ (1024 * maxSum) ^ 2
  parts : X.P ∈ Icc 1 4 ∧ X.G ∈ Icc 1 64
  own : (X.own.M = X.B.mlp ∧ X.own.curve = X.H.curve) ∧ X.own.Plain (X.P * X.G) ∧ X.own.Ranged (X.P * X.G) ∧ Short (X.P * X.G) E.dModel X.mlp X.H.κ'
  routed : ∀ R ∈ X.B.routed, (R = ⟨S.experts, .int 16, .sigmoid11 32, X.routed.M⟩ ∧ X.routed.curve = X.H.expertCurve ∧ 0 < S.experts ∧ 0 < S.expertGroups) ∧ X.routed.Plain S.expertGroups ∧ X.routed.Ranged S.expertGroups ∧
    (Format.int 16).Holds S.experts E.dModel X.router ∧ ∀ e < S.experts, Short S.expertGroups E.dModel (X.experts e) X.H.κ'
  lengths : LengthsFit X.A X.B X.H S.ω
  norm : X.B.residual.norm = outerNorm 37 X.ε X.g ∧ Takes X.ε X.g X.L 221184 53 36 X.H.ℓ₂
def singles : List (String × ℕ × ℤ) := closing X.ε X.g X.L ++ [("turns", 1, if X.A.pos.isSome then 1 else 0), ("boost", 22, X.A.scoreScale), ("weight", 22, X.A.outScale), ("keep", 22, X.B.residual.scale), ("inner_eps", 90, X.A.norm.eps),
  ("root", 14, X.H.ϱ), ("peak", 22, X.H.π), ("middle", 56, X.H.ℓ₁), ("end", 56, X.H.ℓ₂), ("cap", 44, X.H.κ), ("inner_cap", 44, X.H.κ'), ("often", 16, X.H.μ)]
def headItems : List Item := let K := S.kvHeads; let Q := S.ratio; let D := E.dModel
  let key name (M : Mat ℤ) : Item := ⟨(name, [32, 2, 64, 3, 8192], true, 8), [K, 2, 64, 3, D], fun | [h, p, c, j, d] => M (128 * h + (64 * p + c)) (D * j + d) | _ => 0⟩
  let first name (v : Vec ℤ) : Item := ⟨(name, [32, 2, 64], true, 23), [K, 2, 64], fun | [h, p, c] => v (128 * h + (64 * p + c)) | _ => 0⟩
  let two name b (f : ℕ → ℤ) : Item := ⟨(name, [16, 32], false, b), [Q, K], fun | [g, h] => f (K * g + h) | _ => 0⟩
  let one name b (f : ℕ → ℤ) : Item := ⟨(name, [32], false, b), [K], (f <| ·.headD 0)⟩
  [⟨("q", [16, 32, 2, 64, 3, 8192], true, 8), [Q, K, 2, 64, 3, D], fun | [g, h, p, c, j, d] => X.W.q (128 * (K * g + h) + (64 * p + c)) (D * j + d) | _ => 0⟩, key "k" X.W.k, key "v" X.W.v,
    ⟨("o", [8192, 16, 32, 2, 64], true, 10), [D, Q, K, 2, 64], fun | [d, g, h, p, c] => X.W.out d (128 * (K * g + h) + (64 * p + c)) | _ => 0⟩, first "first_k" X.W.firstK, first "first_v" X.W.firstV,
    ⟨("words/q", [16, 32, 64], false, 16), [Q, K, 64], fun | [g, h, c] => (X.A.qScale.getD (K * g + h) []).getD c 0 | _ => 0⟩, ⟨("words/k", [32, 64], false, 16), [K, 64], fun | [h, c] => (X.A.kScale.getD h []).getD c 0 | _ => 0⟩,
    two "words/o" 44 (X.A.pvScale.getD · 0), two "words/q_reach" 40 X.H.qRadius, two "words/q_length" 22 X.H.qLength, one "words/k_reach" 40 X.H.kRadius, one "words/k_length" 22 X.H.kLength]
/-- The expert at a place of the frame. -/
def housed {α} (f : ℕ → α) (z : α) (e : ℕ) : α := if e % 64 < S.experts / 8 then f (S.experts / 8 * (e / 64) + e % 64) else z
def switch (name : String) (p : Prop) [Decidable p] : Item := lone ("mask/ints/" ++ name) 1 1 (if p then 1 else 0)
def feedItems : List Item := let D := E.dModel
  (halfWords X.own "" (X.P * X.G) 256 ++ halfLines "" (X.P * X.G) 256 D [] fun _ => X.mlp) ++ (halfWords X.routed "routed_" (X.groups S) 64 ++ halfLines "routed_" (X.groups S) 64 D [512] (housed S X.experts ⟨0, 0, 0⟩ <| ·.headD 0)) ++
  [⟨("router", [512, 8192], true, 16), [if X.B.routed.isSome then 512 else 0, D], fun | [e, c] => housed S (X.router · c) 0 e | _ => 0⟩]
def switches (far : Bool) : List Item := [switch "block" True, switch "plain" X.B.routed.isNone, switch "experts" X.B.routed.isSome] ++ if far then [switch "near" X.A.mask.isSome, switch "far" X.A.mask.isNone] else []
def core (far : Bool) : List Item := X.singles.flatMap single ++ (X.headItems S E ++ (X.feedItems S E ++ X.switches far))
def masks : List Item := [run "mask/dense" 4 X.P, run "mask/dense*" 4 X.P, run "mask/dense_groups" 64 X.G, run "mask/dense_groups*" 64 X.G]
variable {X S E}
theorem of {A W B mlp router experts H P G} (a : A.Fixed E.context ∧ A.Shaped ∧ A.Placed S E.context) (b : Attention.Fits A W H S E) (c : FeedForward.Fits B mlp router experts H S E.dModel) (d : LengthsFit A B H S.ω)
    (p : (P ∈ Icc 1 4 ∧ G ∈ Icc 1 64) ∧ B.mlp.hidden = 128 * (P * G)) : ∃ X : Part, X.blocks = [.attention A W, .feedForward B mlp router experts] ∧ (X.P = P ∧ X.G = G) ∧ X.Ok S E := by
  obtain ⟨Y, y, y₁, y₂⟩ := half_of c.2.1.2.1 p.2; obtain ⟨ε, g, n, t⟩ := d.2.2.2.2.2; obtain ⟨L, t⟩ := takes_of t
  obtain ⟨Z, z⟩ : ∃ Z : Half, ∀ R ∈ B.routed, (Z.M = R.expert ∧ Z.curve = H.expertCurve) ∧ Z.Plain S.expertGroups ∧ Z.Ranged S.expertGroups := by
    cases e : B.routed; · exact ⟨Y, fun _ => nofun⟩
    have r := c.2.2 _ e; obtain ⟨Z, z⟩ := half_of r.2.2.1 r.1.2.2.1; exact ⟨Z, by rintro _ ⟨⟩; exact z⟩
  refine ⟨⟨A, W, B, mlp, router, experts, H, Y, Z, ε, g, L, P, G⟩, rfl, ⟨rfl, rfl⟩, a, b, c.1, p.1, ⟨y, y₁, y₂, y₁.short (y.1 ▸ c.2.1.2.2)⟩, fun R m => ?_, d, n, t⟩
  obtain ⟨⟨e, r₁, -, r₂⟩, r₃, -, r₄⟩ := c.2.2 R m; obtain ⟨⟨z₁, z₂⟩, z₃, z₄⟩ := z R m
  rw [e] at r₃ r₄; exact ⟨⟨z₁ ▸ e, z₂, r₁, r₂⟩, z₃, z₄, r₃, fun j l => z₃.short (z₁ ▸ r₄ j l)⟩
theorem housed_cases {α} (d : 8 ∣ S.experts) (f : ℕ → α) (z) {e} (l : e < 512) : housed S f z e = z ∨ ∃ j < S.experts, housed S f z e = f j := by
  obtain ⟨m, d⟩ := d; unfold housed; rw [d, Nat.mul_div_cancel_left _ (by decide)]; split; swap; · exact .inl rfl
  exact .inr ⟨_, mul_comm 8 m ▸ below ‹_› (by omega), rfl⟩
theorem housed_place {α} (d : 8 ∣ S.experts ∧ S.experts ≤ 512) (f : ℕ → α) (z) {e} (l : e < S.experts) : place S e < 512 ∧ housed S f z (place S e) = f e := by
  have m : 0 < S.experts / 8 ∧ S.experts / 8 ≤ 64 := by omega
  have := (Says.Menu.placed_iff m).2 ⟨e, by omega, rfl⟩
  exact ⟨this.1, by unfold housed place; rw [if_pos this.2, (Says.Menu.placed_parts m e).1, (Says.Menu.placed_parts m e).2, Nat.div_add_mod]⟩
variable (ok : X.Ok S E)
include ok
theorem Ok.ranged : X.routed.Ranged (X.groups S) := by unfold groups; cases e : X.B.routed; exacts [nofun, (ok.routed _ e).2.2.1]
theorem Ok.typed : ∀ s ∈ X.singles, IsUnsigned s.2.1 s.2.2 := by
  have a := ok.heads.1.2.2.2; have b := ok.lengths.1; simp only [List.forall_mem_cons] at a
  refine List.forall_mem_append.2 ⟨ok.norm.2.types (by decide), ?_⟩; simp only [List.forall_mem_cons, a, b, ok.cap.1, bit_ok, true_and]
  exact ⟨⟨a.2.2.2.2.2.2.1.1, a.2.2.2.2.2.2.1.2.trans (by norm_num)⟩, nofun⟩
theorem Ok.formats : X.A.qkv.weights = .int 8 ∧ X.A.out = .int 10 ∧ X.A.firstKv = .int 23 ∧ X.A.softmax.curve = .exp16 17 ∧ X.A.pvShift = (if E.context ≤ 1024 then 40 else 43) ∧ X.A.minReciprocal = (if E.context ≤ 1024 then 0 else 18) ∧ X.A.norm.code = .code11x2 := by
  rw [ok.form.1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
variable (f : S.Held E) (le : E.dModel ≤ 8192)
include f
theorem Ok.short {e} (l : e < 512) : Short (X.groups S) E.dModel (housed S X.experts ⟨0, 0, 0⟩ e) X.H.κ' := by
  unfold groups; cases r : X.B.routed; · exact short_none
  obtain z | ⟨j, a, z⟩ := housed_cases (dvd_trans (by decide) f.1.2.2.2.2.1) X.experts ⟨0, 0, 0⟩ l <;> rw [z]; exacts [short_zero ok.cap.1.1, (ok.routed _ r).2.2.2.2 j a]
include le
theorem Ok.items (far) : ∀ q ∈ X.core S E far ++ X.masks, q.Ok := by
  have p := ok.parts; have s := f.1; simp only [mem_Icc] at p s; have pg : X.P * X.G ≤ 256 := Nat.mul_le_mul p.1.2 p.2.2
  have r : X.groups S ≤ 64 := by unfold groups; split <;> omega
  simp only [core, feedItems, switches, List.forall_mem_append]
  refine ⟨⟨List.forall_mem_flatMap.2 fun s m => single_ok (ok.typed s m), ?_, ⟨⟨⟨words_ok ok.own.2.2.1 pg, lines_ok (fun _ _ => ok.own.2.2.2) ⟨pg, le⟩⟩, words_ok ok.ranged r,
    lines_ok (by rintro _ (_ | ⟨a, -⟩); exact ok.short f a) ⟨r, le⟩⟩, List.forall_mem_singleton.2 ⟨by simp [le]; split <;> simp, ?_⟩⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨⟨a, b, c, -⟩, -, ⟨k, -⟩, q⟩ := ok.heads; simp only [ok.formats, ok.form.2.2.1, List.forall_mem_cons] at a b c k q
    simp only [headItems, List.forall_mem_cons, Item.Ok, ev_cons, ev_nil, Slot.Has, List.forall₂_cons, le, s, le_refl, List.Forall₂.nil, and_self, true_and, if_true, Bool.false_eq_true, if_false, List.headD_cons]
    have n {h p c n : ℕ} (x : h < n) (y : p < 2) (z : c < 64) : 128 * h + (64 * p + c) < 128 * n := by omega
    have d {j c} (x : j < 3) (y : c < E.dModel) := mul_comm E.dModel 3 ▸ below y x
    exact ⟨fun _ u _ v _ w _ x _ y _ z => a.1 _ (n (below v u) w x) _ (d y z), fun _ v _ w _ x _ y _ z => a.2.1 _ (n v w x) _ (d y z), fun _ v _ w _ x _ y _ z => a.2.2.1 _ (n v w x) _ (d y z),
      fun _ z _ u _ v _ w _ x => b _ z _ (n (below v u) w x), fun _ v _ w _ x => (c _ (n v w x)).1, fun _ v _ w _ x => (c _ (n v w x)).2, fun _ u _ v => (q _ (below v u)).1.1.1.2.2, fun _ v => (k _ v).1.2.2,
      fun _ u _ v => (q _ (below v u)).1.2.2.1, fun _ u _ v => (q _ (below v u)).1.1.1.1, fun _ u _ v => (q _ (below v u)).1.1.1.2.1, fun _ v => (k _ v).1.1, fun _ v => (k _ v).1.2.1, nofun⟩
  · simp only [ev_cons, ev_nil]; intro e l c m; cases r : X.B.routed <;> rw [r] at l; · cases l
    obtain z | ⟨j, a, z⟩ := housed_cases (dvd_trans (by decide) s.2.2.2.2.1) (X.router · c) 0 l <;> rw [z]; exacts [Slot.zero _, (ok.routed _ r).2.2.2.1 j a c m]
  · simp only [List.forall_mem_cons]; exact ⟨lone_ok bit_ok, lone_ok bit_ok, lone_ok bit_ok, nofun⟩
  · cases far; exacts [nofun, List.forall_mem_cons.2 ⟨lone_ok bit_ok, List.forall_mem_singleton.2 (lone_ok bit_ok)⟩]
  · simp only [masks, List.forall_mem_cons]; exact ⟨run_ok p.1.2, run_ok p.1.2, run_ok p.2.2, run_ok p.2.2, nofun⟩
end Part
end KL.Eval.Transformer
