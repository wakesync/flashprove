-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EvalServe
import Proofs.Further.TablesFits
import Proofs.Goals.EvalSamples

open Statements KL KL.Dsl KL.Eval KL.Eval.Bf16
namespace Proofs.Further
set_option maxRecDepth 100000

theorem partner {α β} {R : α → β → Prop} {l m} (h : List.Forall₂ R l m) : ∀ y ∈ m, ∃ x ∈ l, R x y := by
  induction h with
  | nil => nofun
  | cons a _ ih => exact List.forall_mem_cons.2 ⟨⟨_, .head _, a⟩, fun y k => let ⟨x, i, r⟩ := ih y k; ⟨x, .tail _ i, r⟩⟩
def plainBlock : Value → Bool
  | .node name ((_, _) :: (_, _) :: (_, x) :: _) => name ≠ "MoE" ∨ x = .word "sigmoid"
  | _ => false
theorem not_latent {σ x} {E : LatentMoE} (p : plainBlock x) : ¬Admits σ x E.written := by
  unfold plainBlock at p; split at p; swap; · cases p
  rw [Admits]; rintro ⟨_, e, h⟩; cases e
  simp only [FieldsAdmit] at h
  obtain ⟨_, _, ⟨⟩, -, _, _, ⟨⟩, -, _, _, ⟨⟩, h, -⟩ := h
  obtain rfl := (of_decide_eq_true p).resolve_left (· rfl)
  exact absurd (show Value.word "sigmoid_lut" = .word "sigmoid" from h) (by decide)
theorem layers_plain : ∀ m ∈ Sample.maverick.families, m.scheme = .bf16 ∧ ∃ l, m.layers = .list l ∧ ∀ y ∈ l.mapIdx Value.inLayer, y = .list y.items ∧ y.items.all plainBlock := by
  intro m k; obtain rfl := List.mem_singleton.1 k
  exact ⟨rfl, _, rfl, by decide +kernel⟩
theorem unpadded : ∀ {M}, IsMember Sample.maverick M → M.Unpadded
  | .transformer _, _ | .hybrid _, _ | .general _, _ => True.intro
  | .bf16 N, ⟨m, k, ⟨_, σ, rows, _⟩, _⟩ => fun layer i b j E e => by
    obtain ⟨-, l, is, plain⟩ := layers_plain m k
    rw [is, AdmitsLayers] at rows
    obtain ⟨y, u, a⟩ := partner (itemsAdmit_forall.1 rows) _ (List.mem_map_of_mem i)
    rw [(plain y u).1, Admits] at a; obtain ⟨_, c, a⟩ := a; cases c
    obtain ⟨x, w, a⟩ := partner (itemsAdmit_forall.1 a) _ (List.mem_map_of_mem j)
    have : Bf16.scheme.written b = E.written := by show b.sublayer.written = _; rw [e]; rfl
    exact absurd (this ▸ a) (not_latent (List.all_eq_true.1 (plain y u).2 x w))

def norm : RMSNorm := ⟨944473272714526720, none, 0⟩
def attn (pos : Position) : Bf16.Block := ⟨norm, .attention ⟨40, 8, pos, none, none, 0, 0, 0, 0⟩⟩
def turning : Bf16.Block := attn (.rope ⟨{ mantissa := 5, exponent := 5 }, none, none⟩)
def still : Bf16.Block := attn (.none (some ⟨{ mantissa := 1, exponent := -1 }, 8192, 1, .joint⟩))
def dense : Bf16.Block := ⟨norm, .mlp ⟨16384, 0, 0, 0⟩⟩
def routed : Bf16.Block := ⟨norm, .moe ⟨128, 8192, false, 0, 0, 0, 0, ⟨8192, 0, 0, 0⟩⟩⟩
def stack : List (List Bf16.Block) := (List.replicate 12 [[turning, dense], [turning, routed], [turning, dense], [still, routed]]).flatten
def zeros : Network Bf16.scheme := ⟨(⟨262144, 8192, 5120, 202048, .exact_scores, 0, 0, norm⟩ : Ends), stack⟩
theorem zeros_fits : zeros.fits Sample.maverick := by decide +kernel
theorem zero : IsBf16 0 := ⟨0, 0, by simp⟩
theorem norm_ok (n) : norm.InBounds n 5120 := by
  refine ⟨fun _ _ => zero, ⟨⟨fun j => [209 * 2 ^ (-12 : ℤ), 183 * 2 ^ (-20 : ℤ), 23 * 2 ^ (-28 : ℤ)].getD j 0, fun j lt => ?_, by show ((944473272714526720 : ℕ) : ℚ) / 2 ^ 64 = _; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num⟩, Finset.mem_Icc.2 ⟨by decide, by decide⟩⟩, nofun⟩
  interval_cases j
  · exact ⟨⟨209, -12, by norm_num⟩, by norm_num, 209 * 2 ^ 52, by norm_num⟩
  · exact ⟨⟨183, -20, by norm_num⟩, by norm_num, 183 * 2 ^ 44, by norm_num⟩
  · exact ⟨⟨23, -28, by norm_num⟩, by norm_num, 23 * 2 ^ 36, by norm_num⟩
  · exact ⟨zero, le_rfl, 0, by norm_num⟩
theorem zeros_member : IsMember Sample.maverick (.bf16 zeros) := by
  obtain ⟨m, k, a, b⟩ := zeros.fits_ok _ zeros_fits
  refine ⟨m, k, a, b, ?_⟩
  obtain rfl := List.mem_singleton.1 k
  have two (m n) : InBf16₂ m n 0 := fun _ _ _ _ => zero
  have three (k m n) : InBf16₃ k m n 0 := fun _ _ => two _ _
  have att (pos) (h : ∀ q k, pos ≠ .secret q k) (E x) : (attn pos).sublayer.InBounds E x := ⟨⟨three _ _ _, three _ _ _, three _ _ _, three _ _ _⟩, (by decide : 0 < 8 ∧ 8 ∣ 40), fun q k e => (h q k e).elim⟩
  have mlp (E x) : dense.sublayer.InBounds E x := ⟨two _ _, two _ _, two _ _⟩
  have moe (E x) : routed.sublayer.InBounds E x := ⟨(by decide : 0 < 128), two _ _, ⟨two _ _, two _ _, two _ _⟩, fun _ _ => ⟨two _ _, two _ _, two _ _⟩⟩
  refine ⟨⟨⟨Finset.mem_Icc.2 ⟨by decide, by decide⟩, Finset.mem_Icc.2 ⟨by decide, by decide⟩⟩, norm_ok _, two _ _, two _ _, fun _ _ _ _ => rfl⟩, fun layer i => ?_⟩
  obtain ⟨l, u, i⟩ := List.mem_flatten.1 i
  obtain rfl := List.eq_of_mem_replicate u
  simp only [List.mem_cons, List.not_mem_nil, or_false] at i
  rcases i with rfl | rfl | rfl | rfl <;> refine ⟨by decide, List.forall_mem_cons.2 ⟨⟨norm_ok _, att _ (fun _ _ e => by cases e) _ _⟩, List.forall_mem_singleton.2 ⟨norm_ok _, ?_⟩⟩⟩
  exacts [mlp _ _, moe _ _, mlp _ _, moe _ _]
end Proofs.Further

open Proofs.Further in
theorem Proved.maverickFits : delta% Statements.Goal.maverickFits := by
  have step {s} (f : (fits Sample.maverick s).toBool) (t : Tight Sample.maverick s) {M} (h : IsMember Sample.maverick M) : IsMember s M := by
    cases e : fits Sample.maverick s <;> rw [e] at f; · cases f
    exact IsMember.of_fits e t (unpadded h) h
  exact ⟨⟨_, zeros_member⟩, fun M h => ⟨step fits_llama tight_llama h, step fits_mixed tight_mixed h⟩, fun s m => (resolved_eq (resolved s m).2).symm.trans (resolved s m).1⟩
