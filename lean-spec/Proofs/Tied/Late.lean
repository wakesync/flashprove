-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bits.Lifts
import Proofs.Tied.Lifted

/-! The staggered simulator can make packages later, and open slot by slot, if the given one can. After the implementation's Coming.opening_good. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Tied
open Statements Proofs.Late Proofs.Bits FlashProve.Compiler.Later Function
open Proofs.Staggered (placed)
variable {L : Lens} {B : Type}

open FlashProve.Compiler.Bits in
def slots {A X C} {S : ServiceSimulator L.inner A B} {what} {piece : L.inner.Answer → ℕ → Option X} {bit : B → ℕ → C} (g : Slots (srcSim S) what piece bit) :
    Slots (srcSim (simulator S)) what piece bit :=
  let up (m : S.State → S.State) (σ : (simulator S).State) : (simulator S).State := (σ.1, σ.2.1, m σ.2.2)
  { opens τ k s b := (placed τ.2.1 k).bind fun j => raise up (g.opens τ.2.2 j s b)
    Ahead K Z H σ τ := σ.1 = τ.1 ∧ σ.2.1 = τ.2.1 ∧ ∃ H₀, Above up H H₀ ∧ g.Ahead (Laid.Turns τ.2.1 true K) Z H₀ σ.2.2 τ.2.2
    mono := fun ⟨a, b, H₀, u, r⟩ x y z => ⟨a, b, H₀, fun e m => u e (z m), g.mono r (Laid.Turns.mono x) y .rfl⟩
    start n := (g.start n).map fun _ _ k => ⟨k.1, congrArg L.now k.2.1, k.2.1, rfl, ∅, nofun, g.mono k.2.2 (Set.empty_subset _) .rfl .rfl⟩
    query := by
      rintro K Z H ⟨_, _, σ⟩ ⟨_, _, τ⟩ y ⟨⟨⟩, ⟨⟩, H₀, u, r⟩ n
      exact (g.query y r n).map fun _ _ k => ⟨k.1, rfl, rfl, H₀, u, k.2⟩
    batch := by
      rintro K Z H ⟨_, _, σ⟩ ⟨_, _, τ⟩ (m | i) l a ⟨⟨⟩, ⟨⟩, H₀, u, r⟩
      · exact (g.batch m l a r).map fun _ _ k => ⟨congrArg Sum.inl k.1, k.2.1, rfl, rfl, H₀, u, g.mono k.2.2 Laid.Turns.more .rfl .rfl⟩
      · exact .pure ⟨rfl, rfl, rfl, rfl, H₀, u, g.mono r Laid.Turns.more .rfl .rfl⟩
    seats := fun _ _ _ _ _ _ _ _ => nofun
    part := by
      rintro K Z H ⟨p, log, σ⟩ ⟨_, _, τ⟩ k b ⟨⟨⟩, ⟨⟩, H₀, v, r⟩ n
      simp only [placed]
      split; swap
      · exact idle fun x _ => ⟨fun _ => rfl, rfl, rfl, H₀, by rintro x (m | ⟨_, _, ⟨⟩, _⟩); exact v x m.1, g.mono r (Laid.Turns.mono (Set.subset_insert ..)) Set.subset_union_left .rfl⟩
      simp only [Option.elim_some, Option.bind_some]
      refine .of ((g.part _ b r (Laid.Turns.new ‹_› n).1).map (g := id) fun _ x k a => ?_) rfl (PMF.map_id _).symm
      exact ⟨fun s => ((k a).1 s).trans (raise_fst ..).symm, rfl, rfl, _, v.more fun _ => .inl rfl, g.mono (k a).2 (Laid.Turns.new ‹_› n).2 .rfl .rfl⟩
    few τ k s b v := by obtain ⟨f, v⟩ := Option.isSome_iff_exists.1 v; obtain ⟨i, -, v⟩ := Option.bind_eq_some_iff.1 v; exact g.few _ _ s b (by simpa using Option.isSome_of_mem v)
    lay := by rintro K Z H ⟨_, _, σ⟩ ⟨_, _, τ⟩ x m ⟨⟨⟩, ⟨⟩, H₀, u, r⟩ e; obtain ⟨m₀, v, ⟨⟩⟩ := u _ e; exact ⟨rfl, rfl, H₀, u, g.lay r v⟩ }

theorem simulator_usual {S : ServiceSimulator L.inner (List (Option ℕ × ℕ)) (List ℕ)} {what listed} (h : UsualBits S what listed) : UsualBits (simulator S) what listed := by
  obtain ⟨O, g, k, f⟩ := h
  refine ⟨⟨Option O.Mark, fun s m _ => m.elim (fun m => (O.draft s.2.2 m ()).map fun z => (.inl z.1, fun i u => (z.2.1 i u).map (Prod.map id some), s.1, s.2.1 ++ [true], z.2.2))
      fun i => PMF.pure (.inr (L.see s.1 i), fun _ _ => PMF.pure (L.nothing, none), s.1, s.2.1 ++ [false], s.2.2), fun s m => (s.1, s.2.1, m.elim s.2.2 (O.lay s.2.2))⟩,
    ⟨fun m => m.elim [] g.inputs, fun l σ τ => σ.1 = τ.1 ∧ σ.2.1 = τ.2.1 ∧ g.Ahead (l.filterMap id) σ.2.2 τ.2.2, fun _ => ⟨rfl, rfl, g.start _⟩,
      fun l σ τ r => fun | some m, a => g.sealed _ _ _ r.2.2 m (by simpa using a) | none, _ => nofun, ?_, ?_, ?_, ?_, ?_⟩, slots k, ?_⟩
  · rintro l ⟨_, _, σ⟩ ⟨_, _, τ⟩ y ⟨⟨⟩, ⟨⟩, r⟩ u; exact (g.query _ _ _ y r fun m a => u (some m) (by simpa using a)).map fun _ _ k => ⟨k.1, rfl, rfl, k.2⟩
  · rintro l ⟨_, old, σ⟩ ⟨_, _, τ⟩ k a t ⟨⟨⟩, ⟨⟩, r⟩
    dsimp only
    cases placed old k
    exacts [.pure ⟨rfl, rfl, rfl, r⟩, (g.part _ _ _ _ a _ r).map fun _ _ k => ⟨k.1, rfl, rfl, k.2⟩]
  · rintro l ⟨p, old, σ⟩ ⟨_, _, τ⟩ m n x ⟨⟨⟩, ⟨⟩, r⟩
    have idle {α : Type} (z : α) : (draws (x.zipIdx.map fun _ => PMF.pure (L.nothing, (none : Option O.Mark)))).map (z, ·) = PMF.pure (z, x.map fun _ => (L.nothing, none)) := by
      rw [show (x.zipIdx.map fun _ => PMF.pure (L.nothing, (none : Option O.Mark))) = (x.map fun _ => (L.nothing, none)).map PMF.pure from List.ext_getElem (by simp) (by simp), draws_pure, PMF.pure_map]
    obtain m | i := m
    · refine .of (.map (g := fun b => ((.inl b.1.1, fun i u => (b.1.2.1 i u).map (Prod.map id some), p, old ++ [true], b.1.2.2), b.2.map (Prod.map id some))) (g.batch _ σ τ m () x r)
        fun a b k => ⟨congrArg _ k.1, k.2.1.trans (by simp), rfl, rfl, by simpa [List.filterMap_map, comp_def] using k.2.2⟩) rfl ?_
      simp only [whole, Sum.elim_inl, PMF.bind_map, PMF.map_bind, comp_def, draws_seats, PMF.map_comp]
    · exact .of (.pure (by exact ⟨rfl, List.ext_getElem (by simp) (by simp), rfl, rfl, by simpa [List.filterMap_map, comp_def] using r⟩)) rfl ((PMF.pure_bind ..).trans (idle ..))
  · exact fun
      | l, none, l', σ, τ, r, _ => ⟨r.1, r.2.1, by simpa using r.2.2⟩
      | l, some m, l', σ, τ, r, u => ⟨r.1, r.2.1, List.filterMap_append ▸ g.lay _ m _ _ _ (by simpa using r.2.2) fun m' a => u (some m') (by simpa using a)⟩
  · exact fun
      | _, .inl _, _, z, u, _, _ => let ⟨y, v, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ .map (g.rare _ _ _ y v _ _)
      | _, .inr _, _, z, u, _, _ => by cases (PMF.mem_support_pure_iff ..).1 u; exact .pure rfl
  · rintro l ⟨p, old, u⟩ ⟨_, _, v⟩ ⟨⟨⟩, ⟨⟩, r⟩ t s c
    refine .bind _ fun j => (f _ u v r j s c).raise ?_
    exact fun _ _ e _ _ _ r => ⟨r.1, r.2.1, e _ _ _ r.2.2⟩

theorem leak_splits {leak : Batch L.inner.Mode → PMF (List (Option ℕ × ℕ) × List ℕ)} {limits : Limits L.inner.Mode} (h : Splits leak limits.admits (fun _ => id) id) :
    Splits (leakOf leak ([], [])) (limitsOf limits).admits (fun _ => id) id := by
  obtain ⟨own, aud, k⟩ := h
  refine ⟨Sum.elim own fun _ _ _ => none, Sum.elim aud fun _ _ => [], ?_⟩
  rintro ⟨m | i, members⟩ a
  · exact k ⟨m, members⟩ a
  · obtain rfl : members = [] := List.map_eq_nil_iff.1 a
    exact ⟨Nat.zero_le _, rfl, rfl⟩

end Proofs.Tied
