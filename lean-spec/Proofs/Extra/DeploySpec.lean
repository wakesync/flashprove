-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeploySmall
import Proofs.Extra.EqualSound

/-! Specified provers of a deployment are those of an installation. -/

set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Extra.Deploy
open Statements Proofs.Front Proofs.Core

section
variable {w : SharingMap} {a a' b b'} (e : a = a') (e' : b = b')
abbrev mk (w : SharingMap) (a b) := KeyedSystem.mk w a b
include e e'
theorem move_provers (H : (mk w a b).Provers) : ∃ H' : (mk w a' b').Provers, H ≍ H' ∧ (∀ i, H'.provers i ≍ H.provers i) ∧ H'.Shared = H.Shared ∧ H'.draw ≍ H.draw ∧
    (∀ i, (H'.use · i) ≍ (H.use · i)) ∧ H'.Tape = H.Tape ∧ (∀ j, H'.committer j ≍ H.committer j) ∧ ∀ e, H'.onlineProver e ≍ H.onlineProver e := by
  subst e e'; exact ⟨H, .rfl, fun _ => .rfl, rfl, .rfl, fun _ => .rfl, rfl, fun _ => .rfl, fun _ => .rfl⟩
theorem move_secrets (s : Set (mk w a b).Secrets) (F : ∀ i, ((mk w a b).iop i).Provability) : ∃ (s' : Set (mk w a' b').Secrets) (F' : ∀ i, ((mk w a' b').iop i).Provability),
    s ≍ s' ∧ F ≍ F' ∧ (∀ i, F' i ≍ F i) ∧ (s.Nonempty → s'.Nonempty) ∧ ∀ x' ∈ s', ∃ x ∈ s, (∀ i, x'.own i ≍ x.own i) ∧ ∀ j, x'.reference j ≍ x.reference j := by
  subst e e'; exact ⟨s, F, .rfl, .rfl, fun _ => .rfl, id, fun x m => ⟨x, m, fun _ => .rfl, fun _ => .rfl⟩⟩
theorem move_one (x : (mk w a b).Secrets) : ∃ x' : (mk w a' b').Secrets, (∀ i, x'.own i ≍ x.own i) ∧ (∀ j, x'.reference j ≍ x.reference j) ∧ x'.records = x.records := by
  subst e e'; exact ⟨x, fun _ => .rfl, fun _ => .rfl, rfl⟩
end

theorem at_of {A B C : Type} {f : A → B × Salts → B × Salts} {g : A → C × Salts → C × Salts} (e : f ≍ g) (k : B = C) (a) : f a ≍ g a := by subst k; cases e; rfl
theorem mk_eq {D : KeyedSystem} {P P' A draw use use' T c c' o o' l l'} (a : P = P') (b : ∀ s i, use s i ≍ use' s i) (e : c = c') (k : ∀ e, o e ≍ o' e) (u : l = l') :
    (⟨P, A, draw, use, T, c, o, l⟩ : D.Provers) = ⟨P', A, draw, use', T, c', o', l'⟩ := by
  subst a e u; rw [funext₂ fun s i => eq_of_heq (b s i), funext fun e => eq_of_heq (k e)]

variable {z : Whole} {r : Reading z}
open Reading

theorem fitted (f : r.Fill) (y : f.install.Secrets) (records) (Fits) (same : ∀ i, Fits (.inl i) = f.Fits i) : ∃ M, Fitted f.more y M records Fits := by
  refine ⟨(·.elim0), ?_, fun i p l a b => ⟨by rw [withoutScores, List.map_map]; exact a, fun k => ⟨l, same i ▸ b k, rfl⟩⟩, fun _ => rfl, fun e h C M π o k => ?_, rfl⟩
  · rintro (i | j) p u v w
    · have k := ((r.meant i).valid p _ _ u).1 ⟨v, w⟩
      exact ⟨k.1, k.2.1, k.2.2, (r.meant i).small _ ((r.meant i).listed u (((r.meant i).lists p u).1 k.1))⟩
    · exact judged_valid j p _ _ u v w
  · exact (Equal.checkAll_iff (P := (r.E e).iop.under (r.ties.separators e)) (p := ()) (fun _ => trivial) (byKernel% (r.reads e).slots) (byKernel% (Equal.bits_zero (r.reads e).bits ()))).2 ⟨rfl, k⟩

/-- The provers are an installation's, at each of the secrets. -/
def Made (f : r.Fill) (H : (partsOf f.more).Provers) (secrets : Set (partsOf f.more).Secrets) (Fits : ∀ i, ((partsOf f.more).iop i).Provability) : Prop := secrets.Nonempty ∧
  ∀ x ∈ secrets, ∃ y : f.install.Secrets, ∃ M, H = proversOf f.more y 0 ∧ x = secretsOf f.more y x.records ∧ Fitted f.more y M x.records Fits

theorem cells_eq (f : r.Fill) : f.install.cells = Finset.univ.sup fun (i, g) => (Sum.elim (fun i g => oneTimeProgramOf ((r.V i).variant 0) (r.data i 0) g false ((r.V i).IsWeights, (r.V i).IsSafeguard))
    (fun j g => oneTimeProgramOf ⟨(r.J j).contents, none, false⟩ (f.own j).description g false (r.J j).conditions) i g).cells :=
  congrArg _ (funext fun | (.inl _, _) => rfl | (.inr _, _) => rfl)

set_option maxHeartbeats 1000000 in
theorem specified {secrets Fits H} (m : H ∈ flashProveSystemTranslator.provers z secrets Fits) : ∃ f : r.Fill, ∃ H' secrets' Fits', H ≍ H' ∧ secrets ≍ secrets' ∧ Fits ≍ Fits' ∧ Made f H' secrets' Fits' := by
  obtain ⟨V, J, E, tables, alone, scores, setup, place, σ, σ', ties, services, judges, some, held, a, b, c, d, e, f, g⟩ := m
  obtain rfl : V = r.V := funext fun i => Option.some.inj (Eq.trans (Eq.symm (services i)) (r.chose i))
  obtain rfl : J = r.J := funext fun j => Option.some.inj (Eq.trans (Eq.symm (judges j).1) (r.is j).judge)
  obtain rfl : E = r.tie := funext fun e => by
    obtain ⟨u, v, w⟩ := ties e
    generalize E e = X at u v w
    obtain ⟨_, _, _, _⟩ := X
    cases eq_of_heq (Sigma.mk.inj (Option.some.inj (Eq.trans (Eq.symm u) (r.reads e).picked))).2; cases v; cases w; rfl
  obtain ⟨x₀, m₀⟩ := some
  obtain ⟨_, G₀, _, _, i₀, -⟩ := held x₀ m₀
  let fill : r.Fill := ⟨tables, alone, G₀, setup, place⟩
  have own : setup = fill.own := funext fun j => by
    have := (judges j).2
    dsimp only [Fill.own, fill]; generalize setup j = X at this ⊢
    obtain ⟨_, _, _, _, _⟩ := X; cases this; rfl
  obtain ⟨H', same, p, a', b', u, e', f', g'⟩ := move_provers fill.server_eq fill.equality_eq H
  obtain ⟨s', F', k, l, F, ne, each⟩ := move_secrets fill.server_eq fill.equality_eq secrets Fits
  obtain ⟨provers, _, draw, use, _, committer, online, layout⟩ := H'
  cases a'.trans a; cases e'.trans e
  rw [own] at b d
  obtain rfl := (eq_of_heq (b'.trans b)).trans (congrArg (fun c => inOrder fun _ => drawShared c) (cells_eq fill).symm)
  have c' i := eq_of_heq ((p (.inl i)).trans (c i).1)
  have d' j := eq_of_heq ((p (.inr j)).trans (d j).1)
  refine ⟨fill, _, s', F', same, k, l, ne ⟨x₀, m₀⟩, fun x' m => ?_⟩
  obtain ⟨x, m, o, o'⟩ := each x' m
  obtain ⟨w, G, w', master, i₁, i₂, i₃, i₄, i₅⟩ := held x m
  obtain rfl : G₀ = G := funext fun i => eq_of_heq ((i₀ i).2.1.symm.trans (i₁ i).2.1)
  let y : fill.install.Secrets := ⟨⟨w, scores, fun _ => i₂, fun _ i => (i₁ i).2.2⟩, ⟨fun j => (master j).1, i₅, σ, σ'⟩, w', fun _ => ?_, fun _ j => (congrFun own j ▸ (i₃ j).2 : (fill.own j).HaveWitnesses _)⟩
  · obtain ⟨M, fit⟩ := fitted fill y x'.records F' fun i => eq_of_heq ((F _).trans (i₀ i).2.1)
    refine ⟨y, M, ?_, ?_, fit⟩
    · have one : provers = fill.install.provers y 0 := funext fun | .inl i => c' i | .inr j => d' j
      refine mk_eq one (fun shared => fun | .inl i => ?_ | .inr j => ?_) (funext fun j => eq_of_heq ((f' j).trans (f j))) (fun e => (g' e).trans (g e)) rfl
      · exact at_of ((u (.inl i)).trans (c i).2) (congrArg (·.Tape) (c' i)) shared
      · exact at_of ((u (.inr j)).trans (d j).2) (congrArg (·.Tape) (d' j)) shared
    · exact congrArg₂ KeyedSystem.Secrets.mk (funext fun | .inl i => eq_of_heq ((o _).trans (i₁ i).1) | .inr j => eq_of_heq ((o _).trans (i₃ j).1))
        (funext fun j => eq_of_heq ((o' j).trans (i₄ j)))
  rintro (i | i) (j | j) g e
  · exact i₂ i j g ((Fin.castAddEmb _).injective e)
  · exact absurd e number_ne
  · exact absurd e.symm number_ne
  · obtain ⟨rfl, -⟩ := number_inj e; rfl

end Proofs.Extra.Deploy
