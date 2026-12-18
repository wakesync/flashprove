-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainHeldStands.lean: a held proof stands until a link comes or the budget ends. -/
import KL.AgainHeld
import KL.OnceKits
noncomputable section
namespace KL.Withheld
open FlashProve FlashProve.Compiler VerifiableInference
local notation "RA" => RandomizedOracleAlgorithm
variable {I : Interface}
/-- **Turns other than links, and bit checks, leave the program for each batch's files as it was**, unless the batch is now refused. -/
def Steadfast (S : Service I) (kind : I.BatchFile → Served) : Prop := let Next σ σ' := ∀ mode requests, filesOf S σ mode requests = filesOf S σ' mode requests ∨ (filesOf S σ' mode requests).Always (kind ·.1 = .refused)
  ∀ σ, (∀ mode requests, (S.batch σ mode requests).Always fun y => kind y.1 ≠ .link → Next σ y.2.2) ∧ ∀ i ask, (S.part σ i ask).Always (Next σ ·.2)
def kindOf {F L : Type} : Option (F ⊕ L) → Served | some (.inl _) => .batch | some (.inr _) => .link | none => .refused
namespace Steadfast
theorem always {α β : Type} {f : α → RA β} {P : α → Prop} {Q : β → Prop} (u : RA α) (h : u.Always P) (k : ∀ a, P a → (f a).Always Q) : (u.bind f).Always Q := by
  induction u with
  | done => exact k _ h
  | query _ _ ih | sample _ _ ih => exact fun d => ih d (h d)
theorem files {J : Interface} {S : Service I} {S' : Service J} {σ m l σ' m' l'} {g : I.BatchFile × (ℕ → I.Package) → RA (J.BatchFile × (ℕ → J.Package))} {t : _ → _ → S'.State}
    (e : S'.batch σ' m' l' = (S.batch σ m l).bind fun y => (g (y.1, y.2.1)).bind fun z => .done (z.1, z.2, t y z)) : filesOf S' σ' m' l' = (filesOf S σ m l).bind fun y => (g y).bind .done := by
  simp only [filesOf, e, assoc]; rfl
variable {S : Service I} {kind} (k : Steadfast S kind)
include k
theorem recast {M P F} (R : Recast I M P F) {kind'} (same : ∀ c m f, (R.file c m f).asExperimentStep.Always (kind f ≠ .batch → kind' ·.1 = kind f)) : Steadfast (S.recast R) kind' := fun σ => by
  have e (σ : (S.recast R).State) m l := files (S := S) (S' := S.recast R) (σ := σ.2.2) (m := R.mode σ.1 m) (l := l) (σ' := σ) (m' := m) (l' := l) (g := fun y => (R.file σ.1 (R.mode σ.1 m) y.1).asExperimentStep.bind fun z => .done (z.1, z.2 ∘ y.2)) (t := fun y z => (σ.1, σ.2.1 ++ [z.1], y.2.2))
    (by simp only [assoc]; rfl)
  have next {s f} (u : ∀ m l, filesOf S σ.2.2 m l = filesOf S s m l ∨ (filesOf S s m l).Always (kind ·.1 = .refused)) m l : filesOf (S.recast R) σ m l = filesOf (S.recast R) (σ.1, f, s) m l ∨ (filesOf (S.recast R) (σ.1, f, s) m l).Always (kind' ·.1 = .refused) := by
    rw [e, e]; rcases u (R.mode σ.1 m) l with v | v; · exact .inl (by rw [v])
    exact .inr <| always _ v fun _ w => always (P := (kind' ·.1 = .refused)) _ (Rolled.all _ (same ..) fun _ x => (x fun y => nomatch y.symm.trans w).trans w) fun _ => id
  exact ⟨fun m l => always _ ((k _).1 ..) fun _ u => Rolled.all _ (same ..) fun _ v w => next (u fun y => w ((v (y ▸ nofun)).trans y)), fun i a => Rolled.all _ ((k _).2 i a) fun _ => next⟩
theorem changed (f) : Steadfast (S.onRequests f) kind := fun σ => ⟨fun _ _ => always_more ((k σ).1 ..) fun _ u v m _ => u v m _, fun i a => always_more ((k σ).2 i a) fun _ u m _ => u m _⟩
theorem routed (route) : Steadfast (KL.routed route S) (kind ·.2) := fun σ => by
  have e σ m l := files (S := S) (S' := KL.routed route S) (σ' := σ) (m' := m) (l' := l) (g := fun y => .done ((route m l, y.1), y.2)) (t := fun y _ => y.2.2) rfl
  have next {s} (u : ∀ m l, filesOf S σ m l = filesOf S s m l ∨ (filesOf S s m l).Always (kind ·.1 = .refused)) m l : filesOf (KL.routed route S) σ m l = filesOf (KL.routed route S) s m l ∨ (filesOf (KL.routed route S) s m l).Always (kind ·.1.2 = .refused) := by
    rw [e, e]; exact (u _ l).imp (fun v => by rw [v]) fun v => always _ v fun _ => id
  exact ⟨fun m l => Rolled.all _ ((k _).1 ..) fun _ u v => next (u v), fun i a => always_more ((k _).2 i a) fun _ => next⟩
omit k
theorem after {X} (first : RA X) {s : X → Service I} (k : ∀ x, Steadfast (s x) kind) : Steadfast (Service.after first s) kind := fun σ => by
  have e (σ : Σ x, (s x).State) m l : filesOf (Service.after first s) σ m l = filesOf (s σ.1) σ.2 m l := assoc ..
  simp only [e]
  exact ⟨fun m l => Rolled.all _ ((k _ _).1 ..) fun _ => id, fun i a => Rolled.all _ ((k _ _).2 i a) fun _ => id⟩
theorem together {n N} {M : Fin n → Type} {s : ∀ i, Service (I.moded (M i))} (draw : RA N) (a) (k : ∀ i, Steadfast (s i) kind) : Steadfast (Kits.together draw s a) kind := fun σ => by
  have e (σ : (Service.all s).State) m l : filesOf (Kits.together draw s a) σ m l = filesOf (s m.1) (σ.1 _) m.2 l := assoc ..
  have next {i z} (u : ∀ m l, filesOf (s i) (σ.1 i) m l = filesOf (s i) z m l ∨ (filesOf (s i) z m l).Always (kind ·.1 = .refused)) (m : Σ i, M i) l : let z' := Function.update σ.1 i z m.1
      filesOf (s m.1) (σ.1 _) m.2 l = filesOf (s m.1) z' m.2 l ∨ (filesOf (s m.1) z' m.2 l).Always (kind ·.1 = .refused) := by
    obtain ⟨j, m⟩ := m; obtain rfl | ne := eq_or_ne j i; exacts [by simpa only [Function.update_self] using u m l, .inl (by rw [Function.update_of_ne ne])]
  simp only [e]
  refine ⟨fun m l => Rolled.all _ ((k _ _).1 ..) fun _ u v => next (u v), fun t ask => ?_⟩
  show RandomizedOracleAlgorithm.Always _ (Option.elim σ.2[t]? _ _); cases σ.2[t]?; exacts [fun _ _ => .inl rfl, Rolled.all _ ((k _ _).2 ..) fun _ => next]
theorem node {R} (A : Star.Node R) (x) : Steadfast (A.service x) kindOf := fun σ => by
  have next t a (ne : t ≠ .link) m l : filesOf (A.service x) σ m l = filesOf (A.service x) (σ.1 ++ [t], σ.2.1, σ.2.2.1, a) m l ∨ (filesOf (A.service x) (σ.1 ++ [t], σ.2.1, σ.2.2.1, a) m l).Always (kindOf ·.1 = .refused) := by
    simp only [filesOf, Kits.turn_eq, Kits.turnAt]
    by_cases yes : A.budget.Allows (σ.1 ++ [t]) m; swap; · exact .inr (by rw [if_neg yes]; rfl)
    have c : (σ.1 ++ [t]).count .link = σ.1.count .link := by simp [ne]
    have old : A.budget.Allows σ.1 m := by
      cases m; · exact c.symm.trans_lt yes
      exact lt_of_le_of_lt (by simp [ne, List.count_cons]) yes
    rw [if_pos yes, if_pos old, c]; cases m <;> simp only [Option.elim, assoc] <;> exact .inl rfl
  refine ⟨fun m l => ?_, fun i a => by rw [Star.Node.part_eq]; exact fun _ _ => .inl rfl⟩
  rw [Kits.turn_eq, Kits.turnAt]; split; swap; · exact fun _ => next _ _ nofun
  cases m; exacts [always _ (always_true _) fun _ _ => Rolled.all _ (always_true _) fun _ _ u => absurd rfl u, Rolled.all _ (always_true _) fun _ _ _ => next _ _ nofun]
theorem within {T : ServiceTypes} {G V X R : Type} {Tape} {P : T.Mode → Protocol T.Weights G V} (honest : Compiler.Honest P X Tape R) (later x budget) : Steadfast ((honest.linkingService later x).within budget) kindOf :=
  node ⟨T, _, _, _, _, P, honest, later, budget, fun _ _ => default, fun _ _ => True⟩ x
theorem linked {M P F L} (R : Recast I M P F) : ∀ c m f, ((R.withLinks L).file c m f).asExperimentStep.Always (kindOf f ≠ .batch → kindOf ·.1 = kindOf f)
  | _, _, some (.inl _) => always_more (always_true _) fun _ _ u => absurd rfl u
  | _, none, none | _, some _, none | _, none, some (.inr _) | _, some _, some (.inr _) => fun _ => rfl
end Steadfast
end KL.Withheld
