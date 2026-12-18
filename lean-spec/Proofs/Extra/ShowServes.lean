-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Batches
import Statements.ShowingLater
import Proofs.Earlier.Core
import Proofs.Extra.LiftLayer

/-! A view with later showings lies over one in which all is shown at once. -/

noncomputable section
open scoped Classical
namespace Proofs.Extra.Lift
open Statements
variable {Keys K X Pf Common Item Common' Own : Type} (Z : StatefulProver Keys K X Pf) (read : X → Common × List Item) (split : Pf → Common' × List Own)

theorem shown_early (t hash keys n k) (session : (Z.disclosingLater read split t).Session n k) : ∀ view ∈ ((session.real keys).run hash).support,
    ∃ early : Z.Session n t, early.secrets = session.secrets.1 ∧ ∃ all ∈ ((early.real keys).run hash).support, view.key = all.key ∧
      (view.proofs.filterMap fun (call, answer) => call.getLeft?.map (·.1, answer)) = (all.proofs.map fun (x, proof) => ((read x).1, some (split proof).1, (split proof).2.drop (read x).2.length)) ∧
      ∀ i item answer, (.inr (i, item), answer) ∈ view.proofs → ∃ x proof, all.proofs[i]? = some (x, proof) ∧ item ∈ (read x).2 ∧ answer.2 = (((read x).2.zip (split proof).2).lookup item).toList := fun view m => by
  let named := session.secrets.2
  let L : Layer Keys K X Pf K (Common × ℕ ⊕ ℕ × Item) (Option Common' × List Own) := ⟨List (List (Item × Own)), fun _ c => (c, []), fun _ y => y.getLeft?.map (named ·.2 |>.1), fun μ y π => y.elim
    (fun y => π.elim ((none, []), μ) fun π => ((some (split π).1, (split π).2.drop (read (named y.2).1).2.length), μ ++ [(read (named y.2).1).2.zip (split π).2])) fun y => ((none, (μ[y.1]?.bind (·.lookup y.2)).toList), μ)⟩
  have fair : L.Fair (fun _ y _ => y.getLeft?.map (named ·.2 |>.2)) keys ((Z.disclosingLater read split t).Admits session.secrets) (Z.Admits session.secrets.1) k t fun _ μ l' l =>
      μ = l.map (fun y => (read y.1).2.zip (split y.2).2) ∧ l.map (·.1) = ((l'.map (·.1)).filterMap Sum.getLeft?).map (named ·.2 |>.1) ∧
      (l'.filterMap fun (call, answer) => call.getLeft?.map (·.1, answer)) = (l.map fun (x, proof) => ((read x).1, some (split proof).1, (split proof).2.drop (read x).2.length)) ∧
      ∀ i item answer, (.inr (i, item), answer) ∈ l' → ∃ x proof, l[i]? = some (x, proof) ∧ item ∈ (read x).2 ∧ answer.2 = (((read x).2.zip (split proof).2).lookup item).toList := by
    refine ⟨fun _ => ⟨rfl, rfl, rfl, nofun⟩, ?_, ?_⟩
    · rintro c _ l' l (_ | ⟨i, item⟩) u ⟨rfl, a, b, d⟩ - ok ⟨⟩
      refine ⟨rfl, by simpa using a, by simpa using b, fun j r z m => (List.mem_append.1 m).elim (d _ _ _) fun m => ?_⟩
      cases List.mem_singleton.1 m
      obtain ⟨y, e, -, m⟩ := ok
      have := congrArg (·[i]?) a
      simp only [List.getElem?_map (l := l), List.getElem?_map (l := List.filterMap _ _), show _ = some y from e] at this
      obtain ⟨⟨_, π⟩, e', rfl⟩ := Option.map_eq_some_iff.1 this
      exact ⟨_, π, e', m, by simp only [L, Sum.elim_inr, List.getElem?_map, e']; rfl⟩
    rintro c _ l' l (⟨b, name⟩ | _) u _ ⟨rfl, a, b', d⟩ - - ok ⟨⟩
    obtain ⟨lt, e, ok⟩ := ok
    refine ⟨(List.length_map _).symm.trans_lt (a ▸ (List.length_map _).trans_lt lt), ⟨_, rfl, a ▸ ok⟩, fun π => ⟨by simp [L], by simpa using a, by simpa [L, show b = (read (named name).1).1 from e] using b', fun j r z m => ?_⟩⟩
    obtain ⟨x, p, w, v⟩ := d j r z (by simpa using m)
    exact ⟨x, p, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 w).1).trans w, v⟩
  refine (Layer.beneath session fair (h := hash) ⟨fun _ p q => ∃ σ μ, p = .pure (named, σ, μ) ∧ q = .pure (σ, μ), fun _ f g next => ?_, ?_⟩ view m).imp
    fun _ => .imp_right (.imp fun _ => .imp_right fun ⟨a, _, _, _, b⟩ => ⟨a, b.2.2⟩)
  · refine (congrArg (PMF.bind · _) (RandomizedAlgorithm.run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => (PMF.pure_bind ..).trans ?_)))
    simpa only [PMF.pure_bind] using next y.1 _ _ ⟨y.2, [], rfl, rfl⟩
  rintro l _ _ y u ⟨σ, μ, rfl, rfl⟩ - _ f g next
  replace next π σ μ : f π (named, σ, μ) = g π (σ, μ) := by simpa only [PMF.pure_bind] using next π _ _ ⟨σ, μ, rfl, rfl⟩
  simp only [PMF.pure_bind]
  obtain ⟨b, name⟩ | ⟨i, item⟩ := y
  · exact (congrArg (PMF.bind · _) (RandomizedAlgorithm.run_bind ..)).trans ((PMF.bind_bind ..).trans (.trans (congrArg _ (funext fun y => (PMF.pure_bind ..).trans (next ..))) (Eq.symm (PMF.bind_map ..))))
  · exact (PMF.pure_bind ..).trans ((next ..).trans (Eq.symm (PMF.pure_bind ..)))

end Proofs.Extra.Lift
