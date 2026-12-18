-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.ShowingLater
import Proofs.Extra.LiftShows
import Proofs.Late.Upgrade

/-! Provers that act as a service hide also if they show later. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.Shared
open Statements Proofs.Prover Proofs.Joint Proofs.Core.At Proofs.Core.Hand

variable {Mode A Keys K X W Pf Common Common' : Type} (mode : Common → Mode) (common : ProofStrings → Common')

def Front.later (F : Front Mode A K X W Pf) : Calls Mode A K (Common × ℕ ⊕ ℕ × ℕ × ProofRequest) (Option Common' × List (Bytes × Bytes)) where
  key := F.key
  call := Sum.map (mode ·.1) fun y => (y.1, y.2.1, some (Hand.ask y.2.swap, y.2.2.score), y.2.2.bits)
  turn _ file strings := (some (common ((file.bind (·.getRight?)).getD (strings.getD .empty))), [])
  shown _ z := (none, (z.map (·.2)).toList)

structure Front.Reads (F : Front Mode A K X W Pf) (read : X → Common × List (ℕ × ProofRequest)) (split : Pf → Common' × List (Bytes × Bytes)) (mode : Common → Mode) (common : ProofStrings → Common') : Prop where
  mode : ∀ x, mode (read x).1 = F.mode x
  seen : ∀ x, (F.seen x).elim ((read x).2 = []) (· = ((read x).2, []))
  out : ∀ π, split (F.out π) = (common π.1, π.2.1)

def Front.asked (F : Front Mode A K X W Pf) (named : ℕ → X × W) : Common × ℕ ⊕ ℕ × ℕ × ProofRequest → List ClientRequest :=
  Sum.elim (fun y => (F.batch (named y.2).1 (named y.2).2).members.map (·.1)) fun _ => []

theorem later_turns (F : Front Mode A K X W Pf) (named earlier) : (F.later mode common).turns (F.asked named) earlier = (earlier.filterMap Sum.getLeft?).map fun y => (mode y.1, F.asked named (.inl y)) := by
  rw [Calls.turns, List.map_filterMap]
  exact List.filterMap_congr fun | .inl _, _ => rfl | .inr _, _ => rfl

abbrev look {α β : Type} (l : List (α × β)) (a : α) := l.lookup a
theorem lookup_zip {α β : Type} (f : α → β) {a} : ∀ {l : List α}, a ∈ l → look (l.zip (l.map f)) a = some (f a)
  | b :: l, m => by
    by_cases e : a = b; · simp [e]
    simpa [List.lookup_cons, beq_false_of_ne e] using lookup_zip f ((List.mem_cons.1 m).resolve_left e)

variable {mode common} {Z : StatefulProver Keys K X Pf} {F : Front Mode A K X Z.Witness Pf} {read split} (reads : F.Reads read split mode common) {S : Service (turnFace Mode A)} {t : ℕ}
include reads

theorem later_follows {x : (Z.disclosingLater read split t).Secrets} {keys h} (acts : F.Acts S x.1 keys t h) : (F.later mode common).Follows (F.asked x.2) (Z.disclosingLater read split t) S x keys h := by
  obtain ⟨x, named⟩ := x
  obtain ⟨All, first, turn⟩ := acts
  refine ⟨fun earlier log s τ => ∃ (l : List ((Common × ℕ) × Logged × List ((ℕ × ProofRequest) × Bytes × Bytes))) (σ : Z.State), earlier.filterMap Sum.getLeft? = l.map (·.1) ∧ log = l.map (·.2.1) ∧ τ = (named, σ, l.map (·.2.2)) ∧
    All ((l.map (·.1)).map (named ·.2 |>.1)) s σ ∧ ∀ z ∈ l, ∀ r ∈ (read (named z.1.2).1).2, look z.2.2 r = z.2.1.1.map fun e => ((z.2.1.2 r.1).elim [] (·.slotString), e.2[r.1]?.getD []), ?_, ?_⟩
  · exact (first.map_right (g := fun b => (b.1, named, b.2, [])) fun a b k => by exact ⟨k.1, [], _, rfl, rfl, rfl, k.2, nofun⟩).cast rfl (Eq.symm (RandomizedAlgorithm.run_bind ..))
  rintro earlier _ (⟨b, name⟩ | ⟨n, slot, r⟩) ⟨⟩ s _ - ok ⟨l, σ, turns, rfl, rfl, all, old⟩
  · refine ⟨?_, nofun⟩
    rintro _ ⟨⟩
    obtain ⟨lt, e, ok⟩ := ok
    dsimp only at e ok; subst e
    rw [turns] at lt ok
    have c := turn _ _ _ s σ (by simpa using lt) ok all
    rw [← reads.mode] at c
    refine (c.map_right (g := fun b => ((some (split b.1).1, (split b.1).2.drop (read (named name).1).2.length), named, b.2, l.map (·.2.2) ++ [(read (named name).1).2.zip (split b.1).2])) ?_).cast rfl (Eq.symm (RandomizedAlgorithm.run_bind ..))
    rintro a ⟨_, σ'⟩ ⟨e, π, ask, answered, ⟨⟩, all'⟩
    have seen := reads.seen (named name).1
    simp only [List.length_map] at ask ⊢
    rw [reads.out]
    suffices k : ∃ e', (e' = none ∨ e' = e) ∧ (e'.isSome ↔ ∃ f, a.1 = some (.inl f)) ∧ (some (common π.1), π.2.1.drop (read (named name).1).2.length) = (F.later mode common).turn (.inl ((read (named name).1).1, name)) a.1 (e'.map (·.1)) ∧
        ∀ r ∈ (read (named name).1).2, look ((read (named name).1).2.zip π.2.1) r = e'.map fun e => ((a.2.1 r.1).elim [] (·.slotString), e.2[r.1]?.getD []) by
      obtain ⟨e', k₁, k₂, k₃, k⟩ := k
      exact ⟨e, e', ask, k₁, k₂, k₃, l ++ [(((read (named name).1).1, name), (e', a.2.1), (read (named name).1).2.zip π.2.1)], σ', by simp [turns], by simp, by simp, by simpa using all', List.forall_mem_append.2 ⟨old, List.forall_mem_singleton.2 k⟩⟩
    revert answered seen
    obtain _ | y := F.seen (named name).1
    · rintro ⟨u, v⟩ (seen : _ = [])
      exact ⟨none, .inl rfl, by simp [u], by simp [Front.later, u, v], by rw [seen]; nofun⟩
    rintro ⟨⟨f, u⟩, every, rfl, v⟩ rfl
    exact ⟨_, .inr rfl, by simp [u], by simp [Front.later, u, v], fun r m => by rw [v]; exact lookup_zip _ m⟩
  refine ⟨nofun, ?_⟩
  rintro _ ⟨⟩
  obtain ⟨y, d, -, m⟩ := ok
  rw [turns, List.getElem?_map] at d
  obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 d
  refine ⟨_, congrArg (fun o => PMF.pure ((none, Option.toList o), _)) ?_, l, σ, by simp [turns], rfl, rfl, all, old⟩
  simp only [lookUp, List.getElem?_map, e, Option.map_some, Option.bind_some, Option.map_map]
  exact old z (List.mem_of_getElem? e) _ m

/-- **Zero knowledge after given answers**, for t turns and any number of showings. -/
theorem Front.later_hides {slots score admits leak} (D : LateStand Mode A slots) {T ε n k} (backs : D.toStand.Backs S score admits leak T t (n + t) ε) (splits : Late.Splits leak admits (fun _ => id) id)
    (session : (Z.disclosingLater read split t).Session n k) (keys) (acts : ∀ f, F.Acts S session.secrets.1 keys t (HashCore.ZK.ovr T f))
    (fair : ∀ earlier y u, Z.Admits session.secrets.1 earlier y u → admits (F.mode y) ((F.batch y u).members.map (·.1)) ∧ F.Serves score slots leak y u) :
    Under T (session.real keys).run (ideal ((F.later mode common).simulator Keys D) session keys).run (ε + opened n t + lateError (n + t) t) := by
  obtain ⟨own, bits, splits⟩ := splits
  have one {α} {a b : α} (e : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  refine Calls.hides' _ (F.asked session.secrets.2) D (bits := bits) backs session keys (fun m l a => ?_) (fun f => later_follows reads (acts f)) ?_
  · obtain ⟨_, _, _, _, _, _, _, -, -, -, told, -⟩ := backs
    have e : (l.map (·, true)).map (·.1) = l := by simp [Function.comp_def]
    obtain ⟨few, u, -⟩ := splits ⟨m, l.map (·, true)⟩ (e.symm ▸ a)
    obtain ⟨-, _, v, w, -⟩ := told ⟨m, l.map (·, true)⟩ (e.symm ▸ a)
    cases one (u.symm.trans v)
    refine ⟨by simpa using few, u.trans (congrArg PMF.pure (Prod.ext ?_ (congrArg (bits m) e)))⟩
    simp only [Late.marks, Batch.corrupted, e, List.zipIdx_map, List.filter_map, Function.comp_def, List.map_map, Prod.map, List.filter_true, id] at w ⊢
    refine List.map_congr_left fun y m => Prod.ext (Eq.symm ?_) rfl
    rw [← List.zipIdx_map_fst 0 l, List.map_map, List.zipIdx_map_fst] at w
    exact List.map_inj_left.1 w y m
  generalize session.secrets = x at fair
  obtain ⟨x, named⟩ := x
  rintro earlier (⟨b, name⟩ | ⟨n, slot, r⟩) ⟨⟩ ok <;> simp only [Calls.Fair, later_turns]
  · obtain ⟨lt, e, ok⟩ := ok
    subst e
    exact ⟨by simpa using lt, by dsimp only; rw [reads.mode]; exact (fair _ _ _ ok).1⟩
  obtain ⟨⟨b, name⟩, e, ⟨e', ok⟩, m⟩ := ok
  dsimp only at e' ok m; subst e'
  obtain ⟨a, P, H, y, t₀, classes, seen, same, slot', told, fine⟩ := fair _ _ _ ok
  refine ⟨_, (List.getElem?_map ..).trans (congrArg _ e), ?_⟩
  have s := reads.seen (named name).1
  rw [seen] at s; dsimp only [Divided.items] at m
  obtain _ | ⟨p, _⟩ := t₀; · cases (show _ = [] from s) ▸ m
  cases s
  have k := fine p _ rfl
  have u := congrArg (·.2) (one (((splits _ a).2.1.symm.trans told).trans rfl))
  obtain ⟨lt, right⟩ := k.right slot r.bits (List.mem_append_left _ (List.mem_map_of_mem m))
  simp only [reads.mode, Front.asked, Sum.elim_inl, slot', same]
  simp only [Front.batch, seen, Option.map_some, Option.elim_some, members_fst, k.scored classes] at a u ⊢
  refine ⟨a, rfl, by rw [u, List.getElem?_map, List.getElem?_range lt]; exact congrArg some right, ?_⟩
  rintro _ ⟨⟩
  exact ⟨by simp [List.getElem?_zipIdx, k.placed _ _ m], score_ask classes (k.shown _ _ m)⟩

end Proofs.Core.Shared
