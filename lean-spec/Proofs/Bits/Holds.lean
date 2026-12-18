-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.WithBits
import Proofs.Serves.Invariant
import Proofs.Wrapper.Congruence

/-! Each view with bits is made of a view of the service below, in which each batch was asked once. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Bits
open Statements Proofs.Serves
variable {I : Interface}

/-- What holds of the package at each position, from any state. -/
def Seated (Z : Service I) (admits : I.Mode → List ClientRequest → Prop) (φ : I.Mode → ClientRequest → ℕ → I.Package → Prop) : Prop :=
  ∀ hash state mode requests, admits mode requests → ∀ made ∈ ((Z.batch state mode requests).run hash).support, ∀ (i : ℕ), ∀ r ∈ requests[i]?, φ mode r i (made.2.1 i)

structure Shows (Taken : I.Mode → ClientRequest → Prop) (what : I.Ask) (listed : I.Answer → List Bytes) (φ : I.Mode → ClientRequest → ℕ → I.Package → Prop)
    (below : ServiceView I) (view : ServiceView I.withBits) : Prop where
  commitment : view.commitment = below.commitment
  published : view.published = below.published
  batches : view.withoutBits.batches = below.batches
  each : ∀ (turn : ℕ) mode file packages, view.batches[turn]? = some (mode, file, packages) → ∃ answer, (turn, what, answer) ∈ below.asks ∧
    (∀ r own handed, (r, own, handed) ∈ packages → ∃ i, φ mode r i own ∧ handed = if Taken mode r then (answer.elim [] listed)[i]? else none) ∧
    ∀ slot got, (turn, slot, got) ∈ view.asks → got = (answer.elim [] listed)[slot]?

theorem steps_few {Z : Service I} {hash sched} (D : Adversary I) : ∀ n (v : ServiceView I) σ, ∀ last ∈ ((Z.world.steps sched D n v σ).run hash).support,
    last.batches.length ≤ v.batches.length + n := by
  induction D with
  | stop => intro n v σ last m; obtain rfl := mem_pure.1 m; omega
  | query _ _ ih => intro n v σ last m; obtain ⟨x, -, m⟩ := mem_bind.1 m; have := ih _ _ _ _ _ m; exact this
  | sample _ _ ih => intro n v σ last m; obtain ⟨x, -, m⟩ := mem_bind.1 m; have := ih _ _ _ _ _ m; exact this
  | ask _ _ _ ih => intro n v σ last m; obtain ⟨x, -, m⟩ := mem_bind.1 m; have := ih _ _ _ _ _ m; exact this
  | nextBatch _ ih =>
    rintro (_ | n) v σ last m
    · obtain rfl := mem_pure.1 m; omega
    rw [World.steps] at m
    cases e : sched v <;> rw [e] at m
    · obtain rfl := mem_pure.1 m; omega
    obtain ⟨x, -, m⟩ := mem_bind.1 m
    have := ih _ _ _ _ _ m
    simp only [List.length_append, List.length_singleton] at this; omega

/-- It sees so many batches and asks about each, and then goes on. -/
def pre (what : I.Ask) : ℕ → Adversary I → Adversary I
  | 0, D => D
  | k + 1, D => pre what k (.nextBatch fun _ => .ask k what fun _ => D)

theorem pre_bounded (what : I.Ask) : ∀ k (D : Adversary I) a, D.Bounded 0 a k → (pre what k D).Bounded 0 (a + k) 0
  | 0, _, _, b => b
  | k + 1, D, a, b => by
    have := pre_bounded what k (.nextBatch fun _ => .ask k what fun _ => D) (a + 1) fun _ => ⟨a.succ_pos, k.lt_succ_self, fun _ => b⟩
    rwa [add_right_comm] at this

def Reach (Z : Service I) (what : I.Ask) (hash : Hash) (l : List (Batch I.Mode)) (v : ServiceView I) (σ : Z.State) : Prop :=
  ∀ (sched : ServiceView I → _) D n, (∀ u, ∀ b ∈ l[u.batches.length]?, sched u = some b) → ∀ last ∈ ((Z.world.steps sched D n v σ).run hash).support,
    last ∈ ((Z.world.experiment sched (fun _ _ => pre what l.length D) (n + l.length)).run hash).support

theorem holds {Z : Service I} {limits : Limits I.Mode} {Q φ} (Taken what listed) (seated : Seated Z limits.admits φ) (room : limits.batches ≤ limits.asks)
    (k : HoldsInEveryRun Z limits Q) (asks) :
    HoldsInEveryRun (Z.withBits Taken what listed) { limits with asks } fun hash view => ∃ below, Q hash below ∧ Shows Taken what listed φ below view := by
  intro run hash view seen
  have few : view.batches.length ≤ limits.batches := by
    obtain ⟨s, -, m⟩ := mem_bind.1 seen
    exact (steps_few _ _ _ _ _ m).trans ((Nat.zero_add _).trans_le run.few)
  obtain ⟨below, l, σ, shows, long, fits, reach⟩ : ∃ below l σ, Shows Taken what listed φ below view ∧ l.length = below.batches.length ∧
      (∀ b ∈ l, limits.admits b.mode (b.members.map (·.1))) ∧ Reach Z what hash l below σ := by
    refine holds_of_keeps (service := Z.withBits Taken what listed) (limits := { limits with asks })
      (property := fun hash view => ∃ below l σ, Shows Taken what listed φ below view ∧ l.length = below.batches.length ∧
        (∀ b ∈ l, limits.admits b.mode (b.members.map (·.1))) ∧ Reach Z what hash l below σ)
      (Inv := fun hash C first batches asked state => ∃ (below : ServiceView I) (l : _), C = below.commitment ∧ first = below.published ∧
        batches.map (fun (mode, file, packages) => (mode, file, packages.map fun (r, own, _) => (r, own))) = below.batches ∧ state.2.length = batches.length ∧
        (∀ (turn : ℕ) mode file packages, batches[turn]? = some (mode, file, packages) → ∃ answer, (turn, what, answer) ∈ below.asks ∧ state.2[turn]? = some (answer.elim [] listed) ∧
          ∀ r own handed, (r, own, handed) ∈ packages → ∃ i, φ mode r i own ∧ handed = if Taken mode r then (answer.elim [] listed)[i]? else none) ∧
        (∀ a ∈ asked, a.1 < state.2.length ∧ a.2.2 = state.2[a.1]?.bind (·[a.2.1]?)) ∧ l.length = below.batches.length ∧
        (∀ b ∈ l, limits.admits b.mode (b.members.map (·.1))) ∧ Reach Z what hash l below state.1) (fun hash => ⟨fun s m => ?_, ?_, ?_⟩) ?_ run hash view seen
    · obtain ⟨x, mx, m⟩ := mem_bind.1 m
      obtain rfl := mem_pure.1 m
      exact ⟨{ commitment := x.1, published := x.2.1 }, [], rfl, rfl, rfl, rfl, nofun, nofun, rfl, nofun, fun _ _ _ _ last u => mem_bind.2 ⟨x, mx, u⟩⟩
    · rintro _ _ batches asked ⟨σ, kept⟩ b ⟨below, l, rfl, rfl, same, long, each, asks, len, fits, reach⟩ ok r m
      obtain ⟨x, mx, m⟩ := mem_bind.1 m
      obtain ⟨y, my, m⟩ := mem_bind.1 m
      obtain rfl := mem_pure.1 m
      dsimp only at *
      have len' : kept.length = l.length := by rw [long, len, ← same, List.length_map]
      refine ⟨{ below with batches := below.batches ++ [(b.mode, x.1, (b.members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, x.2.1 member.2))]
                           asks := below.asks ++ [(kept.length, what, y.1)] }, l ++ [b], rfl, rfl, ?_, by simp [long], fun turn mode file packages e => ?_, fun a u => ?_,
        by simp [len], List.forall_mem_append.2 ⟨fits, List.forall_mem_singleton.2 ok⟩, fun sched D n agree last u => ?_⟩
      · simp only [List.map_append, same, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
      · by_cases lt : turn < batches.length
        · rw [List.getElem?_append_left lt] at e
          obtain ⟨answer, u, v, w⟩ := each _ _ _ _ e
          exact ⟨answer, List.mem_append_left _ u, (List.getElem?_append_left (long ▸ lt)).trans v, w⟩
        obtain rfl : turn = batches.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
        rw [List.getElem?_concat_length] at e; cases e
        refine ⟨y.1, by simp [long], by rw [← long, List.getElem?_concat_length], fun r own handed u => ?_⟩
        obtain ⟨z, mz, e⟩ := List.mem_map.1 u
        cases e
        have at' : (b.members.map (·.1))[z.2]? = some z.1.1 := by rw [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 mz).1]; rfl
        exact ⟨z.2, seated _ _ _ _ ok x mx _ _ at', by simp only [at', Option.mem_def, Option.some.injEq, exists_eq_left']⟩
      · obtain ⟨lt, e⟩ := asks a u
        exact ⟨by simp; omega, by rw [List.getElem?_append_left lt]; exact e⟩
      · rw [List.length_append, List.length_singleton, ← add_assoc, add_right_comm, pre]
        refine reach sched _ (n + 1) (fun w c e => agree w c ((List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e)) last ?_
        rw [World.steps, agree below b (by rw [← len]; exact List.getElem?_concat_length)]
        refine mem_bind.2 ⟨(_, x.2.2), mem_bind.2 ⟨x, mx, mem_pure.2 rfl⟩, mem_bind.2 ⟨y, len' ▸ my, len' ▸ u⟩⟩
    · rintro _ _ batches asked ⟨σ, kept⟩ t a ⟨below, l, rfl, rfl, same, long, each, asks, more⟩ lt r m
      obtain rfl := mem_pure.1 m
      exact ⟨below, l, rfl, rfl, same, long, each, List.forall_mem_append.2 ⟨asks, List.forall_mem_singleton.2 ⟨long ▸ lt, rfl⟩⟩, more⟩
    · rintro hash view state ⟨below, l, a, b, same, long, each, asks, more⟩
      refine ⟨below, l, _, ⟨a, b, same, fun turn mode file packages e => ?_⟩, more⟩
      obtain ⟨answer, u, v, w⟩ := each _ _ _ _ e
      exact ⟨answer, u, w, fun slot got m => (asks _ m).2.trans (by rw [v]; rfl)⟩
  have short : l.length ≤ limits.batches := by rw [long, ← shows.batches]; exact (List.length_map _).trans_le few
  exact ⟨below, k ⟨fun u => l[u.batches.length]?, fun _ _ => pre what l.length .stop, 0 + l.length, fun u b e => fits b (List.mem_of_getElem? e),
    fun _ _ => Wrapper.bounded_mono _ (Nat.zero_le _) (by omega) (pre_bounded what _ .stop 0 trivial), by omega⟩ hash below
    (reach _ .stop 0 (fun _ _ => id) below (mem_pure.2 rfl)), shows⟩

end Proofs.Bits
