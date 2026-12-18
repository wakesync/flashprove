-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Sites.Runs

/-! What holds in every run of a service holds of its part of a run of a service that passes some calls on to it. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Wrapper Proofs.Sites
variable {I I' : Interface}

/-- Each call of S is no call of S' or one. The part f and the relation R read the turns and bit checks so far. -/
structure PassesOn (S : Service I) (S' : Service I') (h : Hash) (admits : I.Mode → List ClientRequest → Prop) (admits' : I'.Mode → List ClientRequest → Prop)
    (f : List (Shown I) → List (ℕ × I.Ask × Option I.Answer) → ServiceView I') (R : List (Shown I) → S.State → S'.State → Prop) : Prop where
  batch : ∀ bs as s s' b, R bs s s' → (∀ a ∈ as, a.1 < bs.length) → admits b.mode (b.members.map (·.1)) → ∀ x ∈ ((atHash S h).batch s b).support,
    f (bs ++ [x.1]) as = f bs as ∧ R (bs ++ [x.1]) x.2 s' ∨ ∃ b', admits' b'.mode (b'.members.map (·.1)) ∧ ∃ x' ∈ ((atHash S' h).batch s' b').support,
      f (bs ++ [x.1]) as = { f bs as with batches := (f bs as).batches ++ [x'.1] } ∧ R (bs ++ [x.1]) x.2 x'.2
  bitCheck : ∀ bs as s s' k a, R bs s s' → k < bs.length → ∀ x ∈ ((S.ask s k a).run h).support,
    f bs (as ++ [(k, a, x.1)]) = f bs as ∧ R bs x.2 s' ∨ ∃ k' < (f bs as).batches.length, ∃ a', ∃ x' ∈ ((S'.ask s' k' a').run h).support,
      f bs (as ++ [(k, a, x.1)]) = { f bs as with asks := (f bs as).asks ++ [(k', a', x'.1)] } ∧ R bs x.2 x'.2

variable {S : Service I} {S' : Service I'} {h : Hash} {f R}

theorem PassesOn.goes {admits admits'} (k : PassesOn S S' h admits admits' f R) (sched : ServiceView I → Option (Batch I.Mode))
    (fits : ∀ view, ∀ b ∈ sched view, admits b.mode (b.members.map (·.1))) (v : ServiceView I) (a : Adversary I) :
    ∀ n (u : ServiceView I) s s' q r, R u.batches s s' → (∀ a ∈ u.asks, a.1 < u.batches.length) →
      a.Bounded q r u.batches.length → v ∈ ((atHash S h).steps sched a n u s).support →
      ∃ l, Goes S' h (· = f v.batches v.asks) l (f u.batches u.asks) s' ∧
        (l.filterMap Sum.getLeft?).length ≤ n ∧ (l.filterMap Sum.getRight?).length ≤ r ∧
        ∀ b ∈ l.filterMap Sum.getLeft?, admits' b.mode (b.members.map (·.1)) := by
  have stop {u s n r} (m : v ∈ (PMF.pure u).support) : ∃ l, Goes S' h (· = f v.batches v.asks) l (f u.batches u.asks) s ∧
      (l.filterMap Sum.getLeft?).length ≤ n ∧ (l.filterMap Sum.getRight?).length ≤ r ∧
      ∀ b ∈ l.filterMap Sum.getLeft?, admits' b.mode (b.members.map (·.1)) := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact ⟨[], rfl, Nat.zero_le _, Nat.zero_le _, nofun⟩
  induction a with
  | stop => intro n u s s' q r _ _ _ m; rw [World.steps] at m; exact stop m
  | query input next ih =>
    intro n u s s' q r t ok b m
    simp only [World.steps, bind_is, PMF.pure_bind] at m
    exact ih _ n ⟨u.1, u.2, u.3, u.4, u.5 ++ [(input, h input)], u.6⟩ s s' _ r t ok (b.2 _) m
  | sample bound next ih =>
    intro n u s s' q r t ok b m
    simp only [World.steps, bind_is] at m
    obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih _ n ⟨u.1, u.2, u.3, u.4, u.5, u.6 ++ [x.1]⟩ s s' _ r t ok (b _) m
  | nextBatch next ih =>
    rintro (_ | n) u s s' q r t ok b m
    · rw [World.steps] at m; exact stop m
    rw [World.steps] at m
    cases e : sched u with
    | none => rw [e] at m; exact stop m
    | some c =>
      rw [e] at m
      obtain ⟨x, mx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      have go s' t := ih x.1 n { u with batches := u.batches ++ [x.1] } x.2 s' q r t (fun a m => (ok a m).trans_le (by simp)) (by simpa using b _) m
      obtain ⟨same, t⟩ | ⟨c', fit, x', mx', same, t⟩ := k.batch _ _ _ _ c t ok (fits u c e) x mx
      all_goals obtain ⟨l, g, a₁, a₂, a₃⟩ := go _ t; dsimp only at g; rw [same] at g
      · exact ⟨l, g, a₁.trans n.le_succ, a₂, a₃⟩
      · exact ⟨.inl c' :: l, ⟨x', mx', g⟩, Nat.succ_le_succ a₁, a₂, List.forall_mem_cons.2 ⟨fit, a₃⟩⟩
  | ask i what next ih =>
    rintro n u s s' q r t ok ⟨pos, lt, b⟩ m
    rw [World.steps] at m
    obtain ⟨x, mx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    have go s' t := ih x.1 n { u with asks := u.asks ++ [(i, what, x.1)] } x.2 s' q (r - 1) t
      (List.forall_mem_append.2 ⟨ok, List.forall_mem_singleton.2 lt⟩) (b _) m
    obtain ⟨same, t⟩ | ⟨i', lt, a', x', mx', same, t⟩ := k.bitCheck _ u.asks _ _ i what t lt x mx
    all_goals obtain ⟨l, g, a₁, a₂, a₃⟩ := go _ t; dsimp only at g; rw [same] at g
    · exact ⟨l, g, a₁, by omega, a₃⟩
    · exact ⟨.inr (i', a') :: l, ⟨lt, x', mx', g⟩, a₁, show _ + 1 ≤ r by omega, a₃⟩

theorem PassesOn.holds {limits : Limits I.Mode} {admits' property} (k : PassesOn S S' h limits.admits admits' f R)
    (holds : HoldsInEveryRun S' ⟨admits', limits.batches, limits.queries, limits.asks⟩ property) (run : Run I limits) {C p s x v}
    (m : x ∈ (S'.start.run h).support) (first : f [] [] = { commitment := x.1, published := x.2.1 }) (begun : R [] s x.2.2)
    (mv : v ∈ ((atHash S h).steps run.scheduler (run.adversary C p) run.batchCount { commitment := C, published := p } s).support) :
    property h (f v.batches v.asks) := by
  obtain ⟨l, g, a₁, a₂, a₃⟩ := k.goes _ run.fits v _ _ ⟨C, p, [], [], [], []⟩ s _ _ _ begun nofun (run.bounded _ _) mv
  exact Goes.holds holds m (first ▸ g) (a₁.trans run.few) a₂ a₃

section only
variable {ι : Type} [DecidableEq ι] {M : ι → Type} {α β : Type} (i : ι)

def ownTurns (bs : List ((Σ j, M j) × α)) : List (M i × α) :=
  bs.filterMap fun (⟨j, mode⟩, shown) => if h : j = i then some (h ▸ mode, shown) else none

def ownBitChecks (turns : List ι) (as : List (ℕ × β)) : List (ℕ × β) :=
  as.filterMap fun (turn, evidence) => if turns[turn]? = some i then some ((turns.take turn).count i, evidence) else none

theorem ownTurns_length : ∀ bs : List ((Σ j, M j) × α), (ownTurns i bs).length = (bs.map (·.1.1)).count i
  | [] => rfl
  | (⟨j, m⟩, x) :: l => by
    have ih := ownTurns_length l
    by_cases e : j = i <;> simpa [ownTurns, e] using ih

theorem ownTurns_self (bs : List ((Σ j, M j) × α)) (m x) : ownTurns i (bs ++ [(⟨i, m⟩, x)]) = ownTurns i bs ++ [(m, x)] := by simp [ownTurns]
theorem ownTurns_other (bs : List ((Σ j, M j) × α)) {j} (ne : j ≠ i) (m x) : ownTurns i (bs ++ [(⟨j, m⟩, x)]) = ownTurns i bs := by simp [ownTurns, ne]

theorem ownBitChecks_turn {turns : List ι} {as : List (ℕ × β)} (ok : ∀ a ∈ as, a.1 < turns.length) (l) : ownBitChecks i (turns ++ l) as = ownBitChecks i turns as :=
  List.filterMap_congr fun a m => by
    dsimp only
    rw [List.getElem?_append_left (ok a m), List.take_append_of_le_length (ok a m).le]

theorem ownBitChecks_bitCheck (turns : List ι) (as : List (ℕ × β)) (k x) : ownBitChecks i turns (as ++ [(k, x)]) =
    if turns[k]? = some i then ownBitChecks i turns as ++ [((turns.take k).count i, x)] else ownBitChecks i turns as := by
  split <;> rename_i e <;> simp [ownBitChecks, e]

theorem count_take_lt {turns : List ι} {k} (e : turns[k]? = some i) : (turns.take k).count i < turns.count i := by
  refine lt_of_lt_of_le ?_ ((List.take_sublist (k + 1) _).count_le i)
  rw [List.take_succ, e]; simp
end only

end Proofs.Joint
