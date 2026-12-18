-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Sites.Part
import Proofs.Wrapper.Congruence

/-! What holds in every run of each service holds of its part of a run of all together. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Sites
open Statements Proofs.Wrapper
variable {I : Interface}

/-- From this view and state, the service can go through these calls to a view with the property. -/
def Goes (S : Service I) (h : Hash) (Q : ServiceView I → Prop) : List (Batch I.Mode ⊕ ℕ × I.Ask) → ServiceView I → S.State → Prop
  | [], u, _ => Q u
  | .inl b :: l, u, s => ∃ x ∈ ((atHash S h).batch s b).support, Goes S h Q l { u with batches := u.batches ++ [x.1] } x.2
  | .inr k :: l, u, s => k.1 < u.batches.length ∧
      ∃ x ∈ ((S.ask s k.1 k.2).run h).support, Goes S h Q l { u with asks := u.asks ++ [(k.1, k.2, x.1)] } x.2

def scripted : List (Batch I.Mode ⊕ ℕ × I.Ask) → Adversary I
  | [] => .stop
  | .inl _ :: l => .nextBatch fun _ => scripted l
  | .inr k :: l => .ask k.1 k.2 fun _ => scripted l

theorem Goes.run {S : Service I} {h Q} (sched : ServiceView I → Option (Batch I.Mode)) (q) : ∀ (l u s n r), Goes S h Q l u s →
    (l.filterMap Sum.getLeft?).length ≤ n → (l.filterMap Sum.getRight?).length ≤ r →
    (∀ v k, v.batches.length = u.batches.length + k → sched v = (l.filterMap Sum.getLeft?)[k]?) →
    (scripted l).Bounded q r u.batches.length ∧ ∃ v ∈ ((atHash S h).steps sched (scripted l) n u s).support, Q v
  | [], u, s, n, r, g, _, _, _ => ⟨trivial, u, by simp [scripted, World.steps, pure_is], g⟩
  | .inl b :: l, u, s, 0, r, _, a, _, _ => by simp at a
  | .inl b :: l, u, s, n + 1, r, ⟨x, m, g⟩, a, c, e => by
    obtain ⟨k, v, mv, p⟩ := Goes.run sched q l _ _ n r g (by simpa using a) c fun v k w =>
      (e v (k + 1) (by simp at w; omega)).trans (by simp)
    refine ⟨fun _ => by simpa using k, v, ?_, p⟩
    have : sched u = some b := (e u 0 rfl).trans (by simp)
    simp only [scripted, World.steps, this, bind_is]
    exact (PMF.mem_support_bind_iff ..).2 ⟨x, m, mv⟩
  | .inr j :: l, u, s, n, r, ⟨lt, x, m, g⟩, a, c, e => by
    have c : (l.filterMap Sum.getRight?).length + 1 ≤ r := c
    obtain ⟨k, v, mv, p⟩ := Goes.run sched q l _ _ n (r - 1) g a (by omega) e
    refine ⟨⟨by omega, lt, fun _ => k⟩, v, ?_, p⟩
    simp only [scripted, World.steps, bind_is]
    exact (PMF.mem_support_bind_iff ..).2 ⟨x, m, mv⟩

theorem Goes.holds {S : Service I} {limits property h} (k : HoldsInEveryRun S limits property) {x l v}
    (m : x ∈ (S.start.run h).support) (g : Goes S h (· = v) l { commitment := x.1, published := x.2.1 } x.2.2)
    (few : (l.filterMap Sum.getLeft?).length ≤ limits.batches) (few' : (l.filterMap Sum.getRight?).length ≤ limits.asks)
    (fits : ∀ b ∈ l.filterMap Sum.getLeft?, limits.admits b.mode (b.members.map (·.1))) : property h v := by
  obtain ⟨b, v, mv, rfl⟩ := Goes.run (fun v => (l.filterMap Sum.getLeft?)[v.batches.length]?) limits.queries l _ _ _ _ g few few'
    fun v k e => by simp [e]
  refine k ⟨fun v => (l.filterMap Sum.getLeft?)[v.batches.length]?, fun _ _ => scripted l, limits.batches,
    fun _ b m => fits b (List.mem_of_getElem? m), fun _ _ => b, le_rfl⟩ h v ?_
  rw [run_experiment]
  exact (PMF.mem_support_bind_iff ..).2 ⟨x, m, mv⟩

theorem mem_inOrder {h : Hash} : ∀ {n} {α : Fin n → Type} {f : ∀ i, RandomizedAlgorithm (α i)} {x},
    x ∈ ((inOrder f).run h).support → ∀ i, x i ∈ ((f i).run h).support
  | 0, _, _, _, _, i => i.elim0
  | n + 1, α, f, x, m, i => by
    simp only [inOrder, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
    obtain ⟨a, ma, b, mb, rfl⟩ := m
    exact Fin.cases ma (fun i => mem_inOrder mb i) i

variable {ι : Type} [DecidableEq ι] {P : ι → HolographicProtocol} (Z : ∀ i, Service (P i).interface.withRenewals)
  (start : RandomizedAlgorithm (∀ i, Commitment × ProofStrings × (Z i).State)) (i : ι)

theorem part_length (u : ServiceView (jointInterface P)) : (ServiceView.partBelow (P := P) u i).batches.length = (u.batches.map (·.1.1)).count i := by
  simp only [ServiceView.partBelow]
  induction u.batches with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨⟨j, m⟩, x⟩ := a
    by_cases e : j = i <;> simp [List.filterMap_cons, e, List.count_cons, ih]

theorem part_batch (u : ServiceView (jointInterface P)) (ok : ∀ a ∈ u.asks, a.1 < u.batches.length) (j mode x) :
    ServiceView.partBelow (P := P) { u with batches := u.batches ++ [(⟨j, mode⟩, x)] } i =
      if e : j = i then { ServiceView.partBelow (P := P) u i with batches := (ServiceView.partBelow (P := P) u i).batches ++ [(e ▸ mode, x)] } else ServiceView.partBelow (P := P) u i := by
  have : (ServiceView.partBelow (P := P) { u with batches := u.batches ++ [(⟨j, mode⟩, x)] } i).asks = (ServiceView.partBelow (P := P) u i).asks :=
    List.filterMap_congr fun a m => by
      have := ok a m
      dsimp only
      rw [List.map_append, List.getElem?_append_left (by simpa), List.take_append_of_le_length (by simpa using this.le)]
  split <;> rename_i e
  all_goals
    simp only [ServiceView.partBelow] at this ⊢
    rw [this]; simp [e]

theorem part_bitCheck (u : ServiceView (jointInterface P)) (k x) : let turns := u.batches.map (·.1.1)
    ServiceView.partBelow (P := P) { u with asks := u.asks ++ [(k, x)] } i = if turns[k]? = some i
      then { ServiceView.partBelow (P := P) u i with asks := (ServiceView.partBelow (P := P) u i).asks ++ [((turns.take k).count i, x)] } else ServiceView.partBelow (P := P) u i := by
  intro turns
  split <;> rename_i e <;> simp only [turns] at e <;>
    simp only [ServiceView.partBelow, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, e, if_true, if_false, List.append_nil, turns]

theorem part_goes (admits : (jointInterface P).Mode → List ClientRequest → Prop) (h : Hash) (sched : ServiceView (jointInterface P) → Option (Batch (jointInterface P).Mode))
    (fits : ∀ view, ∀ b ∈ sched view, admits b.mode (b.members.map (·.1))) (v) (a : Adversary (jointInterface P)) :
    ∀ n u (s : (Service.together Z start).State) q r, s.2 = u.batches.map (·.1.1) → (∀ a ∈ u.asks, a.1 < u.batches.length) →
      a.Bounded q r u.batches.length → v ∈ ((atHash (Service.together Z start) h).steps sched a n u s).support →
      ∃ l, Goes (Z i) h (· = ServiceView.partBelow (P := P) v i) l (ServiceView.partBelow (P := P) u i) (s.1 i) ∧
        (l.filterMap Sum.getLeft?).length ≤ n ∧ (l.filterMap Sum.getRight?).length ≤ r ∧
        ∀ b ∈ l.filterMap Sum.getLeft?, admits ⟨i, b.mode⟩ (b.members.map (·.1)) := by
  have stop {u s n r} (m : v ∈ (PMF.pure u).support) : ∃ l, Goes (Z i) h (· = ServiceView.partBelow (P := P) v i) l (ServiceView.partBelow (P := P) u i) s ∧
      (l.filterMap Sum.getLeft?).length ≤ n ∧ (l.filterMap Sum.getRight?).length ≤ r ∧
      ∀ b ∈ l.filterMap Sum.getLeft?, admits ⟨i, b.mode⟩ (b.members.map (·.1)) := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact ⟨[], rfl, Nat.zero_le _, Nat.zero_le _, nofun⟩
  induction a with
  | stop => intro n u s q r _ _ _ m; rw [World.steps] at m; exact stop m
  | query input next ih =>
    intro n u s q r t ok b m
    simp only [World.steps, bind_is, PMF.pure_bind] at m
    exact ih _ n ⟨u.1, u.2, u.3, u.4, u.5 ++ [(input, h input)], u.6⟩ s _ r t ok (b.2 _) m
  | sample bound next ih =>
    intro n u s q r t ok b m
    simp only [World.steps, bind_is] at m
    obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih _ n ⟨u.1, u.2, u.3, u.4, u.5, u.6 ++ [x.1]⟩ s _ r t ok (b _) m
  | nextBatch next ih =>
    rintro (_ | n) u ⟨s, turns⟩ q r t ok b m
    · rw [World.steps] at m; exact stop m
    rw [World.steps] at m
    cases e : sched u with
    | none => rw [e] at m; exact stop m
    | some c =>
      have fit := fits u c e
      obtain ⟨⟨j, mode⟩, members⟩ := c
      rw [e] at m
      obtain ⟨_, k, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨_, k', rfl⟩ := (PMF.mem_support_map_iff ..).1 k
      erw [RandomizedAlgorithm.run_bind] at k'
      obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 k'
      obtain ⟨l, g, a₁, a₂, a₃⟩ := (fun a b c => ih _ n _ _ q r a b c m) (by simpa using t)
        (by exact fun a m => (ok a m).trans_le (by simp)) (by simpa using b _)
      dsimp only at g
      rw [part_batch i u ok] at g
      by_cases same : j = i
      · subst same
        rw [dif_pos rfl, Function.update_self] at g
        exact ⟨.inl ⟨mode, members⟩ :: l, ⟨_, (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩, g⟩, Nat.succ_le_succ a₁, a₂,
          List.forall_mem_cons.2 ⟨fit, a₃⟩⟩
      · rw [dif_neg same, Function.update_of_ne (Ne.symm same)] at g
        exact ⟨l, g, a₁.trans n.le_succ, a₂, a₃⟩
  | ask k what next ih =>
    rintro n u ⟨s, turns⟩ q r t ok ⟨pos, lt, b⟩ m
    obtain rfl : turns = _ := t
    rw [World.steps] at m
    obtain ⟨x, mx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨j, e⟩ : ∃ j, (u.batches.map (·.1.1))[k]? = some j := ⟨_, List.getElem?_eq_getElem (by simpa)⟩
    simp only [Service.together, e, RandomizedAlgorithm.run_bind] at mx
    obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 mx
    obtain ⟨l, g, a₁, a₂, a₃⟩ := ih _ n { u with asks := _ } _ q (r - 1) rfl
      (List.forall_mem_append.2 ⟨ok, List.forall_mem_singleton.2 lt⟩) (b _) m
    dsimp only at g
    rw [part_bitCheck i u, e] at g
    by_cases same : j = i
    · subst same
      rw [if_pos rfl, Function.update_self] at g
      refine ⟨.inr (((u.batches.map (·.1.1)).take k).count j, what) :: l, ⟨?_, y, my, g⟩, a₁, show _ + 1 ≤ r by omega, a₃⟩
      rw [part_length]
      refine lt_of_lt_of_le ?_ ((List.take_sublist (k + 1) _).count_le j)
      rw [List.take_succ, e]; simp
    · rw [if_neg (by simpa), Function.update_of_ne (Ne.symm same)] at g
      exact ⟨l, g, a₁, by omega, a₃⟩

theorem steps_published (V : World PMF I) (sched v) (a : Adversary I) :
    ∀ n u s, v ∈ (V.steps sched a n u s).support → v.published = u.published := by
  have stop {u} (m : v ∈ (PMF.pure u).support) : v.published = u.published := by rw [(PMF.mem_support_pure_iff ..).1 m]
  induction a with
  | stop => intro n u s m; rw [World.steps] at m; exact stop m
  | nextBatch next ih =>
    rintro (_ | n) u s m <;> rw [World.steps] at m
    · exact stop m
    split at m
    · exact stop m
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (ih _ _ _ _ m :)
  | query _ _ ih | sample _ _ ih | ask _ _ _ ih =>
    intro n u s m; rw [World.steps] at m
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (ih _ _ _ _ m :)

theorem holds_together {limits : Limits (jointInterface P).Mode} {property : ∀ i, Hash → ServiceView (P i).interface.withRenewals → Prop}
    (each : ∀ i, HoldsInEveryRun (Z i) ⟨fun mode => limits.admits ⟨i, mode⟩, limits.batches, limits.queries, limits.asks⟩ (property i))
    (usual : ∀ h, ∀ x ∈ (start.run h).support, ∀ i, x i ∈ ((Z i).start.run h).support) :
    HoldsInEveryRun (Service.together Z start) limits fun h v => (∀ i, property i h (v.partBelow i)) ∧
      ∃ x ∈ (start.run h).support, v.published = fun i => ((x i).1, (x i).2.1) := by
  intro run h v m
  rw [run_experiment] at m
  obtain ⟨x, mx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  simp only [Service.together, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at mx
  obtain ⟨started, ms, rfl⟩ := mx
  refine ⟨fun i => ?_, started, ms, steps_published _ _ _ _ _ _ _ m⟩
  obtain ⟨l, g, a₁, a₂, a₃⟩ := part_goes Z start i limits.admits h _ run.fits v _ _ ⟨_, _, [], [], [], []⟩ (_, []) _ _ rfl (fun _ m => (List.not_mem_nil m).elim) (run.bounded _ _) m
  exact Goes.holds (each i) (usual h _ ms i) g (a₁.trans run.few) a₂ a₃

end Proofs.Sites
