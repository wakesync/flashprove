-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Staggered
import Proofs.Wrapper.Congruence

/-! A world with the joint interface gives a staggered one, which keeps back what is published until it is asked for.
A run of the second is a function of a run of the first. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Staggered
open Statements Proofs.Wrapper
open Proofs.Prover (Coupled)
variable {n : ℕ} {P : Fin n → HolographicProtocol}
local notation "I" => jointInterface P
local notation "K" => staggeredInterface P

/-- The number of a turn among those that are kept. -/
def placed (kept : List Bool) (k : ℕ) : Option ℕ := if kept[k]? = some true then some ((kept.take k).count true) else none

theorem placed_cases {β : Type} (L : List (Option β)) (k) :
    ((L[k]? = none ∨ L[k]? = some none) ∧ placed (L.map (·.isSome)) k = none) ∨ ∃ b j, L[k]? = some (some b) ∧ placed (L.map (·.isSome)) k = some j ∧
      (L.filterMap id)[j]? = some b ∧ (L.filterMap id).take j = (L.take k).filterMap id := by
  rcases e : L[k]? with _ | _ | b
  iterate 2 exact .inl (by simp [placed, e])
  have length (M : List (Option β)) : (M.map (·.isSome)).count true = (M.filterMap id).length := by
    induction M with
    | nil => rfl
    | cons a M ih => cases a <;> simp_all
  obtain ⟨lt, at'⟩ := List.getElem?_eq_some_iff.1 e
  have split : L.filterMap id = (L.take k).filterMap id ++ b :: (L.drop (k + 1)).filterMap id := by
    conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons lt, at', List.filterMap_append]
    rfl
  refine .inr ⟨b, ((L.take k).filterMap id).length, rfl, ?_, ?_, ?_⟩
  · rw [placed, if_pos (by simp [e]), ← List.map_take, length]
  all_goals rw [split]; simp

def up (x : Shown I) : Shown K := (.inl x.1, .inl x.2.1, x.2.2)
def asked (pub : (I).Published) (i : Fin n) : Shown K := (.inr i, .inr (pub i), [])
abbrev kept (u : ServiceView K) : List Bool := u.batches.map (·.1.isLeft)

@[reducible] def lifted (V : World PMF I) : World PMF K where
  State := (I).Published × List Bool × V.State
  start := V.start.map fun x => (x.1, (), x.2.1, [], x.2.2)
  draw := V.draw
  query s i := (V.query s.2.2 i).map fun x => (x.1, s.1, s.2.1, x.2)
  batch s b := b.mode.elim (fun m => (V.batch s.2.2 ⟨m, b.members⟩).map fun x => (up x.1, s.1, s.2.1 ++ [true], x.2))
    fun i => PMF.pure (asked s.1 i, s.1, s.2.1 ++ [false], s.2.2)
  ask s k a := (placed s.2.1 k).elim (PMF.pure (none, s)) fun j => (V.ask s.2.2 j a).map fun x => (x.1, s.1, s.2.1, x.2)

variable (sched : ServiceView (staggeredInterface P) → Option (Batch (staggeredInterface P).Mode)) (pub : (jointInterface P).Published)

/-- The view in which all is published at the start. -/
def ahead (u : ServiceView K) : ServiceView I :=
  { u with
    published := pub
    batches := u.batches.filterMap fun x => x.1.getLeft?.bind fun m => x.2.1.getLeft?.map (m, ·, x.2.2)
    asks := u.asks.filterMap fun a => (placed (kept u) a.1).map (·, a.2) }

def Shows (u : ServiceView K) : Prop := ∀ turn ∈ u.batches, turn.2.1.getRight? = turn.1.getRight?.map pub

theorem ahead_bitChecks (u : ServiceView K) (ok : ∀ a ∈ u.asks, a.1 < u.batches.length) (x) :
    (ahead pub { u with batches := u.batches ++ [x] }).asks = (ahead pub u).asks :=
  List.filterMap_congr fun a m => by
    have := ok a m
    simp only [placed, kept]
    rw [List.map_append, List.getElem?_append_left (by simpa), List.take_append_of_le_length (by simpa using this.le)]

theorem ahead_up (u : ServiceView K) (ok : ∀ a ∈ u.asks, a.1 < u.batches.length) (x) :
    ahead pub { u with batches := u.batches ++ [up x] } = { ahead pub u with batches := (ahead pub u).batches ++ [x] } := by
  have := ahead_bitChecks pub u ok (up x)
  simp only [ahead] at this ⊢
  rw [this, List.filterMap_append]; rfl

theorem ahead_asked (u : ServiceView K) (ok : ∀ a ∈ u.asks, a.1 < u.batches.length) (i) :
    ahead pub { u with batches := u.batches ++ [asked pub i] } = ahead pub u := by
  have := ahead_bitChecks pub u ok (asked pub i)
  simp only [ahead] at this ⊢
  rw [this]; simp [asked]

theorem ahead_bitCheck (u : ServiceView K) (k x) : ahead pub { u with asks := u.asks ++ [(k, x)] } =
    (placed (kept u) k).elim (ahead pub u) fun j => { ahead pub u with asks := (ahead pub u).asks ++ [(j, x)] } := by
  cases e : placed (kept u) k <;> simp only [kept] at e <;>
    simp only [ahead, kept, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, e, Option.map, Option.elim, List.append_nil]

def adversary : Adversary K → ℕ → ServiceView K → Adversary I
  | .stop, _, _ => .stop
  | .query i next, m, u => .query i fun x => adversary (next x) m { u with trace := u.trace ++ [(i, x)] }
  | .sample b next, m, u => .sample b fun x => adversary (next x) m { u with randomSamples := u.randomSamples ++ [x.val] }
  | .nextBatch _, 0, _ => .stop
  | .nextBatch next, m + 1, u => (sched u).elim .stop fun b => b.mode.elim
      (fun _ => .nextBatch fun x => adversary (next (up x)) m { u with batches := u.batches ++ [up x] })
      fun i => adversary (next (asked pub i)) m { u with batches := u.batches ++ [asked pub i] }
  | .ask k what next, m, u => (placed (kept u) k).elim (adversary (next none) m { u with asks := u.asks ++ [(k, what, none)] })
      fun j => .ask j what fun x => adversary (next x) m { u with asks := u.asks ++ [(k, what, x)] }

/-- The staggered view, as far as these answers determine it. -/
def replay : Adversary K → ℕ → ServiceView K → List (Shown I) → List (ℕ × (I).Ask × Option (I).Answer) → Trace → List ℕ → ServiceView K
  | .stop, _, u, _, _, _, _ => u
  | .query _ next, m, u, bs, ps, qs, cs => qs.head?.elim u fun q => replay (next q.2) m { u with trace := u.trace ++ [q] } bs ps qs.tail cs
  | .sample b next, m, u, bs, ps, qs, cs => cs.head?.elim u fun c =>
      replay (next (Fin.ofNat (b + 1) c)) m { u with randomSamples := u.randomSamples ++ [c] } bs ps qs cs.tail
  | .nextBatch _, 0, u, _, _, _, _ => u
  | .nextBatch next, m + 1, u, bs, ps, qs, cs => (sched u).elim u fun b => b.mode.elim
      (fun _ => bs.head?.elim u fun x => replay (next (up x)) m { u with batches := u.batches ++ [up x] } bs.tail ps qs cs)
      fun i => replay (next (asked pub i)) m { u with batches := u.batches ++ [asked pub i] } bs ps qs cs
  | .ask k what next, m, u, bs, ps, qs, cs => (placed (kept u) k).elim (replay (next none) m { u with asks := u.asks ++ [(k, what, none)] } bs ps qs cs)
      fun _ => ps.head?.elim u fun p => replay (next p.2.2) m { u with asks := u.asks ++ [(k, what, p.2.2)] } bs ps.tail qs cs

def Tracks (F : ServiceView I → ServiceView K) (v : ServiceView I) (a : Adversary K) (m : ℕ) (u : ServiceView K) : Prop :=
  ∀ bs ps qs cs, F ⟨v.commitment, v.published, v.batches ++ bs, v.asks ++ ps, v.trace ++ qs, v.randomSamples ++ cs⟩ =
    replay sched pub a m u bs ps qs cs

def scheduler (F : ServiceView I → ServiceView K) (v : ServiceView I) : Option (Batch (I).Mode) :=
  (sched (F v)).bind fun b => b.mode.getLeft?.map (⟨·, b.members⟩)

variable {sched pub} in
theorem Tracks.now {F v a m u} (t : Tracks sched pub F v a m u) : F v = replay sched pub a m u [] [] [] [] := by
  simpa using t [] [] [] []

theorem same_bind {α β γ : Type} {R : α → β → Prop} (μ : PMF γ) {f g} (k : ∀ x, Coupled R (f x) (g x)) : Coupled R (μ.bind f) (μ.bind g) :=
  (Coupled.refl (R := Eq) fun _ _ => rfl).bind fun _ _ _ _ e => e ▸ k _

theorem steps_coupled (V : World PMF I) (F) (a : Adversary K) : ∀ m m' (u : ServiceView K) s q r, m ≤ m' → a.Bounded q r u.batches.length →
    (∀ a ∈ u.asks, a.1 < u.batches.length) → Shows pub u → ∀ v l, v = ahead pub u → l = kept u → Tracks sched pub F v a m u →
    Coupled (fun u v => u = F v ∧ v = ahead pub u ∧ Shows pub u) ((lifted V).steps sched a m u (pub, l, s))
      (V.steps (scheduler sched F) (adversary sched pub a m u) m' v s) := by
  induction a with
  | stop =>
    intro m m' u s q r le B ok shows v l e _ t
    simp only [adversary, World.steps]
    exact Coupled.pure ⟨by rw [t.now, replay], e, shows⟩
  | query i next ih =>
    rintro m m' u s q r le B ok shows v l rfl rfl t
    simp only [adversary, World.steps, bind_is, PMF.bind_map]
    refine same_bind _ fun x => ih _ m m' { u with trace := u.trace ++ [(i, x.1)] } _ _ _ le (B.2 _) ok shows _ _ rfl rfl fun bs ps qs cs => ?_
    simpa [replay] using t bs ps ((i, x.1) :: qs) cs
  | sample b next ih =>
    rintro m m' u s q r le B ok shows v l rfl rfl t
    simp only [adversary, World.steps, bind_is]
    refine same_bind _ fun x => ih _ m m' { u with randomSamples := u.randomSamples ++ [x.1] } _ _ _ le (B _) ok shows _ _ rfl rfl fun bs ps qs cs => ?_
    simpa [replay] using t bs ps qs (x.1 :: cs)
  | nextBatch next ih =>
    rintro (_ | m) m' u s q r le B ok shows v l rfl rfl t
    · simp only [adversary, World.steps]
      exact Coupled.pure ⟨by rw [t.now, replay], rfl, shows⟩
    have more (x : Shown K) : ∀ a ∈ u.asks, a.1 < (u.batches ++ [x]).length := fun a m => (ok a m).trans_le (by simp)
    have now := t.now
    rw [World.steps]
    rcases e : sched u with _ | ⟨mode | i, members⟩ <;> simp only [adversary, replay, e, Option.elim, Sum.elim_inl, Sum.elim_inr, List.head?] at now ⊢
    · rw [World.steps]
      exact Coupled.pure ⟨now.symm, rfl, shows⟩
    · obtain _ | m' := m'
      · omega
      simp only [World.steps, scheduler, now, e, Option.bind, Sum.getLeft?, Option.map, bind_is, PMF.bind_map]
      refine same_bind _ fun x => ih _ m m' { u with batches := u.batches ++ [up x.1] } _ q r (by omega) (by simpa using B _) (more _)
        (List.forall_mem_append.2 ⟨shows, List.forall_mem_singleton.2 rfl⟩) _ _ (ahead_up pub u ok _).symm (by simp [kept, up]) fun bs ps qs cs => ?_
      simpa [replay, e] using t (x.1 :: bs) ps qs cs
    · simp only [bind_is, PMF.pure_bind]
      refine ih _ m m' { u with batches := u.batches ++ [asked pub i] } _ q r (by omega) (by simpa using B _) (more _)
        (List.forall_mem_append.2 ⟨shows, List.forall_mem_singleton.2 rfl⟩) _ _ (ahead_asked pub u ok _).symm (by simp [kept, asked]) fun bs ps qs cs => ?_
      simpa [replay, e] using t bs ps qs cs
  | ask k what next ih =>
    rintro m m' u s q r le ⟨-, lt, B⟩ ok shows v l rfl rfl t
    have more (x : Option (K).Answer) : ∀ a ∈ u.asks ++ [(k, what, x)], a.1 < u.batches.length :=
      List.forall_mem_append.2 ⟨ok, List.forall_mem_singleton.2 lt⟩
    have view := ahead_bitCheck pub u k
    rw [World.steps]
    cases e : placed (kept u) k <;> simp only [adversary, e, Option.elim] at view ⊢
    · simp only [bind_is, PMF.pure_bind]
      refine ih _ m m' { u with asks := u.asks ++ [(k, what, none)] } _ _ _ le (B _) (more _) shows _ _ (view _).symm rfl fun bs ps qs cs => ?_
      simpa only [replay, e, Option.elim] using t bs ps qs cs
    · rename_i j
      simp only [World.steps, bind_is, PMF.bind_map]
      refine same_bind _ fun x => ih _ m m' { u with asks := u.asks ++ [(k, what, x.1)] } _ _ _ le (B _) (more _) shows _ _ (view _).symm rfl fun bs ps qs cs => ?_
      simpa only [replay, e, Option.elim, List.head?, List.tail, List.append_assoc, List.singleton_append] using t bs ((j, what, x.1) :: ps) qs cs

theorem bounded_mono {J : Interface} (a : Adversary J) : ∀ {q r r' seen}, r ≤ r' → a.Bounded q r seen → a.Bounded q r' seen := by
  induction a with
  | stop => intros; trivial
  | query _ _ ih => exact fun le B => ⟨B.1, fun x => ih x le (B.2 x)⟩
  | sample _ _ ih | nextBatch _ ih => exact fun le B x => ih x le (B x)
  | ask _ _ _ ih => exact fun le B => ⟨B.1.trans_le le, B.2.1, fun x => ih x (Nat.sub_le_sub_right le 1) (B.2.2 x)⟩

theorem bounded (a : Adversary K) : ∀ m (u : ServiceView K) q r seen, a.Bounded q r seen →
    (adversary sched pub a m u).Bounded q r ((kept u).count true) := by
  induction a with
  | stop => intros; trivial
  | query i next ih => exact fun m u q r _ B => ⟨B.1, fun x => ih x m { u with trace := u.trace ++ [(i, x)] } _ _ _ (B.2 x)⟩
  | sample b next ih => exact fun m u q r _ B x => ih x m { u with randomSamples := u.randomSamples ++ [x.1] } _ _ _ (B x)
  | nextBatch next ih =>
    rintro (_ | m) u q r _ B
    · trivial
    have k x := ih x m { u with batches := u.batches ++ [x] } _ _ _ (B x)
    rw [adversary]
    rcases sched u with _ | ⟨mode | i, members⟩
    · trivial
    · intro x; simpa [kept, up] using k (up x)
    · simpa [kept, asked] using k (asked pub i)
  | ask k what next ih =>
    rintro m u q r _ ⟨pos, -, B⟩
    have rest x := ih x m { u with asks := u.asks ++ [(k, what, x)] } _ _ _ (B x)
    rw [adversary, placed]
    split
    · next e =>
      refine ⟨pos, lt_of_lt_of_le ?_ ((List.take_sublist (k + 1) _).count_le true), rest⟩
      rw [List.take_succ, e]; simp
    · exact bounded_mono _ (Nat.sub_le ..) (rest none)

def limitsOf (limits : Limits (I).Mode) : Limits (K).Mode := { limits with admits := Sum.elim limits.admits fun _ r => r = [] }

theorem reduces {limits : Limits (I).Mode} (run : Run K (limitsOf limits)) : ∃ (run' : Run I limits) (F : ServiceView I → ServiceView K),
    run'.batchCount = run.batchCount ∧ ∀ V : World PMF I, Coupled (fun u v => u = F v ∧ ∃ pub, v = ahead pub u ∧ Shows pub u)
      ((lifted V).experiment run.scheduler run.adversary run.batchCount) (V.experiment run'.scheduler run'.adversary run.batchCount) := by
  let F (v : ServiceView I) := replay run.scheduler v.published (run.adversary v.commitment ()) run.batchCount
    { commitment := v.commitment, published := () } v.batches v.asks v.trace v.randomSamples
  refine ⟨⟨scheduler run.scheduler F, fun c p => adversary run.scheduler p (run.adversary c ()) run.batchCount { commitment := c, published := () },
    run.batchCount, fun v b e => ?_, fun c p => bounded _ _ _ _ { commitment := c, published := () } _ _ _ (run.bounded c ()), run.few⟩, F, rfl, fun V => ?_⟩
  · obtain ⟨⟨mode | i, members⟩, m, e⟩ := Option.mem_bind_iff.1 e <;> cases e
    exact run.fits _ _ m
  · simp only [World.experiment, bind_is, PMF.bind_map]
    exact same_bind _ fun x => (steps_coupled run.scheduler x.2.1 V F _ _ _ { commitment := x.1, published := () } _ _ _ le_rfl (run.bounded _ _)
      nofun nofun _ _ rfl rfl fun _ _ _ _ => rfl).mono fun _ _ _ _ k => ⟨k.1, _, k.2⟩

end Proofs.Staggered
