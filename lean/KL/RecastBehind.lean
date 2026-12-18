-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RecastBehind.lean: files written anew under a value that a first step has made and that needn't be shown. -/
import KL.RecastAfter
import KL.RecastChosen
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference.Recast
open FlashProve FlashProve.Compiler Ride
variable {I : Interface} {M P P' F X A B : Type} (R : X → Recast I M P F) (back : I.Mode → M) (part : F → I.Part → I.Part) (same : ∀ x, (R x).back = back) (kept : X → P → P')
/-- The programs that the first step's value names. Of this value the start shows what is kept. -/
def behind : Recast (I.also X) M P' F where
  Known := Σ x, (R x).Known
  start c p := do pure ⟨p.2, ← (R p.2).start c p.1⟩
  shows p k := kept k.1 ((R k.1).shows p.1 k.2)
  mode k := (R k.1).mode k.2
  back := back
  back_mode k m := same k.1 ▸ (R k.1).back_mode k.2 m
  file k := (R k.1).file k.2
  part := part
variable {R back part same kept} {a b : ℕ}
theorem Asks.behind (few : ∀ x, (R x).Asks a b) : (behind R back part same kept).Asks a b := ⟨fun _ _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ ((few _).1 ..), fun _ _ _ => (few _).2 ..⟩
theorem view_behind (parts : ∀ x, (R x).part = part) (h) (u : ServiceView (I.also X)) : (behind R back part same kept).view h u =
    let v := (R u.published.2).view h u.without; { v with published := kept u.published.2 v.published } := by
  have e : ((behind R back part same kept).start u.commitment u.published).evaluate h = ⟨u.published.2, ((R u.published.2).start u.commitment u.published.1).evaluate h⟩ := evaluate_bind ..
  simp only [view, e, ServiceView.without, parts]
  have s (k : (R u.published.2).Known) : (behind R back part same kept).shown h ⟨_, k⟩ = (R u.published.2).shown h k := funext fun y => by simp only [shown, behind, same]
  simp only [s]; rfl
variable {first : RandomizedOracleAlgorithm X} {s : X → Service I} {limits : Limits I.Mode} {admits : M → List ClientRequest → Prop} (keeps : ∀ x k m l, admits m l → limits.admits ((R x).mode k m) l)
include keeps
/-- **What holds at each value is seen through the new files**, at a value that the first step gives. -/
theorem holdsBehind (parts : ∀ x, (R x).part = part) {Q : X → Hash → ServiceView I → Prop} {G : X → Hash → I.Mode → Prop} (named : ∀ x h c p m, G x h ((R x).mode (((R x).start c p).evaluate h) m)) (k : ∀ x, HoldsInEveryRun (s x) limits (Q x)) :
    HoldsInEveryRun ((Service.after first s).recast (behind R back part same kept)) { limits with admits } fun h v => ∃ x ∈ (first.run h).support, ∃ u, (Q x h u ∧ ∀ y ∈ u.batches, G x h y.1) ∧
      v = let w := (R x).view h u; { w with published := kept x w.published } := fun run h v seen => by
  obtain ⟨u, ⟨⟨a, b⟩, c⟩, rfl⟩ := holdsAt (I := I.also X) (R := behind R back part same kept) (limits := limits) (admits := admits) (fun k => keeps k.1 k.2) (Sealed.holds k) run h v seen
  refine ⟨_, a, _, ⟨b, fun y m => ?_⟩, view_behind parts ..⟩
  obtain ⟨n, e⟩ := c y m
  rw [e, show ((behind R back part same kept).start u.commitment u.published).evaluate h = ⟨u.published.2, ((R u.published.2).start u.commitment u.published.1).evaluate h⟩ from evaluate_bind ..]
  exact named ..
/-- **Zero knowledge carries over.** -/
theorem hidesBehind [Inhabited I.Package] {sim : ServiceSimulator (I.also X) A B} {leak : Batch I.Mode → PMF (A × B)} {told error} (blind : ∀ x k (y : Batch M), leak ⟨(R x).mode k y.mode, y.members⟩ = told y) (few : ∀ x, (R x).Asks a b)
    (zk : ZeroKnowledgeBy sim (Service.after first s) leak { limits with queries := limits.queries + limits.batches * b + a } error) :
    ZeroKnowledgeBy ((behind R back part same kept).simulator sim) ((Service.after first s).recast (behind R back part same kept)) told { limits with admits } error :=
  hides (I := I.also X) (R := behind R back part same kept) (limits := limits) (admits := admits) (fun k => keeps k.1 k.2) (fun k => blind k.1 k.2) (Asks.behind few) zk
end VerifiableInference.Recast
namespace VerifiableInference
theorem Service.AsksAtMost.after {I : Interface} {X : Type} {first : RandomizedOracleAlgorithm X} {s : X → Service I} {n a b} (few : first.QueryBound n) (k : ∀ x, (s x).AsksAtMost a b 0) : (Service.after first s).AsksAtMost (n + a) b 0 := by
  have go {α β : Type} {c : RandomizedOracleAlgorithm α} {f : α → RandomizedOracleAlgorithm β} {P Q} (u : c.Always P) (v : ∀ z, P z → (f z).Always Q) : (c.bind f).Always Q := by
    induction c with
    | done => exact v _ u
    | query _ _ ih | sample _ _ ih => exact fun d => ih d (u d)
  have all {α : Type} (c : RandomizedOracleAlgorithm α) : c.Always fun _ => True := by induction c <;> trivial
  choose Q u v w using k
  exact ⟨fun σ => Q σ.1 σ.2, ManyProofsKit.qb_bind few fun x => qb_done (u x) _, go (all _) fun x _ => go (v x) fun _ z => z, fun σ z =>
    ⟨fun _ _ => ⟨qb_done ((w _ _ z).1 ..).1 _, go ((w _ _ z).1 ..).2 fun _ z => z⟩, fun _ _ => ⟨qb_done ((w _ _ z).2 ..).1 _, go ((w _ _ z).2 ..).2 fun _ z => z⟩⟩⟩
theorem HoldsInEveryRun.both {I : Interface} {s : Service I} {limits P Q} (a : HoldsInEveryRun s limits P) (b : HoldsInEveryRun s limits Q) : HoldsInEveryRun s limits fun h v => P h v ∧ Q h v :=
  fun run h v m => ⟨a run h v m, b run h v m⟩
end VerifiableInference
