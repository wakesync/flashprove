-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.BatchSound
import Proofs.Family.ClosedRunning
import Proofs.Family.Coupled
import Proofs.Family.OneBack

/-! The notion for one request is the case of batches of one disclosed request, without renewals. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Family.Coupled
open Statements Proofs.Core.At Proofs.Serves
variable {Keys K K' X X' Pf Pf' : Type}

theorem numbered {α} (a : RandomizedAlgorithm α) : {x | ∃ h, x ∈ (a.run h).support}.Countable := by
  induction a with
  | done x => exact (Set.countable_singleton x).mono fun _ ⟨_, m⟩ => (PMF.mem_support_pure_iff ..).1 m
  | query q _ ih => exact (Set.countable_iUnion ih).mono fun _ ⟨h, m⟩ => Set.mem_iUnion.2 ⟨h q, by exact ⟨h, m⟩⟩
  | sample _ _ ih => exact (Set.countable_iUnion ih).mono fun _ ⟨h, m⟩ => let ⟨i, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; Set.mem_iUnion.2 ⟨i, by exact ⟨h, m⟩⟩

def rest (v : InstanceView K X Pf) : InstanceView K X Pf := { v with randomDraws := v.randomDraws.tail }
theorem steps_rest {W S : Type} {draw answer} {prove : S → X → W → PMF (Pf × S)} {E : InstanceView K X Pf → Option (X × W)} (d) (V : InstanceVerifier X Pf) : ∀ k (v : InstanceView K X Pf) t,
    (V.steps draw answer prove (E <| rest ·) k { v with randomDraws := d :: v.randomDraws } t).map rest = V.steps draw answer prove E k v t := by
  induction V with
  | stop => intro k v t; simp only [InstanceVerifier.steps]; exact PMF.pure_map ..
  | query q next ih => intro k v t; simp only [InstanceVerifier.steps, bind, PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 k { v with trace := v.trace ++ [(q, r.1)] } r.2)
  | sample n next ih => intro k v t; simp only [InstanceVerifier.steps, bind, PMF.map_bind]; exact congrArg _ (funext fun r => ih r k { v with randomDraws := v.randomDraws ++ [r.1] } t)
  | requestProof next ih =>
    rintro (_ | k) v t <;> simp only [InstanceVerifier.steps]; · exact PMF.pure_map ..
    rw [show rest { v with randomDraws := d :: v.randomDraws } = v from rfl]
    rcases E v with _ | ⟨x, u⟩; · exact PMF.pure_map ..
    simp only [bind, PMF.map_bind]; exact congrArg _ (funext fun r => ih x r.1 k { v with proofs := v.proofs ++ [(x, r.1)] } r.2)

variable {Z : StatefulProver Keys K X Pf} {n k}
/-- The verifier first draws under a bound, which is a tag. -/
def tagged (i : ℕ) (s : Z.Session n k) : Z.Session n k :=
  { s with verifier c := .sample i fun _ => s.verifier c, bounded c _ := s.bounded c, environment v := s.environment (rest v), fair v := s.fair (rest v) }
def tag : InstanceVerifier X Pf → ℕ | .sample i _ => i | _ => 0
theorem untagged (i) (s : Z.Session n k) (keys h S) : (((tagged i s).real keys).run h).map rest = (s.real keys).run h ∧ ((ideal S (tagged i s) keys).run h).map rest = (ideal S s keys).run h := by
  simp only [Extra.Lift.run_real, run_ideal, PMF.map_bind, tagged, InstanceVerifier.steps, bind]
  constructor <;> refine bind_on fun y _ => (bind_on fun d _ => ?_).trans (PMF.bind_const ..) <;> exact steps_rest d.1 _ _ { key := y.1 } _

/-- Zero knowledge passes on in the game itself. -/
theorem Follows.conceals {κ f g N} {Z' : StatefulProver Keys K' X' Pf'} (F : Follows κ f g Z Z' N) {S ζ} {index : DeterministicAlgorithm (Option Keys)} (fine : ∀ h keys, index.evaluate h = some keys → F.Fine keys)
    (z : Z.Hides index S N ζ) : Z'.Hides index (simulator κ f g S) N ζ := hides_eq.2 fun n n' k a => by
  choose code apart using fun keys => Set.countable_iff_exists_injOn.1 (numbered (a keys).1)
  let back (y : Keys × Z.Session n' (min k N) × InstanceView K X Pf) := if e : ∃ s, (∃ h, s ∈ ((a y.1).1.run h).support) ∧ code y.1 s = tag (y.2.1.verifier y.2.2.key) then some (y.1, e.choose, lift κ F.e g (rest y.2.2)) else none
  have one keys s h (m : s ∈ ((a keys).1.run h).support) v : back (keys, tagged (code keys s) (F.below s), v) = some (keys, s, lift κ F.e g (rest v)) :=
    have e : ∃ t, (∃ h, t ∈ ((a keys).1.run h).support) ∧ code keys t = code keys s := ⟨s, ⟨h, m⟩, rfl⟩; (dif_pos e).trans (congrArg (fun t => some (keys, t, _)) (apart keys e.choose_spec.1 ⟨h, m⟩ e.choose_spec.2))
  refine le_trans (le_of_eq ?_) ((distance_map (·.bind back) _ _).trans (hides_eq.1 z n n' k fun keys => mapped (fun s => tagged (code keys s) (F.below s)) (a keys)))
  refine congrArg₂ statisticalDistance (prob_congr fun h => ?_) (prob_congr fun h => ?_) <;> erw [map_bind, run_after, run_after] <;> rcases e : index.evaluate h with _ | keys <;> (try rfl) <;>
    simp only [Option.elim_some, mapped, RandomizedAlgorithm.run_map, PMF.bind_map, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.map_bind, PMF.pure_map, Function.comp_def, Option.bind_some] <;>
    refine bind_on fun s m => ?_ <;> simp only [one keys s h m]
  · rw [F.real_eq s (min_le_right ..) keys h (fine _ _ e), ← (untagged (code keys s) _ keys h S).1, PMF.bind_map, PMF.bind_map]; rfl
  · rw [F.ideal_eq s (min_le_right ..) keys h S, ← (untagged (code keys s) _ keys h S).2, PMF.bind_map, PMF.bind_map]; rfl
end Proofs.Family.Coupled

namespace Statements.BatchArgument
open Proofs.Family Proofs.Family.Coupled Proofs.Serves
variable {R} {A : BatchArgument R}

theorem Extractor.Sound.single {X : A.Extractor} {ε} (z : X.Sound ε) : X.single.Sound ε := by
  refine rarely_raw (fun x : (A.CommitProof × A.CommitProof) × A.KeyName × R.Request × A.Proof × A.Part => (x.1, none, x.2)) (X.rarely_iff.1 z) fun k C C' ⟨⟨π, π'⟩, p, r, x⟩ h Q yes no => ⟨?_, no⟩
  simp only [Option.getD_none, Option.elim_none, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_true] at yes ⊢
  exact yes

namespace Provider
variable (Y : A.Provider)
def single : A.single.Provider := { Y with prove key t r := (fun x => ((x.1.1, x.1.2 0), x.2)) <$> Y.prove key t [some r] }
theorem QueryBound.single {Y : A.Provider} {n} (z : Y.QueryBound n) : Y.single.QueryBound n := ⟨z.1, z.2.1, fun _ _ _ => bound_map _ _ (z.2.2.2 ..)⟩

variable [Nonempty (A.KeyName × R.Request)] [Nonempty (A.Proof × A.Part)]
def lone (x : A.KeyName × R.Request) : Option (A.KeyName × List (ℕ × R.Request)) := some (x.1, [(0, x.2)])
def first (_ : A.Published) (_ : Option (A.KeyName × List (ℕ × R.Request))) : A.Published ⊕ A.Proof × List A.Part → A.Proof × A.Part
  | .inr (π, [part]) => (π, part) | _ => Classical.arbitrary _
abbrev narrow (N : ℕ) := let Z := Y.stateful ⟨0, N⟩; { Z with Admits s l x u := Z.Admits s l x u ∧ ∃ y, x = lone y }
def follows (N) : Follows id lone first (Y.narrow N) Y.single.stateful N where
  T := Y.State
  a := id
  b := id
  e | some (key, [(_, r)]) => (key, r) | _ => Classical.arbitrary _
  secrets := id
  witness x _ := [some x.2]
  Inv _ _ _ := True
  Fine _ := True
  start := fun keys ⟨⟨_, _⟩, _⟩ h => ⟨_, (PMF.map_id _).symm, Eq.symm (PMF.map_id _), fun _ _ => trivial⟩
  step := by
    rintro ⟨⟨w, g⟩, _⟩ l ⟨key, r⟩ _ lt ⟨a, b⟩
    refine ⟨⟨⟨(List.rtakeWhile_suffix ..).length_le.trans_lt lt, ?_⟩, _, rfl⟩, rfl, fun keys _ h c t _ => ⟨_, (PMF.map_id _).symm, ?_, fun _ _ => trivial⟩⟩
    · rintro _ _ ⟨⟩
      exact ⟨a, fun _ m => by cases List.mem_singleton.1 m; exact b, fun _ _ m => by cases List.mem_singleton.1 m; rfl⟩
    refine (RandomizedAlgorithm.run_map ..).trans (.symm ((congrArg _ (RandomizedAlgorithm.run_bind ..)).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..)))))

variable {Y}
theorem hides_single {index S N ζ} (z : (Y.stateful ⟨0, N⟩).Hides index S N ζ) : Y.single.stateful.Hides index (simulator id lone first S) N ζ :=
  (Y.follows N).conceals (fun _ _ _ => trivial) (hides_fewer (fun _ _ _ _ => And.left) z)

theorem complete_single (z : ∀ k, Y.Complete ⟨0, k⟩) : Y.single.Complete := fun h keys mk => by
  refine ⟨(z 0 h keys mk).1, fun n k session view m key r π mem => ?_⟩
  obtain ⟨v, mv, rfl⟩ := (Y.follows k).support session le_rfl trivial m
  obtain ⟨⟨x, a⟩, mem, e⟩ := List.mem_map.1 mem
  obtain ⟨l, l', split⟩ := List.append_of_mem mem
  have pre : l ++ [(x, a)] <+: v.proofs := ⟨l', by simp [split]⟩
  obtain ⟨none, y, rfl⟩ := trace _ (Inv := fun _ l _ => l.filterMap (·.2.getLeft?) = []) (Good := fun _ l x _ => l.filterMap (·.2.getLeft?) = [] ∧ ∃ y, x = lone y) (fun _ _ => rfl) (by
    rintro c l _ u t ⟨-, y, rfl⟩ i r m
    obtain ⟨_, -, m⟩ := mem_bind.1 m
    obtain rfl := mem_pure.1 m
    exact ⟨⟨i, y, rfl⟩, by simp [i]⟩) v mv l x a pre
  have := (z k h keys mk).2 n k (wider (fun _ _ _ _ => And.left) ((Y.follows k).below session)) v mv l _ a pre
  erw [none] at this
  obtain _ | ⟨π', parts⟩ := a; · exact this.elim
  obtain _ | ⟨yes, _ | _⟩ := this
  cases e; exact yes
end Provider
end Statements.BatchArgument
