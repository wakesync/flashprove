-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysErased.lean: what hiding asks of a desk carries over if one commitment is made public, and to several desks as one. -/
import KL.KeysErase
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits
theorem Dominated.map {Ω A B : Type} {law : PMF Ω} {kept view} {p : PMF A} (f : A → B) (d : Dominated law kept view p) : Dominated law kept (f ∘ view) (p.map f) := fun seen => by
  rw [PMF.map_apply, eventProbability, PMF.toOuterMeasure_apply]
  calc _ ≤ ∑' ω, ∑' a, if seen = f a then {ω | kept ω ∧ view ω = a}.indicator law ω else 0 := ENNReal.tsum_le_tsum fun ω => Set.indicator_apply_le' (fun m => le_trans (by rw [if_pos (show seen = f (view ω) from m.2.symm), Set.indicator_of_mem (by exact ⟨m.1, rfl⟩)]) (ENNReal.le_tsum (view ω))) fun _ => zero_le
    _ ≤ _ := by
      rw [ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum fun a => ?_
      split
      · exact (PMF.toOuterMeasure_apply ..).symm.trans_le (d a)
      · simp
namespace Desk
variable {X D Z F P V Report : Type} {verdictOf : Report → Option V} {opens abort guess sizes trees leaves asks}
/-- Off g the copies are the same; at g the old one is a function of what is public. -/
theorem Good.fixing {B : Desk Z F V Report} {copies : Z → F → Oracles ℕ} {copies' : X → D → Oracles ℕ} {Runs} (good : B.Good verdictOf copies Runs opens abort guess sizes trees leaves asks)
    {g} {join : P → X → Z} {draw : P → D → F} {data head admits Runs'} (shown : P → TreeShape × Leaves) (own : ∀ π x d, (copies (join π x) (draw π d)).lookup g = some (shown π) ∧ ((copies' x d).lookup g).isSome)
    (same : ∀ π x d, ∀ n ≠ g, (copies (join π x) (draw π d)).lookup n = (copies' x d).lookup n) (runs : ∀ v, Runs' v → Runs v.back) :
    Nonempty ((B.fixing g join draw data head admits).Good verdictOf copies' Runs' opens abort guess sizes trees leaves asks) :=
  have alike π x d : Alike g (copies (join π x) (draw π d)) (copies' x d) := ⟨⟨congrArg Option.isSome (own π x d).1, (own π x d).2⟩, same π x d⟩
  ⟨{ places m := good.places m.1
     online m s τ a _ table := (good.online m.1 s τ (data m.2 a).1 (data m.2 a).2 fun name place => if name = g then
       if place ∈ good.places m.1 s τ name then if place < (shown m.2).1.leaves then ((shown m.2).2 place).2 else [] else [] else table name place).map (Prod.map id (Prod.map (List.map (eraseMove g)) id))
     few m := good.few _
     hides v τ r := by
      obtain ⟨a, b, c⟩ := good.hides _ τ (runs v r)
      have u := alike v.batch.mode.2 v.x v.d
      have play t := erase_play τ u (v.back.attempt t false).2 [] [] 0 (good.small v.back t).1.2.1 nofun
      have e t : v.play copies' t τ = ⟨(v.back.play copies t τ).moves.map (eraseMove g), (v.back.play copies t τ).result, (v.back.play copies t τ).sent⟩ := (play t).1
      have view : (v.view copies' · τ) = Prod.map id (Prod.map (List.map (eraseMove g)) id) ∘ (v.back.view copies · τ) := funext fun t => by simp only [Before.view, e]; rfl
      simp only [e]; rw [view]
      refine ⟨?_, ⟨b.new, b.apart, fun i guess => le_trans (event_mono _ fun t _ m => ?_) (b.shut i (guess ∘ Prod.map id (Prod.map (List.map (eraseMove g)) id)))⟩, c⟩; swap
      · exact ⟨m.1, fun ⟨o, a, n⟩ => m.2.1 ⟨o, a, (erase_opened ((play t).2 o (List.mem_of_getElem? a)) _).symm ▸ n⟩, m.2.2⟩
      refine (congrArg (fun w => Dominated _ _ _ ((good.online _ _ τ _ _ w).map _)) (funext₂ fun name place => ?_)).mpr (Dominated.map _ a)
      by_cases n : name = g
      · rw [if_pos n, n]; erw [(own ..).1]; rfl
      · rw [if_neg n, ← u.2 name n]; rfl
     drops v r := le_of_eq_of_le (tsum_congr fun t => congrArg _ (erase_dropped _)) (good.drops _ (runs v r))
     quiet m := good.quiet _
     plain m := good.plain _
     small v t := ⟨erase_small (alike ..) (good.small v.back t).1, (good.small v.back t).2⟩
     sends m := (good.sends m.1).imp fun _ => .imp_right fun y _ _ _ _ _ _ _ => (erase_sends ..).2 (y _ _ _ _ _ _ _)
     turn m x d t l s a b second := have k := good.turn m.1 (join m.2 x) (draw m.2 d) t l s (data m.2 a).1 (data m.2 a).2 second
       ⟨(erase_aside _).2 k.1, fun u trees file => erase_few _ _ _ _ _ _ _ (k.2 u trees file)⟩
     quick := good.quick }⟩
def Before.one {ι : Type} {B : ι → Desk X D V Report} (v : (Desk.all B).Before) : (B v.batch.mode.1).Before := ⟨v.x, v.d, v.string, v.a, v.b, ⟨v.batch.mode.2, v.batch.members⟩⟩
theorem Good.all {ι : Type} {B : ι → Desk X D V Report} {copies : X → D → Oracles ℕ} {Runs : ∀ i, (B i).Before → Prop} (good : ∀ i, Nonempty ((B i).Good verdictOf copies (Runs i) opens abort guess sizes trees leaves asks))
    (quick : asks + 1 ≤ sizes.batch) {Runs' : (Desk.all B).Before → Prop} (runs : ∀ v, Runs' v → Runs _ v.one) : Nonempty ((Desk.all B).Good verdictOf copies Runs' opens abort guess sizes trees leaves asks) :=
  let G i := (good i).some
  ⟨⟨fun m => (G m.1).places m.2, fun m => (G m.1).online m.2, fun m => (G m.1).few m.2, fun v τ r => (G _).hides v.one τ (runs v r), fun v r => (G _).drops v.one (runs v r), fun m => (G m.1).quiet m.2,
    fun m => (G m.1).plain m.2, fun v => (G _).small v.one, fun m => (G m.1).sends m.2, fun m => (G m.1).turn m.2, quick⟩⟩
end Desk
end FlashProve.Compiler.Keys
