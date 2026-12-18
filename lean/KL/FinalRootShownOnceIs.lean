-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootShownOnceIs.lean: under all keys too, the service with published roots is the ring's. -/
import KL.FinalRootShownOnce
noncomputable section
namespace KL.Final.Ring
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
variable {J : Ring} {x : J.circle.Secrets}
set_option maxHeartbeats 800000 in
/-- **It is the service of KL/FinalRingOnce**, if the draws are the secret ones. Such roots exist by published_isTheService. -/
theorem published_isTheOnceService (twins : ∀ e, J.ties.guard e = false) (rules : Rules x) (P : J.Published) (rows : x.rows = P.rows) (own : ∀ j, let K := (J.maker j).wide.stock (P j).hand
      (P j).hand.2.tables.safe [] = (rules.hand (J.ties.maker j)).tables.safe [] ∧ (P j).draw = withSalts K.draw K.trees K.leaves 32) : rules.onceServiceUnder P = rules.onceService := by
  have made (j) : x.rows (J.ties.rootOf (J.ties.maker j)) = x.rows j := congrArg _ (J.ties.makes j)
  refine congrArg (fun more : J.Tags → _ => (onceOver x fun t => taggedBesides x (rules.proversAt t) (more t)).underRule endRule) (funext fun t => ?_)
  exact congrArg (fun root => strapsOn (R := fun i => J.circle.wheel.Drawn i × Salts) J.ties.memberOf J.ties.rootOf (fun e => (J.ties.tie e).cut) (fun e => ((J.circle.tie e).bound.wide.only ⟨_, rules.hand e⟩).via Prod.fst)
    (fun i => ((rules.proversAt t i).node (J.site i).budget).sides (x.own i)) root) (funext fun j => (congrArg (Star.Stock.from _ _) (own j).2).trans
    ((Proof.blind (t := J.maker j) (twins _) _ ⟨_, rules.hand _⟩).1 (((rules.rows _).trans ((made j).trans (congrFun rows j))).symm) (own j).1 _))
end KL.Final.Ring
