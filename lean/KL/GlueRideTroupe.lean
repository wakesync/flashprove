-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueRideTroupe.lean: KL/RideTroupe and StarTroupe for tables that are part of the secrets. -/
import KL.GlueRide
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Troupe.Band
open FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open _root_.KL.Guarded (sides)
variable {p : ℕ} [Big p] {I ι X : Type} {C : Troupe p I} (B : C.Band X) (L : PairLinks) (first : C.Mode) (trees : ℕ) (budget : LinkBudget)
theorem _root_.KL.Troupe.saltsBeside {blank V} (within : (C.clad first blank V).Within trees (2 ^ 35)) {Y : Type} (φ : C.S.Both C.H → Y) (x s coins i replace) (kind : Held.Resalts replace) :
    let honest := C.dressed first blank V trees; let later := C.later' L first blank V trees
    FreshIn (lawOf honest.sample) (fun r => ((honest.held first x s coins r).map Held.trim, ((honest.strategy · x r), φ r.1), (later.strategy · x r),
      fun number fresh coins => ((honest.afterLink later number fresh).held first x s coins r).map fun held => (held.trim.copy, held.attempts))) 32 fun salt both => (both.1.modify i (replace salt), both.2) :=
  freshIn_withSalts fun drawn => writes_beside kind ((((C.dressed first blank V trees).strategy · x (drawn, default)), φ drawn), ((C.later' L first blank V trees).strategy · x (drawn, default)), fun number fresh coins =>
      (((C.dressed first blank V trees).afterLink (C.later' L first blank V trees) number fresh).held first x s coins (drawn, default)).map fun held : Held ℕ => (held.trim.copy, held.attempts))
      (writes_list within.two kind (length_held ..) (within.offline x s coins drawn) i) fun t => Prod.ext (congrArg (List.map Held.trim) (held_ofUnsalted _ trees _ first x s coins drawn t)) (Prod.ext rfl (Prod.ext rfl
        (funext fun n => funext fun fresh => funext (C.free_of_salts L first blank V trees n x s drawn t default fresh))))
variable {B L budget} {K} {D : ι → Ridden p X (C.S.Both C.H)} {w b n : ℕ} {g ε ε' : ℝ≥0∞} {admits : C.Mode → List ClientRequest → Prop}
  (k : B.Steady w b n g ε) {U : ∀ i, (D i).B.Secrets → Prop} {certs : ι → _} {tails : ι → _} {moves asks wide serves start e : ℕ} {f : C.Secrets → X}
  (fits : ∀ i, (D i).Fits (fun y => Spun.Shares C.S C.H (B.W y) (D i).front (B.secret y)) (U i) (certs i) (tails i) ε' moves asks) (beside : Spun.Beside C.S C.H (fun i => (D i).pull f) wide g)
  (far : ∀ i (m : C.Mode), Unrelated ((D i).B.describe (D i).mode) ((C.room m.1).describe m.2)) (room : w + n + 2 ≤ trees) (one : C.S.Mode)
  (few : ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ e) (most : start + e ≤ asks)
include k in
theorem Steady.ready (i x s r) (J : Held ℕ × Tosses) (q : Ride.Ready (B.dressed first trees) (fun i => (D i).rider) (C.S.indexScheme.dress C.S.guardLayout).salted rfl i x s r J) :
    Spun.Shares C.S C.H (B.W x) (D i).front (B.secret x) s r.1 (Iop.Proof.bareWord (J.1.copy 1)) ((J.1.offline J.2).data 1).1 ∧ J.1.copies = 1 :=
  let ⟨coins, a, b, c, d⟩ := q
  Troupe.Steady.ready (C := B.member x) (D := fun i => (D i).pull fun _ => x) (V := fun _ => True) first (B.secret x) trees (k x) i (B.secret x) s r J ⟨coins, ⟨.inl trivial, a.2⟩, b, c, d⟩
variable (k' : (B.atLink L K).Steady w b n g ε) (links : L.passes C.S.toPair C.H) (met : B.Met admits) (le : C.S.toPair.sizes.start ≤ start ∧ (Spun.atLink C.S).toPair.sizes.start ≤ start) (more : C.H.opens ≤ wide ∧ wide * serves ≤ C.H.opens * C.H.serves)
include k room one few most k' links met le more
set_option maxHeartbeats 1000000 in
include fits beside far in
theorem Steady.givenLinks (count) : ∃ G : Ride.Given (B.dressed first trees) (fun i => (D i).rider) (C.S.indexScheme.dress C.S.guardLayout).salted rfl B.tells admits ⟨wide, serves, C.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ ε' moves asks,
    Nonempty (GivenLinks (B.later L first trees) G count L.opens) := by
  obtain ⟨⟨h, u⟩, form⟩ := k.laidHides first trees met room le.1
  obtain ⟨⟨h', u'⟩, -⟩ := Steady.laidHides (B := B.atLink L K) first trees (admits := admits) k' met room le.2
  obtain ⟨q⟩ := k.hidesLinks first trees k' links rfl h h' (u'.trans u.symm).le count
  have yes : C.S.passes := (k B.blank).one.base.1.passes; have yes' : (Spun.atLink C.S).passes := (k' B.blank).one.base.1.passes
  have each i : (C.room i).passes := ((k B.blank).one.each i).passes
  have within := k.cladWithin first room
  have made mode x r : Few ((C.firstAt mode).release ((B.dressed first trees).committers mode x r)) _ _ := Spun.few_start (H := C.H) (W := B.W x) one trees yes one (B.secret x) r
  have anew mode x r n f : Few (((B.later' L first trees).after mode).release (((B.dressed first trees).afterLink (B.later' L first trees) n f).committers mode x r)) _ _ :=
    Spun.few_renewed (H := C.H) (W := B.W x) (L := L) one trees yes yes' one (B.secret x) r n f
  have ease : HidingBounds.Eases ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩ ⟨wide, serves, C.H.spare, ε, g⟩ := ⟨more.1, more.2, le_rfl, le_rfl, le_rfl⟩
  have batch (m : C.Mode) x := few_batch (C := B.member x) (blank := B.secret x) (V := fun _ => True) first trees each m (B.secret x)
  have other (m : C.Mode) d : ¬ ∃ i j, (D i).rider.Opens j (chainInput zeros "batch" ((C.room m.1).describe m.2 ++ d)) := fun ⟨i, j, o⟩ => by
    obtain ⟨d', a⟩ : ∃ d' : Bytes, match (generalizing := false) j with
      | 0 => d'.length = 32 ∧ chainInput zeros "batch" ((C.room m.1).describe m.2 ++ d) = chainInput zeros (bif (D i).front then "sample" else "sample2") (d' ++ (D i).A.frame)
      | 1 => chainInput zeros "batch" ((C.room m.1).describe m.2 ++ d) = chainInput zeros (bif (D i).front then "weights" else "safeguard") ((D i).A.bound ++ (D i).A.frame ++ d')
      | 2 => chainInput zeros "batch" ((C.room m.1).describe m.2 ++ d) = chainInput zeros "batch" ((D i).B.describe (D i).mode ++ d') := match j, o with | 0, o | 1, o | 2, o => o
    revert a; match j with
    | 2 => exact fun a => (far i m).ne _ _ (clash a).2.symm
    | 0 | 1 => cases (D i).front <;> intro a <;> first | exact absurd (clash a).1 (by simp) | exact absurd (clash a.2).1 (by simp)
  rw [later_eq]
  refine ⟨{
    hides := h.eased ease
    form := form
    one := ⟨rfl, rfl, C.S.index.length_pieces.trans_le (by have := few first.1; omega)⟩
    shape i := Ridden.form (fits i) _ (Eq.trans (by cases (D i).front <;> rfl) (beside.back.1 i).2.2)
    rides i := Ridden.hides (fits i) _ (k.ready first trees i) (beside.back.1 i).1 (beside.back.1 i).2.1
    salts x s coins i replace kind := freshIn_withSalts fun drawn => writes_beside kind (((B.dressed first trees).strategy · x (drawn, default)), fun i => (D i).rider.attempts x (drawn, default))
      (writes_list within.two kind (length_held ..) (within.offline x s coins drawn) i) fun t => Prod.ext (congrArg (List.map Held.trim) (held_ofUnsalted _ trees _ first x s coins drawn t)) rfl
    apart := beside.back.2.1
    unlike m := ⟨⟨nofun, nofun, rfl, beside.back.2.2.1 true⟩, by rintro _ ⟨⟩; exact ⟨nofun, nofun, rfl, beside.back.2.2.1 false⟩, other m⟩
    even m x r := ⟨fun _ _ _ _ => ((C.S.model.once_follows _ _ (sides yes).1 ..).even (cards := fun _ => 0)).salted _,
      by rintro _ ⟨⟩ s _ _ _; exact (((C.S.at s).safe.once_follows _ _ (sides yes).2 ..).even (cards := fun _ => 0)).salted _, fun _ _ s _ _ _ => ((((B.member x).crew s (B.secret x)).at m.1).both_follows _ _ (each m.1) ..).even.salted _⟩
    turn x r := ⟨Counted.mono (made first x r) (fun _ _ => trivial) (by omega), fun m t texts names => few_le (Spun.few_proving (made m x r) (of_decide_eq_true (each m.1)).2.1 rfl rfl (Spun.few_string C.S yes) (batch m x r t _ _))
      (show _ + 37 * (C.room m.1).slots + (2 + effort ((C.room m.1).online false) + effort ((C.room m.1).online true)) + C.S.index.counts.sum + _ ≤ _ by have := few m.1; omega)⟩ }, ⟨⟨q.eased ease,
    k.formLinks first trees k' room le.2 _, fun x s coins i replace kind => ?_,
    withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _, fun m => ?_, fun m x r n f => ⟨fun s _ _ _ => ?_, fun _ _ s _ _ _ => ((((B.member x).crew s (B.secret x)).at m.1).both_follows _ _ (each m.1) ..).even.salted _⟩, fun x r n f => ⟨?_, fun m t texts names => ?_⟩⟩⟩⟩
  · have := saltsBeside (C := B.member x) L first trees ((k x).cladWithin first (B.secret x) (Valid := fun _ => True) room) (fun r i => (D i).rider.attempts x (r, default)) (B.secret x) s coins i replace kind
    exact this
  · exact ⟨⟨nofun, nofun, rfl, fun d => ⟨fun ⟨i, j, o⟩ => (D i).unlinked (label := "link") (by simp) j _ o, (beside.back.2.2.1 true d).2⟩⟩,
      by rintro _ ⟨⟩; exact ⟨nofun, nofun, rfl, fun d => ⟨fun ⟨i, j, o⟩ => (D i).unlinked (label := "link2") (by simp) j _ o, (beside.back.2.2.1 false d).2⟩⟩⟩
  · exact ⟨(((Spun.atLink C.S).model.once_follows _ _ (sides yes').1 ..).even (cards := fun _ => 0)).salted _, ((((Spun.atLink C.S).at s).safe.once_follows _ _ (sides yes').2 ..).even (cards := fun _ => 0)).salted _⟩
  · exact Counted.step (anew first x r n f) (fun _ _ => done trivial) (by omega)
  · exact few_le (Spun.few_proving (anew m x r n f) (of_decide_eq_true (each m.1)).2.1 rfl rfl (Spun.few_string C.S yes) (batch m x (C.S.renewBoth C.H r.1 f.1, r.2) t _ _))
      (show _ + 37 * (C.room m.1).slots + (2 + effort ((C.room m.1).online false) + effort ((C.room m.1).online true)) + C.S.index.counts.sum + _ ≤ _ by have := few m.1; omega)
end KL.Troupe.Band
