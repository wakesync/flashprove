-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideTroupe.lean: several programs on one pair of commitments, with links, a bond and a twin. -/
import KL.RideLinkKit
import KL.IndexTwoAsks
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Troupe
open FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open _root_.KL.Guarded (sides)
variable {p : ℕ} [Big p] {I ι : Type} {C : Troupe p I} {L K} (first : C.Mode) (blank : C.Secrets) {V} (trees : ℕ) {D : ι → Ridden p C.Secrets (C.S.Both C.H)} {w b n : ℕ} {g ε ε' : ℝ≥0∞} {admits : C.Mode → List ClientRequest → Prop}
  (k : C.Steady w b n g ε) {U : ∀ i, (D i).B.Secrets → Prop} {certs : ι → _} {tails : ι → _} {moves asks wide serves start e : ℕ}
  (fits : ∀ i, (D i).Fits (Spun.Shares C.S C.H C.W (D i).front) (U i) (certs i) (tails i) ε' moves asks) (beside : Spun.Beside C.S C.H D wide g)
  (far : ∀ i (m : C.Mode), Unrelated ((D i).B.describe (D i).mode) ((C.room m.1).describe m.2)) (room : w + n + 2 ≤ trees) (one : C.S.Mode)
  (few : ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ e) (most : start + e ≤ asks)
include k in
theorem Steady.ready (i x s r) (J : Held ℕ × Tosses) (q : Ride.Ready (C.dressed first blank V trees) (fun i => (D i).rider) (C.S.indexScheme.dress C.S.guardLayout).salted rfl i x s r J) :
    Spun.Shares C.S C.H C.W (D i).front x s r.1 (Iop.Proof.bareWord (J.1.copy 1)) ((J.1.offline J.2).data 1).1 ∧ J.1.copies = 1 := by
  obtain ⟨coins, -, -, -, rfl⟩ := q; have c := k.1 s x; have yes := sides c.base.1.passes
  obtain ⟨_, _, a, ⟨⟨⟩, -⟩ | ⟨_, _, b, ⟨⟩, ⟨⟩⟩⟩ := Iop.Proof.held_dress (draws := C.even first blank V) (k.setApart first blank) first x s coins r.1
  simp only [Spun.Shares, Rider.shared, show (D i).rider.front = (D i).front from rfl]
  cases (D i).front <;> refine ⟨⟨rfl, ?_⟩, rfl⟩
  · exact Eq.mpr (congrArg (fun o : Offline ℕ => C.S.model.CpIndex _ _ o.index) ((Held.offline_salted _ r.2 _).trans (Iop.Proof.Dressed.offline (Name := ℕ) a _)))
      (System.once_index yes.1 c.sides.1 ⟨c.base.1.settled.1.1, nofun⟩ c.once.1 ..).2
  · exact Eq.mpr (congrArg (fun o : Offline ℕ => (C.S.at s).safe.CpIndex _ _ o.index) ((Held.offline_salted _ (upper r.2) _).trans (Iop.Proof.Dressed.offline (Name := ℕ) b _)))
      (System.once_index (S := (C.S.at s).safe) yes.2 c.sides.2 c.base.1.settled.2 c.once.2 ..).2
def Steady.given (h : (C.dressed first blank V trees).Hides C.tells admits ⟨wide, serves, C.H.spare, ε, g⟩) (form : (C.dressed first blank V trees).Form admits ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩) (le : C.S.toPair.sizes.start ≤ start) :
    Ride.Given (C.dressed first blank V trees) (fun i => (D i).rider) (C.S.indexScheme.dress C.S.guardLayout).salted rfl C.tells admits ⟨wide, serves, C.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ ε' moves asks :=
  have yes : C.S.passes := k.one.base.1.passes
  have each i : (C.room i).passes := (k.one.each i).passes
  have made mode x r : Few ((C.firstAt mode).release ((C.dressed first blank V trees).committers mode x r)) _ _ := Spun.few_start (H := C.H) (W := C.W) one trees yes one x r
  have within := k.cladWithin first blank (Valid := V) room
  { hides := h
    form := form
    one := ⟨rfl, rfl, C.S.index.length_pieces.trans_le (by have := few first.1; omega)⟩
    shape i := Ridden.form (fits i) _ (Eq.trans (by cases (D i).front <;> rfl) (beside.sizes i).2.2)
    rides i := Ridden.hides (fits i) _ (k.ready first blank trees i) (beside.sizes i).1 (beside.sizes i).2.1
    salts x s coins i replace kind := freshIn_withSalts fun drawn => writes_beside kind (((C.dressed first blank V trees).strategy · x (drawn, default)), fun i => (D i).rider.attempts x (drawn, default))
      (writes_list within.two kind (length_held ..) (within.offline x s coins drawn) i) fun t => Prod.ext (congrArg (List.map Held.trim) (held_ofUnsalted _ trees _ first x s coins drawn t)) rfl
    apart := Spun.apart beside
    unlike m := ⟨⟨nofun, nofun, rfl, Spun.unlike beside (g := true) _ rfl⟩, by rintro _ ⟨⟩; exact ⟨nofun, nofun, rfl, Spun.unlike beside (g := false) _ rfl⟩, fun d ⟨i, j, o⟩ => by
      obtain ⟨d', a⟩ := Spun.opens (S := C.S) (H := C.H) o
      replace a : match (generalizing := false) j with | 0 => _ ∧ chainInput zeros "batch" ((C.room m.1).describe m.2 ++ d) = _ | 1 => chainInput zeros "batch" ((C.room m.1).describe m.2 ++ d) = _ | 2 => chainInput zeros "batch" ((C.room m.1).describe m.2 ++ d) = _ := a
      revert a; match j with
      | 2 => exact fun a => (far i m).ne _ _ (clash a).2.symm
      | 0 | 1 => cases (D i).front <;> intro a <;> first | exact absurd (clash a).1 (by simp) | exact absurd (clash a.2).1 (by simp)⟩
    even m x r := ⟨fun _ _ _ _ => ((C.S.model.once_follows _ _ (sides yes).1 ..).even (cards := fun _ => 0)).salted _,
      by rintro _ ⟨⟩ s _ _ _; exact (((C.S.at s).safe.once_follows _ _ (sides yes).2 ..).even (cards := fun _ => 0)).salted _, fun _ _ s _ _ _ => (((C.crew s x).at m.1).both_follows _ _ (each m.1) ..).even.salted _⟩
    turn x r := ⟨Counted.mono (made first x r) (fun _ _ => trivial) (by omega), fun m t texts names => few_le (Spun.few_proving (made m x r) (of_decide_eq_true (each m.1)).2.1 rfl rfl (Spun.few_string C.S yes) (few_batch first trees each m x r t _ _))
      (show _ + 37 * (C.room m.1).slots + _ + C.S.index.counts.sum + _ ≤ _ by have := few m.1; omega)⟩ }
end KL.Troupe
