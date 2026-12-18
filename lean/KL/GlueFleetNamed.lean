-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueFleetNamed.lean: KL/GlueFleet under other frames and first bytes. -/
import KL.GlueFleet
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL.Fleet
open Finset FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference FlashProve.Compiler.Kits
variable {p : ℕ} [Big p] {F : Fleet p} {W t v first} {x blank : F.Secrets} (ready : F.Ready) (ready' : (F.taking W t v first).Ready)
include ready ready'
set_option maxHeartbeats 1600000 in
attribute [local irreducible] After.Tabled in
theorem acrossNamed [Lifetime] {y} (framed : F.Framed y) (blank') (k : (F.taking W t v first).Tied x) (k' : F.Tied blank) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
    (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
    {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} (met : ∀ i m l, (admits i m l → ((F.C i).taking (W i) (t i) (v i)).Met (x i) m l) ∧ (F.C i).Met (blank i) m []) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
    (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) (few : ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) :
    After.Tabled (I := F.face) ((F.named y).sites blank).simulatorFrom ((((F.taking W t v first).named y).sites blank').service x) (leakOfAll fun i => leakWithLinks (((F.C i).taking (W i) (t i) (v i)).tells (x i)))
      (Limits.all (fun i move requests => Option.elim move (requests = []) (admits i · requests)) Lifetime.turns (2 ^ 64) (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ 157) := by
  have e i := same_named (y := y) i
  let D i := (F.C i).taking (W i) (t i) (v i); let G := (F.taking W t v first).named y
  have r := Ready.named (F := F.taking W t v first) ready' framed; have z := Tied.named (F := F.taking W t v first) (y := y) k
  have n i : (G.C i).Met = (D i).Met ∧ (G.C i).tells = (D i).tells := Troupe.same_named (C := D i) (y i)
  have mt i m l : (admits i m l → (G.C i).Met (x i) m l) ∧ ((F.named y).C i).Met (blank i) m [] := by
    rw [(n i).1, show ((F.named y).C i).Met = (F.C i).Met from (Troupe.same_named (y i)).1]; exact met i m l
  have := (across (F := F.named y) (W := fun i => (G.C i).W) (t := fun i => (G.C i).tables) (v := fun i => (G.C i).verdict) (first := G.first) (ready.named framed) r blank' z k'.named (fun i c => (e i).2.1 c ▸ size i c)
    (fun j => by simp only [(e _).1, stamp_named]; exact room j) (admits := admits) mt (fun i r c => (e i).2.2 r c ▸ work i r c) serves (fun i c => (e i).2.1 c ▸ only i c) few).2
  rw [show (fun i => leakWithLinks ((D i).tells (x i))) = fun i => leakWithLinks ((G.C i).tells (x i)) by simp only [(n _).2]; rfl]
  exact this
end KL.Fleet
