-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Ahead
import Proofs.Joint.Court
import Proofs.Joint.Picked

/-! An installation behind the indexers of its commit proofs. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open KL.Final (Chair HallBy HallsBy FloorBy)
open KL (Indexes)
open FlashProve.Compiler.Joint (ownFace)
open scoped Classical
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts drawShared

theorem IsIndex.job {I J : PublicIndex} {A B : KL.System p128 × Bytes} (a : IsIndex (some I) A) (b : IsIndex (some J) B) (F : A.1.FormedOnce) (F' : B.1.FormedOnce) (e : I = J) :
    A.1.onceJob A.2 = B.1.onceJob B.2 := by
  unfold IsIndex at a b
  split at a; swap; · cases a
  split at b; swap; · cases b
  have e : Iop.onceIndex A.1 A.2 = Iop.onceIndex B.1 B.2 := (Option.some.inj a).symm.trans (e.trans (Option.some.inj b))
  have k (C : KL.System p128 × Bytes) (F : C.1.FormedOnce) : C.1.onceJob C.2 = let I := Iop.onceIndex C.1 C.2
      ⟨I.label, KL.Paths.treeOf (KL.indexShape I.format.symbols (I.format.symbolLength / 16)) (I.word []), (·.root), fun _ sample => I.answer [] sample⟩ := by
    simp only [KL.System.onceJob, (F.onceAt _).1, (F.onceAt _).2, Iop.onceIndex, Nat.mul_div_cancel_left _ (by decide : 0 < 16)]
  rw [k A F, k B F', e]

variable {n : ℕ} {V : Installation n} (S : Statements.Searches)

abbrev Programs (V : Installation n) : Type := V.Server × Bool ⊕ Fin S.count
abbrev searchAt (j : Fin S.count) : KL.System p128 × Bytes := (no j).elim
variable {S}
abbrev marksAt (t : Programs S V → Bytes) (i : V.Server) : KL.Stamps := fun g => Indexes.mark (t (.inl (i, g)))
abbrev madeAt (made : Programs S V → KL.Paths.Indexed KL.Tag) (i : V.Server) : KL.Stamps := fun g => made (.inl (i, g))

theorem fair_of {seat : V.Server → Chair} (formed : ∀ i, (seat i).FormedOnce)
    (index : ∀ i, IsIndex (V.server i).iop.weights.index ((seat i).onceOf false) ∧ IsIndex (V.server i).iop.safeguard.index ((seat i).onceOf true))
    (agree : V.publicPart.IndicesAgree S) (few : V.coServices.count + V.judges ≤ 32) (few' : S.count ≤ 16) : (Indexes.ofSeats seat (searchAt S)).Fair := by
  let page : Programs S V → Option PublicIndex
    | .inl (i, false) => (V.server i).iop.weights.index | .inl (i, true) => (V.server i).iop.safeguard.index | .inr j => (j.cast S.none).elim0
  have is : ∀ a, IsIndex (page a) (Indexes.program seat (searchAt S) a)
    | .inl (i, false) => (index i).1 | .inl (i, true) => (index i).2 | .inr j => (no j).elim
  have F : ∀ a, (Indexes.program seat (searchAt S) a).1.once.near.isSome → (Indexes.program seat (searchAt S) a).1.FormedOnce
    | .inl (i, g) => Chair.formedAt (formed i) g | .inr j => (no j).elim
  refine ⟨fun _ => Finset.mem_toList.2 (Finset.mem_univ _), ?_, F, fun a b u v e => ?_⟩
  · simp only [Indexes.ofSeats, Finset.length_toList, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  have x := (is a).trans (if_pos u); have y := (is b).trans (if_pos v)
  refine IsIndex.job (x ▸ is a) (y ▸ is b) (F a u) (F b v) (agree a b _ ?_ _ ?_ e)
  exacts [by rcases a with ⟨_, _ | _⟩ | _ <;> exact x, by rcases b with ⟨_, _ | _⟩ | _ <;> exact y]

section
variable {seat : V.Server → Chair} (fair : (Indexes.ofSeats seat (searchAt S)).Fair) (h : Hash)
local notation "N" => Indexes.ofSeats seat (searchAt S)

theorem marked_at (i) : let made := (N).made (ruledHash h); Marked (seat i) h (marksAt ((N).tags made) i) (madeAt made i) :=
  ⟨Indexes.ofSeats_made .., fun _ => Indexes.mark_made ..⟩

theorem search_made : (N).made (ruledHash h) ∘ .inr = madeFor S (ruledHash h) := funext (no · |>.elim)

theorem search_tags : (N).tags ((N).made (ruledHash h)) ∘ .inr = tagsAt S (ruledHash h) := funext (no · |>.elim)

include fair in
theorem making_at : (N).making.evaluate (ruledHash h) = (N).made (ruledHash h) := (Indexes.making_eq _).trans (fair.made_eq _)
end

namespace Seating
variable {c : Fin (V.coServices.last + 1)} (Z : Seating V c)

variable (S) in
abbrev indexes := Indexes.ofSeats (fun i => Z.seat (place V i)) (searchAt S)
abbrev marksOf (_ : Seating V c) (t : Programs S V → Bytes) (k : Fin (V.coServices.count + V.judges)) := marksAt t ((place V).symm k)
abbrev under (t : Programs S V → Bytes) (made : Programs S V → KL.Paths.Indexed KL.Tag) := Z.mark (Z.marksOf t) fun k => madeAt made ((place V).symm k)

theorem fair (agree : V.publicPart.IndicesAgree S) (few : V.coServices.count + V.judges ≤ 16) (few' : S.count ≤ 16) : (Z.indexes S).Fair :=
  fair_of (fun _ => Z.formed _) (fun i => (Z.at' i).index) agree (by omega) few'

theorem marked_under (h) : let made := (Z.indexes S).made (ruledHash h); (Z.under ((Z.indexes S).tags made) made).Marked h := fun k => by
  have := marked_at (S := S) (seat := fun i => Z.seat (place V i)) h ((place V).symm k)
  rwa [Equiv.apply_symm_apply] at this

variable (S) (N : ℕ) {L} (same : Z.leaves = L)
abbrev seatsAt (made : Programs S V → KL.Paths.Indexed KL.Tag) : type_of% (seatsNoted S Z N same) := seatsNoted S (Z.under ((Z.indexes S).tags made) made) N same
theorem seats_back (made) : (Z.seatsAt S N same made).back = fun m => ⟨m.1, m.2.map fun z => ⟨z.1, z.2.1⟩⟩ := hall_back _
abbrev seatsBehind := behind (Z.seatsAt S N same) (Z.seats_back S N same)

variable {S Z N same} {y : V.Secrets} {x : (Z.hall N same).Secrets} (holds : Z.Holds N same y x)
include holds
theorem Holds.mark (a b) : (Z.mark a b).Holds N same y (x.mark a) := ⟨holds.own, holds.rows, holds.fill⟩

theorem seats_transfer (few : V.coServices.count + V.judges ≤ 16) (none : S.count = 0) (M) (fair : (Z.indexes S).Fair) {sim ε t}
    (zk : VerifiableInference.ZeroKnowledgeBy sim (VerifiableInference.Service.after (I := (Z.hall N same).seated) (Z.indexes S).making.asExperimentStep
      fun made => HallBy.seats (J := (Z.hall N same).mark (Z.marksOf ((Z.indexes S).tags made))) (x.mark _)) (fun b => PMF.pure (taggedTells x b)) ⟨HallBy.takes x, t, 2 ^ 64 + t + t * (5 * 2 ^ 47 + 4) + 2 ^ 58, 2 ^ 64⟩ ε) :
    ZeroKnowledgeBy (simulator (Z.turns id) (Z.seatsBehind S N same) (readSeats S Z N same) sim)
      (V.service S y c (inOrder fun _ => drawShared N) (S.prove M)) (V.leak y) (V.limits y t) (ε + 1 / 2 ^ 250) :=
  transfer (Fine.behind fun _ => seats_fine (Z := Z.under _ _) few) (Keeps.behind (t := plainTakes x) (u := plainTells x) (t' := HallBy.takes x) (u' := taggedTells x) fun made => by exact (hall_keeps (x.mark (Z.marksOf ((Z.indexes S).tags made)))).noting _) (Z.own_turns Function.injective_id y)
    (fun h => Starts.behind (by rw [making_at fair]; exact seats_starts (Z := Z.under _ _) (holds.mark _ _) none M (Z.marked_under (S := S) h))) holds.tells zk
end Seating

end Proofs.Joint
