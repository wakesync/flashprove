-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SixOuter.lean: the argument with bits for services under keys, on one copy and with links. -/
import KL.SixBits
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve OnRequest Bits Keyed.AsRun
/-- What a client sends. -/
def sent (request : Request) : ClientRequest := ⟨0, request.prompt, request.reply⟩
/-- How an instance is placed: key, request, copy, slot, and the whole batch, which may follow the witness. -/
structure Placing (Mode X Z : Type) where
  key : X → Mode
  request : X → Request
  copy : X → ℕ
  slot : X → ℕ
  batch : X → Z → List ClientRequest
namespace Placing
variable {Mode X : Type}
/-- One request in a batch. -/
abbrev alone (key : X → Mode) (request : X → Request) (copy : X → ℕ) : Placing Mode X Unit := ⟨key, request, copy, fun _ => 0, fun x _ => [sent (request x)]⟩
/-- The client's request at its number among the others. -/
abbrev placed (x : Request × ℕ) : PlacedRequest := ⟨x.1.prompt, x.1.reply, x.2⟩
abbrev among (key : Request × ℕ → Mode) : Placing Mode (Request × ℕ) Company := ⟨key, (·.1), fun _ => 0, (·.2), fun x others => ((placed x).batch others).map fun text => ⟨0, text.1, text.2⟩⟩
theorem among_sits {key : Request × ℕ → Mode} {x others} (le : x.2 ≤ List.length others) : ((among key).batch x others)[(among key).slot x]? = some (sent ((among key).request x)) := by
  rw [List.getElem?_map, PlacedRequest.batch_slot (x := placed x) le]; rfl
end Placing
/-- What the start shows of the first files, and how key and proof are made of what it shows. -/
structure Dress (Shown First Key X Proof Proof' : Type) where
  first : Shown → First
  key : Commitment × Shown → Key
  wrap : Commitment × Shown → X → Proof → Proof'
/-- Both commitments are the key. -/
abbrev Dress.plain {X Proof : Type} : Dress (List ProofFiles) (List ProofFiles) (Commitment × Commitment) X Proof Proof := ⟨id, fun y => bothOf y.1 y.2, fun _ _ => id⟩
abbrev turnsShowing (Mode Tag Shown : Type) : Interface := { (sealedProofs Mode Tag ℕ).withLinks (List ProofFiles) with Published := Shown }
variable {Mode Tag W S Ix X Z Shown IVK Pf : Type} {modes : Modes (Mode × Tag) W S ℕ} (K : Sealing modes) (blank : Tag) (P : Placing Mode X Z)
abbrev Opened : Type := Bytes × Option ℕ
namespace Sealing
def counter (some' : Mode) : Counter ((sealedProofs Mode Tag ℕ).withBits Opened) 1 X Z (Commitment × Commitment) (K.Proof × Bytes) :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => some', P.key, (sent <| P.request ·), fun x z => Keyed.AsRun.marked (P.batch x z) (P.slot x), fun x _ => P.slot x, fun y => bothOf y.1 y.2,
    fun y x file own => K.handed blank y.2 (P.key x) (some file) (own.bind (·.1.2)) (own.bind (·.2))⟩
def linkedCounter (D : Dress Shown (List ProofFiles) IVK X (K.Proof × Bytes) Pf) (links : ℕ) : Counter ((turnsShowing Mode Tag Shown).withBits Opened) 1 X Z IVK Pf :=
  ⟨fun _ => 0, P.copy, fun _ => links, fun _ => none, (some <| P.key ·), (sent <| P.request ·), fun x z => Keyed.AsRun.marked (P.batch x z) (P.slot x), fun x _ => P.slot x, D.key,
    fun y x file own => D.wrap y x (K.handed blank (D.first y.2) (P.key x) (file.bind Sum.getLeft?) (own.bind (·.1.bind (·.2))) (own.bind (·.2)))⟩
section
variable (V : Commitment × Commitment → X → K.Proof × Bytes → OracleAlgorithm 256 Bool)
/-- **The argument** on one copy: C starts the service, P serves one batch and hands out the client's file and the opening of its slot. -/
def withBits (some' : Mode) (s : Ix → Service (sealedProofs Mode Tag ℕ)) := byIndex (fun i => (K.counter blank P some').argument ((s i).withBits () openingAt seatOf) V) V
end
/-- With links, which C makes ahead. -/
def withBitsOnCopies (D : Dress Shown (List ProofFiles) IVK X (K.Proof × Bytes) Pf) (V : IVK → X → Pf → OracleAlgorithm 256 Bool) (links : ℕ) (s : Ix → Service (turnsShowing Mode Tag Shown)) :=
  byIndex (fun i => (K.linkedCounter blank P D links).argument ((s i).withBits () openingAt seatInTurn) V) V
/-- **The simulators** are told slot and bits of the instance. -/
def simulatorWithBits (some' : Mode) {S : ServiceSimulator (sealedProofs Mode Tag ℕ) (List Bool × List ℕ) (List ℕ)} {ok most} (g : Sealed S () openingAt seatOf ok (servedSlots <| some ·) bitsAt most) :=
  (K.counter blank P some').simulator g.simulator (toldBits (servedSlots <| some ·) ([], []) none) fun x => toldBits (servedSlots <| some ·) ([true], [P.slot x]) (some (P.request x).bits)
def simulatorWithBitsOnCopies (D : Dress Shown (List ProofFiles) IVK X (K.Proof × Bytes) Pf) (links : ℕ) {S : ServiceSimulator (turnsShowing Mode Tag Shown) (Option (List Bool × List ℕ)) (Option (List ℕ))} {ok most}
    (g : Sealed S () openingAt seatInTurn ok servedSlots bitsInTurn most) :=
  (K.linkedCounter blank P D links).simulator g.simulator (toldBits servedSlots none none) fun x => toldBits servedSlots (some ([true], [P.slot x])) (some (some (P.request x).bits))
variable {K blank P} {V : Commitment × Commitment → X → K.Proof × Bytes → OracleAlgorithm 256 Bool} {R : IndexedRelation Ix X Z Unit} {relation : Ix → Mode → List Token → List Token → Prop} {right : Ix → Mode → List Token → List Token → ℕ → Prop}
  {slots : Mode → ℕ} {allows : Mode → List Token → Bool} {admits : Ix → Mode → List ClientRequest → Prop} {T : Type} {A B : T → Type} {family : ∀ z, Modes (Mode × Tag) (A z) (B z) ℕ} {Y : ∀ z, Outer (family z)} {G : Hash → T → Prop} {rule : HashRule}
  {Opens : Ix → T → Hash → Commitment → Commitment → Prop} {turns queries parts : ℕ}
variable (P relation right allows admits) in
/-- The batch is admitted and holds the request at its slot; the request is in the relation, with the one right value for its bits. -/
def _root_.KL.Paths.Placing.Fits (i : Ix) (x : X) (z : Z) : Prop := let r := P.request x; let m := P.key x
  ((P.batch x z)[P.slot x]? = some (sent r) ∧ admits i m (P.batch x z)) ∧ allows m r.prompt ∧ relation i m r.prompt r.reply ∧ ∀ v, right i m r.prompt r.reply v → v = r.bits
section
variable (fits : ∀ i x z, R.rel i x z → P.Fits relation right allows admits i x z)
  (checks : ∀ h z, G h z → ∀ c x (π : K.Proof × Bytes), (∃ i y, R.rel i x y) → π.1.1.1 = P.key x → Check.at (rule.on h) ((Y z).verifyRequest allows c (P.request x) π.1 π.2) = some () → (V c x π).run h = PMF.pure true)
include fits checks
theorem completeWithBits {some' s} (room : 0 < turns ∧ turns ≤ parts) (k : ∀ i, HoldsInEveryRun (s i) ⟨admits i, turns, queries, parts⟩ fun h v => ∃ z, G h z ∧ (Y z).ServesAlone (relation i) (right i) slots (rule.on h) (Opens i z h) v) :
    HasCompletenessError R (K.withBits blank P V some' s) 0 := completeByIndex (fun _ => rfl) fun i x z ok h key a π b => by
  obtain ⟨⟨sits, u⟩, v, w, y⟩ := fits i x z ok
  obtain ⟨view, file, own, part, shown, ⟨t, g, serves⟩, -, last, asked, told, rfl⟩ := Counter.ranWithBits (D := K.counter blank P some') (k i) room.2 (Proof.marked_shown sits) room.1 ((congrArg (admits i _) (Proof.marked_all ..)).mpr u) nofun key a π b
  exact told ▸ checks h t g _ x _ ⟨i, z, ok⟩ rfl (Outer.handedAlone (request := sent (P.request x)) w y v serves last asked)
omit checks in
theorem completeOnCopies {D : Dress Shown (List ProofFiles) IVK X (K.Proof × Bytes) Pf} {V s} {G : Hash → T → Commitment × Shown → Prop} {budget : LinkBudget}
    (checks : ∀ h z y, G h z y → ∀ x (π : K.Proof × Bytes), (∃ i y, R.rel i x y) → π.1.1.1 = P.key x → Check.at (rule.on h) ((Y z).verifyRequest allows (bothOf y.1 (D.first y.2)) (P.request x) π.1 π.2) = some () → (V (D.key y) x (D.wrap y x π)).run h = PMF.pure true)
    (some' : 0 < budget.batches) (room : budget.links < turns ∧ turns ≤ parts) (k : ∀ i, HoldsInEveryRun (I := turnsShowing Mode Tag Shown) (s i) (Limits.withLinks ⟨admits i, turns, queries, parts⟩) fun h v => ∃ z, G h z (v.commitment, v.published) ∧
      (Y z).Serves (relation i) (right i) slots (rule.on h) budget (Opens i z h) { v with published := D.first v.published }) :
    HasCompletenessError R (K.withBitsOnCopies blank P D V budget.links s) 0 := completeByIndex (fun _ => rfl) fun i x z ok h key a π b => by
  obtain ⟨⟨sits, u⟩, v, w, y⟩ := fits i x z ok
  obtain ⟨view, file, own, part, shown, ⟨t, g, serves⟩, few, last, asked, told, rfl⟩ := Counter.ranWithBits (D := K.linkedCounter blank P D budget.links) (k i) room.2 (Proof.marked_shown sits) room.1 ((congrArg (admits i _) (Proof.marked_all ..)).mpr u) (fun _ => rfl) key a π b
  exact told ▸ checks h t _ g x _ ⟨i, z, ok⟩ rfl (Outer.handedLinked (request := sent (P.request x)) w y v serves some' few last asked)
end
variable {leak : VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)} {i : Ix} {ε : ℝ≥0∞} {ζ : ℕ → ℕ → ℝ≥0∞} {most : ℕ}
  (fine : ∀ b, ∀ told ∈ (leak b).support, told.1.2.Pairwise (· ≤ ·))
variable (P leak admits i) in
abbrev _root_.KL.Paths.Placing.Told (x : X) (z : Z) : Prop := admits i (P.key x) (P.batch x z) ∧ Proof.Told leak (P.key x) (sent (P.request x)) (some (P.request x).bits) (P.batch x z) (P.slot x)
include fine
theorem hidesWithBits {E : ViewEnv 256 (Commitment × Commitment) X Z (K.Proof × Bytes)} (good : ∀ v x z, E v = some (x, z) → P.Told admits leak i x z) {some' S} {s : Ix → Service (sealedProofs Mode Tag ℕ)} (g : Sealed S () openingAt seatOf (·.2.Pairwise (· ≤ ·)) (servedSlots <| some ·) bitsAt most) (even : ∀ b, (s i).Even () (fun _ => (0 : Fin 1)) (fun _ => false) b) (room : turns ≤ parts)
    (zk : ZeroKnowledgeBy S (s i) leak ⟨admits i, turns, queries, parts⟩ ε) (small : ∀ q N, ζ q N = 1 ∨ (N ≤ turns ∧ q ≤ queries) ∧ ε + openingPrice queries turns most ≤ ζ q N) :
    PrivacyFor R (K.withBits blank P V some' s) (K.simulatorWithBits blank P some' g) ζ i E := by
  refine ByIndex.privacy (Counter.privacyFor (D := K.counter blank P some') (budget := fun _ => ⟨0, turns⟩) (limits := ⟨admits i, turns, queries, parts⟩) g (even _) (fun _ => rfl) fine room zk (fun _ => ⟨⟨rfl, rfl⟩, nofun⟩) (fun v x z e => ?_)
    (fun N => ⟨fun _ => N, fun v x _ lt _ => Counter.inTurns_first rfl (fun _ => le_rfl) _ x lt⟩) fun q N => (small q N).imp_right fun ⟨a, b⟩ => ⟨⟨by simpa [counter] using a.1, a.2⟩, fun v x _ lt _ => Counter.inTurns_first rfl (fun _ => a.1) _ x lt, b⟩)
  obtain ⟨a, sits, reports, b, c⟩ := good v x z e
  exact ⟨Proof.marked_shown sits, ⟨(congrArg (admits i _) (Proof.marked_all ..)).mpr a, reports, b, fun _ m => List.mem_singleton.1 m ▸ c _ rfl⟩, nofun⟩
theorem hidesOnCopies {E : ViewEnv 256 IVK X Z Pf} (good : ∀ v x z, E v = some (x, z) → P.Told admits leak i x z) {D : Dress Shown (List ProofFiles) IVK X (K.Proof × Bytes) Pf} {V S} {s : Ix → Service (turnsShowing Mode Tag Shown)} {budget : LinkBudget} (g : Sealed S () openingAt seatInTurn Bits.InOrder servedSlots bitsInTurn most)
    (even : (s i).Even () (fun _ => (0 : Fin 1)) Option.isNone fun _ => budget) (room : turns ≤ parts) (zk : ZeroKnowledgeBy S (s i) (leakWithLinks leak) (Limits.withLinks ⟨admits i, turns, queries, parts⟩) ε)
    (keeps : (P.copy = fun _ => 0) ∨ ∀ v x z, E v = some (x, z) → InTurns (fun _ => (0 : Fin 1)) P.copy (fun _ => budget) v.sessions x)
    (small : ∀ q N, ζ q N = 1 ∨ (N + budget.links ≤ turns ∧ q ≤ queries) ∧ (N ≤ budget.batches ∨ ∀ v x z, E v = some (x, z) → InTurns (fun _ => (0 : Fin 1)) P.copy (fun _ => budget) v.sessions x) ∧ ε + openingPrice queries turns most ≤ ζ q N) :
    PrivacyFor R (K.withBitsOnCopies blank P D V budget.links s) (K.simulatorWithBitsOnCopies blank P D budget.links g) ζ i E := by
  refine ByIndex.privacy (Counter.privacyFor (D := K.linkedCounter blank P D budget.links) (budget := fun _ => budget) (limits := Limits.withLinks ⟨admits i, turns, queries, parts⟩) g even (fun _ => rfl) ?_ room zk (fun _ => ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩) (fun v x z e => ?_)
    (fun N => keeps.elim (fun e => ⟨fun _ => N, fun v x _ lt _ => Counter.inTurns_first e (fun _ => le_rfl) _ x lt⟩) fun k => ⟨fun _ => budget.batches, fun v x z _ => k v x z⟩)
    fun q N => (small q N).imp_right fun ⟨a, b, c⟩ => ⟨⟨by simpa [linkedCounter, Limits.withLinks] using a.1, a.2⟩, fun v x z lt e => ?_, c⟩)
  · rintro ⟨_ | m, l⟩ told u
    · cases (PMF.mem_support_pure_iff ..).1 u; nofun
    · obtain ⟨y, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; rintro _ ⟨⟩; exact fine _ y v
  · obtain ⟨a, sits, reports, b, c⟩ := good v x z e
    exact ⟨Proof.marked_shown sits, ⟨(congrArg (admits i _) (Proof.marked_all ..)).mpr a, some reports, (congrArg (PMF.map _) b).trans (PMF.pure_map ..), fun _ m => List.mem_singleton.1 m ▸ congrArg some (c _ rfl)⟩, fun _ => ⟨rfl, rfl, _, rfl⟩⟩
  exact keeps.elim (fun k => b.elim (fun le => Counter.inTurns_first k (fun _ => le) _ x lt) (· v x z e)) (· v x z e)
end Sealing

/-! ## Kits side by side -/

namespace Kits
variable {n : ℕ} {Mode W S : Fin n → Type} {modes : ∀ kit, Modes (Mode kit × Tag) (W kit) (S kit) ℕ} (K : ∀ kit, Sealing (modes kit)) (P : Placing (Σ kit, Mode kit) X Z)
  (D : Dress Shown (Fin n → Commitment × List ProofFiles) IVK X (Σ kit, (K kit).Proof × Bytes) Pf) (links : Fin n → ℕ)
abbrev showing (Mode : Fin n → Type) (Tag Shown : Type) : Interface := { ((sealedProofs Unit Tag ℕ).withLinks (List ProofFiles)).all fun kit => Option (Mode kit) with Published := Shown }
def counter : Counter ((showing Mode Tag Shown).withBits Opened) n X Z IVK Pf :=
  ⟨(P.key · |>.1), P.copy, links, (⟨·, none⟩), fun x => ⟨(P.key x).1, some (P.key x).2⟩, (sent <| P.request ·), fun x z => Keyed.AsRun.marked (P.batch x z) (P.slot x), fun x _ => P.slot x, D.key,
    fun y x file own => D.wrap y x ⟨_, (K _).handed blank (D.first y.2 (P.key x).1).2 (P.key x).2 (file.bind Sum.getLeft?) (own.bind (·.1.bind (·.2))) (own.bind (·.2))⟩⟩
/-- **The argument** and **the simulator** for kits. -/
def withBits (V : IVK → X → Pf → OracleAlgorithm 256 Bool) (s : Ix → Service (showing Mode Tag Shown)) := byIndex (fun i => (counter blank K P D links).argument ((s i).withBits () openingAt seatInTurn) V) V
def simulator {S : ServiceSimulator (showing Mode Tag Shown) (Option (List Bool × List ℕ)) (Option (List ℕ))} {ok most} (g : Sealed S () openingAt seatInTurn ok servedSlots bitsInTurn most) :=
  (counter blank K P D links).simulator g.simulator (toldBits servedSlots none none) fun x => toldBits servedSlots (some ([true], [P.slot x])) (some (some (P.request x).bits))
theorem only_last {I : Interface} {M : Fin n → Type} {v : ServiceView (I.all M)} {k} {m m' : M k} {shown last ask part} (all : ∀ s ∈ shown, s.1 = ⟨k, m'⟩) (e : v.batches = shown ++ [(⟨k, m⟩, last)]) (asked : (shown.length, ask, part) ∈ v.parts) :
    (v.only k).batches = shown.map (fun s => (m', s.2)) ++ [(m, last)] ∧ (shown.length, ask, part) ∈ (v.only k).parts := by
  refine ⟨?_, List.mem_filterMap.2 ⟨_, asked, ?_⟩⟩
  · simp only [ServiceView.only, e, List.filterMap_append, List.filterMap_cons, dite_true, List.filterMap_nil]
    rw [← List.filterMap_eq_map]; exact congrArg (· ++ _) (List.filterMap_congr fun ⟨_, _⟩ u => by cases all _ u; exact dif_pos rfl)
  have c : (shown.map (·.1.1)).count k = shown.length := (List.count_eq_length.2 fun a u => by obtain ⟨s, w, rfl⟩ := List.mem_map.1 u; rw [all s w]).trans (List.length_map ..)
  simp only [e, List.map_append, List.map_cons, List.map_nil]
  rw [if_pos (by rw [List.getElem?_append_right (List.length_map ..).le, List.length_map, Nat.sub_self]; rfl), List.take_left' (List.length_map ..), c]
variable {blank K P D} {budget : Fin n → LinkBudget} {V : IVK → X → Pf → OracleAlgorithm 256 Bool} {R : IndexedRelation Ix X Z Unit} {s : Ix → Service (showing Mode Tag Shown)} {admits : Ix → ∀ kit, Mode kit → List ClientRequest → Prop} {turns queries parts : ℕ}
theorem complete {relation : Ix → ∀ kit, Mode kit → List Token → List Token → Prop} {right : Ix → ∀ kit, Mode kit → List Token → List Token → ℕ → Prop} {slots : ∀ kit, Mode kit → ℕ} {allows : ∀ kit, Mode kit → List Token → Bool}
    {T : Type} {A B : T → Fin n → Type} {family : ∀ z kit, Modes (Mode kit × Tag) (A z kit) (B z kit) ℕ} {Y : ∀ z kit, Outer (family z kit)} {G : Hash → T → Commitment × Shown → Prop} {rule : HashRule}
    (fits : ∀ i x z, R.rel i x z → P.Fits (fun i m => relation i m.1 m.2) (fun i m => right i m.1 m.2) (fun m => allows m.1 m.2) (fun i m => admits i m.1 m.2) i x z)
    (checks : ∀ h z y, G h z y → ∀ x (π : (K (P.key x).1).Proof × Bytes), (∃ i y, R.rel i x y) → π.1.1.1 = (P.key x).2 → let first := D.first y.2 (P.key x).1
      Check.at (rule.on h) ((Y z _).verifyRequest (allows _) (bothOf first.1 first.2) (P.request x) π.1 π.2) = some () → (V (D.key y) x (D.wrap y x ⟨_, π⟩)).run h = PMF.pure true)
    (some' : ∀ kit, 0 < (budget kit).batches ∧ (budget kit).links < turns) (room : turns ≤ parts)
    (k : ∀ i, (∃ x z, R.rel i x z) → HoldsInEveryRun (s i) (.all (fun kit move l => move.elim (l = []) (admits i kit · l)) turns queries parts) fun h v => ∃ z, G h z (v.commitment, v.published) ∧ ∀ kit,
      (Y z kit).Serves (relation i kit) (right i kit) (slots kit) (rule.on h) (budget kit) (fun _ _ => True) (ServiceView.only (I := (sealedProofs Unit Tag ℕ).withLinks (List ProofFiles)) { v with published := D.first v.published } kit)) :
    HasCompletenessError R (withBits blank K P D (budget · |>.links) V s) 0 := completeByIndex (fun _ => rfl) fun i x z ok h key a π b => by
  obtain ⟨⟨sits, u⟩, v, w, y⟩ := fits i x z ok
  obtain ⟨view, file, own, part, shown, ⟨t, g, serves⟩, few, last, asked, told, rfl⟩ := Counter.ranWithBits (D := counter blank K P D (budget · |>.links)) (k i ⟨x, z, ok⟩) room (Proof.marked_shown sits) (some' _).2 ((congrArg (admits i _ _) (Proof.marked_all ..)).mpr u) (fun _ => rfl) key a π b
  obtain ⟨last, asked⟩ := only_last (I := (sealedProofs Unit Tag ℕ).withLinks (List ProofFiles)) (v := { view with published := D.first view.published }) few.2 last asked
  exact told ▸ checks h t _ g x _ ⟨i, z, ok⟩ rfl (Outer.handedLinked (request := sent (P.request x)) w y v (serves _) (some' _).1 ⟨(List.length_map ..).trans_le few.1, List.forall_mem_map.2 fun _ _ => rfl⟩ last ((List.length_map ..).symm ▸ asked))
theorem hides {leak : ∀ kit, VerifiableInference.Batch (Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {i : Ix} {ε : ℝ≥0∞} {ζ : ℕ → ℕ → ℝ≥0∞} {most : ℕ} (fine : ∀ kit b, ∀ told ∈ (leak kit b).support, told.1.2.Pairwise (· ≤ ·)) {E : ViewEnv 256 IVK X Z Pf}
    (good : ∀ v x z, E v = some (x, z) → P.Told (fun i m => admits i m.1 m.2) (leakOfAll leak) i x z) {S} (g : Sealed S () openingAt seatInTurn Bits.InOrder servedSlots bitsInTurn most)
    (even : (s i).Even () (·.1) (·.2.isNone) budget) (room : turns ≤ parts) (zk : ZeroKnowledgeBy S (s i) (leakOfAll fun kit => leakWithLinks (leak kit)) (.all (fun kit move l => move.elim (l = []) (admits i kit · l)) turns queries parts) ε)
    (keeps : (P.copy = fun _ => 0) ∨ ∀ v x z, E v = some (x, z) → InTurns (P.key · |>.1) P.copy budget v.sessions x)
    (small : ∀ q N, ζ q N = 1 ∨ (N + ∑ kit, (budget kit).links ≤ turns ∧ q ≤ queries) ∧ ((∀ kit, N ≤ (budget kit).batches) ∨ ∀ v x z, E v = some (x, z) → InTurns (P.key · |>.1) P.copy budget v.sessions x) ∧ ε + openingPrice queries turns most ≤ ζ q N) :
    PrivacyFor R (withBits blank K P D (budget · |>.links) V s) (simulator blank K P D (budget · |>.links) g) ζ i E := by
  refine ByIndex.privacy (Counter.privacyFor (D := counter blank K P D (budget · |>.links)) (budget := budget) g even (fun _ => rfl) ?_ room zk (fun _ => ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩) (fun v x z e => ?_)
    (fun N => keeps.elim (fun e => ⟨fun _ => N, fun v x _ lt _ => Counter.inTurns_first e (fun _ => le_rfl) _ x lt⟩) fun k => ⟨(budget · |>.batches), fun v x z _ => k v x z⟩)
    fun q N => (small q N).imp_right fun ⟨a, b, c⟩ => ⟨a, fun v x z lt e => ?_, c⟩)
  · rintro ⟨⟨kit, _ | m⟩, l⟩ told u
    · cases (PMF.mem_support_pure_iff ..).1 u; nofun
    · obtain ⟨y, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; rintro _ ⟨⟩; exact fine _ _ y v
  · obtain ⟨a, sits, reports, b, c⟩ := good v x z e
    exact ⟨Proof.marked_shown sits, ⟨(congrArg (admits i _ _) (Proof.marked_all ..)).mpr a, some reports, (congrArg (PMF.map _) b).trans (PMF.pure_map ..), fun _ m => List.mem_singleton.1 m ▸ congrArg some (c _ rfl)⟩, fun _ => ⟨rfl, rfl, _, rfl⟩⟩
  exact keeps.elim (fun k => b.elim (fun le => Counter.inTurns_first k le _ x lt) (· v x z e)) (· v x z e)
end Kits
end KL.Paths
