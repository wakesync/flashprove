-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.SlotsDeployed
import Proofs.Family.Linked

/-! Linked provers may disclose requests and bits later. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal Proofs.Conditions
namespace Proofs.Linked
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Core.At Proofs.Core.Shared Proofs.Extra Proofs.Extra.Deploy Proofs.Extra.Lift Proofs.Joint
open Lift.Deployed (eager front rescored readOwn front_reads)
abbrev StepOf {n} (P : Fin (n + 1) → HolographicProtocol) : Type := (Fin (n + 1) ⊕ Σ i, DisclosedStep (P i)) ⊕ Fin (n + 1)
def readStep {n} {P : Fin (n + 1) → HolographicProtocol} : StepOf P → Divided (StepOf P) (ℕ × ProofRequest)
  | .inl (.inr ⟨i, y⟩) => (.inl (.inr ⟨i, y.read.1⟩), y.read.2)
  | y => (y, [])
abbrev splitAnswer (a : Publication × StepAnswer) : Divided (Publication × ProofStrings) (Bytes × Bytes) := ((a.1, a.2.1), a.2.2)

/-- What is disclosed, and how a service hides it. -/
structure Way (Item : Type) where
  items : List (ℕ × ProofRequest) → List Item
  own : List (Bytes × Bytes) → List (Bytes × Bytes)
  nil : items [] = []
  calls : ∀ {Mode A K X W : Type}, Shared.Front Mode A K X W StepAnswer → Calls Mode A K (X × ℕ ⊕ ℕ × Item) (Option ProofStrings × List (Bytes × Bytes))
  blind : ∀ {Mode A K X W Keys : Type} (F : Shared.Front Mode A K X W StepAnswer) {slots} (D : LateStand Mode A slots) σ y a b,
    ((calls F).simulator Keys D).simulateProof σ (.inl (y, a)) = ((calls F).simulator Keys D).simulateProof σ (.inl (y, b))
  hides : ∀ {Mode A K X Keys : Type} {Z : StatefulProver Keys K X StepAnswer} {F : Shared.Front Mode A K X Z.Witness StepAnswer} {read}, F.Reads read id F.mode id →
    ∀ {S t slots score admits leak} (D : LateStand Mode A slots) {T ε n k}, D.toStand.Backs S score admits leak T t (n + t) ε → Late.Splits leak admits (fun _ => id) id →
    ∀ (session : (Z.disclosingLater (fun y => ((read y).1, items (read y).2)) (fun π => (π.1, own π.2)) t).Session n k) keys, (∀ f, F.Acts S session.secrets.1 keys t (HashCore.ZK.ovr T f)) →
    (∀ earlier y u, Z.Admits session.secrets.1 earlier y u → admits (F.mode y) ((F.batch y u).members.map (·.1)) ∧ F.Serves score slots leak y u) →
    Under T (session.real keys).run (ideal ((calls F).simulator Keys D) session keys).run (ε + opened n t + lateError (n + t) t)
def bits : Way Either := ⟨twice, paired, rfl, fun F => F.either F.mode id, fun _ _ D _ _ _ _ => Calls.blind _ D _ _ _ rfl rfl rfl, fun r _ _ _ _ _ _ D => Front.either_hides r D⟩
variable {Item : Type} (w : Way Item)
abbrev Way.on {Keys K X Pf C D : Type} (Z : StatefulProver Keys K X Pf) (read : X → C × List (ℕ × ProofRequest)) (split : Pf → D × List (Bytes × Bytes)) :=
  Z.disclosingLater (fun y => ((read y).1, w.items (read y).2)) fun π => ((split π).1, w.own (split π).2)

section
variable {n k : ℕ} (number : Fin (n + 1) → Bool → Fin k) (A : Fin (n + 1) ⊕ Fin 0 → ProvingComponent) (T : Fin (n + 1) → HolographicProtocol)
abbrev Way.layer := let G := showing number A T
  showsLater Item (fun (_ : Keys A) c => ((), G.see c)) G.pass (fun μ y (s : ProofStrings) => ((G.answer μ y none).1, s)) fun μ y => let a := splitAnswer (G.answer μ y none); (a.1, w.own a.2)
theorem Way.splits : let G := showing number A T; let r := readOwn (z := whole number A T)
    Splits G.pass G.answer G.pass (fun μ y (s : ProofStrings) => ((G.answer μ y none).1, s)) (fun μ y => let a := splitAnswer (G.answer μ y none); (a.1, w.own a.2))
      (fun y => ((r y).1, w.items (r y).2)) (fun π => ((id π).1, w.own (id π).2)) (fun y => ((readStep y).1, w.items (readStep y).2)) fun a => ((splitAnswer a).1, w.own (splitAnswer a).2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ((_ | _) | _) <;> rfl
  · rintro ((_ | _) | _); exacts [w.nil, rfl, w.nil]
  · rintro _ ((_ | _) | _) _ ⟨⟩; rfl
  · rintro _ ((_ | _) | _) ⟨⟩ <;> rfl
variable {number A T} {H : (whole number A T).Provers} {F secrets}
attribute [local irreducible] Under Layer.Acts in
theorem later {t q j} (session : (w.on (above H F secrets) readStep splitAnswer t).Session q j) {S U ε keys}
    (each : ∀ low : (w.on (below H F) (readOwn (z := whole number A T)) id t).Session q j, low.secrets.1.1 = lifted number session.secrets.1.1 → Under U (low.real keys).run (ideal S low keys).run ε) :
    Under U (session.real keys).run (ideal ((w.layer number A T).simulator S) session keys).run ε := by
  have k := (w.splits number A T).under (Z := below H F) (Z' := above H F secrets) (x := ⟨lifted number session.secrets.1.1, trivial⟩) (fun (_ : Keys A) c => ((), (showing number A T).see c)) (fun u => u) session
    (fun l y u z ok e => admits H F secrets session.secrets.1 ok e) (keys := keys) (fun h => acts H F secrets session.secrets.1 keys t h) (S := S) (T := U) (ε := ε)
  exact k (fun low e => each low (congrArg Subtype.val e)) fun empty => empty.elim ⟨.inl 0, none⟩
end

attribute [local irreducible] Shared.Stand.Backs Under in
theorem eager_later {n S} {V : Installation n} {m : More V.publicPart S} {y M c secrets Fits} (fit : Fitted m y M () Fits) {d : LateFor V.publicPart S} {T t q k ε keys} (near : Backs (classed y) c (fun _ A => A) M d.toStand T t (q + t) ε)
    (made : ∀ h, (partsOf m).index.evaluate (HashCore.ZK.ovr T h) = some keys) : ∀ session : (w.on (eager (proversOf m y c) secrets Fits) readOwn id t).Session q k, session.secrets.1.1 = secretsOf m y () →
    Under T (session.real keys).run (ideal ((w.calls (front (see m))).simulator _ d) session keys).run (ε + opened q t + lateError (q + t) t) := by
  let φ (H : (partsOf m).Provers) (_ : H.Tape = RandomTape) := ∀ session : (w.on (eager H secrets Fits) readOwn id t).Session q k, session.secrets.1.1 = secretsOf m y () →
    Under T (session.real keys).run (ideal ((w.calls (front (see m))).simulator _ d) session keys).run (ε + opened q t + lateError (q + t) t)
  have main : φ (proversOf m (classed y) c) rfl := by
    rintro ⟨⟨⟨_, held⟩, _⟩, _, _, _, _, _, _⟩ rfl
    have fit : Fitted m (classed y) M () Fits := ⟨fit.1, fit.2, fit.3, fit.4, fit.5⟩
    exact w.hides (Z := eager (proversOf m (classed y) c) secrets Fits) (front_reads (see m)) d near (leak_splits _) _ keys (fun f => classed_acts fit rfl (made f)) fun _ _ _ => classed_fair fit rfl
  exact provers_ext (P := (rescored (proversOf m (classed y) c)).provers) (use := (rescored (proversOf m (classed y) c)).use) (online := (rescored (proversOf m (classed y) c)).onlineProver)
    (P' := (rescored (proversOf m y c)).provers) (use' := (rescored (proversOf m y c)).use) (online' := (rescored (proversOf m y c)).onlineProver) (funext fun | .inl _ | .inr _ => rfl)
    (Function.hfunext rfl fun _ _ e => by cases e; exact Function.hfunext rfl fun i _ e => by cases e; cases i <;> rfl) .rfl φ main

variable {n : ℕ} {s : Fin (n + 1) → Seated} {number : Fin (n + 1) → ForBoth ℕ} {chosen} (k : Facts s number chosen) (f : Fill s)
def Way.simulator (d : LateFor (install k f).publicPart ⟨0, rfl⟩) : StatefulSimulator (∀ i, (s i).iop.Keys) Unit (StepOf (s · |>.iop) × ℕ ⊕ ℕ × Item) (Option (Publication × ProofStrings) × List (Bytes × Bytes)) :=
  let S := (w.calls (front (see (more k f)))).simulator (Lift.Deployed.Keys (partsOf (more k f))) d
  (w.layer (place number) (parts k f) (s · |>.comparison)).simulator { S with start u := S.start (both (β := fun i => (parts k f i).translated.iop.Keys) u) }
set_option smartUnfolding false in
theorem Way.simulator_eq (f' : Fill s) : w.simulator k f ≍ w.simulator k f' := .rfl
theorem Way.nameless (d state y a b) : (w.simulator k f d).simulateProof state (.inl (y, a)) = (w.simulator k f d).simulateProof state (.inl (y, b)) := by
  simp only [Way.simulator, Layer.simulator, Sum.elim_inl]
  cases (showing (place number) (parts k f) (s · |>.comparison)).pass y; · rfl
  exact congrArg (· >>= _) (w.blind ..)

omit k f in
def Way.Says (P T : Fin (n + 1) → HolographicProtocol) (IsValid : ∀ i, (P i).Secrets → ProofRequest → Prop) (chosen : Fin (n + 1) → ChosenProofBound)
    (provers : Set ((∀ i, (P i).Secrets) × (T 0).Safeguard) → Set (LinkedProvers P T)) : Prop :=
  ∃ simulator : StatefulSimulator _ _ (StepOf P × ℕ ⊕ ℕ × Item) _, (∀ state y a b, simulator.simulateProof state (.inl (y, a)) = simulator.simulateProof state (.inl (y, b))) ∧
    ∀ secrets, ∀ H ∈ provers secrets, ∀ (t : StepCount) calls, (w.on (linkedProver P T IsValid chosen H secrets) readStep splitAnswer t).Hides (allIndexers fun i => (P i).generateKeys) simulator calls
      fun n _ => if n ≤ 2 ^ 64 then ((∑ i, ((chosen i).links + 1) : ℕ) + 1) * (t : ℕ) / 2 ^ 156 else 1

omit f w
include k
theorem index_short : (allIndexers fun i => (s i).iop.generateKeys).toRandomized.QueryBound (2 ^ 60) := have := k.few
  Keys.bound_mono (Shared.all_few fun i => (Honest.index_few (I := Core.interp (s i).c.files (s i).c.V (ownLabels _)) (spec := (s i).c.onTensors) (test := pure true) (by exact trivial) (string_short _) (light_with _ _)).bound) (by omega)
theorem index_both (f) {h keys} (got : (allIndexers fun i => (s i).iop.generateKeys).evaluate h = some keys) : (partsOf (more k f)).index.evaluate h = some (both keys) :=
  (Deploy.index_eq ..).trans (congrArg some (by rw [keys_eq got]; exact funext fun | .inl _ => rfl))

attribute [local irreducible] Shared.Stand.Backs Under in
theorem Way.secure (w : Way Item) : w.Says (s · |>.iop) (s · |>.comparison) (fun i x => (s i).c.onTensors.IsValid (weightsOf (s i).c.V x.1) (safeguardOf (s i).c.V x.2)) chosen (provers s number) := by
  obtain ⟨D, stands⟩ := ring_late (n := (names number).card) (S := ⟨0, rfl⟩) rfl
  obtain ⟨f₀, -⟩ := quiet k
  have backed f := stands (install k f) ⟨consistent k f, fit k f⟩ (hasQuiet k f)
  obtain ⟨d, at₀, -⟩ := backed f₀
  refine ⟨w.simulator k f₀ d, w.nameless k f₀ d, ?_⟩
  rintro secrets _ ⟨f, rfl, ⟨x, mx⟩, holds⟩ t calls
  obtain ⟨d', at', near⟩ := backed f
  have same : w.simulator k f₀ d = w.simulator k f d' := by
    have one {K K'} (e : K = K') {a b} (u : a ∈ D K) (v : b ∈ D K') : a ≍ b := by subst e; exact heq_of_eq (Option.mem_unique u v)
    have two {α β γ : Type 1} {g : α → γ} {g' : β → γ} (e : α = β) (u : g ≍ g') {a b} (v : a ≍ b) : g a = g' b := by subst e; cases u; cases v; rfl
    exact two (congrArg (LateFor · _) (public_eq k f₀ f)) (w.simulator_eq k f₀ f) (one (public_eq k f₀ f) at₀ at')
  rw [down_eq k f (holds x mx), same]
  refine Family.hides_one (picked 5 (ε := fun q m _ => if q + m ≤ 2 ^ 66 then (∑ i, ((chosen i).links + 1) : ℕ) * t / 2 ^ 156 + t / 2 ^ 160 + (5 * t / 2 ^ 160 + t / 2 ^ 160) else 1)
    (fun _ => index_short k) (fun _ q m j session keys Q short got => ?_) fun q m _ => ?_)
  · dsimp only; split; swap; · exact Under.one le_self_add
    have := t.2.2
    have h := holds _ session.secrets.1.2
    have near := near t 0 (classed (held k f h)) (·.elim0) Q (q + t) (by omega)
    rw [Fintype.sum_sum_type, show ∑ j : Fin 0, _ = 0 from rfl] at near
    refine (later w (H := proversOf (more k f) (held k f h) 0) session fun low u => eager_later w (keys := both keys) (fitted k f _) near (fun a => index_both k f (got a)) { low with } (u.trans (lifted_eq ..))).mono ?_
    rw [add_assoc, add_right_comm]
    exact add_le_add (add_le_add le_rfl (late_small t (by omega))) le_rfl
  · split; swap; · exact .inl le_rfl
    exact .inr (by rw [if_pos (by omega)]; exact (sums_le _ 0 t).2)

omit k in
def Opens (P T : Fin (n + 1) → HolographicProtocol) (IsValid : ∀ i, (P i).Secrets → ProofRequest → Prop) (chosen : Fin (n + 1) → ChosenProofBound)
    (provers : Set ((∀ i, (P i).Secrets) × (T 0).Safeguard) → Set (LinkedProvers P T)) : Prop := let index := allIndexers fun i => (P i).generateKeys
  ∃ simulator : StatefulSimulator _ _ (StepOf P × ℕ ⊕ _) _, (∀ state y a b, simulator.simulateProof state (.inl (y, a)) = simulator.simulateProof state (.inl (y, b))) ∧
    ∀ secrets, ∀ H ∈ provers secrets, ∀ t : StepCount, let Z := (linkedProver P T IsValid chosen H secrets).disclosingBitsLater readStep splitAnswer t
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ n k (session : Z.Session n k), ∀ view ∈ ((session.real keys).run hash).support,
        let steps := view.proofs.filterMap fun (instruction, common, _) => instruction.getLeft?.map fun (step, _) => (step, common)
        ∀ m slot bits common own, (.inr (m, slot, .inr bits), common, own) ∈ view.proofs → ∃ i p shown strings opening, steps[m]? = some (.inl (.inr ⟨i, some (p, [])⟩), some (shown, strings)) ∧ own = [([], opening)] ∧
          (decides ((P i).checkWithoutMessages shown.commitment strings.safeguardCommitment ⟨slot, bits, opening⟩ (p, (keys i).indexKey p, strings))).evaluate hash) ∧
      ∀ calls, Z.Hides index simulator calls fun n _ => if n ≤ 2 ^ 64 then ((∑ i, ((chosen i).links + 1) : ℕ) + 1) * (t : ℕ) / 2 ^ 156 else 1
omit k in
theorem Opens.of {P T : Fin (n + 1) → HolographicProtocol} {IsValid provers} (hides : bits.Says P T IsValid chosen provers) (serves : ∀ secrets, ∀ H ∈ provers secrets, ∀ hash, ∀ keys ∈ (allIndexers fun i => (P i).generateKeys).evaluate hash,
    ∀ q j (session : (linkedProver P T IsValid chosen H secrets).Session q j), ∀ view ∈ ((session.real keys).run hash).support, ∃ κ, ∃ number : _ → _ → κ, Passes number H.batchLayout session.secrets.val hash keys view.proofs) :
    Opens P T IsValid chosen provers := by
  refine hides.imp fun _ => .imp_right fun all s H a t => ⟨fun hash keys made q j session view seen => ?_, all s H a t⟩
  intro turns m slot bits common answer call
  obtain ⟨early, -, all, ran, -, same, each⟩ := (Proved.batchProversDiscloseLater.1 _ _ _ t).2 hash keys q j session view seen
  obtain ⟨x, ⟨C, strings, own⟩, at', item, got⟩ := each _ _ _ call
  obtain ⟨_, _, pub, _, _, _, servers⟩ := serves s H a hash keys made _ _ early all ran
  obtain (_ | ⟨i, _ | ⟨p, shown⟩⟩) | _ := x
  any_goals cases item
  have mem := List.mem_of_getElem? at'
  obtain ⟨-, -, -, -, front, ⟨-, shows⟩, -⟩ := servers i
  obtain ⟨-, named, pass⟩ := shows (some (p, shown)) strings own (List.mem_filterMap.2 ⟨_, mem, by simp⟩)
  obtain ⟨r, c, o, ⟨rfl, ok⟩, rfl, found⟩ := @lookup_bits (@instBEqOfDecidableEq _ fun _ _ => Classical.propDecidable _) inferInstance _ _ _ pass _ _ item
  obtain rfl : C = pub i := front _ _ _ mem
  refine ⟨i, p, _, strings, o, ?_, got.trans (congrArg Option.toList found), by rw [named]; exact bits_pass ok⟩
  have e := congrArg (List.map fun y => (y.1, y.2.1)) same
  rw [List.map_filterMap, List.map_map] at e
  rw [show turns = _ from (List.filterMap_congr fun | (.inl _, _), _ => rfl | (.inr _, _), _ => rfl).trans e, List.getElem?_map, at']; rfl
theorem opens : Opens (s · |>.iop) (s · |>.comparison) (fun i x => (s i).c.onTensors.IsValid (weightsOf (s i).c.V x.1) (safeguardOf (s i).c.V x.2)) chosen (provers s number) := by
  refine .of (bits.secure k) ?_
  rintro secrets _ ⟨f, rfl, ⟨x, mx⟩, holds⟩ hash keys made q j
  obtain rfl := keys_eq made
  rw [down_eq k f (holds x mx)]
  exact fun session view seen => ⟨_, _, complete k f (held k f (holds _ session.secrets.2)) secrets hash q j session (lifted_eq ..) view seen⟩
end Proofs.Linked
