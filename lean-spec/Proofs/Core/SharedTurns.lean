-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HandService
import Proofs.Prover.Hides
import Proofs.Sites.Stands
import Proofs.Steps.Separate

/-! Provider, service and joint service, turn by turn, as the services that make all openings. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.Shared
open Statements Proofs.Prover Proofs.Joint Proofs.Core.Hand
open Proofs.Steps (Joins)

theorem glue {α β γ δ : Type} {μ : PMF α} {μ' : PMF β} {ν : PMF γ} {S T} (c : Coupled S μ μ') (c' : Coupled T μ ν) {f : β → PMF δ} {g : γ → PMF δ}
    (k : ∀ a b c, S a b → T a c → f b = g c) : μ'.bind f = ν.bind g := by
  let φ a := if e : ∃ b, S a b then f e.choose else μ'.bind f
  have at' {a x} (e : ∃ b, S a b) (t : T a x) : φ a = g x := (dif_pos e).trans (k _ _ _ e.choose_spec t)
  refine ((c.mono (S := fun a b => φ a = f b) fun a m b _ s => ?_).bind_eq fun _ _ => id).symm.trans ((c'.mono (S := fun a x => φ a = g x) fun a m x _ t => ?_).bind_eq fun _ _ => id)
  · obtain ⟨x, -, t⟩ := c'.left m; exact (at' ⟨b, s⟩ t).trans (k _ _ _ s t).symm
  · obtain ⟨b, -, s⟩ := c.left m; exact at' ⟨b, s⟩ t

/-- The answer to a turn, from the strings of the service below and all its openings. -/
def Answered (y : Option Shows) (file : Option (IndexKey × Bytes ⊕ ProofStrings)) (package : ℕ → Option ProofStrings) (e : Option (ProofStrings × List Bytes)) (π : OpenAnswer) : Prop :=
  y.elim (file = some (.inr π.1) ∧ π.2 = ([], [])) fun y => (∃ f, file = some (.inl f)) ∧ ∃ all, e = some (π.1, all) ∧
    π.2 = (y.1.map fun x => ((package x.1).elim [] (·.slotString), all[x.1]?.getD []), y.2.map fun x => all[x.1]?.getD [])

/-- How the instances and proofs of a prover with a state are turns and their answers. -/
structure Front (Mode A K X W Pf : Type) where
  key : Commitment → A → K
  mode : X → Mode
  seen : X → Option Shows
  requests : X → W → List ProofRequest
  out : OpenAnswer → Pf

section
variable {Mode A Keys K X W Pf : Type}
def Front.batch (F : Front Mode A K X W Pf) (y : X) (u : W) : Batch Mode := ⟨F.mode y, (F.seen y).elim [] (members ·.1 (F.requests y u))⟩

/-- At a hash function and keys, and for k turns, the service acts as the prover. -/
def Front.Acts {Z : StatefulProver Keys K X Pf} (F : Front Mode A K X Z.Witness Pf) (S : Service (turnFace Mode A)) (x : Z.Secrets) (keys : Keys) (k : ℕ) (h : Hash) : Prop :=
  ∃ All : List X → S.State → Z.State → Prop, Coupled (fun a b => F.key a.1 a.2.1 = b.1 ∧ All [] a.2.2 b.2) (S.start.run h) ((Z.start keys x).run h) ∧
    ∀ earlier y u s t, earlier.length < k → Z.Admits x earlier y u → All earlier s t →
      Coupled (fun a b => ∃ e π, S.ask a.2.2 earlier.length () = .done (e, a.2.2) ∧ Answered (F.seen y) a.1 a.2.1 e π ∧ b.1 = F.out π ∧ All (earlier ++ [y]) a.2.2 b.2)
        ((S.batch s (F.mode y) ((F.batch y u).members.map (·.1))).run h) ((Z.prove keys t y u).run h)
end

def alone (P : HolographicProtocol) : Front (Option P.BatchLayout) ProofStrings (Commitment × ProofStrings) (OpenTurn P) (List ProofRequest) OpenAnswer :=
  ⟨Prod.mk, Option.map (·.1), Option.map (·.2), fun _ => id, id⟩

def One {P : HolographicProtocol} {H : HonestProvers P} (x : P.Secrets) (earlier : List (OpenTurn P)) (s : List Turn × H.State) (t : H.Memory) : Prop :=
  s.1 = earlier.map kind ∧ s.2.openings.length = s.1.count .batch ∧ t = (x, (s.2.ρ, s.2.salts), s.2.ρ', s.2.releases, s.2.published)

section
variable {I : KeyedIOP ProverDescription} {spec test} {H : HonestProvers I.iop} {bound own} {x : I.iop.Secrets}

theorem bitCheck_last {turns : List Turn} {s : H.State} {j old e} (long : j = turns.length) (count : List.length old = turns.count .batch) (new : s.openings = old ++ [e]) :
    (H.renewingService bound x).ask (turns ++ [.batch], s) j () = .done (some e, turns ++ [.batch], s) := by
  simp only [HonestProvers.renewingService, Service.withRenewals, HonestProvers.serviceWithEnvelopes, HonestProvers.service]
  rw [show batchAt (turns ++ [.batch]) j = some old.length by simpa [batchAt, long] using count.symm]
  simp only [new, List.getElem?_concat_length]; rfl

attribute [local irreducible] drawSalts in
theorem one_turn (classes : H.scoresToTry = classesOf) {h keys earlier s t y u} (made : (I.forSpec spec test).index.evaluate h = some keys) (allowed : bound.Admits earlier y)
    (fair : ∀ p shown, y = some (p, shown) → Fair x p shown u) (r : One x earlier s t) :
    Coupled (fun a b => ∃ e, (H.renewingService bound x).ask a.2.2 earlier.length () = .done (e, a.2.2) ∧ Answered (y.map (·.2)) a.1 a.2.1 e b.1 ∧ One x (earlier ++ [y]) a.2.2 b.2)
      (((H.renewingService bound x).batch s (y.map (·.1)) (((alone I.iop).batch y u).members.map (·.1))).run h) (((I.openService spec test H bound own).prove keys t y u).run h) := by
  obtain ⟨_, ρ, salts, ρ', releases, published, bitChecks⟩ := s
  obtain ⟨⟨⟩, count, rfl⟩ := r
  dsimp only at count
  replace allowed := allows (·.1) allowed
  obtain _ | ⟨p, shown, opened⟩ := y
  · simp only [Front.batch, alone, id, HonestProvers.renewingService, Service.withRenewals, if_pos allowed, KeyedIOP.openService]
    simp only [Option.map_none, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, PMF.bind_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized]
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro τ - _ - rfl
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro fresh - _ - rfl
    refine .pure ⟨none, ?_, ⟨rfl, rfl⟩, by simp [kind], by simpa using count, rfl⟩
    rw [show batchAt (earlier.map kind ++ [.renewal]) earlier.length = none by simp [batchAt]]; rfl
  · have k := fair p _ rfl
    simp only [Front.batch, alone, id, HonestProvers.renewingService, Service.withRenewals, if_pos allowed, KeyedIOP.openService, keys_eq made]
    simp only [Option.map_some, Option.elim_some, members_fst, HonestProvers.serviceWithEnvelopes, HonestProvers.service, k.scored classes,
      RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized]
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro τ - _ - rfl
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro fresh - _ - rfl
    refine .pure ⟨_, bitCheck_last (bound := bound) (x := x) (List.length_map _).symm count rfl, ⟨⟨_, rfl⟩, _, rfl, Prod.ext (List.map_congr_left fun y m => ?_) (List.map_congr_left fun y m => ?_)⟩, by simp [kind], by simpa using count, rfl⟩
    · simp [k.placed _ _ m, k.shown _ _ m, (k.right _ _ (List.mem_append_left _ (List.mem_map_of_mem m))).1]
    · simp [(k.right _ _ (List.mem_append_right _ m)).1]

attribute [local irreducible] drawSalts in
theorem one_start (h f) : Coupled (fun a b => (a.1, a.2.1) = b.1 ∧ One x [] a.2.2 b.2) ((H.startWith x f).run h) ((H.startBatchProver x f).run h) := by
  simp only [HonestProvers.startWith, HonestProvers.startBatchProver, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized]
  refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro τ - _ - rfl
  refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro fresh - _ - rfl
  exact .pure ⟨rfl, rfl, rfl, rfl⟩

theorem own_start (h) : Coupled (fun a b => (a.1, a.2.1) = b.1 ∧ One x [] a.2.2 b.2) ((H.renewingService bound x).start.run h) ((H.startBatchProver x).run h) :=
  (one_start h id).cast ((Sites.run_startWith ..).trans (Sites.run_renewing_start ..).symm) rfl

theorem alone_acts (classes : H.scoresToTry = classesOf) {h keys k} (made : (I.forSpec spec test).index.evaluate h = some keys) {x : (I.openService spec test H bound own).Secrets}
    (fair : ∀ l p s u, (I.openService spec test H bound own).Admits x l (some (p, s)) u → Fair x.1 p s u) :
    Front.Acts (Z := I.openService spec test H bound own) (alone I.iop) (H.renewingService bound x.1) x keys k h :=
  ⟨One x.1, own_start h, fun l y u s t _ a r => (one_turn classes made a.1 (by rintro p s rfl; exact fair _ _ _ _ a) r).mono fun _ _ _ _ ⟨e, k⟩ => ⟨e, _, k.1, k.2.1, rfl, k.2.2⟩⟩

def turnOf (y : I.iop.BatchLayout × ProofRequest) : OpenTurn I.iop := some (y.1, [(0, y.2)], [])
variable (I spec test) in
/-- A request is proved in a batch of its own. -/
def single : Front (Option I.iop.BatchLayout) ProofStrings (I.forSpec spec test).Published (I.iop.BatchLayout × ProofRequest) Unit RequestProof where
  key C f := (I.iop.weights.split C f.weights.commitString, I.iop.safeguard.split f.safeguardCommitment f.safeguard.commitString)
  mode y := some y.1
  seen y := some ([(0, y.2)], [])
  requests y _ := [y.2]
  out π := let own := π.2.1.headD ([], []); ⟨π.1.weights.copy, π.1.safeguard.copy, π.1.batch, own.1, own.2⟩

attribute [local irreducible] drawSalts in
theorem single_acts (classes : H.scoresToTry = classesOf) {join} (joins : Joins H join) {h keys k} (made : (I.forSpec spec test).index.evaluate h = some keys) {x : (I.providerFor spec test H join own).stateful.Secrets}
    (few : k ≤ bound.batches) (fair : ∀ l y, (I.providerFor spec test H join own).stateful.Admits x l y () → Fair x.1 y.1 ([(0, y.2)], []) [y.2]) :
    Front.Acts (Z := (I.providerFor spec test H join own).stateful) (single I spec test) (H.renewingService bound x.1) x keys k h := by
  obtain ⟨⟨w, g⟩, held⟩ := x
  let up (t : H.Memory) : (I.providerFor spec test H join own).State := (t.1, t.2.1.1, fun x : ℕ × ℕ × ℕ => t.2.1.2 (4 + x.1, x.2), t.2.2.2.1)
  let First (t : H.Memory) := t.2.2.1 = none ∧ t.2.2.2.2 = publishedStrings none t.2.2.2.1
  refine ⟨fun l s t' => ∃ t, t' = up t ∧ First t ∧ One (w, g) (l.map turnOf) s t, ?_, ?_⟩
  · have e : ((I.providerFor spec test H join own).stateful.start keys ⟨(w, g), held⟩).run h = ((H.startBatchProver (w, g)).run h).map fun b => ((single I spec test).key b.1.1 b.1.2, up b.2) := by
      simp only [PreprocessingArgument.Provider.stateful, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure]
      refine (joins.commits (w := w) (g := g) h _ fun _ _ _ _ _ _ => rfl).trans ?_
      simp only [HonestProvers.oneDraw, HonestProvers.provider, HonestProvers.startBatchProver, RandomizedAlgorithm.run_bind,
        DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, PMF.map_bind, PMF.bind_bind, PMF.pure_map, RandomizedAlgorithm.run_pure, withWorkFallback, id]
      simp only [evaluate_workRuled, HonestProvers.commitOutputs, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
      rfl
    rw [e]
    refine ((own_start h).mono (S := fun a b => (_ ∧ _) ∧ First b.2) fun a _ b m k => ⟨k, ?_⟩).map_right fun a b k => ⟨by rw [← k.1.1], _, rfl, k.2, k.1.2⟩
    simp only [HonestProvers.startBatchProver, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
    obtain ⟨_, -, _, -, _, -, rfl⟩ := m; exact ⟨rfl, rfl⟩
  rintro l ⟨p, r⟩ ⟨⟩ s _ lt a ⟨⟨x, ⟨ρ, salts⟩, _, releases, _⟩, rfl, ⟨⟨⟩, d⟩, one⟩
  obtain rfl : _ = publishedStrings none releases := d
  have c := one_turn (own := own) (bound := bound) (y := turnOf (p, r)) (u := [r]) classes made
    (lt_of_le_of_lt (List.rtakeWhile_suffix ..).length_le ((List.length_map _).trans_lt (lt.trans_le few))) (by rintro _ _ ⟨⟩; exact fair _ _ a) one
  rw [List.length_map] at c
  have e : ((I.providerFor spec test H join own).stateful.prove keys (up (x, (ρ, salts), none, releases, publishedStrings none releases)) (p, r) ()).run h =
      (((I.openService spec test H bound own).prove keys (x, (ρ, salts), none, releases, publishedStrings none releases) (turnOf (p, r)) [r]).run h).map fun b => ((single I spec test).out b.1, up b.2) := by
    simp only [PreprocessingArgument.Provider.stateful, KeyedIOP.providerFor, KeyedIOP.oldProvider, KeyedIOP.openService, turnOf, keys_eq made, up, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.map_bind, PMF.pure_map]
    rfl
  rw [e]
  refine (c.mono (S := fun a b => (∃ _, _) ∧ First b.2) fun a _ b m k => ⟨k, ?_⟩).map_right fun a b ⟨⟨e, k⟩, f⟩ => ⟨e, _, k.1, k.2.1, rfl, _, rfl, f, (congrArg (One (w, g) · a.2.2 b.2) List.map_append).mpr k.2.2⟩
  simp only [KeyedIOP.openService, turnOf, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure] at m
  iterate 3 obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, rfl⟩
end

theorem inOrder_both {h : Hash} : ∀ {n} {α β : Fin n → Type} {f : ∀ i, RandomizedAlgorithm (α i)}
    {f' : ∀ i, RandomizedAlgorithm (β i)} {R : ∀ i, α i → β i → Prop}, (∀ i, Coupled (R i) ((f i).run h) ((f' i).run h)) →
    Coupled (fun a b => ∀ i, R i (a i) (b i)) ((inOrder f).run h) ((inOrder f').run h)
  | 0, _, _, _, _, _, _ => Coupled.pure fun i => i.elim0
  | n + 1, _, _, f, f', R, k => by
    simp only [inOrder, RandomizedAlgorithm.run_bind]
    exact (k 0).bind fun _ _ _ _ a => (inOrder_both fun i => k i.succ).bind fun _ _ _ _ b => Coupled.pure (Fin.cases a b)

section
variable {ι : Type} [DecidableEq ι] {X : ι → Type}
def part (i : ι) (l : List (Σ i, X i)) : List (X i) := l.filterMap fun ⟨j, t⟩ => if h : j = i then some (h ▸ t) else none
theorem part_self (i) (l : List (Σ i, X i)) (t) : part i (l ++ [⟨i, t⟩]) = part i l ++ [t] := by simp [part]
theorem part_other {i j} (ne : j ≠ i) (l : List (Σ i, X i)) (t) : part i (l ++ [⟨j, t⟩]) = part i l := by simp [part, ne]
theorem part_length (i) : ∀ l : List (Σ i, X i), (part i l).length = (l.map (·.1)).count i
  | [] => rfl
  | ⟨j, m⟩ :: l => by
    have := part_length i l
    by_cases e : j = i
    · subst e; simpa [part] using this
    · simpa [part, e] using this
end

def _root_.Statements.JointProvers.service {n : ℕ} {P : Fin n → HolographicProtocol} (J : JointProvers P) (bound : Fin n → ChosenProofBound) (secrets : ∀ i, (P i).Secrets) : Service (jointInterface P) :=
  Service.together (fun i => (J.provers i).renewingService (bound i) (secrets i)) do
    let shared ← J.draw
    inOrder fun i => (J.provers i).startWith (secrets i) (J.use shared i)

variable {n : ℕ} {I : Fin n → KeyedIOP ProverDescription} {spec test : Fin n → _} {bound : Fin n → ChosenProofBound} (J : JointProvers fun i => (I i).iop) (x : ∀ i, (I i).iop.Secrets)

variable (I) in
def jointly : Front (jointInterface fun i => (I i).iop).Mode (jointInterface fun i => (I i).iop).Published (Fin n → Commitment × ProofStrings) (Σ i, OpenTurn (I i).iop) (List ProofRequest) OpenAnswer :=
  ⟨fun _ => id, fun y => ⟨y.1, y.2.map (·.1)⟩, fun y => y.2.map (·.2), fun _ => id, id⟩

def All (earlier : List (Σ i, OpenTurn (I i).iop)) (s : (J.service bound x).State) (t : ∀ i, (J.provers i).Memory) : Prop :=
  s.2 = earlier.map (·.1) ∧ ∀ i, One (x i) (part i earlier) (s.1 i) (t i)

variable {J x} {own : Set (∀ i, (I i).iop.Secrets)} (m : x ∈ own)

theorem all_start (h) {keys} : Coupled (fun a b => a.2.1 = b.1 ∧ All J x [] a.2.2 b.2) ((J.service bound x).start.run h) (((openJoint I spec test bound J own).start keys ⟨x, m⟩).run h) := by
  simp only [JointProvers.service, Service.together, openJoint, RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure]
  refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro shared - _ - rfl
  exact (inOrder_both fun i => one_start h (J.use shared i)).bind fun a _ b _ k => .pure ⟨funext fun i => (k i).1, rfl, fun i => (k i).2⟩

theorem all_turn (classes : ∀ i, (J.provers i).scoresToTry = classesOf) {h keys earlier s t y u} (made : ∀ i, ((I i).forSpec (spec i) (test i)).index.evaluate h = some (keys i))
    (allowed : (bound y.1).Admits (part y.1 earlier) y.2) (fair : ∀ p shown, y.2 = some (p, shown) → Fair (x y.1) p shown u) (r : All J x earlier s t) :
    Coupled (fun a b => ∃ e, (J.service bound x).ask a.2.2 earlier.length () = .done (e, a.2.2) ∧ Answered (y.2.map (·.2)) a.1 a.2.1 e b.1 ∧ All J x (earlier ++ [y]) a.2.2 b.2)
      (((J.service bound x).batch s ((jointly I).mode y) (((jointly I).batch y u).members.map (·.1))).run h) (((openJoint I spec test bound J own).prove keys t y u).run h) := by
  obtain ⟨i, y⟩ := y; obtain ⟨s, _⟩ := s; obtain ⟨⟨⟩, r⟩ := r
  simp only [JointProvers.service, Service.together, openJoint, jointly, RandomizedAlgorithm.run_bind]
  refine (one_turn (own := .univ) (classes i) (made i) allowed fair (r i)).bind fun a _ b _ ⟨e, bitCheck, answer, next⟩ => .pure ⟨e, ?_, answer, by simp, fun j => ?_⟩
  · rw [← List.length_map (f := (·.1)) («as» := earlier)]
    simp only [List.getElem?_concat_length, List.take_left', Function.update_self, ← part_length (X := fun i => OpenTurn (I i).iop)]
    erw [bitCheck]
    exact congrArg (fun x => RandomizedAlgorithm.done (_, x, _)) (Function.update_eq_self_iff.2 (Function.update_self ..).symm)
  · by_cases c : j = i
    · subst c; dsimp only; erw [Function.update_self, Function.update_self, part_self]; exact next
    · dsimp only; erw [Function.update_of_ne c, Function.update_of_ne c, part_other (Ne.symm c)]; exact r j

theorem jointly_acts (classes : ∀ i, (J.provers i).scoresToTry = classesOf) {h keys k} (made : ∀ i, ((I i).forSpec (spec i) (test i)).index.evaluate h = some (keys i))
    (fair : ∀ l y u, (openJoint I spec test bound J own).Admits ⟨x, m⟩ l y u → ∀ p s, y.2 = some (p, s) → Fair (x y.1) p s u) :
    Front.Acts (Z := openJoint I spec test bound J own) (jointly I) (J.service bound x) ⟨x, m⟩ keys k h :=
  ⟨All J x, all_start m h, fun l y u s t _ a r => (all_turn classes made a.1 (fair _ _ _ a) r).mono fun _ _ _ _ ⟨e, k⟩ => ⟨e, _, k.1, k.2.1, rfl, k.2.2⟩⟩

end Proofs.Core.Shared
