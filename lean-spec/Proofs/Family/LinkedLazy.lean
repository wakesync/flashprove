-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Earlier.PublishedLinked
import Proofs.Earlier.Twins
import Proofs.Extra.LiftServed
import Proofs.Family.Plain

/-! The linked batch prover acts as the prover of a keyed system that makes all parts at the start. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Linked
open Statements Proofs.Extra.Lift Proofs.Core.At Proofs.Tied Proofs.Family Function
open Proofs.Extra.Lift.Deployed (eager server released tied started keysAt Begins ready_first ready_turn start_same)
open Proofs.Core.Serve (Served real_keeps)
open Proofs.Extra.Long (Ready up)
variable {n k : ℕ} (number : Fin (n + 1) → Bool → Fin k) (A : Fin (n + 1) ⊕ Fin 0 → ProvingComponent) (T : Fin (n + 1) → HolographicProtocol)

abbrev whole : KeyedSystem := ⟨⟨n + 1, 0, k, 1, n + 1, number, id, fun _ => 0, fun _ => 0⟩, A, T⟩
abbrev iop (i : Fin (n + 1)) := (A (.inl i)).translated.iop
abbrev Keys : Type := ∀ i, (iop A i).Keys
abbrev Secrets : Type := (∀ i, (iop A i).Secrets) × (T 0).Safeguard
abbrev Step : Type := (Fin (n + 1) ⊕ Σ i, DisclosedStep (iop A i)) ⊕ Fin (n + 1)
def both {β : Fin (n + 1) ⊕ Fin 0 → Type} (f : ∀ i, β (.inl i)) : ∀ i, β i := Sum.rec f (·.elim0)
theorem both_update {β : Fin (n + 1) ⊕ Fin 0 → Type} (f : ∀ i, β (.inl i)) (i x) : both (update f i x) = update (both f) (.inl i) x := funext fun
  | .inl j => by obtain rfl | ne := eq_or_ne j i <;> simp [both, *]
def showing : Showing (Deployed.Published (whole number A T)) (Σ i, DisclosedStep ((whole number A T).iop i)) (Step A) Publication StepAnswer (Publication × StepAnswer) (fun i => DisclosedStep (iop A i)) (n + 1) 0 :=
  ⟨fun | .inl (.inl i) => .start i | .inl (.inr ⟨i, t⟩) => .serve i t | .inr e => .tie e, fun i y => ⟨.inl i, y⟩,
    fun c => ((c.1 <| .inl ·), fun e => (c.1 (.inl e), (c.2.1 e).2), Fin.elim0), fun c => (c, c.2, []), Prod.mk⟩
variable {number A T} (H : (whole number A T).Provers) (F : ∀ i, (iop A i).Provability) (secrets : Set (Secrets A T))
def down (F : ∀ i, (iop A i).Provability) : LinkedProvers (iop A) T := ⟨⟨(H.provers <| .inl ·), H.Shared, H.draw, (H.use · <| .inl ·)⟩, H.Tape, H.committer 0, H.onlineProver, H.batchLayout, F⟩
abbrev able : ∀ i, ((whole number A T).iop i).Provability := both (down H F).Provable
abbrev above (run : RandomizedAlgorithm (CommitOutput × H.Tape) → RandomizedAlgorithm (CommitOutput × H.Tape) := fun A => A) := linkedProver (iop A) T (fun i x => let B := A (.inl i); B.IsValid (B.translated.weights x.weights) (B.translated.safeguard x.safeguard)) (fun i => (A (.inl i)).bound) (down H F) secrets run
abbrev below (run : RandomizedAlgorithm (CommitOutput × H.Tape) → RandomizedAlgorithm (CommitOutput × H.Tape) := fun A => A) := along (eager H .univ (able H F) fun _ => run) fun k : Keys A => both (β := fun i => (A i).translated.iop.Keys) k
variable (number) in
abbrev lifted (x : Secrets A T) : (whole number A T).Secrets := ⟨both x.1, fun _ => x.2⟩
abbrev making (x : Secrets A T) (keys : Keys A) (run : RandomizedAlgorithm (CommitOutput × H.Tape) → RandomizedAlgorithm (CommitOutput × H.Tape) := fun A => A) : Making (List ProofRequest) Publication StepAnswer (Publication × StepAnswer) (fun i => DisclosedStep (iop A i)) (n + 1) 0 :=
  ⟨H.Shared, CommitOutput × H.Tape, fun i => (H.provers (.inl i)).Memory, 1, id, fun _ => 0, H.draw, fun a i => (H.provers (.inl i)).startBatchProver (x.1 i) (H.use a (.inl i)),
    fun j => run (released H (lifted number x) j), fun e y m => (fun a => (y.1, a.2)) <$> tied H (lifted number x) e y m, Fin.elim0, fun i => (server _ H (.inl i)).prove (keys i)⟩

variable {run : RandomizedAlgorithm (CommitOutput × H.Tape) → RandomizedAlgorithm (CommitOutput × H.Tape)}
attribute [local irreducible] drawSalts withWorkFallback in
set_option smartUnfolding false in
theorem prove_eq (x keys) (s : (making H x keys run).Lazy) (t u) : (above H F secrets run).prove keys ((x.1, s.1, s.2.1, s.2.2.1), x.2, s.2.2.2 0) t u =
    (fun r => (r.1, (x.1, r.2.1, r.2.2.1, r.2.2.2.1), x.2, r.2.2.2.2 0)) <$> (making H x keys run).turn (showing number A T) s ((showing number A T).move t) u := by
  obtain ⟨a, b, latest, r⟩ := s
  obtain (i | ⟨i, t⟩) | e := t <;> simp only [above, linkedProver, staggeredProver, showing, Making.turn, tied, map_bind, map_pure, bind_assoc, pure_bind, update_self] <;> rfl

theorem inOrder_map : ∀ {m} {α β : Fin m → Type} (f : ∀ i, α i → β i) (a : ∀ i, RandomizedAlgorithm (α i)), (inOrder fun i => f i <$> a i) = (fun x i => f i (x i)) <$> inOrder a
  | 0, _, _, _, _ => congrArg pure (Subsingleton.elim ..)
  | m + 1, _, _, f, a => by
    simp only [inOrder, inOrder_map (fun i => f i.succ), map_bind, bind_map_left, map_pure]
    refine bind_congr fun _ => bind_congr fun _ => congrArg pure (funext fun i => i.cases rfl fun _ => rfl)

attribute [local irreducible] released tied HonestProvers.startBatchProver in
theorem start_eq (x keys) : (fun y => ((showing number A T).see y.1, y.2)) <$> (below H F run).start keys ⟨lifted number x, trivial⟩ =
    (fun y => (y.1, both y.2)) <$> (making H x keys run).eager fun a => inOrder ((making H x keys run).first a) := by
  simp only [Deployed.eager, started, Making.eager, inOrder_map, map_bind, bind_map_left, map_pure, bind_assoc, pure_bind]
  refine bind_congr fun a => bind_congr fun g => ?_
  refine (pure_bind ..).trans (bind_congr fun m => bind_congr fun p => (pure_bind ..).trans (.trans (congrArg pure ?_) (pure_bind ..).symm))
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim ..))) (funext fun | .inl _ => rfl)
theorem start_above (x keys) : (above H F secrets run).start keys x = (fun a => ((), (x.1.1, a, fun _ => none, fun _ => none), x.1.2, none)) <$> H.draw := by
  obtain ⟨⟨_, _⟩, _⟩ := x
  simp only [above, linkedProver, staggeredProver, bind_assoc, pure_bind]; rfl
theorem prove_below (keys s i y u) : (below H F run).prove keys (both s) ⟨.inl i, y⟩ u = (fun r => (r.1, both (update s i r.2))) <$> (server _ H (.inl i)).prove (keys i) (s i) y u := by
  simp only [both_update]; rfl

theorem acts (x keys j h) : ((showing number A T).layer (Keys A)).Acts (Z := below H F run) (Z' := above H F secrets run) (fun _ _ u => some u) x ⟨lifted number x.1, trivial⟩ keys j h := by
  refine late_acts (showing number A T) (Z := below H F run) (Z' := above H F secrets run) (making H x.1 keys run) id (fun s => ((x.1.1, s.1, s.2.1, s.2.2.1), x.1.2, s.2.2.2 0)) (both (β := fun i => (H.provers i).Memory))
    (fun a => inOrder ((making H x.1 keys run).first a)) (fun a => firsts_inOrder _ h) ((congrArg _ (start_above ..)).trans (RandomizedAlgorithm.run_map ..))
    (fun _ _ _ => (congrArg _ (prove_eq ..)).trans (RandomizedAlgorithm.run_map ..)) ((RandomizedAlgorithm.run_map ..).symm.trans ((congrArg _ (start_eq ..)).trans (RandomizedAlgorithm.run_map ..)))
    (fun _ _ _ _ => (congrArg _ (prove_below ..)).trans (RandomizedAlgorithm.run_map ..)) ?_
  rintro l t u ok once m
  obtain ⟨t', old, e⟩ := List.mem_map.1 m
  obtain (_ | _) | _ := t
  iterate 2 obtain ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ := once
  obtain (_ | _) | _ := t' <;> cases e
  exact ok old

theorem admits (x) {l t u y} (ok : (above H F secrets run).Admits x l t u) (e : (showing number A T).pass t = some y) : (below H F run).Admits ⟨lifted number x.1, trivial⟩ (l.filterMap (showing number A T).pass) y u := by
    obtain (_ | ⟨i, t⟩) | _ := t <;> cases e
    refine ⟨(congrArg ((server _ H (.inl i)).Admits _ · t u) ?_).mp (ok.1 _ rfl), fun b m _ => ok.2 i b.1 b.2 (by rw [show t = _ from m]; rfl)⟩
    simp only [List.filterMap_filterMap]
    refine List.filterMap_congr fun t _ => ?_
    obtain (_ | ⟨j, t⟩) | _ := t <;> try rfl
    obtain rfl | d := eq_or_ne j i <;> simp [showing, Showing.pass, *]
theorem fair (x keys) {j} : ((showing number A T).layer (Keys A)).Fair (fun _ _ u => some u) keys ((above H F secrets run).Admits x) ((below H F run).Admits ⟨lifted number x.1, trivial⟩) j j (showing number A T).Inv :=
  (showing number A T).fair id le_rfl fun _ _ _ _ => admits H F secrets x

variable {H F secrets}
theorem under {q j} (session : (above H F secrets run).Session q j) {S U ε keys}
    (each : ∀ low : (below H F run).Session q j, low.secrets.1 = lifted number session.secrets.1 → Under U (low.real keys).run (ideal S low keys).run ε) :
    Under U (session.real keys).run (ideal (((showing number A T).layer _).simulator S) session keys).run ε := fun E => by
  let fine := fair (run := run) H F secrets session.secrets keys (j := j)
  have event {α β : Type} {p : PMF α} {q : PMF (β × α)} {P : α → Prop} {E : Set β} (e : p.map P = q.map (·.1 ∈ E)) : (q.map (·.1)).toOuterMeasure E = p.toOuterMeasure {a | P a} := by
    simpa only [PMF.toOuterMeasure_map_apply] using! (congrArg (PMF.toOuterMeasure · {won | won}) e).symm
  let play := Layer.play (Z := below H F run) session fine
  simp only [fun h => (congrArg (PMF.toOuterMeasure · E) (Layer.play_real (Z := below H F run) session fine (acts _ _ _ _ _ _ h))).trans (event (play.real_pad keys h E)),
    fun h => (congrArg (PMF.toOuterMeasure · E) (Layer.play_ideal (Z := below H F run) session fine S)).trans (event (play.ideal_pad S keys h E))]
  exact each (play.pad E).session rfl _

theorem beneath {q j} (session : (above H F secrets).Session q j) (keys h) : ∀ v ∈ ((session.real keys).run h).support,
    ∃ low : (below H F).Session q j, low.secrets = ⟨lifted number session.secrets.1, trivial⟩ ∧ ∃ w ∈ ((low.real keys).run h).support, let own i := w.key.1 (.inl i)
      (∀ i a, (.inl (.inl i), a) ∈ v.proofs → a = (own i, (own i).2, [])) ∧ (∀ i t c a, (.inl (.inr ⟨i, t⟩), c, a) ∈ v.proofs → c = own i ∧ (⟨.inl i, t⟩, a) ∈ w.proofs) ∧
      ∀ e a, (.inr e, a) ∈ v.proofs → a = (own e, (w.key.2.1 e).2) := fun v m => by
  obtain ⟨low, e, w, seen, -, -, -, _, rfl, l, a, b, c⟩ := Layer.beneath session (fair H F secrets session.secrets keys) (acts ..) v m
  refine ⟨low, e, w, seen, ?_⟩
  rw [a, b]
  refine ⟨fun _ _ m => ?_, fun _ _ _ _ m => ?_, fun _ _ m => ?_⟩
  · obtain ⟨⟨_, _⟩, -, ⟨⟩⟩ := List.mem_map.1 m; rfl
  · obtain ⟨⟨_, _ | _⟩, u, ⟨⟩⟩ := List.mem_map.1 m
    exacts [(nomatch c _ u), ⟨rfl, List.mem_filterMap.2 ⟨_, u, rfl⟩⟩]
  · obtain ⟨⟨_, _⟩, -, ⟨⟩⟩ := List.mem_map.1 m; rfl

/-- What a view shows. -/
def Passes {n} {P T : Fin (n + 1) → HolographicProtocol} {κ : Type} (number : Fin (n + 1) → Bool → κ) (place : ∀ i, (T i).BatchLayout) (x : (∀ i, (P i).Secrets) × (T 0).Safeguard) (hash : Hash) (keys : ∀ i, (P i).Keys)
    (proofs : List (((Fin (n + 1) ⊕ Σ i, DisclosedStep (P i)) ⊕ Fin (n + 1)) × Publication × StepAnswer)) : Prop :=
  ∃ (published : _ → Publication) (C C' : κ → Commitment) (randomness : _), ∀ i, let own := (published i).1; let strings := (published i).2
    (own, strings.safeguardCommitment) = (C (number i false), C' (number i true)) ∧ (strings.weights.key, strings.safeguard.key) = (keys i).commitKeys ∧
    ((P i).checkPublished (own, strings.safeguardCommitment) strings).evaluate hash = true ∧ (∀ a, (.inl (.inl i), a) ∈ proofs → a = (published i, strings, [])) ∧
    (∀ step shown answer, (.inl (.inr ⟨i, step⟩), shown, answer) ∈ proofs → shown = published i) ∧
    (P i).DisclosedPass (x.1 i) hash (keys i).commitKeys (keys i).indexKey
      { key := published i, proofs := proofs.filterMap fun (step, _, answer) => (step.getLeft?.bind (·.getRight?)).bind fun ⟨j, step⟩ => if h : j = i then some (h ▸ step, answer) else none } ∧
    ∀ a, (.inr i, a) ∈ proofs → ∃ strings client opening, a = (published i, strings, [(client, opening)]) ∧
      (decides ((T i).checkAll own (((T 0).commitSafeguard x.2 randomness).evaluate hash) emptyRequest (place i, {}, { strings with slotString := client }) opening)).evaluate hash = true

attribute [local irreducible] decides HolographicProtocol.checkAll HolographicProtocol.commitSafeguard HolographicProtocol.checkPublished DeterministicAlgorithm.evaluate in
/-- **Completeness**, if the parts start well. -/
theorem serves {hash q j} (session : (above H F secrets).Session q j) {Good : ∀ i, ((whole number A T).iop i).BatchLayout → List (List Token × List Token) → Prop} {x} (same : lifted number session.secrets.1 = x) :
    (∀ i p r, let I := (A i).translated; let y := x.own i; (A i).IsValid (I.weights y.1) (I.safeguard y.2) r ∧ I.iop.WellFormed (0 :: r.prompt) r.output →
      I.iop.Allows p (r.score :: r.prompt) ∧ I.iop.ValidOutput y.1 (r.score :: r.prompt) r.output ∧ r.bits = I.iop.bits p y.1 y.2 (r.score :: r.prompt) r.output) →
    (∀ l y (u : List ProofRequest), (eager H .univ (able H F)).Admits ⟨x, trivial⟩ l y u → ∀ b ∈ y.2, Good y.1 b.1 (u.map fun r => (r.score :: r.prompt, r.output))) →
    (∀ keys, ∀ y ∈ (((eager H .univ (able H F)).start keys ⟨x, trivial⟩).run hash).support, Begins x hash y.1 ∧ ∀ i, Ready (H.provers i) (x.own i) hash (Good i) (y.1.1 i) (y.2 i)) →
    let keys i := keysAt (iop A i) hash; ∀ view ∈ ((session.real keys).run hash).support, Passes number H.batchLayout session.secrets.1 hash keys view.proofs := by
  subst same; intro valid good start keys view seen
  let x := lifted number session.secrets.1
  let z := whole number A T; let all i := keysAt (z.iop i) hash
  obtain ⟨low, e, w, seen, starts, turns, ties⟩ := beneath session keys hash view seen
  obtain ⟨low, e, seen⟩ : ∃ low : (eager H .univ (able H F)).Session q j, low.secrets = ⟨x, trivial⟩ ∧ w ∈ ((low.real all).run hash).support :=
    ⟨{ low with }, e, by rw [show all = both keys from funext fun | .inl _ => rfl]; exact seen⟩
  obtain ⟨⟨_, ⟨⟨C, M, a, b, c⟩, first⟩, inv⟩, each⟩ := real_keeps low (Inv := fun key s => (Begins x hash key ∧ ∀ i, ((key.1 i).2.weights.key, (key.1 i).2.safeguard.key) = (all i).1 ∧
      ((z.iop i).checkPublished ((key.1 i).1, (key.1 i).2.safeguardCommitment) (key.1 i).2).evaluate hash = true) ∧ ∀ i, Ready (H.provers i) (x.own i) hash (Good i) (key.1 i) (s i))
    (Good := fun key y π => Served (z.iop y.1) hash (all y.1).1 (fun p => ((all y.1).2 p).2.2) (key.1 y.1) (up y.2) (π.1, π.2, [])) (e ▸ fun y m => ⟨⟨(start all y m).1, fun i => ready_first ((start all y m).2 i) (start_same (keys := all) y m i)⟩, (start all y m).2⟩) (by
      rintro key earlier ⟨i, turn⟩ u s fair ⟨one, inv⟩ r mr
      rw [e] at fair
      obtain ⟨y, my, mr⟩ := Serves.mem_bind.1 mr
      obtain rfl := Serves.mem_pure.1 mr
      obtain ⟨a, b⟩ := ready_turn (secrets := .univ) (x := ⟨x.own i, trivial⟩) (valid i) fair.1 (good _ _ _ fair) (inv i) y my
      refine ⟨a, one, fun j => ?_⟩
      by_cases e : j = i
      · subst e; dsimp only; rw [update_self]; exact b
      · dsimp only; rw [update_of_ne e]; exact inv j) w seen
  obtain ⟨ρ, b⟩ := b 0
  refine ⟨(w.key.1 <| .inl ·), C, C, ρ, fun i => ⟨Prod.ext (a i).1 (a i).2, (first (.inl i)).1, (first (.inl i)).2, starts i, fun _ _ _ m => (turns i _ _ _ m).1, ⟨(inv (.inl i)).opens, fun turn strings own m => ?_⟩, fun _ m => ?_⟩⟩
  · obtain ⟨⟨(_ | ⟨j, t⟩) | _, _, π⟩, m, e⟩ := List.mem_filterMap.1 m <;> try cases e
    obtain ⟨rfl, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 e
    have k := each _ _ (turns _ _ _ _ m).2
    unfold Served at k
    obtain _ | ⟨_, _⟩ := t; exacts [k, ⟨k.1, k.2.1, k.2.2.1⟩]
  · obtain ⟨u, client, opening, v, yes⟩ := c i
    rw [u, b] at yes
    exact ⟨(w.key.2.1 i).2.1, client, opening, (ties i _ m).trans (Prod.ext rfl (Prod.ext rfl v)), yes _⟩
end Proofs.Linked
