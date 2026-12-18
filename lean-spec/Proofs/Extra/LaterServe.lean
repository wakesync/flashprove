-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.CanHold
import Proofs.Extra.LaterTurns
import Proofs.Goals.ExtraLater

/-! The counting service serves. -/

set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical Proofs.Conditions
namespace Proofs.Later
open Statements Proofs.Serves Proofs.Prover Proofs.Own Proofs.Front Proofs.Core Proofs.Core.Serve Proofs.Keys DeterministicAlgorithm

/-- An invariant of the proofs so far and the state holds of each outcome. -/
theorem outcome_keeps {Keys K X Pf : Type} {Z : StatefulProver Keys K X Pf} {x keys hash} {Inv : K → List (X × Pf) → Z.State → Prop}
    (start : ∀ s ∈ ((Z.start keys x).run hash).support, Inv s.1 [] s.2)
    (keeps : ∀ key l y u s, Z.Admits x (l.map (·.1)) y u → Inv key l s → ∀ r ∈ ((Z.prove keys s y u).run hash).support, Inv key (l ++ [(y, r.1)]) r.2) {key l}
    (m : (key, l) ∈ Z.possibleRuns hash keys x) : ∃ s, Inv key l s := by
  obtain ⟨n, k, session, rfl, view, m, ⟨⟩⟩ := m
  have steps (V : InstanceVerifier X Pf) : ∀ k (view : InstanceView K X Pf) s, Inv view.key view.proofs s →
      ∀ last ∈ ((V.steps (.sample · .done) (fun s input => .query input fun a => .done (a, s)) (Z.prove keys) session.environment k view s).run hash).support,
        ∃ s, Inv last.key last.proofs s := by
    induction V with
    | stop => intro k view s inv last m; obtain rfl := mem_pure.1 m; exact ⟨_, inv⟩
    | query input next ih =>
      intro k view s inv last m
      obtain ⟨x, mx, m⟩ := mem_bind.1 m
      obtain rfl : x = (hash input, s) := (PMF.mem_support_pure_iff ..).1 mx
      exact ih _ k _ s (by exact inv) last m
    | sample bound next ih =>
      intro k view s inv last m
      obtain ⟨x, -, m⟩ := mem_bind.1 m
      exact ih x k _ s (by exact inv) last m
    | requestProof next ih =>
      intro k view s inv last m
      cases k with
      | zero => obtain rfl := mem_pure.1 m; exact ⟨_, inv⟩
      | succ k =>
        rw [InstanceVerifier.steps] at m
        rcases e : session.environment view with _ | ⟨x, u⟩ <;> rw [e] at m
        · obtain rfl := mem_pure.1 m; exact ⟨_, inv⟩
        obtain ⟨r, mr, m⟩ := mem_bind.1 m
        exact ih x r.1 k { view with proofs := view.proofs ++ [(x, r.1)] } r.2 (keeps _ _ x u s (session.fair view x u e) inv r mr) last m
  obtain ⟨s, ms, m⟩ := mem_bind.1 m
  exact steps _ _ { key := s.1 } _ (start s ms) view m

theorem admits_map {α β : Type} {bound : ChosenProofBound} (f : α → β) (l : List (Option α)) (y) : bound.Admits (l.map (Option.map f)) (y.map f) ↔ bound.Admits l y := by
  obtain _ | y := y <;> refine iff_of_eq (congrArg (· < _) ?_)
  · simp [List.countP_map, Function.comp_def]
  · simp [List.rtakeWhile, ← List.map_reverse, List.takeWhile_map, Function.comp_def]

section
variable {P : HolographicProtocol} (x : P.Secrets) (hash : Hash) (key : Commitment × ProofStrings)
abbrev lax (P : HolographicProtocol) : HolographicProtocol := { P with Allows _ _ := True }
theorem lax_all {h C C' r} {π : P.Proof} {opening} (a : π.2.2.safeguardCommitment = C') (b : (P.verify C (r.score :: r.prompt) r.output π).evaluate h = true)
    (c : (P.readOpenings (C, C') π [opening] false).evaluate h (slotNumber π.2.2.slotString) = some r.bits) : (decides ((lax P).checkAll C C' r π opening)).evaluate h = true :=
  (checkAll_reads (P := lax P)).2 ⟨trivial, a, b, c⟩
abbrev keyAt (p : P.BatchLayout) : IndexKey := (P.indexer.evaluate (ruledHash hash) p).key
abbrev Call (P : HolographicProtocol) := BatchInstruction P × Option (StepAnswer × Bytes)
def turnsOf (l : List (Call P)) := l.filterMap fun (call, answer) => call.getLeft?.map (·, answer.map (·.1.1))

/-- What is logged of a turn passes its checks. -/
def Kept (named : ℕ → List ProofRequest) (turn : Option (P.BatchLayout × ℕ)) (a : StepAnswer) : Prop :=
  Served P hash (P.commitKeys (ruledHash hash)) (keyAt hash) key (turn.map (·.1, [], [])) (a.1, [], []) ∧
  ∀ p name, turn = some (p, name) → ∀ slot r, (named name)[slot]? = some r → P.ValidOutput x.1 (r.score :: r.prompt) r.output → r.bits = P.bits p x.1 x.2 (r.score :: r.prompt) r.output →
    ∃ o ∈ a.2[slot]?, (decides (P.checkWithoutMessages key.1 key.2.safeguardCommitment ⟨slot, r.bits, o.2⟩ (p, keyAt hash p, a.1))).evaluate hash = true ∧ slotNumber o.1 = slot ∧
      (decides ((lax P).checkAll key.1 key.2.safeguardCommitment r (p, keyAt hash p, { a.1 with slotString := o.1 }) o.2)).evaluate hash = true

/-- An answered call passes, apart from the list of scores. -/
def Good : Call P → Prop
  | (_, none) => True
  | (.inl turn, some (a, _)) => Served P hash (P.commitKeys (ruledHash hash)) (keyAt hash) key (turn.map (·.1, [], [])) (a.1, a.2, [])
  | (.inr (_, p, slot, r), some (a, _)) => Served (lax P) hash (P.commitKeys (ruledHash hash)) (keyAt (P := P) hash) key (some (p, [(slot, r)], [])) (a.1, a.2, []) ∧
    ∃ o, a.2 = [o] ∧ (decides (P.checkWithoutMessages key.1 key.2.safeguardCommitment ⟨slot, r.bits, o.2⟩ (p, keyAt hash p, a.1))).evaluate hash = true

variable {H : HonestProvers P} (bound : ChosenProofBound)
structure Inv (named : ℕ → List ProofRequest) (calls : List (Call P)) (τ : (ℕ → List ProofRequest) × H.Memory × List (Option (Option P.BatchLayout × StepAnswer))) : Prop where
  same : τ.1 = named
  ready : Ready H x hash key τ.2.1
  log : ∃ l : List (Option (P.BatchLayout × ℕ) × Option StepAnswer), turnsOf calls = l.map (Prod.map id (Option.map (·.1))) ∧ τ.2.2 = l.map (fun z => z.2.map (z.1.map (·.1), ·)) ∧
    ∀ z ∈ l, ∀ a ∈ z.2, Kept x hash key named z.1 a
  counts : ∀ i turn strings, (turnsOf calls)[i]? = some (turn, strings) → (strings.isSome ↔ bound.Admits ((((turnsOf calls).take i).filter (·.2.isSome)).map (·.1)) turn)
  shows : ∀ i shown answer, (.inr (i, shown), answer) ∈ calls → (turnsOf calls)[i]?.map (·.2) = some (answer.map (·.1.1))
  good : ∀ y ∈ calls, Good hash key y

variable {x hash key bound}
theorem served_eq {α β γ : Type} (l : List (Option (α × ℕ) × Option (β × γ))) : (l.map fun z => z.2.map (z.1.map (·.1), ·)).reduceOption.map (·.1) =
    (((l.map (Prod.map id (Option.map (·.1)))).filter (·.2.isSome)).map (·.1)).map (Option.map (·.1)) := by
  induction l with
  | nil => rfl
  | cons z l ih => obtain ⟨_, _ | _⟩ := z <;> simpa using ih

theorem Inv.turn {named calls memory memory' log y} {a : Option StepAnswer} {answer : Option (StepAnswer × Bytes)} (k : Inv x hash key (H := H) bound named calls (named, memory, log))
    (ready : Ready H x hash key memory') (some : answer.map (·.1.1) = a.map (·.1)) (allowed : a.isSome ↔ bound.Admits (log.reduceOption.map (·.1)) (y.map (·.1)))
    (kept : ∀ b ∈ a, Kept x hash key named y b) (good : Good hash key (.inl y, answer)) :
    Inv x hash key bound named (calls ++ [(.inl y, answer)]) (named, memory', log ++ [a.map (y.map (·.1), ·)]) := by
  obtain ⟨l, turns, ⟨⟩, each⟩ := k.log
  have e : turnsOf (calls ++ [(.inl y, answer)]) = turnsOf calls ++ [(y, a.map (·.1))] := by simp [turnsOf, some]
  refine ⟨rfl, ready, ⟨l ++ [(y, a)], by simp [e, turns], by simp, List.forall_mem_append.2 ⟨each, List.forall_mem_singleton.2 kept⟩⟩, fun i turn b m => ?_, fun i shown b m => ?_,
    List.forall_mem_append.2 ⟨k.good, List.forall_mem_singleton.2 good⟩⟩ <;> rw [e] at *
  · obtain lt | ge := lt_or_ge i (turnsOf calls).length
    · rw [List.getElem?_append_left lt] at m
      rw [List.take_append_of_le_length lt.le]; exact k.counts _ _ _ m
    · obtain rfl : i = (turnsOf calls).length := by have := (List.getElem?_eq_some_iff.1 m).1; simp at this; omega
      rw [List.getElem?_concat_length] at m; cases m
      rw [List.take_left', Option.isSome_map, allowed, served_eq, admits_map, turns]; rfl
  · have := k.shows i shown b ((List.mem_append.1 m).resolve_right (by simp))
    obtain ⟨_, u, -⟩ := Option.map_eq_some_iff.1 this
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1]
end

variable {I : KeyedIOP ProverDescription} {IsValid} {H : HonestProvers I.iop} {bound own t hash}

attribute [local irreducible] drawSalts withWorkFallback HonestProvers.startBatchProver in
theorem inv_start {keys} {x : (I.boundEnforcingProver IsValid H bound own t).Secrets} (ready : ∀ s ∈ ((H.startBatchProver x.1.1).run hash).support, Ready H x.1.1 hash s.1 s.2) :
    ∀ s ∈ (((I.boundEnforcingProver IsValid H bound own t).start keys x).run hash).support, Inv x.1.1 hash s.1 bound x.2 [] s.2 := by
  intro s m
  obtain ⟨a, u, m⟩ := mem_bind.1 m
  obtain rfl := mem_pure.1 m
  exact ⟨rfl, ready a u, ⟨[], rfl, rfl, nofun⟩, nofun, nofun, nofun⟩

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.verify in
theorem kept_turn (slots : ∀ p, I.iop.maxBatchSize p ≤ 2 ^ 32) {x : I.iop.Secrets} {named : ℕ → List ProofRequest} {y : Option (I.iop.BatchLayout × ℕ)} {keys : I.iop.Keys} {key b s blank} (made : ∀ p, (keys.2 p).1.2 = I.iop.indexer.evaluate (ruledHash hash) p)
    (admitted : ∀ p name, y = some (p, name) → I.iop.Admitted p ((named name).map fun r : ProofRequest => ⟨r.prompt, r.output, 0⟩)) (inv : Ready H x hash key s) :
    ∀ r ∈ (((I.batchProver IsValid H b own).prove keys s ((y.map (·.1)).map fun p => (p, (List.range (I.iop.maxBatchSize p)).map (·, blank))) (y.elim [] (named ·.2) :)).run hash).support,
      Kept x hash key named y r.1 ∧ Ready H x hash key r.2 := by
  obtain ⟨z, ⟨ρ, salts⟩, ρ', releases, published⟩ := s
  obtain rfl : z = x := inv.own
  intro r m
  obtain _ | ⟨p, name⟩ := y
  · obtain ⟨τ, mτ, m⟩ := mem_bind.1 m
    obtain ⟨fresh, mf, m⟩ := mem_bind.1 m
    obtain ⟨later, ml, m⟩ := mem_bind.1 m
    obtain rfl := mem_pure.1 m
    have k := inv.renewable (τ, fresh) (mem_salted.2 ⟨mτ, mf⟩) later (mem_ruled.1 ml)
    refine ⟨⟨⟨inv.keys, rfl, rfl, ?_⟩, nofun⟩, rfl, inv.opens, inv.keys, k, inv.renewable, inv.some⟩
    obtain ⟨p, empty, some⟩ := inv.some
    obtain ⟨a, b⟩ := Keyed.files_pass (texts := []) some empty k
    obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a
    obtain ⟨_, b⟩ := Option.isSome_iff_exists.1 b
    dsimp only at a b
    simp only [Steps.evaluate_decides, Check.at_bind, Check.at_liftM, Option.bind_some, a, b, Check.at_pure, Option.isSome_some]
  obtain ⟨τ, mτ, m⟩ := mem_bind.1 m
  obtain ⟨fresh, mf, m⟩ := mem_bind.1 m
  obtain ⟨batch, mb, m⟩ := mem_bind.1 m
  obtain rfl := mem_pure.1 m
  have pass := inv.honours p ((named name).map fun r : ProofRequest => (r.score :: r.prompt, r.output)) (by rw [admittedTexts, List.map_map]; exact admitted _ _ rfl) (τ, fresh) (mem_salted.2 ⟨mτ, mf⟩)
  have named' i : (batch.2 i).2.take 4 = ((batch.2 i).1.drop 1).take 4 := by rw [mem_ruled.1 mb, Steps.evidence_slot, proveBatch_slot]
  have seat i : ((batch.2 i).1.drop 1).take 4 = littleEndian 4 i := by rw [mem_ruled.1 mb, proveBatch_slot]
  dsimp only [Option.elim, HolographicProtocol.Keys.index] at pass mb
  rw [made] at mb
  rw [← mem_ruled.1 mb] at pass
  refine ⟨⟨⟨inv.keys, pass.same, .nil, .nil⟩, ?_⟩, inv⟩
  rintro _ _ ⟨⟩ i r at' v bits
  have t := (List.getElem?_map (f := fun r : ProofRequest => (r.score :: r.prompt, r.output))).trans (congrArg _ at')
  have lt := (List.getElem?_eq_some_iff.1 t).1.trans_le pass.few
  have one := read_one (List.mem_map.2 ⟨i, List.mem_range.2 lt, rfl⟩) (congrArg number (named' i)) (pass.verdict i _ t v)
  refine ⟨batch.2 i, by simp [lt], Statements.checkWithoutTexts_iff.2 ?_, Proofs.Core.Serve.seated pass lt (seat i), lax_all pass.same (pass.accepts i _ t v) (bits ▸ one)⟩
  rw [seat, number_four (lt.trans_le (slots p))] at one
  exact bits ▸ one

attribute [local irreducible] withWorkFallback Served in
theorem inv_step (slots : ∀ p, I.iop.maxBatchSize p ≤ 2 ^ 32) {x : (I.boundEnforcingProver IsValid H bound own t).Secrets} {keys : I.iop.Keys} (made : ∀ p, (keys.2 p).1.2 = I.iop.indexer.evaluate (ruledHash hash) p)
    (valid : ∀ p r, I.iop.WellFormed (0 :: r.prompt) r.output → IsValid (I.weights x.1.1.1) (I.safeguard x.1.1.2) r →
      I.iop.ValidOutput x.1.1.1 (r.score :: r.prompt) r.output ∧ r.bits = I.iop.bits p x.1.1.1 x.1.1.2 (r.score :: r.prompt) r.output)
    (key) (l : List (Call I.iop)) (y u s) (ok : (I.boundEnforcingProver IsValid H bound own t).Admits x (l.map (·.1)) y u) (inv : Inv x.1.1 hash key bound x.2 l s) :
    ∀ r ∈ (((I.boundEnforcingProver IsValid H bound own t).prove keys s y u).run hash).support, Inv x.1.1 hash key bound x.2 (l ++ [(y, r.1)]) r.2 := by
  obtain ⟨x, named⟩ := x
  obtain ⟨_, memory, log⟩ := s
  obtain ⟨⟩ := inv.same
  intro r m
  obtain y | ⟨n, p, slot, q⟩ := y
  · by_cases allowed : bound.Admits (log.reduceOption.map (·.1)) (y.map (·.1))
    · simp only [KeyedIOP.boundEnforcingProver, if_pos allowed] at m
      obtain ⟨a, ma, m⟩ := mem_bind.1 m
      obtain ⟨e, -, m⟩ := mem_bind.1 m
      obtain rfl := mem_pure.1 m
      obtain ⟨kept, ready⟩ := kept_turn slots made (by rintro p name rfl; exact (ok.2.2.2 p [] rfl).1) inv.ready a ma
      exact inv.turn (a := some a.1) ready rfl (iff_of_true rfl allowed) (by rintro _ ⟨⟩; exact kept) kept.1
    · simp only [KeyedIOP.boundEnforcingProver, if_neg allowed] at m
      obtain rfl := mem_pure.1 m
      exact inv.turn (a := none) inv.ready rfl (iff_of_false nofun allowed) nofun trivial
  obtain rfl := mem_pure.1 m
  obtain ⟨name, at', ok⟩ := ok
  obtain ⟨-, all, here⟩ := ok.2.2 p _ rfl
  obtain ⟨placed, formed⟩ := here _ _ (.head _)
  obtain ⟨v, bits⟩ := valid p q formed ((if_pos formed).mp (all q (List.mem_of_getElem? placed)))
  obtain ⟨L, turns, ⟨⟩, each⟩ := inv.log
  have e answer : turnsOf (l ++ [(.inr (n, p, slot, q), answer)]) = turnsOf l := by simp [turnsOf]
  have left : (l.map (·.1)).filterMap Sum.getLeft? = L.map (·.1) := by
    have := congrArg (List.map (·.1)) turns
    rw [List.map_map, turnsOf, List.map_filterMap] at this
    rw [List.filterMap_map]
    exact (List.filterMap_congr fun | (.inl _, _), _ => rfl | (.inr _, _), _ => rfl).trans this
  rw [left, List.getElem?_map] at at'
  obtain ⟨⟨_, a⟩, z, ⟨⟩⟩ := Option.map_eq_some_iff.1 at'
  refine ⟨rfl, inv.ready, ⟨L, (e _).trans turns, rfl, each⟩, e _ ▸ inv.counts, fun i shown b m => ?_, List.forall_mem_append.2 ⟨inv.good, List.forall_mem_singleton.2 ?_⟩⟩
  · rw [e]
    obtain m | m := List.mem_append.1 m; · exact inv.shows _ _ _ m
    cases List.mem_singleton.1 m
    simp [turns, z, Function.comp_def]
  · simp only [List.getElem?_map, z, Option.map_some, Option.join_some]
    obtain _ | a := a; · trivial
    obtain ⟨first, more⟩ := each _ (List.mem_of_getElem? z) a rfl
    obtain ⟨o, u, bare, pass⟩ := more p name rfl slot q placed v bits
    refine ⟨?_, o, congrArg Option.toList u, bare⟩
    unfold Served at first ⊢
    rw [show a.2[slot]? = some o from u]
    exact ⟨first.1, first.2.1, .cons pass .nil, .nil⟩

attribute [local irreducible] drawSalts withWorkFallback in
theorem counting_bound {links : Prop} (c : Cheap H links) (l : links) : (I.boundEnforcingProver IsValid H bound own t).QueryBound (2 ^ 66) (2 ^ 55) := by
  refine ⟨fun _ x => bound_before (bound_mono (Extra.Hold.start_few c x.1.1 id) (by norm_num)) fun _ => bound_pure .., ?_⟩
  rintro keys ⟨named, ⟨x, ⟨ρ, salts⟩, ρ', releases, published⟩, log⟩ (y | y) u
  swap; · exact bound_pure ..
  dsimp only [KeyedIOP.boundEnforcingProver]
  split; swap; · exact bound_pure ..
  refine bound_mono (Few.bound (n := 2 ^ 53 + 2 + (2 ^ 48 + 0)) (Q := fun _ => True) (Few.bind (m := 2 ^ 53 + 2) (n := 2 ^ 48 + 0) (Q := fun a => a.1.2.length ≤ 2 ^ 48) ?_ fun a len => Few.bind (Q := fun _ => True) (Costs.out ?_) fun _ _ => .pure trivial)) (by norm_num)
  · obtain _ | ⟨p, name⟩ := y <;> dsimp only [KeyedIOP.batchProver, Option.map]
    · exact .after c.linkTape fun _ => .after (bound_salts _) fun _ => Few.bind (n := 0) ((c.releaseCosts _ _ _ _ _ fun _ => l).1.mono (n := 2 ^ 53 + 2) (by norm_num) fun _ => id) fun _ _ => .pure (by simp)
    · exact .after (c.batchTape _) fun _ => .after (bound_salts _) fun _ => (c.batchCosts ..).1.bind (n := 0) fun _ _ => .pure (by simpa using c.slots p)
  · refine (Costs.mapM (n := 1) (Q := fun _ => True) (fun _ => ?_) _).any ((one_mul _).trans_le len)
    exact (costs_tagged 24).step le_rfl fun _ _ _ _ => .pure trivial

/-- The invariant holds in each outcome of a specified counting service. -/
theorem counting_inv [KL.Final.Intake] (pp : BatchProverParameters flashProveChecker flashProveTranslator) (test) : ∀ I, I = pp.translated → ∀ secrets, ∀ x ∈ I.provers pp.proverDescription secrets, ∀ t,
    let Z := I.boundEnforcingProver pp.onTensors.IsCorrectlyScored x.1 pp.chosen secrets t
    Z.QueryBound (2 ^ 66) (2 ^ 55) ∧ ∀ hash, ∀ keys ∈ (I.forSpec pp.onTensors test).index.evaluate hash, ∀ z : Z.Secrets,
      (∀ s ∈ ((Z.start keys z).run hash).support, Inv z.1.1 hash s.1 pp.chosen z.2 [] s.2) ∧ ∀ key l y u s, Z.Admits z (l.map (·.1)) y u → Inv z.1.1 hash key pp.chosen z.2 l s →
        ∀ r ∈ ((Z.prove keys s y u).run hash).support, Inv z.1.1 hash key pp.chosen z.2 (l ++ [(y, r.1)]) r.2 := by
  obtain ⟨V, chosen, tells⟩ := reads pp.toSeparatedParameters
  have allows := renews chosen.is pp.proverPasses pp.covered.1.1 pp.covered.1.2
  rw [show pp.translated = _ from chosen.interpret pp.separators]
  rintro _ rfl secrets _ ⟨s, d, rfl⟩ t
  have linked : KL.Klv.honestLinks (V.contents 0).schedules (s.description 0) := by rw [d]; exact allows.1
  refine ⟨counting_bound (Proofs.Framing.cheap_framed s.tables (first := fun _ => false) s.accepted s.alone s.scoresToTry _) linked, fun hash keys made z => ?_⟩
  obtain ⟨-, rfl⟩ := Honest.keys_eq made
  have pass := labelled_pass s pp.separators z.1.2 linked
  exact ⟨inv_start (I := interp pp.description V pp.separators) (ready_start (f := id) pass.1 pass.2.1 pass.2.2 fun _ => id),
    inv_step (I := interp pp.description V pp.separators) (fun p => (KL.Final.Proof.checked (V.rooms.setup p.1).accepted).2.2.le) (fun _ => rfl) fun p r f => (true_iff tells p _ _ f)⟩

end Proofs.Later
open Statements Proofs.Core Proofs.Later

theorem Proved.boundEnforcingProversAreComplete [KL.Final.Intake] : delta% Statements.Goal.boundEnforcingProversAreComplete := by
  intro pp
  refine fun secrets x m t => ⟨(counting_inv pp (pure true) _ rfl secrets x m t).1, fun hash keys made own named published calls out => ?_⟩
  obtain ⟨a, b⟩ := (counting_inv pp (pure true) _ rfl secrets x m t).2 hash keys made (own, named)
  obtain ⟨s, inv⟩ := outcome_keeps (Inv := fun key l s => Inv own.1 hash key pp.chosen named l s) a b out
  obtain ⟨-, rfl⟩ := Honest.keys_eq (I := pp.translated) (spec := pp.onTensors) (test := pure true) made
  refine ⟨inv.counts, inv.shows, inv.ready.opens, fun turn strings mine u => ?_⟩
  obtain ⟨⟨call, _ | ⟨a, _⟩⟩, v, e⟩ := List.mem_filterMap.1 u
  · cases call <;> cases e
  have good := inv.good _ v
  obtain (_ | ⟨p, name⟩) | ⟨n, p, slot, r⟩ := call
  · cases e; exact good
  · cases e; exact ⟨good.1, good.2.1, List.forall₂_nil_left_iff.2 (List.forall₂_nil_left_iff.1 good.2.2.1)⟩
  · cases e; exact ⟨good.1.1, good.1.2.1, good.1.2.2.1⟩
