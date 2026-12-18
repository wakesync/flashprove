-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Complete
import Proofs.Front.Services
import Proofs.Goals.Batches

open scoped Proofs.Conditions

/-! A service serves its clients, turn by turn. -/

noncomputable section
open scoped Classical
namespace Proofs.Core.Serve
open Statements Proofs.Serves Proofs.Prover Proofs.Own Proofs.Front DeterministicAlgorithm

/-- A property of each proof that the prover's state keeps holds of all proofs in a real run. -/
theorem real_keeps {Keys K X Pf : Type} {Z : StatefulProver Keys K X Pf} {n k} (session : Z.Session n k) {keys hash} {Inv : K → Z.State → Prop} {Good : K → X → Pf → Prop}
    (start : ∀ s ∈ ((Z.start keys session.secrets).run hash).support, Inv s.1 s.2)
    (keeps : ∀ key earlier x u s, Z.Admits session.secrets earlier x u → Inv key s → ∀ r ∈ ((Z.prove keys s x u).run hash).support, Good key x r.1 ∧ Inv key r.2) :
    ∀ view ∈ ((session.real keys).run hash).support, (∃ s, Inv view.key s) ∧ ∀ x π, (x, π) ∈ view.proofs → Good view.key x π := by
  have steps (V : InstanceVerifier X Pf) : ∀ k (view : InstanceView K X Pf) s, Inv view.key s → (∀ x π, (x, π) ∈ view.proofs → Good view.key x π) →
      ∀ last ∈ ((V.steps (.sample · .done) (fun s input => .query input fun a => .done (a, s)) (Z.prove keys) session.environment k view s).run hash).support,
        (∃ s, Inv last.key s) ∧ ∀ x π, (x, π) ∈ last.proofs → Good last.key x π := by
    induction V with
    | stop => intro k view s inv all last m; obtain rfl := mem_pure.1 m; exact ⟨⟨_, inv⟩, all⟩
    | query input next ih =>
      intro k view s inv all last m
      obtain ⟨x, mx, m⟩ := mem_bind.1 m
      obtain rfl : x = (hash input, s) := (PMF.mem_support_pure_iff ..).1 mx
      exact ih _ k _ s (by exact inv) (by exact all) last m
    | sample bound next ih =>
      intro k view s inv all last m
      obtain ⟨x, -, m⟩ := mem_bind.1 m
      exact ih x k _ s (by exact inv) (by exact all) last m
    | requestProof next ih =>
      intro k view s inv all last m
      cases k with
      | zero => obtain rfl := mem_pure.1 m; exact ⟨⟨_, inv⟩, all⟩
      | succ k =>
        rw [InstanceVerifier.steps] at m
        rcases e : session.environment view with _ | ⟨x, u⟩ <;> rw [e] at m
        · obtain rfl := mem_pure.1 m; exact ⟨⟨_, inv⟩, all⟩
        obtain ⟨r, mr, m⟩ := mem_bind.1 m
        obtain ⟨good, inv⟩ := keeps _ _ x u s (session.fair view x u e) inv r mr
        refine ih x r.1 k { view with proofs := view.proofs ++ [(x, r.1)] } r.2 inv (fun y π mem => ?_) last m
        obtain mem | mem := List.mem_append.1 mem
        · exact all _ _ mem
        · cases List.mem_singleton.1 mem; exact good
  intro view m
  obtain ⟨s, ms, m⟩ := mem_bind.1 m
  exact steps _ _ { key := s.1 } _ (start s ms) nofun view m

section
variable {P : HolographicProtocol} {H : HonestProvers P} {x : P.Secrets} {hash : Hash}

variable (H x hash) in
/-- What a service remembers lets each admitted turn pass. -/
structure Ready (key : Commitment × ProofStrings) (s : H.Memory) : Prop where
  own : s.1 = x
  opens : P.Opens x hash (key.1, key.2.safeguardCommitment)
  keys : (s.2.2.2.2.weights.key, s.2.2.2.2.safeguard.key) = P.commitKeys (ruledHash hash)
  honours : Honours H x (admittedTexts P.Admitted) hash (key.1, key.2.safeguardCommitment) s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1
  renewable : Renewable H x (admittedTexts P.Admitted) hash (key.1, key.2.safeguardCommitment) s.2.2.2.2 s.2.1.1 s.2.1.2
  some : ∃ p, P.Admitted p [] ∧ 0 < P.maxBatchSize p

theorem seated {C published p texts made i} (pass : Passes x hash C published p texts made) (lt : i < P.maxBatchSize p) {client : Bytes} (seat : (client.drop 1).take 4 = littleEndian 4 i) : slotNumber client = i := by
  obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (pass.reads i lt)
  rw [slotNumber, seat, number_four ((read_small e).2.trans_eq (by norm_num))]

variable (P hash) in
/-- What ServesOpen asks of one turn. -/
def Served (commitKeys : IndexKey × IndexKey) (index : P.BatchLayout → IndexKey) (key : Commitment × ProofStrings) (turn : OpenTurn P) (a : OpenAnswer) : Prop :=
  (a.1.weights.key, a.1.safeguard.key) = commitKeys ∧
    match turn with
    | none => a.1.weights.link.isSome ∧ a.1.safeguard.link.isSome ∧
        (decides (α := Unit) do
          let string ← P.drawString
          let _ ← P.weights.checkStrings false string key.1 a.1.weights
          let _ ← P.safeguard.checkStrings true string key.2.safeguardCommitment a.1.safeguard).evaluate hash
    | some (p, shown, opened) => a.1.safeguardCommitment = key.2.safeguardCommitment ∧ List.Forall₂ (fun (slot, r) (client, opening) =>
        slotNumber client = slot ∧
        (decides (P.checkAll key.1 key.2.safeguardCommitment r (p, index p, { a.1 with slotString := client }) opening)).evaluate hash) shown a.2.1 ∧
      List.Forall₂ (fun (slot, bits) opening => (decides (P.checkWithoutMessages key.1 key.2.safeguardCommitment ⟨slot, bits, opening⟩ (p, index p, a.1))).evaluate hash) opened a.2.2

theorem serves {commitKeys index} {view : InstanceView _ (OpenTurn P) OpenAnswer} (opens : P.Opens x hash (view.key.1, view.key.2.safeguardCommitment))
    (each : ∀ turn a, (turn, a) ∈ view.proofs → Served P hash commitKeys index view.key turn a) : P.ServesOpen x hash commitKeys index view :=
  ⟨opens, fun turn strings own openings m => by have := each turn _ m; rcases turn with _ | ⟨_, _, _⟩ <;> exact this⟩

attribute [local irreducible] drawSalts withWorkFallback

/-- The start, with any function that keeps tape and salts among those that can be drawn. -/
theorem ready_start (pass : BatchesPass H x (admittedTexts P.Admitted)) (anew : RenewalsPass H x (admittedTexts P.Admitted)) (some : ∃ p, P.Admitted p [] ∧ 0 < P.maxBatchSize p) {f}
    (drawn : ∀ a ∈ (salted H.sampleTape 32 hash).support, f a ∈ (salted H.sampleTape 32 hash).support) :
    ∀ s ∈ ((H.startBatchProver x f).run hash).support, Ready H x hash s.1 s.2 := by
  intro s m
  obtain ⟨ρ, mρ, m⟩ := mem_bind.1 m
  obtain ⟨salts, ms, m⟩ := mem_bind.1 m
  obtain ⟨first, mf, m⟩ := mem_bind.1 m
  obtain rfl := mem_ruled.1 mf
  obtain rfl := mem_pure.1 m
  have ma := drawn (ρ, salts) (mem_salted.2 ⟨mρ, ms⟩)
  generalize f (ρ, salts) = a at ma
  have c := release_commitments H x hash a.1 none a.2 a.2
  have k := release_keys (H := H) x a.1 none a.2 a.2 (ruledHash hash)
  exact ⟨rfl, ⟨⟨_, c.1⟩, _, c.2⟩, Prod.ext k.1 k.2, pass hash a ma, by rintro b mb _ rfl; exact anew hash a ma b mb, some⟩
end

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.verify in
/-- **One turn.** -/
theorem ready_turn {I : KeyedIOP ProverDescription} {spec : SpecOnTensors} {test} {H : HonestProvers I.iop} {secrets : Set I.iop.Secrets} {bound hash keys} (made : keys ∈ (I.forSpec spec test).index.evaluate hash)
    (valid : ∀ p w g r, spec.IsValid (I.weights w) (I.safeguard g) r ∧ I.iop.WellFormed (0 :: r.prompt) r.output → I.iop.Allows p (r.score :: r.prompt) ∧
      I.iop.ValidOutput w (r.score :: r.prompt) r.output ∧ r.bits = I.iop.bits p w g (r.score :: r.prompt) r.output) (slots : ∀ p, I.iop.maxBatchSize p ≤ 2 ^ 32)
    {x : secrets} {key earlier turn} {requests : List ProofRequest} {s : H.Memory} (fair : (I.openService spec test H bound secrets).Admits x earlier turn requests) (inv : Ready H x.1 hash key s) :
    ∀ r ∈ (((I.openService spec test H bound secrets).prove keys s turn requests).run hash).support,
      Served I.iop hash keys.1 (fun p => (keys.2 p).2.2) key turn r.1 ∧ Ready H x.1 hash key r.2 := by
  obtain ⟨-, rfl⟩ := Honest.keys_eq made
  obtain ⟨y, ⟨ρ, salts⟩, ρ', releases, published⟩ := s
  obtain rfl : y = x.1 := inv.own
  intro r m
  obtain _ | ⟨p, shown, opened⟩ := turn
  · obtain ⟨τ, mτ, m⟩ := mem_bind.1 m
    obtain ⟨fresh, mf, m⟩ := mem_bind.1 m
    obtain ⟨later, ml, m⟩ := mem_bind.1 m
    obtain rfl := mem_pure.1 m
    have k := inv.renewable (τ, fresh) (mem_salted.2 ⟨mτ, mf⟩) later (mem_ruled.1 ml)
    refine ⟨⟨inv.keys, rfl, rfl, ?_⟩, rfl, inv.opens, inv.keys, k, inv.renewable, inv.some⟩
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
  obtain ⟨admitted, all, own, more⟩ := fair.2 p shown opened rfl
  have pass := inv.honours p (requests.map fun r : ProofRequest => (r.score :: r.prompt, r.output)) (by rw [admittedTexts, List.map_map]; exact admitted) (τ, fresh) (mem_salted.2 ⟨mτ, mf⟩)
  have named i : (batch.2 i).2.take 4 = ((batch.2 i).1.drop 1).take 4 := by rw [mem_ruled.1 mb, Steps.evidence_slot, proveBatch_slot]
  have seat i : ((batch.2 i).1.drop 1).take 4 = littleEndian 4 i := by rw [mem_ruled.1 mb, proveBatch_slot]
  dsimp only at pass mb
  rw [← mem_ruled.1 mb] at pass
  have each i r (at' : requests[i]? = some r) (formed : I.iop.WellFormed (0 :: r.prompt) r.output) : i < I.iop.maxBatchSize p ∧ (decides (I.iop.checkAll key.1 key.2.safeguardCommitment r
      (p, (I.iop.indexer.evaluate (ruledHash hash) p).key, { published with batch := batch.1, slotString := (batch.2 i).1 }) (batch.2 i).2)).evaluate hash = true := by
    obtain ⟨allowed, v, bits⟩ := valid p _ _ r ⟨(if_pos formed).mp (all r (List.mem_of_getElem? at')), formed⟩
    have t := (List.getElem?_map (f := fun r : ProofRequest => (r.score :: r.prompt, r.output))).trans (congrArg _ at')
    have lt := (List.getElem?_eq_some_iff.1 t).1.trans_le pass.few
    refine ⟨lt, checkAll_reads.2 ⟨allowed, pass.same, pass.accepts i _ t v, bits ▸ ?_⟩⟩
    exact read_one (List.mem_map.2 ⟨i, List.mem_range.2 lt, rfl⟩) (congrArg number (named i)) (pass.verdict i _ t v)
  refine ⟨⟨inv.keys, pass.same, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun ⟨i, r⟩ mem => (each i r (own i r mem).1 (own i r mem).2).imp_left (Proofs.Core.Serve.seated pass · (seat i))),
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun ⟨i, _⟩ mem => ?_)⟩, inv⟩
  obtain ⟨r, at', formed, rfl⟩ := more i _ mem
  obtain ⟨lt, k⟩ := each i r at' formed
  replace k := (Statements.checkAll_iff.1 k).2.2.2
  rw [slotNumber, seat, number_four (lt.trans_le (slots p))] at k
  exact k

attribute [local irreducible] drawSalts withWorkFallback Served HonestProvers.startBatchProver in
theorem service_serves {I : KeyedIOP ProverDescription} {spec : SpecOnTensors} {test} {H : HonestProvers I.iop} {secrets : Set I.iop.Secrets} {bound}
    (valid : ∀ p w g r, spec.IsValid (I.weights w) (I.safeguard g) r ∧ I.iop.WellFormed (0 :: r.prompt) r.output → I.iop.Allows p (r.score :: r.prompt) ∧
      I.iop.ValidOutput w (r.score :: r.prompt) r.output ∧ r.bits = I.iop.bits p w g (r.score :: r.prompt) r.output) (slots : ∀ p, I.iop.maxBatchSize p ≤ 2 ^ 32)
    (pass : ∀ z ∈ secrets, BatchesPass H z (admittedTexts I.iop.Admitted) ∧ RenewalsPass H z (admittedTexts I.iop.Admitted) ∧
      ∃ p, I.iop.Admitted p [] ∧ 0 < I.iop.maxBatchSize p) (hash) :
    ∀ keys ∈ (I.forSpec spec test).index.evaluate hash, ∀ n k (session : (I.openService spec test H bound secrets).Session n k),
      ∀ view ∈ ((session.real keys).run hash).support, I.iop.ServesOpen session.secrets.1 hash keys.1 (fun p => (keys.2 p).2.2) view := by
  intro keys made n k session view m
  have pass := pass _ session.secrets.2
  obtain ⟨⟨_, inv⟩, each⟩ := real_keeps session (Inv := Ready H session.secrets.1 hash) (Good := Served I.iop hash keys.1 fun p => (keys.2 p).2.2)
    (ready_start (f := id) pass.1 pass.2.1 pass.2.2 fun _ => id) (fun _ _ _ _ _ => ready_turn made valid slots) view m
  exact serves inv.opens each

theorem again_of_same {P : HolographicProtocol} {H : HonestProvers P} {c o s Good} (ec : (swap H c o).committers s = H.committers s) (eo : (o · s) = (H.onlineProver · s))
    (pass : RenewalsPass (swap H c o) s Good) : RenewalsPass H s Good := by
  have eo p := congrFun eo p
  have ec₁ : c.1 s.1 = H.modelCommitter s.1 := funext₂ fun ρ ρ' => congrArg (·.1) (congrFun₂ ec ρ ρ')
  have ec₂ : c.2 s = H.safeguardCommitter s := funext₂ fun ρ ρ' => congrArg (·.2) (congrFun₂ ec ρ ρ')
  simpa only [RenewalsPass, Honours, HonestProvers.commitOutputs, HonestProvers.committers, ec₁, ec₂, eo] using pass

/-- Batches pass under any labels, before and after renewals. -/
theorem labelled_pass {V : ParsedVerifierDescription} {secrets} (all : ProverSetup V secrets) (x : DomainSeparators) {z} (own : z ∈ secrets)
    (links : KL.Klv.honestLinks (V.contents 0).schedules (all.description 0)) :
    BatchesPass (all.provers.labelled x) z (admittedTexts (V.iopWith x).Admitted) ∧ RenewalsPass (all.provers.labelled x) z (admittedTexts (V.iopWith x).Admitted) ∧
      ∃ p, (V.iopWith x).Admitted p [] ∧ 0 < (V.iopWith x).maxBatchSize p := by
  let plans : ProverSetup V {z} := { all with areWitnesses := fun _ e => e ▸ all.areWitnesses _ own }
  have := plans.faithful
  have k := patched_at (Good := (· = z)) (others plans).choose rfl (plans.areWitnesses _ rfl) plans.alone plans.scoresToTry
  have same : (swap (plans.provers.labelled x) ((total plans).provers.labelled x).both ((total plans).provers.labelled x).onlineProver).committers z = (plans.provers.labelled x).committers z := by
    funext ρ ρ'
    have k := congrFun₂ k.1 ρ ρ'
    exact congrArg (fun c : Committer V.iop.weights × Committer V.iop.safeguard =>
      (({ c.1 with }, { c.2 with }) : Committer (V.iopWith x).weights × Committer (V.iopWith x).safeguard)) k
  have pass := Under.framed_pass V.outputsAgree V.verdictsAgree x (total plans) z
  exact ⟨Steps.pass_of_same same k.2 pass.1, again_of_same same k.2 (pass.2 links), plans.alone ([], []), ⟨⟨Nat.zero_le _, nofun⟩, nofun⟩,
    some_slots ((Witnesses.accepted_of_plans (total plans)).sane _)⟩

end Proofs.Core.Serve
open Statements Proofs.Core Proofs.Core.Serve

theorem Opened.servicesServe [KL.Final.Intake] : delta% Statements.Was.servicesServe := by
  intro pp
  obtain ⟨V, chosen, tells⟩ := reads pp.toSeparatedParameters
  obtain ⟨-, -, ⟨n, usable, links⟩, -⟩ := Proofs.Front.plans_give chosen.is pp.proverPasses
  have allows := Proofs.Front.renews chosen.is pp.proverPasses pp.covered.1.1 pp.covered.1.2
  suffices ∀ I, I = interp pp.description V pp.separators → ∀ secrets, ∀ x ∈ I.provers pp.proverDescription secrets, x.1.DrawWithoutQueries ∧
      ∀ hash, ∀ keys ∈ (I.forSpec pp.onTensors (pure true)).index.evaluate hash, ∀ n k (session : (I.openService pp.onTensors (pure true) x.1 pp.chosen secrets).Session n k),
        ∀ view ∈ ((session.real keys).run hash).support, I.iop.ServesOpen session.secrets.1 hash keys.1 (fun p => (keys.2 p).2.2) view by
    have k := this _ (chosen.interpret pp.separators)
    exact ⟨⟨links ▸ le_min usable.2.1 (by norm_num), fun s x m => (k s x m).1⟩, fun s x m => (k s x m).2⟩
  rintro _ rfl
  rintro secrets _ ⟨s, d, rfl⟩
  have linked : KL.Klv.honestLinks (V.contents 0).schedules (s.description 0) := by rw [d]; exact allows.1
  exact ⟨(Proofs.Front.blind s.tables s.description s.alone s.scoresToTry :), service_serves (I := interp pp.description V pp.separators) (H := s.provers.labelled pp.separators)
    (fun p w g r => (tells.valid p w g r).1) (fun p => (KL.Final.Proof.checked (V.rooms.setup p.1).accepted).2.2.le) fun _ own => labelled_pass s pp.separators own linked⟩
