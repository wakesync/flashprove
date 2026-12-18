-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Eval
import Proofs.Goals.Steps
import Proofs.Steps.Separate

/-! If each batch passes, the provider is complete. -/

noncomputable section
open scoped Classical
namespace Proofs.Steps
open Statements Proofs.Prover Proofs.Serves DeterministicAlgorithm

/-- A property of each proof that the provider's state keeps holds of all proofs in a view. -/
theorem steps_keep {Key Instance Proof State : Type} {hash : Hash} {prove : State → Instance → Unit → RandomizedAlgorithm (Proof × State)}
    {Z : InstanceView Key Instance Proof → Option (Instance × Unit)} {Inv : State → Prop} {Good : Instance → Proof → Prop} {key : Key}
    (keeps : ∀ view x s, Z view = some (x, ()) → Inv s → ∀ r ∈ ((prove s x ()).run hash).support, Good x r.1 ∧ Inv r.2) (V : InstanceVerifier Instance Proof) :
    ∀ k view s, Inv s → (view.key = key ∧ ∀ x π, (x, π) ∈ view.proofs → Good x π) →
      ∀ last ∈ ((V.steps (.sample · .done) (fun s input => .query input fun a => .done (a, s)) prove Z k view s).run hash).support,
        last.key = key ∧ ∀ x π, (x, π) ∈ last.proofs → Good x π := by
  induction V with
  | stop => intro k view s _ all last m; obtain rfl := mem_pure.1 m; exact all
  | query input next ih =>
    intro k view s inv all last m
    obtain ⟨x, mx, m⟩ := mem_bind.1 m
    obtain rfl : x = (hash input, s) := (PMF.mem_support_pure_iff ..).1 mx
    exact ih _ k _ s inv (by exact all) last m
  | sample bound next ih =>
    intro k view s inv all last m
    obtain ⟨x, -, m⟩ := mem_bind.1 m
    exact ih x k _ s inv (by exact all) last m
  | requestProof next ih =>
    intro k view s inv all last m
    cases k with
    | zero => obtain rfl := mem_pure.1 m; exact all
    | succ k =>
      rw [InstanceVerifier.steps] at m
      rcases e : Z view with _ | ⟨x, ⟨⟩⟩ <;> rw [e] at m
      · obtain rfl := mem_pure.1 m; exact all
      obtain ⟨r, mr, m⟩ := mem_bind.1 m
      obtain ⟨good, inv⟩ := keeps view x s e inv r mr
      refine ih x r.1 k { view with proofs := view.proofs ++ [(x, r.1)] } r.2 inv ⟨all.1, fun y π mem => ?_⟩ last m
      obtain mem | mem := List.mem_append.1 mem
      · exact all.2 _ _ mem
      · cases List.mem_singleton.1 mem; exact good

theorem evaluate_decides {α : Type} (check : Check α) (h : Hash) : (decides check).evaluate h = (Check.at (ruledHash h) check).isSome := by
  simp only [decides, evaluate_workRuled, evaluate_bind, evaluate_pure]; rfl

theorem at_bind {α β : Type} {h} {x : Check α} {f : α → Check β} (e : (Check.at h (x >>= f)).isSome) :
    ∃ a, Check.at h x = some a ∧ (Check.at h (f a)).isSome := by
  rw [Check.at_bind] at e
  cases k : Check.at h x <;> rw [k] at e
  exacts [(nomatch e), ⟨_, rfl, e⟩]

attribute [local irreducible] drawSalts
variable {P : HolographicProtocol} {H : HonestProvers P} {w g}

/-- A reading of evidence has checked both setup files. -/
theorem setups_of_reading {hash C p key files evidence slot} (yes : ((P.readOpenings C (p, key, files) evidence).evaluate hash slot).isSome) :
    let h := ruledHash hash
    (Check.at h (P.weights.checkString false false (P.drawString.evaluate h) files.weights.key C.1 files.weights.commitString)).isSome ∧
      (Check.at h (P.safeguard.checkString true false (P.drawString.evaluate h) files.safeguard.key C.2 files.safeguard.commitString)).isSome := by
  simp only [HolographicProtocol.readOpenings, evaluate_workRuled, evaluate_bind, evaluate_pure] at yes
  obtain ⟨_, batch, -⟩ := at_bind (h := ruledHash hash) (Option.isSome_of_isSome_bind yes)
  obtain ⟨s, drawn, rest⟩ := at_bind (Option.isSome_of_eq_some batch)
  obtain rfl : _ = s := Option.some.inj ((Check.at_monadLift ..).symm.trans drawn)
  obtain ⟨_, -, rest⟩ := at_bind rest
  obtain ⟨_, one, rest⟩ := at_bind rest
  obtain ⟨_, two, -⟩ := at_bind rest
  obtain ⟨_, -, one⟩ := at_bind (Option.isSome_of_eq_some one)
  obtain ⟨_, -, two⟩ := at_bind (Option.isSome_of_eq_some two)
  obtain ⟨_, one, -⟩ := at_bind one
  obtain ⟨_, two, -⟩ := at_bind two
  exact ⟨Option.isSome_of_eq_some one, Option.isSome_of_eq_some two⟩

abbrev later (salts : Salts) : Salts := fun (group, index) => salts (4 + group, index)

theorem mem_commit {hash s s'} (m : s ∈ ((H.oneDraw.commitModel w).run hash).support) (m' : s' ∈ ((H.oneDraw.commitSafeguard s.2 g).run hash).support) :
    ∃ a ∈ (salted H.sampleTape 32 hash).support, let made := (H.commitOutputs (w, g) a.1 none a.2 a.2).evaluate (ruledHash hash)
      s = (P.weights.split made.1.commitment made.1.proof, w, a.1, a.2, made.1) ∧
      s' = (P.safeguard.split made.2.commitment made.2.proof, (w, g), a.1, later a.2, made) := by
  obtain ⟨ρ, mρ, m⟩ := mem_bind.1 m
  obtain ⟨salts, ms, m⟩ := mem_bind.1 m
  obtain ⟨first, mf, m⟩ := mem_bind.1 m
  obtain rfl := mem_ruled.1 mf
  obtain rfl := mem_pure.1 m
  obtain ⟨second, mf', m'⟩ := mem_bind.1 m'
  obtain rfl := mem_ruled.1 mf'
  obtain rfl := mem_pure.1 m'
  refine ⟨(ρ, salts), mem_salted.2 ⟨mρ, ms⟩, ?_⟩
  simp only [HonestProvers.commitOutputs, evaluate_bind, evaluate_pure]
  exact ⟨rfl, rfl⟩

theorem mem_prove {hash p c index ρ salts made r out} (m : out ∈ ((H.oneDraw.prove (p, c, index) ((w, g), ρ, salts, made) r).run hash).support) :
    ∃ τ ∈ (salted (H.sampleBatchTape p) 40 hash).support, ∃ batch, batch = (P.proveBatch p index made [(c :: r.prompt, r.output)]
        (H.onlineProver p (w, g) ρ none τ.1 [(c :: r.prompt, r.output)]) τ.2).evaluate (ruledHash hash) ∧
      out = (⟨made.1.copy, made.2.copy, batch.1, (batch.2 0).1,
        if r.verdict.isSome then [(batch.2 0).2] else []⟩, (w, g), ρ, salts, made) := by
  obtain ⟨τ, mτ, m⟩ := mem_bind.1 m
  obtain ⟨s, ms, m⟩ := mem_bind.1 m
  obtain ⟨batch, mb, m⟩ := mem_bind.1 m
  exact ⟨(τ, s), mem_salted.2 ⟨mτ, ms⟩, batch, mem_ruled.1 mb, mem_pure.1 m⟩

theorem read_client (C p key) (f : ProofStrings) (client e all) : P.readOpenings C (p, key, { f with slotString := client }) e all = P.readOpenings C (p, key, f) e all := rfl

/-- The first file of evidence that passes the bit check passes alone. -/
theorem read_first {hash C proof first rest slot v} (named : number (List.take 4 first) = slot)
    (e : (P.readOpenings C proof (first :: rest)).evaluate hash slot = some v) : (P.readOpenings C proof [first] false).evaluate hash slot = some v := by
  simp only [HolographicProtocol.readOpenings, evaluate_workRuled, evaluate_bind, evaluate_pure] at e ⊢
  obtain ⟨l, e, found⟩ := Option.bind_eq_some_iff.1 e
  replace e : Check.at _ _ = _ := e
  show (Check.at _ _).bind _ = _
  simp only [HolographicProtocol.checkOpenings, List.mapM_cons, List.mapM_nil, Check.at_bind, Check.at_pure, Check.at_guard, Option.bind_eq_some_iff, Option.some.injEq,
    Option.ite_none_right_eq_some, if_true] at e
  obtain ⟨x, batch, _, ⟨y, one, z, -, rfl⟩, _, ⟨all, -⟩, rfl⟩ := e
  have own : y.1 = slot := by
    simp only [HolographicProtocol.readOpening, Reading.at_whole, FlashProve.Compiler.finished, Reading.at_bind, Reading.at_read, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at one
    obtain ⟨_, ⟨_, ⟨-, rfl⟩, _, -, _, -, _, -, _, -, _, -, _, -, k⟩, -, rfl⟩ := one
    split at k
    · cases k; exact named
    · cases k
  have pos : 1 ≤ P.maxBatchSize proof.1 := by have := all.length_eq; simp only [List.length_map, List.length_cons, List.length_range] at this; omega
  simp only [HolographicProtocol.checkOpenings, List.mapM_cons, List.mapM_nil, Check.at_bind, Check.at_pure, Check.at_guard, batch, one, Option.bind_some, Bool.false_eq_true, if_false,
    List.length_singleton, pos, if_true]
  subst own
  simpa [List.lookup] using found

theorem evidence_slot (h : Hash) (p : P.BatchLayout) (index releases texts online salts slot) :
    (((P.proveBatch p index releases texts online salts).evaluate h).2 slot).2.take 4 = littleEndian 4 slot := by
  simp only [HolographicProtocol.proveBatch, evaluate_bind, evaluate_pure, List.append_assoc]
  exact List.take_left' (littleEndian_length ..)

attribute [local irreducible] HolographicProtocol.verify HolographicProtocol.verifyWithVerdict HolographicProtocol.readOpenings Encoding.verify in
theorem accepts_of_passes (steps : delta% Fixed.verifierInSteps) {hash p c} {r : RequestWithVerdict} {made : CommitOutput × CommitOutput} {batch}
    (k : Passes (w, g) hash (made.1.commitment, made.2.commitment) (publishedStrings none made) p [(c :: r.prompt, r.output)] batch)
    (named : (batch.2 0).2.take 4 = ((batch.2 0).1.drop 1).take 4) (valid : P.ValidOutput w (c :: r.prompt) r.output) (verdict : ∀ v ∈ r.verdict, v = P.bits p w g (c :: r.prompt) r.output) :
    (P.verifyWithVerdict p c (P.indexer.evaluate (ruledHash hash) p).key (P.weights.split made.1.commitment made.1.proof).1 (P.safeguard.split made.2.commitment made.2.proof).1 r
      ⟨made.1.copy, made.2.copy, batch.1, (batch.2 0).1,
        if r.verdict.isSome then [(batch.2 0).2] else []⟩).evaluate hash = true := by
  refine ((steps P hash made.1.commitment p _ c r { publishedStrings none made with batch := batch.1, slotString := (batch.2 0).1 }
    (if r.verdict.isSome then [(batch.2 0).2] else [])).1
      ⟨k.accepts 0 _ rfl valid, fun v mv => ?_⟩).2.2.2
  rw [if_pos (Option.isSome_of_mem mv), verdict v mv, read_client _ p _ { publishedStrings none made with batch := batch.1 }]
  have read := k.verdict 0 _ rfl valid
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.1 k.few)
  rw [reading, e, List.range_succ_eq_map] at read
  exact read_first (congrArg number named) read

theorem complete_of_pass (steps : delta% Fixed.verifierInSteps)
    (split : ∀ {Secret} (S : Encoding Secret) g linking draw key C file h,
      (Check.at (ruledHash h) (S.checkString g linking (DeterministicAlgorithm.evaluate (ruledHash h) draw) key C file)).isSome →
        (S.verify g linking draw key (S.split C file).1 (S.split C file).2).evaluate h = true)
    (pass : BatchesPass H (w, g) (admittedTexts P.Admitted)) {p₀} (empty : P.Admitted p₀ []) (some : 0 < P.maxBatchSize p₀) (N) :
    H.oneDraw.Complete w g N := by
  refine fun hash => ⟨fun C π state m C' π' state' m' => ?_, fun session view m => ?_⟩
  · obtain ⟨a, ma, e, e'⟩ := mem_commit m m'
    obtain ⟨τ, mτ⟩ := (salted (H.sampleBatchTape p₀) 40 hash).support_nonempty
    have files := setups_of_reading ((pass hash a ma p₀ [] empty τ mτ).reads 0 some)
    have opens := release_commitments H (w, g) hash a.1 none a.2 a.2
    simp only [HolographicProtocol.commit, HolographicProtocol.commitSafeguard, evaluate_workRuled, evaluate_bind] at opens
    obtain ⟨one, rfl⟩ := Prod.mk.inj e
    obtain ⟨two, rfl⟩ := Prod.mk.inj e'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj one
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj two
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    have keys : (P.compiled.index.evaluate hash).1 = ((P.weights.indexer.evaluate (ruledHash hash)).key, (P.safeguard.indexer.evaluate (ruledHash hash)).key) := by
      simp only [HolographicProtocol.compiled, evaluate_bind, evaluate_pure, evaluate_workRuled]
    simp only [publishedStrings, Option.map_none, Option.elim_none, release_keys] at files
    rw [keys]
    refine ⟨?_, ?_, split _ _ _ _ _ _ _ _ files.1, split _ _ _ _ _ _ _ _ files.2⟩
    · refine (evaluate_decides ..).trans ?_
      simp only [Check.at_bind, Check.at_liftM, Check.at_monadLift, Option.bind_some, Check.at_guard]
      exact Option.isSome_ite.2 opens.1.symm
    · refine (evaluate_decides ..).trans ?_
      simp only [Check.at_bind, Check.at_liftM, Check.at_monadLift, Option.bind_some, Check.at_guard]
      exact Option.isSome_ite.2 opens.2.symm
  · obtain ⟨keys, mk, m⟩ := mem_bind.1 m
    obtain rfl : keys = (((P.weights.indexer.evaluate (ruledHash hash)).key, (P.safeguard.indexer.evaluate (ruledHash hash)).key),
        fun x => let made := P.indexer.evaluate (ruledHash hash) x.1; ((x.1, x.2, made), x.1, x.2, made.key)) := by
      erw [DeterministicAlgorithm.run_toRandomized, PMF.mem_support_pure_iff] at mk
      simp only [mk, HolographicProtocol.compiled, evaluate_bind, evaluate_pure, evaluate_workRuled]; rfl
    obtain ⟨s, ms, m⟩ := mem_bind.1 m
    obtain ⟨s', ms', m⟩ := mem_bind.1 m
    obtain ⟨a, ma, rfl, rfl⟩ := mem_commit ms ms'
    replace pass := pass hash a ma
    dsimp only at pass m
    generalize (H.commitOutputs (w, g) a.1 none a.2 a.2).evaluate (ruledHash hash) = made at pass m
    have := steps_keep (hash := hash) (Inv := (· = ((w, g), a.1, later a.2, made)))
      (Good := fun x π => (P.verifyWithVerdict x.1.1 x.1.2 (P.indexer.evaluate (ruledHash hash) x.1.1).key (P.weights.split made.1.commitment made.1.proof).1
        (P.safeguard.split made.2.commitment made.2.proof).1 x.2 π).evaluate hash = true) ?_ _ N _ _ rfl ⟨rfl, nofun⟩ view m
    · obtain ⟨key, all⟩ := this
      rw [key]
      rintro ⟨p, c⟩ request proof mem
      exact all ((p, c), request) proof mem
    rintro view ⟨⟨p, c⟩, r⟩ _ picked rfl out mo
    obtain ⟨serves, valid, verdict⟩ := session.fair view _ _ picked
    obtain ⟨τ, mτ, batch, eb, eo⟩ := mem_prove mo
    have k : Passes (w, g) hash (made.1.commitment, made.2.commitment) (publishedStrings none made) p [(c :: r.prompt, r.output)] batch :=
      eb ▸ pass p [(c :: r.prompt, r.output)] serves τ mτ
    subst eo
    exact ⟨accepts_of_passes steps k (by rw [eb, evidence_slot, proveBatch_slot]) valid verdict, rfl⟩

end Proofs.Steps
