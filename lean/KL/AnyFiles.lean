-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyFiles.lean: soundness where each proof names its protocol among the members, after any queries. After FaceProof/ChargedOnce/Rest and Verdicts of the library. -/
import KL.AnyFamily
set_option autoImplicit false
noncomputable section
namespace KL.AnyFiles
open FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {N O V I : Type} [DecidableEq N] {h : Hash} {H : Log} {M : I → Member N O V} {round total : ℝ≥0∞} {fine more} {Known : I → Step → Log → Prop}
theorem sends_le {X A : Type} {f : X → A} : ∀ {a : AdaptiveParty X A} {q n sent}, a.Bound q n → a.Sends f sent → sent.length ≤ n
  | .stop, _, _, _, _, s => by cases (show _ = [] from s); exact Nat.zero_le _
  | .query .., _, _, _, b, ⟨d, s⟩ => let ⟨_, _, b⟩ := AdaptiveParty.bound_query.1 b; sends_le (b d) s
  | .sample .., _, _, _, b, ⟨d, s⟩ => sends_le (AdaptiveParty.bound_sample.1 b d) s
  | .send .., _, _, _, b, ⟨_, e, s⟩ => by obtain ⟨n, rfl, b⟩ := AdaptiveParty.bound_send.1 b; exact e ▸ Nat.succ_le_succ (sends_le (b _) s)
theorem asks_le {α : Type} : ∀ {x : DeterministicOracleAlgorithm α} {n Q}, FewAlg x n Q → (asks h x).length ≤ n
  | .done _, _, _, _ => Nat.zero_le _
  | .query x k, n, _, ⟨pos, b⟩ => by have := asks_le (b (h x)); rw [asks, List.length_append]; split <;> simp <;> omega
theorem framed {S : Type} {part : Committed N S} (good : Game.Good (places more) H) (none : part.publicFiles = []) {string c file names kept found qs} (run : Check.Does h (part.check string c file names kept) found qs) (logged : Logged h H qs) :
    Framed H part.frame (digOfDigest c) ∧ ∀ y, (y, digOfDigest c) ∈ H → digAt y part.rootAt ∈ places more y := by
  obtain ⟨root, l, m⟩ := check_input run logged
  rw [Committed.input, List.length_eq_zero_iff.1 ((fileHashes_length part).trans (by rw [none]; rfl)), List.append_nil] at m
  exact ⟨⟨root, l, m⟩, fun y my => good.inj m my ▸ last_mem (o := 32) (by decide) (by simp [unH_tagged, l, Committed.rootAt, none])⟩
/-- The committer's queries hold the frame under the commitment, and later ones pass the gate. -/
def Told (more : Bytes → List Dig) (gate : DeterministicOracleAlgorithm Bool) (frame : Bytes) (c : Commitment) (log : QueryLog) : Prop :=
  ∃ h L H, Game.Good (places more) H ∧ L <:+ H ∧ preimage log = preAt L ∧ Logged h H (asks h gate) ∧ gate.evaluate h = true ∧ Framed L frame (digOfDigest c)
theorem enforces_mono {α : Type} {P Q : α → Prop} (imp : ∀ a, P a → Q a) (r : Rounds N α) : ∀ {o e}, r.Enforces P o e → r.Enforces Q o e := by
  induction r with
  | accept => exact imp _
  | reject => exact id
  | message _ _ ih | oracle _ _ _ ih => exact fun k a b => by solve_by_elim
  | query _ _ _ _ ih => exact fun k a b => ih _ (k a b)
  | work _ _ ih => exact ih
  | coins _ _ ih | draw _ _ ih => exact fun k => (Iop.Proof.chance_mono fun _ n y => n (ih _ y)).trans k
omit [DecidableEq N] in
theorem Key.passed {k : Key N} {u qs} (run : Check.Does h k.check u qs) (logged : Logged h H qs) :
    k.Under H ∧ (k.part.point k.root).evaluate h = k.sample ∧ Logged h H (asks h (k.part.point k.root)) := by
  rw [Key.check, Check.does_bind] at run
  simp only [Check.lift_bind, Check.does_guard, evaluate_hash', asks_hash] at run
  obtain ⟨_, _, _, ⟨c, rfl⟩, ⟨_, ⟨_, ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := run
  simp only [logged_append, logged_cons, List.nil_append] at logged
  exact ⟨⟨c, _, _, a, logged.1.1, logged.2.1.1⟩, b, logged.2.2.1⟩
theorem guard_costs' {β W B p} [Decidable p] {f : Unit → Check β} (k : p → Check.Costs h H W (f ()) B) : Check.Costs h H W (guard p >>= f) B := by
  by_cases y : p; exacts [guard_costs (k y), by unfold guard; rw [if_neg y]; exact fun _ => zero_le]
namespace Member
variable (m : Member N O V)
def roots : List (N × TreeShape × Bytes) := (m.key.map fun k => (k.name, k.shape, k.root)).toList
/-- Protocol.checkBatch with the key's root. -/
def inner (c : Commitment × Commitment) (files : ProofFiles) (kept : KeptDigests) : Check (Bytes × O) := do
  let string ← drawString m.pieces
  let model ← m.model.check string c.1 files.weights files.names kept.1
  let guard ← m.guard.check string c.2 files.safeguardWeights files.safeguardNames kept.2
  Reading.whole files.batch do
    let options ← read 2
    let slotsRoot ← read 32
    let free ← read 32
    let statement := m.configuration ++ (← m.model.fileHashes) ++ model.statement ++ options ++ slotsRoot ++ free ++ guard.statement
    pure (slotsRoot, ← (m.rounds string options model.data guard.data).start "batch" statement (model.roots ++ guard.roots ++ m.roots))
theorem map_whole {α β : Type} (f : α → β) (file) (x : Reading α) : f <$> Reading.whole file x = Reading.whole file (f <$> x) := by
  simp only [Reading.whole, map_bind, map_pure, StateT.run_map, bind_map_left]
theorem batch_eq (c files links) : m.batch c files links = m.front >>= fun _ => m.resolve c files links >>= fun r => m.inner c r.1 r.2 := by
  refine bind_congr fun _ => bind_congr fun r => ?_
  unfold inner roots
  cases m.key
  · simp only [Option.map_none, Option.toList_none, List.append_nil]; rfl
  · simp only [Paths.Key.batch, Paths.batchBy, Paths.front, Paths.opened, map_bind, bind_assoc, pure_bind, map_whole, map_pure, Rounds.start, liftM_bind, Option.map_some, Option.toList_some]
theorem batch_client (c files links) : m.batch c { files with client := [] } links = m.batch c files links := by
  simp only [batch_eq, resolve, Paths.resolve, bind_assoc, pure_bind]; rfl
omit [DecidableEq N] in
theorem front_direct {m : Member N O V} (d : m.Direct) : m.front = m.key.elim (pure ()) Key.check := by
  simp only [front, takes, keyAt, d _, Option.elim_none, pure_bind]; exact bind_pure _
theorem resolve_direct {m : Member N O V} (d : m.Direct) (c files links) : m.resolve c files links = m.protocol.resolve m.protocol.links c files links := by
  simp only [resolve, d _]; rfl
theorem batch_keyed {m : Member N O V} (d : m.Direct) {k} (e : m.key = some k) (c files links) : m.batch c files links = k.check >>= fun _ =>
    m.protocol.resolve m.protocol.links c files links (none, none) (none, none) >>= fun r => Paths.Key.batch (P := m.protocol.toProtocol) ⟨k.name, k.shape, k.root, m.rounds⟩ c r.1 r.2 := by
  rw [batch, front_direct d]; simp only [resolve_direct d, e, Option.elim_some]
/-- No key at all. -/
def Plain : Prop := m.key = none ∧ m.Direct
/-- The checks of a client and of a bit check. -/
def client (c : Commitment) (prompt output : List Token) (π : ProofFiles × LinkFiles) : Check Unit := m.batch (c, π.1.safeguardCommitment) π.1 π.2 >>= m.protocol.clientRest false prompt output π.1
def unveil (c : Commitment × Commitment) (π : ProofFiles × LinkFiles) (evidence : List Bytes) : DeterministicOracleAlgorithm (ℕ → Option V) := do
  let found ← (m.batch c π.1 π.2 >>= m.protocol.bitCheckRest evidence).run
  pure fun slot => found.bind (·.lookup slot)
variable {m} (none : m.Plain)
include none
theorem batch_none (c files links) : m.batch c files links = m.protocol.linkedBatch m.protocol.links c files links := by
  rw [batch, front_direct none.2]; simp only [resolve_direct none.2, none.1, Option.elim_none, pure_bind]; rfl
theorem client_none (c p o π) : Check.at h (m.client c p o π) = Check.at h (m.protocol.check false c p o π) := by rw [Proof.check_at, client, batch_none none, Check.at_bind]; rfl
theorem unveil_none (c π evidence) : let B := compileBitCheckLinked m.protocol false; (m.unveil c π evidence).evaluate h = (B.read c (B.shared π) evidence).evaluate h := by
  simp only [compileBitCheckLinked, compileBitCheck, evaluate_bind, evaluate_pure, unveil, batch_none none]
  rw [show ∀ c f l, m.protocol.bitCheckLinked m.protocol.links c f l evidence (.none, .none) (.none, .none) = m.protocol.linkedBatch m.protocol.links c f l >>= m.protocol.bitCheckRest evidence from
    fun _ _ _ => by simp only [Protocol.bitCheckLinked, Protocol.linkedBatch, bitCheck_split, bind_assoc]; rfl, linkedBatch_shared]
  rfl
end Member
section
variable {S : Type} {Z : Family N} {part : Committed N S} {link : LinkProof N} {K : Option (Key N)} {string Sep errors later} {est : Oracle → Prop} {tied : Oracle → Bytes × Bytes → Oracle → Prop}
  (k : Begun Z h H part string Sep errors (fun a cps ix => est a ∧ part.tiesClaim tied a cps ix) (rootOf K).toList ∧
    Begun Z h H (part.via link) string Sep later (part.tiesClaim fun a data copy => est a → tied a data copy)) (good : Game.Good Z.X H)
include k good
/-- An accepted check ties the named copy, under a key or not. -/
theorem formBy (of : Of (fn h) H) (sample : part.Samples Sep Z.bound) (sound : ∀ a p, part.anchor.2.Holds a → p.length = 32 → Sep a p →
      Establishes part (oraclesAt H (rootOf K).toList) string errors est tied a p ∧ (part.via link).TiesAt string later (fun a data copy => est a → tied a data copy) a p)
    {setup names f : Bytes} {linkFile kept c found q0 q1} (r0 : Check.Does h (Paths.Once.resolve part link (heldBy part link K) string c setup linkFile) (f, kept) q0) (l0 : Logged h H q0)
    (r1 : Check.Does h (part.check string c f names kept) found q1) (l1 : Logged h H q1) : LinkForm Z h H part tied c found := by
  rcases K with _ | K; exacts [form (part := part) (link := link) k.1 k.2 good of sample sound r0 l0 r1 l1, formUnder (K := ⟨K.name, K.shape, K.root, part.configuration, part.rounds, link.rounds⟩) (part := part) (link := link) k.1 k.2 good of sample sound r0 l0 r1 l1]
theorem paysBy (bad : ¬ Z.Clean (short (fn h)) H) {A B : ℝ≥0∞} (most : ∀ o, Z.bound + (errors o).sum ≤ A) (most' : ∀ o, Z.bound + (later o).sum ≤ B) (c setup linkFile) : ∃ x y, x + y ≤ A + B ∧
    Check.Costs h H (Z.weight (short (fn h)) H) (Paths.Once.resolve part link (heldBy part link K) string c setup linkFile) x ∧
    ∀ f kept q names, Check.Does h (Paths.Once.resolve part link (heldBy part link K) string c setup linkFile) (f, kept) q → Check.Costs h H (Z.weight (short (fn h)) H) (part.check string c f names kept) y := by
  rcases K with _ | K
  · exact ⟨_, _, by cases linkFile <;> simp, resolve_costs k.1 k.2 good bad most most' c setup linkFile, fun _ _ _ _ r => check_costs k.1 good bad most r _⟩
  · refine ⟨_, 0, (add_zero _).le, under_costs (K := ⟨K.name, K.shape, K.root, part.configuration, part.rounds, link.rounds⟩) (part := part) (link := link) k.1 k.2 good bad most most' c setup linkFile, fun _ _ _ _ r => ?_⟩
    obtain ⟨_, rfl⟩ := under_kept (part := part) r; exact kept_costs (part := part) (fun _ => Z.weight_silent _ H) _ _ _ _ _
end
/-- **A one-time file alone**, under its key if it has one. -/
def loneBy {S : Type} (K : Option (Key N)) (part : Committed N S) (pieces : List Bytes) (c : Commitment) (file : Bytes) : Check (Bytes × Bytes × Bytes) :=
  K.elim (pure ()) Key.check >>= fun _ => liftM (drawString pieces) >>= fun s => Paths.firstWith part (rootOf K).toList s c file
theorem firstWith_input {S : Type} {part : Committed N S} {more string c file r qs} (run : Check.Does h (Paths.firstWith part more string c file) r qs) (logged : Logged h H qs) :
    ∃ root : Bytes, root.length = 32 ∧ (part.input h root, digOfDigest c) ∈ H := by
  unfold Paths.firstWith at run
  rw [Reading.does_whole, Reading.read_bind] at run
  obtain ⟨_, _, -, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨root, _, la, -, run⟩ := run
  iterate 2
    rw [Reading.read_bind] at run
    obtain ⟨_, _, -, -, run⟩ := run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [Reading.guard_bind] at run
  simp only [asks_commitment, logged_append] at logged
  exact ⟨root, la, run.1.2 ▸ digOf_commitment part h root ▸ logged.1.2 _ List.mem_cons_self⟩
section
variable {S F : Type} {Z : Family N} {part : Committed N S} {K : Option (Key N)} {pieces s : List Bytes} {Sep errors} {est : Oracle → Prop} {tied : Oracle → Bytes × Bytes → Oracle → Prop} (good : Game.Good Z.X H) (drawn : (drawString pieces).evaluate h = s)
  (k : (∀ x ∈ K, x.Under H) → Begun Z h H part s Sep errors (fun a cps ix => est a ∧ part.tiesClaim tied a cps ix) (rootOf K).toList)
include good drawn k
theorem loneBy_costs (bad : ¬ Z.Clean (short (fn h)) H) {e} (key : Check.Costs h H (Z.weight (short (fn h)) H) (K.elim (pure ()) Key.check) e) (c file) :
    Check.Costs h H (Z.weight (short (fn h)) H) (loneBy K part pieces c file) (e + (Z.bound + most errors)) := by
  refine Check.costs_bind key fun _ l r => Check.costs_silent (fun _ => Family.weight_silent _ _ H) (fun y m => ?_) ?_
  · rw [drawString, asks_mapM] at m; obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m; rw [asks_hash, List.mem_singleton] at m; rw [m, use_tagged (by omega)]; omega
  rw [drawn]; exact (k fun x e => by rw [show K = some x from e] at r l; exact (Key.passed r l).1).first_costs good bad (fun o => add_le_add le_rfl (le_iSup (fun o => (errors o).sum) o)) c file
theorem loneBy_shows (same : Z.X = places more) (none : part.publicFiles = []) (sample : part.Samples Sep Z.bound)
    (sound : (∀ x ∈ K, ∃ qs, Check.Does h x.check () qs ∧ Logged h H qs) → ∀ a p, part.anchor.2.Holds a → p.length = 32 → Sep a p → Establishes part (oraclesAt H (rootOf K).toList) s errors est tied a p)
    (passes : ∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ part.copies ∧ part.linked index copy values) {extract : Oracle → Option F} (gives : ∀ a data copy, tied a data copy → (extract a).isSome) (clean : Z.Clean (short (fn h)) H)
    {q c log all file r qs} (ended : Ended Z.X q h c log all H) (does : Check.Does h (loneBy K part pieces c file) r qs) (logged : Logged h H qs) : (part.extractor extract c log).isSome := by
  rw [loneBy, Check.does_bind] at does
  obtain ⟨_, _, _, r0, does, rfl⟩ := does
  rw [Check.lift_bind, drawn] at does
  obtain ⟨_, run, rfl⟩ := does
  simp only [logged_append] at logged; obtain ⟨l0, -, l⟩ := logged
  have taken x (e : x ∈ K) : ∃ qs, Check.Does h x.check () qs ∧ Logged h H qs := ⟨_, by rwa [show K = some x from e] at r0, l0⟩
  have k := k fun x e => let ⟨_, a, b⟩ := taken x e; (Key.passed a b).1
  obtain ⟨-, li, y, my, -, shown⟩ := k.first_sound good ended.of sample (sound taken) run l
  obtain ⟨root, n, m⟩ := firstWith_input run l
  rw [Committed.input, List.length_eq_zero_iff.1 ((fileHashes_length part).trans (by rw [none]; rfl)), List.append_nil] at m
  obtain ⟨copy, values, a, b, d⟩ := passes r.2.2
  have := gives _ _ _ ((shown clean).2 li copy values a b d)
  rwa [Committed.rootAt, ← ended.extractor part extract k.regular.1 my (same ▸ good.inj m my ▸ last_mem (o := 32) (by decide) (by simp [unH_tagged, n, none]))] at this
end
namespace Roster
variable (R : Roster M round total fine more Known) (i : I) (good : Game.Good (places more) H) (known : ∀ k, Known i k H)
local notation "σ" => pieceOf (short (fn h))
local notation "Z" => family M round fine more Known
include R
theorem string_eq : (drawString (M i).pieces).evaluate h = (M i).string σ := by
  rw [drawString, evaluate_mapM]
  refine List.map_congr_left fun piece m => ?_
  have := R.pieces i piece m
  have := length_hInput 11 piece
  rw [evaluate_hash, pieceOf, short_eq (by rw [tagged_eq]; omega)]
  rfl
include good known
variable {c : Commitment × Commitment} {model guard : Link N}
theorem rest_start {tied tied'} (k1 : LinkForm Z h H (M i).model tied c.1 model) (k2 : LinkForm Z h H (M i).guard tied' c.2 guard) (f1 : Framed H (M i).model.frame (digOfDigest c.1)) (f2 : Framed H (M i).guard.frame (digOfDigest c.2))
    (under : ∀ k ∈ (M i).key, k.Under H) {options root free : Bytes} (lo : options.length = 2) (ls : root.length = 32) (lf : free.length = 32) : (∀ e ∈ model.roots ++ guard.roots ++ (M i).roots, e.2.1.Regular) ∧ ∃ x x' y y',
      oraclesAt H (model.roots ++ guard.roots ++ (M i).roots) = [((M i).model.copy.1, x), ((M i).guard.copy.1, x')] ++ ((M i).top σ).key.toList.map (·.1, ((M i).top σ).word H) ∧ ((M i).model.copy.2.Holds x ∧ (M i).guard.copy.2.Holds x') ∧ ((y, digOfDigest c.1) ∈ H ∧ (y', digOfDigest c.2) ∈ H) ∧
      ((Z).Clean (short (fn h)) H → tied ((M i).model.openAt H (digAt y (M i).model.rootAt)) model.data x ∧ tied' ((M i).guard.openAt H (digAt y' (M i).guard.rootAt)) guard.data x') ∧
      ∀ d L, let u := firstInput "batch" ((M i).configuration ++ (M i).model.fileHashes.evaluate h ++ model.statement ++ options ++ root ++ free ++ guard.statement); (u, d) :: L <:+ H → (Z).start (short (fn h)) ((u, d) :: L) =
        ⟨O, fun o => ((M i).top σ).granted (((M i).top σ).word H) → ((M i).top σ).claim model.data guard.data x x' (heldAt (M i).slots (M i).masks H (Dig.ofBytes root)) o, (M i).rounds ((M i).string σ) options model.data guard.data,
          oraclesAt H (model.roots ++ guard.roots ++ (M i).roots), ((M i).top σ).price round fine σ options⟩ := by
  obtain ⟨head, names, copy, y, e1, e2, e3, e4, my, -, e5⟩ := k1
  obtain ⟨head', names', copy', y', g1, g2, g3, g4, my', -, g5⟩ := k2
  have p := (R.priced i σ).1
  have eo : oraclesAt H (model.roots ++ guard.roots ++ (M i).roots) = [((M i).model.copy.1, (M i).model.namedAt H names), ((M i).guard.copy.1, (M i).guard.namedAt H names')] ++ ((M i).top σ).key.toList.map (·.1, ((M i).top σ).word H) := by
    rw [e2, g2, ← e4, ← g4]; unfold Member.roots Top.word Member.top; cases (M i).key <;> rfl
  refine ⟨by
    rw [e2, g2]
    refine List.forall_mem_cons.2 ⟨(p false).1.2.1, List.forall_mem_cons.2 ⟨(p true).1.2.1, fun e m => ?_⟩⟩
    obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m); exact (R.keys i k a).1.1, _, _, y, y', eo, ⟨oracleAt_holds .., oracleAt_holds ..⟩, ⟨my, my'⟩, fun nb => ⟨e5 nb, g5 nb⟩, fun d L s => ?_⟩
  rw [R.batch good (known _) lo ls lf ⟨f1, f2⟩ under (by
    rw [e1, g1, digestBytes_eq, digestBytes_eq, List.length_eq_zero_iff.1 ((fileHashes_length (M i).model).trans (by rw [show (M i).model.publicFiles = [] from (R.labels i σ false).2.2]; rfl)), List.append_nil]) s, eo, e3, g3]
  rfl
theorem key_costs (bad : ¬ (Z).Clean (short (fn h)) H) (s) : Check.Costs h H ((Z).weight (short (fn h)) H) ((M i).takes s) ((M i).errs s) := by
  have quiet : ∀ qs, Silent qs → (qs.map ((Z).weight (short (fn h)) H)).sum = 0 := fun _ => Family.weight_silent _ _ H
  unfold Member.takes Member.errs
  cases e : (M i).keyAt s with
  | none => exact fun _ => le_rfl
  | some k =>
    have K := R.keysAt i s k e
    have hush {u} (a : u = 7 ∨ u = 9) (x) : Silent (asks h (Compiler.hash (tagged u x))) := fun y m => by
      rw [asks_hash, List.mem_singleton] at m; rw [m, use_tagged (by omega)]; omega
    refine guard_costs' fun l => Check.costs_silent quiet (hush (.inr rfl) _) (Check.costs_silent quiet (hush (.inl rfl) _) (Check.costs_last (fun lg => ?_) fun _ _ _ => by unfold guard; split <;> exact le_rfl))
    have a : Reading.asked h ((sampling N).start "sample3" (k.root ++ k.frame) []) [] = Check.asked h (liftM (k.part.point k.root)) :=
      (does_sampling (part := k.part) k.root []).2.trans (Check.does_liftM.2 ⟨rfl, rfl⟩).2.symm
    rw [← a] at lg ⊢
    simpa [Key.root] using (Z).start_costs good bad [] (rounds := sampling N) (roots := []) (errors := [k.error]) (by simp) ⟨by decide, by simpa [family] using K.1.2.1, fun _ => trivial⟩
      (R.pointed good e (K.2.1 _ known) (List.length_take_of_le (by omega)) _) lg
theorem front_costs (bad : ¬ (Z).Clean (short (fn h)) H) : Check.Costs h H ((Z).weight (short (fn h)) H) (M i).front (M i).sampling :=
  Check.costs_bind (R.key_costs i good known bad _) fun _ _ _ => Check.costs_bind (R.key_costs i good known bad _) fun _ _ _ => R.key_costs i good known bad _
omit R good known [DecidableEq N] in
theorem taken {u qs} (run : Check.Does h (M i).front u qs) (logged : Logged h H qs) (s) : ∀ k ∈ (M i).keyAt s, ∃ qs, Check.Does h k.check () qs ∧ Logged h H qs := fun k e => by
  simp only [Member.front, Check.does_bind] at run
  obtain ⟨_, _, _, a, ⟨_, _, _, b, d, rfl⟩, rfl⟩ := run
  simp only [logged_append] at logged
  rcases s with _ | _ | _
  exacts [⟨_, by rwa [Member.takes, show _ = some k from e] at a, logged.1⟩, ⟨_, by rwa [Member.takes, show _ = some k from e] at b, logged.2.1⟩, ⟨_, by rwa [Member.takes, show _ = some k from e] at d, logged.2.2⟩]
omit R good known [DecidableEq N] in
theorem under {u qs} (run : Check.Does h (M i).front u qs) (logged : Logged h H qs) : (∀ k ∈ (M i).key, k.Under H) ∧ ∀ b, ∀ k ∈ (M i).onceKey b, k.Under H :=
  ⟨fun k e => let ⟨_, a, b⟩ := taken i run logged none k e; (Key.passed a b).1, fun s k e => let ⟨_, a, b⟩ := taken i run logged (some s) k e; (Key.passed a b).1⟩
theorem parted (of : Of (fn h) H) (nb : (Z).Clean (short (fn h)) H) {s k qs} (e : k ∈ (M i).keyAt s) (run : Check.Does h k.check () qs) (logged : Logged h H qs) : (M i).PartsAt s σ (oracleAt H k.shape (Dig.ofBytes k.root)) k.sample := by
  have K := R.keysAt i s k e
  obtain ⟨under, same, l⟩ := Key.passed run logged
  exact same ▸ ((Z).start_sound good of (errors := [k.error]) (does_sampling (part := k.part) k.root []) l (by simp) ⟨by decide, by simpa [family] using K.1.2.1, fun _ => trivial⟩
    (R.pointed good e (K.2.1 _ known) (List.length_take_of_le (by have := under.1; omega)) _)).2 nb (K.1.2.2 _ _ (oracleAt_holds ..))
omit R good known [DecidableEq N] in
theorem side_granted {τ b} (parts : ∀ k ∈ (M i).onceKey b, (M i).OnceParts b τ (oracleAt H k.shape (Dig.ofBytes k.root)) k.sample) : let d := (M i).side τ b; (∀ k ∈ d.key, k.2.1.Holds (d.word H)) ∧ d.granted (d.word H) := by
  cases b <;> (unfold Side.word Member.side; dsimp only; generalize (M i).onceKey _ = x at parts ⊢; cases x; exacts [⟨nofun, nofun⟩, ⟨by rintro _ ⟨⟩; exact oracleAt_holds .., by rintro _ ⟨⟩; exact parts _ rfl⟩])
omit R good known [DecidableEq N] in
/-- Where each sample parts its word, the proofs have what they take as true. -/
theorem granted {τ} (parts : ∀ s, ∀ k ∈ (M i).keyAt s, (M i).PartsAt s τ (oracleAt H k.shape (Dig.ofBytes k.root)) k.sample) :
    ((∀ k ∈ ((M i).top τ).key, k.2.1.Holds (((M i).top τ).word H)) ∧ ((M i).top τ).granted (((M i).top τ).word H)) ∧
    ∀ b, let d := (M i).side τ b; (∀ k ∈ d.key, k.2.1.Holds (d.word H)) ∧ d.granted (d.word H) := by
  refine ⟨?_, fun b => side_granted i (parts (some b))⟩
  · unfold Top.word Member.top; dsimp only
    cases e : (M i).key with
    | none => exact ⟨nofun, nofun⟩
    | some k => exact ⟨by rintro _ ⟨⟩; exact oracleAt_holds .., by rintro _ ⟨⟩; exact parts none k e⟩
theorem key_sound (of : Of (fn h) H) (nb : (Z).Clean (short (fn h)) H) {u qs} (run : Check.Does h (M i).front u qs) (logged : Logged h H qs) :
    ((∀ k ∈ ((M i).top σ).key, k.2.1.Holds (((M i).top σ).word H)) ∧ ((M i).top σ).granted (((M i).top σ).word H)) ∧
    ∀ b, let d := (M i).side σ b; (∀ k ∈ d.key, k.2.1.Holds (d.word H)) ∧ d.granted (d.word H) :=
  granted i fun s k e => let ⟨_, a, b⟩ := taken i run logged s k e; R.parted i good known of nb e a b
theorem established (of : Of (fn h) H) (ok : fine σ) (nb : (Z).Clean (short (fn h)) H) (b) (taken : ∀ x ∈ (M i).onceKey b, ∃ qs, Check.Does h x.check () qs ∧ Logged h H qs) :
    let d := (M i).side σ b; let w := d.price round fine σ; ∀ a p, d.part.anchor.2.Holds a → p.length = 32 → d.Sep a p →
      Establishes d.part (oraclesAt H d.key.toList) [] w.1 w.2.2 d.tied a p ∧ (d.part.via d.link).TiesAt [] w.2.1 (fun a data copy => w.2.2 a → d.tied a data copy) a p := fun x y u v w =>
  have key := side_granted (H := H) i fun k e => let ⟨_, a, l⟩ := taken k e; R.parted i good known of nb (s := some b) e a l
  And.imp_left (fun z => ((M i).side σ b).words H ▸ z _ key.1 key.2) (((R.priced i σ).1 b).2.2 ok x y u v w)
/-- What one-time files cost alone, and what they show. -/
theorem lone_costs (bad : ¬ (Z).Clean (short (fn h)) H) (c file) : let W := (Z).weight (short (fn h)) H; let cost b := (M i).errs (some b) + (round + most (((M i).side σ b).price round fine σ).1)
    Check.Costs h H W (loneBy ((M i).onceKey false) (M i).model (M i).pieces c file) (cost false) ∧ Check.Costs h H W (loneBy ((M i).onceKey true) (M i).guard (M i).pieces c file) (cost true) ∧
      cost false + cost true ≤ 4 * round + total + 3 * (1 / 2 ^ 256) := by
  refine ⟨loneBy_costs good (R.string_eq i) (fun u => (dressed (R.begun good known false u)).1) bad (R.key_costs i good known bad (some false)) _ _, loneBy_costs good (R.string_eq i) (fun u => (dressed (R.begun good known true u)).1) bad (R.key_costs i good known bad (some true)) _ _, ?_⟩
  rw [add_assoc (4 * round)]; refine le_trans ?_ (add_le_add le_rfl (R.priced i σ).2.2)
  unfold Prices.cost Member.sampling
  exact le_iff_exists_add.2 ⟨2 * round + most (((M i).side σ false).price round fine σ).2.1 + most (((M i).side σ true).price round fine σ).2.1 + most (((M i).top σ).price round fine σ) + (M i).errs none, by ring⟩
theorem lone_shows (ok : fine σ) (nb : (Z).Clean (short (fn h)) H) {q c log all file r qs} (ended : Ended (places more) q h c log all H) (logged : Logged h H qs) :
    ((∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).model.copies ∧ (M i).model.linked index copy values) → (∀ a d x, (M i).tied σ false a d x → ((M i).extract a).isSome) →
      Check.Does h (loneBy ((M i).onceKey false) (M i).model (M i).pieces c file) r qs → ((M i).model.extractor (M i).extract c log).isSome) ∧
    ((∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).guard.copies ∧ (M i).guard.linked index copy values) → (∀ a d x, (M i).tied σ true a d x → ((M i).extract' a).isSome) →
      Check.Does h (loneBy ((M i).onceKey true) (M i).guard (M i).pieces c file) r qs → ((M i).guard.extractor (M i).extract' c log).isSome) :=
  ⟨fun passes gives does => loneBy_shows («Z» := Z) good (R.string_eq i) (fun u => (dressed (R.begun good known false u)).1) rfl (R.labels i σ false).2.2 (R.samples i σ false) (fun t a p x y z => (R.established i good known ended.of ok nb false t a p x y z).1) passes gives nb ended does logged,
    fun passes gives does => loneBy_shows («Z» := Z) good (R.string_eq i) (fun u => (dressed (R.begun good known true u)).1) rfl (R.labels i σ true).2.2 (R.samples i σ true) (fun t a p x y z => (R.established i good known ended.of ok nb true t a p x y z).1) passes gives nb ended does logged⟩
/-- What the check of a batch costs, refused or accepted. -/
theorem costs [Inhabited O] (bad : ¬ (Z).Clean (short (fn h)) H) (files links) :
    Check.Costs h H ((Z).weight (short (fn h)) H) ((M i).batch c files links) (4 * round + total + 3 * (1 / 2 ^ 256)) := by
  have quiet : ∀ qs, Silent qs → (qs.map ((Z).weight (short (fn h)) H)).sum = 0 := fun _ => Family.weight_silent _ _ H
  have p := R.priced i σ
  have up (e : Bytes → List ℝ≥0∞) (o) : (Z).bound + (e o).sum ≤ round + most e := add_le_add le_rfl (le_iSup (fun o => (e o).sum) o)
  rw [Member.batch_eq]
  refine (Check.costs_bind (B' := 4 * round + (((M i).side σ false).price round fine σ).cost + (((M i).side σ true).price round fine σ).cost + most (((M i).top σ).price round fine σ)) (R.front_costs i good known bad) fun _ l0 r0 => ?_).mono
    (le_of_eq_of_le (by ring) ((add_le_add le_rfl p.2.2).trans_eq (add_assoc (4 * round) ..).symm))
  have under := Roster.under i r0 l0
  obtain ⟨x, y, xy, a, a'⟩ := paysBy (link := (M i).link) (dressed (R.begun (h := h) good known false (under.2 _))) good bad (up _) (up _) c.1 files.weights links.1
  obtain ⟨u, v, uv, b, b'⟩ := paysBy (link := (M i).link') (dressed (R.begun (h := h) good known true (under.2 _))) good bad (up _) (up _) c.2 files.safeguardWeights links.2
  unfold Member.inner Member.resolve Paths.resolve
  simp only [bind_assoc, pure_bind]
  refine Check.costs_silent quiet (Protocol.RoundByRound.Regular.silent_string (protocol := (M i).protocol.toProtocol)) ?_
  rw [R.string_eq]
  refine (Check.costs_bind a fun ⟨f, k⟩ _ ra => Check.costs_bind (B' := y + (v + most (((M i).top σ).price round fine σ))) b fun ⟨g, k'⟩ _ rb =>
    Check.costs_silent quiet (Protocol.RoundByRound.Regular.silent_string (protocol := (M i).protocol.toProtocol)) ?_).mono ?_
  · rw [R.string_eq]
    refine Check.costs_bind (a' _ _ _ _ ra) fun model l1 r1 => Check.costs_bind (b' _ _ _ _ rb) fun guard l2 r2 => ?_
    refine Check.costs_whole (Reading.costs_read fun options _ lo _ => Reading.costs_read fun root _ ls _ => Reading.costs_read fun free _ lf _ => ?_)
    refine Reading.costs_silent quiet (silent_fileHashes _) fun _ => Reading.costs_last ?_ fun _ _ _ => Reading.costs_pure
    obtain ⟨reg, _, _, _, _, -, -, -, -, start⟩ := R.rest_start i good known (check_form Z good r1 l1).2 (check_form Z good r2 l2).2 (framed good (R.labels i σ false).2.2 (part := (M i).model) r1 l1).1 (framed good (R.labels i σ true).2.2 (part := (M i).guard) r2 l2).1 under.1 lo ls lf
    exact ((Z).start_costs good bad default reg (p.2.1.1 ..) start).mono (le_iSup (fun o => (((M i).top σ).price round fine σ o).sum) options)
  · have two (a b c d e : ℝ≥0∞) : a + (b + (c + (d + e))) = a + c + (b + d) + e := by ring
    refine le_of_eq_of_le (two ..) ((add_le_add (add_le_add xy uv) le_rfl).trans ?_)
    exact le_of_eq (by unfold Prices.cost; ring)
/-- What an accepted batch shows. -/
theorem shows (of : Of (fn h) H) (ok : fine σ) (nb : (Z).Clean (short (fn h)) H) {files links root outcome qs}
    (run : Check.Does h ((M i).batch c files links) (root, outcome) qs) (logged : Logged h H qs) : (Framed H (M i).model.frame (digOfDigest c.1) ∧ Framed H (M i).guard.frame (digOfDigest c.2)) ∧ ∃ y y', (((y, digOfDigest c.1) ∈ H ∧ digAt y (M i).model.rootAt ∈ places more y) ∧
      (y', digOfDigest c.2) ∈ H ∧ digAt y' (M i).guard.rootAt ∈ places more y') ∧ ∃ w ∈ (M i).extract ((M i).model.openAt H (digAt y (M i).model.rootAt)), ∀ slot < (M i).slots, ∀ e,
        SealedAt form' (fun _ => True) (M i).slots (M i).masks H (Dig.ofBytes root) slot e → (M i).goal w ((M i).extract' ((M i).guard.openAt H (digAt y' (M i).guard.rootAt))) outcome slot e := by
  have p := R.priced i σ
  rw [Member.batch_eq, Check.does_bind] at run
  obtain ⟨_, _, _, r0, run, rfl⟩ := run
  obtain ⟨l0, logged⟩ := logged_append.1 logged
  have key := R.key_sound i good known of nb r0 l0; have under := Roster.under i r0 l0
  have a := dressed (R.begun (h := h) good known false (under.2 _)); have b := dressed (R.begun (h := h) good known true (under.2 _))
  have sound (s) := R.established i good known of ok nb s (taken i r0 l0 (some s))
  unfold Member.inner Member.resolve Paths.resolve at run
  simp only [bind_assoc, pure_bind] at run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [R.string_eq, Check.does_bind] at run
  obtain ⟨⟨f, k⟩, _, _, ra, run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨⟨g, k'⟩, _, _, rb, run, rfl⟩ := run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [R.string_eq, Check.does_bind] at run
  obtain ⟨model, _, _, r1, run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨guard, _, q, r2, run, rfl⟩ := run
  rw [Reading.does_whole, Reading.read_bind] at run
  obtain ⟨options, _, lo, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨slots, _, ls, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨free, file, lf, -, run⟩ := run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨found, _, q3, _, r3, run, rfl⟩ := run
  rw [Reading.does_pure] at run
  obtain ⟨e, rfl, rfl⟩ := run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  simp only [logged_append] at logged
  obtain ⟨-, la, lb, -, l1, l2, -, l3, -⟩ := logged
  have f1 := framed good (R.labels i σ false).2.2 (part := (M i).model) r1 l1; have f2 := framed good (R.labels i σ true).2.2 (part := (M i).guard) r2 l2
  obtain ⟨reg, x, x', y, y', eo, holds, my, tied, start⟩ := R.rest_start i good known (formBy (link := (M i).link) a good of (R.samples i σ false) (sound false) ra la r1 l1) (formBy (link := (M i).link') b good of (R.samples i σ true) (sound true) rb lb r2 l2) f1.1 f2.1 under.1 lo ls lf
  obtain ⟨w, ew, all⟩ := R.joins _ _ _ _ _ _ _ _ _ _ (tied nb).1 (tied nb).2 (((Z).start_sound good of r3 l3 reg (p.2.1.1 ..) start).2 nb (eo ▸ enforces_mono (fun _ a _ => a) _ (p.2.1.2 ok _ _ _ _ _ _ _ holds.1 holds.2 key.1.1 key.1.2)) key.1.2)
  refine ⟨⟨f1.1, f2.1⟩, y, y', ⟨⟨my.1, f1.2 _ my.1⟩, my.2, f2.2 _ my.2⟩, w, ew, fun slot lt e se => ?_⟩
  have := all slot lt
  rwa [held_eq se] at this
omit good known
/-- The same where more commitments are told: each proof lies under a pair of them, and those under one pair are watched. -/
theorem underKeys [Inhabited O] {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {variants : List Token → List (List Token)} {n queries fields tests : ℕ} (wide : ∀ prompt, (variants prompt).length ≤ n)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (narrow : ∀ x, (more x).length ≤ fields)
    (gate : I → DeterministicOracleAlgorithm Bool) (brief : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H)
    {F Shared Read W G A : Type} (under : Commitment × A → F → Commitment × Commitment) (aim : Commitment × A → Commitment × Commitment) (who : F → I) (files : F → ProofFiles × LinkFiles) (mark : F → Option (Option V) → Read) {shared : F → Shared} {check : Commitment × A → List Token → List Token → F → DeterministicOracleAlgorithm Bool}
    {read : Commitment × A → Shared → List Bytes → DeterministicOracleAlgorithm (ℕ → Option Read)} {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option G} {IsRight}
    (checks : ∀ h c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((gate (who π)).evaluate h && (Check.at h ((M (who π)).client (under c π).1 p o (files π))).isSome))
    (reads : ∀ h c π evidence slot,
      DeterministicOracleAlgorithm.evaluate h (read c (shared π) evidence) slot = some (mark π (if (files π).1.safeguardCommitment = (under c π).2 then some (if (gate (who π)).evaluate h then ((M (who π)).unveil (under c π) (files π) evidence).evaluate h slot else none) else none)))
    (gives : ∀ c log π p o r, (under c π = aim c → ∃ w ∈ (M (who π)).model.extractor (M (who π)).extract (aim c).1 log, (Told more (gate (who π)) (M (who π)).model.frame (aim c).1 log ∧ (M (who π)).claim w p o) ∧
      ∀ u ∈ r, Told more (gate (who π)) (M (who π)).guard.frame (aim c).2 log ∧ ∃ g ∈ (M (who π)).guard.extractor (M (who π)).extract' (aim c).2 log, ∀ v ∈ u, (M (who π)).IsRight w g p o v) → ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, IsRight w g p o (mark π r)) :
    VerdictsSoundAdaptiveAtEach (⟨F, Shared, List Bytes, Read, shared, fun π => number (((files π).1.client.drop 1).take 4), check, read⟩ : BitCheck A) variants e e' IsRight
      fun q k => q * round + k * (tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + collisionErrorAt (10 + fields) (q + k * (tests + queries + n * 35 + 2 ^ 32 * 34)) := by
  intro cq pq k State committer hc provider hp
  let bitCheck : BitCheck A := ⟨F, Shared, List Bytes, Read, shared, fun π => number (((files π).1.client.drop 1).take 4), check, read⟩
  let plain (c : Commitment × A) (π : F) := (M (who π)).batch ((under c π).1, (files π).1.safeguardCommitment) (files π).1 (files π).2
  let batch (c) (π : F) := liftM (gate (who π)) >>= fun ok : Bool => if ok then plain c π else failure
  have gated h c π : Check.at h (batch c π) = (if (gate (who π)).evaluate h then Check.at h (plain c π) else none) ∧
      Check.asked h (batch c π) = asks h (gate (who π)) ++ if (gate (who π)).evaluate h then Check.asked h (plain c π) else [] := by
    rw [Check.asked_bind, Check.at_bind, Check.at_liftM, show Check.asked h (liftM (gate (who π))) = _ from (Check.does_liftM.2 ⟨rfl, rfl⟩).2]
    cases (gate (who π)).evaluate h <;> exact ⟨rfl, rfl⟩
  let once (c : Commitment × A) (v : List Token × List Token × F × List Bytes) : DeterministicOracleAlgorithm (List (List Token × Bool) × List (Option (ℕ × V))) :=
    (M (who v.2.2.1)).protocol.thenAll (batch c v.2.2.1) false (variants v.1) v.2.1 (files v.2.2.1).1 v.2.2.2
  let seen' (c : Commitment × A) (π : F) (r : List (Option (ℕ × V))) (slot : ℕ) := if (files π).1.safeguardCommitment = (under c π).2 then some (((M (who π)).protocol.together r).bind (·.lookup slot)) else none
  let told (c : Commitment × A) (v : List Token × List Token × F × List Bytes) (r : List (List Token × Bool) × List (Option (ℕ × V))) : List (List Token × Bool) × (ℕ → Option Read) :=
    ((variants v.1).map fun p => (p, decide ((p, true) ∈ r.1)), fun slot => some (mark v.2.2.1 (seen' c v.2.2.1 r.2 slot)))
  have same : ∀ h (c : Commitment × A) v, (bitCheck.answer variants c v).evaluate h = told c v ((once c v).evaluate h) := by
    rintro h c ⟨p, o, π, evidence⟩
    rw [evaluate_answer]
    refine Prod.ext (List.map_congr_left fun v vm => congrArg (Prod.mk v) ((checks h c v o π).trans (Bool.eq_iff_iff.2 ?_))) (funext fun slot => (reads h c π evidence slot).trans (congrArg (some <| mark π ·) ?_))
    · rw [decide_eq_true_iff, thenAll_yes h vm, (gated ..).1]
      cases (gate (who π)).evaluate h; · simp
      rw [Bool.true_and, Member.client, Check.at_bind]; rfl
    · dsimp only [seen']
      by_cases z : (files π).1.safeguardCommitment = (under c π).2; swap; · rw [if_neg z, if_neg z]
      rw [if_pos z, if_pos z]
      refine congrArg some (.trans ?_ (thenAll_read (protocol := (M (who π)).protocol.toProtocol) h slot))
      rw [(gated ..).1]; cases (gate (who π)).evaluate h; · rfl
      simp only [Member.unveil, evaluate_bind, evaluate_pure, if_true]
      rw [← Check.at_bind]
      simp only [plain, z]; rfl
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (game (family M round fine more Known) (k := 10 + fields) (fun x => ((List.length_append ..).trans_le (add_le_add le_rfl (narrow x))).trans (le_max_right ..)) (Fine := fun g => fine (pieceOf g)) rare (aim · |>.1) (aim · |>.2) (n := k) (party := fun c s => (provider s).map id (told c)) (answer := once)
    (res := fun c log r => ∃ x ∈ r, ∃ q, (q, true) ∈ x.2.1 ∧ ¬ ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, IsRight w g q x.1.2.1 (mark x.1.2.2.1 (seen' c x.1.2.2.1 x.2.2 (bitCheck.slot x.1.2.2.1))))
    (E := {p | p}) hc (fun c s => (hp s).map _ _) (fun c v => ?_) fun h c s log sent H sends both ok yes => ?_)
  · show eventProbability ((committer.withQueryLog.bind fun a => ((provider a.1.2).interact (bitCheck.answer variants a.1.1)).bind fun r => .done (e a.1.1.1 a.2, e' a.1.1.2 a.2, r)).run h) _ ≤ _
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
    refine ManyProofsKit.ep_bind_le fun a => ?_
    rw [ep_map, ep_map]
    refine AdaptiveParty.interact_move id (told a.1.1) h _ _ (same h _) _ _ _ ?_
    rintro r ⟨p, o, proof, evidence, decisions, readings, variant, mem, yes, u, mu, no⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.1 mem
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((same h _ _).symm.trans e')
    obtain ⟨v, vm, e⟩ := List.mem_map.1 yes
    have e1 : v = variant := (Prod.mk.inj e).1
    have e2 := of_decide_eq_true (Prod.mk.inj e).2
    subst e1
    obtain rfl := Option.some.inj mu
    exact ⟨_, List.mem_map.2 ⟨_, hx, rfl⟩, v, e2, no⟩
  · refine thenAll_bound (rest := fun _ => failure) ?_ ⟨R.slots _, le_rfl⟩ (wide _)
    rw [OptionT.run_bind, Option.elimM]
    have := FewAlg.queryBound (show FewAlg (batch c v.2.2.1).run (tests + queries) _ from Counted.step (Q := Any) (liftC (brief _)) (fun ok _ => by cases ok; exacts [failC, few_le (few ..) (by omega)]) (by omega))
    rw [← bind_pure (OptionT.run _)] at this
    exact bound_swap (k := 0) (fun b m _ => by cases b <;> cases m <;> trivial) _ _ this
  · have ended := both _ List.mem_cons_self
    have good : Game.Good (places more) H := ended.good
    have logged : ∀ x ∈ sent, Logged h H (asks h (once c x)) := fun x mx y hy => ended.logged y (List.mem_flatMap.2 ⟨x, mx, hy⟩)
    obtain ⟨x, me, q, mem, no⟩ := yes
    obtain ⟨⟨p, o, π, evidence⟩, mv₀, rfl⟩ := List.mem_map.1 me
    have shown : ¬ (family M round fine more Known).Clean (short (fn h)) H := fun nb => by
      have l₀ := logged _ mv₀
      dsimp only [once, seen'] at mem no l₀
      rw [thenAll_evaluate] at mem no
      rw [thenAll_asks] at l₀
      rcases eb : Check.at h (batch c π) with _ | ⟨root, outcome⟩
      · rw [eb] at mem
        cases mem
      rw [eb, Option.elim_some] at mem no l₀
      rw [logged_append, logged_append, (gated ..).2, logged_append] at l₀
      rw [(gated ..).1, Option.ite_none_right_eq_some] at eb
      rw [if_pos eb.1] at l₀
      obtain ⟨q', hq, z⟩ := List.mem_map.1 mem
      obtain ⟨rfl, pass⟩ := Prod.mk.inj z
      obtain ⟨⟨⟩, pass⟩ := Option.isSome_iff_exists.1 pass
      obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := (M (who π)).protocol.toProtocol) good (Check.does_of_at pass) fun y hy => l₀.2.1 y (List.mem_flatMap.2 ⟨q', hq, hy⟩)
      obtain ⟨frames, y, y', ⟨my, my'⟩, w, ew, all⟩ := R.shows (who π) good (opens _ _ _ l₀.1.1 eb.1) ended.of ok nb (Check.does_of_at eb.2) l₀.1.2
      have s := sealed (Fits := fun _ => True) ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, R.words _ _ _ _ _ _ holds⟩
      obtain ⟨g, eg, right⟩ := all _ lt _ s q' rfl holds
      have p := (R.priced (who π) (pieceOf (short (fn h)))).1
      have told {f d} (m : d ∈ [(aim c).1, (aim c).2]) (q : Framed H f (digOfDigest d)) : Told more (gate (who π)) f d log :=
        let ⟨L, s, e, k⟩ := (both d m).first; ⟨h, L, H, good, s, e, l₀.1.1, eb.1, q.imp fun _ q => ⟨q.1, k _ q.2⟩⟩
      refine no (gives _ _ π _ _ _ fun at' => ?_); rw [at'] at my frames ⊢
      refine ⟨w, (ended.extractor _ _ (p false).1.1 my.1 my.2).trans ew, ⟨told (.head _) frames.1, right.1⟩, fun u hu => ?_⟩
      obtain ⟨z, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hu
      refine ⟨told (by simp) (z ▸ frames.2), g, ((both (aim c).2 (by simp)).extractor _ _ (p true).1.1 (z ▸ my'.1) my'.2).trans eg, fun u hu => right.2 u ?_⟩
      obtain ⟨verdicts, ht, hl⟩ := Option.bind_eq_some_iff.1 hu
      obtain ⟨vs, hm, hp'⟩ := Option.bind_eq_some_iff.1 ht
      split at hp'
      swap
      · cases hp'
      obtain rfl := Option.some.inj hp'
      have inside := mem_of_lookup_nat hl
      dsimp only at hm
      by_cases z : evidence.length = (M (who π)).slots
      swap
      · rw [if_neg z, List.mapM_nil] at hm
        obtain rfl : [] = vs := Option.some.inj hm
        cases inside
      rw [if_pos z, option_mapM_id] at hm
      rw [if_pos z] at l₀
      obtain ⟨file, mf, ef⟩ := (mem_of_mapM hm).2 _ inside
      exact ((slot_read (protocol := (M (who π)).protocol.toProtocol) (Check.does_of_at ef)).2 _ H good fun y hy => l₀.2.2 y (List.mem_flatMap.2 ⟨file, mf, hy⟩)).2 _ _ s
    refine ⟨shown, (sum_toFinset_le _ _).trans ?_⟩
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine (List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 fun x mx => ?_)).trans (by rw [List.length_map, nsmul_eq_mul]; gcongr; exact sends_le ((hp s).map _ _) sends)
    have l := logged x mx
    dsimp only [once, Function.comp] at l ⊢
    rw [thenAll_asks] at l ⊢
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ H (qs := Option.elim ..) ?_, add_zero]
    · rw [logged_append, (gated ..).2, logged_append] at l
      rw [(gated ..).2, List.map_append, List.sum_append]
      refine add_le_add ((List.sum_le_card_nsmul _ round (List.forall_mem_map.2 fun _ _ => iSup₂_le fun _ _ => Family.price_le ..)).trans (by rw [List.length_map, nsmul_eq_mul]; gcongr; exact asks_le (brief _))) ?_
      split; swap; · exact zero_le
      rw [if_pos ‹_›] at l; exact R.costs _ good (opens _ _ _ l.1.1 ‹_›) shown _ _ l.1.2
    cases Check.at h (batch c x.2.2.1) with
    | none => exact silent_nil
    | some b =>
      refine silent_append.2 ⟨fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent (M (who x.2.2.1)).protocol.toProtocol false p _ _ b h y hy, ?_⟩
      split
      · exact fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent (M (who x.2.2.1)).protocol.toProtocol b file h y hy
      · exact silent_nil
/-- **Many proofs, each at a member of the prover's choice.** -/
theorem memberKeys [Inhabited O] {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {variants : List Token → List (List Token)} {n queries fields tests : ℕ} (wide : ∀ prompt, (variants prompt).length ≤ n)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (narrow : ∀ x, (more x).length ≤ fields)
    (gate : I → DeterministicOracleAlgorithm Bool) (brief : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H)
    {F Shared Read W G : Type} (who : F → I) (files : F → ProofFiles × LinkFiles) (mark : F → Option (Option V) → Read) {shared : F → Shared} {check : Commitment × Commitment → List Token → List Token → F → DeterministicOracleAlgorithm Bool}
    {read : Commitment × Commitment → Shared → List Bytes → DeterministicOracleAlgorithm (ℕ → Option Read)} {e : Commitment → QueryLog → Option W} {e' : Commitment → QueryLog → Option G} {IsRight}
    (checks : ∀ h c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((gate (who π)).evaluate h && (Check.at h ((M (who π)).client c.1 p o (files π))).isSome))
    (reads : ∀ h c π evidence slot,
      DeterministicOracleAlgorithm.evaluate h (read c (shared π) evidence) slot = some (mark π (if (files π).1.safeguardCommitment = c.2 then some (if (gate (who π)).evaluate h then ((M (who π)).unveil c (files π) evidence).evaluate h slot else none) else none)))
    (gives : ∀ c c' log π p o r, ∀ w ∈ (M (who π)).model.extractor (M (who π)).extract c log, Told more (gate (who π)) (M (who π)).model.frame c log ∧ (M (who π)).claim w p o →
      (∀ u ∈ r, Told more (gate (who π)) (M (who π)).guard.frame c' log ∧ ∃ g ∈ (M (who π)).guard.extractor (M (who π)).extract' c' log, ∀ v ∈ u, (M (who π)).IsRight w g p o v) → ∃ w ∈ e c log, ∃ g ∈ e' c' log, IsRight w g p o (mark π r)) :
    VerdictsSoundAdaptiveAtEach (⟨F, Shared, List Bytes, Read, shared, fun π => number (((files π).1.client.drop 1).take 4), check, read⟩ : BitCheck) variants e e' IsRight
      fun q k => q * round + k * (tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + collisionErrorAt (10 + fields) (q + k * (tests + queries + n * 35 + 2 ^ 32 * 34)) :=
  R.underKeys rare wide few narrow gate brief opens (fun c _ => c) id who files mark checks reads fun _ log π p o r k => let ⟨w, a, b, d⟩ := k rfl; gives _ _ log π p o r w a b d
/-- Both for members without a key. -/
theorem anyUnder [Inhabited O] {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {variants : List Token → List (List Token)} {n queries fields tests : ℕ} (wide : ∀ prompt, (variants prompt).length ≤ n)
    (few : ∀ i c files links, Few ((M i).protocol.linkedBatch (M i).protocol.links c files links) queries Any) (narrow : ∀ x, (more x).length ≤ fields)
    (gate : I → DeterministicOracleAlgorithm Bool) (brief : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H)
    {F Shared Read W G A : Type} (under : Commitment × A → F → Commitment × Commitment) (aim : Commitment × A → Commitment × Commitment) (who : F → I) (files : F → ProofFiles × LinkFiles) (mark : F → Option (Option V) → Read) {shared : F → Shared} {check : Commitment × A → List Token → List Token → F → DeterministicOracleAlgorithm Bool}
    {read : Commitment × A → Shared → List Bytes → DeterministicOracleAlgorithm (ℕ → Option Read)} {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option G} {IsRight}
    (checks : ∀ h c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((gate (who π)).evaluate h && (Check.at h ((M (who π)).protocol.check false (under c π).1 p o (files π))).isSome))
    (reads : ∀ h c π evidence slot, let B := compileBitCheckLinked (M (who π)).protocol false
      DeterministicOracleAlgorithm.evaluate h (read c (shared π) evidence) slot = some (mark π (if (files π).1.safeguardCommitment = (under c π).2 then some (if (gate (who π)).evaluate h then (B.read (under c π) (B.shared (files π)) evidence).evaluate h slot else none) else none)))
    (gives : ∀ c log π p o r, (under c π = aim c → ∃ w ∈ (M (who π)).model.extractor (M (who π)).extract (aim c).1 log, (Told more (gate (who π)) (M (who π)).model.frame (aim c).1 log ∧ (M (who π)).claim w p o) ∧
      ∀ u ∈ r, Told more (gate (who π)) (M (who π)).guard.frame (aim c).2 log ∧ ∃ g ∈ (M (who π)).guard.extractor (M (who π)).extract' (aim c).2 log, ∀ v ∈ u, (M (who π)).IsRight w g p o v) → ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, IsRight w g p o (mark π r)) (bare : ∀ i, (M i).Plain := by exact fun _ => ⟨rfl, fun _ => rfl⟩) :
    VerdictsSoundAdaptiveAtEach (⟨F, Shared, List Bytes, Read, shared, fun π => number (((files π).1.client.drop 1).take 4), check, read⟩ : BitCheck A) variants e e' IsRight
      fun q k => q * round + k * (tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + collisionErrorAt (10 + fields) (q + k * (tests + queries + n * 35 + 2 ^ 32 * 34)) :=
  R.underKeys rare wide (fun i c f l => Member.batch_none (bare i) c f l ▸ few i c f l) narrow gate brief opens under aim who files mark (fun h c p o π => Member.client_none (h := h) (bare _) .. ▸ checks h c p o π)
    (fun h c π y slot => Member.unveil_none (h := h) (bare _) .. ▸ reads h c π y slot) gives
end Roster
end KL.AnyFiles
