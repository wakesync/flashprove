-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarWide.lean: a service with one more mode, which opens its first copies, meets the same premises. -/
import KL.StarSolo
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Counted
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
section
variable {α β W S V : Type}
theorem few_reach {P : α → Prop} : ∀ {x : DA α} {q}, Few x q Any → (∀ y, Reach x y → P y) → Few x q P
  | .done y, _, _, k => k y (.done y)
  | .query _ _, _, u, k => ⟨u.1, fun d => few_reach (u.2 d) fun y r => k y (.query d r)⟩
theorem Reach.of_bind {f : α → DA β} {z} : ∀ {x : DA α}, Reach (x >>= f) z → ∃ y, Reach x y ∧ Reach (f y) z
  | .done y, r => ⟨y, .done y, r⟩
  | .query _ _, .query d r => (of_bind r).imp fun _ k => ⟨.query d k.1, k.2⟩
theorem few_one (p : Protocol W S V) (c : p.Committers) (prover : p.Prover) (names) (one : p.slots = 1) (plain : p.model.publicFiles = []) {a} (made : Few (p.release c) a Any) (string : p.randomString.length ≤ a)
    (runs : ∀ s u v second t trees file, Few ((prover.attempts s u v second).2.run t trees file) 1 Any) : Few (p.prove c prover names) (2 * a + 16) Any := by
  have part {A} (q : Committed p.Name A) (s v y) (r : Reach (q.release s v) y) (n) : Few (y.statement n) 2 Any := by
    iterate 9 obtain ⟨_, -, r⟩ := r.of_bind
    cases r; exact ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩
  have any (s) : ∀ (o : Option (Committed p.Name S)) (k : ∀ q, o = some q → q.Prover) y, Reach (o.pelim (pure {}) fun q e => q.release s (k q e)) y → ∀ n, Few (y.statement n) 2 Any
    | none, _, _, .done _ => fun _ => trivial
    | some _, _, y, r => part _ _ _ y r
  replace made := few_reach (P := fun y => ∀ n, Few (y.1.statement n) 2 Any ∧ Few (y.2.statement n) 2 Any) made fun y r n => by
    obtain ⟨_, -, r⟩ := r.of_bind; obtain ⟨_, u, r⟩ := r.of_bind; obtain ⟨_, v, r⟩ := r.of_bind
    cases r; exact ⟨part _ _ _ _ u n, any _ _ _ _ v n⟩
  have try' (s u v second label o trees) : Few (chain zeros label o >>= fun t => (prover.attempts s u v second).2.run t trees [] >>= fun r => pure ((prover.attempts s u v second).1, r)) 2 Any :=
    step (few_chain ..) (fun _ _ => step (runs ..) (fun _ _ => done trivial) le_rfl) one_le_two
  simp only [Protocol.prove, Protocol.writeBatch, Protocol.seals, Committed.fileHashes, one, plain, List.range_one, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, bind_assoc, pure_bind, levels_one]
  refine step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => step (a := 1) (P := Any) (by split; exacts [few_hash _, done trivial]) (fun _ _ => step made (fun y k => step (few_hash _) (fun _ _ =>
    step (k _).1 (fun _ _ => step (k _).2 (fun _ _ => step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => step (a := 4) (P := Any) (step (try' ..) (fun _ _ => by split; exacts [try' .., done trivial]) (by decide))
    (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> omega
theorem fresh_seat {p : Protocol W S V} (one : p.slots = 1) {tries} (same : ∀ s a b o q salt, Attempts.withSalt (tries s a b) o q salt = tries s a b) (x : α) (length replace) (kind : Protocol.Prover.Resalts length replace) :
    FreshIn (lawOf (withSalts (.done ()) 2 2 40)) (fun t => ((⟨1, zeros, blankSeat t.2, tries⟩ : p.Prover), x)) length fun salt both => (replace salt both.1, both.2) := by
  cases kind with
  | seat slot low _ put mem =>
    obtain rfl : slot = 0 := Nat.lt_one_iff.1 (low.trans_eq one)
    refine freshIn_withSalts fun z => .inl ?_
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [refine ⟨0, by omega, 0, by omega, 0, by omega, rfl, ?_⟩; refine ⟨0, by omega, 0, by omega, 1, by omega, rfl, ?_⟩;
      refine ⟨1, by omega, 0, by omega, 0, by omega, rfl, ?_⟩; refine ⟨1, by omega, 0, by omega, 1, by omega, rfl, ?_⟩] <;>
    · refine fun ρ salt => Prod.ext (congrArg (Protocol.Prover.mk _ _ · _) (funext fun n => ?_)) rfl
      by_cases e : n = 0 <;> simp [e, blankSeat]
  | proof oracle place => exact freshIn_withSalts fun z => .inr fun _ _ => by simp only [same]
end
namespace Node
variable {Report : Type} (A : Node Report) (lists : Bool → List (List ℕ))
def name (c : Bool) : A.first.Name := bif c then A.first.safeguard.elim A.first.model.copy.1 (·.copy.1) else A.first.model.copy.1
def asked : List (Bool × List ℕ) := (lists false).map (false, ·) ++ (lists true).map (true, ·)
def head (a b : Bytes × Bytes) : Bytes := spelt ((a, b), hollows ((asked lists).map fun x => (A.shape x.1, x.2)))
def shows (a b : Bytes × Bytes) : Strategy A.first.Name (Unit × Bool) := telling (A.head lists a b) (showing ((asked lists).map fun x => (A.name x.1, x.2)))
abbrev Reel : A.T.Mode ⊕ Unit → Type | .inl m => A.Tape m | .inr _ => Unit × Salts
def wide : Honest (T := types A.T Unit) (family A.honest Unit) A.Secrets A.Reel Report where
  committers | .inl m, x, r => A.honest.committers m x r | .inr _, x, r => ⟨(A.honest.committers A.honest.first x r).model, (A.honest.committers A.honest.first x r).safeguard⟩
  strategy | .inl m, x, r, t, texts => A.honest.strategy m x r t texts | .inr _, _, _, t, _ => ⟨1, zeros, blankSeat t.2, fun _ a b _ => ([0, 0], A.shows lists a b)⟩
  slot {m} := match m with | .inl _ => A.honest.slot | .inr _ => fun _ i => i
  seededTape | .inl m => A.honest.seededTape m | .inr _ => withSalts (.done ()) 2 2 40
  sample := A.honest.sample
  first := .inl A.honest.first
  relation x | .inl m => A.honest.relation x m | .inr _ => fun _ _ => False
  reports x | .inl m => A.honest.reports x m | .inr _ => fun _ _ => []
  verdictOf := A.honest.verdictOf
  Valid := A.honest.Valid
  blank := A.honest.blank
  masks | .inl m => A.honest.masks m | .inr _ => fun _ _ _ _ => none
  verdictMasks | .inl m => A.honest.verdictMasks m | .inr _ => fun _ _ _ => []
def wideLater : LinkStrategies (T := types A.T Unit) (family A.honest Unit) A.Secrets A.Reel where
  links | .inl m => A.later.links m | .inr _ => ⟨(A.later.links A.honest.first).model, (A.later.links A.honest.first).safeguard⟩
  Fresh := A.later.Fresh
  draw := A.later.draw
  provers | .inl m => A.later.provers m | .inr _ => A.later.provers A.honest.first
  strategy | .inl m => A.later.strategy m | .inr _ => fun _ _ _ t _ => ⟨1, zeros, blankSeat t.2, fun _ _ _ _ => ([0, 0], .done ((), true))⟩
def wideTold (x : A.Secrets) : VerifiableInference.Batch (A.T.Mode ⊕ Unit) → BatchLeak Report | ⟨.inl m, members⟩ => A.told x ⟨m, members⟩ | ⟨.inr _, _⟩ => (([], []), [])
/-- **The service with one more mode**, which opens the first copies at the lists. -/
abbrev showing : Node Report := ⟨types A.T Unit, A.Safeguard, A.Verdict, A.Secrets, A.Reel, family A.honest Unit, A.wide lists, A.wideLater, widerBudget A.budget 1, A.wideTold, widerAdmits A.admits⟩
/-- Reads the file of that mode. -/
def read (c : Commitment) (f : ProofFiles) : DA (List Bytes × (Bool → Side)) := do
  let a ← statementOf A.first.model.indexLength c f.weights f.names
  let b ← statementOf (A.first.safeguard.elim 0 (·.indexLength)) f.safeguardCommitment f.safeguardWeights f.safeguardNames
  let r := (decode (f.batch.drop 66)).getD ((default, default), [])
  pure (← drawString A.first.randomString, fun c => ⟨bif c then b else a, bif c then r.1.2 else r.1.1, [], fun l => (((asked lists).zip r.2).lookup (c, l)).elim [] Step.bytes⟩)
def more (sizes : ProverSizes) (many : ℕ) : ProverSizes := { sizes with moves := sizes.moves + (many + 2), states := sizes.states + 1, batch := sizes.batch + 2 }
theorem mem_asked {c l} : (c, l) ∈ asked lists ↔ l ∈ lists c := by cases c <;> simp [asked]
variable {A lists} {bounds sizes opens asks} (good : A.Good bounds sizes opens asks) (inner : ∀ c, ∀ place ∈ (lists c).flatten, place < (A.shape c).leaves) (few : ∀ c, (lists c).flatten.toFinset.card ≤ bounds.opens)
theorem look_two {G} (has : A.first.safeguard = some G) (ne : G.copy.1 ≠ A.first.model.copy.1) {X : Type} (u v : X) (c) : [(A.first.model.copy.1, u), (G.copy.1, v)].lookup (A.name c) = some (bif c then v else u) := by
  cases c <;> simp [name, has, List.lookup_cons, beq_false_of_ne ne]
include good
theorem single : (PMF.uniformOfFintype (Fin (A.first.model.copies - 1 + 1))).map (·.val + 1) = PMF.pure 1 :=
  (congrArg (PMF.map · _) (funext fun j => by have := j.2; have := (good.plain A.honest.first).1.2.2.2; show _ = 1; unfold first at *; omega)).trans (PMF.map_const _ 1)
omit good in
theorem sure {Ω V : Type} {μ : PMF Ω} {kept} {view : Ω → V} {v} (e : ∀ t, view t = v) : Dominated μ kept view (PMF.pure v) := fun seen => by
  rw [PMF.pure_apply]; split
  · exact event_le_one ..
  · next ne => exact event_none fun t _ m => ne (m.2.symm.trans (e t))
include inner
theorem played (x s members coins r t) : let b : Before (types A.T Unit) A.Secrets := ⟨x, s, ⟨.inr (), members⟩, coins, r⟩
    let seen := ((A.wide lists).offline (.inr ()) x s coins r).zipIdx.map fun (one, i) => one.at fun _ => (lists (i == 1)).flatten.toFinset; let d := seen.map (·.data 1)
    ((A.wide lists).attempt b t).2.Regular (((A.wide lists).copies b t).map fun o => (o.1, o.2.1)) 0 ∧ ∀ τ, (A.wide lists).play b t τ = ⟨.message (A.head lists (d.getD 0 default) (d.getD 1 default)) :: .answer [] [] false [] ::
      (asked lists).map fun z => .answer [A.name z.1] z.2 false [z.2.map ((seen.map (·.table 1)).getD z.1.toNat default)], ((), true), []⟩ := by
  obtain ⟨a, G, has, b, ne⟩ := good.plain A.honest.first
  have two : (A.wide lists).held (.inr ()) x s coins r = _ := held_two G has x s coins r
  have shape c : A.shape c = bif c then G.copy.2 else A.first.model.copy.2 := by rw [Node.shape, show A.first.safeguard = _ from has]; rfl
  simp only [Honest.play, Honest.attempt, Honest.attempts, Honest.copies, Honest.offline, two]
  refine ⟨⟨nofun, ?_⟩, fun τ => (showing_play ..).trans ?_⟩
  · simp only [ite_self, Bool.false_eq_true, if_false]
    exact (showing_facts _ _).2.2.2.1 (List.forall_mem_map.2 fun z m => ⟨_, look_two has ne _ _ _, fun p v => shape _ ▸ inner _ p (List.mem_flatten.2 ⟨_, (mem_asked _).1 m, v⟩)⟩)
  refine congrArg (fun l => Play.mk (_ :: _ :: l) _ _) (List.map_map.trans (List.map_congr_left fun ⟨c, l⟩ m => congrArg (Move.answer _ _ _) ?_))
  erw [look_two has ne]
  refine congrArg ([·]) (List.map_congr_left fun p v => ?_)
  have w := List.mem_flatten.2 ⟨_, (mem_asked _).1 m, v⟩; have lt := shape _ ▸ inner _ p w
  cases c
  exacts [((if_pos (List.mem_toFinset.2 w)).trans (if_pos ⟨a.2.2.2.ge, lt⟩)).symm, ((if_pos (List.mem_toFinset.2 w)).trans (if_pos ⟨b.2.2.2.ge, lt⟩)).symm]
include few
def wideHides : (A.wide lists).Hides (fun x b => PMF.pure (A.wideTold x b)) (widerAdmits A.admits) bounds :=
  have empty {x s members coins r} (run : (A.wide lists).Runs ⟨x, s, ⟨.inr (), members⟩, coins, r⟩ (widerAdmits A.admits)) : members = [] := run.1.elim (fun h => List.map_eq_nil_iff.1 h.2) And.right
  let h := good.hides
  { h with
    places | .inl m => h.places m | .inr _ => fun _ _ i => (lists (i == 1)).flatten.toFinset
    online | .inl m => h.online m | .inr _ => fun _ _ _ d tables => PMF.pure (zeros, [0, 0], .message (A.head lists (d.getD 0 default) (d.getD 1 default)) :: .answer [] [] false [] ::
      (asked lists).map fun z => .answer [A.name z.1] z.2 false [z.2.map (tables.getD z.1.toNat default)], ())
    batch
    | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => h.batch ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
    | ⟨x, s, ⟨.inr (), members⟩, coins, r⟩, τ, run => by
      obtain rfl := empty run
      intro shown
      erw [single good]
      simp only [bind, pure, PMF.pure_bind]
      exact sure fun t => by simp only [Honest.view, (played good inner x s [] coins r t).2]; rfl
    few | .inl m => h.few m | .inr _ => fun _ _ _ => few _
    masks
    | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => h.masks ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
    | ⟨x, s, ⟨.inr (), members⟩, coins, r⟩, τ, run => by
      obtain rfl := empty run
      exact fun _ _ _ _ => ⟨nofun, fun _ _ _ => rfl⟩
    abortOnline
    | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, run => h.abortOnline ⟨x, s, ⟨m, members⟩, coins, r⟩ run
    | ⟨_, _, ⟨.inr _, _⟩, _, _⟩, _ => (le_of_eq (ENNReal.tsum_eq_zero.2 fun _ => mul_eq_zero_of_right _ (showing_facts [] _).2.2.1)).trans zero_le
    leavesOnline
    | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => h.leavesOnline ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
    | ⟨x, s, ⟨.inr (), members⟩, coins, r⟩, τ, run => KL.unguessable_none fun t _ => by rw [(played good inner x s members coins r t).2]; rfl }
omit inner few
def afterHides {n} (h : (A.honest.atLink A.later n).Hides (fun x b => PMF.pure (A.told x b)) A.admits { bounds with spare := 0 }) :
    ((A.wide lists).atLink A.wideLater n).Hides (fun x b => PMF.pure (A.wideTold x b)) (widerAdmits A.admits) { bounds with spare := 0 } :=
  have empty {x s members coins r} (run : ((A.wide lists).atLink A.wideLater n).Runs ⟨x, s, ⟨.inr (), members⟩, coins, r⟩ (widerAdmits A.admits)) : members = [] := run.1.elim (fun h => List.map_eq_nil_iff.1 h.2) And.right
  { h with
    places | .inl m => h.places m | .inr _ => fun _ _ _ => ∅
    online | .inl m => h.online m | .inr _ => fun _ _ _ _ _ => PMF.pure (zeros, [0, 0], [], ())
    batch
    | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => h.batch ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
    | ⟨x, s, ⟨.inr (), members⟩, coins, r⟩, τ, run => by
      obtain rfl := empty run
      intro shown
      erw [single good]
      simp only [bind, pure, PMF.pure_bind]
      exact sure fun _ => rfl
    few | .inl m => h.few m | .inr _ => fun _ _ _ => Nat.zero_le _
    masks
    | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => h.masks ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
    | ⟨x, s, ⟨.inr (), members⟩, coins, r⟩, τ, run => by
      obtain rfl := empty run
      exact fun _ _ _ _ => ⟨nofun, fun _ _ _ => rfl⟩
    abortOnline
    | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, run => h.abortOnline ⟨x, s, ⟨m, members⟩, coins, r⟩ run
    | ⟨_, _, ⟨.inr _, _⟩, _, _⟩, _ => (le_of_eq (ENNReal.tsum_eq_zero.2 fun _ => mul_eq_zero_of_right _ (if_pos rfl))).trans zero_le
    leavesOnline
    | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => h.leavesOnline ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
    | ⟨x, s, ⟨.inr _, members⟩, coins, r⟩, τ, run => KL.unguessable_none fun _ _ => rfl }
include inner few
def wideGood : (A.showing lists).Good bounds (more sizes (asked lists).length) opens (2 * asks + 16) :=
  have up {α : Type} {N : Type} [DecidableEq N] {a : Attempts N α} {o} (h : a.Small o sizes) : a.Small o (more sizes (asked lists).length) :=
    ⟨h.1, h.2.1, fun τ => ⟨(h.2.2 τ).1.trans (Nat.le_add_right ..), (h.2.2 τ).2.1.trans (Nat.le_add_right ..), (h.2.2 τ).2.2⟩⟩
  have runs (a b t trees file) : Few ((A.shows lists a b).run t trees file) 1 Any := few_telling (fun t u v w => Counted.mono ((showing_facts [] _).2.2.2.2 t u v w) (fun _ _ => trivial) le_rfl) ..
  have write {N : Type} [DecidableEq N] {s : Strategy N (Unit × Bool)} (k : ∀ t trees file, Few (s.run t trees file) 1 Any) (label o trees) : (Attempts.write (fun _ => ([0, 0], s)) false label o trees).asExperimentStep.QueryBound (sizes.batch + 2) :=
    FewAlg.queryBound (Q := Any) (step (m := DA) (a := 2) (P := Any) (step (few_chain ..) (fun _ _ => step (k ..) (fun _ _ => done trivial) le_rfl) one_le_two) (fun _ _ => by rw [if_neg fun c => Bool.false_ne_true c.1]; exact done trivial) (Nat.le_add_left ..))
  have draws : ∀ m, ((A.wide lists).seededTape m).QueryBound 0 := fun | .inl m => good.form.draws.2 m | .inr _ => withSalts_noQuery (by trivial) ..
  have slots : 0 < 1 ∧ 1 ≤ sizes.slots := ⟨Nat.one_pos, (good.form.slots A.honest.first).1.trans_le (good.form.slots _).2⟩
  have dull {N : Type} (o q salt) : Attempts.withSalt (Name := N) (fun _ => ([0, 0], .done ((), true))) o q salt = fun _ => ([0, 0], .done ((), true)) := funext fun c => by cases c <;> rfl
  have le : asks ≤ 2 * asks + 16 := by omega
  { hides := wideHides good inner few
    form :=
      { draws := ⟨good.form.draws.1, draws⟩
        oneRelease := fun | .inl m => good.form.oneRelease m | .inr _ => fun _ _ => rfl
        slots := fun | .inl m => good.form.slots m | .inr _ => slots
        offline := fun x s c k r m => ⟨(good.form.offline x s c k r m).1, fun h e => ((good.form.offline x s c k r m).2 h e).imp_left up⟩
        online := fun
          | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, run, t, e => (good.form.online ⟨x, s, ⟨m, members⟩, coins, r⟩ run t e).imp up fun h a b => qb_mono _ (h a b) (Nat.le_add_right ..)
          | ⟨x, s, ⟨.inr (), members⟩, coins, r⟩, run, t, _ => by
            obtain ⟨a, b⟩ := played good inner x s members coins r t
            refine ⟨⟨rfl, a, fun τ => ?_⟩, write (runs _ _) _⟩
            intro play; rw [show play = _ from b τ]
            refine ⟨by simp [more], ?_, Nat.zero_le _⟩
            simp only [states]; erw [states_answers fun z : Bool × List ℕ => ([A.name z.1], z.2, _)]
            exact (Bool.toNat_le _).trans (Nat.le_add_left ..)
        saltsOffline := fun x s coins j replace kind => fresh_to (good.form.saltsOffline x s coins j replace kind) (fun v => (v.1, fun m : A.T.Mode ⊕ Unit => match m with
          | .inl m => v.2 m
          | .inr i => (A.wide lists).strategy (.inr i) x (lawOf A.honest.sample).support_nonempty.choose)) (fun r => Prod.ext rfl (funext fun | .inl _ => rfl | .inr _ => rfl)) fun _ _ => rfl
        saltsOnline := fun
          | .inl m => good.form.saltsOnline m
          | .inr _ => fun _ _ _ => fresh_seat (p := oneSlot A.first) rfl (fun _ _ _ _ _ _ => funext fun c => by cases c <;> simp [Attempts.withSalt, shows, telling, Strategy.withSalt, showing_withSalt]) _ }
    hidesLinks := let k := good.hidesLinks
      { k with
        after n m := afterHides good (k.after n m)
        link n m x s a b r shown before := k.link n m x s a b r shown ⟨before.1, before.2, before.3, before.4⟩
        leaves n m x s a b r before := k.leaves n m x s a b r ⟨before.1, before.2, before.3, before.4⟩ }
    formLinks :=
      { after n m := have f := good.formLinks.after n m
          { draws := ⟨f.draws.1, draws⟩
            oneRelease := fun | .inl m => f.oneRelease m | .inr _ => fun _ _ => rfl
            slots := fun | .inl m => good.form.slots m | .inr _ => slots
            offline := fun x s c k r m => ⟨(f.offline x s c k r m).1, fun h e => ((f.offline x s c k r m).2 h e).imp_left up⟩
            online := fun
              | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, run, t, e => (f.online ⟨x, s, ⟨m, members⟩, coins, r⟩ run t e).imp up fun h a b => qb_mono _ (h a b) (Nat.le_add_right ..)
              | ⟨x, s, ⟨.inr _, members⟩, coins, r⟩, run, t, _ => ⟨⟨rfl, trivial, fun τ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩⟩, write (s := .done ((), true)) (fun _ _ _ => done trivial) _⟩
            saltsOffline := fun x s coins j replace kind => fresh_to (f.saltsOffline x s coins j replace kind) (fun v => (v.1, fun m : A.T.Mode ⊕ Unit => match m with
              | .inl m => v.2 m
              | .inr i => fun t _ => ⟨1, zeros, blankSeat t.2, fun _ _ _ _ => ([0, 0], .done ((), true))⟩)) (fun r => Prod.ext rfl (funext fun | .inl _ => rfl | .inr _ => rfl)) fun _ _ => rfl
            saltsOnline := fun
              | .inl m => f.saltsOnline m
              | .inr i => fun _ _ _ => fresh_seat (p := A.wideLater.after (.inr i)) rfl (fun _ _ _ => dull) _ }
        saltsBefore x s coins j replace kind := fresh_to (good.formLinks.saltsBefore x s coins j replace kind) (fun v => (v.1, (fun m : A.T.Mode ⊕ Unit => match m with
          | .inl m => v.2.1 m
          | .inr i => (A.wide lists).strategy (.inr i) x (lawOf A.honest.sample).support_nonempty.choose), (fun m : A.T.Mode ⊕ Unit => match m with
          | .inl m => v.2.2.1 m
          | .inr i => A.wideLater.strategy (.inr i) x (lawOf A.honest.sample).support_nonempty.choose), v.2.2.2))
          (fun r => Prod.ext rfl (Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl) (Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl) rfl))) fun _ _ => rfl
        saltsOfLink n m x s coins r j replace kind keeps := fresh_to (good.formLinks.saltsOfLink n m x s coins r j replace kind keeps) (fun v => (v.1, fun m : A.T.Mode ⊕ Unit => match m with
          | .inl m => v.2 m
          | .inr i => fun t _ => ⟨1, zeros, blankSeat t.2, fun _ _ _ _ => ([0, 0], .done ((), true))⟩)) (fun r => Prod.ext rfl (funext fun | .inl _ => rfl | .inr _ => rfl)) fun _ _ => rfl }
    room := good.room
    plain := fun | .inl m => good.plain m | .inr _ => good.plain A.honest.first
    draw := good.draw
    even := fun
      | .inl m => good.even m
      | .inr _ => fun x r => (good.even A.honest.first x r).imp_right (.imp_right fun _ _ _ _ _ _ _ => (showing_facts [] _).1)
    evenLater := fun
      | .inl m => good.evenLater m
      | .inr _ => fun x r n f => ⟨(good.evenLater A.honest.first x r n f).1, fun _ _ _ _ _ _ => trivial⟩
    turn := ⟨good.turn.1.trans le, fun x r => have k := good.turn.2 x r; ⟨⟨few_le k.1.1 le, few_le k.1.2 le⟩, fun
      | .inl m => fun _ _ _ => few_le (k.2 m ..) le
      | .inr _ => fun _ _ _ => few_one (oneSlot A.first) _ _ _ rfl (good.plain _).1.2.2.1 k.1.1 good.turn.1 fun _ _ _ _ => runs _ _⟩⟩
    turnLater x r n f := have k := good.turnLater x r n f; ⟨few_le k.1 le, fun
      | .inl m => fun _ _ _ => few_le (k.2 m ..) le
      | .inr i => fun _ _ _ => few_one (A.wideLater.after (.inr i)) _ _ _ rfl (good.plain _).1.2.2.1 (few_of_then (x := (A.later.after A.honest.first).release ((A.honest.afterLink A.later n f).committers _ x r)) k.1) good.turn.1
        fun _ _ _ _ _ _ _ => done trivial⟩
    seats := fun
      | .inl m => good.seats m
      | .inr _ => fun _ _ _ _ l p kind => fresh_to (fresh_seat (p := oneSlot A.first) rfl (fun _ _ _ => dull) () l p kind) (·.1) (fun _ => rfl) fun _ _ => rfl
    long := good.long }
end Node
end FlashProve.Compiler.Star
