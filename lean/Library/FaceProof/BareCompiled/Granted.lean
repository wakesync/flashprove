-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/BareCompiled/Granted.lean: the compiler's checks with every test of work granted (Compiler.granting) are the checks with the test that asks nothing, and accept whatever the checks accept.
-/
import Face.BareCompiledError
import FaceProof.BareCompiled.FreeBatch
import FaceProof.RoundCallsCount

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

local notation "Alg" => DeterministicOracleAlgorithm
local notation "Rd" => _root_.FlashProve.Compiler.Reading

variable {α β : Type}

/-- The hash function with the digest 0 at the tests. -/
def zeroed (h : Hash) : Hash := fun x => if EndsInUse [44] x then fun _ => false else h x

theorem granting_evaluate (h : Hash) : ∀ x : Alg α, (granting x).evaluate h = x.evaluate (zeroed h)
  | .done _ => rfl
  | .query x k => by
    rw [granting, DeterministicOracleAlgorithm.evaluate, zeroed]
    split
    · exact granting_evaluate h _
    · exact granting_evaluate h _

theorem granting_bind (f : α → Alg β) : ∀ x : Alg α, granting (x >>= f) = granting x >>= fun a => granting (f a)
  | .done _ => rfl
  | .query x k => by
    show granting (.query x fun d => k d >>= f) = _
    rw [granting, granting]
    split
    · exact granting_bind f _
    · exact congrArg (DeterministicOracleAlgorithm.query x) (funext fun d => granting_bind f _)

theorem granting_bound : ∀ {x : Alg α} {n : ℕ}, x.asExperimentStep.QueryBound n → (granting x).asExperimentStep.QueryBound n
  | .done _, _, _ => trivial
  | .query _ _, 0, h => h.elim
  | .query x k, n + 1, h => by
    rw [granting]
    split
    · exact ManyProofsKit.qb_mono (Nat.le_succ n) (granting_bound (h _))
    · exact fun d => granting_bound (h d)

theorem granting_quiet {Q : α → Prop} : ∀ {x : Alg α}, RcAlg x 0 Q → granting x = x
  | .done _, _ => rfl
  | .query x k, ⟨m, le, c, h⟩ => by
    obtain rfl : m = 0 := Nat.le_zero.1 le
    rw [granting, if_neg fun ⟨y, e, odd, u⟩ => absurd (c ⟨y, e, odd, by rw [List.mem_singleton.1 u]; decide⟩) (Nat.lt_irrefl 0)]
    exact congrArg (DeterministicOracleAlgorithm.query x) (funext fun d => granting_quiet (h d))

theorem granting_hash {x : Bytes} (u : use x ≠ 44) : granting (hash x) = hash x := by
  show granting (.query (bitsOfBytes x) _) = .query (bitsOfBytes x) _
  rw [granting, if_neg fun e => u (List.mem_singleton.1 ((endsInUse_bytes (by decide) x).1 e))]
  rfl

/-- The test that asks nothing. -/
def granted (_ : Bytes) : Alg Bytes := pure (digestBytes fun _ => false)

theorem granting_asked (x : Bytes) : granting (asked x) = granted x := by
  show granting (.query (bitsOfBytes (tagged 44 x)) _) = _
  rw [granting, if_pos ((endsInUse_bytes (by decide) _).2 (by rw [use_tagged (by omega)]; exact List.mem_singleton_self _))]
  rfl

theorem tests_granted : Tests granted := fun _ _ _ m => nomatch m

theorem number_zero : number (digestBytes fun _ => false) = 0 := by decide +kernel

theorem granting_chain (s : Bytes) (l : String) (d : Bytes) : granting (chain s l d) = chain s l d := by
  unfold chain
  dsimp only
  rw [granting_bind, granting_hash (by rw [use_tagged (by omega)]; omega)]
  rfl

theorem granting_flush (t : Transcript) : granting t.flush = t.flush := by
  unfold Transcript.flush; split
  exacts [rfl, granting_chain ..]

theorem granting_absorb (t : Transcript) (l : String) (d : Bytes) : granting (t.absorb l d) = t.absorb l d := by
  unfold Transcript.absorb
  simp only [granting_bind, granting_flush, granting_chain]

theorem granting_point {Name Secret : Type} (part : Committed Name Secret) (root : Bytes) : granting (part.point root) = part.point root := by
  unfold Committed.point
  simp only [granting_bind, granting_chain, granting_quiet (quiet_cell _ _)]

/-- Q holds of the result on every path. -/
def Ends : Alg α → (α → Prop) → Prop
  | .done a, Q => Q a
  | .query _ k, Q => ∀ d, Ends (k d) Q

theorem Ends.evaluate {Q : α → Prop} (h : Hash) : ∀ {x : Alg α}, Ends x Q → Q (x.evaluate h)
  | .done _, e => e
  | .query x k, e => Ends.evaluate h (x := k (h x)) (e _)

theorem Ends.bind {P : α → Prop} {Q : β → Prop} {f : α → Alg β} (k : ∀ a, P a → Ends (f a) Q) : ∀ {x : Alg α}, Ends x P → Ends (x >>= f) Q
  | .done a, e => k a e
  | .query _ _, e => fun d => Ends.bind k (e d)

theorem Ends.congr {P : α → Prop} {f g : α → Alg β} (k : ∀ a, P a → f a = g a) : ∀ {x : Alg α}, Ends x P → x >>= f = x >>= g
  | .done a, e => k a e
  | .query x _, e => congrArg (DeterministicOracleAlgorithm.query x) (funext fun d => Ends.congr k (e d))

theorem Ends.any : ∀ x : Alg α, Ends x Any
  | .done _ => trivial
  | .query _ k => fun d => Ends.any (k d)

theorem Ends.ofRc {Q : α → Prop} : ∀ {x : Alg α} {n}, RcAlg x n Q → Ends x Q
  | .done _, _, e => e
  | .query _ _, _, ⟨_, _, _, e⟩ => fun d => Ends.ofRc (e d)

/-- y is x with its tests granted, Q holds of its results, and it accepts what x accepts. -/
def GrC (x y : Check α) (Q : α → Prop) : Prop :=
  granting x.run = y.run ∧ Ends y.run (fun o => ∀ a, o = some a → Q a) ∧ ∀ h a, Check.at h x = some a → Check.at h y = some a

def GrR (x y : Rd α) (Q : α → Prop) : Prop := ∀ file, GrC (x.run file) (y.run file) fun r => Q r.1

variable {P : α → Prop} {Q : β → Prop}

theorem GrC.bind {x y : Check α} {f g : α → Check β} (a : GrC x y P) (k : ∀ v, P v → GrC (f v) (g v) Q) : GrC (x >>= f) (y >>= g) Q := by
  refine ⟨?_, ?_, fun h b e => ?_⟩
  · rw [OptionT.run_bind, OptionT.run_bind, Option.elimM, Option.elimM, granting_bind, a.1]
    refine Ends.congr (fun o p => ?_) a.2.1
    cases o with
    | none => rfl
    | some v => exact (k v (p v rfl)).1
  · rw [OptionT.run_bind, Option.elimM]
    refine Ends.bind (fun o p => ?_) a.2.1
    cases o with
    | none => exact fun _ e => nomatch e
    | some v => exact (k v (p v rfl)).2.1
  · rw [Check.at_bind] at e ⊢
    obtain ⟨v, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    have e3 := a.2.2 h v e1
    rw [e3]
    exact (k v (a.2.1.evaluate h v e3)).2.2 h b e2

theorem GrC.quiet {x : Check α} (q : Quiet x P) : GrC x x P := ⟨granting_quiet q, Ends.ofRc q, fun _ _ e => e⟩

theorem GrR.bind {x y : Rd α} {f g : α → Rd β} (a : GrR x y P) (k : ∀ v, P v → GrR (f v) (g v) Q) : GrR (x >>= f) (y >>= g) Q :=
  fun file => GrC.bind (a file) fun v p => k v.1 p v.2

theorem GrR.quiet {x : Rd α} (q : Quiet x P) : GrR x x P := fun file => GrC.quiet (q file)

theorem GrR.lift {x : Alg α} (e : granting x = x) : GrR (monadLift x) (monadLift x) Any := fun file => by
  have any : ∀ {γ : Type} (y : Alg (Option γ)), Ends y fun o => ∀ a, o = some a → True := fun y => by simpa using Ends.any y
  refine ⟨?_, any _, fun _ _ e => e⟩
  show granting ((x >>= _) >>= _) = (x >>= _) >>= _
  rw [granting_bind, granting_bind, e]
  exact congrArg _ (funext fun o => by cases o <;> rfl)

theorem GrR.whole {x y : Rd α} (a : GrR x y P) (file : Bytes) : GrC (Reading.whole file x) (Reading.whole file y) P :=
  GrC.bind (a file) fun _ p => GrC.quiet (seq0 (rcGuardC _) fun _ _ => Calling.ret p)

theorem GrR.test {x : Bytes} {p : Prop} [Decidable p] {b : ℕ} {k k' : Unit → Rd β} (a : GrR (k ()) (k' ()) Q) :
    GrR (monadLift (asked x) >>= fun test => guard (p ∧ number test % 2 ^ b = 0) >>= k) (monadLift (granted x) >>= fun test => guard (p ∧ number test % 2 ^ b = 0) >>= k') Q := fun file => by
  have one := GrR.bind (GrR.quiet (rcGuardR (p ∧ number (digestBytes fun _ => false) % 2 ^ b = 0))) (f := k) (g := k') (fun _ _ => a) file
  refine ⟨?_, one.2.1, fun h v e => ?_⟩
  · show granting (((asked x >>= _) >>= _) >>= _) = _
    rw [granting_bind, granting_bind, granting_bind, granting_asked]
    exact one.1
  · refine one.2.2 h v ?_
    change Reading.at h _ file = _ at e ⊢
    rw [Reading.at_bind, Reading.at_monadLift, Option.bind_some] at e
    by_cases z : p ∧ number ((asked x).evaluate h) % 2 ^ b = 0
    · rw [guard, if_pos z] at e
      rw [guard, if_pos ⟨z.1, by rw [number_zero, Nat.zero_mod]⟩]
      exact e
    · rw [guard, if_neg z] at e
      simp at e

section rounds
variable {Name : Type} [DecidableEq Name]

theorem gr_run : ∀ (r : Rounds Name α), r.RegularTrees → ∀ (t : Transcript) (roots : List (Name × TreeShape × Bytes)), (∀ e ∈ roots, e.2.1.Regular) →
    GrR (r.run t roots) (r.runT granted t roots) Any
  | .accept _, _, _, _, _ => .quiet (Calling.ret trivial)
  | .reject, _, _, _, _ => .quiet rcFailR
  | .message _ k, h, _, _, r => .bind (.quiet (quiet_read _)) fun m _ => gr_run (k m) (h m) _ _ r
  | .oracle _ _ k, h, _, _, r => .bind (.quiet (quiet_read _)) fun _ _ => .bind (.lift (granting_absorb ..)) fun _ _ => gr_run k h.2 _ _ (List.forall_mem_cons.2 ⟨h.1, r⟩)
  | .coins _ k, h, _, _, r => .bind (.lift (granting_flush _)) fun _ _ => .bind (.quiet (quiet_mapM fun _ _ => rcLiftR (quiet_cell _ _))) fun v _ => gr_run (k v) (h v) _ _ r
  | .draw _ k, h, _, _, r => .bind (.lift (granting_flush _)) fun _ _ => .bind (.quiet (quiet_mapM fun _ _ => rcLiftR (quiet_cell _ _))) fun v _ =>
      .bind (.lift (granting_absorb ..)) fun _ _ => gr_run (k v) (h v) _ _ r
  | .query names _ marked k, h, _, roots, r => by
    unfold Rounds.run Rounds.runT
    refine .bind (.quiet (quiet_mapM (P := Any) fun name _ => ?_)) fun v _ => .bind (P := Any) ?_ fun _ _ => gr_run (k v) (h v) _ _ r
    · split
      · rename_i shape root found
        obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 found
        exact quiet_opening (r (name, shape, root) (by simp [e])) _ _
      · exact rcFailR
    · cases marked
      exacts [.lift (granting_flush _), .lift (granting_absorb ..)]
  | .work _ k, h, _, _, r => .bind (.lift (granting_flush _)) fun _ _ => .bind (.quiet (quiet_read _)) fun _ _ =>
      .test (.bind (.lift (granting_absorb ..)) fun _ _ => gr_run k h _ _ r)

theorem gr_start {r : Rounds Name α} (trees : r.RegularTrees) (label statement) {roots : List (Name × TreeShape × Bytes)} (regular : ∀ e ∈ roots, e.2.1.Regular) :
    GrR (r.start label statement roots) (r.startT granted label statement roots) Any :=
  .bind (.lift (granting_chain ..)) fun _ _ => gr_run r trees _ _ regular

variable {Secret : Type} {part : Committed Name Secret}

theorem gr_check (trees : part.RegularTrees) (string c weights names) :
    GrC (part.check string c weights names none) (part.marked.checkWith granted part.rounds string c weights names) fun link => ∀ e ∈ link.roots, e.2.1.Regular := by
  rw [check_split]
  refine .bind (P := Any) (GrR.whole ?_ _) fun head _ => .quiet (rc_whole ?_)
  · refine .bind (.quiet (quiet_read _)) fun _ _ => .bind (.quiet (quiet_read _)) fun _ _ => .bind (.quiet (quiet_read _)) fun _ _ => .bind (.quiet (quiet_read _)) fun _ _ =>
      .bind (.quiet (rcLiftR (quiet_commitment part _))) fun _ _ => .bind (.quiet (rcGuardR _)) fun _ _ => .bind (.quiet (rcLiftR (quiet_fileHashes part))) fun _ _ =>
      .bind (P := Any) ?_ fun _ _ => .quiet (Calling.ret trivial)
    refine .bind (P := Any) ?_ fun _ _ => .bind (gr_start (trees.2.2 _ _) _ _ (List.forall_mem_cons.2 ⟨trees.1, List.forall_mem_singleton.2 (seal_regular part)⟩))
      fun _ _ => .quiet (rcGuardR _)
    exact .bind (P := Any) (.quiet fun _ => Calling.ret (m := Check) trivial) fun _ _ => .bind (.quiet (quiet_opening (seal_regular part) _ _)) fun _ _ =>
      .bind (.lift (granting_point part _)) fun _ _ => .quiet (seq0 (rcGuardR _) fun _ _ => seq0 (quiet_set _) fun _ _ => Calling.ret trivial)
  · exact seq0 (quiet_read _) fun _ _ => seq0 (quiet_read _) fun _ _ => seq0 (rcGuardR _) fun _ _ =>
      seq0 (rcLiftR (quiet_hash (still_tagged (by omega) (by omega) _))) fun _ length =>
      seq0 (quiet_paths _ _ (List.forall_mem_singleton.2 length)) fun _ _ => seq0 (quiet_read _) fun _ _ => seq0 (rcGuardR _) fun _ _ =>
      seq0 (rcLiftR (quiet_hash (still_tagged (by omega) (by omega) _))) fun _ _ =>
      seq0 (rcLiftR (quiet_hash (still_tagged (by omega) (by omega) _))) fun _ _ => Calling.ret (List.forall_mem_singleton.2 trees.2.1)

end rounds

variable {Weights Safeguard Verdict : Type} {p : Protocol Weights Safeguard Verdict}

theorem gr_checkBatch (trees : p.RegularTrees) (c files) : GrC (p.checkBatch c files (none, none)) (p.works.checkBatch granted c files) Any := by
  have rest : ∀ string (model safeguard : Link p.Name), (∀ e ∈ model.roots, e.2.1.Regular) → (∀ e ∈ safeguard.roots, e.2.1.Regular) →
      GrC (p.batchRest string files.batch model safeguard) (p.marked.batchRestWith granted p.rounds string files.batch model safeguard) Any := fun _ _ _ a b =>
    GrR.whole (.bind (.quiet (quiet_read _)) fun _ _ => .bind (.quiet (quiet_read _)) fun _ _ => .bind (.quiet (quiet_read _)) fun _ _ =>
      .bind (.quiet (rcLiftR (quiet_fileHashes _))) fun _ _ => .bind (gr_start (trees.batch _ _ _ _) _ _ fun e m => (List.mem_append.1 m).elim (a e) (b e))
        fun _ _ => .quiet (Calling.ret trivial)) _
  have guard := trees.safeguard
  have model := trees.model
  obtain ⟨_, _, _, _, _, _, safeguard⟩ := p
  cases safeguard with
  | none => exact .bind (.quiet (rcLiftC (quiet_string _))) fun _ _ => .bind (gr_check model ..) fun _ a => (GrC.bind (P := fun link : Link _ => ∀ e ∈ link.roots, e.2.1.Regular) (.quiet (Calling.ret fun _ m => nomatch m)) fun _ b => rest _ _ _ a b)
  | some part => exact .bind (.quiet (rcLiftC (quiet_string _))) fun _ _ => .bind (gr_check model ..) fun _ a => .bind (gr_check (guard part rfl) ..) fun _ b => rest _ _ _ a b

theorem quiet_clientRest (textOnly prompt output files batch) : Quiet (p.clientRest textOnly prompt output files batch) Any := by
  refine rc_whole (seq0 (quiet_read _) fun _ _ => seq0 (quiet_read _) fun _ _ => seq0 (quiet_read _) fun _ _ => seq0 (quiet_read _) fun _ _ =>
    seq0 (quiet_read _) fun _ _ => seq0 (P := Any) ?_ fun _ _ =>
    seq0 (rcLiftR (quiet_hash (still_tagged (by omega) (by omega) _))) fun _ _ =>
    seq0 (rcLiftR (quiet_hash (still_tagged (by omega) (by omega) _))) fun _ length =>
    seq0 (quiet_paths _ _ (List.forall_mem_singleton.2 length)) fun _ _ => rcGuardR _)
  split
  · exact seq0 (quiet_read _) fun _ _ => seq0 (quiet_read _) fun _ _ =>
      seq0 (rcLiftR (quiet_hash (still_tagged (by omega) (by omega) _))) fun _ _ => Calling.ret trivial
  · exact seq0 (rcGuardR _) fun _ _ => seq0 (quiet_read _) fun _ _ => Calling.ret trivial

theorem quiet_slotRead (batch file) : Quiet (p.slotRead batch file) Any := by
  refine rc_whole (seq0 (quiet_read _) fun _ _ => seq0 (quiet_read _) fun _ _ => seq0 (quiet_read _) fun _ _ => seq0 (quiet_read _) fun _ _ =>
    seq0 (rcLiftR (quiet_hash (still_tagged (by omega) (by omega) _))) fun _ _ =>
    seq0 (rcLiftR (quiet_hash (still_tagged (by omega) (by omega) _))) fun _ length =>
    seq0 (quiet_paths _ _ (List.forall_mem_singleton.2 length)) fun _ _ => ?_)
  split
  · exact Calling.ret trivial
  · exact rcFailR

theorem at_zeroed {x y : Check α} (g : GrC x y P) (h : Hash) : Check.at (zeroed h) x = Check.at h y := by
  unfold Check.at; rw [← granting_evaluate, g.1]

end FlashProve.Compiler
