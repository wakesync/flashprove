-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StringApart.lean: without a public random string, the compiled verifier and bit check ask for no hash value of use 11.
-/
import FaceProof.FixedStringApart2

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference HashCore

local notation "Alg" => DeterministicOracleAlgorithm
local notation "Rd" => _root_.FlashProve.Compiler.Reading

/-- No query at an input of the public random string on any path, and Q of every result. -/
def OffAlg {α : Type} : Alg α → (α → Prop) → Prop
  | .done a, Q => Q a
  | .query input next, Q => (∀ piece, input ≠ bitsOfBytes (tagged 11 piece)) ∧ ∀ d, OffAlg (next d) Q

theorem OffAlg.mono {α : Type} {P Q : α → Prop} (imp : ∀ a, P a → Q a) : ∀ {x : Alg α}, OffAlg x P → OffAlg x Q
  | .done _, h => imp _ h
  | .query _ _, h => ⟨h.1, fun d => OffAlg.mono imp (h.2 d)⟩

theorem OffAlg.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → Alg β} :
    ∀ {x : Alg α}, OffAlg x P → (∀ v, P v → OffAlg (f v) Q) → OffAlg (x.bind f) Q
  | .done _, h, k => k _ h
  | .query _ _, h, k => ⟨h.1, fun d => OffAlg.bind (h.2 d) k⟩

class OffString (m : Type → Type) [Monad m] where
  Off : {α : Type} → m α → (α → Prop) → Prop
  ret : ∀ {α : Type} {a : α} {Q : α → Prop}, Q a → Off (pure a) Q
  seq : ∀ {α β : Type} {x : m α} {f : α → m β} {P : α → Prop} {Q : β → Prop},
    Off x P → (∀ v, P v → Off (f v) Q) → Off (x >>= f) Q
  weaken : ∀ {α : Type} {x : m α} {P Q : α → Prop}, Off x P → (∀ v, P v → Q v) → Off x Q

export OffString (Off)
open OffString

instance : OffString Alg := ⟨OffAlg, id, OffAlg.bind, fun h imp => OffAlg.mono imp h⟩

instance : OffString Check where
  Off x Q := OffAlg x.run fun o => ∀ a, o = some a → Q a
  ret h := fun _ e => Option.some.inj e ▸ h
  seq h k := OffAlg.bind h (fun o ho => by
    cases o with
    | none => exact fun _ e => nomatch e
    | some v => exact k v (ho v rfl))
  weaken h imp := OffAlg.mono (fun _ ho a e => imp a (ho a e)) h

instance : OffString Rd where
  Off x Q := ∀ file, Off (x.run file) fun r => Q r.1
  ret h := fun _ => ret (m := Check) h
  seq h k := fun file => seq (m := Check) (h file) (fun v hv => k v.1 hv v.2)
  weaken h imp := fun file => weaken (h file) (fun _ => imp _)

variable {α β : Type} {Q : α → Prop}

theorem off_any {m : Type → Type} [Monad m] [OffString m] {x : m α} (h : Off x Q) : Off x Any := weaken h fun _ _ => trivial

theorem off_mapM {m : Type → Type} [Monad m] [LawfulMonad m] [OffString m] {f : α → m β} {P : β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, Off (f a) P) → Off (l.mapM f) fun r => ∀ b ∈ r, P b
  | [], _ => by rw [List.mapM_nil]; exact ret fun _ hb => nomatch hb
  | a :: l, h => by
    rw [List.mapM_cons]
    exact seq (h a List.mem_cons_self) fun _ hv => seq (off_mapM fun b hb => h b (List.mem_cons_of_mem _ hb))
      fun r hr => ret (List.forall_mem_cons.2 ⟨hv, hr⟩)

theorem offLiftC {x : Alg α} (h : Off x Q) : Off (monadLift x : Check α) Q :=
  OffAlg.bind h fun _ hv _ e => Option.some.inj e ▸ hv
theorem offLiftR {x : Alg α} (h : Off x Q) : Off (monadLift x : Rd α) Q :=
  fun _ => seq (m := Check) (offLiftC h) fun _ hv => ret hv
theorem offFailC : Off (failure : Check α) Q := fun _ e => nomatch e
theorem offFailR : Off (failure : Rd α) Q := fun _ => offFailC
theorem offGuardC (p : Prop) [Decidable p] : Off (guard p : Check Unit) Any := by
  unfold guard; split
  · exact ret trivial
  · exact offFailC
theorem offGuardR (p : Prop) [Decidable p] : Off (guard p : Rd Unit) Any := by
  unfold guard; split
  · exact ret trivial
  · exact offFailR
theorem off_read (k : ℕ) : Off (read k) (·.length = k) := fun file => by
  show Off (read k file) _
  unfold read; split
  · exact ret (List.length_take_of_le ‹_›)
  · exact offFailC
theorem off_whole {file : Bytes} {r : Rd α} (h : Off r Q) : Off (Reading.whole file r) Q :=
  seq (h file) fun _ hv => seq (offGuardC _) fun _ _ => ret hv

/-! ## Inputs -/

/-- The bytes are no input of the public random string. -/
def Clear (x : Bytes) : Prop := ∀ piece, x ≠ tagged 11 piece

theorem clear_even {x : Bytes} (even : x.length % 2 = 0) : Clear x := fun piece e => by
  have := ZK.length_hInput 11 piece
  rw [← tagged_eq, ← e] at this; omega

theorem clear_tagged {use : ℕ} (small : use < 128) (other : use ≠ 11) (x : Bytes) : Clear (tagged use x) := fun piece e =>
  other (ZK.hInput_use small (by omega) (by rw [← tagged_eq]; exact e))

theorem off_digest {x : Bytes} (clear : Clear x) : Off (digestOf x) Any :=
  ⟨fun piece e => clear piece (bitsOfBytes_injective e), fun _ => trivial⟩

theorem off_hash {x : Bytes} (clear : Clear x) : Off (hash x) (·.length = 32) :=
  ⟨fun piece e => clear piece (bitsOfBytes_injective e), fun d => digestBytes_has32 d⟩

/-! ## Trees -/

theorem off_leaf {shape : TreeShape} (regular : shape.Regular) (place : ℕ) (salt : Bytes) {content : Bytes}
    (length : content.length = shape.leafLength) : Off (shape.rule.hash place salt content) (·.length = 32) := by
  unfold TreeShape.Regular at regular
  unfold LeafRule.hash
  split
  · exact off_hash (clear_tagged (by omega) (by omega) _)
  · rename_i e
    rw [e] at regular
    exact off_hash (clear_even (by rw [length]; exact Nat.even_iff.1 regular))
  · refine seq (off_mapM (P := (·.length = 32)) fun _ _ => off_hash ?_) fun digests h => off_hash ?_
    · split
      · exact clear_even (by omega)
      · exact clear_tagged (by omega) (by omega) _
    · split
      · exact clear_even (even_flatten h)
      · exact clear_tagged (by omega) (by omega) _

theorem off_climb : ∀ (height width : ℕ) (known : List (ℕ × Bytes)), (∀ n ∈ known, n.2.length = 32) →
    Off (climb height width known) Any
  | 0, _, _, _ => ret trivial
  | height + 1, width, known, h => by
    unfold climb
    refine seq (off_mapM (P := (·.2.length = 32)) fun _ _ => seq (off_read _) fun _ hv => ret hv) fun neighbours hn => ?_
    have all : ∀ n ∈ known ++ neighbours, n.2.length = 32 := fun n m => (List.mem_append.1 m).elim (h n) (hn n)
    refine seq (off_mapM (P := (·.2.length = 32)) fun _ _ => ?_) fun above ha => off_climb height _ above ha
    split
    · refine seq (offLiftR (off_hash (clear_even ?_))) fun _ hv => ret hv
      rw [List.length_append, length_node all, length_node all]
    · exact ret (length_node all _)

theorem off_paths (leaves : ℕ) (root : Bytes) {known : List (ℕ × Bytes)} (h : ∀ n ∈ known, n.2.length = 32) :
    Off (checkPaths leaves root known) Any :=
  seq (offGuardR _) fun _ _ => seq (off_climb _ _ _ h) fun _ _ => offGuardR _

theorem off_checkLeaves (shape : TreeShape) (root : Bytes) {known : List (ℕ × Bytes)} (h : ∀ n ∈ known, n.2.length = 32) :
    Off (shape.checkLeaves root known) Any := by
  unfold TreeShape.checkLeaves
  split
  · refine seq (P := fun r : List (ℕ × Bytes) => ∀ n ∈ r, n.2.length = 32) ?_ fun _ ha => off_paths _ _ ha
    unfold climbFours
    refine seq (off_mapM (P := (·.2.length = 32)) fun _ _ => seq (off_read _) fun _ hv => ret hv) fun neighbours hn => ?_
    have all : ∀ n ∈ known ++ neighbours, n.2.length = 32 := fun n m => (List.mem_append.1 m).elim (h n) (hn n)
    refine off_mapM (P := fun p : ℕ × Bytes => p.2.length = 32) fun _ _ => seq (offLiftR (off_hash (clear_even ?_))) fun _ hv => ret hv
    simp only [List.length_append, length_node all]
  · exact off_paths _ _ h

theorem off_opening {shape : TreeShape} (regular : shape.Regular) (root : Bytes) (places : List ℕ) :
    Off (shape.opening root places) Any := by
  refine seq (off_mapM (P := (·.2.2.length = 32)) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ length =>
    seq (offLiftR (off_leaf regular _ _ length)) fun _ hv => ret hv) fun leaves h => seq (off_checkLeaves _ _ ?_) fun _ _ => ret trivial
  intro n m
  obtain ⟨l, ml, rfl⟩ := List.mem_map.1 m
  exact h l ml

/-! ## Transcripts -/

theorem off_chain (state : Bytes) (label : String) (data : Bytes) : Off (chain state label data) Any :=
  seq (off_hash (clear_tagged (by omega) (by omega) _)) fun _ _ => ret trivial

theorem off_flush (t : Transcript) : Off t.flush Any := by
  unfold Transcript.flush; split
  · exact ret trivial
  · exact off_chain _ _ _

theorem off_absorb (t : Transcript) (label : String) (data : Bytes) : Off (t.absorb label data) Any :=
  seq (off_flush t) fun _ _ => off_chain _ _ _

theorem off_cell (state : Bytes) (cell : Cell) : Off (cell.value state) Any := by
  cases cell <;> exact off_any (off_hash (clear_tagged (by omega) (by omega) _))

/-! ## Rounds -/

variable {Name : Type}

theorem off_run [DecidableEq Name] : ∀ (rounds : Rounds Name α), rounds.RegularTrees → ∀ (t : Transcript)
    (roots : List (Name × TreeShape × Bytes)), (∀ entry ∈ roots, entry.2.1.Regular) → Off (rounds.run t roots) Any
  | .accept _, _, _, _, _ => ret trivial
  | .reject, _, _, _, _ => offFailR
  | .message _ next, h, _, _, r => seq (off_read _) fun message _ => off_run (next message) (h message) _ _ r
  | .oracle _ _ next, h, _, _, r => seq (off_read _) fun _ _ => seq (offLiftR (off_absorb _ _ _)) fun _ _ =>
      off_run next h.2 _ _ (List.forall_mem_cons.2 ⟨h.1, r⟩)
  | .coins _ next, h, _, _, r => seq (offLiftR (off_flush _)) fun _ _ =>
      seq (off_mapM fun _ _ => offLiftR (off_cell _ _)) fun coins _ => off_run (next coins) (h coins) _ _ r
  | .draw _ next, h, _, _, r => seq (offLiftR (off_flush _)) fun _ _ =>
      seq (off_mapM fun _ _ => offLiftR (off_cell _ _)) fun values _ => seq (offLiftR (off_absorb _ _ _)) fun _ _ =>
        off_run (next values) (h values) _ _ r
  | .query names _ marked next, h, _, roots, r => by
    unfold Rounds.run
    refine seq (off_mapM (P := Any) fun name _ => ?_) fun found _ => seq (P := Any) ?_ fun _ _ => off_run (next found) (h found) _ _ r
    · split
      · rename_i shape root found
        obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 found
        exact off_opening (r (name, shape, root) (by simp [e])) _ _
      · exact offFailR
    · split
      · exact offLiftR (off_absorb _ _ _)
      · exact offLiftR (off_flush _)
  | .work _ next, h, _, _, r => seq (offLiftR (off_flush _)) fun _ _ => seq (off_read _) fun _ _ =>
      seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ => seq (offGuardR _) fun _ _ =>
        seq (offLiftR (off_absorb _ _ _)) fun _ _ => off_run next h _ _ r

theorem off_start [DecidableEq Name] {rounds : Rounds Name α} (trees : rounds.RegularTrees) (label : String) (statement : Bytes)
    {roots : List (Name × TreeShape × Bytes)} (regular : ∀ entry ∈ roots, entry.2.1.Regular) :
    Off (rounds.start label statement roots) Any :=
  seq (offLiftR (off_chain _ _ _)) fun _ _ => off_run rounds trees _ _ regular

end FlashProve.Compiler

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference HashCore OffString

local notation "Alg" => DeterministicOracleAlgorithm
local notation "Rd" => _root_.FlashProve.Compiler.Reading

variable {Name Secret Weights Safeguard Verdict : Type}

theorem off_drawNothing : Off (drawString []) Any := by
  unfold drawString; rw [List.mapM_nil]; exact ret trivial

theorem off_set (file : Bytes) : Off (set file : Rd PUnit) Any := fun _ => ret (m := Check) trivial

section part
variable (part : Committed Name Secret)

theorem off_fileHashes : Off part.fileHashes Any :=
  seq (off_mapM fun _ _ => off_hash (clear_tagged (by omega) (by omega) _)) fun _ _ => ret trivial

theorem off_commitment (root : Bytes) : Off (part.commitment root) Any :=
  seq (off_fileHashes part) fun _ _ => off_digest (clear_tagged (by omega) (by omega) _)

theorem off_keep (commitment : Commitment) (weightsFile : Bytes) : Off (part.keep commitment weightsFile) Any :=
  seq (off_hash (clear_tagged (by omega) (by omega) _)) fun _ _ => off_digest (clear_tagged (by omega) (by omega) _)

theorem off_point (root : Bytes) : Off (part.point root) Any := seq (off_chain _ _ _) fun _ _ => off_cell _ _

theorem off_unseal (sealRoot : Bytes) : Off (part.unseal sealRoot) Any :=
  seq (P := Any) (fun _ => ret (m := Check) trivial) fun _ _ => seq (off_opening (seal_regular part) _ _) fun _ _ =>
    seq (offLiftR (off_point part _)) fun _ _ => seq (offGuardR _) fun _ _ => seq (off_set _) fun _ _ => ret trivial

theorem off_check [DecidableEq Name] (trees : part.RegularTrees) (string : List Bytes) (commitment : Commitment)
    (weightsFile namesFile : Bytes) (kept : Option Digest) :
    Off (part.check string commitment weightsFile namesFile kept) fun link => ∀ entry ∈ link.roots, entry.2.1.Regular := by
  unfold Committed.check
  refine seq (P := Any) (off_whole ?_) fun head _ => off_whole ?_
  · refine seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ =>
      seq (offLiftR (off_commitment part _)) fun _ _ => seq (offGuardR _) fun _ _ => seq (offLiftR (off_fileHashes part)) fun _ _ =>
      seq (P := Any) ?_ fun _ _ => ret trivial
    split
    · exact seq (off_unseal part _) fun _ _ => seq (off_start (trees.2.2 _ _) _ _
        (List.forall_mem_cons.2 ⟨trees.1, List.forall_mem_singleton.2 (seal_regular part)⟩)) fun _ _ => offGuardR _
    · exact seq (offLiftR (off_keep part _ _)) fun _ _ => seq (offGuardR _) fun _ _ => off_set _
  · refine seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (offGuardR _) fun _ _ =>
      seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ length =>
      seq (off_paths _ _ (List.forall_mem_singleton.2 length)) fun _ _ => seq (off_read _) fun _ _ => seq (offGuardR _) fun _ _ =>
      seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ =>
      seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ => ret (List.forall_mem_singleton.2 trees.2.1)

end part

variable {protocol : Protocol Weights Safeguard Verdict}

/-- An algorithm without a query at use 11 gives the same result under two hash functions that agree at all other inputs. -/
theorem OffAlg.evaluate_of_agree {α : Type} {Q : α → Prop} {h h' : Hash}
    (agree : ∀ input, (∀ piece, input ≠ bitsOfBytes (tagged 11 piece)) → h input = h' input) :
    ∀ {x : Alg α}, OffAlg x Q → x.evaluate h = x.evaluate h'
  | .done _, _ => rfl
  | .query input next, off => by
    show (next (h input)).evaluate h = (next (h' input)).evaluate h'
    rw [← agree input off.1]
    exact OffAlg.evaluate_of_agree agree (off.2 _)

end FlashProve.Compiler
