-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SealsApart.lean: adding the index's openings to a batch's file asks for no hash value of a slot's seals. After KL/StringApart. -/
import KL.StringFamily
import KL.PathsHonest
set_option autoImplicit false
namespace FlashProve.Compiler.SealsApart
open VerifiableInference HashCore KL KL.Paths
local notation "Alg" => DeterministicOracleAlgorithm
local notation "Rd" => _root_.FlashProve.Compiler.Reading
/-- No query at an input of a slot's seal on any path, and Q of every result. -/
def OffAlg {α : Type} : Alg α → (α → Prop) → Prop
  | .done a, Q => Q a
  | .query input next, Q => ¬ HasUse [6, 23, 24, 26] input ∧ ∀ d, OffAlg (next d) Q
theorem OffAlg.asksOnly {α : Type} {Q : α → Prop} : ∀ {x : Alg α}, OffAlg x Q → x.asExperimentStep.AsksOnly (¬ HasUse [6, 23, 24, 26] ·)
  | .done _, _ => trivial
  | .query _ _, h => ⟨h.1, fun d => OffAlg.asksOnly (h.2 d)⟩
theorem OffAlg.mono {α : Type} {P Q : α → Prop} (imp : ∀ a, P a → Q a) : ∀ {x : Alg α}, OffAlg x P → OffAlg x Q
  | .done _, h => imp _ h
  | .query _ _, h => ⟨h.1, fun d => OffAlg.mono imp (h.2 d)⟩
theorem OffAlg.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → Alg β} :
    ∀ {x : Alg α}, OffAlg x P → (∀ v, P v → OffAlg (f v) Q) → OffAlg (x.bind f) Q
  | .done _, h, k => k _ h
  | .query _ _, h, k => ⟨h.1, fun d => OffAlg.bind (h.2 d) k⟩
class OffSeals (m : Type → Type) [Monad m] where
  Off : {α : Type} → m α → (α → Prop) → Prop
  ret : ∀ {α : Type} {a : α} {Q : α → Prop}, Q a → Off (pure a) Q
  seq : ∀ {α β : Type} {x : m α} {f : α → m β} {P : α → Prop} {Q : β → Prop},
    Off x P → (∀ v, P v → Off (f v) Q) → Off (x >>= f) Q
  weaken : ∀ {α : Type} {x : m α} {P Q : α → Prop}, Off x P → (∀ v, P v → Q v) → Off x Q
export OffSeals (Off)
open OffSeals
instance : OffSeals Alg := ⟨OffAlg, id, OffAlg.bind, fun h imp => OffAlg.mono imp h⟩
instance : OffSeals Check where
  Off x Q := OffAlg x.run fun o => ∀ a, o = some a → Q a
  ret h := fun _ e => Option.some.inj e ▸ h
  seq h k := OffAlg.bind h (fun o ho => by
    cases o with
    | none => exact fun _ e => nomatch e
    | some v => exact k v (ho v rfl))
  weaken h imp := OffAlg.mono (fun _ ho a e => imp a (ho a e)) h
instance : OffSeals Rd where
  Off x Q := ∀ file, Off (x.run file) fun r => Q r.1
  ret h := fun _ => ret (m := Check) h
  seq h k := fun file => seq (m := Check) (h file) (fun v hv => k v.1 hv v.2)
  weaken h imp := fun file => weaken (h file) (fun _ => imp _)
variable {α β : Type} {Q : α → Prop}
theorem off_any {m : Type → Type} [Monad m] [OffSeals m] {x : m α} (h : Off x Q) : Off x Any := weaken h fun _ _ => trivial
theorem off_mapM {m : Type → Type} [Monad m] [LawfulMonad m] [OffSeals m] {f : α → m β} {P : β → Prop} :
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
def Clear (x : Bytes) : Prop := ¬ HasUse [6, 23, 24, 26] (bitsOfBytes x)
theorem clear_even {x : Bytes} (even : x.length % 2 = 0) : Clear x := fun ⟨use, _, piece, e⟩ => by
  have := ZK.length_hInput use piece
  rw [← tagged_eq, ← bitsOfBytes_injective e] at this; omega
theorem clear_tagged {use : ℕ} (small : use < 128) (other : use ≠ 6 ∧ use ≠ 23 ∧ use ≠ 24 ∧ use ≠ 26) (x : Bytes) : Clear (tagged use x) := fun ⟨use', m, piece, e⟩ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  have := ZK.hInput_use small (show use' < 128 by omega) (by rw [← tagged_eq]; exact (bitsOfBytes_injective e : tagged use x = tagged use' piece)); omega
theorem off_digest {x : Bytes} (clear : Clear x) : Off (digestOf x) Any := ⟨clear, fun _ => trivial⟩
theorem off_hash {x : Bytes} (clear : Clear x) : Off (hash x) (·.length = 32) := ⟨clear, fun d => digestBytes_has32 d⟩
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
variable {Secret W S V : Type}
theorem off_draw (pieces : List Bytes) : Off (drawString pieces) Any := off_any (off_mapM fun _ _ => off_hash (clear_tagged (by omega) (by omega) _))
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
theorem off_first {N S : Type} [DecidableEq N] {part : Committed N S} (trees : part.RegularTrees) (string c file kept) : Off (part.first string c file kept) Any := by
  unfold Committed.first
  refine off_whole (seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ =>
    seq (offLiftR (off_commitment part _)) fun _ _ => seq (offGuardR _) fun _ _ => seq (offLiftR (off_fileHashes part)) fun _ _ => seq (P := Any) ?_ fun _ _ => ret trivial)
  split
  · exact seq (off_unseal part _) fun _ _ => seq (off_start (trees.2.2 _ _) _ _ (List.forall_mem_cons.2 ⟨trees.1, List.forall_mem_singleton.2 (seal_regular part)⟩)) fun _ _ => offGuardR _
  · exact seq (offLiftR (off_keep part _ _)) fun _ _ => seq (offGuardR _) fun _ _ => off_set _
theorem off_part {N S : Type} [DecidableEq N] {part : Committed N S} {link} (a : part.RegularTrees) (b : (part.via link).RegularTrees) (string c file kept later k) : Off (part.resolve link string c file kept later k) Any := by
  unfold Committed.resolve
  refine seq (offGuardC _) fun _ _ => ?_
  split; · exact ret trivial
  exact seq (offGuardC _) fun _ _ => seq (off_first a ..) fun _ _ => seq (off_first b ..) fun _ _ => seq (offLiftC (off_keep ..)) fun _ _ => ret trivial
theorem off_resolve {P : LinkedProtocol W S V} (trees : Leafy P) (c files later) : Off (P.resolve P.links c files later) Any := by
  unfold Protocol.resolve
  refine seq (offLiftC (off_draw _)) fun _ _ => seq (off_part trees.1.model trees.2.1 ..) fun _ _ => seq (P := Any) ?_ fun _ _ => ret trivial
  split
  exacts [off_part (trees.1.safeguard _ ‹_›) (trees.2.2 _ ‹_›) .., ret trivial]
theorem off_recode [DecidableEq Name] {name : Name} {own} (quiet : ∀ places, Off (own places) Any) : ∀ (rounds : Rounds Name α), rounds.RegularTrees → ∀ (t : Transcript)
    (roots : List (Name × TreeShape × Bytes)), (∀ entry ∈ roots, entry.2.1.Regular) → Off (recode name own rounds t roots) Any
  | .accept _, _, _, _, _ => ret trivial
  | .reject, _, _, _, _ => offFailR
  | .message _ next, h, _, _, r => seq (off_read _) fun message _ => seq (off_recode quiet (next message) (h message) _ _ r) fun _ _ => ret trivial
  | .oracle _ _ next, h, _, _, r => seq (off_read _) fun _ _ => seq (offLiftR (off_absorb ..)) fun _ _ => seq (off_recode quiet next h.2 _ _ (List.forall_mem_cons.2 ⟨h.1, r⟩)) fun _ _ => ret trivial
  | .coins _ next, h, _, _, r => seq (offLiftR (off_flush _)) fun _ _ => seq (off_mapM fun _ _ => offLiftR (off_cell ..)) fun coins _ => off_recode quiet (next coins) (h coins) _ _ r
  | .draw _ next, h, _, _, r => seq (offLiftR (off_flush _)) fun _ _ => seq (off_mapM fun _ _ => offLiftR (off_cell ..)) fun values _ => seq (offLiftR (off_absorb ..)) fun _ _ => off_recode quiet (next values) (h values) _ _ r
  | .query names places marked next, h, _, roots, r => by
    unfold recode
    split; · exact seq (quiet _) fun _ _ => seq (off_recode quiet (next _) (h _) _ _ r) fun _ _ => ret trivial
    have all : Off (openAll roots names places) Any := off_any (off_mapM (P := Any) fun name _ => by
      split
      · rename_i shape root found
        obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 found
        exact off_opening (r (name, shape, root) (by simp [e])) _ _
      · exact offFailR)
    refine seq (P := Any) (fun file => seq (m := Check) (all file) fun _ _ => ret trivial) fun _ _ => seq (P := Any) ?_ fun _ _ => seq (off_recode quiet (next _) (h _) _ _ r) fun _ _ => ret trivial
    split; exacts [offLiftR (off_absorb ..), offLiftR (off_flush _)]
  | .work _ next, h, _, _, r => seq (offLiftR (off_flush _)) fun _ _ => seq (off_read _) fun _ _ => seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ => seq (offGuardR _) fun _ _ =>
      seq (offLiftR (off_absorb ..)) fun _ _ => seq (off_recode quiet next h _ _ r) fun _ _ => ret trivial
theorem off_rewrite {P : Protocol W S V} (K : Key P) (trees : P.RegularTrees) (rounds : ∀ s o d d', (K.rounds s o d d').RegularTrees) {own} (quiet : ∀ places, Off (own places) Any) (cs files kept) :
    Off (K.rewrite cs files kept own) Any := by
  refine seq (m := Alg) (show Off (batchBy P _ cs files kept) Any from seq (P := fun x => ∀ e ∈ x.2.1.roots ++ x.2.2.roots, e.2.1.Regular) ?_ fun _ r => off_whole ?_) fun _ _ => ret trivial
  · refine seq (offLiftC (off_draw _)) fun _ _ => seq (off_check _ trees.model ..) fun _ a => seq (P := fun link : Link P.Name => ∀ e ∈ link.roots, e.2.1.Regular) ?_ fun _ b => ret (List.forall_mem_append.2 ⟨a, b⟩)
    split; exacts [off_check _ (trees.safeguard _ ‹_›) .., ret nofun]
  exact seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (offLiftR (seq (off_fileHashes _) fun _ _ => off_chain ..)) fun _ _ =>
    seq (off_recode quiet _ (rounds ..) _ _ r) fun _ _ => ret trivial
theorem off_paste {Mode Tag : Type} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes) (trees : ∀ m, Leafy (modes.linked m)) (take : ∀ m sealed, Off (X.take m sealed) Any)
    (rounds : ∀ m sealed s o d d', ((X.key m sealed).rounds s o d d').RegularTrees) (made cs mode files links) : Off (X.paste made cs mode files links) Any := by
  refine seq (m := Alg) (show Off (X.front ..) Any from seq (take ..) fun _ _ => off_resolve (trees _) ..) fun _ _ => ?_
  split; exacts [ret trivial, seq (off_rewrite _ (trees _).1 (rounds _ _) (fun _ => ret trivial) ..) fun _ _ => ret trivial]
theorem wide_trees {cards work} : ∀ {v : Iop.Verifier ℕ α} {i j k}, Wide v → (v.dress (treed cards work) i j k).RegularTrees
  | .accept _, _, _, _, _ | .reject, _, _, _, _ => trivial
  | .message .., _, _, _, w | .query .., _, _, _, w => fun _ => wide_trees (w _)
  | .oracle .., _, _, _, w => ⟨w.1 _, wide_trees w.2⟩
  | .toss .., _, _, _, w => by unfold Iop.Verifier.dress; dsimp only; split <;> exact fun _ => wide_trees (w _)
variable {p : ℕ} [Big p] {G : Guarded p} (F : G.Formed)
include F
theorem leafy {round total} (c : G.Vouched round total) (front U proof m) : Leafy ((G.taggedModes front U proof).linked m) := by
  have r := Guarded.Vouched.regular (S := G.tagged front) U proof m (c.pointed F.free F.none)
  have a := r.model.rounds; have b := (r.safeguard _ rfl).rounds
  exact ⟨⟨(a false).trees, by rintro _ ⟨⟩; exact (b false).trees, fun _ o _ _ => ((r.online o).2 ..).trees⟩, (a true).trees, by rintro _ ⟨⟩; exact (b true).trees⟩
open Classical in
theorem paste_asks_of {front U proof} (trees : ∀ m, Leafy ((G.taggedModes front U proof).linked m)) (frame made cs mode files links) :
    ((G.sealing front frame U proof).paste made cs mode files links).asExperimentStep.AsksOnly (¬ HasUse [6, 23, 24, 26] ·) := by
  refine (off_paste _ trees (fun _ _ => ?_) (fun _ sealed _ _ _ _ => ?_) ..).asksOnly
  · exact seq (offGuardC _) fun _ _ => seq (offLiftC (seq (off_hash (clear_tagged (by omega) (by omega) _)) fun _ _ => off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ =>
      seq (offLiftC (seq (off_chain ..) fun _ _ => off_cell ..)) fun _ _ => seq (offGuardC _) fun _ _ => seq (offLiftC (off_draw _)) fun _ _ => offGuardC _
  · obtain ⟨v, e, -, w⟩ := (F.calm sealed _ _).2
    exact (congrArg Rounds.RegularTrees e).mpr (wide_trees w)
/-- **For a schedule of the form that keys ask.** -/
theorem paste_asks {round total} (c : G.Vouched round total) (front frame U proof made cs mode files links) :
    ((G.sealing front frame U proof).paste made cs mode files links).asExperimentStep.AsksOnly (¬ HasUse [6, 23, 24, 26] ·) := paste_asks_of F (leafy F c _ _ _) ..
end FlashProve.Compiler.SealsApart
