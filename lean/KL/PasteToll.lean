-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PasteToll.lean: under the rule that ends a search for work, adding the index's openings asks little more: each test of work costs at most the prover's search. After KL/SealsApart. -/
import KL.StringFamily
import KL.PathsHonest
import KL.WorkPaid
set_option autoImplicit false
namespace FlashProve.Compiler.PasteToll
open VerifiableInference HashCore KL KL.Paths
local notation "Alg" => DeterministicOracleAlgorithm
local notation "Rd" => _root_.FlashProve.Compiler.Reading
variable {α β : Type}
/-- What the rule asks beyond one query is paid from c, but for a last query before a result with Z. Q holds of every result. -/
def Pays (Z : α → Prop) : Alg α → ℕ → (α → Prop) → Prop
  | .done a, _, Q => Q a
  | .query x k, c, Q => (∃ m ≤ c, FewAlg (endRule x) (m + 1) Any ∧ ∀ d, Pays Z (k d) (c - m) Q) ∨ ∀ d, ∃ a, k d = .done a ∧ Z a ∧ Q a
theorem Pays.mono {Z P Q : α → Prop} (imp : ∀ a, P a → Q a) : ∀ {x : Alg α} {c c'}, Pays Z x c P → c ≤ c' → Pays Z x c' Q
  | .done _, _, _, h, _ => imp _ h
  | .query .., _, _, .inl ⟨m, a, b, h⟩, _ => .inl ⟨m, by omega, b, fun d => Pays.mono imp (h d) (by omega)⟩
  | .query .., _, _, .inr h, _ => .inr fun d => let ⟨a, e, z, q⟩ := h d; ⟨a, e, z, imp _ q⟩
theorem Pays.bind {Z P : α → Prop} {Y Q : β → Prop} {f : α → Alg β} {c'} (stop : ∀ a, Z a → ∃ b, f a = .done b ∧ Y b ∧ Q b) :
    ∀ {x : Alg α} {c}, Pays Z x c P → (∀ v, P v → Pays Y (f v) c' Q) → Pays Y (x.bind f) (c + c') Q
  | .done _, _, h, k => (k _ h).mono (fun _ => id) (Nat.le_add_left ..)
  | .query .., _, .inl ⟨m, a, b, h⟩, k => .inl ⟨m, by omega, b, fun d => (Pays.bind stop (h d) k).mono (fun _ => id) (by omega)⟩
  | .query .., _, .inr h, _ => .inr fun d => let ⟨a, e, z, _⟩ := h d; let ⟨b, u, v⟩ := stop a z; ⟨b, (congrArg (·.bind f) e).trans u, v⟩
theorem dear (x) : FewAlg (endRule x) (2 ^ 41) Any := by
  unfold endRule; split; · exact ⟨by norm_num, fun _ => trivial⟩
  rename_i bits e
  have m := List.mem_range'_1.1 (List.mem_of_find?_eq_some e)
  have : 2 ^ (bits + 9) ≤ 2 ^ 41 := Nat.pow_le_pow_right two_pos (by omega)
  have : 0 < 2 ^ (bits + 9) := by positivity
  refine FewAlg.bind (Credit.few_none ..) (fun b _ => ?_) ((Nat.sub_le ..).trans ‹_›)
  cases b; exacts [⟨by unfold lastNumber; omega, fun _ => trivial⟩, trivial]
/-- The last query becomes one that is paid. -/
theorem Pays.closed {Z Q : α → Prop} : ∀ {x : Alg α} {c}, Pays Z x c Q → Pays (fun _ => False) x (c + 2 ^ 41) Q
  | .done _, _, h => h
  | .query .., _, .inl ⟨m, a, b, h⟩ => .inl ⟨m, by omega, b, fun d => (h d).closed.mono (fun _ => id) (by omega)⟩
  | .query x _, _, .inr h => .inl ⟨2 ^ 41, by omega, (dear x).mono (fun _ => id) (by omega), fun d => let ⟨_, e, _, q⟩ := h d; e ▸ q⟩
theorem Pays.few {P Q} : ∀ {x : Alg α} {c n}, Pays (fun _ => False) x c P → FewAlg x n Q → FewAlg (x.underRule endRule) (n + c) Q
  | .done _, _, _, _, h => h
  | .query .., _, _, .inl ⟨m, a, b, h⟩, ⟨_, k⟩ => FewAlg.bind b (fun d _ => ((h d).few (k d)).mono (fun _ => id) (by omega)) (by omega)
  | .query .., _, _, .inr h, _ => let ⟨_, _, z, _⟩ := h default; z.elim
class Tolls (m : Type → Type) [Monad m] where
  Toll : {α : Type} → m α → ℕ → (α → Prop) → Prop
  ret : ∀ {α : Type} {a : α} {c} {Q : α → Prop}, Q a → Toll (pure a) c Q
  both : ∀ {α β : Type} {x : m α} {f : α → m β} {c c'} {P : α → Prop} {Q : β → Prop}, Toll x c P → (∀ v, P v → Toll (f v) c' Q) → Toll (x >>= f) (c + c') Q
  weaken : ∀ {α : Type} {x : m α} {c c'} {P Q : α → Prop}, Toll x c P → (∀ v, P v → Q v) → c ≤ c' → Toll x c' Q
export Tolls (Toll)
open Tolls
instance : Tolls Alg := ⟨Pays fun _ => False, id, Pays.bind nofun, fun h imp => h.mono imp⟩
instance : Tolls Check where
  Toll x c Q := Pays (· = none) x.run c fun o => ∀ a, o = some a → Q a
  ret h := fun _ e => Option.some.inj e ▸ h
  both h k := Pays.bind (by rintro _ rfl; exact ⟨none, rfl, rfl, nofun⟩) h fun | none, _ => fun _ e => nomatch e | some v, ho => k v (ho v rfl)
  weaken h imp := h.mono fun _ ho a e => imp a (ho a e)
instance : Tolls Rd where
  Toll x c Q := ∀ file, Toll (x.run file) c fun r => Q r.1
  ret h := fun _ => ret (m := Check) h
  both h k := fun file => both (m := Check) (h file) (fun v hv => k v.1 hv v.2)
  weaken h imp le := fun file => weaken (h file) (fun _ => imp _) le
variable {Q : α → Prop}
section
variable {m : Type → Type} [Monad m] [Tolls m]
abbrev Off (x : m α) (Q : α → Prop) : Prop := Toll x 0 Q
theorem seq {x : m α} {f : α → m β} {c} {P : α → Prop} {Q : β → Prop} (h : Off x P) (k : ∀ v, P v → Toll (f v) c Q) : Toll (x >>= f) c Q := Nat.zero_add c ▸ both h k
theorem last {x : m α} {f : α → m β} {c} {P : α → Prop} {Q : β → Prop} (h : Toll x c P) (k : ∀ v, P v → Off (f v) Q) : Toll (x >>= f) c Q := both h k
theorem off_any {x : m α} (h : Off x Q) : Off x Any := weaken h (fun _ _ => trivial) le_rfl
end
theorem off_mapM {m : Type → Type} [Monad m] [LawfulMonad m] [Tolls m] {f : α → m β} {P : β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, Off (f a) P) → Off (l.mapM f) fun r => ∀ b ∈ r, P b
  | [], _ => by rw [List.mapM_nil]; exact ret fun _ hb => nomatch hb
  | a :: l, h => by
    rw [List.mapM_cons]
    exact seq (h a List.mem_cons_self) fun _ hv => seq (off_mapM fun b hb => h b (List.mem_cons_of_mem _ hb))
      fun r hr => ret (List.forall_mem_cons.2 ⟨hv, hr⟩)
theorem offLiftC {x : Alg α} (h : Off x Q) : Off (monadLift x : Check α) Q :=
  Pays.bind (c := 0) (c' := 0) nofun h fun _ hv _ e => Option.some.inj e ▸ hv
theorem offLiftR {x : Alg α} (h : Off x Q) : Off (monadLift x : Rd α) Q :=
  fun _ => seq (m := Check) (offLiftC h) fun _ hv => ret hv
theorem offFailC {c} : Toll (failure : Check α) c Q := fun _ e => nomatch e
theorem offFailR {c} : Toll (failure : Rd α) c Q := fun _ => offFailC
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
theorem off_whole {file : Bytes} {r : Rd α} {c} (h : Toll r c Q) : Toll (Reading.whole file r) c Q :=
  last (h file) fun _ hv => seq (offGuardC _) fun _ _ => ret hv
theorem clear_even {x : Bytes} (even : x.length % 2 = 0) : Credit.Clear x := Credit.even even
theorem clear_tagged {use : ℕ} (small : use < 128) (other : use ≠ 44) (x : Bytes) : Credit.Clear (tagged use x) := fun _ e => other (HashCore.ZK.hInput_use small (by omega) e)
theorem cheap {x : Bytes} (clear : Credit.Clear x) : FewAlg (endRule (bitsOf x)) 1 Any := (Credit.rule x).resolve_right fun ⟨_, _, _, e, _⟩ => clear _ e
theorem off_digest {x : Bytes} (clear : Credit.Clear x) : Off (digestOf x) Any := .inl ⟨0, le_rfl, cheap clear, fun _ => trivial⟩
theorem off_hash {x : Bytes} (clear : Credit.Clear x) : Off (hash x) (·.length = 32) := .inl ⟨0, le_rfl, cheap clear, fun d => digestBytes_has32 d⟩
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
/-- The searches for work cost at most c. -/
def Dues : Rounds Name α → ℕ → Prop
  | .accept _, _ | .reject, _ => True
  | .message _ next, c => ∀ m, Dues (next m) c
  | .oracle _ _ next, c => Dues next c
  | .coins _ next, c | .draw _ next, c => ∀ x, Dues (next x) c
  | .query _ _ _ next, c => ∀ x, Dues (next x) c
  | .work bits next, c => 2 ^ (bits + 9) ≤ c ∧ Dues next (c - 2 ^ (bits + 9))
theorem Dues.mono : ∀ {r : Rounds Name α} {c c'}, Dues r c → c ≤ c' → Dues r c'
  | .accept _, _, _, _, _ | .reject, _, _, _, _ => trivial
  | .message .., _, _, h, le | .coins .., _, _, h, le | .draw .., _, _, h, le | .query .., _, _, h, le => fun x => (h x).mono le
  | .oracle _ _ next, _, _, h, le => Dues.mono (r := next) h le
  | .work .., _, _, h, le => ⟨h.1.trans le, h.2.mono (by omega)⟩
theorem dues_dress {L : Iop.Layout} {l : List ℕ} (work : ∀ j, L.work j = l.getD j 0) (v : Iop.Verifier Name α) : ∀ i j k, Dues (v.dress L i j k) ((l.drop j).map fun w => 2 ^ (w + 9)).sum := by
  induction v with
  | accept | reject => exact fun _ _ _ => trivial
  | message _ _ ih | query _ _ _ ih => exact fun _ _ _ _ => ih ..
  | oracle _ _ _ ih => exact fun _ _ _ => ih ..
  | toss n next ih =>
    intro i j k
    have one c (le : ((l.drop (j + 1)).map fun w => 2 ^ (w + 9)).sum ≤ c) : Dues ((L.cells j).elim (.coins n fun x => (next x).dress L i (j + 1) k) fun cell => .draw ((List.range n).map cell) fun x => (next x).dress L i (j + 1) k) c := by
      cases L.cells j <;> exact fun x => (ih x ..).mono le
    unfold Iop.Verifier.dress; dsimp only
    obtain lt | ge := lt_or_ge j l.length
    · rw [List.drop_eq_getElem_cons lt, List.map_cons, List.sum_cons, show l[j] = L.work j by rw [work, List.getD_eq_getElem _ _ lt]]
      split; exacts [one _ (Nat.le_add_left ..), ⟨Nat.le_add_right .., one _ (Nat.add_sub_cancel_left ..).ge⟩]
    · rw [if_pos (by rw [work, List.getD_eq_default _ _ ge])]; exact one _ (by rw [List.drop_of_length_le (by omega)]; exact Nat.zero_le _)
theorem dues_le (cfg) : ∀ ms z, (((tosses cfg ms z).map (·.1)).map fun w => 2 ^ (w + 9)).sum ≤ effort ms
  | [], _ => Nat.zero_le _
  | m :: ms, z => by
    unfold tosses; split; · exact Nat.zero_le _
    rename_i z' _; have := dues_le cfg ms z'
    unfold effort at this ⊢; cases m <;> simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Move.effort] at this ⊢ <;> omega
theorem toll_work {state nonce : Bytes} (eight : nonce.length = 8) {bits c} {p : Bytes → Prop} [∀ x, Decidable (p x)] {rest : Rd α} (le : 2 ^ (bits + 9) ≤ c) (k : Toll rest (c - 2 ^ (bits + 9)) Q) :
    Toll ((monadLift (hash (tagged 44 (state ++ nonce))) : Rd Bytes) >>= fun test => (guard (number nonce < 2 ^ (bits + 9) ∧ p test) : Rd Unit) >>= fun _ => rest) c Q := fun file => by
  have next d : Toll (((guard (number nonce < 2 ^ (bits + 9) ∧ p d) : Rd Unit) >>= fun _ => rest).run file) (c - 2 ^ (bits + 9)) fun r => Q r.1 := seq (offGuardR _) (fun _ _ => k) file
  obtain one | ⟨j, small, s, e, many⟩ := Credit.rule (tagged 44 (state ++ nonce))
  · exact .inl ⟨0, Nat.zero_le _, one, fun d => (next _).mono (fun _ => id) (Nat.sub_le ..)⟩
  have pos : 0 < 2 ^ j := by positivity
  have top : 2 ^ j ≤ 2 ^ 41 := Nat.pow_le_pow_right two_pos small
  have n : number nonce = 2 ^ j - 1 := by
    rw [(List.append_inj' (tagged_inj (by decide) e) (eight.trans (littleEndian_length ..).symm)).2]; exact (HashCore.ofLE_le ..).trans (Nat.mod_eq_of_lt (by omega))
  obtain lo | hi := le_or_gt j (bits + 9)
  · have : 2 ^ j ≤ 2 ^ (bits + 9) := Nat.pow_le_pow_right two_pos lo
    exact .inl ⟨2 ^ (bits + 9), le, many.mono (fun _ => id) (by omega), fun d => next _⟩
  have : 2 ^ (bits + 9 + 1) ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hi
  refine .inr fun d => ⟨none, ?_, rfl, nofun⟩
  show ((guard (number nonce < 2 ^ (bits + 9) ∧ p _) : Rd Unit) >>= fun _ => rest).run file = _
  rw [guard, if_neg (by omega)]; rfl
theorem off_run [DecidableEq Name] : ∀ (rounds : Rounds Name α), rounds.RegularTrees → ∀ c, Dues rounds c → ∀ (t : Transcript)
    (roots : List (Name × TreeShape × Bytes)), (∀ entry ∈ roots, entry.2.1.Regular) → Toll (rounds.run t roots) c Any
  | .accept _, _, _, _, _, _, _ => ret trivial
  | .reject, _, _, _, _, _, _ => offFailR
  | .message _ next, h, _, d, _, _, r => seq (off_read _) fun message _ => off_run (next message) (h message) _ (d _) _ _ r
  | .oracle _ _ next, h, _, d, _, _, r => seq (off_read _) fun _ _ => seq (offLiftR (off_absorb _ _ _)) fun _ _ =>
      off_run next h.2 _ d _ _ (List.forall_mem_cons.2 ⟨h.1, r⟩)
  | .coins _ next, h, _, d, _, _, r => seq (offLiftR (off_flush _)) fun _ _ =>
      seq (off_mapM fun _ _ => offLiftR (off_cell _ _)) fun coins _ => off_run (next coins) (h coins) _ (d _) _ _ r
  | .draw _ next, h, _, d, _, _, r => seq (offLiftR (off_flush _)) fun _ _ =>
      seq (off_mapM fun _ _ => offLiftR (off_cell _ _)) fun values _ => seq (offLiftR (off_absorb _ _ _)) fun _ _ =>
        off_run (next values) (h values) _ (d _) _ _ r
  | .query names _ marked next, h, _, d, _, roots, r => by
    unfold Rounds.run
    refine seq (off_mapM (P := Any) fun name _ => ?_) fun found _ => seq (P := Any) ?_ fun _ _ => off_run (next found) (h found) _ (d _) _ _ r
    · split
      · rename_i shape root found
        obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 found
        exact off_opening (r (name, shape, root) (by simp [e])) _ _
      · exact offFailR
    · split
      · exact offLiftR (off_absorb _ _ _)
      · exact offLiftR (off_flush _)
  | .work _ next, h, _, d, _, _, r => seq (offLiftR (off_flush _)) fun _ _ => seq (off_read _) fun _ eight => toll_work eight d.1 (seq (offLiftR (off_absorb _ _ _)) fun _ _ => off_run next h _ d.2 _ _ r)
theorem off_start [DecidableEq Name] {rounds : Rounds Name α} (trees : rounds.RegularTrees) {c} (dues : Dues rounds c) (label : String) (statement : Bytes)
    {roots : List (Name × TreeShape × Bytes)} (regular : ∀ entry ∈ roots, entry.2.1.Regular) :
    Toll (rounds.start label statement roots) c Any :=
  seq (offLiftR (off_chain _ _ _)) fun _ _ => off_run rounds trees _ dues _ _ regular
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
theorem off_check [DecidableEq Name] (trees : part.RegularTrees) {c} (dues : ∀ s o, Dues (part.rounds s o) c) (string : List Bytes) (commitment : Commitment)
    (weightsFile namesFile : Bytes) (kept : Option Digest) :
    Toll (part.check string commitment weightsFile namesFile kept) c fun link => ∀ entry ∈ link.roots, entry.2.1.Regular := by
  unfold Committed.check
  refine last (P := Any) (off_whole ?_) fun head _ => off_whole ?_
  · refine seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ =>
      seq (offLiftR (off_commitment part _)) fun _ _ => seq (offGuardR _) fun _ _ => seq (offLiftR (off_fileHashes part)) fun _ _ =>
      last (P := Any) ?_ fun _ _ => ret trivial
    split
    · exact seq (off_unseal part _) fun _ _ => last (off_start (trees.2.2 _ _) (dues _ _) _ _
        (List.forall_mem_cons.2 ⟨trees.1, List.forall_mem_singleton.2 (seal_regular part)⟩)) fun _ _ => offGuardR _
    · exact seq (offLiftR (off_keep part _ _)) fun _ _ => seq (offGuardR _) fun _ _ => weaken (off_set _) (fun _ => id) (Nat.zero_le _)
  · refine seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (offGuardR _) fun _ _ =>
      seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ length =>
      seq (off_paths _ _ (List.forall_mem_singleton.2 length)) fun _ _ => seq (off_read _) fun _ _ => seq (offGuardR _) fun _ _ =>
      seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ =>
      seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ => ret (List.forall_mem_singleton.2 trees.2.1)
end part
theorem off_recode [DecidableEq Name] {name : Name} {own} (quiet : ∀ places, Off (own places) Any) : ∀ (rounds : Rounds Name α), rounds.RegularTrees → ∀ c, Dues rounds c → ∀ (t : Transcript)
    (roots : List (Name × TreeShape × Bytes)), (∀ entry ∈ roots, entry.2.1.Regular) → Toll (recode name own rounds t roots) c Any
  | .accept _, _, _, _, _, _, _ => ret trivial
  | .reject, _, _, _, _, _, _ => offFailR
  | .message _ next, h, _, d, _, _, r => seq (off_read _) fun message _ => last (off_recode quiet (next message) (h message) _ (d _) _ _ r) fun _ _ => ret trivial
  | .oracle _ _ next, h, _, d, _, _, r => seq (off_read _) fun _ _ => seq (offLiftR (off_absorb ..)) fun _ _ => last (off_recode quiet next h.2 _ d _ _ (List.forall_mem_cons.2 ⟨h.1, r⟩)) fun _ _ => ret trivial
  | .coins _ next, h, _, d, _, _, r => seq (offLiftR (off_flush _)) fun _ _ => seq (off_mapM fun _ _ => offLiftR (off_cell ..)) fun coins _ => off_recode quiet (next coins) (h coins) _ (d _) _ _ r
  | .draw _ next, h, _, d, _, _, r => seq (offLiftR (off_flush _)) fun _ _ => seq (off_mapM fun _ _ => offLiftR (off_cell ..)) fun values _ => seq (offLiftR (off_absorb ..)) fun _ _ => off_recode quiet (next values) (h values) _ (d _) _ _ r
  | .query names places marked next, h, _, d, _, roots, r => by
    unfold recode
    split; · exact seq (quiet _) fun _ _ => last (off_recode quiet (next _) (h _) _ (d _) _ _ r) fun _ _ => ret trivial
    have all : Off (openAll roots names places) Any := off_any (off_mapM (P := Any) fun name _ => by
      split
      · rename_i shape root found
        obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 found
        exact off_opening (r (name, shape, root) (by simp [e])) _ _
      · exact offFailR)
    refine seq (P := Any) (fun file => seq (m := Check) (all file) fun _ _ => ret trivial) fun _ _ => seq (P := Any) ?_ fun _ _ => last (off_recode quiet (next _) (h _) _ (d _) _ _ r) fun _ _ => ret trivial
    split; exacts [offLiftR (off_absorb ..), offLiftR (off_flush _)]
  | .work _ next, h, _, d, _, _, r => seq (offLiftR (off_flush _)) fun _ _ => seq (off_read _) fun _ eight => toll_work eight d.1
      (seq (offLiftR (off_absorb ..)) fun _ _ => last (off_recode quiet next h _ d.2 _ _ r) fun _ _ => ret trivial)
theorem off_rewrite {P : Protocol W S V} (K : Key P) (trees : P.RegularTrees) (rounds : ∀ s o d d', (K.rounds s o d d').RegularTrees) {a b c} (x : ∀ s o, Dues (P.model.rounds s o) a) (y : ∀ part ∈ P.safeguard, ∀ s o, Dues (part.rounds s o) b)
    (z : ∀ s o d d', Dues (K.rounds s o d d') c) {own} (quiet : ∀ places, Off (own places) Any) (cs files kept) : Toll (K.rewrite cs files kept own) (a + b + c + 2 ^ 41) Any := by
  refine last (m := Alg) (Pays.closed (show Toll (batchBy P _ cs files kept) (a + b + c) Any from both (P := fun x => ∀ e ∈ x.2.1.roots ++ x.2.2.roots, e.2.1.Regular) ?_ fun _ r => off_whole ?_)) fun _ _ => ret trivial
  · refine seq (offLiftC (off_draw _)) fun _ _ => both (off_check _ trees.model x ..) fun _ a => last (P := fun link : Link P.Name => ∀ e ∈ link.roots, e.2.1.Regular) ?_ fun _ b => ret (List.forall_mem_append.2 ⟨a, b⟩)
    split; exacts [off_check _ (trees.safeguard _ ‹_›) (y _ ‹_›) .., ret nofun]
  exact seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (offLiftR (seq (off_fileHashes _) fun _ _ => off_chain ..)) fun _ _ =>
    last (off_recode quiet _ (rounds ..) _ (z ..) _ _ r) fun _ _ => ret trivial
theorem off_resolve (P : Protocol W S V) (links c files) : Off (P.resolve links c files (none, none)) Any := by
  have one {N X : Type} [DecidableEq N] (part : Committed N X) link s c f : Off (part.resolve link s c f none none none) Any := seq (offGuardC _) fun _ _ => ret trivial
  refine seq (offLiftC (off_draw _)) fun _ _ => seq (one ..) fun _ _ => seq (P := Any) ?_ fun _ _ => ret trivial
  split; exacts [one .., ret trivial]
theorem wide_trees {cards work} : ∀ {v : Iop.Verifier ℕ α} {i j k}, Wide v → (v.dress (treed cards work) i j k).RegularTrees
  | .accept _, _, _, _, _ | .reject, _, _, _, _ => trivial
  | .message .., _, _, _, w | .query .., _, _, _, w => fun _ => wide_trees (w _)
  | .oracle .., _, _, _, w => ⟨w.1 _, wide_trees w.2⟩
  | .toss .., _, _, _, w => by unfold Iop.Verifier.dress; dsimp only; split <;> exact fun _ => wide_trees (w _)
theorem off_paste {Mode Tag : Type} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes) (made : Indexed Tag) (mode) (trees : (modes.at (mode, made.tag)).RegularTrees) (take : Off (X.take (mode, made.tag) made.sealed) Any) {a b c}
    (x : ∀ s o, Dues (modes.model.rounds s o) a) (y : ∀ part ∈ modes.safeguard, ∀ s o, Dues (part.rounds s o) b)
    (z : ∀ s o d d', ((X.key (mode, made.tag) made.sealed).rounds s o d d').RegularTrees ∧ Dues ((X.key (mode, made.tag) made.sealed).rounds s o d d') c) (cs files) :
    Toll (X.paste made cs mode files (none, none)) (2 ^ 41 + (a + b + c + 2 ^ 41)) Any := by
  refine both (m := Alg) (P := Any) (weaken (Pays.closed (c := 0) (show Off (X.front cs ((mode, made.tag), made.sealed, files, none, none)) Any from seq take fun _ _ => off_resolve ..)) (fun _ _ => trivial) (by omega)) fun _ _ => ?_
  split; exacts [ret trivial, last (off_rewrite _ trees (fun _ _ _ _ => (z ..).1) x y (fun _ _ _ _ => (z ..).2) (fun _ => ret trivial) ..) fun _ _ => ret trivial]
theorem dues_once {p : ℕ} [Big p] {Z : Type} (S : System p) (Y : Iop.Scheme ℕ Z) (L : Iop.SchemeLayout ℕ) (e : L.proof = S.schemeLayout.proof) (s o) : Dues ((Y.dress L).salted.rounds s o) (effort (S.offline false).moves + effort (S.offline true).moves) := by
  show Dues (if _ then _ else _) _
  split; swap; · trivial
  refine fun _ => ((dues_dress (l := (S.tossesOf false (S.tie false (Iop.isSecond o)).moves).map (·.1)) (fun _ => by rw [e]; rfl) _ 0 0 0).mono (dues_le ..)).mono ?_
  cases Iop.isSecond o; exacts [Nat.le_add_right .., Nat.le_add_left ..]
open Classical in
/-- **Without links, for a schedule of the form that keys ask.** -/
theorem paste_ruled {p : ℕ} [Big p] {G : Guarded p} (F : G.Formed) {round total} (c : G.Vouched round total) (front frame U proof made cs mode files) :
    FewAlg (((G.sealing front frame U proof).paste made cs mode files (none, none)).underRule endRule) (2 * G.calls + 4 + 2 ^ 47 + (G.toPair.batchEffort + 2 ^ 42)) Any := by
  have r := Guarded.Vouched.regular (S := G.tagged front) U proof (mode, made.tag) (c.pointed F.free F.none)
  have a := r.model.rounds; have b := (r.safeguard _ rfl).rounds
  have k := off_paste (G.sealing front frame U proof) made mode ⟨(a false).trees, by rintro _ ⟨⟩; exact (b false).trees, fun _ o _ _ => ((r.online o).2 ..).trees⟩ ?_ (dues_once G.model G.model.scheme G.model.schemeLayout rfl)
    (by rintro _ ⟨⟩; exact dues_once G.safe G.indexScheme G.guardLayout rfl) (c := effort (G.online false) + effort (G.online true)) (fun _ o _ _ => ?_) cs files
  · refine Pays.few (k.mono (fun _ => id) ?_) (F.few_paste front frame U proof c.passes ..)
    have : G.toPair.batchEffort = 41 * _ + effort (G.model.offline false).moves + effort (G.model.offline true).moves + 64 + (41 * _ + effort (G.safe.offline false).moves + effort (G.safe.offline true).moves + 64) + _ + 37 * _ + effort (G.online false) + effort (G.online true) + _ + 9 := rfl
    omega
  · exact seq (offGuardC _) fun _ _ => seq (offLiftC (seq (off_hash (clear_tagged (by omega) (by omega) _)) fun _ _ => off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ =>
      seq (offLiftC (seq (off_chain ..) fun _ _ => off_cell ..)) fun _ _ => seq (offGuardC _) fun _ _ => seq (offLiftC (off_draw _)) fun _ _ => offGuardC _
  obtain ⟨v, e, -, w⟩ := (F.calm made.sealed (Iop.isSecond o) _).2
  refine ⟨(congrArg Rounds.RegularTrees e).mpr (wide_trees w), (congrArg (Dues · _) e).mpr (((dues_dress (l := (G.toPair.draws (Iop.isSecond o)).map (·.1)) (fun _ => rfl) v 0 0 0).mono (dues_le ..)).mono ?_)⟩
  cases Iop.isSecond o; exacts [Nat.le_add_right .., Nat.le_add_left ..]
end FlashProve.Compiler.PasteToll
