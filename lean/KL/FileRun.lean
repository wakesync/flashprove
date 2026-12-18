-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FileRun.lean: the compiler's rounds and the client's check on arrays of bytes. -/
import KL.FileTree
import KL.Word
import Face.CompilerSkip
namespace KL.File
open FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L rd8 pushLE pushL hIn room L_length L_append L_pushLE L_pushL L_hIn L_room L_toByteArray toByteArray_L)

def coinW (x : ℕ) : Word.W := Word.ofNat (2 + x % 340282366920938463463374607393113505791)
/-- The coins of a draw, one by one as numbers or many as bytes. -/
structure Drawn where
  num : ℕ → ℕ
  bytes : (lo n : ℕ) → ByteArray := fun lo n => ((List.range' lo n).flatMap fun i => littleEndian 32 (num i)).toByteArray
  ok : ∀ lo n, L (bytes lo n) = (List.range' lo n).flatMap fun i => littleEndian 32 (num i) := by exact fun _ _ => L_toByteArray _
  rems : (lo n : ℕ) → (ℕ → ℕ) → Array ℕ := fun lo n d => (Array.range n).map fun i => num (lo + i) % d i
  rems_ok : ∀ lo n d, rems lo n d = (Array.range n).map fun i => num (lo + i) % d i := by exact fun _ _ _ => rfl
  coins : (lo n : ℕ) → Array Word.W := fun lo n => (Array.range n).map fun i => coinW (num (lo + i))
  coins_ok : ∀ lo n, coins lo n = (Array.range n).map fun i => coinW (num (lo + i)) := by exact fun _ _ => rfl
theorem Drawn.ext : ∀ {c d : Drawn}, c.num = d.num → c = d
  | ⟨_, _, h, _, g, _, k⟩, ⟨_, _, h', _, g', _, k'⟩, e => by
    dsimp only at e; subst e; congr; exacts [funext₂ fun _ _ => Quick.Run.L_inj ((h ..).trans (h' ..).symm), funext₃ fun _ _ _ => (g ..).trans (g' ..).symm, funext₂ fun _ _ => (k ..).trans (k' ..).symm]
/-- Rounds that get arrays; a coin is hashed when it is asked. -/
inductive Q (Name α : Type) : Type
  | accept (result : α)
  | reject
  | message (length : ℕ) (next : ByteArray → Q Name α)
  | oracle (name : Name) (shape : TreeShape) (next : Q Name α)
  | draw (count : ℕ) (next : Drawn → Q Name α)
  | query (names : List Name) (places : List ℕ) (next : List (List ByteArray) → Q Name α)
  | work (bits : ℕ) (next : Q Name α)
variable {Name α Secret Weights : Type}
def Q.rounds : Q Name α → Rounds Name α
  | .accept result => .accept result
  | .reject => .reject
  | .message length next => .message length fun bytes => (next bytes.toByteArray).rounds
  | .oracle name shape next => .oracle name shape next.rounds
  | .draw count next => .draw ((List.range count).map .place) fun values => (next { num := fun i => number (values.getD i []) }).rounds
  | .query names places next => .query names places false fun found => (next (found.map (·.map (·.toByteArray)))).rounds
  | .work bits next => .work bits next.rounds

section
variable [DecidableEq Name] (H : ByteArray → ByteArray) (C : ByteArray → ℕ → Drawn) (a : ByteArray)
def chain (state : ByteArray) (label : String) (data : ByteArray) : ByteArray := let label := label.toList.map fun letter => letter.toNat.toUInt8
  H (hIn 2 (pushL (pushLE (room (data.size + 64) ++ state) 4 label.length) label ++ data))
/-- A label with its length is made once. -/
def headOf (label : String) : ByteArray := let label := label.toList.map fun letter => letter.toNat.toUInt8; pushL (pushLE .empty 4 label.length) label
@[inline] def chainFast (state : ByteArray) (label : String) (data : ByteArray) : ByteArray := H (hIn 2 (room (data.size + 64) ++ state ++ headOf label ++ data))
@[csimp] theorem chain_fast : @chain = @chainFast := by
  funext H state label data; exact congrArg (H <| hIn 2 <| · ++ data) (Quick.Run.L_inj (by simp only [headOf, L_append, L_pushL, L_pushLE, List.append_assoc]; rfl))
/-- The test of work, on words. -/
def worked (bits : ℕ) (nonce digest : ByteArray) : Bool :=
  if bits < 55 ∧ nonce.size = 8 then rd8 nonce 0 >>> (bits + 9).toUInt64 = 0 ∧ rd8 digest 0 &&& (2 ^ bits - 1).toUInt64 = 0 else number (L nonce) < 2 ^ (bits + 9) ∧ number (L digest) % 2 ^ bits = 0
theorem worked_iff {bits nonce digest} : worked bits nonce digest ↔ number (L nonce) < 2 ^ (bits + 9) ∧ number (L digest) % 2 ^ bits = 0 := by
  unfold worked; split <;> rw [decide_eq_true_iff]
  rename_i h
  have := Quick.Run.ofLE_lt (L nonce); have : 2 ^ bits < 2 ^ 55 := Nat.pow_lt_pow_right (by omega) h.1
  rw [L_length, h.2] at *
  simp only [← UInt64.toNat_inj, UInt64.toNat_shiftRight, UInt64.toNat_and, Quick.Run.rd8_toNat, Nat.toUInt64_eq, UInt64.toNat_ofNat', List.drop_zero, number_eq, UInt64.toNat_zero]
  rw [Nat.mod_eq_of_lt (a := bits + 9) (by omega), Nat.mod_eq_of_lt (a := bits + 9) (by omega), Nat.mod_eq_of_lt (a := _ - 1) (by omega), Nat.mod_eq_of_lt (a := HashCore.ofLE _) (by omega),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
def flush (state pending : ByteArray) : ByteArray := if pending.size = 0 then state else chain H state "m" pending
def Q.run : Q Name α → (state pending : ByteArray) → List (Name × TreeShape × Bytes) → Cur α
  | .accept result, _, _, _ => pure result
  | .reject, _, _, _ => failure
  | .message length next, state, pending, roots => do let m ← take a length; (next m).run state (pending ++ m) roots
  | .oracle name shape next, state, pending, roots => do
    let root ← take a 32; next.run (chain H (flush H state pending) "root" root) .empty ((name, shape, L root) :: roots)
  | .draw count next, state, pending, roots => let state := flush H state pending; (next (C state count)).run (chain H state "drawn" .empty) .empty roots
  | .query names places next, state, pending, roots => do
    let found ← names.mapM fun name => match roots.lookup name with
      | some (shape, root) => opening H a shape root.toByteArray places
      | none => failure
    (next found).run (flush H state pending) .empty roots
  | .work bits next, state, pending, roots => do
    let state := flush H state pending
    let nonce ← take a 8
    guard (worked bits nonce (H (hIn 44 (room 40 ++ state ++ nonce))))
    next.run (chain H state "c" nonce) .empty roots
/-- The rounds that are left, on zeros. -/
def Q.idle : Q Name α → List (Name × TreeShape × Bytes) → Bool
  | .accept _, _ | .reject, _ => false
  | .message length next, roots => (next (Word.zeros length)).idle roots
  | .oracle name shape next, roots => next.idle ((name, shape, []) :: roots)
  | .draw count next, roots => (next (C zero32 count)).idle roots
  | .query names places next, roots => (next (names.map fun name => let z := Word.zeros ((roots.lookup name).elim 0 (·.1.leafLength)); places.map fun _ => z)).idle roots
  | .work _ next, roots => next.idle roots
theorem Q.idle_eq (q : Q Name α) : ∀ roots, q.idle C roots = false := by induction q <;> simp only [idle, implies_true, *]
@[inline] def orIdle {β : Type} (x : Cur β) (q : Q Name α) (roots : List (Name × TreeShape × Bytes)) : Cur β := fun o => match x o with | none => if q.idle C roots then x (o + 1) else none | y => y
theorem orIdle_eq {β : Type} (x : Cur β) (q : Q Name α) (roots) : orIdle C x q roots = x := funext fun o => by unfold orIdle; rw [Q.idle_eq]; cases x o <;> rfl
/-- A file that fails is refused at the end of the rounds. -/
def Q.through : Q Name α → (state pending : ByteArray) → List (Name × TreeShape × Bytes) → Cur α
  | .accept result, _, _, _ => pure result
  | .reject, _, _, _ => failure
  | .message length next, state, pending, roots => do let m ← orIdle C (take a length) (.message length next) roots; (next m).through state (pending ++ m) roots
  | .oracle name shape next, state, pending, roots => do
    let root ← orIdle C (take a 32) (.oracle name shape next) roots; next.through (chain H (flush H state pending) "root" root) .empty ((name, shape, L root) :: roots)
  | .draw count next, state, pending, roots => let state := flush H state pending; (next (C state count)).through (chain H state "drawn" .empty) .empty roots
  | .query names places next, state, pending, roots => do
    let found ← orIdle C (names.mapM fun name => match roots.lookup name with
      | some (shape, root) => opening H a shape root.toByteArray places
      | none => failure) (.query names places next) roots
    (next found).through (flush H state pending) .empty roots
  | .work bits next, state, pending, roots => do
    let state := flush H state pending
    let nonce ← orIdle C (take a 8) next roots
    orIdle C (guard (if number (L nonce) < 2 ^ (bits + 9) then worked bits nonce (H (hIn 44 (room 40 ++ state ++ nonce))) else false : Bool)) next roots
    next.through (chain H state "c" nonce) .empty roots
@[csimp] theorem Q.run_through : @Q.run = @Q.through := by
  have first (bits nonce digest) : (if number (L nonce) < 2 ^ (bits + 9) then worked bits nonce digest else false) = worked bits nonce digest := by
    split; rfl; exact (Bool.eq_false_iff.2 fun h => ‹¬ _› (worked_iff.1 h).1).symm
  funext Name α _ H C a q; induction q <;> funext state pending roots <;> simp only [run, through, orIdle_eq, *]
def Q.start (q : Q Name α) (label : String) (statement : Bytes) (roots : List (Name × TreeShape × Bytes)) : Cur α := q.run H C a (chain H zero32 label statement.toByteArray) .empty roots

def hashL (x : Bytes) : Bytes := L (H x.toByteArray)
def takeL (n : ℕ) : Cur Bytes := do pure (L (← take a n))
def pathL (leaves : ℕ) (root : Bytes) (place : ℕ) (x : Bytes) : Cur Unit := paths H a leaves root.toByteArray [(place, H x.toByteArray)]
def fileHashes (part : Committed Name Secret) : Bytes := (part.publicFiles.map fun file => hashL H (tagged 9 file)).flatten
def unsealed (part : Committed Name Secret) (sealRoot : Bytes) : Cur Bytes := do
  let o ← get
  let sealed := ((← opening H a part.sealShape sealRoot.toByteArray [0]).map L).flatten
  guard (hashL H (tagged 3 (L (chain H zero32 part.sampleLabel (sealed.take 32 ++ part.sampleFrame).toByteArray) ++ littleEndian 8 0)) = (sealed.drop 32).take 32)
  set o
  pure (sealed.take 32)
/-- The rounds may open further trees, under roots that the verifier holds. -/
def first (part : Committed Name Secret) (rounds : Bytes → Q Name Bytes) (commitment : Commitment) (w : ByteArray) (more : List (Name × TreeShape × Bytes) := []) : Option (Bytes × Bytes × Bytes) :=
  whole w do
    let options ← takeL w 2
    let sealRoot ← takeL w 32
    let copiesRoot ← takeL w 32
    let index ← takeL w part.indexLength
    guard (options.all (·.toNat ≤ 1) ∧ hashL H (tagged 7 (part.frame ++ fileHashes H part ++ sealRoot)) = digestBytes commitment)
    (do let anchorRoot ← unsealed H w part sealRoot
        guard ((← (rounds options).start H C w part.label (part.configuration ++ fileHashes H part ++ options ++ sealRoot ++ copiesRoot)
          ((part.anchor.1, part.anchor.2, anchorRoot) :: (part.sealName, part.sealShape, sealRoot) :: more)) = index))
    pure (options ++ sealRoot ++ copiesRoot ++ index, copiesRoot, index)
def link (part : Committed Name Secret) (rounds : Bytes → Q Name Bytes) (commitment : Commitment) (w n : ByteArray) (more : List (Name × TreeShape × Bytes) := []) : Option (Link Name) :=
  (first H C part rounds commitment w more).bind fun q => whole n do
    let copy ← takeL n 4
    let root ← takeL n 32
    guard (1 ≤ number copy)
    pathL H n part.copies q.2.1 (number copy - 1) (tagged 21 root)
    let values ← takeL n part.valuesLength
    guard (part.linked q.2.2 (number copy) values)
    pure { statement := digestBytes commitment ++ hashL H (tagged 9 q.1) ++ hashL H (tagged 9 (copy ++ root ++ values))
           roots := [(part.copy.1, part.copy.2, root)], data := (q.2.2, values) }
end

variable {h : Hash} {a : ByteArray} {H : ByteArray → ByteArray} {C : ByteArray → ℕ → Drawn} (hH : ∀ x, L (H x) = (Compiler.hash (L x)).evaluate h)
  (hC : ∀ state count i, (C state count).num i = if i < count then number ((Cell.value (L state) (.place i)).evaluate h) else 0)
theorem takeL_sim (n) : Sim h a id (takeL a n) (read n) := by rw [← bind_pure (read n)]; exact Sim.bind (.take n) fun _ => .pure rfl
theorem back (l : List (List ByteArray)) : (l.map (List.map L)).map (·.map (·.toByteArray)) = l := by simp [comp_def, toByteArray_L]
include hH
theorem hashL_eq (x) : hashL H x = (Compiler.hash x).evaluate h := by rw [hashL, hH, L_toByteArray]
theorem chain_eq (state label data) : (Compiler.chain (L state) label (L data)).evaluate h = ⟨L (chain H state label data), 0, L .empty⟩ := by
  simp only [Compiler.chain, chain, hH, evaluate_bind, evaluate_pure, L_hIn, L_append, L_pushL, L_pushLE, L_room, List.nil_append]; rfl
theorem flush_eq (state pending) : (Transcript.flush ⟨L state, 0, L pending⟩).evaluate h = ⟨L (flush H state pending), 0, L .empty⟩ := by
  simp only [Transcript.flush, flush, ← L_length, List.length_eq_zero_iff]
  split
  · rename_i e; rw [e]; rfl
  · exact chain_eq hH ..
theorem absorb_eq (state pending label data) : (Transcript.absorb ⟨L state, 0, L pending⟩ label (L data)).evaluate h = ⟨L (chain H (flush H state pending) label data), 0, L .empty⟩ := by
  simp only [Transcript.absorb, evaluate_bind, flush_eq hH, chain_eq hH]
theorem pathL_sim (leaves root place x) : Sim h a id (pathL H a leaves root place x) (checkPaths leaves root [(place, (Compiler.hash x).evaluate h)]) := by
  have := paths_sim (a := a) hH leaves root.toByteArray [(place, H x.toByteArray)]
  rwa [L_toByteArray, up, List.map_singleton, hH, L_toByteArray] at this
theorem openingL_sim (shape) (root : Bytes) (places) : Sim h a (List.map L) (opening H a shape root.toByteArray places) (shape.opening root places) := by
  have := opening_sim (a := a) hH shape root.toByteArray places; rwa [L_toByteArray] at this
theorem start_eq (label) (x : Bytes) : (Compiler.chain (littleEndian 32 0) label x).evaluate h = ⟨L (chain H zero32 label x.toByteArray), 0, L .empty⟩ := by
  rw [← chain_eq hH, zero32, L_toByteArray, L_toByteArray]
theorem fileHashes_eq (part : Committed Name Secret) : part.fileHashes.evaluate h = fileHashes H part := by
  simp only [Committed.fileHashes, fileHashes, hashL_eq hH, evaluate_bind, evaluate_pure, evaluate_mapM]
theorem unsealed_sim (part : Committed Name Secret) (root) : Sim h a id (unsealed H a part root) (part.unseal root) :=
  Sim.bind (f := fun o => (L a).drop o) (fun _ => rfl) fun _ => Sim.bind (openingL_sim hH _ _ _) fun _ => .ask <|
    Sim.bind (.guard (by simp only [Committed.point, evaluate_bind, start_eq hH, Cell.value, hashL_eq hH])) fun _ => Sim.bind (f := id) (fun _ => rfl) fun _ => .pure rfl
include hC
variable [DecidableEq Name]
theorem run_sim (q : Q Name α) : ∀ state pending roots, Sim h a id (q.run H C a state pending roots) (q.rounds.run ⟨L state, 0, L pending⟩ roots) := by
  induction q with
  | accept => exact fun _ _ _ => .pure rfl
  | reject => exact fun _ _ _ => .fail
  | message n next ih => exact fun _ _ _ => Sim.bind (.take _) fun m => by simp only [toByteArray_L, ← L_append]; exact ih _ _ _ _
  | oracle name shape next ih => exact fun _ _ _ => Sim.bind (.take _) fun m => .ask (by rw [absorb_eq hH]; exact ih _ _ _)
  | draw count next ih =>
    refine fun state pending roots => .ask (.skip (fun _ => Reading.at_mapM_of _ _ _ _ (fun _ _ => Reading.at_liftM ..) _) (.ask ?_))
    rw [flush_eq hH, show (Transcript.absorb _ "drawn" []).evaluate h = _ from absorb_eq hH _ _ _ .empty]
    rw [Q.run]
    convert ih (C (flush H state pending) count) _ _ _ using 4
    · refine Drawn.ext (funext fun i => ?_); rw [hC]; split <;> simp [*, number, L]
    · rfl
  | query names places next ih =>
    refine fun state pending roots => Sim.bind (.mapM (f := List.map L) (fun name => ?_) _) fun m => .ask (by simp only [back, flush_eq hH]; exact ih _ _ _ _)
    cases roots.lookup name; exacts [.fail, openingL_sim hH _ _ _]
  | work bits next ih =>
    refine fun state pending roots => .ask ?_
    rw [flush_eq hH]
    exact Sim.bind (.take _) fun m => .ask (Sim.bind (.guard (by rw [worked_iff, hH, L_hIn, L_append, L_append]; rfl)) fun _ => .ask (by rw [absorb_eq hH]; exact ih _ _ _))
theorem start_sim (q : Q Name α) (label x roots) : Sim h a id (q.start H C a label x roots) (q.rounds.start label x roots) := .ask (by rw [start_eq hH]; exact run_sim hH hC _ _ _ _)
theorem first_eq (part : Committed Name Secret) {rounds string} (e : ∀ o, part.rounds string o = (rounds o).rounds) (c w) :
    Check.at h (part.first string c (L w) none) = first H C part rounds c w := by
  have inj (d : Digest) : digestBytes d = digestBytes c ↔ d = c := ⟨fun e => HashCore.digOfDigest_injective <| BitVec.eq_of_toNat_eq <| by
    have := congrArg HashCore.ofLE e; simpa only [digestBytes_eq, HashCore.Dig.bytes, Quick.Run.ofLE_le, Nat.mod_eq_of_lt (BitVec.isLt _)] using this, fun e => e ▸ rfl⟩
  refine (Sim.whole (f := id) ?_).trans Option.map_id'
  · refine Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => .ask <|
      Sim.bind (.guard ?_) fun _ => .ask <| Sim.bind (f := id) ?_ fun _ => .pure rfl
    · rw [← inj, hashL_eq hH, Committed.commitment, evaluate_bind, fileHashes_eq hH]; rfl
    · rw [if_pos rfl, fileHashes_eq hH, e]; exact Sim.bind (unsealed_sim hH _ _) fun _ => Sim.bind (start_sim hH hC _ _ _ _) fun _ => .guard .rfl
theorem link_eq (part : Committed Name Secret) {rounds string} (e : ∀ o, part.rounds string o = (rounds o).rounds) (c w n) :
    Check.at h (part.check string c (L w) (L n) none) = link H C part rounds c w n := by
  rw [Committed.check, Check.at_bind, link]
  refine congrArg₂ _ (first_eq hH hC part e c w) (funext fun q => (Sim.whole (f := id) ?_).trans Option.map_id')
  · exact Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (.guard .rfl) fun _ => .ask <| Sim.bind (pathL_sim hH _ _ _ _) fun _ =>
      Sim.bind (takeL_sim _) fun _ => Sim.bind (.guard .rfl) fun _ => .ask <| .ask <| .pure (by simp only [hashL_eq hH]; rfl)
end KL.File
