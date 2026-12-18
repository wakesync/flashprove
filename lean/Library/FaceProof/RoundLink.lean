-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundLink.lean: an accepted check of one committed secret in a good log: what it costs, and that it ties the named copy to the anchor.
-/
import Face.CompilerSkip
import FaceProof.RoundTies
import FaceProof.RoundFamily

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Name Secret : Type} [DecidableEq Name] {part : Committed Name Secret} {h : Hash} {H : Log}

theorem unH_tagged {u : ℕ} (hu : u < 128) (x : Bytes) : unH (tagged u x) = x := by rw [tagged_eq]; exact unH_hInput hu x

theorem fileHashes_length (part : Committed Name Secret) : (part.fileHashes.evaluate h).length = 32 * part.publicFiles.length := by
  simp only [Committed.fileHashes, evaluate_bind, evaluate_pure, evaluate_mapM, evaluate_hash]
  induction part.publicFiles with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, ih, Dig.length_bytes, List.length_cons]; omega

theorem silent_fileHashes (part : Committed Name Secret) : Silent (asks h part.fileHashes) := by
  intro y m
  simp only [Committed.fileHashes, asks_bind, asks_pure, asks_mapM, asks_hash, List.append_nil, List.mem_flatMap,
    List.mem_singleton] at m
  obtain ⟨a, -, rfl⟩ := m
  rw [use_tagged (by omega)]; omega

theorem ofBytes_hash (x : Bytes) : Dig.ofBytes (bytesHash h x).bytes = fn h x := Dig.ofBytes_bytes _

section steps
variable {α β : Type} {file rest : Bytes} {qs : List Bytes} {b : β}

theorem Reading.read_bind {n : ℕ} {f : Bytes → _root_.FlashProve.Compiler.Reading β} : Reading.Does h (read n >>= f) file b rest qs ↔
    ∃ m mid, m.length = n ∧ file = m ++ mid ∧ Reading.Does h (f m) mid b rest qs := by
  simp only [Reading.does_bind, Reading.does_read]
  exact ⟨fun ⟨m, mid, _, _, ⟨x, y, z⟩, r, e⟩ => ⟨m, mid, x, y, by subst z e; exact r⟩,
    fun ⟨m, mid, x, y, r⟩ => ⟨m, mid, [], qs, ⟨x, y, rfl⟩, r, rfl⟩⟩

theorem Reading.lift_bind {x : DeterministicOracleAlgorithm α} {f : α → _root_.FlashProve.Compiler.Reading β} :
    Reading.Does h (liftM x >>= f) file b rest qs ↔ ∃ q, Reading.Does h (f (x.evaluate h)) file b rest q ∧ qs = asks h x ++ q := by
  simp only [Reading.does_bind, Reading.does_liftM]
  exact ⟨fun ⟨_, _, _, q, ⟨x, y, z⟩, r, e⟩ => ⟨q, by subst x y; exact r, by subst z; exact e⟩,
    fun ⟨q, r, e⟩ => ⟨_, _, _, q, ⟨rfl, rfl, rfl⟩, r, e⟩⟩

theorem Reading.guard_bind {p : Prop} [Decidable p] {f : Unit → _root_.FlashProve.Compiler.Reading β} :
    Reading.Does h (guard p >>= f) file b rest qs ↔ p ∧ Reading.Does h (f ()) file b rest qs := by
  simp only [Reading.does_bind, Reading.does_guard]
  exact ⟨fun ⟨_, _, _, _, ⟨x, y, z⟩, r, e⟩ => ⟨x, by subst y z e; exact r⟩,
    fun ⟨x, r⟩ => ⟨(), _, [], qs, ⟨x, rfl, rfl⟩, r, rfl⟩⟩

theorem Check.lift_bind {x : DeterministicOracleAlgorithm α} {f : α → Check β} :
    Check.Does h (liftM x >>= f) b qs ↔ ∃ q, Check.Does h (f (x.evaluate h)) b q ∧ qs = asks h x ++ q := by
  simp only [Check.does_bind, Check.does_liftM]
  exact ⟨fun ⟨_, _, q, ⟨x, z⟩, r, e⟩ => ⟨q, by subst x; exact r, by subst z; exact e⟩,
    fun ⟨q, r, e⟩ => ⟨_, _, q, ⟨rfl, rfl⟩, r, e⟩⟩
end steps

/-- What an accepted check of a secret leaves. -/
structure Linked (Z : Family Name) (h : Hash) (H : Log) (part : Committed Name Secret) (sampleError : ℝ≥0∞) (errors : Bytes → List ℝ≥0∞)
    (tied : Oracle → Bytes × Bytes → Oracle → Prop) (c : Commitment) (link : Link Name) (qs : List Bytes) : Prop where
  cost : ∃ options, (qs.map (Z.weight (short (fn h)) H)).sum ≤ sampleError + (errors options).sum
  form : ∃ (head names : Dig) (root y : Bytes), link.statement = digestBytes c ++ head.bytes ++ names.bytes ∧
    link.roots = [(part.copy.1, part.copy.2, root)] ∧ link.data = dataAt H head names ∧
    oracleAt H part.copy.2 (Dig.ofBytes root) = part.namedAt H names ∧ (y, digOfDigest c) ∈ H ∧ use y = 7 ∧
    ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) →
      tied (part.openAt H (digAt y part.rootAt)) link.data (part.namedAt H names))

def Committed.second (part : Committed Name Secret) (commitment : Commitment) (namesFile : Bytes) (first : Bytes × Bytes × Bytes) :
    Check (Link Name) :=
  Reading.whole namesFile do
    let copy ← read 4
    let root ← read 32
    guard (1 ≤ number copy)
    checkPaths part.copies first.2.1 [(number copy - 1, ← hash (tagged 21 root))]
    let values ← read part.valuesLength
    guard (part.linked first.2.2 (number copy) values)
    pure { statement := digestBytes commitment ++ (← hash (tagged 9 first.1)) ++ (← hash (tagged 9 (copy ++ root ++ values)))
           roots := [(part.copy.1, part.copy.2, root)], data := (first.2.2, values) }

theorem check_split {string : List Bytes} {c : Commitment} (file names kept) :
    part.check string c file names kept = part.first string c file kept >>= part.second c names := rfl

/-- The proof of a weights file as a spot, at a claim on the anchor with its sample, the copies and the index. -/
def Committed.spotOf (part : Committed Name Secret) (string : List Bytes) (errors : Bytes → List ℝ≥0∞) (claim : Oracle → (ℕ → Oracle) → Bytes → Prop) (L : Log)
    (x : Bytes) : Spot Name :=
  ⟨Bytes, claim (part.openAt L (digAt x (part.at + 2))) (part.copyAt L (digAt x (part.at + 34))),
    part.rounds string ((x.drop part.at).take 2), [(part.anchor.1, (part.openAt L (digAt x (part.at + 2))).tail),
      (part.sealName, oracleAt L part.sealShape (digAt x (part.at + 2)))],
    errors ((x.drop part.at).take 2)⟩

/-- **An accepted weights file**: what it costs, and the claim that its proof enforces at points that separate. -/
theorem first_sound (Z : Family Name) (good : Good Z.X H) (of : Of (fn h) H) {string : List Bytes} {sampleError : ℝ≥0∞}
    {errors : Bytes → List ℝ≥0∞} {Sep : Oracle → Bytes → Prop} {claim : Oracle → (ℕ → Oracle) → Bytes → Prop} (regular : part.Regular Z.bound errors)
    (small : sampleError ≤ Z.bound) (sample : part.Samples Sep sampleError)
    (enforces : ∀ anchor point, part.anchor.2.Holds anchor → point.length = 32 → Sep anchor point → ∀ options root answer (copies : ℕ → Oracle), root.length = 32 →
      answer.length = part.answerLength → (∀ copy, part.copy.2.Holds (copies copy)) → (part.rounds string options).Enforces
        (claim (sampled (point ++ answer) anchor) copies) [(part.anchor.1, anchor), (part.sealName, [root ++ (point ++ answer)])] (errors options))
    (start : ∀ st d L, Z.start (short (fn h)) ((firstInput part.label st, d) :: L) =
      part.spotOf string errors claim ((firstInput part.label st, d) :: L) (firstInput part.label st))
    (places : ∀ st, digAt (firstInput part.label st) (part.at + 2) ∈ Z.X (firstInput part.label st) ∧
      digAt (firstInput part.label st) (part.at + 34) ∈ Z.X (firstInput part.label st))
    (start' : ∀ st d L, Z.start (short (fn h)) ((firstInput part.sampleLabel st, d) :: L) =
      ⟨Bytes, Sep (oracleAt ((firstInput part.sampleLabel st, d) :: L) part.anchor.2 (digAt (firstInput part.sampleLabel st) part.pointAt)), sampling Name, [], [sampleError]⟩)
    (place' : ∀ st, digAt (firstInput part.sampleLabel st) part.pointAt ∈ Z.X (firstInput part.sampleLabel st))
    {c : Commitment} {weights : Bytes} {r : Bytes × Bytes × Bytes} {qs : List Bytes}
    (r1 : Check.Does h (part.first string c weights none) r qs) (logged : Logged h H qs) :
    (∃ options, (qs.map (Z.weight (short (fn h)) H)).sum ≤ sampleError + (errors options).sum) ∧
      (∃ a : Bytes, a.length = 66 ∧ r.1 = a ++ r.2.2) ∧ r.2.2.length = part.indexLength ∧ ∃ y, (y, digOfDigest c) ∈ H ∧ use y = 7 ∧
      ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → claim (part.openAt H (digAt y part.rootAt)) (part.copyAt H (Dig.ofBytes r.2.1)) r.2.2) := by
  obtain ⟨head, root', index'⟩ := r
  unfold Committed.first at r1
  rw [Reading.does_whole] at r1
  rw [Reading.read_bind] at r1
  obtain ⟨options, _, lo, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨anchor, _, la, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨copies, _, lc, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨index, _, li, rfl, r1⟩ := r1
  rw [Reading.lift_bind] at r1
  obtain ⟨_, r1, rfl⟩ := r1
  rw [Reading.guard_bind] at r1
  obtain ⟨⟨-, ec⟩, r1⟩ := r1
  rw [Reading.lift_bind] at r1
  obtain ⟨_, r1, rfl⟩ := r1
  simp only [if_true] at r1
  rw [Reading.does_bind] at r1
  obtain ⟨_, _, q3, _, r1, r3, rfl⟩ := r1
  rw [Reading.does_pure] at r3
  obtain ⟨e, rfl, rfl⟩ := r3
  obtain ⟨rfl, rfl, rfl⟩ : head = _ ∧ root' = _ ∧ index' = _ := by simpa only [Prod.mk.injEq] using e
  rw [Reading.does_bind] at r1
  obtain ⟨tree, _, _, _, r0, r1, rfl⟩ := r1
  obtain ⟨salt, answer, -, -, ltree, lans, -, -, ea, rfl⟩ := does_unseal.1 r0
  rw [Reading.does_bind] at r1
  obtain ⟨found, _, q4, _, r1, r3, rfl⟩ := r1
  rw [Reading.does_guard] at r3
  obtain ⟨rfl, rfl, rfl⟩ := r3
  simp only [Committed.commitment, asks_bind, asks_digestOf, asks_hash, logged_append, logged_cons, logged_nil, evaluate_bind,
    evaluate_digestOf, evaluate_hash, and_true, List.append_nil] at logged ec ⊢
  obtain ⟨⟨-, l7⟩, -, ⟨l1, l0⟩, l4⟩ := logged
  have lsample : ((part.point tree).evaluate h ++ answer).length = 32 + part.answerLength := by
    rw [List.length_append, point_length, lans]
  have opened := openAt_seal good l1 ltree lsample
  have sealed := oracleAt_seal good l1 (by rw [List.length_append, ltree, lsample]; omega)
  rw [← Dig.ofBytes_bytes (fn h (part.sealInput _ _)), ← ea] at opened sealed
  clear ea
  generalize hfh : part.fileHashes.evaluate h = fh at *
  have lf : fh.length = 32 * part.publicFiles.length := hfh ▸ fileHashes_length part
  set st := part.configuration ++ fh ++ options ++ anchor ++ root' with hst
  have xo : ((firstInput part.label st).drop part.at).take 2 = options := by
    rw [show st = (part.configuration ++ fh) ++ (options ++ (anchor ++ root')) by simp [hst]]
    exact first_take _ _ _ _ (by simp [Committed.at, lf]) lo
  have xa : digAt (firstInput part.label st) (part.at + 2) = Dig.ofBytes anchor := by
    rw [show st = (part.configuration ++ fh ++ options) ++ (anchor ++ root') by simp [hst]]
    exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo]; omega) la
  have xc : digAt (firstInput part.label st) (part.at + 34) = Dig.ofBytes root' := by
    rw [show st = (part.configuration ++ fh ++ options ++ anchor) ++ (root' ++ []) by simp [hst]]
    exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo, la]; omega) lc
  obtain ⟨okA, okC, reg, -⟩ := regular
  obtain ⟨cost0, sound0⟩ := Z.start_sound good of (errors := [sampleError])
    (claim := Sep (oracleAt H part.anchor.2 (Dig.ofBytes tree))) (does_sampling (part := part) tree []) l0 (by simp)
    ⟨by decide, by simpa using small, fun _ => trivial⟩ fun d L s => by
      have xt : digAt (firstInput part.sampleLabel (tree ++ part.sampleFrame)) part.pointAt = Dig.ofBytes tree :=
        first_digAt _ [] _ _ rfl ltree
      rw [start', ← oracleAt_stable good s (seen_place List.mem_cons_self (extra_mem (place' _))) okA, xt]
      rfl
  obtain ⟨cost, sound⟩ := Z.start_sound good of (errors := errors options) r1 l4 (by simpa [seal_regular] using okA) (reg _ _) fun d L s => by
    have m := seen_place (List.mem_cons_self (a := (firstInput part.label st, d)) (l := L)) (extra_mem (places st).1)
    rw [start, Committed.spotOf, ← openAt_stable good s m okA, ← oracleAt_stable good s m (seal_regular part),
      ← copyAt_stable good s (seen_place List.mem_cons_self (extra_mem (places st).2)) okC, xo, xa, xc, opened]
    rfl
  subst ec
  refine ⟨⟨options, le_trans (le_of_eq ?_) (add_le_add (by simpa using cost0) cost)⟩, ⟨_, by simp [lo, la, lc], rfl⟩, li, _, l7,
    use_tagged (by omega) _, fun nb => ?_⟩
  · have z : ∀ {q : List Bytes}, Silent q → (q.map (Z.weight (short (fn h)) H)).sum = 0 := Z.weight_silent _ H
    rw [show ∀ a, a :: asks h (part.point tree) = [a] ++ asks h (part.point tree) from fun _ => rfl]
    simp only [List.map_append, List.sum_append]
    rw [z (silent_fileHashes part), z (q := [_]), z (q := [_])] <;> simp [use_tagged, use_sealInput]
  · have ya : digAt (tagged 7 (part.frame ++ fh ++ anchor)) part.rootAt = Dig.ofBytes anchor := by
      rw [← List.append_nil anchor, tagged_digAt 7 _ _ _ (by simp [Committed.rootAt, lf]) la, List.append_nil]
    have enf := enforces _ _ (oracleAt_holds _ _ _) (point_length part tree) (sound0 nb (sample _ (oracleAt_holds _ _ _))) options tree answer
      (part.copyAt H (Dig.ofBytes root')) ltree lans fun _ => oracleAt_holds _ _ _
    rw [ya, opened]
    exact sound nb (by simpa only [oraclesAt, List.map_cons, List.map_nil, sealed] using enf)

omit [DecidableEq Name] in
/-- **An accepted names file**: it costs nothing and names a copy whose values pass the test. -/
theorem second_named {X : Bytes → List Dig} (good : Good X H) {c : Commitment} {names a root' index' : Bytes} (la : a.length = 66) {link : Link Name} {qs : List Bytes}
    (r2 : Check.Does h (part.second c names (a ++ index', root', index')) link qs) (logged : Logged h H qs) :
    Silent qs ∧ ∃ (head names : Dig) (root values : Bytes) (copy : ℕ), link.statement = digestBytes c ++ head.bytes ++ names.bytes ∧
      link.roots = [(part.copy.1, part.copy.2, root)] ∧ link.data = dataAt H head names ∧ oracleAt H part.copy.2 (Dig.ofBytes root) = part.namedAt H names ∧
      link.data = (index', values) ∧ 1 ≤ copy ∧ copy ≤ part.copies ∧ part.linked index' copy values ∧
      part.copyAt H (Dig.ofBytes root') copy = part.namedAt H names := by
  unfold Committed.second at r2
  rw [Reading.does_whole] at r2
  rw [Reading.read_bind] at r2
  obtain ⟨copy, _, lk, rfl, r2⟩ := r2
  rw [Reading.read_bind] at r2
  obtain ⟨root, _, lr, rfl, r2⟩ := r2
  rw [Reading.guard_bind] at r2
  obtain ⟨one, r2⟩ := r2
  rw [Reading.lift_bind] at r2
  obtain ⟨_, r2, rfl⟩ := r2
  rw [Reading.does_bind] at r2
  obtain ⟨_, _, q5, _, paths, r2, rfl⟩ := r2
  rw [Reading.read_bind] at r2
  obtain ⟨values, _, lv, rfl, r2⟩ := r2
  rw [Reading.guard_bind] at r2
  obtain ⟨linked, r2⟩ := r2
  rw [Reading.lift_bind] at r2
  obtain ⟨_, r2, rfl⟩ := r2
  rw [Reading.lift_bind] at r2
  obtain ⟨_, r2, rfl⟩ := r2
  rw [Reading.does_pure] at r2
  obtain ⟨rfl, -, rfl⟩ := r2
  simp only [asks_hash, logged_append, logged_cons, logged_nil, evaluate_hash, and_true, List.append_nil] at logged paths ⊢
  obtain ⟨l21, l5, lh, ln⟩ := logged
  obtain ⟨quiet, path⟩ := checkPaths_down good paths l5 (by simp) (by simp [Dig.length_bytes])
  obtain ⟨lt, path⟩ := path _ List.mem_cons_self
  have named : part.namedAt H (fn h (tagged 9 (copy ++ root ++ values))) = oracleAt H part.copy.2 (Dig.ofBytes root) := by
    rw [Committed.namedAt, good.pre ln, Option.getD_some, if_pos (use_tagged (by omega) _), List.append_assoc,
      tagged_digAt 9 _ _ _ lk lr]
  refine ⟨by simp [quiet, use_tagged], fn h _, fn h _, root, values, number copy, rfl, rfl, ?_, named.symm, rfl, one, by simp only at lt; omega, linked, ?_⟩
  · rw [dataAt, good.pre lh, good.pre ln, Option.getD_some, Option.getD_some, unH_tagged (by omega), unH_tagged (by omega),
      List.drop_left' la, List.drop_left' (by simp [lk, lr])]
  · rw [Committed.copyAt, path, ofBytes_hash, Option.bind_some, good.pre l21, Option.getD_some, named, ← List.append_nil root,
      ← List.nil_append (root ++ []), tagged_digAt 21 [] root [] (n := 0) rfl lr, List.nil_append, List.append_nil]

theorem check_linked (Z : Family Name) (good : Good Z.X H) (of : Of (fn h) H) {string : List Bytes} {sampleError : ℝ≥0∞}
    {errors : Bytes → List ℝ≥0∞} {tied : Oracle → Bytes × Bytes → Oracle → Prop} (regular : part.Regular Z.bound errors)
    (small : sampleError ≤ Z.bound) (ties : part.Ties string sampleError errors tied)
    (start : ∀ st d L, Z.start (short (fn h)) ((firstInput part.label st, d) :: L) =
      part.spot string errors tied ((firstInput part.label st, d) :: L) (firstInput part.label st))
    (places : ∀ st, digAt (firstInput part.label st) (part.at + 2) ∈ Z.X (firstInput part.label st) ∧
      digAt (firstInput part.label st) (part.at + 34) ∈ Z.X (firstInput part.label st))
    (start' : ∀ st d L, Z.start (short (fn h)) ((firstInput part.sampleLabel st, d) :: L) =
      part.sampleSpot string sampleError errors tied ((firstInput part.sampleLabel st, d) :: L) (firstInput part.sampleLabel st))
    (place' : ∀ st, digAt (firstInput part.sampleLabel st) part.pointAt ∈ Z.X (firstInput part.sampleLabel st))
    {c : Commitment} {weights names : Bytes} {link : Link Name} {qs : List Bytes}
    (run : Check.Does h (part.check string c weights names none) link qs) (logged : Logged h H qs) :
    Linked Z h H part sampleError errors tied c link qs := by
  rw [check_split, Check.does_bind] at run
  obtain ⟨⟨head, root, index⟩, q1, q2, r1, r2, rfl⟩ := run
  obtain ⟨l1, l2⟩ := logged_append.1 logged
  obtain ⟨⟨o, cost⟩, ⟨a, la, e⟩, li, y, my, uy, sound⟩ := first_sound Z good of (Sep := part.TiesAt string errors tied)
    (claim := fun anchor copies index => index.length = part.indexLength → ∀ copy values, 1 ≤ copy → copy ≤ part.copies → part.linked index copy values →
      tied anchor (index, values) (copies copy)) regular small ties (fun _ _ _ _ t => t) start places start' place' r1 l1
  obtain rfl : head = a ++ index := e
  obtain ⟨quiet, hd, nm, rt, values, copy, e1, e2, e3, e4, e5, one, le, linked, e6⟩ := second_named good la r2 l2
  refine ⟨⟨o, by rwa [List.map_append, List.sum_append, Z.weight_silent _ H quiet, add_zero]⟩, hd, nm, rt, y, e1, e2, e3, e4, my, uy, fun nb => ?_⟩
  rw [e5, ← e6]
  exact sound nb li copy values one le linked

end FlashProve.Compiler
