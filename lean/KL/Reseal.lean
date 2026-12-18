-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Reseal.lean: one algorithm writes all bytes that part the proofs. It keeps the files' constant bytes and asks the hash function for each digest that the verifier tests. The theorems ask that files name their indexes plainly (plainIndexes). -/
import KL.FinalOnceAnyMet
import KL.IndexPlain
import KL.PickedKitsRoom
namespace KL.Final.Reseal
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference Final.Proof
local notation "Det" => DeterministicOracleAlgorithm
variable (src : Sources) (T : Papers) (laid : Bridge.Setup)
/-- The frame of an index, if there is one. -/
def indexed (has : Bool) (frame : Bytes) (digest : Det Bytes) : Det Bytes := if has then do pure (reindexed frame (Bridge.hex (← digest))) else pure frame
/-- The first bytes of a proof. -/
def first (part : ℕ) : Det Bytes := let x := hashedFirst T part; do pure (x.take (x.length - 64) ++ Bridge.hex (← Tie.firstDigest src T part))
def named (text : String) : Det Bytes := digits (tagged 9 text.toUTF8.toList)
def reframed (frame said laid : Bytes) : Bytes := frame.take (frame.length - 147) ++ (", states ".toUTF8.toList ++ said ++ ", laid as ".toUTF8.toList) ++ laid
/-- **A commitment's bytes**: its frame, the first bytes of its proofs and the frame of their index. -/
def side (text : String) (guard : Bool) : Det (Bytes × Bytes × Bytes) := do
  let h := Tie.halfAt T guard
  let index ← indexed h.part.near.isSome h.indexFrame (Tie.onceDigest h)
  pure (reframed h.frame (← named text) (← digits (reading T laid guard)), ← first src (T.framed (index, index)) guard.toNat, index)
/-- **A batch's**: first bytes, the digest of the whole text, the frame of its index. -/
def batch (whole : String) (digest : Det Bytes := Tie.indexDigest T) : Det (Bytes × Bytes × Bytes) := do
  let states ← named whole
  let indexFrame ← indexed (T.index ≠ {}) T.indexFrame digest
  pure (← first src { T with states, indexFrame } 2, states, indexFrame)
def moved (frames : Bytes × Bytes) : Option (Bytes × Bytes) := if frames = (T.model.indexFrame, T.guard.indexFrame) then none else some frames
def joined (a b c : Bytes × Bytes × Bytes) : Seal := ⟨a.1, b.1, a.2.1, b.2.1, c.1, c.2.1, c.2.2, moved T (a.2.2, b.2.2)⟩
/-- **The separators** of files under a text. -/
def separators (files : PublicFiles) (text : String) : Det Seal := let T := files.schedules; do
  pure (joined T (← side src T files.layout ((files.modelPart text).getD "") false) (← side src T files.layout ((files.part text).getD "") true) (← batch src T text))
variable {src T laid}
/-- **A commitment's bytes follow its own files**: programs, data, kinds of matrices, layout and text. -/
theorem side_congr {src' T' laid' text} (g : Bool) (texts : (rolesOf g.toNat).map src = (rolesOf g.toNat).map src') (half : Tie.halfAt T g = Tie.halfAt T' g)
    (kinds : drawnKinds T.kinds (Bridge.movesOf (Tie.halfAt T g)) = drawnKinds T'.kinds (Bridge.movesOf (Tie.halfAt T' g))) (read : reading T laid g = reading T' laid' g) : side src T laid text g = side src' T' laid' text g := by
  have one x : first src (T.framed x) g.toNat = first src' (T'.framed x) g.toNat := by
    simp only [first, Tie.firstDigest, Tie.firstText, Tie.filesAt, Tie.reelsAt, texts]
    cases g <;> simp only [Tie.halfAt, Bool.false_eq_true, if_false, if_true, Bool.toNat, cond, programsOf, tapesAt, keyedAt, hashedFirst, Papers.framed, Bridge.movesOf] at half kinds ⊢ <;> simp only [half] at kinds ⊢ <;> simp only [kinds]
  simp only [side, one, half, read]
namespace Proof
variable {h : Hash}
theorem words : ", states ".toUTF8.toList = [44, 32, 115, 116, 97, 116, 101, 115, 32] ∧ ", laid as ".toUTF8.toList = [44, 32, 108, 97, 105, 100, 32, 97, 115, 32] := by decide +kernel
theorem hexLength (x) : (Bridge.hex ((Compiler.hash x).evaluate h)).length = 64 := by rw [evaluate_hash']; exact Tie.hex_length _
theorem digits_eq (x) : (digits x).evaluate h = Bridge.hex ((Compiler.hash x).evaluate h) := evaluate_bind ..
theorem last {a x : Bytes} (l : x.length = 64) : Tie.ending (a ++ x) = x := by rw [Tie.ending, List.length_append, l, Nat.add_sub_cancel, List.drop_left]
theorem first_eq (part) : let x := (first src T part).evaluate h; Tie.ending x = Bridge.hex ((Tie.firstDigest src T part).evaluate h) ∧ x.length = (hashedFirst T part).length - 64 + 64 ∧
    x.take ((hashedFirst T part).length - 64) = (hashedFirst T part).take ((hashedFirst T part).length - 64) := by
  have l : (Bridge.hex ((Tie.firstDigest src T part).evaluate h)).length = 64 := by simp only [Tie.firstDigest, evaluate_bind]; exact hexLength _
  simp only [first, evaluate_bind, evaluate_pure]; exact ⟨last l, by simp [l], List.take_left' (by simp)⟩
theorem first_few {part n} (few : Few (Tie.firstDigest src T part) n Any) : Few (first src T part) n Any := Counted.step few (fun _ _ => Counted.done trivial) le_rfl
theorem first_own {part} (a : tiedAt src T part) : (first src T part).evaluate blake2b = hashedFirst T part := by
  simp only [first, evaluate_bind, evaluate_pure]; rw [← Tie.first_blake a]; exact List.take_append_drop ..
theorem stated {f u z : Bytes} (lu : u.length = 64) (lz : z.length = 64) : Tie.statedIn (reframed f u z) = u ∧ ", states ".toUTF8.toList <:+: reframed f u z := by
  refine ⟨?_, _, _, by rw [reframed]; simp only [List.append_assoc]; rfl⟩
  rw [Tie.statedIn, reframed, words.1, words.2, List.append_assoc, List.drop_left' (by simp [lu, lz]), List.take_left' (by simp [lu]), List.append_assoc, List.drop_left' (i := 9) rfl, List.take_left' lu]
theorem reframed_own {f text y} (a : Says.Last f text) (b : f.drop (f.length - 64) = hexDigest y) : reframed f (Says.digest text.toUTF8.toList) (hexDigest y) = f := by
  have lu : (Says.digest text.toUTF8.toList).length = 64 := by rw [Says.digest, ← Tie.hex_blake]; exact hexLength _
  unfold Says.Last at a; generalize Says.digest text.toUTF8.toList = u at a lu ⊢
  have l := congrArg List.length a; rw [words.1, words.2] at l; simp [lu] at l
  have big : 147 ≤ f.length := by
    by_contra n
    have e := congrArg (·[82]?) a; rw [words.1, words.2, show f.length - 147 = 0 by omega] at e
    simp [lu] at e
    refine (digit (x := (Compiler.hash y).evaluate blake2b) (c := 32) ?_).1 rfl
    rw [Tie.hex_blake, ← b]; exact List.mem_of_getElem? (i := 82 - (f.length - 64)) (by rw [List.getElem?_drop, ← e]; exact congrArg (f[·]?) (by omega))
  rw [reframed, ← a, ← b, show f.length - 64 = f.length - 147 + 83 by omega, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
variable {has : Bool} {frame : Bytes} {digest : Det Bytes} (l : (Bridge.hex (digest.evaluate h)).length = 64)
include l in
theorem indexed_around : around ((indexed has frame digest).evaluate h) = around frame := by
  unfold indexed; split; exacts [(congrArg around (evaluate_bind ..)).trans (around_reindexed l), rfl]
theorem indexed_names (yes : has) (once : namesOnce frame) : (indexNames ((indexed has frame digest).evaluate h)).eraseDups = [Bridge.hex (digest.evaluate h)] := by
  rw [indexed, if_pos yes, evaluate_bind, evaluate_pure, names_reindexed once ⟨fun m => (digit m).1 rfl, fun m => (digit m).2.1 rfl⟩]; rfl
theorem indexed_own (k : has → namesOnce frame ∧ (indexNames frame).eraseDups = [Bridge.hex (digest.evaluate h)]) : (indexed has frame digest).evaluate h = frame := by
  unfold indexed; split; exacts [(evaluate_bind ..).trans (reindexed_own (k ‹_›).1 (k ‹_›).2), rfl]
theorem indexed_few {n} (few : Few digest n Any) : Few (indexed has frame digest) n Any := by
  unfold indexed; split; exacts [Counted.step few (fun _ _ => Counted.done trivial) le_rfl, Counted.done trivial]
theorem plainHalf (plain : plainIndexes T) (g) (has : (Tie.halfAt T g).part.near.isSome) : namesOnce (Tie.halfAt T g).indexFrame ∧ around (Tie.halfAt T g).indexFrame ≠ around T.indexFrame :=
  (of_decide_eq_true plain).2.1 _ (by cases g; exacts [.head _, .tail _ (.head _)]) has
theorem side_few {text} (g : Bool) (few : (tapesAt T g.toNat).eraseDups.length ≤ 25) (brief : Tie.Brief (Tie.halfAt T g)) : Few (side src T laid text g) 53 Any :=
  Counted.step (indexed_few (Tie.onceDigest_few brief)) (fun _ _ => Counted.step (digits_few _) (fun _ _ => Counted.step (digits_few _) (fun _ _ => Counted.step
    (first_few (Tie.first_few (by cases g <;> exact few))) (fun _ _ => Counted.done trivial) (by decide)) (by decide)) (by decide)) (by decide)
theorem batch_few {text} (few : (tapesAt T 2).eraseDups.length ≤ 25) (brief : Few digest 33 Any) : Few (batch src T text digest) 65 Any :=
  Counted.step (digits_few _) (fun _ _ => Counted.step (indexed_few brief) (fun _ _ => Counted.step
    (first_few (Tie.batch_few (by exact few))) (fun _ _ => Counted.done trivial) (by decide)) (by decide)) (by decide)
theorem side_own {text} (g : Bool) (a : firstTied src T) (b : tied T laid) (c : indexTied T) (plain : plainIndexes T) (said : Says.Last (Tie.halfAt T g).frame text) :
    (side src T laid text g).evaluate blake2b = let x := Tie.halfAt T g; (x.frame, x.bound, x.indexFrame) := by
  have i : (indexed (Tie.halfAt T g).part.near.isSome (Tie.halfAt T g).indexFrame (Tie.onceDigest (Tie.halfAt T g))).evaluate blake2b = _ := indexed_own fun has => ⟨(plainHalf plain g has).1, by
    have := Tie.once_blake (x := Tie.halfAt T g) (tied_once c g); rw [Tie.onceTest, if_pos has, evaluate_bind, evaluate_pure] at this; exact of_decide_eq_true this⟩
  have t part m : tiedAt src T part := List.all_eq_true.1 (Bool.and_eq_true_iff.1 a).1 part m
  simp only [side, named, evaluate_bind, evaluate_pure, i, digits_eq, Tie.hex_blake]
  refine Prod.ext (reframed_own said ((of_decide_eq_true b).2 g)) (Prod.ext ?_ rfl)
  cases g; exacts [first_own (T := T.framed _) (t 0 (by decide)), first_own (T := T.framed _) (t 1 (by decide))]
theorem batch_own {text} (a : firstTied src T) (c : indexTied T) (plain : plainIndexes T) (said : T.states = Says.digest text.toUTF8.toList) (i : digest.evaluate blake2b = (Compiler.hash (indexBytes T)).evaluate blake2b) :
    (batch src T text digest).evaluate blake2b = (T.describe, T.states, T.indexFrame) := by
  have k : (indexed (T.index ≠ {}) T.indexFrame digest).evaluate blake2b = _ := indexed_own fun has => have has := of_decide_eq_true has; ⟨(of_decide_eq_true plain).1 has, by rw [tied_names c, if_neg has, i, Tie.hex_blake]⟩
  have s : (named text).evaluate blake2b = T.states := by rw [named, digits_eq, Tie.hex_blake, said]; rfl
  simp only [batch, evaluate_bind, evaluate_pure, k, s]
  exact Prod.ext (first_own (List.all_eq_true.1 (Bool.and_eq_true_iff.1 a).1 2 (by decide))) rfl
/-- The papers under such bytes. -/
def under (T : Papers) (a b c : Bytes × Bytes × Bytes) : Papers :=
  { T with model := { T.model with frame := a.1, bound := a.2.1, indexFrame := a.2.2 }, guard := { T.guard with frame := b.1, bound := b.2.1, indexFrame := b.2.2 }, describe := c.1, states := c.2.1, indexFrame := c.2.2 }
theorem sealed_eq (files : PublicFiles) (a b c) : files.sealed (joined files.schedules a b c) = { files with schedules := under files.schedules a b c } := by
  simp only [PublicFiles.sealed, joined, moved, under]; split; swap; · rfl
  rename_i e; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]; rfl
theorem first_under {a b c} : let F := Tie.firstDigest src; F (under T a b c) 0 = F (T.framed (a.2.2, a.2.2)) 0 ∧ F (under T a b c) 1 = F (T.framed (b.2.2, b.2.2)) 1 ∧ F (under T a b c) 2 = F { T with states := c.2.1, indexFrame := c.2.2 } 2 := by
  simp only [Tie.firstDigest, Tie.firstText, Tie.reelsAt, programsOf, tapesAt, keyedAt, under, Papers.framed, Bridge.movesOf, and_self]
theorem reading_under {a b c g} : reading (under T a b c) laid g = reading T laid g := by cases g <;> simp only [reading, under, Bool.false_eq_true, if_false, if_true]
theorem lastOf {f} {o : Option String} (k : ∀ x ∈ o, Says.Last f x) (s : o.isSome) : Says.Last f (o.getD "") := by cases o; exacts [(nomatch s), k _ rfl]
theorem names_under (c : indexTied T) (plain : plainIndexes T) {x y z} (e : z.2.2 = (indexed (T.index ≠ {}) T.indexFrame digest).evaluate h) :
    (indexNames (under T x y z).indexFrame).eraseDups = if (under T x y z).index = {} then [] else [Bridge.hex (digest.evaluate h)] := by
  show (indexNames z.2.2).eraseDups = if T.index = {} then [] else _
  rw [e]; split <;> rename_i n
  · rw [indexed_own (absurd n <| of_decide_eq_true ·), tied_names c, if_pos n]
  · exact indexed_names (decide_eq_true n) ((of_decide_eq_true plain).1 n)
theorem ties {part whole model} (a : firstTied src T) (c : indexTied T) (plain : plainIndexes T) : let U := under T ((side src T laid model false).evaluate h) ((side src T laid part true).evaluate h) ((batch src T whole digest).evaluate h)
    (Tie.tie src U laid part whole model digest).evaluate h = true ∧ ∀ g, (Tie.onceTest (Tie.halfAt U g)).evaluate h = true := by
  have n := (of_decide_eq_true (Bool.and_eq_true_iff.1 a).2).1
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true] at n
  have once g frame bound : (Tie.onceTest { Tie.halfAt T g with frame, bound, indexFrame := (indexed (Tie.halfAt T g).part.near.isSome (Tie.halfAt T g).indexFrame (Tie.onceDigest (Tie.halfAt T g))).evaluate h }).evaluate h = true := by
    unfold Tie.onceTest; split <;> rename_i has
    · exact (evaluate_bind ..).trans (decide_eq_true (indexed_names has (plainHalf plain g has).1))
    · exact decide_eq_true ((indexed_own (absurd · has)).trans (once_none (tied_once c g) has))
  simp only [side, batch, named, evaluate_bind, evaluate_pure, digits_eq]
  refine ⟨?_, fun g => by cases g; exacts [once false .., once true ..]⟩
  simp only [Tie.tie, evaluate_bind, evaluate_pure, evaluate_mapM, decide_eq_true_eq, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true, Option.toList_some, List.forall_mem_singleton, List.flatten_cons, List.flatten_nil, List.append_nil, first_under, reading_under]
  refine ⟨⟨⟨iff_of_true rfl (stated (hexLength _) (hexLength _)).2, (stated (hexLength _) (hexLength _)).1⟩, rfl, (stated (hexLength _) (hexLength _)).1⟩, ⟨(first_eq 0).2.1.trans (congrArg (· - 64 + 64) n.1), (first_eq 1).2.1.trans (congrArg (· - 64 + 64) n.2.1), (first_eq 2).2.1.trans (congrArg (· - 64 + 64) n.2.2)⟩,
    ⟨(first_eq 0).1, (first_eq 1).1, (first_eq 2).1⟩, ⟨last (hexLength _), last (hexLength _)⟩, ?_⟩
  exact names_under c plain rfl
theorem formed {files : PublicFiles} (form : files.FormedOnce) (bytes : Seal) (plain : plainIndexes files.schedules) (once : ∀ g, around ((files.sealed bytes).onceFrame g) = around (Tie.halfAt files.schedules g).indexFrame)
    (i : around bytes.indexFrame = around files.schedules.indexFrame) : (files.sealed bytes).FormedOnce := by
  have has g : (files.sealed bytes).kernel.hasIndex g = (Tie.halfAt files.schedules g).part.near.isSome := by obtain ⟨_, _, _ | _⟩ := files <;> cases g <;> rfl
  exact ⟨Picked.Kits.formed_sealed _ form.1, by rw [← PublicFiles.sealedKernel_eq]; exact ⟨fun g => by have := form.2.1.1 g; cases g <;> exact this, form.2.1.2⟩,
    fun a x => (of_decide_eq_true plain).2.2 (has false ▸ a false) (has true ▸ a true) ((once false).symm.trans ((congrArg around x).trans (once true))), fun g a x => (plainHalf plain g (has g ▸ a)).2 ((once g).symm.trans ((congrArg around x).trans i))⟩
end Proof
open Proof
variable {setup : Setup} {text : String} (read : ∃ pin tokens, setup.Read pin src (some text) tokens)
/-- The files with these bytes. -/
def picked (bytes : Seal) : Picked := { bytes with setup, texts := src, statement := some text, read }
include read
theorem sizes : (∀ part < 3, (tapesAt setup.schedules part).eraseDups.length ≤ 25) ∧ ∀ g, Tie.Brief (Tie.halfAt setup.schedules g) :=
  ⟨(taken (picked read setup.own)).2.1, fun g => Tie.brief_of (tied_once (picked read setup.own).named g)⟩
theorem sides_few (text g) : Few (side src setup.schedules setup.layout text g) 53 Any := side_few g ((sizes read).1 _ (by cases g <;> decide)) ((sizes read).2 g)
theorem batches_few : Few (batch src setup.schedules text) 65 Any := batch_few ((sizes read).1 2 (by decide)) (Tie.index_few setup.listed.2.1.1)
/-- **It asks little.** -/
theorem few : Few (separators src setup text) 171 Any :=
  Counted.step (sides_few read ..) (fun _ _ => Counted.step (sides_few read ..) (fun _ _ => Counted.step (batches_few read) (fun _ _ => Counted.done trivial) (by decide)) (by decide)) (by decide)
variable (plain : plainIndexes setup.schedules)
include plain
/-- **Under BLAKE2b it writes the files' own bytes.** -/
theorem atBlake : (separators src setup text).evaluate blake2b = setup.own := by
  obtain ⟨_, _, read⟩ := read; have a := Final.Proof.first read; have c := read.named; have n := Final.Proof.naming read
  have x := side_own false a (Final.Proof.tie setup) c plain (lastOf (weighing read) rfl); have y := side_own true a (Final.Proof.tie setup) c plain (lastOf n.1.2 rfl)
  have z := batch_own (text := text) a c plain (n.2.trans (Option.elim_some ..)) Tie.index_blake
  simp only [separators, evaluate_bind, evaluate_pure, x, y, z, joined, moved, Tie.halfAt, PublicFiles.own, Bool.false_eq_true, if_false, if_true]
/-- **Under every hash function its bytes pass the test of digests** and keep the form that keys ask. -/
theorem passes (hash) : let bytes := (separators src setup text).evaluate hash
    (Once.tie (picked read bytes)).evaluate hash = true ∧ (setup.FormedOnce → (setup.sealed bytes).FormedOnce) := by
  obtain ⟨_, _, r⟩ := id read
  have k := ties (laid := setup.layout) (h := hash) (digest := Tie.indexDigest setup.schedules) (part := (setup.part text).getD "") (whole := text) (model := (setup.modelPart text).getD "") (Final.Proof.first r) r.named plain
  simp only [separators, evaluate_bind, evaluate_pure]
  refine ⟨?_, fun form => formed form _ plain (fun g => ?_) ?_⟩
  · rw [Once.tie, show ∀ b, (picked read b).files = setup.sealed b from fun _ => rfl, sealed_eq]
    simp only [Tie.onceTie, evaluate_bind, evaluate_pure, Bool.and_eq_true]; exact ⟨k.1, k.2 false, k.2 true⟩
  · rw [sealed_eq]; simp only [side, evaluate_bind, evaluate_pure]
    cases g <;> exact indexed_around (by simp only [Tie.onceDigest, evaluate_bind]; exact hexLength _)
  · simp only [joined, batch, evaluate_bind, evaluate_pure]; exact indexed_around (by simp only [Tie.indexDigest, evaluate_bind]; exact hexLength _)
end KL.Final.Reseal
