-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Once.lean is sound: its two codes run Klv.tied, for a one-time proof and for a link. -/
import FV.Lower.Once
import FV.Sound.Rounds
import FV.Sound.Public
import KL.KlvOk
namespace FV.Low.Once
open KL (Ahead Index dom givenZ givenAns flat volume clip)
open KL.Klv (Papers Half)
open KL.File (Q)
open KL.Hash (blake drawn)
open HashCore.F128 (p128)
open FlashProve.Compiler (Bytes littleEndian)
open Quick.Run (L L_toByteArray)
variable {ν : Values} {T : Papers} {I : Index} {h : Half}

/-! ## The leaves at the start -/

/-- A system of which h is the one-time part. Its meaning plays no role. -/
def system (T : Papers) (h : Half) : KL.System p128 := ({ T with model := h } : Papers).system ⟨⊤, ⊤, ⊤, ⊤⟩
noncomputable def initial (T : Papers) (I : Index) (h : Half) (z answers : Bytes) : KL.Leaves Z :=
  (system T h).seen false (KL.Klv.fed (system T h).toGround I (h.data.leaves h.part)) (KL.readLeaf [1] z) (KL.readLeaf [1, h.rows - 1] answers)

theorem start_holds {points} (same : (ν points).bytes = h.bound.drop (h.bound.length - 32)) :
    (start I h points).Holds ν (initial T I h (ν 5).bytes (ν 6).bytes) 0 := by
  have three : (((({} : Known).set dom .dom).set givenZ (.raw 16 [1] 5)).set givenAns (.raw 16 [1, h.rows - 1] 6)).Holds ν
      (initial T I h (ν 5).bytes (ν 6).bytes) 0 := ((Known.Holds.empty.add (by exact rfl)).add (by exact rfl)).add (by exact rfl)
  refine List.foldrRecOn (motive := (Known.Holds · ν (initial T I h (ν 5).bytes (ν 6).bytes) 0)) _ _ ?_ fun k holds q _ => ?_
  · split_ifs with c; swap; exact three
    refine three.add ?_
    simp only [Leaf.Is, same]
    exact (if_neg c.1).trans (((system T h).beyond_eq ..).trans (if_pos ⟨rfl, c.2⟩))
  split; swap; exact holds
  obtain ⟨⟨other, base, unmade⟩, e⟩ := Option.ite_none_right_eq_some.1 ‹leafOf I h q.1 = _›
  obtain ⟨d, datum, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  have base : q.1 ∈ ((system T h).part false).book.base := base
  refine holds.add ?_
  simp only [initial, KL.System.seen, if_neg other.1, if_neg other.2.1, if_neg other.2.2, if_pos base, KL.Klv.fed, KL.make, unmade]
  exact Public.leaf_is datum e

/-! ## The index -/

/-- n elements, each as the 16 bytes of its least residue. -/
def elements (g : ℕ → Z) (n : ℕ) : Bytes := (List.range n).flatMap fun j => littleEndian 16 (g j).val

theorem map_flat_box : ∀ shape, (KL.box shape).map (flat shape) = List.range (volume shape)
  | [] => rfl
  | n :: shape => by
    have runs (V m) : ((List.range m).flatMap fun i => (List.range V).map (i * V + ·)) = List.range (m * V) := by
      induction m with
      | zero => simp
      | succ m ih => rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add]; simp
    rw [show volume (n :: shape) = (n + 1) * volume shape from rfl, ← runs, ← map_flat_box shape]
    simp only [KL.box, List.map_flatMap, List.map_map]; rfl

theorem shown_ok {k : Known} {σ ρ i shape} (holds : k.Holds ν σ ρ) :
    (shown k i shape).Post ν fun r => KL.writeLeaf shape (σ i) = elements (ν r).f (volume shape) := by
  mb found_ok => leaf known
  mb dense_ok (holds.leaves known) => q table
  mb need_ok => _ rfl
  refine .pure ?_
  rw [show σ i = _ from table, elements, ← map_flat_box, List.flatMap_map]
  exact List.flatMap_congr fun l hl => by rw [clip, if_pos (KL.mem_box.1 hl)]

/-! ## The rounds -/

/-- Registers 0 to 6 hold the proof, the state, the position behind the seal's opening, the two roots, and the seal's sample and answers.
If the first output ends at a position, then q ends there, and gives the index that the other two hold. -/
def Ties (h : Half) (more : List (ℕ × FlashProve.Compiler.TreeShape × Bytes)) (q : Q ℕ Bytes) (ν : Values) (outputs : List Reg) : Prop := let part := h.committed false
  ∃ a b c, outputs = [a, b, c] ∧ ∀ leaf pos last, Ends (ν a) last →
    KL.File.opening (blake true) (ν 0).bytes.toByteArray part.sealShape (ν 4).bytes.toByteArray [0] pos = some ([leaf], (ν 2).nat 0) →
    (ν 5).bytes = ((L leaf).drop 32).take 32 → (ν 6).bytes = (L leaf).drop 64 →
    q.run (blake true) (drawn true) (ν 0).bytes.toByteArray (ν 1).bytes.toByteArray .empty
      ((part.anchor.1, part.anchor.2, (ν 3).bytes) :: (dom, part.sealShape, (ν 4).bytes) :: more) pos = some (elements (ν b).f 2 ++ elements (ν c).f (2 * h.rows), last)

theorem run_query {α : Type} {H C a state o o' places found shape root} {f : ℕ} {roots} {next : List (List ByteArray) → Q ℕ α}
    (listed : roots.lookup f = some (shape, root)) (opened : KL.File.opening H a shape (List.toByteArray root) places o = some (found, o')) :
    (Q.query [f] places next).run H C a state .empty roots o = (next [found]).run H C a state .empty roots o' := by
  simp only [Q.run, List.mapM_cons, List.mapM_nil, listed, bind_assoc, pure_bind]
  exact congrArg (Option.bind · _) opened

theorem tied_ok {linking} {A : Ahead × Ahead} {options} (first : FlashProve.Iop.isSecond options = false) :
    (tied I h linking A.1).Post ν fun r => Ties h (if linking then [] else h.roots) (KL.Klv.tied T false I h linking A options) ν r.1 := by
  mb need_ok => _ ⟨rows, sane⟩
  mb literal_ok => points same
  mb fixed_ok => more roots
  mb rounds_ok (start_holds (T := T) same) (system T h).toGround => r run
  rw [List.map_cons, List.map_cons, roots] at run
  mb M.Post.self => b hb
  mb M.Post.self => c hc
  refine .pure ⟨_, _, _, rfl, fun leaf pos last ended opened sample answers => ?_⟩
  obtain ⟨σ, ρ, holds, run⟩ := run last ended
  have index : KL.writeLeaf [1] (σ (h.tries linking).1.z) ++ KL.writeLeaf [1, h.rows - 1] (σ (h.tries linking).1.ans) =
      elements (ν b).f 2 ++ elements (ν c).f (2 * h.rows) := by
    rw [(shown_ok holds).out hb, (shown_ok holds).out hc]; simp [volume, Nat.sub_add_cancel rows]
  rw [← index, KL.Klv.tied, run_query (by rfl) opened]
  refine run (fun σ _ => KL.writeLeaf [1] (σ (h.tries linking).1.z) ++ KL.writeLeaf [1, h.rows - 1] (σ (h.tries linking).1.ans)) _ ?_
  simp only [first, KL.Klv.pick, KL.Klv.Tries.at, Bool.false_eq_true, if_false, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, ← sample, ← answers]
  refine KL.Act.rounds_ops (G := (system T h).toGround) (KL.Klv.makes T.kinds rfl) _ _ _ (fun s σ ρ g => ?_) sane 0 0 0 (KL.Klv.pointed_ok (system T h) rfl rfl I _ (h := h) rfl rfl ..)
  rw [g.1 _ (by simp [KL.Act.add_ids]), g.1 _ (by simp [KL.Act.add_ids])]

/-! ## The program -/

/-- The code runs q, with these further roots. -/
def Runs (h : Half) (more : List (ℕ × FlashProve.Compiler.TreeShape × Bytes)) (q : Q ℕ Bytes) (code : ByteArray) : Prop :=
  ∃ m, compile 7 m = .ok (code, ()) ∧ ∀ ν : Values, m.Post ν fun r => Ties h more q ν r.1

theorem program_ok {safeguard file} {A B : Ahead × Ahead} (e : program I h safeguard A.1 B.1 = .ok file) :
    ∃ code linkCode, pack (parts h safeguard code linkCode) = .ok file ∧
      Runs h h.roots (KL.Klv.once T false I h A [0, 0]) code ∧ Runs h [] (KL.Klv.tied T false I h true B [1, 0]) linkCode := by
  simp only [program, bind, Except.bind] at e
  split at e; cases e; rename_i code one
  split at e; cases e; rename_i linkCode two
  refine ⟨code.1, linkCode.1, e, ⟨_, one, fun ν => ?_⟩, _, two, fun ν => tied_ok rfl⟩
  rw [KL.Klv.once, if_pos (by rfl)]
  exact tied_ok rfl
end FV.Low.Once
