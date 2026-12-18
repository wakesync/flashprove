-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvThin.lean: what a batch needs of the texts and of the one-time proofs, held after one check of them. -/
import KL.KlvFuse
namespace KL.Klv
open KL.File KL.Hash KL.Act HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)

/-- The steps, the work of each draw, the clients' checks, and the public leaves that are read. -/
structure Steps where
  acts : Acts
  works : List ℕ
  mine : List Body
  reads : List ℕ
structure Thin where
  papers : Papers
  batch : Steps × Steps
  ids : Bytes × Bytes
  heads : Link ℕ × Link ℕ
deriving instance DecidableEq for LeafRule, TreeShape, Link, Body, Acts, Steps, Thin
def Half.sizes (h : Half) : Half := { h with part := ⟨[], [], [], [], [], none, .shut⟩, data := [], ties := (⟨[], 0, 0, 0⟩, none), frame := [], links := none }
/-- The texts with these public leaves alone. -/
def Papers.only (T : Papers) (read : ℕ → Bool) : Papers :=
  { T with model := T.model.sizes, guard := T.guard.sizes, part.data := T.part.data.filter (read ·.1), data := T.data.filter (read ·.1), index.made := T.index.made.filter (read ·.1) }
def steps (T : Papers) (A : Ahead) : Steps := let mine := bodies (A.checks.filter (!·.shared ((T.programs T.model).cfg true))); let q := trim (Need.all {} mine) A.ops; ⟨q.1, A.works, mine, q.2.ids.toList⟩
variable (log : Bool) (c c' : Commitment)
def Kept.thin (k : Kept) (heads : Link ℕ × Link ℕ) : Thin := let a := steps k.papers k.batch.1; let b := steps k.papers k.batch.2
  ⟨k.papers.only (· ∈ 16777218 :: 16777216 :: a.reads ++ b.reads ++ k.papers.lists.map (·.1)), (a, b), (digestBytes c, digestBytes c'), heads⟩
def brisk (T : Papers) (B : Steps × Steps) (options index index' : Bytes) : Q ℕ (Tests ℕ) := let A := if Iop.isSecond options then B.2 else B.1
  let s := start T.kinds T.index ⟨.ofList A.reads, {}⟩ T.part T.data T.model.rows index (index.drop 32)
  rounds log (maker T.kinds) A.works.toArray (fun i => treeOf ((cardsAt T.cards (Iop.isSecond options)).getD i 0)) (tests T log A.mine) A.acts
    ((s.set guardZ (bytesRep [1] index')).set guardAns (bytesRep [1, T.guard.rows - 1] (index'.drop 32))) 0 0
variable (write : Thin → ByteArray) (read : ByteArray → Option Thin)
/-- The file is given out only if the one-time proofs pass and it reads back as what is held. -/
def hold (o : Option (Kept × Option (Link ℕ × Link ℕ))) : Option ByteArray := o.bind fun q => q.2.bind fun h => let t := q.1.fused.thin c c' h; let a := write t; if read a = some t then some a else none
def unheld (digest a : ByteArray) : Option Thin := (if L (blake false a) = L digest then read a else none).filter (·.ids = (digestBytes c, digestBytes c'))
def onHeld [SlotsRead] (o : Option Thin) (proof : ByteArray) (layout : Option ByteArray) (all : List Client) (evidence : List ByteArray) : List Bool × Option (List (ℕ × ℕ)) :=
  match o.filter (·.papers.lists.isEmpty = layout.isNone) with
  | some t =>
    let S := match layout with | none => { t.papers with spans := 1, room := #[] } | some b => t.papers.under b
    let found := if layout.all (t.papers.Fits ·) then told "batch" <| File.batch (blake true) (Hash.drawn true) S.describe t.heads.1 t.heads.2 (brisk log S t.batch) proof else none
    (clients S true found all, readingsBy S found evidence)
  | none => (all.map fun _ => false, none)
/-- **The thin program**, on a file whose digest the verifier holds. -/
def onThin [SlotsRead] (digest a : ByteArray) := onHeld log (unheld c c' read digest a)

theorem start_only {need : Need} {read : ℕ → Bool} (h : ∀ i, need.ids.contains i → read i) (kinds) (I : Index) (part : KL.Part) (more D : Data) :
    start kinds { I with made := I.made.filter (read ·.1) } ⟨.ofList need.ids.toList, {}⟩ { part with data := part.data.filter (read ·.1) } (more ++ D.filter (read ·.1)) = start kinds I need part (more ++ D) := by
  have e {β : Type} (l : List (ℕ × β)) : (l.filter (read ·.1)).filter (need.ids.contains ·.1) = l.filter (need.ids.contains ·.1) := by
    rw [List.filter_filter]; exact List.filter_congr fun q _ => by cases g : need.ids.contains q.1; rfl; exact h _ g
  funext rows z ans
  simp only [start, show (Std.HashSet.ofList need.ids.toList).contains = need.ids.contains from funext fun _ => by rw [Bool.eq_iff_iff]; simp, Part.book, List.filter_map, Function.comp_def, e, List.map_map]
  rw [List.map_congr_left fun q m => by simp only [Data.rep, List.lookup_append, lookup_filter (h _ (List.mem_filter.1 m).2)]; rfl]
  simp only [Data.rep, List.lookup_append]
theorem brisk_eq {T : Papers} {A} {read : ℕ → Bool} (h : ∀ b, ∀ i ∈ (steps T (pick A b)).reads, read i) (d more n room) :
    brisk log { T.only read with describe := d, data := more ++ (T.only read).data, spans := n, room } (steps T A.1, steps T A.2) = online { T with describe := d, data := more ++ T.data, spans := n, room } true log A := by
  funext o i i'
  have := start_only (fun j m => h (Iop.isSecond o) j (Std.HashSet.mem_toList.2 m)) T.kinds T.index T.part more T.data
  rw [brisk, ← apply_ite (steps T), ← pick]
  simp only [online, steps, Papers.only, Papers.programs, Programs.cfg, Claim.shared, Half.sizes, if_true] at this ⊢
  rw [this]; rfl
/-- **With the digest of a file that hold gave, it answers as on what was opened**, and it takes no other digest or ID. -/
theorem onThin_eq [SlotsRead] {o a} (h : hold c c' write read o = some a) (proof layout all evidence) : onThin log c c' read (blake false a) a proof layout all evidence = onOpened log o proof layout all evidence ∧
    ∀ a' e e', L (blake false a') ≠ L (blake false a) ∨ a' = a ∧ (digestBytes e, digestBytes e') ≠ (digestBytes c, digestBytes c') → onThin log e e' read (blake false a) a' proof layout all evidence = (all.map fun _ => false, none) := by
  simp only [hold, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨k, _⟩, rfl, heads, rfl, r, rfl⟩ := h
  rw [← onOpened_fused]; dsimp only at r ⊢; generalize k.fused = k at r ⊢
  refine ⟨?_, fun _ _ _ => by rintro (e | ⟨rfl, e⟩) <;> simp [onThin, unheld, onHeld, r, e, Option.filter_some, show (k.thin c c' heads).ids = (_, _) from rfl, Ne.symm e, -Prod.mk.injEq]⟩
  simp only [onThin, unheld, r, if_true, Option.filter_some, show (k.thin c c' heads).ids = (_, _) from rfl, decide_true, onHeld, onOpened, show (k.thin c c' heads).papers.lists = k.papers.lists from rfl]
  split_ifs; swap; rfl
  have o := brisk_eq log (T := k.papers) (A := k.batch) (read := (· ∈ 16777218 :: 16777216 :: (steps k.papers k.batch.1).reads ++ (steps k.papers k.batch.2).reads ++ k.papers.lists.map (·.1)))
    fun b i m => decide_eq_true (List.mem_append_left _ (List.mem_append.2 (by cases b; exacts [.inl (.tail _ (.tail _ m)), .inr m])))
  simp only [Option.bind_some, told_eq]
  cases layout with
  | none => exact congrArg (fun q => let x := File.batch (blake true) (Hash.drawn true) k.papers.describe heads.1 heads.2 q proof; (clients k.papers true x all, readingsBy k.papers x evidence)) (o k.papers.describe [] 1 #[])
  | some b =>
    refine congrArg (fun q => let x := if decide (k.papers.Fits b) then File.batch (blake true) (Hash.drawn true) (k.papers.describe ++ L b) heads.1 heads.2 q proof else none; (clients k.papers true x all, readingsBy k.papers x evidence)) ?_
    exact o ..
end KL.Klv
