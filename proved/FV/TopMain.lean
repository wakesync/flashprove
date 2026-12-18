-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The helpers that bin/main.rs takes from the crate. check.sh tests that each name that it takes occurs in Top*.lean or Given.lean.
   Nothing is claimed of three things that main prints: a batch's name, the second digest of a head, and what the sections hold that a program "binds". -/
import FV.Given
import FV.Lower.Digits
import FV.Proof.Hash
import FV.Proof.Par
import FV.Proof.Sections
import FV.Proof.TreeKit
namespace FV
open Aeneas.Std (U8 U32 Usize Slice Array Result)
open Aeneas.Std.alloc.vec (Vec)
open KL.Hash (blake)
open scoped Aeneas.Std

/-! The results that the other statements leave to inference are plain bytes and words. -/
example : Slice U8 → fv.files.Committed → Result (Vec U8) := fv.once.check
example : Slice U8 → U8 → Array U8 32#usize → Vec U8 → Result (Vec U8) := fv.once_proof.first
example : Slice U8 → Slice U8 → Slice U8 → fv.files.Batch → Result (Array U8 32#usize) := fv.batch.check
example : Slice U8 → Vec U32 → Result (Option (Vec U32 × Vec U32)) := fv.judge.asked

/-- As file, for slices and arrays. -/
def raw (l : List U8) : List UInt8 := l.map fun x => ⟨x.bv⟩

/-- The digest by which main holds plan, programs and heads to their names is the one that Exe/Lower.lean writes. -/
theorem plain_eq {x : Slice U8} {d : Array U8 32#usize} (h : fv.hash.plain x = .ok d) : (raw d.val).toByteArray = blake false (raw x.val).toByteArray :=
  TreeKit.arr_eq (Hash.plain_spec x d h)

/-- The digest of specs and frames, and an id that is taken from a proof. -/
theorem tagged_eq {x : Slice U8} {use : U8} {d : Array U8 32#usize} (h : fv.hash.tagged x use = .ok d) :
    (raw d.val).toByteArray = blake true (FlashProve.Compiler.tagged use.val (raw x.val)).toByteArray :=
  TreeKit.arr_eq (Hash.tagged_spec x use d h)

theorem take_eq {n start : Usize} {x : Slice U8} {r : Array U8 n} (h : fv.byte_io.take n x start = .ok r) :
    r.val = (x.val.drop start.val).take n.val := (ByteIo.take_spec n x start r h).2

/-- On a file that Low.pack has made. Lower/Once.lean and Lower/Batch.lean end with it. -/
theorem section_eq {parts} {x r : Slice U8} {k : Usize} (packed : Low.pack parts = .ok (raw x.val).toByteArray) (h : fv.sections.section x k = .ok r) :
    parts[k.val]? = some (raw r.val).toByteArray :=
  (Machine.section_spec packed (Quick.Run.L_toByteArray _).symm k r h).elim fun _ e => e.1.trans (congrArg some (TreeKit.arr_eq e.2).symm)

/-- The result has f(0), .., f(n - 1). -/
theorem map_eq {T C : Type} {f : C} {I : Aeneas.Std.core.ops.function.Fn C Usize T} {n : Usize} {r : Vec T} (h : fv.par.map I n f = .ok r) :
    List.Forall₂ (fun i y => ∃ j : Usize, j.val = i ∧ I.call f j = .ok y) (List.range n.val) r.val :=
  Par.map_spec _ (fun i _ _ e => ⟨i, rfl, e⟩) r h
end FV
