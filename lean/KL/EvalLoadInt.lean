-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalLoadInt.lean: the numbers of the integer schemes, from a member's tree. Untrusted. -/
import KL.EvalFiles
import KL.TransformerGlue
namespace KL.Eval.Int
open Lean (Json)
open Dsl (Decimal)
abbrev Reads (α : Type) := Store → Json → Except String α
variable {α : Type} (s : Store) (j : Json)
def kind : String := (j.getStr? <|> j.getObjValAs? String "is").toOption.getD ""
def part (name : String) (f : Reads α) : Except String α := j.getObjVal? name >>= fun x => within name (f s x)
/-- The word none, or left out. -/
def maybe (name : String) (f : Reads α) (none' := "none") : Except String (Option α) := let x := j.getObjValD name
  if x.isNull ∨ x == .str none' then pure none else some <$> within name (f s x)
def oneOf (name : String) (words : List (String × α)) : Except String α := (words.lookup (kind (j.getObjValD name))).elim (throw s!"{name}: no such word") pure
def listed (v : Vec α) : List α := (List.range v.size).map v
/-- An integer stands for all entries. -/
def row (n : ℕ) : Reads (List ℤ) := fun s j => (List.replicate n <$> j.getInt?) <|> Load.load s j
def table (n m : ℕ) : Reads (List (List ℤ)) := fun s j => (List.replicate n <$> List.replicate m <$> j.getInt?) <|> (fun x : Mat ℤ => (listed x).map listed) <$> Load.load s j
def tables : Reads (List (List (List ℤ))) := fun s j => (fun x : Cube ℤ => (listed x).map (listed · |>.map listed)) <$> Load.load s j
def decimal : Reads Decimal := fun _ j => do
  let some [m, e] := ((← j.getStr?).splitOn "e").mapM String.toInt? | throw "no decimal"
  if h : m.natAbs % 10 ≠ 0 then pure ⟨m < 0, m.natAbs, e, .inl h⟩ else throw "a decimal's mantissa ends in 0"
def Format.read : Reads Format := fun s j => match kind j with
  | "int" => .int <$> field s j "width" | "uint" => .uint <$> field s j "width" | "bytes" => .bytes <$> field s j "width" | "range" => .range <$> field s j "low" <*> field s j "high" | _ => throw "no format"
def Clamped.read : Reads Clamped := fun s j => .mk <$> field s j "bits" <*> field s j "saturating_bits" <*> oneOf j "flag" ([.none, .signed, .symmetric].map fun x : Flag => (x.word, x))
def RMSNorm.read : Reads RMSNorm := fun s j => .mk <$> field s j "eps" <*> field s j "target_norm" <*> field s j "shift" <*> part s j "out" Clamped.read <*>
  oneOf j "code" ([.code10x2, .code9x3, .code11x2, .code11x3].map fun x : ByteCode => (x.word, x)) <*> maybe s j "residual_gain" Load.load
def CodedLinear.read : Reads CodedLinear := fun s j => .mk <$> part s j "weights" Format.read <*> field s j "max_sum" <*> oneOf j "nonlinearity_bound" [("none", false), ("standard", true)]
def readLinear : Reads Format := (part · · "weights" Format.read)
def BitCurve.read : Reads BitCurve := fun s j => .mk <$> field s j "shift" <*> field s j "offset" <*>
  maybe s j "cells" (fun _ c => .mk <$> table 0 0 s c <*> field s j "pins" <*> field s j "lengths" <*> part s j "rule" (table 0 0)) <*> part s j "gates" tables <*> part s j "forms" tables
def ExpTable.read : Reads ExpTable := fun s j => match kind j with | "exp16" => .exp16 <$> field s j "shift" | "exp18" => .exp18 <$> field s j "shift" | _ => .bitCurve <$> BitCurve.read s j
def SigmoidTable.read : Reads SigmoidTable := fun s j => match kind j with | "sigmoid10" => .sigmoid10 <$> field s j "shift" | "sigmoid11" => .sigmoid11 <$> field s j "shift" | _ => .bitCurve <$> BitCurve.read s j <*> field s j "out_bits"
def RoPE.read : Reads RoPE := fun s j => .mk <$> (if kind (j.getObjValD "table") = "nearest" then .nearest <$> part s j "theta" decimal <*> field s j "amplitude" else
  .recurrence <$> part s j "rotation" (fun s x => (·.map fun z => (z.getD 0 0, z.getD 1 0)) <$> Int.table 64 2 s x) <*> (.inl <$> field s j "amplitude" <|> .inr <$> field s j "amplitude")) <*> maybe s j "period" Load.load
def LogPosition.read : Reads LogPosition := fun s j => .mk <$> field s j "floor" <*> field s j "offset"
def PiecewiseCurve.read : Reads PiecewiseCurve := fun s j => match j with
  | .arr #[a, b, c, d, e] => .mk <$> Load.load s a <*> Load.load s b <*> Load.load s c <*> Load.load s d <*> Load.load s e | _ => throw "no row of a curve"
def Activation.read : Reads Activation := fun s j => do
  let steps := (← part s j "steps" (table 0 0)).map fun z => ((z.getD 0 0).toNat, (z.getD 1 0).toNat)
  if kind j = "piecewise" then .piecewise steps <$> part s j "curves" fun s x => do (← x.getArr?).toList.mapM (PiecewiseCurve.read s) else .piecewiseBits steps <$> part s j "coefs" tables
def Embedding.read : Reads Embedding := fun s j => .mk <$> part s j "weights" Format.read <*> part s j "norm" RMSNorm.read
def Head.read : Reads Head := fun s j => .mk <$> part s j "proj" (fun s x => if kind x = "Linear" then .inr <$> readLinear s x else .inl <$> CodedLinear.read s x) <*> maybe s j "max_logit" Load.load <*>
  field s j "scale" <*> field s j "shift" <*> field s j "mask_bits"
def Softmax.read : Reads Softmax := fun s j => if kind j ≠ "blockwise" then (⟨·, none⟩) <$> ExpTable.read s j else
  .mk <$> part s j "curve" ExpTable.read <*> some <$> (.mk <$> field s j "chunk" <*> field s j "block" <*> field s j "rescale_factors" <*> field s j "rescale_bits" <*> field s j "guard_bits")
def SpectralBound.read (n : ℕ) : Reads SpectralBound := fun s j => match kind j with | "none" => pure .none | "implied" => pure .implied | _ => .given <$> row n s j
def Attention.read : Reads Attention := fun s j => do
  let H ← field s j "heads"; let K ← field s j "kv_heads"
  .mk H K <$> part s j "qkv" CodedLinear.read <*> part s j "first_kv" Format.read <*> maybe s j "pos" RoPE.read <*> maybe s j "temperature" LogPosition.read <*> maybe s j "mask" (field · · "length") "causal" <*>
    part s j "q_scale" (table H 64) <*> part s j "k_scale" (table K 64) <*> field s j "q_shift" <*> field s j "k_shift" <*> field s j "v_shift" <*> part s j "q_spectral_bound" (SpectralBound.read H) <*> part s j "k_spectral_bound" (SpectralBound.read K) <*>
    field s j "score_scale" <*> part s j "v" Clamped.read <*> part s j "softmax" Softmax.read <*> part s j "pv_scale" (row H) <*> field s j "pv_shift" <*> field s j "min_reciprocal" <*> part s j "out" readLinear <*>
    field s j "out_scale" <*> part s j "norm" RMSNorm.read
def MLP.read : Reads MLP := fun s j => do
  let n ← field s j "hidden"
  .mk n <$> part s j "gate_up" CodedLinear.read <*> part s j "gate_scale" (row (n / 128)) <*> part s j "act" Activation.read <*> field s j "shift" <*> part s j "down" readLinear <*> part s j "down_scale" (row (n / 128))
def FeedForward.read : Reads FeedForward := fun s j => let close := Residual.mk <$> field s j "residual_scale" <*> part s j "norm" RMSNorm.read
  if kind j = "MLP" then (.mk · none) <$> MLP.read s j <*> close else
  .mk <$> part s j "shared" MLP.read <*> some <$> (.mk <$> field s j "experts" <*> part s j "router" readLinear <*> part s j "gate" SigmoidTable.read <*> part s j "expert" MLP.read) <*> close
def UsedTokens.read : Reads UsedTokens := fun _ j => pure (match j.getNat? with | .ok n => .first n | _ => if kind j = "all" then .all else .marked)
def Ends.read : Reads Ends := fun s j => .mk <$> oneOf j "range_check" [("keygen", true), ("commit_proof", false)] <*> field s j "vocab" <*> UsedTokens.read s (j.getObjValD "used_tokens") <*> field s j "d_model" <*> field s j "context" <*>
  part s j "embedding" Embedding.read <*> part s j "head" Head.read
/-- A tensor under "W". -/
def weights [Load α] (name : String) : Except String α := part s j "W" (field · · name)
end KL.Eval.Int
