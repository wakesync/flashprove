-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalRunGeneral.lean: int_general reads no later position; its networks from files. -/
import KL.EvalGeneral
import KL.EvalShow
namespace KL.Eval.General
open Finset
theorem largest_upTo {f g : ℕ → ℤ} {n} (h : ∀ i ≤ n, f i = g i) : largest f n = largest g n := by
  induction n with | zero => exact h 0 le_rfl | succ n ih => rw [largest, largest, ih fun i l => h i (by omega), h _ le_rfl]
theorem mix_upTo {σ shift first t} {s s' v v'} (z : first ≤ t) (a : ∀ j ≤ t, s j = s' j) (b : ∀ j ≤ t, v j = v' j) : mix σ shift first t s v = mix σ shift first t s' v' := by
  have e : largest (fun j => s (first + j)) (t - first) = largest (fun j => s' (first + j)) (t - first) := largest_upTo fun i l => a _ (by omega)
  have l (j) (m : j ∈ range (t - first + 1)) : first + j ≤ t := by have := mem_range.1 m; omega
  simp +contextual only [mix, weightedMean, vec_get, total, dot, e, a _ (l ..), b _ (l ..)]
theorem Attention.causal (A : Attention) (E) : Causal (A.apply E) := fun x y t h => by
  unfold apply; extract_lets d f sums _ _ _ table angle q k v f' sums' _ _ _ table' angle' q' k' v'
  have e : angle = angle' := by funext t y k; simp only [angle, angle', table, table']; cases A.pos <;> rfl
  have all (i) (l : i ≤ t) : q i = q' i ∧ k i = k' i ∧ v i = v' i := by clear_value angle angle'; simp +zetaDelta only [rows_get, h i l, e, and_self]
  clear_value q k v q' k' v'
  simp only [rows_get, h t le_rfl, (all t le_rfl).1]
  rw [funext fun n => mix_upTo (by cases A.mask <;> simp) (fun j l => by rw [(all j l).2.1]) fun j l => by rw [(all j l).2.2]]
theorem causal : scheme.Causal where
  embed E x y t h := by simp only [scheme, rows_get, h t le_rfl]
  norm E b x y t h := h t le_rfl
  block E b x y t h := by
    cases b <;> simp only [scheme, vec_get, rows_get, h t le_rfl]
    rw [Attention.causal _ E x y t h]
  finalNorm E d x y t h := by simp only [scheme, vec_get, h t le_rfl]

/-! ## The tree of a member (untrusted) -/
open Lean (Json)
variable {α : Type} (s : Store) (j : Json)
def Loaded.kind : String := (j.getStr? <|> j.getObjValAs? String "is").toOption.getD ""
def Loaded.part (name : String) (f : Store → Json → Except String α) : Except String α := j.getObjVal? name >>= fun x => within name (f s x)
def Loaded.maybe (name : String) (f : Store → Json → Except String α) (none' := "none") : Except String (Option α) := let x := j.getObjValD name
  if x.isNull ∨ x == .str none' then pure none else some <$> within name (f s x)
/-- What nothing reads has stayed private. -/
def Loaded.number (name : String) : Except String ℤ := if j.getObjValD name == .str "private" then pure 0 else field s j name
/-- Arrays of numbers are laid out. An integer stands for all entries. -/
def Loaded.one (name : String) (n : ℕ) : Except String (Vec ℤ) := ((fun x : ℤ => vec n fun _ => x) <$> number s j name) <|> (fun x : Vec ℤ => vec x.size x) <$> field s j name
def Loaded.two (name : String) (n m : ℕ) : Except String (Mat ℤ) := ((fun x : ℤ => mat n m fun _ _ => x) <$> number s j name) <|> (fun x : Mat ℤ => vec x.size fun i => let r := x i; vec r.size r) <$> field s j name
def Loaded.three (name : String) (n m k : ℕ) : Except String (Cube ℤ) := ((fun x : ℤ => cube n m k fun _ _ _ => x) <$> number s j name) <|>
  (fun x : Cube ℤ => vec x.size fun i => let y := x i; vec y.size fun l => let r := y l; vec r.size r) <$> field s j name
/-- Weights. What isn't due may be left out. -/
def Loaded.weights [Load α] (name : String) (due := true) : Except String α := part s j "W" (field · · name) <|> if due then throw s!"W.{name}: missing, or of other axes" else pure Load.blank
def Loaded.byHead (x : Vec α) : Mat α := ⟨x.size / 128, fun h => ⟨128, fun e => x (128 * h + e)⟩⟩
open Loaded
def RMSNorm.read : Except String RMSNorm := .mk <$> field s j "eps" <*> field s j "min_rms" <*> maybe s j "residual_gain" Load.load
def HeadScale.read (n : ℕ) (s : Store) (j : Json) : Except String HeadScale := if kind j = "Scale" then .Scale <$> field s j "by" else
  .HeadNorm <$> field s j "eps" <*> field s j "target" <*> two s j "weight" n 128 <*> two s j "norm_groups" n n
def OutScale.read (stats : String) : Except String OutScale := part s j "out_norm" fun _ x => if kind x = "Scale" then .Scale <$> field s x "by" else
  .OutNorm <$> field s x "eps" <*> field s x "target" <*> weights s j stats <*> maybe s x "parallel" Load.load
def RoPE.read : Except String RoPE := .mk <$> three s j "rotation" 2 64 2 <*> two s j "amplitude" 2 64
def Attention.read : Except String Attention := do
  let n ← field s j "heads"; let lines {α} [Load α] (name : String) : Except String (Mat α) := Loaded.byHead <$> weights s j name
  .mk n <$> lines "q" <*> lines "k" <*> lines "v" <*> lines "first_k" <*> lines "first_v" <*> part s j "q_norm" (HeadScale.read n) <*> part s j "k_norm" (HeadScale.read n) <*>
    maybe s j "pos" RoPE.read <*> two s j "q_scale" n 64 <*> two s j "k_scale" n 64 <*> two s j "pair_mixing" n 2 <*> maybe s j "mask" (fun s x => field s x "length" <|> field s x "size") "causal" <*>
    Loaded.one s j "pv_scale" n <*> field s j "pv_shift" <*> field s j "min_reciprocal" <*> weights s j "o" <*> OutScale.read s j "second_o" <*> part s j "norm" RMSNorm.read
def TiledMLP.read : Except String TiledMLP := do
  let t ← field s j "dense_tiles"; let n ← field s j "experts"; let g ← field s j "expert_tiles"; let k ← field s j "top_k"; let due := decide (k ≠ 0)
  let router ← part s j "router" fun _ x => Router.mk <$> (weights s x "router" <|> weights s j "router" due) <*> Loaded.one s x "logit_bias" n <*> number s x "logit_offset" <*> number s x "sigmoid_rank_weight" <*>
    Loaded.one s x "selection_bias" n <*> two s x "routing_coefs" 7 8
  .mk t n g k <$> weights s j "gate" <*> weights s j "up" <*> weights s j "down" <*> weights s j "routed_gate" due <*> weights s j "routed_up" due <*> weights s j "routed_down" due <*>
    Loaded.one s j "gate_scale" t <*> Loaded.one s j "expert_gate_scale" g <*> part s j "act" (three · · "coefs" t 3 43) <*> part s j "expert_act" (three · · "coefs" g 3 43) <*> Loaded.one s j "tile_scale" t <*>
    Loaded.one s j "expert_tile_scale" g <*> OutScale.read s j "second_down" <*> pure router <*> field s j "residual_scale" <*> part s j "norm" RMSNorm.read
def Ends.read : Except String Ends := .mk <$> field s j "vocab" <*> field s j "d_model" <*> field s j "context" <*> field s j "bias_block" <*> 
  ((fun x : Vec ℤ => vec x.size (x · ≠ 0)) <$> field s j "unused") <*> part s j "embedding" (weights · · "lines") <*> part s j "head" (weights · · "lines") <*>
  part s j "embedding" (part · · "norm" RMSNorm.read) <*> part s j "head" (field · · "scale")
instance : Load scheme.Ends := ⟨Ends.read, ⟨0, 0, 0, 0, Load.blank, 0, 0, ⟨0, 0, none⟩, 0⟩, none⟩
instance : Load scheme.Block := ⟨fun s j => match kind j with | "Attention" => .attention <$> Attention.read s j | "TiledMLP" => .tiledMLP <$> TiledMLP.read s j | x => throw s!"no such block: {x}",
  .attention ⟨0, 0, 0, 0, 0, 0, .Scale 0, .Scale 0, none, 0, 0, 0, none, 0, 0, 0, 0, .Scale 0, ⟨0, 0, none⟩⟩, none⟩

/-! ## Tables and scalar rules by name. Numbers that stand in a block's rule are reached through a small block. -/
def bare (d : ℕ) (block := 1) : Ends := { (Load.blank : scheme.Ends) with d_model := d, vocab := d, bias_block := block }
def still (N : RMSNorm) : Attention := ⟨1, 0, 0, 0, 0, 0, .Scale 0, .Scale 0, none, 0, 0, 0, none, vec 1 fun _ => exp 0, 0, 0, mat 128 128 fun c i => if c = i then 1 else 0, .Scale 1, N⟩
def whole (f : Vec ℤ → List ℤ) (x : List ℚ) : List ℚ := let a := x.toArray; (f (vec a.size (a.getD · 0 |>.num))).map (↑)
def functions : Functions := let all (x : Vec ℤ) := (List.range x.size).map x; let past (x : Vec ℤ) (k : ℕ) := vec (x.size - k) (x <| k + ·)
  let norm (x : Vec ℤ) : RMSNorm := ⟨x 0, x 1, x 2⟩; let row (X : Row) := X.carry :: X.capped.toNat :: all (vec X.code.size X.value); let coefs (x : Vec ℤ) := mat 3 43 fun j k => x (43 * j + k)
  let F : List (String × (Vec ℤ → List ℤ)) := [("exp", fun x => [exp (x 0)]), ("sigmoid", fun x => [sigmoid (x 0)]), ("factor", fun x => [normFactor (x 0) (x 1) (x 2)]),
   ("two_bytes", fun x => all ((bare x.size 0).bytes twoByteCode x)), ("three_bytes", fun x => all ((bare x.size 0).bytes threeByteCode x)),
   ("head", fun x => all ({ bare 512 0 with head := mat 512 512 fun v c => if v = c then x 1 else 0, logit_scale := x 0, unused := vec 512 (· % 2 = 1) }.logits ⟨0, 0, past x 2, 0, false⟩)),
   ("act", fun x => [piecewiseBits fixedSteps (coefs x) (x 129)]),
   ("neuron", fun x => [neurons 1 (past x 129) (vec 1 fun _ => coefs x) (vec 1 fun _ => past x 130) (vec 1 fun _ => past x 131) (vec 1 fun _ => 1) 0]),
   ("angle", fun x => let t := (x 3).toNat; let y := angles (t + 1) (x 0, x 1) (x 2) t; [y.1, y.2]),
   ("rotated", fun x => all (rotated 1 (.Scale (x 0)) (mat 1 64 fun _ _ => x 1) (fun _ _ => (x 2, x 3)) (vec 1 fun _ => past x 4) 0)),
   ("values", fun x => all (({ still ⟨0, 0, none⟩ with first_v := vec 1 fun _ => x }.apply (bare 128) (vec 1 fun _ => ⟨0, 0, 0, 0, false⟩) 0).residual)),
   ("first", fun x => row (scheme.embed { bare (x.size - 3) with embedding := vec 1 fun _ => past x 3, embedding_norm := norm x } (vec 1 fun _ => 0) 0)),
   ("inner", fun x => row ({ still (norm x) with heads := 0 }.apply (bare (x.size - 4)) (vec 1 fun _ => ⟨0, 0, past x 4, x 3, false⟩) 0)),
   ("outer", fun x => row (TiledMLP.apply ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, .Scale 0, ⟨0, 0, 0, 0, 0, 0⟩, 1, norm x⟩ (bare (x.size - 3)) ⟨past x 3, 0, 0, 0, false⟩)),
   ("shares", fun x => let n := (x.size - 58) / 2; let y := Router.shares ⟨0, 0, x 56, x 57, past x 58, mat 7 8 fun k r => x (8 * k + r)⟩ n (past x (58 + n)); (List.range 8).flatMap fun r => [(y r).1, (y r).2])]
  F.map fun (name, f) => ("general_" ++ name, whole f)
end KL.Eval.General
