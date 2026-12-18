-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalRunHybrid.lean: int_hybrid reads no later position; its networks from files. -/
import KL.EvalHybrid
import KL.EvalShow
namespace KL.Eval.Hybrid
open Finset
theorem largest_same {f g : ℕ → ℤ} {n m} (e : n = m) (h : ∀ i, i ≤ m → f i = g i) : largest f n = largest g m := by
  subst e; induction n with | zero => exact h 0 le_rfl | succ n ih => rw [largest, largest, ih fun i l => h i (by omega), h _ le_rfl]
theorem dot_same {x y v w : ℕ → ℤ} {n m} (e : n = m) (h : ∀ i, i < m → x i = y i) (k : ∀ i, i < m → v i = w i) : dot n x v = dot m y w :=
  e ▸ sum_congr rfl fun i l => by rw [h i (e ▸ mem_range.1 l), k i (e ▸ mem_range.1 l)]
theorem total_same {x y : ℕ → ℤ} {n m} (e : n = m) (h : ∀ i, i < m → x i = y i) : total n x = total m y := e ▸ sum_congr rfl fun i l => h i (e ▸ mem_range.1 l)
attribute [local congr] largest_same dot_same total_same
variable {width : ℕ}
theorem Blockwise.causal (B : Blockwise) {s s' : Vec ℤ} {t} (h : ∀ i ≤ t, s i = s' i) (j) (l : j < t + 1) : B.weights s t j = B.weights s' t j := by
  have := Nat.div_add_mod t B.chunk; have := Nat.mul_div_le j B.block
  simp (disch := omega) only [weights, vec_get, h]
theorem Attention.causal (A : Attention) : Causal (A.update width) := fun x y t h => by
  unfold update attend; cases A.softmax with
  | none => simp (disch := omega) only [vec_get, rows_get, h]
  | some B =>
    simp (disch := omega) only [vec_get, rows_get, h]
    refine congrArg _ (funext fun d => dot_same rfl (fun c _ => ?_) fun _ _ => rfl)
    rw [total_same rfl (B.causal _), dot_same rfl (B.causal _) fun _ _ => rfl] <;> intro i l <;> simp only [vec_get, h i l]
theorem Conv.causal (C : Conv) (n) : Causal (C.apply n width) := fun x y t h =>
  congrArg (vec n) (funext fun c => congrArg (· + _) (sum_congr rfl fun a m => by simp only [vec_get, rows_get]; rw [h _ (by have := mem_range.1 m; omega)]))
theorem Mamba2.gated_causal (M : Mamba2) : Causal (M.gatedScan width) := fun x y t h => by
  have a := (M.x.causal (width := width) (64 * M.heads)).upTo h; have b := (M.bc.causal (width := width) (256 * M.groups)).upTo h
  unfold gatedScan; extract_lets members _ _ _ _ _ _ _ memory e _ _ _ _ _ _ _ memory'
  have m (g i) (l : i ≤ t + 1) : memory g i = memory' g i := scan_congr fun j k => by simp +zetaDelta (disch := omega) only [rows_get, mat_get, h, b]
  clear_value memory memory'
  simp +zetaDelta (disch := omega) only [vec_get, rows_get, mat_get, cube_get, h, a, b, m]
theorem Mamba2.causal (M : Mamba2) : Causal (M.update width) := fun x y t h => by
  have := M.gated_causal (width := width) (rows x.size fun t => (x t).bytes width) (rows y.size fun t => (y t).bytes width) t fun i l => by simp only [rows_get, h i l]
  simp only [update, rows_get, this]
theorem causal : scheme.Causal where
  embed E x y t h := by simp only [scheme, Ends.embed, rows_get, h t le_rfl]
  norm _ _ _ _ t h := h t le_rfl
  finalNorm _ _ _ _ t h := congrArg (·, false) (h t le_rfl)
  block E b x y t h := by
    obtain ⟨M | A | E, _, _⟩ := b <;> simp only [scheme, Block.apply, rows_get, h t le_rfl]
    exacts [by rw [M.causal x y t h], by rw [A.causal x y t h]]

/-! ## From files (untrusted) -/
open Lean (Json)
section
variable (s : Store) (j : Json)
def sub (names : List String) : Except String Json := names.foldlM (·.getObjVal? ·) j
def at' {α} [Load α] (names : List String) : Except String α := do within (".".intercalate names) (Load.load s (← sub j names))
def oneOf (name yes no : String) : Except String Bool := do let x : String ← field s j name; if x = yes ∨ x = no then pure (x = yes) else throw s!"{name}: {x}"
def filedConv (key : String) : Except String Conv := do pure ⟨← at' s j ["W", key], ← at' s j ["W", key ++ "_taps"], ← at' s j ["W", key ++ "_bias"]⟩
def filedKind : Except String Kind := do
  let W {α} [Load α] (name : String) : Except String α := at' s j ["W", name]
  match ← j.getObjValAs? String "is" with
  | "Mamba2" =>
    let high ← oneOf s j "precision" "high" "low"
    pure (.mamba2 ⟨← field s j "heads", ← field s j "groups", high, ← oneOf s j "scan" "extended" "standard", ← field s j "norm_eps", ← field s j "dt_scale", ← field s j "gate_scale", ← field s j "state_floor",
      ← W "step_bias", ← W "rate", ← W "skip", ← filedConv s j "x", ← filedConv s j "bc", ← W "step", ← W "z", ← W (if high then "wide_out" else "out")⟩)
  | "Attention" =>
    let x ← j.getObjVal? "softmax"
    let blockwise ← if x == .str "exp" then pure none else do pure (some ⟨← field s x "chunk", ← field s x "block", ← field s x "rescale_bits", ← field s x "guard_bits"⟩)
    pure (.attention ⟨← field s j "heads", ← field s j "kv_heads", blockwise, ← W "q", ← W "k", ← W "v", ← W "o"⟩)
  | "MoE" =>
    let bytes : ℕ ← at' s j ["expert", "up", "bytes"]
    pure (.moe ⟨← field s j "experts", ← field s j "top_k", ← field s j "latent", ← at' s j ["expert", "hidden"], ← at' s j ["shared", "hidden"], bytes = 3, ← field s j "router_scale", ← field s j "gain",
      ← at' s j ["shared", "out_scale"], ← W "bonus", ← W "router", ← W "latent", ← W "routed_out", ← at' s j ["expert", "W", "grade"], ← at' s j ["shared", "W", "up"], ← at' s j ["shared", "W", "down"],
      ← at' s j ["expert", "W", "up"], ← at' s j ["expert", "W", "down"]⟩)
  | other => throw s!"int_hybrid has no block {other}"
end
instance : Load scheme.Block := ⟨fun s j => do pure ⟨← filedKind s j, ← field s j "residual_scale", ← at' s j ["norm", "eps"]⟩, ⟨.attention ⟨0, 0, none, 0, 0, 0, 0⟩, 0, 0⟩, none⟩
instance : Load scheme.Ends := ⟨fun s j => do pure ⟨← field s j "vocab", ← field s j "context", ← field s j "d_model", ← at' s j ["embedding", "norm", "eps"], ← at' s j ["head", "scale"],
  ← at' s j ["embedding", "W", "lines"], ← at' s j ["head", "W", "lines"], ← field s j "unused"⟩, ⟨0, 0, 0, 0, 0, 0, 0, Load.blank⟩, none⟩
/-- The norms run behind blocks that add nothing, and the factors of blockwise on two keys. -/
def functions : Functions := List.map (fun (name, f) => ("hybrid." ++ name, fun x => (f (let a := x.toArray; vec a.size fun i => (a.getD i 0).num)).map (↑))) [
  ("sigmoid", fun x : Vec ℤ => [sigmoid.value (x 0)]), ("log_step", fun x => [logSoftplus.value (x 0)]), ("exp", fun x => [exp (x 0)]), ("bc", fun x => [siluBC.value (x 0)]),
  ("x", fun x => [(siluX false).value (x 0)]), ("finer_x", fun x => [(siluX true).value (x 0)]), ("z", fun x => [(siluZ false).value (x 0)]), ("finer_z", fun x => [(siluZ true).value (x 0)]),
  ("DECAY", fun x => [false, true].map (exp2Decay.valueInScan · (x 0))), ("WEIGHT", fun x => [false, true].map (exp2Weight.valueInScan · (x 0))), ("GAIN", fun x => [exp2Gain.value (x 0)]),
  ("clamp", fun x => [requantize (x 0).toNat (x 1).toNat (x 2)]), ("relu2", fun x => [relu2 (x 0).toNat (x 1).toNat (x 2)]),
  ("shorter", fun x => let i := downscaleIndex (x 0); [downscale i, downscaleLog i]),
  ("stream", fun x => (List.range 3).map (Row.bytes ⟨x, 0, 0, false⟩ 1)), ("up", fun x => (List.range 2).map (bytesOf (latentCode false) 1 x)), ("finer_up", fun x => (List.range 3).map (bytesOf (latentCode true) 1 x)),
  ("blockwise", fun x => (List.range 2).map (Blockwise.weights ⟨1, 1, 0, 0⟩ x 1)),
  ("norm", fun x => let d := x.size - 3; let none : Conv := ⟨0, 0, 0⟩
    let kind : Kind := if x 0 < 2 then .mamba2 ⟨0, 0, x 0 = 1, false, 0, 0, 0, 0, 0, 0, 0, none, none, 0, 0, 0⟩ else if x 0 = 2 then .attention ⟨0, 0, .none, 0, 0, 0, 0⟩ else .moe ⟨0, 0, 0, 0, 0, false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let r := Block.apply ⟨kind, x 2, vec 8 fun _ => x 1⟩ d (vec 1 fun _ => ⟨0, vec d (x <| · + 3), 1, false⟩) 0
    r.1.carry :: r.2.toNat :: (List.range d).map r.1.value),
  ("walk", fun x => let n := x.size / 3; let s := scan (n + 1) (⟨-2 ^ 29, 0, 0, 0, 0⟩ : ScanState) fun t old => old.next (x 0 = 1) (x 1) (x (3 * t + 2)) (x (3 * t + 3)) (x (3 * t + 4))
    (List.range n).flatMap fun t => let y := s (t + 1); [y.3, y.4, y.5, exp2Gain.value (y.1 / 16 + x (3 * t + 4))])]
def main : List String → IO UInt32 | ["apply"] => functions.main | x => showMain scheme x
end KL.Eval.Hybrid
