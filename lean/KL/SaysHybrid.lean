-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysHybrid.lean: the format integers on layers with state spaces, and Super as the meaning of a program. -/
import KL.SaysTen
namespace KL.Says.Hybrid
open Finset
open Spec (Tensors)
open KL.Super hiding Site
open StatementLanguage hiding Model Layer
open KL.Ends (Model)
open Nemotron (Layer near line)
/-- A block's weights by key, and whether it counts finer. Head h of group g is number h + g x heads / groups. -/
structure Numbers extends Ends where
  weights : Site → Layer
  finer : Site → Bool
  (firstEps groupEps : ℤ)
structure Stream where
  cut : Cut
  eps : ℤ
  V : ℕ → ℤ
def normed (s : Stream) : Row := s.cut.row streamBox s.eps s.V
section
variable (width : ℕ) (finer : Bool) (w : Layer)
def read (r : Row) (key : String) (l : List ℕ) : ℤ := coded 3 width (r.feature streamCode) (w key) l
def attention (A : Attention) (r : ℕ → Row) (t d : ℕ) : ℤ :=
  let score g h j := ∑ c ∈ range A.size, clamp 9 11 (read width w (r t) "q" [h, g, c]) * clamp 18 12 (line width (r j).x (w "k") [g, c])
  let weight g h j := Attention.falling ((range (t + 1)).sup' nonempty_range_add_one (score g h) - score g h j)
  let out g h c := near ((2 ^ 41 / ∑ j ∈ range (t + 1), weight g h j) * ∑ j ∈ range (t + 1), weight g h j * clamp 18 14 (line width (r j).x (w "v") [g, c])) 41
  ∑ h ∈ range (A.heads / A.keyHeads), ∑ g ∈ range A.keyHeads, line A.size (out g h) (w "o") [d, h, g]
def dense (n : Neurons) (r : Row) (d : ℕ) : ℤ := w "shared_down_scale" [d] * line n.count (fun s => rectify 13 6 (read width w r "shared_up" [s])) (w "shared_down") [d]
open Experts in
/-- The latent row is cut to a code. Its step returns squared, in the shares. -/
def experts (E : StatementLanguage.Experts) (r : Row) (d : ℕ) : ℤ :=
  let n := E.router.experts; let narrow := E.latent.getD 0; let latent := Cut.row { latentCut with width := narrow } latentBox 0 fun l => line width r.x (w "latent") [l]
  let score e := sigmoid.value (w "router_scale" [e] * line width r.x (w "router") [e]); let rank (e : ℕ) := n * (score e + 256 * w "bonus" [e]) - e
  let chosen := (range n).filter fun e => ((range n).filter fun e' => rank e < rank e').card < E.router.top
  let share e := near (score e * w "expert_scale" [e] * (2 ^ 24 * (latent.step * latent.step) / ∑ e' ∈ chosen, score e')) 43
  let neuron e k := rectify 12 5 (coded (bytes finer) narrow (latent.feature (latentCode finer)) (w (upKey finer)) [e, k])
  let down strand l := ∑ e ∈ chosen, share e * line E.expert.count (fun k => neuron e k * w "grade" [e, k]) (w "down") [e, strand, l]
  line narrow (fun l => clamp 25 22 (∑ strand ∈ range 5, braid (l / (narrow / 4)) strand * down strand (l % (narrow / 4)))) (w "routed_out") [d]
/-- Steps and decays are carried as logarithms (KL/SuperMambaF, the walk). -/
def stateSpace (M : StateSpace) (eps : ℤ) (r : ℕ → Row) (t d : ℕ) : ℤ :=
  let conv key l t := ∑ a ∈ range M.taps, w (key ++ "_taps") (l ++ [a]) * (if M.taps - 1 ≤ t + a then read width w (r (t + a - (M.taps - 1))) key l else 0) + 2 ^ 12 * w (key ++ "_bias") l
  let x t g h c := (xSilu finer).value (conv "x" [g, h, c] t); let long t g s k := bcSilu.value (conv "bc" [g, s, k] t)
  let choice t g s := Shorter.choice ((if s = 0 then 16 else 1) * ∑ k ∈ range M.state, long t g s k * long t g s k); let bc t g s k := near (long t g s k * Shorter.factor (choice t g s)) 15
  let log g h t := logStep.value (w "step_scale" [g, h] * read width w (r t) "step" [g, h] + w "step_bias" [g, h])
  let token g h t : Super.Token := ⟨log g h t + (Shorter.exponent (choice t g 0) + 2 ^ 22 * 44), decaying.value (log g h t + 16 * w "rate" [g, h]), Shorter.exponent (choice t g 1) - 2 ^ 22 * 22⟩
  let words g h := walk (w "floor" [g, h]) (token g h); let gain g h := gaining.value ((words g h t).depth / 16 + (token g h t).lift)
  let scanned g h c := ∑ j ∈ range (t + 1), (words g h t).reads (words g h j) * ((∑ k ∈ range M.state, bc t g 1 k * bc j g 0 k) * x j g h c)
  let gated g h c := near (scanned g h c + 2 ^ 41 * w "skip" [g, h] / gain g h * x t g h c) 30 * (zSilu finer).value (w "z_scale" [g, h, c] * read width w (r t) "z" [g, h, c])
  let length g h := near (root 6 (∑ c ∈ range M.size, gated g h c * gated g h c) * gain g h) 35; let members := M.heads / M.groups
  let unit g h := Gate.unit finer / root 0 (∑ h ∈ range members, length g h * length g h + eps) * gain g h
  ∑ g ∈ range M.groups, ∑ h ∈ range members, line M.size (fun c => near (gated g h c * if finer then unit g h / 2 ^ 45 else unit g h / 2 ^ 47 + 1) (Gate.cut finer)) (w (Mamba.last finer)) [d, g, h]
end
/-- The units of a block's sum, and the key of its words. -/
def closing (b : Block) (finer : Bool) : Cut × String := match b.parts.map Part.operation with
  | .stateSpace _ :: _ => (if finer then afterWide else afterNarrow, Mamba.last finer) | .attention _ :: _ => (afterNarrow, "o") | _ => (afterExperts, "shared_down")
def squared (count : ℕ) : Neurons := { count, curve := .reluSquared, gated := false }
def mixer (heads size groups state taps : ℕ) : StateSpace := { heads, size, groups, state, taps, norm := Ints.norm }
def heads (heads keyHeads size : ℕ) : Attention := { heads, keyHeads, size, position := .none, scale := some .scalar }
def routed (experts top count latent : ℕ) : StatementLanguage.Experts :=
  { router := { experts, top, curve := .sigmoid, selectionBias := true, divisor := .chosen, outputGain := .vector }, expert := squared count, latent }
def takes : List Operation → Bool
  | [.stateSpace M] => M = mixer M.heads M.size M.groups M.state M.taps | [.attention A] => A = heads A.heads A.keyHeads A.size
  | [.dense n, .experts E] => n = squared n.count ∧ E = routed E.router.experts E.router.top E.expert.count (E.latent.getD 0) | _ => false
def block (parts : List Operation) : Block := { Ints.block parts with streamGain := .vector }
def supports (a : Architecture) : Bool := a = { a with embeddingGain := .one, learnedPositions := false, embeddingNorm := none, finalNorm := Ints.norm, tied := false, headBias := .none, logitGain := .one, logitCap := none } ∧
  ∀ layer ∈ a.layers, ∀ b ∈ layer, b = block (b.parts.map (·.operation)) ∧ takes (b.parts.map (·.operation))
/-- The stream is carried as its code times the step, with a gain for each eighth. -/
def rules : Rules where
  Numbers := Numbers
  Stream := Stream
  Input := Row
  Branch := ℕ → ℤ
  supports := supports
  embed a N token := ⟨{ afterNarrow with width := a.width }, N.firstEps, (2 ^ 12 * N.embedding token ·)⟩
  enter _ _ _ _ := normed
  part a N site _ o r t := let w := N.weights site; match o with
    | .stateSpace M => stateSpace a.width (N.finer site) w M N.groupEps r t | .attention A => attention a.width w A r t
    | .dense n => dense a.width w n (r t) | .experts E => experts a.width (N.finer site) w E (r t) | _ => 0
  leave a N site b r y := let C := closing b (N.finer site); let w := N.weights site
    ⟨{ C.1 with width := a.width }, 2 ^ C.1.point * ∑ k ∈ range 8, w (C.2 ++ "_least") [k], fun c => w (C.2 ++ "_keep") [c / (a.width / 8)] * (r.step * r.x c) + (y.map (· c)).sum⟩
  raises _ _ site r left := (site = ⟨0, 0⟩ ∧ r.marker ≠ 0) ∨ (normed left).marker ≠ 0
  finish _ _ := normed
  logit a N r := N.logit a (3 * a.width) fun c => r.feature streamCode (c / a.width) (c % a.width)
  probed r c := r.x c
  marked N v := N.unused v = 0

/-! ## Super -/
def mixing := block [.stateSpace (mixer 128 64 8 128 4)]
def last (i : ℕ) := block (if kind i = '*' then [.attention (heads 32 2 128)] else [.dense (squared 5376), .experts (routed 512 22 2688 1024)])
def program (M : Model) (context : ℕ) : Architecture := shape M context fun i => if mixes i then [mixing, last i] else [last i]
def numbers (w : Tensors) (M : Model) : Numbers := { endsOf M w with weights s := w s.layer, finer s := if mixes s.layer ∧ s.block = 0 then Super.wide s.layer else kind s.layer = 'F', firstEps := 2 ^ 80 / 100000, groupEps := 2 ^ 42 / 100000 }
variable {a : Architecture} {N : Numbers} {s : ℕ → Stream × Bool} {t i k : ℕ}
theorem marker (s) : 0 ≤ (normed s).marker := by simp only [normed, Cut.row]; split_ifs <;> simp
end KL.Says.Hybrid
