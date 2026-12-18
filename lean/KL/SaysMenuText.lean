-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysMenuText.lean: the text of a class admits the programs of all its models. -/
import KL.SaysMenuInts
import KL.SaysMenuHybrid
namespace KL.Says.Menu
open Finset Spec KL.Menu
open StatementLanguage hiding Model Term
open KL.Ends (Model)
attribute [local instance] Depth.reach
variable [Depth]
def rooms : List (String × ℕ) := let k := if Depth.parted then 1 else 2
  [("W", 8192), ("H", 512), ("K", 32), ("N", 8192 * k), ("E", 512), ("S", 8192 * k), ("T", Depth.picks.2)] ++ (if Depth.far then [] else [("G", 8 * k)]) ++ ("M", 128 * k) :: if Depth.broad then [("A", 128)] else []
/-- The families' patterns (menu). -/
def patterns (vocabulary : ℕ) : List StatementLanguage.Term :=
  let norm := Ints.norm.toTerm; let block l := blockNode norm (.list (List.map (partNode (operation := ·)) l)) (streamGain := .word "scalar"); let v := StatementLanguage.Term.variable 1
  let whole slot := architectureNode (.number vocabulary) (v "W") (.number context) (.word "marked") (finalNorm := norm) (logitGain := .word "scalar") (logitCap := if Depth.plus then .any else .word "none") (layers := .oneOf [.list [], .last (.replicate layers slot)])
  let seeing position first factor mask := block [attentionNode (v "H") (v "K") (.number 128) (position := position) (queryFactor := factor) (scale := .word "scalar") (mask := mask) (firstIsWeight := .flag first)]
  let heads position first := seeing position first (.word "none") maskNode; let table := (Position.table false 1 .position).toTerm; let chunk := maskNode (chunkNode (.number 8192))
  let dealt := StatementLanguage.Term.oneOf [seeing (Position.table false 1 (.modulo 8192)).toTerm true (.word "none") chunk, seeing (.word "none") true (.oneOf [.word "none", queryFactorNode (.decimal { mantissa := 1, exponent := -1 }) (.number 8192) (.number 1)]) (.oneOf [maskNode, chunk])]
  let own := denseNode (.between 1 32768) (.word "table"); let squared n := denseNode (v n) (.word "relu_squared") (.word "false")
  let last := StatementLanguage.Term.oneOf [heads (.word "none") false, block [squared "S", expertsNode (routerNode (v "E") (v "T") (curve := .word "sigmoid") (selectionBias := .word "true") (divisor := .word "chosen") (outputGain := .word "vector")) (squared "N") (latent := .number 1024)]]
  [whole (.list [if Depth.far then dealt else heads (.oneOf [.word "none", table]) true,
     .oneOf [block [own], block [own, expertsNode (routerNode (v "E") (.number 1) (curve := .word "sigmoid") (divisor := .word "one")) (denseNode (v "N") (.word "table")) (.word "true")]]]),
   whole (.oneOf [.list [block [stateSpaceNode (v "M") (.number 64) (if Depth.far then .number 8 else v "G") (.number 128) (.number 4) (norm := norm)], last], .list [last]])]
/-- Those that the class has. -/
def owned (vocabulary : ℕ) : List StatementLanguage.Term := ((patterns vocabulary).zip [Depth.ints, Depth.super]).filterMap fun q => if q.2 then some q.1 else none
/-- Some sizes within the rooms make a pattern admit the program, which is well formed and has rules. -/
def Taken (more : List StatementLanguage.Term) (R : Rules) (a : Architecture) : Prop := (∃ values : String → ℕ, (∀ x ∈ rooms, 1 ≤ values x.1 ∧ values x.1 ≤ x.2) ∧ ∃ p ∈ more, p.admits values a.toTerm) ∧ Rule.AllHold a.rules ∧ R.supports a
attribute [local irreducible] Mask.live
variable {M : Model} {w : Tensors} {fs : List Family} {more : List StatementLanguage.Term}
theorem slots {values slot} {f : ℕ → List StatementLanguage.Block} {d} (deep : d ≤ layers) (h : ∀ i < d, slot.admits values (.listOf Block.toTerm (f i))) :
    (StatementLanguage.Term.oneOf [.list [], .last (.replicate layers slot)]).admits values (.listOf (.listOf Block.toTerm) ((List.range d).map f)) := by
  cases d; · simp
  simpa [Term.admitsLast_eq, Term.admitsList_iff, deep, Nat.sub_sub_self deep] using h
theorem formed {f} (h : ∀ i < depth w, f i ≠ [] ∧ ∀ b ∈ f i, ∃ o, b = Ints.block o ∧ ∀ x ∈ o, ∀ l, Rule.AllHold (x.rules l)) : Rule.AllHold (shape M w f).rules := by
  simp [Architecture.rules, shape, Ints.norm, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  rintro _ i hi rfl
  exact ⟨(h i hi).1, fun b m => by obtain ⟨o, rfl, k⟩ := (h i hi).2 b m; simpa [Ints.block, Ints.norm] using fun x m => k x m _⟩
attribute [local simp] Operation.rules Attention.rules StateSpace.rules Grouping.rules HeadNorm.rules KeysAndValues.rules Position.rules Column.rules Span.rules Selection.rules Router.rules Ints.norm Nat.mod_one
open _root_.KL.Says.Menu.Sized in
theorem Sized.taken [KL.Llama.Dial] {G v} (near : Depth.far = false) (S : Sees G w KL.Sized.family v) (lean : Depth.parted → KL.Sized.groupMask.live v ≤ 63 + 1) (has : Depth.ints) : Taken (owned M.vocabulary ++ more) rules (program M w v) := by
  have z (i) := KL.Sized.shape_ok i v; have : 0 < width w := S.wide ▸ S.tidy.width.2; have := width_le w; have : KL.Sized.expertMask.live v ≤ 64 := Super.Hybrid.live_le _; let Z := KL.Sized.shape 0 v
  refine ⟨⟨fun k => ([("W", width w), ("H", (Z.h + 1) * (Z.g + 1)), ("K", Z.h + 1), ("N", (Z.r + 1) * 128), ("E", 8 * live v)].lookup k).getD 1, ?_, _, List.mem_append_left _ (List.mem_filterMap.2 ⟨_, .head _, if_pos has⟩), ?_⟩, formed fun i _ => ⟨nofun, ?_⟩, ?_⟩
  · have k : Z.ok := z 0; have : (Z.h + 1) * (Z.g + 1) ≤ 32 * 16 := Nat.mul_le_mul k.2.2.1 k.2.1; have := k.2.2.1; have := k.2.2.2.2
    have := Depth.picks_pos
    have l : Depth.parted → Z.r < 64 := fun p => by have := lean p; show _ - 1 < _; omega
    clear_value Z; unfold rooms; split_ifs <;> simp [*, List.lookup, live, Nat.succ_le_iff] at l ⊢ <;> omega
  · simp only [program, shape, Architecture.toTerm, architectureNode, Term.admits_node, Term.admitsFields_cons]; rw [slots S.deep.1 fun i _ => ?_]; · split <;> simp [List.lookup]
    have := (z (i + 1)).2.2.2.1
    rw [blocks]; cases turns _ <;> cases routes _ <;> simp [near, mixer, second, shared, Ints.block, Ints.forties, Ints.routed, Llama.neurons, List.lookup, Term.listOf_eq, Z] at * <;> omega
  · refine List.forall_mem_cons.2 ⟨⟨_, rfl, ?_⟩, List.forall_mem_singleton.2 ⟨_, rfl, ?_⟩⟩
    · cases turns _ <;> simp [mixer, Ints.forties]
    · cases routes _ <;> simp [shared, Ints.routed, Llama.neurons, live]; omega
  · simp [rules, Ints.supports, program, shape, Ints.opens]; intro i _
    rw [blocks]; cases turns _ <;> cases routes _ <;> simp [mixer, second, shared, Ints.block, Ints.forties, Ints.routed, Llama.neurons, Ints.takes, Ints.whole, Ints.plain]
open Mixed Super.Hybrid in
theorem Mixed.taken {G v} (near : Depth.far = false) (S : Sees G w family v) (f : family.Format v) (lean : Depth.parted → (shapeOf v).group ≤ 7 ∧ (shapeOf v).neuron ≤ 8191 ∧ (shapeOf v).shared ≤ 8191) (has : Depth.super) : Taken (owned M.vocabulary ++ more) rules (program M w v) := by
  have T := S.tidy; have : 0 < Menu.width w := S.wide ▸ T.width.2; have := width_le w; let Z := shapeOf v
  refine ⟨⟨fun k => ([("W", width w), ("H", (Z.keyHead + 1) * (Z.query + 1)), ("K", Z.keyHead + 1), ("N", Z.neuron + 1), ("E", 8 * (Z.expert + 1)), ("S", Z.shared + 1), ("T", Z.pick + 1), ("G", Z.group + 1),
    ("M", (Z.group + 1) * (Z.head + 1))].lookup k).getD 1, ?_, _, List.mem_append_left _ (List.mem_filterMap.2 ⟨_, .tail _ (.head _), if_pos has⟩), ?_⟩, formed fun i hi => ?_, ?_⟩
  · have z := Z.fits; have := Nat.mul_le_mul (Nat.succ_le_succ z.2.2.2.2.1) (Nat.succ_le_succ z.2.2.2.1); have := Nat.mul_le_mul (Nat.succ_le_succ z.2.1) (Nat.succ_le_succ z.2.2.1)
    have l p := And.intro (show Z.group ≤ 7 ∧ Z.neuron ≤ 8191 ∧ Z.shared ≤ 8191 from lean p) (Nat.mul_le_mul (Nat.succ_le_succ (show Z.group ≤ 7 from (lean p).1)) (Nat.succ_le_succ z.2.2.1))
    have few : Z.pick < _ := (whole_of T f ((S.deep.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _)))).2.2
    clear_value Z; simp only [Nat.succ_eq_add_one] at *; unfold Menu.rooms; split_ifs <;> simp [List.lookup, Menu.width, Nat.succ_le_iff] at * <;> (try have := l ‹_›) <;> omega
  · simp only [program, shape, Architecture.toTerm, architectureNode, Term.admits_node, Term.admitsFields_cons]; rw [slots S.deep.1 fun i _ => ?_]; · split <;> simp [List.lookup]
    rw [blocks, show shapeOf v = Z from rfl]; clear_value Z
    cases Super.Hybrid.lit .. <;> cases Super.Hybrid.lit .. <;> simp [near, Mixed.mixing, last, picked, Ints.block, Hybrid.mixer, Hybrid.heads, Hybrid.routed, Hybrid.squared, List.lookup, Term.listOf_eq]
  · have lt := hi.trans_le S.deep.1; have s := Super.Hybrid.switches T lt; have up : v (i + 1) (key "layer") [0] = 1 := (S.deep.2 _ lt).trans (if_pos hi)
    have k : ∃ o, last (Super.Hybrid.lit v (i + 1) "attention") = Ints.block o ∧ ∀ x ∈ o, ∀ l, Rule.AllHold (x.rules l) := ⟨_, rfl, by
      split; · simp [Hybrid.heads]
      have : Z.pick < 8 * (Z.expert + 1) := (Super.Hybrid.counted T f lt (by simp [Super.Hybrid.lit] at *; omega)).2
      simpa [picked, Hybrid.routed, Hybrid.squared] using this⟩
    rw [blocks]; split; exacts [⟨nofun, List.forall_mem_singleton.2 k⟩, ⟨nofun, List.forall_mem_cons.2 ⟨⟨_, rfl, by simp [Hybrid.mixer]⟩, List.forall_mem_singleton.2 k⟩⟩]
  · simp [rules, Hybrid.supports, program, shape]; intro i _
    rw [blocks]; cases Super.Hybrid.lit .. <;> cases Super.Hybrid.lit .. <;> simp [Mixed.mixing, last, picked, Ints.block, Hybrid.takes, Hybrid.mixer, Hybrid.heads, Hybrid.routed, Hybrid.squared]

/-! ## The safeguard. Places that a model leaves idle repeat the head's row, so their lines add up. -/
def short (M : Model) (d : ℕ) : Model := { M with body.probes := d + 1, spare := layers - d }
def joined (d : ℕ) (g : Tensors) : Tensors := fun j key l => if key = "safeguard/words" ∧ l.head? = some d then ∑ i ∈ range (layers + 1 - d), g j key ((d + i) :: l.tail) else g j key l
variable {F X B q g} (C : Chosen fs w F)
include C
theorem level_eq {l j} : let M := ((model fs Ends.oneSlot).narrowed X).at B q; let d := depth w
    M.level w g l j = ∑ i ∈ range (d + 1), ∑ c ∈ range (width w), F.x.of (F.code w (M.embed w l) i (l.length - 1) c) * joined d g 0 "safeguard/words" [i, 8192 * j + c] := by
  intro M d; have deep : d ≤ layers := C.deep.1
  have row (i) : ∑ c ∈ range 8192, (body fs).probed w (M.embed w l) i (l.length - 1) c * g 0 "safeguard/words" [i, 8192 * j + c] = ∑ c ∈ range (width w), F.x.of (F.code w (M.embed w l) (min i d) (l.length - 1) c) * g 0 "safeguard/words" [i, 8192 * j + c] := by
    simp only [body, KL.Menu.formed, C.own]; rw [← sum_subset (range_mono (width_le w)) fun c _ k => by simp [mem_range.not.1 k]]; exact sum_congr rfl fun c k => by rw [if_pos (mem_range.1 k)]
  rw [Model.level, show M.body.probed = (body fs).probed from rfl, show M.channels = 8192 from rfl, show M.body.probes = d + (layers + 1 - d) by show layers + 1 = _; omega, sum_range_add, sum_range_succ]
  simp only [row]
  exact congrArg₂ _ (sum_congr rfl fun i k => by have := mem_range.1 k; simp [joined, this.ne, this.le]) (by simp [joined, mul_sum, sum_comm (s := range (width w))])
end KL.Says.Menu
