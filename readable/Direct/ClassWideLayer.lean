-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A layer of the family wide. -/
import Direct.ClassWideHeads
import Direct.ClassWideStart
import Direct.ClassGauged
import Direct.ClassCurve
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace Readable.Menu.Said.Wide
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Nemotron (each)
open KL.Ints (is)
local notation "𝔽" => Direct.F
attribute [local instance] Frame.outline
variable [Setting] [Depth] [Fact Sane] [Z : Frame] [Stating] [R : Menu.Reach] [Hybrid.Bounds] {c i H weight} (r : Ready H weight c) (lt : i < KL.Menu.layers) (near : Depth.far = false)
local notation "𝕞" => wideScope weight i
local notation "𝔸" => all (i + 1)
theorem power_seen {c a us zs f} {k : ℕ} (h : Sees c a us zs f) (e : (us, zs) = ([], [])) : Sees c (a ^ k) [] [] fun W e => f W e ^ k := by cases e; exact h.pow
attribute [local simp] KL.Ten.Coding.off
theorem gated_found : type_of% @Answers.found := @Answers.found
local macro "via" h:term:max t:term:max : tactic => `(tactic| (apply Adds.byKey; apply Eq.trans; apply $h; decide; value; step $t))
omit [Setting] [Depth] [Fact Sane] Z [Stating] R [Hybrid.Bounds] in
theorem pick_place {key ks} : ∀ {A : List Ask}, A.map (·.key) = ks → pick A key = A.getD (ks.idxOf key) ⟨[], "", [], 0, 0⟩
  | [], _ => rfl
  | q :: A, e => by
    subst e; rw [pick, List.find?_cons, List.map_cons, List.idxOf_cons]
    by_cases h : q.key = key
    · simp [h]
    · rw [decide_eq_false h, beq_false_of_ne h]; exact pick_place rfl
omit [Setting] [Depth] [Fact Sane] Z [Stating] R [Hybrid.Bounds] in
/-- The keys are those of layer 1, where their places are closed numbers. -/
theorem pick_all : pick 𝔸 = fun key => (𝔸).getD (((all 1).map (·.key)).idxOf key) ⟨[], "", [], 0, 0⟩ := funext fun _ => pick_place (by evident)
open Lean Meta Elab Tactic in
/-- As value, in a lemma of its own. -/
local elab "valued" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, a, x) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  let v ← valueOf a
  unless ← isDefEq x v do throwError "another value: {v}"
  g.assign (← mkAuxTheorem (← mkEq a v) (← mkExpectedTypeHint (← mkEqRefl v) (← mkEq a v)) (zetaDelta := true) (cache := false))
local macro "uptoKey" s:term:max : tactic => `(tactic| ((with_reducible apply Adds.byKey); apply Eq.trans; apply congrFun pick_all; valued; bound' $s))
local macro "atKey" s:term:max : tactic => `(tactic| (uptoKey $s; focus (agree; done)))
def lined := ["o", "second_o", "down", "routed_down"]
def Weights (j : ℕ) (W : KL.Spec.World) : Prop := ∀ key ∈ kinKeys true,
  ((rangeItem true j key).Holds W ∧ (key ∈ gaugedKeys → (gaugeOf true j key).Some (blockData true) W)) ∧ (key ∈ lined → Keys (all j) ["wide/" ++ key ++ "/line"] W)
def halfKeys (s : Bool) := ["wide/" ++ halfName s ++ "silu/room"] ++ ((curveAsks true s 0).map (·.key) ++ ["wide/" ++ halfName s ++ "peaks", "wide/" ++ halfName s ++ "loud"])
def layerKeys := ["wide/cap", "wide/often", "wide/head_sum", "wide/first", "wide/excess", "wide/inner_cap", "wide/root"] ++
  (normed.flatMap (fun k => ["wide/" ++ k ++ "/eps", "wide/" ++ k ++ "/ratio", "wide/" ++ k ++ "/number"]) ++ (headKeys "q" ++ (headKeys "k" ++ "wide/score" :: "wide/peak" ::
  (shareKeys ++ (halfKeys false ++ (halfKeys true ++ ["heads_root", "dense_root", "o/digits", "o/squares", "down/digits", "down/squares", "middle", "inner/least", "inner/longest",
    "end", "middle/digits", "end/digits", "outer/least", "outer/root", "outer/spill", "outer/longest", "outer/floored"].map ("wide/" ++ ·)))))))
include r lt near
theorem says_weights :
    let short (w : Atom.V) (line x : Tensor.V) : GV (ForInStep PUnit) := atMost.V (𝕞).switch (Atom.sized.V w)
      (Tensor.summed.V (w * x * (w * x)) (w.axes.dropWhile (· ≠ channels.getLast!)).tail) (line * line) 63 >>= fun _ => pure (.yield ⟨⟩)
    Says (knows H (blockData true)) (forIn (𝕞).weights ⟨⟩ fun x _ => Scope.lines.V 𝕞 x.1 x.2 >>= fun _ => if x.1 ∈ lined then Scope.word.V 𝕞 (x.1 ++ "_line") >>= fun line =>
      if x.1 = "down" then Scope.word.V 𝕞 "loudness" >>= short x.2 line else short x.2 line 1 else pure (.yield ⟨⟩)) (Weights (i + 1)) := by
  intro short
  rw [show (𝕞).weights = (kinKeys true).map fun key => (key, weight s!"{s!"layer{i}"}/{kin true}/{key}") from rfl, List.forIn_map]
  refine .forIn fun key m => .next (says_lines (b := true) r lt (fun _ => near) m) ?_
  dsimp only; split; swap; · exact .congr (.pure rfl) (by simp [*])
  rename_i l; let d := r.at (b := true) lt (fun _ _ => id) key; revert d; intro d
  obtain ⟨_, w, -⟩ := r.weighs lt m fun _ _ => id; obtain ⟨⟨u, v⟩, -⟩ := r.seated lt (fun _ _ => id) key m
  have p : Placed d .. := block_placed _ _ _ _ fun _ => near
  have t : Sited d .. := ⟨(block_sites _ _ _ _ weight).1.number, v.within⟩
  have X := Weighs.sees (c := d) _ _ _ w u v
  refine .congr (N := d.N) ?_ fun _ _ _ => (and_iff_left trivial).trans (imp_iff_right l).symm
  simp only [short, w.bordered.2.1, congrArg (List.dropWhile _) w.bordered.1.1]
  clear w u v m; fin_cases l <;> simp only [String.reduceEq, if_true, if_false] <;> word x
  on_goal 3 => word x
  all_goals uptoKey t; (· agree; simp only [mul_sum, mul_assoc]); exact .done rfl
theorem says_general (e : Depth.reach = R.toReach) (short : KL.Spec.Reach.long = false → Z.spans = 32) :
    Says (knows H (blockData true)) (Scope.general.V 𝕞 (wideDense s!"layer{i}" ++ inGroup)) fun W => Keys 𝔸 layerKeys W ∧ Weights (i + 1) W ∧
      Keys (asks (i + 1)) ["wide/far"] W ∧ (KL.Menu.windowed 1024 (i + 1)).Hold W ∧ Keys (asks (i + 1)) (outputKeys R.long) W ∧ True := by
  have F := r.filing; have h θ W (n : knows H (blockData true) θ W) := And.intro n.1 n.2.1; set c' := stage F lt h; have told θ W (n : c'.N θ W) := n.2.1
  have p : Placed c' .. := placed F lt h near; have s {j k} e : Sited c' .. := site (j := j) (k := k) F lt h weight e; obtain ⟨t : Sited c' .., u : Sited c' ..⟩ := sites F lt h weight
  have small s : Says c'.N (smallForms.V (half s 𝕞) (halfName s)) (Keys 𝔸 ["wide/" ++ halfName s ++ "silu/room"]) :=
    (says_smallForms _ _ _ _ (fun _ => near) weight s s).congr fun _ _ _ => keys_iff (by rewrite [pick_all]; cases s <;> as_aux_lemma => evident)
  have curve s : Adds c'.N _ (Sees c' · _ _ _) (Keys 𝔸 ((curveAsks true s 0).map (·.key))) :=
    (adds_curve _ _ _ _ (fun _ => near) weight s).congr fun _ _ _ => keys_iff (by rewrite [pick_all]; cases s <;> as_aux_lemma => evident)
  have outer : ∀ k ∈ ["least", "root", "spill", "longest"].map ("wide/outer/" ++ ·), pick 𝔸 k = pick (gatedAsks P (block (i + 1) 1) (KL.Broad.awake (i + 1))
      ((@KL.Broad.outer KL.Broad.rooms 1).rooms (i + 1) (KL.Broad.single (i + 1) "end"))) k := by
    rw [show @KL.Broad.outer KL.Broad.rooms 1 = @KL.Broad.outer KL.Broad.rooms (i + 1) by
      simp only [KL.Broad.outer, KL.Broad.Aim.outer, KL.Wide.outer, Nat.succ_ne_zero, one_ne_zero, if_false]]
    exact List.map_inj_left.1 (by rewrite [pick_all]; evident)
  obtain ⟨_, rfl, width⟩ : ∃ f, _ = f ∧ Makes (entries.V channels) (Sees c' · [] [] f) := ⟨_, rfl, by counting c'⟩
  refine .last (N := c'.N) ?_
  simp only [Scope.general.V, Scope.outerNorm.V, norm.V, halves.V, normed, layerKeys, halfKeys, bind_assoc, pure_bind, map_eq_pure_bind, List.forIn_cons, List.forIn_nil, List.mapM_cons, List.mapM_nil,
    OfNat.ofNat_ne_zero, if_false, gt_iff_lt, Nat.ofNat_pos, if_true, lt_self_iff_false, List.cons_append, List.nil_append, List.append_assoc, List.flatMap_cons, List.flatMap_nil,
    List.map, String.reduceEq]
  refine .made (sees_model (key := "wide") told (by simp)) fun _ _ => .made (sees_squares told width) fun _ _ => ?_
  word x; word x; atKey t; word x; atKey t; atKey t; atKey t; atKey t; word x
  refine .made (sees_squares told width) fun _ _ => ?_; atKey t
  refine .aside (says_weights r lt near) fun _ => ?_
  word root; word x; word x; word x; word x
  refine .made (sees_stretch near told (by evident) (by evident)) fun _ _ => ?_; word x; atKey t
  iterate 4 word x; word x; word x; atKey (s (by value)); word x; atKey (s (by value)); word x; atKey t
  iterate 2 refine .keys (says_heads F lt h near weight (by simp) root) fun _ _ => ?_
  refine Adds.far (N := c'.N) F lt h near weight e short fun far a b => ?_
  word join; rename_i x; rw [show _ = [axis "wide_head0" 32, axis "head1" 2, axis "head2" 2, axis "partner" 2] from x]
  simp only [bind_assoc]; rw [← bind_assoc]
  refine .aside a fun _ => ?_
  word x; word x; word x; atKey t
  refine .aside b fun _ => .aside (says_averages F lt h near weight short) fun _ => ?_; atKey t
  refine .keys (says_shares F lt h near weight) fun _ _ => ?_
  word x; word x; refine .keys (small false) fun _ _ => .keys (curve false) fun _ _ => ?_; atKey t; atKey t
  word x; word x; refine .keys (small true) fun _ _ => .keys (curve true) fun _ _ => ?_; atKey u; word x; atKey u
  word x; word x
  iterate 2 refine .made (by counting c') fun _ _ => ?_; word x; word x; atKey t
  word x; word x
  iterate 2 atKey (s (by value)); word x; atKey (s (by value))
  word x; word x; atKey t; word x; atKey t; atKey t
  refine .isOn (s (by value)) fun _ _ => ?_; word x; word x; word x; word x
  refine .isOn u fun _ _ => ?_; word x; word x; word x; word x; atKey t; atKey t; atKey t
  word x; via outer t; word x; via outer t; word x; via outer t; via outer t; word x; word x; atKey t; exact .done trivial
end Readable.Menu.Said.Wide
