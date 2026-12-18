-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Heads, distances and outputs of the family wide. -/
import Direct.ClassWideShares
import Direct.ClassWindow
import Direct.ClassOnes
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace Readable.Menu.Said.Wide
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Nemotron (each)
open KL.Ints (is)
local notation "𝔽" => Direct.F
attribute [local instance] Frame.outline
theorem parities_one {W e} (he : Ok e) : (@KL.Broad.parities KL.Broad.rooms).val W e = 1 := by
  have := he ⟨63, 170⟩; have := he ⟨1, 20⟩
  spell_out
  simp [KL.Spec.Ex.val, KL.Aff.val, update_apply, -sum_boole, -ite_mul, -mul_ite] at *
  generalize e _ = a at *; generalize e _ = b at *; revert a b; decide +kernel
variable [Setting] [Depth] [Fact Sane] [Z : Frame] [Stating] [R : Menu.Reach] {i} {N : Knows} (F : Filing) (lt : i < KL.Menu.layers)
  (h : ∀ θ W, N θ W → Based (blockData true) W ∧ Told W.weights) (near : Depth.far = false) (weight)
local notation "𝕔" => stage F lt h
local notation "𝕞" => wideScope weight i
local notation "𝔸" => all (i + 1)
theorem showsOn_marks {A p} (b : Sized A) : Makes (marking.V A p) (ShowsOn · A fun η => if p (index (bare A) η) then 1 else 0) :=
  (showsOn_numbers b).mono fun _ h => h.1.of fun q η r => by have := index_lt r q.volume_pos; rw [volume_bare] at this; simp [indicator, this]
theorem same_seen {x y z : Atom.V} {p q} (hp : ∀ a < 32, ∀ b < 32, p (32 * a + b) ↔ a = b) (hq : ∀ a < 2, ∀ b < 2, q (2 * a + b) ↔ a = b) [DecidablePred p] [DecidablePred q] :
    let at' (y : Atom.V) (A : Axes) (p : ℕ → Bool) := ShowsOn y A fun η => if p (index (bare A) η) then 1 else 0
    at' x [boundedOf "wide_head0" 32, boundedOf "other_wide_head0" 32 "wide_head0"] p → at' y [axis "head1" 2, axis "other_head1" 2] q → at' z [axis "head2" 2, axis "other_head2" 2] q →
    let us := [(170, 0), (171, 0), (20, 0), (172, 0)]
    Sees 𝕔 (1 * x * y * z) us us fun _ e => if e ⟨63, 170⟩ = e ⟨63, 171⟩ ∧ e ⟨1, 20⟩ = e ⟨1, 172⟩ then 1 else 0 := by
  intro at' X Y Z us
  have r {y A p} (h : ShowsOn y A p) : Tensor.reads.V y = [] := by simp [Tensor.reads.V, h.1.2]
  have one θ := (Has.ofNat (θ := θ) (n := 1)).val
  have a θ := (one θ).mul' (X.2 θ) (.inl rfl); have b θ := (a θ).mul' (Y.2 θ) (.inr (.inl (r Y))); have v θ := (b θ).mul' (Z.2 θ) (.inr (.inl (r Z)))
  refine .living (listed (𝕔).toGating [⟨63, 170⟩, ⟨63, 171⟩, ⟨1, 20⟩, ⟨1, 172⟩]) us part_sub (v 0).1 ((List.perm_ext_iff_of_nodup (v 0).1.axes.1 (of_decide_eq_true (by evident))).2 fun w => ?_)
    (fun w m k => ((bears_mul (a 0).1 (Y.2 0).1 ((bears_mul (b 0).1 (Z.2 0).1 k).resolve_right ?_)).elim (bears_mul (one 0).1 (X.2 0).1) ?_).elim (bears_number number?_number · |>.elim) X.1.1.bears.1)
    (by evident) (of_decide_eq_true (by evident)) fun θ W _ η e m => ?_
  · rw [show Dict.axes _ = _ by value]; simp [mem_mul, X.1.1.1.1, Y.1.1.1.1, Z.1.1.1.1, bare, axis, boundedOf, show (1 : Tensor.V).axes = [] from rfl]; tauto
  · simp [Z.1.1.bears, Bounds', axis]
  · simp [Y.1.1.bears, Bounds', axis]
  have g v A (k : ((v, A) ∈ (𝕔).D : Bool)) := m.get (of_decide_eq_true k); have l s n := m.range (axis s (n + 1)) n.succ_pos
  rw [(v θ).2 η m.range, g _ [axis "wide_head0" 32, axis "head1" 2] (by evident), g _ [axis "other_wide_head0" 32, axis "other_head1" 2] (by evident),
    g _ [axis "head2" 2] (by evident), g _ [axis "other_head2" 2] (by evident)]
  have := l "head1" 1; have := l "other_head1" 1
  have := hp _ (l "wide_head0" 31) _ (l "other_wide_head0" 31); have := hq _ (l "head1" 1) _ (l "other_head1" 1); have := hq _ (l "head2" 1) _ (l "other_head2" 1)
  simp [index, show bare [] = [] from rfl, show ∀ s n, (axis s n).size = n from fun _ _ => rfl, (show Unmasked [axis _ 2, axis _ 2] by simp [Unmasked, axis]).alive] at *
  simp only [*]; split_ifs <;> first | rfl | omega
include near
def headKeys (key : String) := ["kind", "least", "factor", "plain", "most", "normed", "scale", "length"].map ("wide/" ++ key ++ "/" ++ ·)
theorem says_heads {key root} (m : key ∈ ["q", "k"]) (r : Sees 𝕔 root [] [] fun W => (KL.Ints.wordOf (i + 1) "wide/words/root").val W) :
    Says (𝕔).N (headBounds.V 𝕞 key root) (Keys 𝔸 (headKeys key)) := by
  have p := placed F lt h near; have s {j k} := site (j := j) (k := k) F lt h weight; have t := (sites F lt h weight).1
  have b := (F.model ("wide_head0", "wide_head0", 32, 2) (by repeat constructor)).fits
  have e : ((𝕞).axesOf (key ++ "_together")).splitAt 3 = (wideAxles.heads, [boundedOf "other_wide_head0" 32 "wide_head0", axis "other_head1" 2, axis "other_head2" 2]) := by
    fin_cases m <;> evident
  refine .begin ?_
  simp only [headBounds.V, e, wideAxles, headKeys, List.map, List.zip_cons_cons, List.zip_nil_right, List.foldlM, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  fin_cases m <;> (
    word x
    refine .made (showsOn_marks ⟨by simpa [Fitted, boundedOf, axis] using b, by simp [boundedOf, axis]⟩) fun _ X => .made (showsOn_marks (Bare.sized (by simp [Bare, axis]))) fun _ Y =>
      .made (showsOn_marks (Bare.sized (by simp [Bare, axis]))) fun _ Z => ?_
    have := same_seen F lt h (p := (33 ∣ ·)) (q := (3 ∣ ·)) (by decide) (by decide) X Y Z
    word x; word x; word x; word x; word x; word x
    refine .isOn (s (by value)) fun _ x => ?_; keyed t; word x; upto t
    · intro _ W _ e he o
      have a := parities_one (W := W) he; have := he ⟨63, 170⟩; have := he ⟨1, 20⟩; have b := o _ (.head _) (by evident)
      revert a b; simp only [Gating.gate, List.map, List.prod_cons, List.prod_nil, summed]; spell_out; intro a b; refine congrArg Int.cast ?_
      simp only [KL.Spec.Ex.val] at a ⊢
      rw [a]; simp [ite_and, Nat.lt_succ_iff, sub_eq_add_neg] at *; simp [*]
    word x; keyed t; word x; keyed t; keyed t; keyed t; keyed t; word x; keyed t; exact .done trivial)
variable (e : Depth.reach = R.toReach) (short : KL.Spec.Reach.long = false → Z.spans = 32)
include e short F lt h
theorem Adds.far {β} {k : Tensor.V → GV β} {Q C} (g : ∀ a, Says N (Scope.word.V 𝕞 "far_most" >>= fun y => Scope.atMost.V 𝕞 a y 42) (Keys (asks (i + 1)) ["wide/far"]) →
    Says N (window.V a) (KL.Menu.windowed 1024 (i + 1)).Hold → Adds N (k a) Q C) : Adds N (Scope.word.V 𝕞 "far" >>= k) Q C := by
  let _ := Z; let _ := R; obtain ⟨_, _, spans⟩ := Z; obtain @⟨⟨_ | _⟩⟩ := R <;> try cases short rfl
  all_goals
    let c := Said.block (b := true) (x := axis "share" 8) (more := [plainRow (KL.Spec.Reach.spans - 1) 24 "spans_apart"]) F lt (by evident) h; revert c; intro c
    have p : Placed c wideLayer .. := block_placed F lt _ h fun _ => near
    have t : Sited c .. := (block_sites F lt _ h weight).1
    rw [wideLayer, longest, e] at p
    word x; rename_i a ax
    refine g a (.begin (N := c.N) ?_) (says_window ⟨x.fair, fun v m b => ?_⟩ ax fun θ W n η r => ?_)
    · simp only [bind_assoc]; word y; keyed t; exact .done trivial
    · obtain ⟨u, m, z, -⟩ := x.bears v m b; fin_cases m <;> cases (show false = _ by evident).trans z
    obtain ⟨e, m⟩ := c.valid.dict.env r
    rw [(x.val θ W n η e m).1 (opens (ls := []) (by evident) nofun), ax]; spell_out
    have g v a (k : ((v, [a]) ∈ c.D : Bool)) : e v = η a := (m.get (of_decide_eq_true k)).trans (by simp [index])
    simp only [KL.Spec.Ex.val, vals, List.map, Ix.val_one]; rw [g _ (axis "spans_apart" KL.Spec.Reach.spans) (by evident), g _ (axis "keys_apart" 64) (by evident)]; rfl
def outputKeys (long : Bool) := "wide/output" :: if long then ["wide/floor"] else []
omit e in
theorem says_averages : Says (𝕔).N (averages.V 𝕞 8257536 8273920 56) (Keys (asks (i + 1)) (outputKeys R.long)) := by
  have p := placed F lt h near; have t := (sites F lt h weight).1
  refine .begin ?_
  let _ := Z; let _ := R; obtain ⟨_, _, spans⟩ := Z; obtain @⟨⟨_ | _⟩⟩ := R <;> try cases short rfl
  all_goals
    rw [averages.V, show Scope.V.longest _ = _ by value, show outputKeys _ = _ by value]
    simp only [bind_assoc, pure_bind, if_false, gt_iff_lt, Nat.ofNat_pos, if_true, lt_self_iff_false, Nat.reduceLT]
    word x; word x; keyed t
  · exact .done trivial
  keyed t; exact .done trivial
end Readable.Menu.Said.Wide
