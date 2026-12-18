-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A layer of the family ints. -/
import Direct.ClassIntsRules
import Direct.ClassGauged
import Direct.ClassCurve
import Direct.ClassOnes
import Direct.ClassKeys
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Nemotron (each)
open Ints (heatGroup floorAsk)
local notation "𝔽" => Direct.F
local notation "up" m => StateT.lift (StateT.lift m)
theorem tidy_seen : type_of% @Sees.pow := @Sees.pow
@[simp] theorem off_finest : KL.Ten.Coding.finest.off = 9770 := rfl
@[simp] theorem off_fine : KL.Ten.Coding.fine.off = 225 := rfl
/-- By the same bound with closed numbers. -/
local macro "via" h:term:max t:term:max : tactic => `(tactic| (apply Adds.byKey; apply Eq.trans; apply $h; decide; value; step $t))
local macro "counted" t:term:max : tactic => `(tactic| (upto $t; focus (agree; all_goals (simp only [← sum_mul, ← mul_sum]; ring1))))
variable [Setting] [Depth] (c : KL.Ints.Cells) (i : ℕ)
def IntsLayer : Tensors → Prop := Somewhere (blockData false) (@Ints.Layer Depth.reach c (i + 1))
variable [Fact Sane] [M : Outline] [Stating] [R : Menu.Reach] [B : Hybrid.Bounds] {c i H weight} (r : Ready H weight c) (lt : i < KL.Menu.layers)
include r
theorem Ready.reach' : Depth.reach = R.toReach := r.reach ▸ rfl
/-- The scene of a layer. -/
abbrev Ready.layer : Scene := r.at (b := false) lt (fun _ _ => id) "router"
local notation "𝔸" => @Ints.asks R.toReach (KL.Reach.Int.dial c) (i + 1)
include lt
def intsKeys (longest : ℕ) : List String := ["cap", "inner_cap", "often", "silu/room", "routed_silu/room", "peak/room", "root", "q/scale", "q/length", "k/scale", "k/length", "score", "output"] ++
  ((if longest > 1024 then ["floor"] else []) ++ (["peak", "middle", "inner/least", "inner/longest"] ++ ((curveAsks false false 0).map (·.key) ++ ((curveAsks false true 0).map (·.key) ++
    ["end", "outer/least", "outer/root", "outer/spill", "outer/longest"]))))
theorem says_weights : Says (r.layer lt).N (forIn (intsScope weight i).weights PUnit.unit fun x _ => lines.V (intsScope weight i) x.1 x.2 >>= fun _ => pure (.yield .unit)) fun W =>
    (∀ key ∈ kinKeys false, (rangeItem false (i + 1) key).Holds W) ∧ ∀ g ∈ Ints.gauged (i + 1), g.Some (blockData false) W := by
  rw [show (intsScope weight i).weights = named weight i "ints" (kinKeys false) from rfl, named, List.forIn_map]
  refine (Adds.forIn fun key m => .next (k := fun _ => pure (ForInStep.yield PUnit.unit)) (R := (· = ForInStep.yield PUnit.unit)) (says_lines (b := false) r lt nofun m) (.pure rfl)).congr fun _ _ _ => ?_
  simp only [and_true, imp_and, forall_and, Ints.gauged, List.forall_mem_map]
  exact and_congr_right' (forall_congr' fun _ => ⟨fun h m => h ((by decide : gaugedKeys ⊆ _) m) m, fun h _ => h⟩)
theorem states_integer : States H (integer.V (intsScope weight i)) (IntsLayer c i) := by
  let c' := r.layer lt
  have p : Placed c' .. := block_placed _ _ _ _ nofun; have t : Sited c' .. := (block_sites _ _ _ _ weight).1
  have told θ W (n : c'.N θ W) := n.2.1
  have small s : Says c'.N (smallForms.V (intsScope weight i) (halfName s)) (Keys 𝔸 [halfName s ++ "silu/room"]) :=
    (says_smallForms (b := false) _ _ _ _ nofun weight s false).congr fun _ _ _ => keys_iff (by generalize R.toReach = Q; obtain ⟨_ | _⟩ := Q <;> cases s <;> evident)
  have curve s := (show Adds c'.N _ (Sees c' · _ _ _) _ from adds_curve (b := false) _ _ _ _ nofun weight s).congr (D := Keys 𝔸 ((curveAsks false s 0).map (·.key)))
    fun _ _ _ => keys_iff (by generalize R.toReach = Q; obtain ⟨_ | _⟩ := Q <;> cases s <;> evident)
  have scale : ∀ k ∈ ["q" ++ "/scale", "k" ++ "/scale"], pick 𝔸 k = pick (@Ints.asks R.toReach ⟨some ⟨0, 0, [], [], [], [], [], 0, [], [], false⟩⟩ (i + 1)) k :=
    List.map_inj_left.1 (by generalize R.toReach = Q; obtain ⟨_ | _⟩ := Q <;> evident)
  have outer : ∀ k ∈ ["outer/least", "outer/root", "outer/spill", "outer/longest"], pick 𝔸 k = pick (gatedAsks Ints.P (Ints.block (i + 1) 1) (KL.Sized.awake (i + 1))
      ((KL.Llama.outer 2).rooms (i + 1) (KL.Ints.wordOf (i + 1) "words/end"))) k := List.map_inj_left.1 (by generalize R.toReach = Q; obtain ⟨_ | _⟩ := Q <;> evident)
  have lines := says_weights r lt
  have e := r.reach'; have long : (intsScope weight i).longest = 32 * KL.Spec.Reach.spans := by
    obtain ⟨_, _, _, rfl, u⟩ := r.sizes; replace u := u.spans; rw [e] at u; obtain @⟨⟨_ | _⟩⟩ := R; exacts [congrArg _ (u rfl), rfl]
  rw [IntsLayer, e]
  refine .of (coherent_block false) (.last (.congr (N := c'.N) (C := fun W => Keys 𝔸 (intsKeys (intsScope weight i).longest) W ∧ _ ∧ True) ?_ fun _ _ _ =>
    and_congr (met_keys _ (by rw [long]; generalize R.toReach = Q; obtain ⟨_ | _⟩ := Q <;> evident)).symm (and_iff_left trivial)))
  obtain ⟨a₁, a₂, a₃, rfl, u⟩ := r.sizes; let _ := outlined a₁ a₂ a₃; obtain ⟨most, crest⟩ := u.cells; rw [e] at crest
  have spare : @KL.Llama.spare R.toReach (KL.Reach.Int.dial c) = (intsScope weight i).longest * 4055048 := by
    rw [long]; show 16 * (KL.Spec.Reach.spans : ℤ) * c.most = _; rw [most]; push_cast; ring
  have width : ∃ f, _ = f ∧ Makes (entries.V channels) (Sees c' · [] [] f) := ⟨_, rfl, by counting c'⟩
  obtain ⟨_, rfl, width⟩ := width
  have count : Makes (entries.V (intsScope weight i).queries) (Sees c' · [] [] fun W => (Ints.P.read (Ints.block (i + 1) 1) (.sums [⟨15, 11⟩, ⟨31, 12⟩] 128)).val W) := by
    apply Makes.mono; counting c'; refine fun _ h => h.congr ?_; agree; simp only [mul_sum, mul_assoc]
  obtain @⟨⟨_ | _⟩⟩ := R <;> (
    first | replace long := long.trans (show _ = 1024 from rfl) | replace long := long.trans (show _ = 8192 from rfl)
    simp only [integer.V, norm.V, averages.V, halves.V, long, intsKeys, bind_assoc, pure_bind, List.forIn_cons, List.forIn_nil, List.mapM_cons, List.mapM_nil, added.V, List.foldl,
      OfNat.ofNat_ne_zero, if_false, gt_iff_lt, Nat.ofNat_pos, if_true, lt_self_iff_false, List.cons_append, List.nil_append,
      Nat.reduceLT, show (2 * Scope.sums ^ 2).sqrt + 1 = 11172288 by decide +kernel]
    refine .made (sees_model (key := "wide") told (by simp)) fun _ _ => ?_
    iterate 2 word x; refine .made (sees_squares told width) fun _ _ => ?_; keyed t
    word x; word x; keyed t
    refine .aside lines fun _ => ?_
    iterate 7 word x
    refine .made count fun _ _ => .keys (small false) fun _ _ => ?_; word x; refine .keys (small true) fun _ _ => ?_; word x; counted t
    refine .made (sees_model (key := "turn") told (by simp)) fun _ _ => ?_; keyed t
    iterate 2 word x; via scale t; apply Adds.forget; word x; word x; keyed t
    word x; word x; word x; keyed t
    word x; word x; upto t; focus (agree; simp [spare, long]; ring1)
    try ((with_reducible show Adds _ (Scope.atMost.V _ _ _ 49 >>= _) _ _); upto t; focus (agree; simp [crest]; ring1))
    keyed t; refine .made count fun _ _ => ?_; counted t
    word x; keyed t; keyed t
    refine .keys (curve false) fun _ _ => ?_; word x; refine .keys (curve true) fun _ _ => ?_; word x; keyed t
    word x; via outer t; word x; via outer t; word x; via outer t; via outer t; exact .done trivial)
end Readable.Menu.Said
