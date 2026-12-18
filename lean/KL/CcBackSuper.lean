-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcBackSuper.lean: weights that hold a member of an int_hybrid family meet its lines. -/
import KL.CcBackHost
import KL.CcViewSuper
import KL.AllowHybridFormat
namespace KL.Menu.Views.Super
attribute [-instance] Spec.Reach.short Depth.plain
attribute [local instance] Menu.Depth.reach
attribute [local irreducible] Mask.live
open Finset Spec Narrow Eval.Hybrid Eval Levers
open KL.Super.Hybrid (key firstLeast)
variable [Depth] {D : Llama.Dial} {w : Tensors} {Z : KL.Super.Hybrid.Shape} {X : Scope} {σ : String → Dsl.Value} {o : Dsl.Value} {i : ℕ}
attribute [local simp] Eval.Hybrid.attention moe mamba
local notation "Sh" => Narrow.Shows (tools D) w X σ
theorem row_shows {p x k least most axes under n} {f : ℕ → List ℕ} (a : spotAt (kit D) p = some { layer := 256 + i, keys := [k], least, most, axes := [axes], under })
    (h : (∀ m ∈ axes.filterMap (·.2), Kept w m) ∧ n = (axes.map (real w)).prod ∧ ∀ c, f c = digits (axes.map (real w)) c) (first : First w σ o { layer := 256 + i, keys := [k], least, most, axes := [axes], under } x := by one_mask) :
    Sh o (pinned (kit D) p (some x)) (Eval.array n fun c => w (256 + i) k (f c)) :=
  array_shows a (by simpa [Spot.masks] using h.1) (covers ⟨rfl, rfl⟩) (by simp [Eval.array, Dsl.Value.array, shapeOf, spread, index, h.2]) first
abbrev closers : List (String × String) := [("narrow", "out"), ("wide", "wide_out"), ("attention", "o"), ("experts", "shared_down")]
abbrev Even (w : Tensors) (i : ℕ) : Prop := ∀ x ∈ closers, w i (key x.1) [0] = 1 → let v := w (256 + i) (x.2 ++ "_keep"); |v [0]| ≤ (if x.1 = "wide" then 4096 else 256) ∧ ∀ j < 8, v [j] = v [0]
variable (K : Known w Z) (hi : i < layers) (even : Even w (i + 1))
include even in
theorem closes_shows {kind k} (m : (kind, k) ∈ closers) (up : w (i + 1) (key kind) [0] = 1) (o) :
    Sh o (keep (kit D) (i + 1) k) (.int (w (256 + (i + 1)) (k ++ "_keep") [0])) ∧ Sh o (least (kit D) (i + 1) k) (rmsNormText (Eval.array 8 fun c => w (256 + (i + 1)) (k ++ "_least") [c])) := by
  have e := even _ m up; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
  rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨first_shows (by with_unfolding_all rfl) ⟨⟨rfl, rfl⟩, rfl⟩ fun s a => ⟨not_word (shape := []) (f := fun _ => _) a, fun n z => ?_⟩, ?_⟩ <;>
    first | (obtain rfl : s = _ := z; obtain rfl := int_of_isAll a; exact ⟨⟨abs_le.1 e.1, e.1.trans (by decide)⟩, fun j le => e.2 j (Nat.lt_succ_of_le le)⟩) | (shows; exact row_shows (axes := [(KL.Super.Axis.eighth, none)]) (by with_unfolding_all rfl) ⟨nofun, rfl, fun _ => rfl⟩)
include K hi
theorem Known.sums : let s x := w (i + 1) (key x) [0]; (s "layer" = s "state_space" + s "through" ∧ s "state_space" = s "narrow" + s "wide" ∧ s "layer" = s "attention" + s "experts" ∧ s "experts" = s "two_bytes" + s "three_bytes") ∧
    ∀ x ∈ ["state_space", "through", "attention", "experts", "wide", "narrow", "two_bytes", "three_bytes"], 0 ≤ s x ∧ s x ≤ 1 := by
  have h : ∀ q ∈ KL.Super.Hybrid.family.parts, w (i + 1) (key q.1) [0] = (q.2.map fun x => w (i + 1) (key x) [0]).sum ∧ ∀ x ∈ q.2, w (i + 1) (key x) [0] = 0 ∨ w (i + 1) (key x) [0] = 1 := K.tidy.parts i hi
  simp only [KL.Super.Hybrid.family, List.forall_mem_cons, List.map, List.sum_cons, List.sum_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h ⊢; omega
include even
theorem second_shows (up : w (i + 1) (key "layer") [0] = 1) : Sh o (second (kit D) (i + 1)) (last Depth.far Z (width w) w (i + 1)).written := by
  have ow := K.own D; have s := K.sums hi; simp only [List.forall_mem_cons] at s ow; have no (_ : True) : Shuts w "" 0 [] := nofun
  unfold last; dsimp only; split <;> rename_i a
  · replace a := of_decide_eq_true a; have x := K.live hi 3 a; have y := K.live hi 4 a; have c := closes_shows (D := D) (X := X) (σ := σ) even (.tail _ (.tail _ (.head _))) a
    have b (_ : True) : Shuts w "super" (i + 1) ["two_bytes", "three_bytes"] := List.forall_mem_cons.2 ⟨show w (i + 1) (key _) [0] = 0 by omega, List.forall_mem_singleton.2 (show w (i + 1) (key _) [0] = 0 by omega)⟩
    refine left_shows a ?_ (show w (i + 1) (key _) [0] = 0 by omega) (.inr (by still b)); shows
    · exact count_shows (by simp [ow]) (by simp [ow, ← x, ← y, mul_comm]) (by simp)
    · exact count_shows (by simp [ow]) (by simp [ow, ← y]) (by simp)
    · unfold blockwise; cases Depth.far <;> exact .atom
    exacts [(c _).1, (c _).2]
  replace a := (K.bits hi 2 (by decide) up).1 fun z => a (decide_eq_true z); have c := closes_shows (D := D) (X := X) (σ := σ) even (.tail _ (.tail _ (.tail _ (.head _)))) a
  have x := K.live hi 5 a; have y := K.live hi 6 a; have z := K.live hi 7 a; have v := K.live hi 8 a; change w _ (key "experts") _ = 1 at a
  have each {o k least most} (e : spotAt (kit D) (at' (i + 1) k) = some { layer := 256 + (i + 1), keys := [k], least, most, axes := [(Nemotron.Axis.home, none) :: Levers.masked (own (kit D) 6)], under := [(i + 1, key "experts")] }) :
      Sh o (arrayed (kit D) (at' (i + 1) k)) (Eval.array (8 * (Z.expert + 1)) fun e => w (256 + (i + 1)) k [e / (Z.expert + 1), e % (Z.expert + 1)]) := row_shows e (by simp [ow, Levers.masked, real, digits, ← y]) (by simp [First, ow, Spot.counted, Spot.masks, Levers.masked, List.eraseDupsBy, List.eraseDupsBy.loop])
  refine right_shows a ?_ (show w (i + 1) (key _) [0] = 0 by omega) (.inr (by still no)); shows
  · exact count_shows (by simp [ow]) (by simp [ow, ← y]) (by simp)
  · have e : (counting 1 (own (kit D) 5)).most = Depth.picks.1 := by
      have := K.parted; simp only [ow, counting, lying]; revert this; unfold Depth.picks Depth.parted; split <;> simp_all
    rw [← e]; exact count_shows (by simp [ow]) (by simp [ow, ← x]) (by simp)
  · exact each (by with_unfolding_all rfl)
  · exact each (by with_unfolding_all rfl)
  · shows
    · exact count_shows (by simp [ow]) (by simp [ow, ← z]) (by simp)
    · generalize Dsl.Value.node "MLP" _ = u; show Sh _ _ (ite (decide _ = true) ..); split <;> rename_i b <;> rw [decide_eq_true_eq] at b
      exacts [right_shows b .atom (show w (i + 1) (key _) [0] = 0 by omega) (.inr atom_still), left_shows (show w (i + 1) (key _) [0] = 1 by omega) .atom (show w (i + 1) (key _) [0] = 0 by omega) (.inr atom_still)]
    · exact hidden_shows
  · shows
    · exact count_shows (by simp [ow]) (by simp [ow, ← v]) (by simp)
    · exact row_shows (axes := Levers.masked [wide]) (by with_unfolding_all rfl) ⟨List.forall_mem_singleton.2 (K.kept 0 (by decide)), (mul_one _).symm, fun _ => rfl⟩
  exacts [(c _).1, (c _).2]
theorem mixer_shows (up : w (i + 1) (key "state_space") [0] = 1) (eight : Depth.far → Z.group = 7) (eps : w 0 "model/super/group_epsilon" [0] = Z.least) (homes : ∀ x h, X.roles.lookup x = some (.home h) → h ∈ ["groups"]) :
    Sh o (mixer (kit D) (i + 1)) (first Depth.far Z (width w) w (i + 1)).written := by
  have x := K.live hi 1 up; have y := K.live hi 2 up; have ow := K.own D; have s := K.sums hi; simp only [List.forall_mem_cons] at s ow; have no (_ : True) : Shuts w "" 0 [] := nofun
  have by' {o u v} (f : Bool → Dsl.Value) (p : w (i + 1) (key "wide") [0] = 1 → Sh o u (f true)) (q : w (i + 1) (key "narrow") [0] = 1 → Sh o v (f false)) (k : Still (tools D) w True u) (l : Still (tools D) w True v) :
      Sh o (byFormat (i + 1) u v) (f (KL.Super.Hybrid.lit w (i + 1) "wide")) := by
    cases e : KL.Super.Hybrid.lit w (i + 1) "wide"
    exacts [have := of_decide_eq_false e; right_shows (show w (i + 1) (key _) [0] = 1 by omega) (q (by omega)) (show w (i + 1) (key _) [0] = 0 by omega) (.inr k), have := of_decide_eq_true e; left_shows this (p this) (show w (i + 1) (key _) [0] = 0 by omega) (.inr l)]
  have fst {k least most more under n ts} (g : List.lookup "groups" ts = some (.int (Z.group + 1 : ℕ))) : First w σ (.node n ts) { layer := 256 + (i + 1), keys := [k], least, most, axes := [Levers.masked (own (kit D) 1 ++ own (kit D) 2) more], under } (.outer "groups") :=
    (first_by (a := lying 1) (b := lying 2) (by simp [ow, Spot.counted, Spot.masks, Levers.masked, List.filterMap_map, Function.comp_def]; with_unfolding_all rfl)).2 (g.trans (congrArg (fun n : ℕ => some (Dsl.Value.int n)) (x.trans (Nat.div_one _).symm)))
  have each {k least most n ts} (e : spotAt (kit D) (at' (i + 1) k) = some { layer := 256 + (i + 1), keys := [k], least, most, axes := [Levers.masked (own (kit D) 1 ++ own (kit D) 2)], under := [(i + 1, key "state_space")] }) (g : List.lookup "groups" ts = some (.int (Z.group + 1 : ℕ))) :
      Sh (.node n ts) (pinned (kit D) (at' (i + 1) k) (some (.outer "groups"))) (Eval.array ((Z.group + 1) * (Z.head + 1)) fun e => w (256 + (i + 1)) k [e / (Z.head + 1), e % (Z.head + 1)]) := row_shows e (by simp [ow, Levers.masked, real, digits, ← x, ← y]) (fst g)
  suffices h : ∀ g s, (∀ o, Sh o g (.int (Z.group + 1 : ℕ))) → (∀ o, Sh o s (.word (if Depth.far then "extended" else "standard"))) → Sh o (mixes (kit D) (i + 1) g s) (first Depth.far Z (width w) w (i + 1)).written by
    unfold mixer; split <;> rename_i f
    exacts [h _ _ (fun _ => eight f ▸ .atom) fun _ => if_pos f ▸ .atom, h _ _ (fun _ => count_shows (by simp [ow]) (by simp [ow, ← x]) (by simp)) fun _ => if_neg f ▸ .atom]
  intro g s hg hs; shows
  · exact count_shows (by simp [ow]) (by simp [ow, ← x, ← y]) (by simp)
  · exact hg _
  · exact by' (fun h => .word (if h then "high" else "low")) (fun _ => .atom) (fun _ => .atom) atom_still atom_still
  · exact each (by with_unfolding_all rfl) rfl
  · refine row_shows (axes := Levers.masked (own (kit D) 1 ++ own (kit D) 2) [⟨63, 10⟩]) (by with_unfolding_all rfl) ?_ (fst rfl)
    simp [ow, Levers.masked, real, digits, ← x, ← y, Nat.div_div_eq_div_mul, Nat.mod_mul_right_div_self, mul_comm, mul_left_comm]
  · exact each (by with_unfolding_all rfl) rfl
  · exact .once (fun x h r n => absurd (List.mem_singleton.1 (homes x h r)) n) (one_shows (i := 0) (key := "model/super/group_epsilon") (bits := 33) (least := 2 ^ 20) rfl eps)
  · exact hs _
  · exact by' (fun h => .int (w (256 + (i + 1)) (KL.Super.Mamba.last h ++ "_keep") [0])) (fun a => (closes_shows even (.tail _ (.head _)) a _).1) (fun a => (closes_shows even (.head _) a _).1) pinned_still pinned_still
  · exact by' (fun h => rmsNormText (Eval.array 8 fun c => w (256 + (i + 1)) (KL.Super.Mamba.last h ++ "_least") [c])) (fun a => (closes_shows even (.tail _ (.head _)) a _).2) (fun a => (closes_shows even (.head _) a _).2) (by still no) (by still no)
omit K hi even
/-- **The lines of a member.** -/
theorem patched {spec : Dsl.Spec} {lines N parts family} (s : fulfilled D) (p : Depth.parted) (has : Depth.super) (tidy : Narrow.tidy (tools D) (hosts D) spec.families) (made : compile D spec = .ok lines)
    (H : Housed D .super (opened Depth.context) N parts w) (mem : family ∈ spec.families) (is : N.Instantiates family) : Patched D lines w := by
  have h := H.format.1; have on := H.lit; have c := (near_suited s).1; have f := near_format s h; have ok := (of_decide_eq_true c).2.1; obtain ⟨G, C⟩ := chosen ok f.1
  have m : Menu.super ∈ nearby D := mem_nearby.2 (.inl ⟨p, .inr (.inl ⟨has, rfl⟩)⟩)
  obtain rfl := (C.others _ m).resolve_right fun z => by cases on.symm.trans z
  obtain ⟨Z, y, S, e⟩ : ∃ Z y, Shows w Z y ∧ opened Depth.context w = read Depth.far Z y tokens Depth.context w := by
    unfold opened; cases u : Depth.far
    · exact ⟨_, _, shows_near c p, by simp only [Says.Menu.view, p, if_true, Bool.false_eq_true, if_false]⟩
    · obtain ⟨x, -, k, -⟩ := reached.cells (fulfilled.far s u).1; exact ⟨_, _, @shows_far _ w (Reach.dealOf farthest) _ k, rfl⟩
  have K : Known w Z := ⟨p, C.tidy _ m, fun j hj => kept_of ok f.1 (by
    cases j; exacts [.head _, .tail _ (.tail _ (List.mem_flatMap.2 ⟨0, by simp, List.mem_flatMap.2 ⟨_, m, (lying_mem (List.mem_range'_1.2 (by omega))).1⟩⟩))]), S.sizes⟩
  have few : Z.group = sized w 1 - 1 ∧ sized w 1 ≤ 8 := ⟨(List.cons.inj S.sizes).1, KL.Super.Hybrid.live_le _⟩
  have deep := C.deep; have val i (hi : i < layers) : w (i + 1) (key "layer") [0] = if i < depth w then 1 else 0 := deep.2 (i + 1) hi
  have q := ((of_decide_eq_true c).2.2.2.2.2.2.2.1 p).2; have m' := m; have E := KL.Super.Hybrid.exact_of (Allow.HybridFormat.tidy_seen q K.tidy) (f.2 _ m)
  have see k (u : k ∈ plainKeys := by simp) (i) : Allow.HybridFormat.seen w i k = w i k := (shows_near c p).plain k u i
  have sw k (u : k ∈ ["family", "narrow", "wide", "attention", "experts"]) (i) : Allow.HybridFormat.seen w i (key k) [0] = w i (key k) [0] := (on_seen q.1 (by revert k; exact of_decide_eq_true (by computes)) i).trans (on_seen q.2 (by revert k; exact of_decide_eq_true (by computes)) i)
  have even i (hi : i < layers) : Even w (i + 1) := by
    have R k (n : ℤ) (m : (k, [8], -n, n) ∈ Conditions.Hybrid.ranges) (u : k ∈ plainKeys) : |w (256 + (i + 1)) k [0]| ≤ n := see k u _ ▸ abs_le.2 (((Allow.HybridFormat.allows q K.tidy (f.2 _ m')).2.2.2 i hi).1 _ _ _ _ m [0] (by simp))
    obtain ⟨-, L2, L3, L4, L5⟩ := E.live i hi; unfold KL.Super.Hybrid.Alike at *; simp (disch := simp) only [see, sw] at L2 L3 L4 L5; simp only [List.forall_mem_cons]
    exact ⟨(⟨R _ _ (by decide +kernel) (by simp), L2 · |>.2⟩), (⟨R _ _ (by decide +kernel) (by simp), L3 · |>.2⟩), (⟨R _ _ (by decide +kernel) (by simp), L4 · |>.2⟩), (⟨R _ _ (by decide +kernel) (by simp), L5 · |>.2⟩), nofun⟩
  have n := E.numbers; have least := (E.family ((sw _ (.head _) 0).trans on)).2; simp only [List.forall_mem_cons, String.reduceAppend, see "model/super/group_epsilon", see "model/super/start_epsilon/low"] at n least
  obtain ⟨⟨scheme, -⟩, σ, a, b, -⟩ := H.admitted (fun _ => rfl) _ is; obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mem
  refine patched_of (who := .super) (σ := σ) (n := depth w) tidy made has (List.mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨j.succ_pos, List.getElem?_eq_getElem lt⟩ : (_, j + 1) ∈ _) scheme ?_ H.others H.tiny
  rw [e] at a b; simp only [Hybrid.read, List.map_map, Function.comp_def, List.length_map, List.length_range] at a b; change AdmitsLayers _ _ (List.map (fun i => Dsl.Value.list (List.map Block.written _)) _) at a; simp only [S.written (by omega)] at a
  refine host_shows on val (fun i hi z => place_still fun _ => ?_) (layers_meet a fun i lt => ?_) b ?_
  · have := K.sums hi; have v := val i hi; rw [if_neg z] at v; change ∀ k ∈ _, w (i + 1) (key k) [0] = 0; simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at this ⊢; omega
  · have hi := lt.trans_le deep.1; have up := (val i hi).trans (if_pos lt); have l {X o} := second_shows (D := D) (X := X) (σ := σ) (o := o) K hi (even i hi) up; have r := K.sums hi; simp only [List.forall_mem_cons] at r
    unfold layer; split <;> rename_i a <;> rw [KL.Super.Hybrid.lit, decide_eq_true_eq] at a
    · exact right_shows a (list_shows (.cons l .nil) (by unfold last; dsimp only; split <;> exact ⟨_, _, rfl⟩)) (show w (i + 1) (key _) [0] = 0 by omega) (.inl (by computes))
    replace a : w (i + 1) (key "state_space") [0] = 1 := by omega
    refine left_shows a (list_shows (.cons (mixer_shows K hi (even i hi) a (fun u => ?_) (by rw [S.least]; omega) fun _ _ => role_home) (.cons l .nil)) ⟨_, _, rfl⟩) (show w (i + 1) (key _) [0] = 0 by omega) (.inl (by computes))
    have := ((further_of s u h).1.2 has i hi a 7 le_rfl).symm.trans ((K.kept 1 (by decide)).runs.2 7 le_rfl); unfold sized at few; split_ifs at this <;> omega
  refine List.forall_mem_append.2 ⟨ends_show H.format (K.kept 0 (by decide)) K.tidy.width.2 ⟨rfl, rfl, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨_, rfl, ?_⟩, List.forall_mem_singleton.2 ⟨_, rfl, ?_⟩⟩⟩ <;> shows
  · shows; refine one_shows (i := 0) (key := "model/super/start_epsilon") (bits := 69) (least := 0) rfl ?_
    simp only [Eval.Hybrid.ends, firstLeast, S.plain _ (show "model/super/start_epsilon/low" ∈ _ by simp), S.plain _ (show "model/super/start_epsilon/high" ∈ _ by simp), String.reduceAppend]; rw [if_neg (by decide)]; omega
  · exact gain_shows
end KL.Menu.Views.Super
