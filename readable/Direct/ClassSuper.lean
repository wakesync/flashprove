-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The format of the hybrid family is that of its rules. -/
import Direct.SuperSeats
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function KL.Spec
open KL (Var Env Ok)
open KL.Menu (Depth)
open Format (limbsFor)
local notation "𝔽" => Direct.F
variable [Setting] [Depth]
namespace Super
open KL.Super.Hybrid
variable [Fact Sane] [M : Outline] [Stating] [B : Hybrid.Bounds] {g i : ℕ} {H : Tabs 𝔽 → Tensors → Prop} {weight : String → Atom.V} {c : Scene} {key : String}
theorem either {β} {p : Prop} [Decidable p] {m m' : GV β} {N : Knows} {R} {C D : KL.Spec.World → Prop} (h : p → Adds N m R fun z => C z ∧ D z) (h' : Adds N m' R D) :
    Adds N (if p then m else m') R fun z => (p → C z) ∧ D z := by
  split; exacts [(h ‹_›).congr (by simp [*]), h'.congr (by simp [*])]
theorem sized_of {A us} (z : c.Sizes A us) (k : ∀ v ∈ A, v.copy = 0) : Sized A := ⟨fun v a m b => by
  obtain ⟨u, -, h, x, rfl⟩ := z.iff.1 ⟨v, a, rfl, b⟩; exact (congrArg Axis.size x).symm ▸ c.valid.fits u h, k⟩
theorem flag_sees {s : String × Nm} (h : Flag s) (N : c.N = knows H []) {name} (e : name = s.1) :
    Makes (isOn.V name) (Sees c · [] [] fun W => (KL.Spec.Ex.leaf s.2 [.num 0]).val W) := e ▸ makes_isOn.mono fun _ k => k.sees fun _ _ n e _ => h.val (N ▸ n) e
section
variable [Z : Shape] (n : Near g i) (k : Checked g i) (wd : Weighed H weight i "super" "" (256 + (i + 1)) (superWeights s!"layer{i}") superBits)
local notation "named" key => weight s!"{s!"layer{i}"}/{"super"}/{key}"
include wd in
theorem Sits.weighs (N : c.N = knows H []) (s : Sits i key c.toGating) : Weighs c.N (named key) s!"{s!"layer{i}"}/{"super"}/{key}" (superBits key) (laid i key)
    ⟨.weight, 256 + (i + 1), key⟩ ((entry i key).2.1.map bare) := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true s.2).1
  have := wd _ (mem_of_lookup e); simp only [String.empty_append] at this
  rw [N, laid, entry, e]; exact this
include wd in
theorem Sits.seen (N : c.N = knows H []) (s : Sits i key c.toGating) : Seen c (i + 1) key (named key) (laid i key) (marks key) :=
  Super.seen (s.weighs wd N) (of_decide_eq_true s.2).2 s.1
include n k wd
theorem states : Says (knows H []) (Hybrid.format.V s!"layer{i}" (superLines weight i)) fun W => ∀ p ∈ parts (i + 1), p.group.Some [] W := by
  obtain ⟨⟨plain, lined, tapped⟩, ⟨scale, skip, e1, e2⟩, ⟨e3, e4, limbed⟩, k⟩ := k
  obtain ⟨o1, o2, o3, o4, -⟩ := of_decide_eq_true k
  have nil {θ W} (b : knows H [] θ W) : (Part.group {}).Some [] W := ⟨W, ⟨b.1, rfl⟩, none_hold, nofun⟩
  let C key W := ∀ j ∈ [0, 1, 2, 3], (part (i + 1) key j).group.Some [] W
  have tb : superLines weight i = table.map fun x => (x.1, (named x.1), x.2) := by same_terms
  have l1 : ((superLines weight i).lookup "shared_down_scale").get!.1 = named "shared_down_scale" := by same_terms
  have l2 : ((superLines weight i).lookup "floor").get!.1 = named "floor" := by same_terms
  have l3 : ((superLines weight i).lookup "skip").get!.1 = named "skip" := by same_terms
  simp only [Hybrid.format.V, l1, l2, l3]
  refine ((Adds.forIn (C := fun x => C x.1) (tb ▸ List.forall_mem_map.2 fun ⟨key, m⟩ mem => ?_)).next (D := (floors (i + 1)).group.Some []) ?_).congr fun θ W _ => ?_
  · obtain ⟨s, G, t⟩ := plain ("floor", 3) (by simp [table]); obtain ⟨⟨t, u⟩, -⟩ := of_decide_eq_true t
    have h := s.seen (key := "floor") (c := n.scene H t (n.flag u)) wd rfl
    rw [h.bordered.2.1]; dsimp only at G; rw [e3] at G
    exact floor rfl h (e1 ▸ e2 ▸ skip.seen wd rfl) e3 (e4 ▸ G) limbed fun _ => .pure trivial
  · rw [tb, parts, List.forall_mem_map, List.forall_mem_map]
    refine ⟨fun h y m => (List.mem_cons.1 (o1 m)).elim (· ▸ h.2) fun m => ?_, fun h => ⟨fun x m j u => h (x.1, j) (o2 (.tail _ (List.mem_product.2 ⟨List.mem_map_of_mem m, u⟩))), h _ (o2 (.head _))⟩⟩
    obtain ⟨a, b⟩ := List.mem_product.1 m; obtain ⟨x, a, e⟩ := List.mem_map.1 a; exact e ▸ h.1 x a _ b
  obtain ⟨s, G, t⟩ := plain _ mem; obtain ⟨⟨t, u⟩, ⟨r1, r2⟩, r3, some, keep⟩ := of_decide_eq_true t
  dsimp only at *
  let c := n.scene H t (n.flag u)
  have N : c.N = knows H [] := rfl
  have h := s.seen (c := c) wd N
  have lined (x : (short 0 key).isSome) := lined (key, m) (o3 ▸ List.mem_filter.2 ⟨mem, x⟩)
  rw [h.bordered.2.1, show List.rtake _ = List.rtake (bare (laid i key)) from congrArg _ h.bordered.1.1]
  have sw : c.has (999, 1) := List.all_eq_true.1 (of_decide_eq_true G.2).1 _ (.head _)
  let P j := (part (i + 1) key j).group.Some []
  refine Adds.congr (.next (some_of (((s.weighs wd N).inRange _ _ _ (of_decide_eq_true s.2).2 s.1 ((range_eq.resolve_right (not_not.2 r1)).trans r2) (by omega)).congr fun θ W o => h.range G o r3))
    (.when (C := P 1) (fun x => ?_) (.next (.forIn (C := fun _ => P 2) fun x y => ?_) (either (C := P 2) (fun x => ?_)
      (.next (.forIn (C := fun _ => P 3) fun x y => ?_) (.pure rfl)))))) fun θ W o => ?_
  · obtain ⟨a, b, d⟩ := keep x
    exact (some_of (h.keep G a b d rfl)).congr fun _ _ _ => by rw [show P 1 = (Part.group (ite ..)).Some [] from rfl, if_pos x]
  · replace y := Option.mem_toList.1 y
    obtain ⟨⟨a, sp, G'⟩, ⟨sp', z⟩, sc, t⟩ := lined (some.1 (.inl (Option.isSome_of_mem y)))
    obtain ⟨⟨sub, cov⟩, ⟨off, copy⟩, cap⟩ := of_decide_eq_true t
    have ne : key ≠ "up" := by rintro rfl; simp [y] at o4
    simp only [y, Option.getD_some, if_neg ne] at sp sp' z copy cap
    generalize (short (i + 1) key).getD _ = q at *
    have Y : Sees c (if key = "shared_down" then ↑(named "shared_down_scale") else 1) (scaled key) (scaled key) fun W =>
        (if key = "shared_down" then leaf (i + 1) "shared_down_scale" else 1).val W := by
      unfold scaled; split; exacts [by subst key; exact (scale.seen wd N).sees, .ofNat]
    refine .made (makes_entries (sized_of (c := c) z copy)) fun _ E => (Adds.congr (h.bound (shortRoom (i + 1) key q.2) N (Sees.natCast.sub
      ((((E.sees fun _ _ o _ => sp'.count z o).mul (h.squares sp sub)).mul Y).mul Y)) cov G' (cap ne).2 (fun θ W o e he => ?_) (.pure rfl)) fun _ _ _ => ?_)
    · simp only [shortRoom, (cap ne).1, sc, Cutting.read_sub, Cutting.read_mul, Cutting.read_num, Ex.val_sub, Ex.val_mul, Ex.val_num]
      split; · simp [leaf, Cutting.read_leaf, Cutting.ex]
      split; swap; · simp
      obtain z | z := (c.right θ W o).bit (999, 1) e he sw <;> rw [show (Cutting.read [] _ ((seat i key).ex (999, 1))).val W e = _ from z]; swap; · simp
      rw [Spans.val (c := c) sp he, summed_congr (h := fun _ => 0 * 0) he fun e' p _ => ?_, summed_mul]; · simp
      have := (h.dead θ W o).2 e' p fun l => zero_ne_one (z.symm.trans (opens (c := c) off l _ (.head _) sw))
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_left this _)
    · rw [and_true, show P 2 = (Part.group (Option.elim ..)).Some [] from rfl, a]; rfl
  · subst x
    obtain ⟨⟨-, sp, G'⟩, -, -, t⟩ := lined rfl; obtain ⟨⟨sub, cov⟩, -⟩ := of_decide_eq_true t
    have e : short (i + 1) "up" = _ := if_pos rfl
    simp only [scaled, String.reduceEq, if_false, if_true, List.append_nil, e, Option.getD_some] at sp G' cov
    simp only [show P 2 = (Part.group (Option.elim ..)).Some [] from rfl, e, Option.elim]
    refine .made (flag_sees (n.flag (kind := "two_bytes") (by decide)) N (by simp [switchAt, toString, String.append_assoc])) fun _ a =>
      .made (flag_sees (n.flag (kind := "three_bytes") (by decide)) N (by simp [switchAt, toString, String.append_assoc])) fun _ b => ?_
    have S := ((a.mul ((Sees.ofNat (k := 979)).pow (k := 2))).add (b.mul ((Sees.ofNat (k := 845)).pow (k := 2)))).sub (h.squares sp sub)
    simp only [List.nil_append, List.filter_nil] at S; rw [← List.append_nil (List.filter ..)] at cov
    refine h.bound (shortRoom (i + 1) "up" _) N S cov G' (by decide +kernel : _ = 4) (fun θ W o e he => ?_)
        (.next (.forIn (by simp [List.lookup])) (.pure rfl))
    simp [shortRoom, switch, KL.Menu.word, switchAt, Cutting.read_leaf, Cutting.ex, Ex.sums]
  · replace y := Option.mem_toList.1 y
    have m := mem_of_lookup y
    obtain ⟨a, b, d, G'⟩ := tapped key (by simp at m ⊢; exact m.imp And.left And.left)
    exact Adds.congr (h.taps G N a (by simp at m; omega) b d G' fun _ => .pure rfl) fun _ _ _ => by
      rw [show P 3 = (Part.group (Option.elim ..)).Some [] from rfl, y]; rfl
  · have a : ¬key.endsWith "_keep" → P 1 W := fun x => by rw [show P 1 = (Part.group (ite ..)).Some [] from rfl, if_neg x]; exact nil o
    have b : Hybrid.longestLine.lookup key = none → key ≠ "up" → P 2 W := fun x y => by
      have : short (i + 1) key = none := by
        have := mt some.2 (by simp [x, y]); unfold short at this ⊢; split_ifs at this ⊢ <;> simp_all
      rw [show P 2 = (Part.group (Option.elim ..)).Some [] from rfl, this]; exact nil o
    have d : [("x_taps", (30400 : ℤ)), ("bc_taps", 30720)].lookup key = none → P 3 W := fun x => by
      rw [show P 3 = (Part.group (Option.elim ..)).Some [] from rfl, x]; exact nil o
    show P 0 W ∧ _ ↔ ∀ j ∈ _, P j W
    generalize Hybrid.longestLine.lookup key = x, List.lookup key _ = y at b d ⊢
    clear_value P; clear * - a b d
    cases x <;> cases y <;> simp at b d ⊢ <;> tauto
end
theorem plain_met {p : Part} {W} (k : p.K = Once.unmasked) (b : p.core.bits = []) :
    p.group.Met W ↔ p.core.Hold W ∧ ∀ q ∈ p.rooms, ∀ e, Ok e → Spelled q.limbs (q.a.val W e) := by
  rw [Group.Met, Part.group, k, List.forall_mem_map]
  refine and_congr (unmasked_iff (P := []) b).symm (forall₄_congr fun q _ e _ => ?_)
  rw [show (Cutting.ask [] _ q).a = q.a from sums_unmasked _]
  exact imp_iff_right (by simp [Ajar, Cutting.ask, Cutting.gates, Once.unmasked, Masks.find, Cutting.ex])
theorem zeros_hold {l v W} : Rules.Hold { zero := l, within := v } W ↔ (∀ a ∈ l, ∀ e, Ok e → (a.val W e : 𝔽) = 0) ∧ ∀ q ∈ v, Rules.Hold { within := [q] } W :=
  ⟨fun h => ⟨fun a m e he => Cutting.cast_nil.1 ((h e he).zero a m), fun q m => within_iff.2 fun e he => (h e he).within q m⟩,
    fun h e he => ⟨fun a m => Cutting.cast_nil.2 (h.1 a m e he), nofun, fun q m => within_iff.1 (h.2 q m) e he⟩⟩
theorem tight_nil {a zs} : Tight c a [] zs := fun _ _ _ _ _ _ _ => .inl nofun
theorem count_val {v A θ W e} (s : (v, bare A) ∈ c.D) (z : c.Sizes A [(v.name, 0)]) (has : c.has (v.name, 0)) (n : c.N θ W) (he : Ok e) :
    counted A = (KL.Spec.Ex.sum v (c.ex (v.name, 0))).val W e := by
  rw [counted_val (E := [(v, bare A)]) (by simpa) (by simp [Dict.axes]) (by simpa [Dict.axes] using (List.nodup_flatMap.1 c.valid.dict.nodup).1 _ s) z
    (List.forall_mem_singleton.2 ⟨has, _, s, rfl⟩) n he]
  simp [summed, Gating.gate]
variable [R : Menu.Reach] {x} (r : Ready H weight x)
include r
theorem near (lt : i < KL.Menu.layers) : (Depth.grain = 256 ∨ Depth.grain = 384) ∧ Depth.picks = (24, 24) ∧ Near Depth.grain i ∧ B = @superBounds _ (sample Depth.grain) := by
  obtain ⟨_, _, _, -, u⟩ := r.sizes
  have a : @Depth.grain (sample Depth.grain) = Depth.grain := by rcases u.grain with e | e <;> rw [e] <;> rfl
  exact ⟨u.grain, u.picks, ⟨r.filing, by unfold modelMasks; rw [a, u.picks]; rfl, lt⟩, r.bounds.trans (by unfold superBounds; rw [a, u.picks]; rfl)⟩
end Super
open Super
def SuperStart : Tensors → Prop := Somewhere [] (@starting (sized Depth.grain)).group.Met
def SuperLayer (i : ℕ) (w : Tensors) : Prop := ∀ p ∈ @Super.parts (i + 1) (sized Depth.grain), Somewhere [] p.group.Met w
def SuperSwitches (i : ℕ) : Tensors → Prop := Somewhere [] (@Super.counting (i + 1) Depth.far (sized Depth.grain)).group.Met
theorem some_where {g : Group} {W} : g.Some [] W ↔ Somewhere [] g.Met W.weights := exists_congr fun _ => and_assoc
variable [Fact Sane] [M : Outline] [Stating] [R : Menu.Reach] [B : Hybrid.Bounds] {c i H weight} (r : Ready H weight c) {θ W} (k : knows H [] θ W)
  (lt : i < KL.Menu.layers) {a : Tensor.V}
include r
theorem states_superStart (h : Lone a (counted Model.channels)) : States H (superEnds.V a) SuperStart := by
  obtain ⟨hg, -, n, e⟩ := near r KL.Menu.layers_le.1; obtain ⟨t, s, p, m, -⟩ := r.sizes; subst e m; let _ := outlined t s p; let _ := @superBounds _ (sample Depth.grain); let _ := sized Depth.grain
  let c := n.scene H (of_decide_eq_true (@checked _ _ 0 _ hg t s p).2.2.2).2.2.2.2 n.family
  have word {key} {W : KL.Spec.World} (k : Told W.weights) (m : key ∈ startWords.map (·.1)) := k.model (key := "model/super/" ++ key) (r := .flat ("model/super/" ++ key) [1])
    (by simp [startWords] at m; rcases m with rfl | rfl | rfl | rfl <;> simp [modelReadings, modelNumbers])
  have one key (m : key ∈ startWords.map (·.1)) le : Makes (fitted.V ("model/super/" ++ key) []) (Sees c · [] [] fun W => (KL.Super.Hybrid.number key).val W) :=
    makes_number.mono fun _ y => y.sees fun _ _ o e _ => (word o.2.1 m).1.one le e
  have lit := flag_sees (c := c) n.family rfl rfl
  have A := h.sees (c := c) fun _ _ o _ => count_val (c := c) (v := ⟨8191, 6⟩) (.head _) rfl rfl o
  refine Adds.congr (some_of (Adds.congr (Adds.made (one "start_count" (by decide) (by decide +kernel)) fun _ x => .next (.made lit fun _ y => .confined (os := []) (y.mul (x.sub A)) nofun rfl
    fun t => (Adds.zero (y.mul (x.sub A)) t).1) <| .made (one "group_epsilon" (by decide) (by decide +kernel)) fun _ x => .next (.made lit fun _ y =>
      .confined (os := []) (y.mul (x.sub Sees.ofNat.pow)) nofun rfl fun t => .spelled (y.mul (x.sub Sees.ofNat.pow)) t) <|
      .made (makes_entries (sized_of (c := c) (us := [(23, 0)]) rfl (List.forall_mem_singleton.2 rfl))) fun _ y => .spelled (Sees.natCast.sub
        (y.sees fun _ _ o _ => count_val (c := c) (v := ⟨23, 23⟩) (.tail _ (.tail _ (.tail _ (.head _)))) rfl rfl o)) tight_nil) fun θ W o => ?_)) fun _ _ _ => some_where
  rw [plain_met rfl rfl, starting, zeros_hold, and_iff_left (List.forall_mem_map.2 fun q m => have := word o.2.1 (List.mem_map_of_mem m)
    this.1.within (this.2 (by clear this; revert q; decide +kernel)) o.1.small (by clear this; revert q; decide +kernel) (by clear this; revert q; decide +kernel)),
    show (limbsFor (2 ^ 41 - 1)).size = 6 by decide +kernel, show Hybrid.Bounds.pick.size = 24 from rfl, show (limbsFor (24 : ℕ)).size = 1 by decide +kernel]
  simp only [List.forall_mem_cons, Gating.Open]
  unfold c; spell_out; simp [Ex.val, KL.Ints.atMost, sub_eq_add_neg]
include lt in
theorem states_hybrid : States H (Hybrid.format.V s!"layer{i}" (superLines weight i)) (SuperLayer i) := by
  obtain ⟨hg, -, n, e⟩ := near r lt; have w := r.bounds ▸ r.super i lt; obtain ⟨t, s, p, m, -⟩ := r.sizes; subst e m; let _ := outlined t s p; let _ := @superBounds _ (sample Depth.grain); let _ := sized Depth.grain
  exact (states (Z := sized _) n (checked _ i hg) w).congr fun _ _ _ => forall₂_congr fun _ _ => some_where
include lt in
theorem states_superSwitches : States H (Hybrid.switches.V s!"layer{i}" Depth.far) (SuperSwitches i) := by
  obtain ⟨hg, -, n, e⟩ := near r lt; obtain ⟨t, s, p, m, -⟩ := r.sizes; subst e m; let _ := outlined t s p; let _ := @superBounds _ (sample Depth.grain); let _ := sized Depth.grain
  let c := n.scene H (of_decide_eq_true (@checked _ _ i _ hg t s p).2.2.2).2.2.2.2 n.family
  have lit (kind : String) (m : kind ∈ ownKinds) : Makes (isOn.V (toString s!"layer{i}" ++ toString "/super/" ++ toString kind)) _ :=
    flag_sees (c := c) (n.flag m) rfl (by simp [switchAt, toString, show "/super/" = "/" ++ ("super" ++ "/") from rfl, -String.reduceAppend, String.append_assoc])
  have b : Bound (s!"layer{i}" ++ "/bytes") 3 := n.filing.layer i lt ("bytes", 3) (.head _)
  have s : [(KL.Super.Hybrid.piece, [Model.axis "byte" 3])] ⊆ c.D := List.cons_subset.2 ⟨.tail _ (.tail _ (.tail _ (.tail _ (.head _)))), nofun⟩
  have count v A s z has copy : Makes (entries.V A) (Sees c · [] [] _) := (makes_entries (sized_of z copy)).mono fun _ y => y.sees fun _ _ o _ => count_val (v := v) s z has o
  have two : Makes (entries.V [Model.axis "home" 8, boundedOf "expert" 64]) (Sees c · [] [] fun W e => 8 * (KL.Spec.Ex.sum ⟨63, 22⟩ (c.ex (22, 0))).val W e) :=
    (makes_entries (sized_of (c := c) (us := [(22, 0)]) (by rfl) (by simp [boundedOf, Model.axis]))).mono fun _ y => y.sees fun _ _ o _ he => by
      rw [Int.cast_mul, ← count_val (c := c) (v := ⟨63, 22⟩) (A := [boundedOf "expert" 64]) (.tail _ (.tail _ (.head _))) rfl rfl o he]; simp [counted, liveAt, Model.axis]
  have last := Adds.made (lit "experts" (by decide)) fun _ x => .made two fun _ y => .made (count ⟨23, 23⟩ [boundedOf "pick" 24] (.tail _ (.tail _ (.tail _ (.head _)))) rfl rfl
    (List.forall_mem_singleton.2 rfl)) fun _ z => Adds.spelled (most := 512) (x.mul (y.sub z)) tight_nil
  refine Adds.congr (some_of (.made makes_superByte ?_)) fun _ _ _ => some_where
  rintro _ rfl; refine .made (makes_liveOn b.sized) ?_; rintro _ ⟨y, rfl, Y⟩
  have Y := Sees.shown (f := fun W => (KL.Spec.Ex.leaf ⟨.weight, i + 1, "mask/bytes*"⟩ [.on [KL.Super.Hybrid.piece]]).val W) _ Y s .rfl fun θ W o η e m => by
    have := m.get (s (.head _)); have l : e KL.Super.Hybrid.piece < 3 := Nat.lt_succ_of_le (m.ok _)
    have v := (o.2.1.layer lt (key := "mask/bytes*") (r := .cycle ("mask/" ++ (s!"layer{i}" ++ "/bytes")) 1 3 1)
      (by simp [layerReadings, maskReadings, layerMasks, toString, String.append_assoc])).1 _ l
    refine ((congrArg _ (by simpa using this.symm : η (Model.axis "byte" 3) = _)).trans (b.live l)).trans ?_; simpa [Nat.mod_eq_of_lt l] using v.symm
  refine Adds.congr (Adds.made (lit _ (by decide)) fun _ x => .made (makes_marks (List.forall_mem_singleton.2 ⟨rfl, rfl⟩)) fun _ u => .made (lit _ (by decide)) fun _ z =>
    (Adds.zero ((Y.sub (x.mul (.shown (f := fun W => (KL.Ints.is ⟨2, 37⟩ 0 + KL.Ints.is ⟨2, 37⟩ 1).val W) _ u s .rfl fun _ _ _ η e m => by
      erw [show index _ η = e ⟨2, 37⟩ from (m.get (s (.head _))).symm]; simp [KL.Ints.is]; rcases e _ with _ | _ | _ <;> simp))).sub z)
      fun _ _ _ _ _ _ _ => .inl (opens (ls := []) rfl nofun)).1.next (either (fun _ => .made (lit _ (by decide)) fun _ x => .made (count ⟨7, 8⟩ [boundedOf "group" 8] (.tail _ (.head _)) rfl rfl
        (List.forall_mem_singleton.2 rfl)) fun _ y => (Adds.zero (x.mul (y.sub .natCast)) tight_nil).1.next last) last)) fun θ W o => ?_
  rw [plain_met rfl rfl, Super.counting, zeros_hold, show (limbsFor 512).size = 2 by decide +kernel]
  generalize Depth.far = far
  cases far <;> simp only [List.forall_mem_cons, Gating.Open, if_true, Bool.false_eq_true, if_false, List.map, List.append_nil, List.nil_append, List.cons_append,
    show c.has (KL.Super.Hybrid.piece.name, 0) = false from rfl] <;> unfold c <;> spell_out <;>
    simp [Ex.val, KL.Ints.atMost, sub_eq_add_neg, and_assoc, show Outline.cards = 8 from rfl]
include k in
theorem super_passes : let F := if Depth.far then @KL.Reach.super _ ⟨2⟩ else KL.Menu.super; let w := W.weights
    F.once.Passes F.onceData w ↔ SuperStart w ∧ ∀ i < KL.Menu.layers, SuperLayer i w ∧ SuperSwitches i w :=
  let ⟨hg, p, _⟩ := near r KL.Menu.layers_le.1
  (passes hg rfl p k.1).trans (and_congr some_where (forall₂_congr fun _ _ => List.forall_mem_cons.trans
    (and_comm.trans (and_congr (forall₂_congr fun _ _ => some_where) some_where))))
end Readable.Menu.Said
