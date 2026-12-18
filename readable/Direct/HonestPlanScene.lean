-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The scene of a run. -/
import Direct.HonestPlanRun
noncomputable section
open scoped Classical
namespace Readable.Direct.Rig
open KL Function
local notation "F" => ZMod prime
variable {R : Rig} {G : Ground prime} {σ σ' : Leaves F} {ρ ρ' : Coins F}
section
variable {a b : List Move}
theorem mem_ken {q} : q ∈ (R.ken a).leaves ↔ q ∈ Classical.epsilon R.Reads ++ R.fin.fixed ∧ q.1 ∈ R.shownAt a := by
  simp only [ken, List.mem_filter, decide_eq_true_eq]
theorem strings_congr {d : List ℕ × List (ℕ × ℕ × Made)} {r} (x : ∀ q ∈ d.2, σ q.1 = σ' q.1) (y : ∀ l, ∀ i < d.1.getD l 0, ρ (r, l) i = ρ' (r, l) i) :
    stringsFor d r σ ρ = stringsFor d r σ' ρ' := congrArg Classical.epsilon (funext fun _ => propext (and_congr_right' (and_congr
  (forall₂_congr fun q m => by rw [x q m]) (forall₃_congr fun l i m => by rw [y l i m]))))
theorem drawn_of {r : ℕ} {d} (h : (drawsOf a)[r]? = some d) : ∀ q ∈ d.2, q.1 ∈ drawn a := fun q m => by
  obtain ⟨x, w, t, y, rfl, -⟩ := draws_split h
  exact List.mem_flatMap.2 ⟨_, List.mem_append_right _ (.head _), List.mem_map_of_mem m⟩
theorem past (e : R.P.moves = a ++ b) (h : (R.ken a).Agree σ ρ σ' ρ') : R.P.Past a (R.scene σ ρ) (R.scene σ' ρ') := by
  have same i (m : i ∈ R.shownAt a) : (R.scene σ ρ).τ i = (R.scene σ' ρ').τ i :=
    funext fun l => if_ctx_congr .rfl (fun ⟨s, x, y⟩ => h.1 (i, s) (mem_ken.2 ⟨(mem_ken.1 x).1, m⟩) l y) fun _ => rfl
  refine ⟨same, fun r lt => ?_⟩
  have lt := draws_length ▸ lt
  have at' := List.getElem?_eq_getElem lt
  simp only [scene, show (drawsOf R.P.moves)[r]? = _ by rw [e, draws_append, List.getElem?_append_left lt, at'], Option.elim]
  refine strings_congr (fun q m => same _ (List.mem_append_right _ (drawn_shows (drawn_of at' q m)))) fun l i k => ?_
  refine h.2 ((r, l), _) (List.mem_flatMap.2 ⟨(_, r), List.mem_zipIdx_iff_getElem?.2 at', List.mem_map.2 ⟨(_, l), List.mem_zipIdx_iff_getElem?.2 ?_, rfl⟩⟩) i k
  rw [List.getD_eq_getElem?_getD] at k
  cases u : (drawsOf a)[r].1[l]? <;> simp_all
theorem scene_eq (h : (R.ken R.P.moves).Agree σ ρ σ' ρ') : R.scene σ ρ = R.scene σ' ρ' := by
  refine congrArg₂ Scene.mk h.cut.1 (funext fun r => ?_)
  by_cases lt : r < rounds R.P.moves; · exact (past (List.append_nil _).symm h).2 r lt
  simp only [List.getElem?_eq_none (draws_length.trans_le (not_lt.1 lt)), Option.elim]
theorem hid_congr (h : AgreeOn R.secrets σ σ') : R.hid σ = R.hid σ' := by
  simp only [AgreeOn, secrets, List.forall_mem_append, List.forall_mem_map, tapeKen] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h6⟩, h5⟩ := h
  have cell {s i n} (k : Cell.ok (n, s, i)) : σ (tapeId n s) [i] = σ' (tapeId n s) [i] := by
    have x : s ∈ List.range cellSlots := List.mem_range.2 (by unfold cellSlots; exact k.1)
    have y : In [i] [2 ^ 64 - 1] := .cons (Nat.le_sub_one_of_lt k.2) .nil
    cases n; exacts [h3 s x _ y, h4 s x _ y]
  have x : R.leaves σ = R.leaves σ' := funext fun i => by
    unfold leaves
    cases u : R.held.lookup i; swap; · exact clip_congr (h1 _ (mem_of_lookup u))
    cases v : R.wit.lookup i; exacts [rfl, clip_congr (h2 _ (mem_of_lookup v))]
  have y : R.number σ = R.number σ' := funext₂ fun s i => by
    unfold number
    cases u : (R.tails.lookup s).filter _; · exact if_ctx_congr .rfl cell fun _ => rfl
    obtain ⟨u, v⟩ := Option.filter_eq_some_iff.1 u
    have v := of_decide_eq_true v
    exact h5 _ (mem_of_lookup u) _ (.pair (Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))) (Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt v)))))
  unfold hid; congr 1
  funext ⟨n, s, i⟩; cases n; · simp [y]
  by_cases k : Cell.ok (true, s, i) <;> simp only [k, if_true, if_false, Bool.not_true, Bool.false_eq_true]
  split; exacts [by rw [h6 s (List.mem_range.2 (by unfold cellSlots; exact k.1)) _ (In.single (by omega))], by rw [cell k]]
theorem tossed_now {tosses} : (tossed G tosses a).now = rounds a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a m ih => rw [tossed_snoc, rounds_append, ← ih]; cases m <;> rfl
theorem tossed_later {tosses} : ∀ (b : List Move) (x : Tossed prime), let y := b.foldl (Tossed.step G tosses) x
    (∀ i ∉ drawn b, y.leaves i = x.leaves i) ∧ Ext x.now x.coins y.coins
  | [], _ => ⟨fun _ _ => rfl, .refl _ _⟩
  | m :: b, x => by
    obtain ⟨u, v⟩ := tossed_later b (x.step G tosses m)
    refine ⟨fun i k => (u i fun e => k (List.mem_append_right _ e)).trans ?_, fun k lt => (v k (lt.trans_le (by cases m <;> simp [Tossed.step]))).trans (x.ext m k lt)⟩
    cases m <;> first | rfl | exact make_old fun e => k (List.mem_append_left _ e)
theorem made_plain {x : Made} (h : ¬x matches .matrix ..) (g y) : x.val (p := prime) g y = x.val 0 y := by cases x <;> first | rfl | simp at h
theorem ghost_clip (g : Ghost) : clip g.shape (g.val σ) = g.val σ := by cases g <;> exact clip_clip _ _
end
variable (ok : R.Ok)
include ok
theorem fin_now : R.fin.now = rounds R.P.moves ∧ (drawsOf R.P.moves).length = rounds R.P.moves := by
  obtain ⟨t, e, -, u, -⟩ := ok.tail
  exact ⟨by rw [ok.whole.1.now, ok.now, e, rounds_append, u]; simp, draws_length⟩
theorem fin_shown {i} : i ∈ R.fin.shown ↔ i ∈ R.shownAt R.P.moves := by
  obtain ⟨t, e, u, -⟩ := ok.tail
  refine ⟨fun h => ?_, (ok.shown ·)⟩
  have := ok.whole.1.only h
  rwa [e, List.flatMap_append, u, List.append_nil, ← ok.play.1] at this
theorem scene_in {i s l} (shown : i ∈ R.fin.shown) (m : (i, s) ∈ R.fin.fixed) (inside : In l s) : (R.scene σ ρ).τ i l = σ i l :=
  Ken.cut_in (mem_ken.2 ⟨List.mem_append_right _ m, (fin_shown ok).1 shown⟩) inside
theorem scene_whole {i s} (shown : i ∈ R.fin.shown) (m : (i, s) ∈ R.fin.fixed) (clipped : clip s (σ i) = σ i) : (R.scene σ ρ).τ i = σ i :=
  Ken.cut_whole (mem_ken.2 ⟨List.mem_append_right _ m, (fin_shown ok).1 shown⟩) clipped
set_option linter.unusedSectionVars false in
theorem scene_congr {i} (same : σ i = σ' i) : (R.scene σ ρ).τ i = (R.scene σ' ρ').τ i := funext fun l => if_congr .rfl (congrFun same l) rfl
theorem scene_raw (same : ∀ i ∈ drawn R.P.moves, σ i = σ' i) : (R.scene σ ρ).raw = (R.scene σ' ρ).raw := funext fun r => by
  unfold scene; dsimp only
  cases u : (drawsOf R.P.moves)[r]?; · rfl
  exact strings_congr (fun q m => scene_congr (ρ := ρ) (ρ' := ρ) ok (same _ (drawn_of u q m))) fun _ _ _ => rfl
theorem ruling_iff {rule} (clipped : clip [1] (σ givenZ) = σ givenZ) : σ givenZ = (R.ruling rule).val 0 0 σ ρ ↔ rule (R.scene σ ρ) := by
  have m : (givenZ, [1]) ∈ (R.ken R.P.moves).leaves :=
    mem_ken.2 ⟨List.mem_append_right _ (ok.whole.1.fixed ok.points.2.1), List.mem_append_left _ (ok.points.2.2.1 (by simp))⟩
  rw [show (R.ruling rule).val 0 0 σ ρ = _ from bodyVal_any_cut (anyAxes_nodup _), tops_anyAxes, scene_eq Ken.agree_cut, Ken.cut_whole m clipped]
  refine ⟨fun h => by_contra fun n => ?_, fun h => by simp only [if_pos h, add_zero]; exact clipped.symm⟩
  have := congrFun h [0]
  rw [clip_in _ (.cons zero_le_one .nil), if_neg n] at this
  simp at this
/-- Tosses give the public side. -/
theorem drew_tossed {tosses} (draws : ∀ i ∈ drawn R.start.left, σ i = (tossed G tosses R.start.left).leaves i) :
    ∀ r, ∀ d ∈ (drawsOf R.P.moves)[r]?, Drew G σ (tossed G tosses R.start.left).coins (r, d) := fun r d h => by
  obtain ⟨x, w, t, y, e, rfl⟩ := draws_split h
  obtain ⟨z, z', u, l, -, -, s, g⟩ := ok.at e
  have k := tossed_later (G := G) (tosses := tosses) u ((tossed G tosses x).step G tosses (.draw w d.1 d.2 t))
  have q : tossed G tosses R.start.left = _ := (congrArg _ l).trans (List.foldl_append ..)
  refine ⟨(List.range d.1.sum).map fun i => FlashProve.Compiler.digestBytes (tosses (rounds x) i), fun v m => ?_, fun j => ?_⟩
  · have n : v.1 ∈ (Move.draw w d.1 d.2 t).news := List.mem_map_of_mem m
    rw [draws _ (l ▸ List.mem_flatMap.2 ⟨_, List.mem_append_right _ (.head _), n⟩), q]
    exact (k.1 _ fun c => g.new _ c (s.news.1 ▸ List.mem_append_left _ n)).trans (tossed_now (G := G) (tosses := tosses) (a := x) ▸ make_new s.news.2.1 m)
  · rw [q]
    exact (k.2 (rounds x, j) (Nat.lt_succ_of_le tossed_now.ge)).trans ((if_pos tossed_now.symm).trans (by rw [tossed_now]; rfl))
theorem reads : R.Reads (Classical.epsilon R.Reads) := by
  obtain ⟨A, x⟩ := Few.all (β := fun _ => Coins F → List ℕ → F)
      (g := fun | Move.define _ ps ts => fun σ ρ => bodyVal σ ρ ps [] ts | .ghost (.is _ g) => fun σ _ => g.val σ | _ => fun _ => 0) R.P.moves fun m h => by
    split; exacts [.body _ _, (ok.few _ _ h).map fun v _ => v, .const _]
  obtain ⟨B, y⟩ := Few.all R.fin.checks fun c _ => Few.check c
  refine Classical.epsilon_spec ⟨A ++ B, fun σ σ' w => ?_⟩
  have x := x σ σ' fun q m => w q (List.mem_append_left _ m)
  exact ⟨fun _ _ _ m => congrFun (x _ m), fun _ _ m => congrFun (x _ m) 0, fun c m => congrFun (y σ σ' (fun q m => w q (List.mem_append_right _ m)) c m)⟩
theorem within : AgreeOn (Classical.epsilon R.Reads) σ fun i => if i ∈ R.fin.shown then (R.scene σ ρ).τ i else σ i := fun q m l h => by
  beta_reduce; split; exacts [(Ken.cut_in (mem_ken.2 ⟨List.mem_append_left _ m, (fin_shown ok).1 ‹_›⟩) h).symm, rfl]
theorem shown_of {m} (mem : m ∈ R.P.moves) : showsOf m ⊆ R.fin.shown := fun _ h => ok.shown (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, mem, h⟩))
variable (a : R.Open G σ ρ)
include a
theorem Open.shows : ∀ i ∈ R.P.moves.flatMap showsOf, (R.scene σ ρ).τ i = σ i := fun i h => by
  obtain ⟨m, mem, h⟩ := List.mem_flatMap.1 h
  obtain ⟨x, y, e⟩ := List.append_of_mem mem
  obtain ⟨z, z', u, -, -, -, s, g⟩ := ok.at e
  have key s (m : (i, s) ∈ z'.fixed) := scene_whole (σ := σ) (ρ := ρ) ok (shown_of ok mem h) (g.fixed m)
  cases s <;> try (cases h; done)
  case draw =>
    obtain ⟨q, k, rfl⟩ := List.mem_map.1 h
    obtain ⟨c, v, -⟩ := a.drew _ _ (e ▸ draws_at)
    exact key _ (List.mem_append_left _ (List.mem_map_of_mem k)) (by rw [v q k]; exact clip_clip _ _)
  case ghost f q k _ _ =>
    cases f <;> try (cases h; done)
    cases k; cases List.mem_singleton.1 h
    exact key _ (.head _) (by rw [a.ghosts _ _ mem]; exact ghost_clip _)
  all_goals cases List.mem_singleton.1 h
  exacts [key _ (.head _) (a.sent _ _ mem), key _ (.head _) (a.opened _ _ _ _ _ _ mem), key _ (.head _) (by rw [a.defined _ _ _ mem]; exact clip_clip _ _)]
theorem Open.dom : (R.scene σ ρ).τ dom = domLeaf G :=
  (scene_whole ok (ok.shown (List.mem_append_left _ (ok.points.2.2.1 (.head _)))) (ok.whole.1.fixed ok.points.1) (by rw [a.domain]; exact clip_clip _ _)).trans a.domain
theorem Open.ground : domLeaf (R.scene σ ρ).ground = domLeaf G := by
  have at' {i} (h : i < 2 ^ 35) : domLeaf G [i] = G.pt i := clip_in _ (.cons (Nat.le_sub_one_of_lt h) .nil)
  have inj : Set.InjOn (domLeaf G [·]) (Set.Iio (2 ^ 35)) := fun i x j y e => G.distinct x y ((at' x).symm.trans (e.trans (at' y)))
  rw [Scene.ground, a.dom ok, show groundOf (domLeaf G) = _ from dif_pos inj]
  refine clip_congr fun l h => ?_
  obtain _ | ⟨h, _ | _⟩ := h
  exact at' (by dsimp only [List.headD]; omega)
theorem Open.strings {r d} (h : (drawsOf R.P.moves)[r]? = some d) : let x := R.scene σ ρ; (∃ c, x.raw r = rawOf d.1 c) ∧
    (∀ q ∈ d.2, x.τ q.1 = q.2.2.val 0 (x.raw r q.2.1)) ∧ ∀ l, ∀ i < d.1.getD l 0, ρ (r, l) i = coinOf prime (x.raw r l i) := by
  obtain ⟨c, u, v⟩ := a.drew r d h
  intro x
  rw [show x.raw r = stringsFor d r x.τ ρ by simp only [x, scene, h, Option.elim]]
  refine Classical.epsilon_spec (p := fun raw : Raw => (∃ c, raw = rawOf d.1 c) ∧ (∀ q ∈ d.2, x.τ q.1 = q.2.2.val 0 (raw q.2.1)) ∧
    ∀ l, ∀ i < d.1.getD l 0, ρ (r, l) i = coinOf prime (raw l i)) ⟨_, ⟨c, rfl⟩, fun q m => ?_, fun l i _ => congrFun (v l) i⟩
  rw [a.shows ok _ (drawn_shows (drawn_of h q m)), u q m, made_plain (ok.plainly d (List.mem_of_getElem? h) q m)]
theorem Open.coins : Ext R.fin.now ρ (R.scene σ ρ).ρ := fun (r, l) lt => funext fun i => by
  obtain ⟨d, h⟩ : ∃ d, (drawsOf R.P.moves)[r]? = some d := ⟨_, List.getElem?_eq_getElem (lt.trans_eq ((fin_now ok).1.trans draws_length.symm))⟩
  obtain ⟨⟨c, u⟩, -, v⟩ := a.strings ok h
  obtain ⟨c', -, w⟩ := a.drew _ _ h
  by_cases k : i < d.1.getD l 0; · exact (v l i k).symm
  rw [w l]
  simp only [Scene.ρ, coinsOf, u, rawOf, if_neg k]
theorem Open.fits : R.P.Fits (R.scene σ ρ) := by
  have k := reads ok _ _ (within (σ := σ) (ρ := ρ) ok)
  have whole {m} (mem : m ∈ R.P.moves) {i} (h : i ∈ showsOf m) := a.shows ok i (List.mem_flatMap.2 ⟨m, mem, h⟩)
  refine ⟨(a.dom ok).trans (a.ground ok).symm, fun x w c d t y e => (a.strings ok (e ▸ draws_at)).imp_right And.left, fun id ps ts m => ?_, fun id g m => ?_,
    fun id s m => by rw [whole m (.head _), a.sent _ _ m], fun _ _ _ _ _ _ m => by rw [whole m (.head _), a.opened _ _ _ _ _ _ m],
    fun i n => funext fun l => if_neg fun ⟨s, x, _⟩ => n (mem_ken.1 x).2⟩
  all_goals
    obtain ⟨x, y, e⟩ := List.append_of_mem m
    obtain ⟨z, z', u, -, -, t, s, g⟩ := ok.at e
    have new := g.old id (s.news.1 ▸ .head _) (shown_of ok m (.head _))
    have old : id ∉ z.shown := fun c => s.news.2.2 id (.head _) (t.shown _ c).1
    have up : z.shown ⊆ R.fin.shown := fun _ c => g.shown (s.shown c)
    have le := s.now.trans (g.now ▸ Nat.le_add_right ..)
    cases s
    dsimp only at new; split at new; swap; · exact absurd new old
  · rw [whole m (.head _), a.defined _ _ _ m, k.1 _ _ _ m]
    exact bodyVal_congr ‹_› (fun i c => if_pos (up (‹_ ⊆ z.shown› c))) fun j c => a.coins ok j (c.trans_le le)
  · obtain ⟨q, c⟩ := Option.isSome_iff_exists.1 ‹_›
    obtain ⟨⟨⟩, -, -, c⟩ := Fact.told_is c
    rw [whole m (.head _), a.ghosts _ _ m, k.2.1 _ _ m]
    exact Ghost.congr _ fun i n => if_pos (up (of_decide_eq_true c n))
theorem Open.check : ∀ c ∈ R.fin.checks, c.check (fun i => if i ∈ R.P.own then σ i else (R.scene σ ρ).τ i) (R.scene σ ρ).ρ ↔ c.Holds σ ρ R.fin.now := fun c m => by
  obtain ⟨x, y, w⟩ := ok.final.1.2.2 c m
  rw [← Claim.check_iff x y, (reads ok _ _ (within (ρ := ρ) ok)).2.2 c m ρ, ok.play.2.1]
  have this (e : Env) : sumT (fun i => if i ∈ R.cfg.own then σ i else (R.scene σ ρ).τ i) e c.terms (R.scene σ ρ).ρ =
      sumT (fun i => if i ∈ R.fin.shown then (R.scene σ ρ).τ i else σ i) e c.terms ρ := sumT_congr _ (fun i n => by
    by_cases u : i ∈ R.fin.shown; · rw [if_pos u, if_neg (ok.whole.2.shown i u).2]
    rw [if_neg u, if_pos ((List.mem_append.1 (w n)).resolve_left u)]) (fun k n => a.coins ok k (y k n)) fun _ _ _ _ => rfl
  simp only [Claim.check, this]
theorem Open.passes : R.P.Passes (R.scene σ ρ) ↔ ∀ c ∈ R.P.shared, c.Holds σ ρ R.fin.now := forall₂_congr fun c m => by
  obtain ⟨x, y⟩ := List.mem_filter.1 (ok.play.2.2.1 ▸ m)
  rw [← a.check ok c x, ok.play.2.1]
  have this (e : Env) : sumT (fun i => if i ∈ R.cfg.own then σ i else (R.scene σ ρ).τ i) e c.terms (R.scene σ ρ).ρ = sumT (R.scene σ ρ).τ e c.terms (R.scene σ ρ).ρ :=
    sumT_congr _ (fun i n => if_neg (of_decide_eq_true y i n)) (fun _ _ => rfl) fun _ _ _ _ => rfl
  simp only [Claim.check, this]
variable {valid serves} (T : Strategy R.P valid serves) (b : R.Shut T.say G σ ρ)
include b
theorem Open.said {m id shape} (mem : m ∈ R.P.moves) (takes : m.takes = some (id, some shape)) (plain : R.special.lookup id = none) :
    σ id = T.say id (R.scene σ ρ) (R.hid σ) := by
  obtain ⟨x, y, e⟩ := List.append_of_mem mem
  have made := b.made x m y id shape e takes plain
  have form := T.shaped m mem id shape takes (R.scene σ ρ) (R.hid σ)
  have val : (R.recipe T.say x id shape).val 0 0 σ ρ = T.say id (R.scene σ ρ) (R.hid σ) := by
    let K : Ken := ⟨(R.ken x).leaves ++ R.secrets, (R.ken x).coins⟩
    have k := Ken.agree_cut (R := K) (σ := σ) (ρ := ρ)
    have p := past e ⟨fun q n => k.1 q (List.mem_append_left _ n), k.2⟩
    obtain ⟨u, v⟩ := Classical.epsilon_spec (p := fun s => R.P.Fits s ∧ R.P.Past x s (R.scene (K.cut σ) (K.cutCoins ρ)))
      ⟨_, a.fits ok, fun i n => (p.1 i n).symm, fun r n => (p.2 r n).symm⟩
    rw [show (R.recipe T.say x id shape).val 0 0 σ ρ = _ from bodyVal_any_cut (anyAxes_nodup _), tops_anyAxes, hid_congr fun q n => k.1 q (List.mem_append_right _ n),
      T.causal x m y id shape e takes _ _ u (a.fits ok) ⟨fun i n => (v.1 i n).trans (p.1 i n), fun r n => (v.2 r n).trans (p.2 r n)⟩, form.1]
  simp only [owns, takes, plain, Option.elim] at made
  split at made; · exact (made _ (.head _)).trans val
  have draft := (made _ (.head _)).trans val
  rw [show σ id = _ from made _ (.tail _ (.head _)), How.narrow_val (anyAxes_nodup _) fun l _ => draft ▸ form.2 ‹_› l, tops_anyAxes, draft, form.1]
theorem Open.follows : R.P.Follows T.say (R.scene σ ρ) (R.hid σ) := by
  have whole {m} (mem : m ∈ R.P.moves) {i} (h : i ∈ showsOf m) := a.shows ok i (List.mem_flatMap.2 ⟨m, mem, h⟩)
  refine ⟨fun id s m n => ?_, b.answers, fun id f M s i r m => ?_⟩ <;> obtain ⟨x, y, e⟩ := List.append_of_mem m
  · refine (whole m (.head _)).trans (a.said ok T b m rfl (Option.not_isSome_iff_eq_none.1 fun c => ?_))
    obtain ⟨w, u, z, v⟩ := (ok.special x id s y e).1.1 c
    exact n w u z v
  obtain ⟨z, z', u, -, g, t, st, -⟩ := ok.at e
  cases st with | query _ old shape _ hot _ => ?_
  have sub : x ⊆ R.P.moves := e ▸ List.subset_append_left ..
  obtain ⟨d, c, n⟩ := List.mem_flatMap.1 (drawn_shows ((g.hot _ _ _ hot).resolve_left (ok.cool _ _ _)))
  rw [whole m (.head _), whole (sub c) n, b.opened _ _ _ _ _ _ m]
  refine clip_congr fun l h => ?_
  obtain ⟨j, -, j', le, rfl⟩ := h.two
  unfold Play.word
  obtain c | ⟨n, rows, c⟩ := g.oracles f old
  · obtain ⟨w, v, k⟩ := b.words f c
    obtain ⟨q, m', rfl⟩ := List.mem_map.1 (ok.tidy.oracles f c).1
    rw [v, k q.2 m' _ (fixed_unique t.apart (mem_of_lookup shape) (g.fixed m') ▸ In.pair (Nat.le_of_lt_succ (placeOf_lt i.top.succ_pos _)) le)]
    simp only [Option.elim, Rows.word, a.ground ok]
  · have k := ok.unspecial f n rows (sub c)
    rw [List.find?_eq_none.2 fun w m => by simpa using k.2 w m, a.said ok T b (sub c) rfl k.1]; rfl
end Readable.Direct.Rig
