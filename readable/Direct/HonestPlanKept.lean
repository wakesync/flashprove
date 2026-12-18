-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The kept words at the start of a run. -/
import Direct.HonestPlanGrants
noncomputable section
open scoped Classical
namespace Readable.Direct.Rig
open KL Function
local notation "F" => ZMod prime
open RulesKit
variable {G : Ground prime} {σ : Leaves F} {ρ : Coins F} {now : ℕ}
theorem encoded_congr {n len rows} {x y u v : List ℕ → F} (a : ∀ i ≤ n - 1, x [i] = y [i]) (b : ∀ c < len, ∀ r ≤ rows - 1, u [c, r] = v [c, r]) (k) :
    encoded n len rows x (beyond k u) = encoded n len rows y (beyond k v) := clip_congr fun l m => by
  obtain ⟨i, hi, r, hr, rfl⟩ := m.two
  exact Finset.sum_congr rfl fun c m => by simp only [beyond, List.headD_cons, List.tail_cons, a i hi, b c (Finset.mem_range.1 m) r hr]; rfl
theorem word_at {w : Rows} {h f val} (wide : w.narrow = false) (pos : 0 < w.length) (domain : σ dom = domLeaf G)
    (k : (evaluated f dom val ⟨w.n - 1, 2⟩ ⟨w.rows - 1, 1⟩ ⟨w.length - 1, 0⟩).Holds σ ρ now) (b : ∀ c < w.length, ∀ r ≤ w.rows - 1, σ val [c, r] = w.value h [c, r]) :
    ∀ l, In l [w.n - 1, w.rows - 1] → σ f l = w.word h G l := fun l m => by
  rw [Rows.word, wide, if_neg nofun, encoded, clip_in _ m]
  obtain ⟨i, hi, r, hr, rfl⟩ := m.two
  rw [holds_evaluated (by simp) k i (Nat.lt_succ_of_le hi) r (Nat.lt_succ_of_le hr), domain, Nat.sub_add_cancel pos]
  exact Finset.sum_congr rfl fun c m => by simp only [List.headD_cons, List.tail_cons, b c (Finset.mem_range.1 m) r hr]
theorem batch_holding {S : Pair} {moves covers wit vow mine maskKen maskOf} (ok : (batchRig S moves covers wit vow mine maskKen maskOf).Ok)
    (pos : 0 < S.code.len ∧ 0 < S.guard.code.len) (none : ∀ id z, ∀ f ∈ [KL.given, guardWord], (id, .answers f z) ∉ covers) (b) :
    ((batchRig S moves covers wit vow mine maskKen maskOf).again b).Holding := fun G data σ ρ a _ => by
  have shape {f s s'} (x : (f, s) ∈ S.begin.fixed) (y : (f, s') ∈ S.begin.fixed) : s = s' := fixed_unique ok.tidy.apart x y
  refine ⟨List.forall_mem_cons.2 ⟨⟨_, rfl, fun s m => ?_⟩, List.forall_mem_singleton.2 ⟨_, rfl, fun s m => ?_⟩⟩,
    List.forall_mem_cons.2 ⟨fun id z m => (none id z _ (.head _) m).elim, List.forall_mem_singleton.2 fun id z m => (none id z _ (.tail _ (.head _)) m).elim⟩⟩
  · cases shape m (List.mem_append_right _ (.tail _ (.head _)))
    refine word_at (w := keptRows KL.given (S.codeAt true).n S.rows S.code.len 0 S.code.skip givenVal) rfl pos.1 a.based.1 (a.all.1 _ (.tail _ (.head _))) fun c x r y => ?_
    have : In [c, r] [S.code.len - 1, S.rows - 1] := In.pair (Nat.le_sub_one_of_lt x) y
    refine .trans ?_ (clip_in _ this).symm
    rw [if_neg (Nat.not_lt_zero _ ·.1)]; exact (clip_in (σ _) this).symm
  · cases shape m (.head _)
    refine word_at (w := keptRows guardWord (S.guard.codeAt true).n S.guard.rows S.guard.code.len 0 S.guard.code.skip guardVal) rfl pos.2 a.based.1 (a.all.1 _ (List.mem_append_right _ (.tail _ (.head _)))) fun c x r y => ?_
    have : In [c, r] [S.guard.code.len - 1, S.guard.rows - 1] := In.pair (Nat.le_sub_one_of_lt x) y
    refine .trans ?_ (clip_in _ this).symm
    rw [if_neg (Nat.not_lt_zero _ ·.1)]; exact (clip_in (σ _) this).symm
theorem once_value {S : Programs} {moves covers wit vow id n slot τ val} (sizes : 0 < S.tail ∧ S.tail < S.code.len ∧ 0 < S.rows) (at' : tailSlot id = slot)
    (tail : (onceRig S moves covers wit vow).tails.lookup slot = some (τ, S.tail, S.rows))
    (k : ∀ c ∈ (How.rows S.code.len [⟨S.rows, S.tail, τ, wts⟩]).claims val, c.Holds σ ρ now) : ∀ c < S.code.len, ∀ r ≤ S.rows - 1,
    σ val [c, r] = (keptRows id n S.rows S.code.len S.tail S.code.skip wts).value ((onceRig S moves covers wit vow).hid σ) [c, r] := fun c x r y => by
  simp only [How.claims, offsets, List.mapIdx_cons, List.mapIdx_nil, List.flatMap_cons, List.flatMap_nil, if_neg sizes.1.ne', List.append_nil, List.forall_mem_cons, holds_equal] at k
  refine .trans ?_ (clip_in _ (In.pair (Nat.le_sub_one_of_lt x) y)).symm
  have lt : r < S.rows := by omega
  by_cases u : c < S.tail
  · obtain ⟨e, he, g, -⟩ := In.exists_env (vs := [⟨S.tail - 1, 0⟩, ⟨S.rows - 1, 1⟩]) (by simp) (In.pair (Nat.le_sub_one_of_lt u) y) ok_zero
    have fit : c * S.rows + r < S.tail * S.rows := by nlinarith
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at g
    rw [if_pos ⟨u, .inr (Nat.zero_le _)⟩]
    change _ = number _ σ (tailSlot id) (c * S.rows + r)
    rw [number, at', tail, Option.filter_some, if_pos (decide_eq_true fit), Option.elim_some, Nat.mul_add_mod_of_lt lt, mul_comm, Nat.mul_add_div sizes.2.2, Nat.div_eq_of_lt lt]
    simpa [g] using k.2.1 e he ρ (.refl _ _)
  · have fit : In [c - S.tail, r] S.shape := In.pair (by omega) y
    obtain ⟨e, he, g, -⟩ := In.exists_env (vs := [⟨S.code.len - S.tail - 1, 0⟩, ⟨S.rows - 1, 1⟩]) (by simp) fit ok_zero
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at g
    rw [if_neg (u ·.1)]
    refine .trans ?_ (clip_in (σ wts) fit).symm
    simpa [g, Nat.add_sub_cancel' (not_lt.1 u)] using k.1 e he ρ (.refl _ _)
theorem once_holding {S : Programs} {moves covers wit vow} (ok : (onceRig S moves covers wit vow).Ok) (sizes : 0 < S.tail ∧ S.tail < S.code.len ∧ 0 < S.rows)
    (skip : S.code.skip ≤ S.tail) (first : ∀ id z, (id, .answers KL.given z) ∉ covers) (tied : ∀ id z, (id, .answers KL.copy z) ∈ covers →
      id = (S.offline false).ans ∧ z = (S.offline false).z ∧ .send id [1, S.rows - 1] ∈ moves ∧ z ∈ moves.flatMap showsOf) :
    (onceRig S moves covers wit vow).Holding := fun G data σ ρ a special => by
  have short : S.code.skip < S.code.len := by omega
  have v₀ n := once_value (id := KL.given) (n := n) (moves := moves) (covers := covers) (wit := wit) (vow := vow) (val := givenVal) sizes rfl rfl
    fun c m => a.all.1 c (List.mem_append_right _ (List.mem_append_left _ m))
  have v₁ n := once_value (id := KL.copy) (n := n) (moves := moves) (covers := covers) (wit := wit) (vow := vow) (val := copyVal) sizes rfl rfl
    fun c m => a.all.1 c (List.mem_append_right _ (List.mem_append_right _ m))
  have inside {i s l} (x : i ∈ (S.start false).shown) (y : (i, s) ∈ (S.start false).fixed) (m : In l s) :=
    scene_in (σ := σ) (ρ := ρ) ok (ok.shown (List.mem_append_left _ x)) (ok.fixed y) m
  refine ⟨List.forall_mem_singleton.2 ⟨_, rfl, fun s m => ?_⟩, List.forall_mem_cons.2 ⟨fun id z m => ?_, List.forall_mem_singleton.2 fun id z m => ?_⟩⟩
  · cases fixed_unique ok.tidy.apart m (.tail _ (.head _))
    exact word_at (w := keptRows KL.given (S.codeAt false).n S.rows S.code.len S.tail S.code.skip wts) rfl (Nat.zero_lt_of_lt short) a.based.1 (a.all.1 _ (.tail _ (.head _))) (v₀ _)
  · cases (List.mem_cons.1 m).resolve_right (first id z)
    refine .trans ?_ ((answersF_eq S.code S.rows (σ givenZ) (σ givenVal)).trans (encoded_congr (fun i x =>
      (inside (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (In.single x)).symm) (v₀ _) _))
    refine clip_congr fun l x => (inside (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) x).trans ?_
    obtain ⟨i, hi, r, hr, rfl⟩ := x.two
    refine (holds_answered (by simp [Var.past]) (Nat.le_sub_one_of_lt short) (a.all.1 _ (.tail _ (.tail _ (.head _)))) i (Nat.lt_succ_of_le hi) r (Nat.lt_succ_of_le hr)).trans ?_
    rw [Nat.sub_add_cancel (by omega)]; rfl
  · obtain ⟨rfl, rfl, x, y⟩ := tied id z ((List.mem_cons.1 m).resolve_left nofun)
    rw [a.seen.shows ok _ (List.mem_flatMap.2 ⟨_, x, .head _⟩), a.seen.shows ok _ y, special _ _ x _ (List.lookup_cons_self ..), S.answering_val short]
    exact (clip_clip _ _).trans ((answersF_eq S.code S.rows _ _).trans (encoded_congr (fun _ _ => rfl) (v₁ _) _))
end Readable.Direct.Rig
