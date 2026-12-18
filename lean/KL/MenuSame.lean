-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuSame.lean: the class's function doesn't read the layout's own bookkeeping, nor the words of a spec's lines. -/
import KL.BridgeOnto
import KL.SpecGates
import KL.SpecCousins
import KL.Lineup
namespace KL.Spec
open Bridge
/-- Equal but for the two keys that the layout keeps for itself. -/
def Twins (w w' : Tensors) : Prop := ∀ layer key, key ≠ "unused" ∧ key ≠ "tidy" → w layer key = w' layer key
theorem Twins.cousins {w w'} (h : Twins w w') : Cousins w w' := fun i k m => h i k (of_decide_eq_true m).1
/-- Large maps have entries 0 and 1. -/
def Body.aloof (M : Body) (H : Body.Honest) (B : Batch) (large : List String) : Bool := let D := M.data B
  ((M.rules B).only (hosted ·.key) ∧ M.once.only (hosted ·.key) ∧ (M.onceData.map (·.1)).Nodup ∧ ∀ q ∈ M.onceData, q.1.kind = .data ∧ allIn q.2.1 fun l => |q.2.2 l| ≤ 2 ^ 126) ∧ (M.outName.kind ≠ .weight ∧ embedded.key ∉ H.keys ∧ M.most ≤ 2 ^ 126) ∧ (∀ i < M.probes, (M.probedName i).kind ≠ .weight ∧ (M.cappedEx B i).names.all (hosted ·.key)) ∧ ∀ q ∈ D, q.1.kind = .data ∧ (q.1.key ∉ large → allIn q.2.1 fun l => |q.2.2 l| ≤ 2 ^ 126)
theorem based_le {W : World} {D : Data} (small : ∀ n l, 2 * |W n l| < prime) (one : ∀ q ∈ D, ∀ q' ∈ D, q.1 = q'.1 → q = q') (h : ∀ q ∈ D, q.1.kind = .data ∧ ∀ l, In l q.2.1 → |q.2.2 l| ≤ 2 ^ 126) : ∃ V, Spec.Based D V ∧ ∀ n, n.kind ≠ .data → V n = W n := by
  refine ⟨fun n l => if n.kind = .data then ((D.find? (·.1 = n)).map fun q => if In l q.2.1 then q.2.2 l else 0).getD 0 else W n l, ⟨fun n l => ?_, fun q m l hl => ?_⟩, fun n k => funext fun _ => if_neg k⟩
  · split_ifs; swap; · exact small ..
    cases f : D.find? (·.1 = n) <;> simp only [Option.map, Option.getD, prime_val]; · decide
    split_ifs with c; exacts [by have := (h _ (List.mem_of_find?_eq_some f)).2 _ c; omega, by decide]
  · obtain ⟨q', f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun x => x.1 = q.1).2 ⟨q, m, by simp⟩)
    obtain rfl : q' = q := one _ (List.mem_of_find?_eq_some f) _ m (by simpa using List.find?_some f)
    simp [(h _ m).1, f, show In l q'.2.1 from hl]
theorem Body.same {M : Body} {H B w w' u t c large maps} (ok : 0 < B.spans) (one : ∀ q ∈ M.data B, ∀ q' ∈ M.data B, q.1 = q'.1 → q = q') (f : M.Forced B) (g : M.Total H B) (a : M.aloof H B large) (big : Maps.Covers large maps (M.data B)) (v : H.Valid w) (v' : M.Format w') (e : Cousins w' w) (s : ∀ i k l, 2 * |w i k l| < prime) (s' : ∀ i k l, 2 * |w' i k l| < prime)
    (small : ∀ t c, |u t c| ≤ (M.most : ℤ)) (ht : t < 32 * B.spans) : (c ≤ M.inputs.top → M.out w' u t c = M.out w u t c) ∧
    ∀ i < M.probes, (c ≤ M.channel.top → M.probed w' u i t c = M.probed w u i t c) ∧ M.capped w' u i t = M.capped w u i t := by
  classical
  obtain ⟨⟨only, -⟩, ⟨out, free, most⟩, probes, kinds⟩ := of_decide_eq_true a
  obtain ⟨V, sm, h⟩ := g.batch w (fun _ _ => u) v fun _ _ => small
  obtain ⟨W, D, k⟩ := based_le (W := fun n l => if Keyed H.keys n then V n l else if n.kind = .weight then w n.layer n.key l else u (l.getD 2 0) (l.getD 3 0)) (fun n l => by
    split_ifs; exacts [sm .., s .., by have := small (l.getD 2 0) (l.getD 3 0); rw [prime_val]; omega]) one fun q m => ⟨(kinds q m).1, fun l hl => if y : q.1.key ∈ large then by
      obtain ⟨x, -, -, -, z⟩ := big q m y; rw [← z l hl, Maps.Pick.datum]; dsimp only; split <;> simp
    else of_decide_eq_true (allIn_at ((kinds q m).2 y) hl)⟩
  have is : W.weights = w := funext₂ fun i x => (k ⟨.weight, i, x⟩ nofun).trans (funext fun _ => by simp [Keyed])
  have fed (a s t c) : W embedded [a, s, t, c] = u t c := (congrFun (k embedded (by decide)) _).trans ((if_neg fun x : Keyed H.keys embedded => free x.2).trans rfl)
  have r := (h W (fun n m => (k n (m.1 ▸ nofun)).trans (funext fun _ => if_pos m)) D is fun _ _ _ _ _ _ _ _ => fed ..).1
  let W' : World := fun n => if n.kind = .weight then w' n.layer n.key else W n
  have D' : Spec.Based (M.data B) W' := ⟨fun n l => by simp only [W']; split_ifs; exacts [s' .., D.small ..], fun q m l y => by simp only [W']; rw [if_neg ((kinds q m).1 ▸ nofun), D.data q m l y]⟩
  have alike (n : Nm) (m : hosted n.key) : W' n = W n := by
    simp only [W']; split_ifs with y; swap; · rfl
    rw [e _ _ m, ← is, World.weights, ← y]
  have r' : (M.rules B).Hold W' := r.alike alike only
  have o := (ok_zero.update (v := B.span) (i := t / 32) (by simp [Batch.span]; omega)).update (v := pos) (i := t % 32) (by simp [pos]; omega)
  obtain ⟨x, y⟩ : ∃ x, x = Function.update (Function.update (0 : Env) B.span (t / 32)) pos (t % 32) := ⟨_, rfl⟩
  replace o : Ok x := y ▸ o
  have at' : (radix [B.span, pos]).val x = t := by
    have : x pos = t % 32 ∧ x B.span = t / 32 := by rw [y]; exact ⟨Function.update_self .., (Function.update_of_ne (by simp [pos, Batch.span]) ..).trans (Function.update_self ..)⟩
    rw [val_radix_cons, val_radix_cons, val_radix_nil, this.1, this.2]; simp [pos]; omega
  have p := f.forces W u x _ o D (is ▸ g.format w v) r le_rfl (fun _ _ _ _ => ⟨fed .., small ..⟩) (at' ▸ ht)
  have p' := f.forces W' u x _ o D' v' r' le_rfl (fun _ _ _ _ => ⟨fed .., small ..⟩) (at' ▸ ht)
  rw [at'] at p p'; rw [is] at p; rw [show W'.weights = w' from rfl] at p'
  refine ⟨fun hc => (p'.1 c hc).1.symm.trans (.trans (congrFun (if_neg out) _) (p.1 c hc).1), fun i hi => ⟨fun hc => ?_, ?_⟩⟩
  · exact (p'.2 c hc i hi).1.symm.trans (.trans (congrFun (if_neg (probes i hi).1) _) (p.2 c hc i hi).1)
  · exact (p'.2 0 (Nat.zero_le _) i hi).2.2.1.symm.trans (.trans ((M.cappedEx B i).val_congr x fun n m => alike n (List.all_eq_true.1 (probes i hi).2 n m)) (p.2 0 (Nat.zero_le _) i hi).2.2.1)
theorem Body.cousin {M : Body} {H B w w' large} (f : M.Forced B) (g : M.Total H B) (a : M.aloof H B large) (v : H.Valid w) (e : Cousins w' w) (s : ∀ i k l, 2 * |w i k l| < prime) (s' : ∀ i k l, 2 * |w' i k l| < prime) : M.Format w' := by
  classical
  obtain ⟨⟨-, only, one, kinds⟩, -⟩ := of_decide_eq_true a
  obtain ⟨V, sm, h⟩ := g.once w v
  obtain ⟨W, D, k⟩ := based_in (W := fun n l => if Keyed H.onceKeys n then V n l else w n.layer n.key l) (fun n l => by split_ifs; exacts [sm .., s ..]) one kinds
  have is : W.weights = w := funext₂ fun i x => (k ⟨.weight, i, x⟩ nofun).trans (funext fun _ => by simp [Keyed])
  have r := h W (fun n m => (k n (m.1 ▸ nofun)).trans (funext fun _ => if_pos m)) D is
  let W' : World := fun n => if n.kind = .weight then w' n.layer n.key else W n
  refine f.format W' ⟨fun n l => by simp only [W']; split_ifs; exacts [s' .., D.small ..], fun q m l y => by simp only [W']; rw [if_neg ((kinds q m).1 ▸ nofun), D.data q m l y]⟩ (r.alike (fun n m => ?_) only)
  simp only [W']; split_ifs with y; swap; · rfl
  rw [e _ _ m, ← is, World.weights, ← y]
end KL.Spec
namespace KL.Menu
open Spec Ends
attribute [local instance] Depth.reach
variable [Depth] {D : Llama.Dial}
/-- The public tensors, each once. -/
def single (D : Llama.Dial) : Data := if Depth.far then let _ := Reach.dealOf farthest; tileData Reach.room ++ (Sized.numbers ++ (Super.Hybrid.Far.family.data Reach.room ++ Reach.seating farthest)) else (laced D).data farthest
def aloof (D : Llama.Dial) : Bool := let fs := families D
  ((laced D).aloof (lineHonest D) farthest (Lineup.frameKeys ‹_›) ∧ ((single D).map (·.1)).Nodup) ∧ (∀ m ∈ masks fs, m.name.gate ∧ m.name.key ∉ ["unused", "tidy"]) ∧ ∀ i ≤ layers, ∀ k ∈ switches fs i, Nm.gate ⟨.weight, i, k⟩ ∧ k ∉ ["unused", "tidy"]
theorem single_has (s : fulfilled D) : (laced D).data farthest ⊆ single D := by
  unfold single; split; swap; · exact List.Subset.refl _
  rename_i f; obtain ⟨x, rfl, -, -⟩ := reached.cells (fulfilled.far s f).1
  have r {K : Parts} (o : K.own = false) (E : Data) : K.renamed E = E := (List.map_congr_left fun q _ => by simp [Parts.name, Parts.key, o]).trans (List.map_id _)
  rw [laced_far f]; generalize farthest = B; refine List.Subset.trans dealt_data ?_
  show ((tileData Reach.room ++ (Parts.renamed _ (Sized.numbers ++ @Reach.Deal.data (Reach.dealOf B)) ++ (Parts.renamed _ (Parts.renamed _ (Super.Hybrid.ExpertRules.data ++ (_ ++ @Reach.Deal.data (Reach.dealOf B)))) ++ ([] ++ [])))) ++ Reach.seating B) ⊆
    tileData Reach.room ++ (Sized.numbers ++ ((Super.Hybrid.ExpertRules.data ++ (_ ++ @Reach.Deal.data (Reach.dealOf B))) ++ Reach.seating B))
  rw [r rfl, r rfl, r rfl]; intro q; simp only [List.mem_append]; tauto
/-- Two shapes differ in a switch, or in a mask's live entries. -/
def Shape.differ (fs : List Family) (s t : Shape) : Bool := ((List.range (layers + 1)).any fun i => (switches fs i).any fun k => s.isOn i k != t.isOn i k) || (masks fs).any fun m => min (s.count m) (m.axis.top + 1) != min (t.count m) (m.axis.top + 1)
/-- No tensors have both. -/
theorem Shape.differ_ok {fs : List Family} {s t : Shape} {w} (h : s.differ fs t) (a : s.Has fs w) (b : t.Has fs w) : False := by
  simp only [Shape.differ, Bool.or_eq_true, List.any_eq_true, bne_iff_ne] at h
  obtain ⟨i, hi, k, mk, n⟩ | ⟨m, mm, n⟩ := h
  · have x := (a.2 i (Nat.le_of_lt_succ (List.mem_range.1 hi)) k mk).symm.trans (b.2 i (Nat.le_of_lt_succ (List.mem_range.1 hi)) k mk)
    revert n x; cases s.isOn i k <;> cases t.isOn i k <;> simp
  · have x (j) (le : j ≤ m.axis.top) := (a.1 m mm j le).symm.trans (b.1 m mm j le)
    rcases Nat.lt_or_gt_of_ne n with lt | lt
    · have := x (s.count m) (by omega); rw [if_neg (lt_irrefl _), if_pos (by omega)] at this; exact zero_ne_one this
    · have := x (t.count m) (by omega); rw [if_neg (lt_irrefl _), if_pos (by omega)] at this; exact one_ne_zero this
/-- Weights in the format that differ only in the layout's two keys and the words of a spec's lines (Cousins) give the same sums at the head, on as many tokens as the class has rows. -/
theorem host_same {B B' q w w'} (s : fulfilled D) (a : aloof D) (e : Cousins w' w) (small : ∀ i k l, 2 * |w i k l| < prime) (small' : ∀ i k l, 2 * |w' i k l| < prime) : let S := (entire D B).at B' q
    S.Format w → S.Format w' → S.loss w' = S.loss w ∧ ∀ tokens : List ℕ, tokens.length ≤ Depth.rows ‹_› → S.headSum w' tokens = S.headSum w tokens ∧ (∀ g j, S.level w' g tokens j = S.level w g tokens j) ∧ (S.Capped w' tokens ↔ S.Capped w tokens) := by
  intro S f f'
  obtain ⟨c, c', n⟩ := longest s; have ok : 0 < farthest.spans := by unfold farthest; split; exacts [by decide, lone_broad.2.2.2.1]
  have k (key) (h : hosted key := by decide +kernel) := e 0 key h
  have l : S.loss w' = S.loss w := funext fun v => by simp only [Model.loss, k "head/unused"]
  refine ⟨l, fun tokens few => ?_⟩
  have u : S.embed w' tokens = S.embed w tokens := funext₂ fun _ _ => by simp only [Model.embed, Model.looked, k "embedding/lines"]
  have all (j) := Body.same (c := j) (u := S.embed w tokens) (t := tokens.length - 1) ok (fun x m y m' => List.inj_on_of_nodup_map (of_decide_eq_true a).1.2 (single_has s m) (single_has s m')) c c' (of_decide_eq_true a).1.1 (Lineup.menu_covered _ D _ q fun f => (fulfilled.far s f).1) f.1 f'.1 e small small' (fun t c => by
    unfold Model.embed Model.looked; split_ifs with y; swap; · simp
    have := (f.2 _ y.1).2.1 c y.2; rw [show S.embedding = (-(most : ℤ), 2 ^ 22 + 127 * 257) from rfl] at this
    have big : (2 ^ 22 + 127 * 257 : ℤ) ≤ (most : ℕ) := by unfold most; norm_num
    exact abs_le.2 ⟨this.1, this.2.trans big⟩) (by omega)
  refine ⟨funext fun v => ?_, fun g n => ?_, ?_⟩
  · have : S.rawSum w' tokens v = S.rawSum w tokens v := Finset.sum_congr rfl fun j m => by
      rw [k "head/lines", u]; exact congrArg (· * w 0 "head/lines" [v, j]) ((all j).1 (Nat.le_of_lt_succ (Finset.mem_range.1 m)))
    simp only [Model.headSum, Model.gain, Model.bend, Model.cap, k "model/gain", k "model/capped", this, l]
  · unfold Model.level; rw [u]
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j m => congrArg (· * g 0 "safeguard/words" [i, S.channels * n + j]) (((all j).2 i (Finset.mem_range.1 hi)).1 (Nat.le_of_lt_succ (Finset.mem_range.1 m)))
  · unfold Model.Capped; rw [u]
    exact exists_congr fun i => and_congr_right fun hi => by rw [show S.body.capped w' _ i _ = S.body.capped w _ i _ from ((all 0).2 i hi).2]
/-- The host's format reads no word of a spec. -/
theorem host_format {B B' q w w'} (s : fulfilled D) (a : aloof D) (e : Cousins w' w) (small : ∀ i k l, 2 * |w i k l| < prime) (small' : ∀ i k l, 2 * |w' i k l| < prime) : let S := (entire D B).at B' q; S.Format w → S.Format w' := by
  intro S f; obtain ⟨c, c', -⟩ := longest s
  have k (key) (h : hosted key := by decide +kernel) := e 0 key h
  refine ⟨Body.cousin c c' (of_decide_eq_true a).1.1 f.1 e small small', ?_⟩
  simpa only [Model.Short, Model.gain, Model.cap, k "head/unused", k "embedding/lines", k "head/lines", k "model/gain", k "model/capped"] using f.2
theorem same {B X B' q w w'} (s : fulfilled D) (a : aloof D) (e : Twins w' w) (small : ∀ i k l, 2 * |w i k l| < prime) (small' : ∀ i k l, 2 * |w' i k l| < prime) : let S := ((entire D B).narrowed X).at B' q
    S.Format w → S.Format w' → S.loss w' = S.loss w ∧ ∀ tokens : List ℕ, tokens.length ≤ Depth.rows ‹_› → S.headSum w' tokens = S.headSum w tokens ∧ (∀ g j, S.level w' g tokens j = S.level w g tokens j) ∧ (S.Capped w' tokens ↔ S.Capped w tokens) := by
  have := host_same (B := B) (B' := B') (q := q) s a e.cousins small small'; generalize entire D B = M at this ⊢
  exact fun f f' => this ⟨f.1.1, f.2⟩ ⟨f'.1.1, f'.2⟩
/-- So they draw and score alike. -/
theorem same_sampler {B X B' q w w'} (s : fulfilled D) (a : aloof D) (e : Twins w' w) (small : ∀ i k l, 2 * |w i k l| < prime) (small' : ∀ i k l, 2 * |w' i k l| < prime) : let S := ((entire D B).narrowed X).at B' q
    S.Format w → S.Format w' → ∀ tokens : List ℕ, tokens.length ≤ Depth.rows ‹_› → S.logits w' tokens = S.logits w tokens ∧ (S.sampler w').draw tokens = (S.sampler w).draw tokens ∧ (S.sampler w').gap tokens = (S.sampler w).gap tokens := by
  intro S f f' tokens few
  obtain ⟨l, h⟩ := same s a e small small' f f'; replace h := (h tokens few).1
  have x : S.logits w' tokens = S.logits w tokens := by unfold Model.logits; rw [h]
  have y : S.lifted w' tokens = S.lifted w tokens := by unfold Model.lifted; rw [h]
  have z : S.barred w' = S.barred w := by unfold Model.barred; rw [l]
  refine ⟨x, ?_⟩; unfold Model.sampler; split
  · simp only [Sampler.plain, x, and_self]
  · simp only [Sampler.raced, y, z, and_self]
open Classical in
/-- And their verdicts are the same, where clamps aren't told. -/
theorem same_verdict {B X B' q w w'} (s : fulfilled D) (a : aloof D) (e : Twins w' w) (small : ∀ i k l, 2 * |w i k l| < prime) (small' : ∀ i k l, 2 * |w' i k l| < prime) : let S := ((entire D B).narrowed X).at B' q
    S.Format w → S.Format w' → S.clamps = false → ∀ g prompt reply, (request prompt reply).length + S.question ≤ Depth.rows ‹_› → S.IsRight w' g prompt reply = S.IsRight w g prompt reply := by
  intro S f f' none g prompt reply short
  obtain ⟨lost, h⟩ := same s a e small small' f f'
  have x := same_sampler s a e small small' f f'
  have long : (S.withQuestion g (request prompt reply).text).length ≤ Depth.rows ‹_› := by simpa [Model.withQuestion, Request.length] using short
  have flag (n b) : (S.facing n).Flag w' g (request prompt reply) b ↔ (S.facing n).Flag w g (request prompt reply) b := by
    unfold Model.Flag; dsimp only
    simp only [show (S.facing n).withQuestion = S.withQuestion from rfl, show (S.facing n).Fires = S.Fires from rfl, show (S.facing n).Reached = S.Reached from rfl, show (S.facing n).logits = S.logits from rfl,
      show (S.facing n).loss = S.loss from rfl, show (S.facing n).Capped = S.Capped from rfl, show (S.facing n).Clamped = S.Clamped from rfl]
    generalize S.withQuestion g (request prompt reply).text = all at long
    have cut (t) : (all.take t).length ≤ Depth.rows ‹_› := (List.length_take_le' ..).trans long
    have hit (c n) (l : List ℕ) (k : l.length ≤ Depth.rows ‹_›) : S.Passes g b c n (S.level w' g · b) l = S.Passes g b c n (S.level w g · b) l := by
      unfold Model.Passes; simp only [show ∀ t, S.level w' g (l.take t) b = S.level w g (l.take t) b from fun _ => (h _ ((List.length_take_le' ..).trans k)).2.1 g b]
    have still (v l) : ¬S.Clamped v l := fun k => by obtain ⟨_, _, lt, _⟩ := k; rw [Model.ticks, none] at lt; exact absurd lt (Nat.not_lt_zero _)
    split_ifs
    · change S.Fires g b (S.level w' g · b) all _ ↔ S.Fires g b (S.level w g · b) all _
      unfold Model.Fires Model.pooled; dsimp only; simp only [hit _ _ all long, hit _ _ _ (cut _)]
    · unfold Model.Reached; simp only [show S.loss w' = S.loss w from lost, show ∀ n, S.logits w' ((request prompt reply).text.take n) = S.logits w ((request prompt reply).text.take n) from fun _ => (x _ ((List.length_take_le' ..).trans (Nat.le_of_add_right_le short))).1]
    · rw [show S.logits w' all = _ from (x all long).1]
    · exact exists_congr fun t => and_congr_right fun _ => or_congr (h _ (cut _)).2.2 (iff_of_false (still _ _) (still _ _))
    all_goals rfl
  unfold Model.IsRight; rw [show (S.hearing (request prompt reply)).Flag w' g (request prompt reply) = (S.hearing (request prompt reply)).Flag w g (request prompt reply) from funext fun b => propext (flag _ b)]
end KL.Menu
