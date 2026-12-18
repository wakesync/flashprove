-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Every start, state and string has a run, and only one. -/
import Direct.HonestPath
import Direct.HonestTotal
noncomputable section
open scoped Classical
namespace Readable.Direct.Play
open KL Function
variable {P : Play} {x y : Scene} {h : Hid} {a b : List Move} {m : Move} {say : ℕ → Scene → Hid → Values}
/-- Each move shows new arrays, and reads what is there. -/
structure Ordered (P : Play) : Prop extends P.Formed where
  new : ∀ a m b, P.moves = a ++ m :: b → (showsOf m).Nodup ∧ ∀ i ∈ showsOf m, i ∉ P.shows a
  timed : ∀ a id ps body b, P.moves = a ++ .define id ps body :: b → ∀ k ∈ names body, k.1 < rounds a
  query : ∀ a id f M s i r b, P.moves = a ++ .query id f M s i r :: b → M ∈ P.shows a ∧ (f ∈ P.kept.map (·.id) ∨ ∃ n rows, .commit f n rows ∈ a)
  copy : ∀ w ∈ P.kept, ∀ id z, (id, .answers w.id z) ∈ P.covers → id ∈ P.start ∧ z ∈ P.start ∨
    .send id [1, w.rows - 1] ∈ P.moves ∧ ∀ h z, clip [1, w.rows - 1] (w.answers h z) = w.answers h z
theorem shows_snoc {i} : i ∈ P.shows (a ++ [m]) ↔ i ∈ P.shows a ∨ i ∈ showsOf m := by simp [shows, or_assoc]
theorem shows_mono (e : a <+: b) : P.shows a ⊆ P.shows b := by obtain ⟨_, rfl⟩ := e; simp [shows]
theorem Past.mono (p : P.Past b x y) (e : a <+: b) : P.Past a x y := ⟨fun i u => p.1 i (shows_mono e u), fun r u => p.2 r (u.trans_le e.sublist.countP_le)⟩
variable (k : P.Ordered)
include k
theorem exists_solved (σ : Leaves F) (val : List Move → Move → ℕ → Leaves F → Values)
    (causal : ∀ a m b, P.moves = a ++ m :: b → ∀ i τ τ', (∀ j ∈ P.shows a, τ j = τ' j) → val a m i τ = val a m i τ') (pre : a <+: P.moves) :
    ∃ τ : Leaves F, (∀ i ∉ a.flatMap showsOf, τ i = σ i) ∧ ∀ a' m b, a = a' ++ m :: b → ∀ i ∈ showsOf m, τ i = val a' m i τ := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨σ, fun _ _ => rfl, by simp⟩
  | append_singleton a m ih =>
    obtain ⟨τ, u, v⟩ := ih ((List.prefix_append ..).trans pre)
    obtain ⟨b, e⟩ := pre; rw [List.append_assoc] at e
    have old j (n : j ∈ P.shows a) : τ j = if j ∈ showsOf m then val a m j τ else τ j := (if_neg ((k.new a m b e.symm).2 j · n)).symm
    refine ⟨fun j => if j ∈ showsOf m then val a m j τ else τ j, fun i n => by simp at n u; exact (if_neg n.2).trans (u i n.1), fun a' m' b' e' i n => ?_⟩
    obtain rfl | ⟨b', _, rfl⟩ := b'.eq_nil_or_concat'
    · obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' e' rfl; exact (if_pos n).trans (causal _ _ _ e.symm _ _ _ old)
    · rw [← List.cons_append, ← List.append_assoc] at e'; obtain ⟨rfl, -⟩ := List.append_inj' e' rfl
      exact (old i (by simp [shows, n])).symm.trans ((v _ _ _ rfl i n).trans
        (causal a' m' _ (by rw [← e]; simp; rfl) _ _ _ fun j u => old j (shows_mono (List.prefix_append ..) u)))
/-- The scene with this start, these strings, and messages that follow from what is there. -/
theorem exists_fits (σ : Leaves F) (raw) (domain : σ dom = domLeaf (groundOf (σ dom)))
    (drawn : ∀ a w counts made watch b, P.moves = a ++ .draw w counts made watch :: b → ∃ c, raw (rounds a) = rawOf counts c) (told : List Move → Move → Leaves F → Values)
    (causal : ∀ a m τ τ', (∀ j ∈ P.shows a, τ j = τ' j) → told a m τ = told a m τ') : ∃ z, P.Fits z ∧ z.raw = raw ∧ (∀ i ∈ P.start, z.τ i = σ i) ∧
      ∀ a m b, P.moves = a ++ m :: b → (∀ id s, m = .send id s → z.τ id = clip s (told a m z.τ)) ∧
        ∀ id f M s i r, m = .query id f M s i r → z.τ id = clip [s.top, r.top] (told a m z.τ) := by
  obtain ⟨τ, u, v⟩ := exists_solved k (P.cut σ) (fun a m i τ => match m with
      | .draw _ _ made _ => (made.lookup i).elim 0 fun q => q.2.val 0 (raw (rounds a) q.1) | .send _ s => clip s (told a m τ)
      | .query _ _ _ s _ r => clip [s.top, r.top] (told a m τ) | .define _ ps body => bodyVal τ (Scene.ρ ⟨0, raw⟩) ps [] body
      | .ghost (.is _ g) => g.val τ | _ => 0) (fun a m b e i τ τ' same => by
    split <;> first | with_reducible rfl | rw [causal _ _ _ _ same] | skip
    exacts [bodyVal_leaves fun j n => same j (k.defined _ _ _ _ _ e n), ghost_leaves fun j n => same j (k.ghosts _ _ _ _ e n)]) List.prefix_rfl
  have start i (n : i ∈ P.start) : τ i = σ i := (u i fun c => by
    obtain ⟨m, c, d⟩ := List.mem_flatMap.1 c; obtain ⟨a, b, e⟩ := List.append_of_mem c
    exact (k.new a m b e).2 i d (List.mem_append_left _ n)).trans (cut_at n)
  have at' {m i} (c : m ∈ P.moves) (d : i ∈ showsOf m) := (List.append_of_mem c).imp fun a e => v a m _ e.choose_spec i d
  refine ⟨⟨τ, raw⟩, ⟨by simp only [Scene.ground, start _ k.domain]; exact domain, fun a _ _ made _ b e => ⟨drawn _ _ _ _ _ _ e, fun q c => ?_⟩,
    fun _ _ _ c => (at' c (.head _)).elim fun _ => id, fun _ _ c => (at' c (.head _)).elim fun _ => id, fun _ _ c => (at' c (.head _)).elim fun _ e => ?_,
    fun _ _ _ _ _ _ c => (at' c (.head _)).elim fun _ e => ?_, fun i n => ?_⟩, rfl, start, fun a m b e => ⟨?_, ?_⟩⟩
  · exact (v _ _ _ e _ (List.mem_map_of_mem c)).trans (by dsimp only; rw [lookup_of_mem (k.new _ _ _ e).1 c]; rfl)
  iterate 2 exact (congrArg _ e).trans ((clip_clip ..).trans e.symm)
  · rw [List.mem_append, not_or] at n; exact (u i n.2).trans (if_neg n.1)
  all_goals intros; subst m; exact v _ _ _ e _ (.head _)
/-- Start, strings and messages give the rest. -/
theorem past_of (fx : P.Fits x) (fy : P.Fits y) (start : ∀ i ∈ P.start, x.τ i = y.τ i) (pre : a <+: P.moves) (raw : ∀ r < rounds a, x.raw r = y.raw r)
    (told : ∀ a' m b, P.moves = a' ++ m :: b → a' ++ [m] <+: a → (m matches .send .. | .query ..) → P.Past a' x y → ∀ i ∈ showsOf m, x.τ i = y.τ i) : P.Past a x y := by
  refine ⟨?_, raw⟩
  induction a using List.reverseRecOn with
  | nil => simpa using start
  | append_singleton a m ih =>
    have early r (u : r < rounds a) := raw r (u.trans_le (List.sublist_append_left ..).countP_le)
    replace ih := ih ((List.prefix_append ..).trans pre) early fun a' m b e u => told a' m b e (u.trans (List.prefix_append ..))
    obtain ⟨b, e⟩ := pre; rw [List.append_assoc, List.singleton_append] at e
    have mem : m ∈ P.moves := e ▸ by simp
    suffices ∀ i ∈ showsOf m, x.τ i = y.τ i from fun i u => (shows_snoc.1 u).elim (ih i) (this i)
    have := (told a m b e.symm List.prefix_rfl · ⟨ih, early⟩); unfold showsOf at this ⊢; split
    · exact List.forall_mem_map.2 fun q u => by rw [(fx.draws _ _ _ _ _ _ e.symm).2 q u, (fy.draws _ _ _ _ _ _ e.symm).2 q u, raw _ (by simp [rounds])]
    · exact this rfl
    · exact this rfl
    · rw [List.forall_mem_singleton, fx.defined _ _ _ mem, fy.defined _ _ _ mem]
      exact clip_congr fun _ _ => sumT_congr _ (fun j n => ih j (k.defined _ _ _ _ _ e.symm n))
        (fun c n => by unfold Scene.ρ; rw [early _ (k.timed _ _ _ _ _ e.symm c n)]) fun _ _ _ _ => rfl
    · rw [List.forall_mem_singleton, fx.ghosts _ _ mem, fy.ghosts _ _ mem]; exact ghost_leaves fun i u => ih i (k.ghosts _ _ _ _ e.symm u)
    · nofun
omit k
variable (P say) in
/-- What the state h tells at a move. -/
def tells (h : Hid) (x : Scene) : Move → Values
  | .send id _ => if c : ∃ q : Rows × ℕ, q.1 ∈ P.kept ∧ (id, .answers q.1.id q.2) ∈ P.covers then c.choose.1.answers h (x.τ c.choose.2) else say id x h
  | .query _ f M s i r => clip [s.top, r.top] fun l => P.word say f x h (placeOf (x.τ M) (i.top + 1) (l.headD 0) :: l.tail)
  | _ => 0
variable {right valid serves} (S : Partial P right valid serves)
include k
theorem tells_causal (e : P.moves = a ++ m :: b) (fx : P.Fits x) (fy : P.Fits y) (p : P.Past a x y) : P.tells S.say h x m = P.tells S.say h y m := by
  unfold tells; split; pick_goal 3; · rfl
  · split; swap; · rw [S.causal _ _ _ _ _ e rfl x y fx fy p]
    rename_i n; obtain ⟨c, u, v⟩ := k.sends _ _ _ _ e
    rw [p.1 _ (v _ _ (k.same u n.choose_spec.2)).1]
  obtain ⟨u, v⟩ := k.query _ _ _ _ _ _ _ _ e
  rw [p.1 _ u, word, word, show x.ground = y.ground from congrArg groundOf (p.1 _ (List.mem_append_left _ k.domain))]
  obtain v | ⟨_, _, v⟩ := v
  · obtain ⟨w, n, rfl⟩ := List.mem_map.1 v; rw [k.found n]; rfl
  · obtain ⟨a', b', rfl⟩ := List.append_of_mem v
    rw [S.causal a' _ _ _ _ (by rw [e, List.append_assoc]; rfl) rfl x y fx fy (p.mono (List.prefix_append ..))]
theorem sent_copy {id s w z} (c : .send id s ∈ P.moves) (u : w ∈ P.kept) (v : (id, .answers w.id z) ∈ P.covers) :
    (s = [1, w.rows - 1] ∧ ∀ h z, clip [1, w.rows - 1] (w.answers h z) = w.answers h z) ∧ P.tells say h x (.send id s) = w.answers h (x.τ z) := by
  have some : ∃ q : Rows × ℕ, q.1 ∈ P.kept ∧ (id, .answers q.1.id q.2) ∈ P.covers := ⟨(w, z), u, v⟩
  have := Covered.answers.inj (k.same some.choose_spec.2 v)
  obtain ⟨a, b, e⟩ := List.append_of_mem c
  refine ⟨((k.copy w u id z v).resolve_left fun n => (k.new _ _ _ e).2 id (.head _) (List.mem_append_left _ n.1)).imp_left fun n => ?_, ?_⟩
  · cases k.once _ c _ n id (.head _) (.head _); rfl
  · rw [tells, dif_pos some, this.2, List.inj_on_of_nodup_map k.kept.1 some.choose_spec.1 u this.1]
theorem Follows.tells (f : P.Follows say x h) (fx : P.Fits x) (loud : m matches .send .. | .query ..) (c : m ∈ P.moves) : ∀ i ∈ showsOf m, x.τ i = P.tells say h x m := by
  cases m <;> cases loud <;> refine List.forall_mem_singleton.2 ?_; swap; · exact f.opened _ _ _ _ _ _ c
  rename_i i _
  obtain ⟨q, u, v⟩ | n := em (∃ q : Rows × ℕ, q.1 ∈ P.kept ∧ (i, .answers q.1.id q.2) ∈ P.covers); swap
  · rw [Play.tells, dif_neg n, f.sent _ _ c fun w u z v => n ⟨(w, z), u, v⟩]
  obtain ⟨⟨rfl, -⟩, e⟩ := sent_copy (say := say) (h := h) (x := x) k c u v
  rw [e, ← f.kept _ u _ _ v, fx.sent _ _ c]
/-- **The run** of h from the start of x, on the strings of y. -/
theorem exists_run (fx : P.Fits x) (fy : P.Fits y) (kept : ∀ w ∈ P.kept, ∀ id z, (id, .answers w.id z) ∈ P.covers → clip [1, w.rows - 1] (x.τ id) = w.answers h (x.τ z)) :
    ∃ z, P.Fits z ∧ P.Follows S.say z h ∧ z.raw = y.raw ∧ ∀ i ∈ P.start, z.τ i = x.τ i := by
  have : Nonempty Scene := ⟨x⟩
  obtain ⟨z, fz, raw, start, told⟩ := exists_fits k x.τ y.raw fx.domain (fun _ _ _ _ _ _ e => (fy.draws _ _ _ _ _ _ e).1)
    (fun a m τ => P.tells S.say h (Classical.epsilon fun u => P.Fits u ∧ P.Past a u ⟨τ, y.raw⟩) m) fun a m τ τ' e => by
      congr 2; funext u; congr 1; exact congrArg (· ∧ _) (propext (forall₂_congr fun i n => by rw [show Scene.τ ⟨τ, _⟩ i = τ' i from e i n]))
  replace told m (c : m ∈ P.moves) : (∀ id s, m = .send id s → z.τ id = clip s (P.tells S.say h z m)) ∧
      ∀ id f M s i r, m = .query id f M s i r → z.τ id = clip [s.top, r.top] (P.tells S.say h z m) := by
    obtain ⟨a, b, e⟩ := List.append_of_mem c
    have := Classical.epsilon_spec (p := fun u => P.Fits u ∧ P.Past a u z) ⟨z, fz, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [← tells_causal k S e this.1 fz this.2]; simpa only [← raw] using told a m b e
  refine ⟨z, fz, ⟨fun id s c n => ?_, fun w u id p v => ?_, fun _ _ _ _ _ _ c => ((told _ c).2 _ _ _ _ _ _ rfl).trans (clip_clip ..)⟩, raw, start⟩
  · rw [(told _ c).1 _ _ rfl, tells, dif_neg fun ⟨q, u⟩ => n _ u.1 _ u.2, (S.shaped _ c _ _ rfl z h).1]
  · obtain n | n := k.copy w u id p v
    · rw [start _ n.1, start _ n.2, kept w u id p v]
    · rw [(told _ n.1).1 _ _ rfl, (sent_copy k n.1 u v).2, clip_clip, n.2]
end Readable.Direct.Play
