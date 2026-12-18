-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Watch.lean. -/
import KL.Rules
import KL.Diagonals
import KL.BinWatch
import KL.FoldLuck
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {cfg : Config} {z : State}
  {counts : List ℕ} {made : List (ℕ × ℕ × Made)} {f : Fact} {err : ℚ≥0}
theorem from_some {id l : ℕ} {m : Made} : ((made.lookup id).bind fun q => if q.2 = m then some q.1 else none) = some l ↔ made.lookup id = some (l, m) := by
  cases made.lookup id <;> simp [Prod.ext_iff, and_comm]
theorem made_id {id : ℕ} {q} (h : made.lookup id = some q) : id ∈ made.map (·.1) := List.mem_map_of_mem (mem_of_lookup h)
/-- The strings of one label are those of a toss of their own. -/
theorem Pr_label (l : ℕ) (E : (ℕ → ℕ) → Prop) : Pr counts (fun raw => E (raw l)) = Pr [counts.getD l 0] fun raw => E (raw 0) := by
  have key (cs : List ℕ) (j : ℕ) (h : cs.getD j 0 = counts.getD l 0) := law_raw (counts := cs) (fun i : Fin (counts.getD l 0) => (j, i))
    (fun _ _ e => Fin.ext (Prod.ext_iff.1 e).2) (fun i => i.2.trans_eq h.symm) fun x => E fun i => if h : i < counts.getD l 0 then x ⟨i, h⟩ else 0
  have same (cs : List ℕ) (j : ℕ) (h : cs.getD j 0 = counts.getD l 0) : Pr cs (fun raw => E (raw j)) =
      Pr cs fun raw => E fun i => if h : i < counts.getD l 0 then raw j i else 0 := by
    refine congrArg (chance _) (funext fun coins => congrArg E (funext fun i => ?_))
    split
    · rfl
    · rw [rawOf, h, if_neg ‹_›]
  exact ((same _ _ rfl).trans (key _ _ rfl)).trans ((same [_] 0 rfl).trans (key [_] 0 rfl)).symm
theorem le_foldr_most {x : ℚ≥0} : ∀ {l : List ℚ≥0}, x ∈ l → x ≤ l.foldr max 0
  | _ :: _, h => (List.mem_cons.1 h).elim (fun h => h ▸ le_max_left _ _) fun h => (le_foldr_most h).trans (le_max_right _ _)

/-- The labels of the groups. -/
theorem labels_eq {parts : List (ℕ × ℕ × ℕ)} {labels} (h : (parts.mapM fun q => (made.lookup q.1).bind fun r => if r.2 = .groups q.2.1 q.2.2 then some r.1 else none) = some labels) :
    ∃ lab : ℕ × ℕ × ℕ → ℕ, labels = parts.map lab ∧ ∀ q ∈ parts, made.lookup q.1 = some (lab q, .groups q.2.1 q.2.2) := by
  refine ⟨_, (mapM_eq 0 h).1, fun q hq => ?_⟩
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ((mapM_eq 0 h).2 q hq)
  rw [hl]; exact from_some.1 hl

theorem watch_ids (h : watchErr cfg z counts made f = some err) :
    (∀ i ∈ f.ids, i ∈ made.map (·.1) ∨ (i ∈ z.ids ∧ i ∉ cfg.own)) ∧ ∀ k ∈ f.names, k.1 ≤ z.now := by
  cases f <;> simp only [watchErr, Option.bind_eq_some_iff (x := List.mapM _ _), Option.bind_eq_some_iff (x := Option.bind _ _), from_some,
    Option.ite_none_right_eq_some, decide_eq_true_eq, reduceCtorEq, Option.isSome_iff_exists, Option.some.injEq] at h
  case dist => obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.1 h; exact ⟨fun i hi => .inl (List.mem_singleton.1 hi ▸ made_id hq), nofun⟩
  case charge => exact ⟨nofun, nofun⟩
  case mix => exact ⟨fun i hi => .inr (h.1.1 i hi), fun k hk => List.mem_singleton.1 hk ▸ h.1.2.1.le⟩
  case laps done _ =>
    cases done <;> simp only [List.head?, Option.elim, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    · obtain ⟨_, hl, _, -, ⟨hc, -⟩, -⟩ := h
      exact ⟨List.forall_mem_cons.2 ⟨.inl (made_id hl), fun i hi => .inr (hc i hi)⟩, nofun⟩
    · exact ⟨fun i hi => .inr (h.1.1 i hi), List.forall_mem_cons.2 ⟨h.1.2.1.le, List.forall_mem_map.2 fun d a => (h.1.2.2.1 d a).le⟩⟩
  case rowSets => exact ⟨fun i hi => .inr (h.1.1 i hi), List.forall_mem_map.2 fun s a => (h.1.2.2 s a).1.le⟩
  case part => obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.1 h; exact ⟨fun i hi => .inl (List.mem_singleton.1 hi ▸ made_id hq), nofun⟩
  case corners => exact ⟨fun i hi => .inr (h.1.1 i hi), List.forall_mem_map.2 fun _ _ => h.1.2.1.le⟩
  case sampled => exact ⟨fun i hi => .inr (h.1.1 i hi), List.forall_mem_cons.2 ⟨h.1.2.1.le, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => h.1.2.2.2.1.le, List.forall_mem_map.2 fun s a => (h.1.2.2.2.2.1 s a).le⟩⟩⟩
  case groups =>
    obtain ⟨_, h, ⟨hc, -⟩, -⟩ := h
    obtain ⟨lab, -, h⟩ := labels_eq h
    refine ⟨fun i hi => (List.mem_append (s := [_, _]).1 hi).elim (fun g => .inr (hc i g)) fun g => ?_, nofun⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 g
    exact .inl (made_id (h q hq))
  case spots =>
    refine ⟨fun i hi => ?_, nofun⟩
    obtain ⟨q, hq, hi⟩ := List.mem_flatMap.1 hi
    obtain ⟨hc, _, hl⟩ := h.1 q hq
    exact (List.mem_append (s := [_, _]).1 hi).elim (fun g => .inr (hc i g)) fun g => .inl (List.mem_singleton.1 g ▸ made_id hl)
  case outside =>
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨_, hl, _, -, ⟨hc, -⟩, -⟩ := h
    exact ⟨fun i hi => (List.mem_append (s := [_]).1 hi).elim (fun g => .inr (hc i g)) fun g => .inl (List.mem_singleton.1 g ▸ made_id hl), nofun⟩
  case sets =>
    obtain ⟨_, h, ⟨-, hc⟩, -⟩ := h
    refine ⟨List.forall_mem_flatMap.2 fun s a => List.forall_mem_cons.2 ⟨?_, fun i hi => .inr (hc s a i hi)⟩, nofun⟩
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ((mapM_eq 0 h).2 s a)
    exact .inl (made_id (from_some.1 hl))
  case pinned =>
    obtain ⟨⟨hc, -, hl⟩, -⟩ := h
    obtain ⟨_, hl, -⟩ := (Option.any_eq_true _ _).1 hl
    exact ⟨fun i hi => (List.mem_append (s := [_, _]).1 hi).elim (fun g => .inr (hc i g)) fun g => .inl (List.mem_singleton.1 g ▸ made_id hl), nofun⟩
  case subsets =>
    obtain ⟨_, hl, _, hl', ⟨hc, -⟩, -⟩ := h
    refine ⟨fun i hi => (List.mem_append (s := [_]).1 hi).elim (fun g => .inr (hc i g)) fun g => .inl ?_, nofun⟩
    rcases List.mem_pair.1 g with rfl | rfl
    exacts [made_id hl, made_id hl']
  case diagonals =>
    obtain ⟨_, hl, _, hl', ⟨hc, -⟩, -⟩ := h
    refine ⟨fun i hi => (List.mem_append (s := [_]).1 hi).elim (fun g => .inr (hc i g)) fun g => .inl ?_, nofun⟩
    rcases List.mem_pair.1 g with rfl | rfl
    exacts [made_id hl, made_id hl']
  case luck =>
    obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨List.forall_mem_append.2 ⟨fun i hi => .inr ((Option.ite_none_right_eq_some.1 b).1 i hi), fun i hi => (Luck.watch_new a i hi).elim fun _ e => .inl (made_id e)⟩, nofun⟩

/-- A watched fact fails after the draw with at most its error. -/
theorem watch_bound (hp : cfg.p = p) (far : Certified G cfg.certs) (few : counts.sum ≤ 2 ^ 60)
    (hm : ∀ q ∈ made, q.1 ∉ z.ids ∧ q.2.2.fits (counts.getD q.2.1 0)) (lucky : ∀ f ∈ z.lucky, f.Says G σ ρ)
    (h : watchErr cfg z counts made f = some err) :
    Pr counts (fun raw => ¬ f.Says G (make G raw made σ) (drawAt ρ z.now (coinsOf p raw))) ≤ up err := by
  have old {is : List ℕ} (hc : z.clean cfg is) (i : ℕ) (hi : i ∈ is) (raw : Raw) : make G raw made σ i = σ i := make_old fun g => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 g
    exact (hm q hq).1 (hc _ hi).1
  have fit {i l : ℕ} {m : Made} (h : made.lookup i = some (l, m)) : m.fits (counts.getD l 0) := (hm _ (mem_of_lookup h)).2
  have coin {k : Name} (hk : k.1 = z.now) (raw : Raw) : drawAt ρ z.now (coinsOf p raw) k = coinsOf p raw k.2 := if_pos hk
  cases f <;> simp only [watchErr, Option.bind_eq_some_iff (x := List.mapM _ _), Option.bind_eq_some_iff (x := Option.bind _ _), from_some,
    Option.ite_none_right_eq_some, decide_eq_true_eq, reduceCtorEq, Option.isSome_iff_exists, Option.some.injEq] at h
  case charge => exact (Pr_mono fun _ h => h trivial).trans (Pr_false.trans_le zero_le)
  case dist =>
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have hq' := List.find?_some hc
    obtain ⟨h1, h2, rfl, rfl, rfl⟩ := of_decide_eq_true hq'
    simp only [Fact.Says, make_lookup hq, h1]
    rw [Pr_label q.1 fun x => ¬ distF ((Made.matrix c.kind [c.n - 1, c.m - 1] c.bound).val G.gen x) c.n c.m c.d, ← h2]
    exact (Pr_mono fun _ => mt fun a z B b c => a z B b fun t ht _ => c t ht).trans (far c (List.mem_of_find?_eq_some hc))
  case part =>
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have hq' := List.find?_some hc
    obtain ⟨h1, h2, rfl, rfl, rfl, rfl⟩ := of_decide_eq_true hq'
    simp only [Fact.Says, make_lookup hq, h1]
    rw [Pr_label q.1 fun x => ¬ partF ((Made.matrix c.kind [c.n - 1, c.m - 1] c.bound).val G.gen x) c.n c.m c.hashed c.d, ← h2]
    exact far c (List.mem_of_find?_eq_some hc)
  case corners H =>
    obtain ⟨⟨hc, hk, a, b, c, d, e⟩, rfl⟩ := h
    rw [hp] at e ⊢
    exact (Pr_mono fun raw => mt (Fact.congr _ (old hc · · raw) fun _ _ => rfl).2).trans (H.drawn_bound hk a b c few d e)
  case sampled H start steps q =>
    obtain ⟨⟨hc, hk, a, b, c, d⟩, rfl⟩ := h
    rw [hp]
    exact (Pr_mono fun raw => mt (Fact.congr _ (old hc · · raw) fun _ _ => rfl).2).trans (H.round_bound hk a few b c d)
  case mix B lo₀ O lo cnt k =>
    obtain ⟨⟨hc, hk, hj, hl⟩, rfl⟩ := h
    simp only [Fact.Says, old hc B.f (by simp [Fact.ids, Word.ids]), old hc B.ans (by simp [Fact.ids, Word.ids]), old hc O.f (by simp [Fact.ids, Word.ids]),
      old hc O.ans (by simp [Fact.ids, Word.ids]), old hc O.z (by simp [Fact.ids, Word.ids]), coin hk, hp]
    exact mix_agrees G.distinct hj _ _ hl few ..
  case groups c parts g =>
    obtain ⟨_, h₀, ⟨hc, hn, he, hs, hg⟩, rfl⟩ := h
    obtain ⟨lab, rfl, h⟩ := labels_eq h₀
    refine (Pr_mono fun raw bad => ?_).trans (groups_catch G.gen (parts.map fun q => (lab q, q.2)) (by rwa [List.map_map]) g c.e he
      (List.forall_mem_map.2 fun q hq => ⟨fit (h q hq), hg q hq⟩) (σ c.a) (σ c.b) c.rows)
    simp only [Fact.Says, Close.Holds, old hc c.a (by simp), old hc c.b (by simp), Classical.not_imp, hs] at bad
    refine ⟨fun j q₀ hq₀ => ?_, by rw [List.map_map]; exact bad.2⟩
    rw [List.getElem?_map] at hq₀
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hq₀
    have := bad.1 j q hq
    rw [make_lookup (h q (List.mem_of_getElem? hq))] at this
    rwa [← List.map_take, List.map_map]
  case spots all =>
    obtain ⟨h, rfl⟩ := h
    by_cases close : ∀ q ∈ all, q.1.Holds σ
    · refine (Pr_mono fun raw bad => bad fun _ q hq => ?_).trans (Pr_false.trans_le zero_le)
      rw [Close.Holds, old (h q hq).1 _ (by simp), old (h q hq).1 _ (by simp)]
      exact close q hq
    · obtain ⟨q, hq, no⟩ : ∃ q ∈ all, ¬ q.1.Holds σ := by simpa using close
      obtain ⟨hc, l, hl⟩ := h q hq
      refine ((Pr_mono fun raw bad => ⟨?_, no⟩).trans (spots_catch G.gen l _ _ q.1.e (fit hl) few (σ q.1.a) (σ q.1.b) q.1.rows)).trans
        (up_mono (le_foldr_most (List.mem_map_of_mem hq)))
      have := (Classical.not_imp.1 bad).1 q hq
      rwa [make_lookup hl, old hc _ (by simp), old hc _ (by simp)] at this
  case outside f x rows C =>
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨l, m⟩, hl, n, hn, ⟨hc, hj⟩, rfl⟩ := h
    simp only [Fact.Says, old hc f (by simp), make_lookup hl, hp, fun x => (two_congr (pt := G.pt) (C := C) ((two_val G.gen (fit hl)).2 x) 0 (σ f) rows).1]
    have fits := (two_val G.gen (fit hl)).1
    dsimp only at hn
    generalize m.two = m at hn fits
    cases m <;> cases hn
    exacts [by rw [one_mul]; exact points_outside G.gen G.distinct hj l fits few .., far_outside G.gen G.distinct hj l fits few ..]
  case laps x m C done todo =>
    have rest {is : List ℕ} (hc : z.clean cfg is) (a : todo.map (·.2) ⊆ is) raw : todo.map (Prod.map id (make G raw made σ)) = todo.map (Prod.map id σ) :=
      List.map_congr_left fun q b => Prod.ext rfl (old hc q.2 (a (List.mem_map_of_mem b)) raw)
    rcases done with _ | ⟨s, done⟩ <;> simp only [List.head?, Option.elim, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, List.tail_cons] at h
    · obtain ⟨⟨l, u⟩, hl, g, hg, ⟨hc, hj⟩, rfl⟩ := h
      obtain rfl : u = .many g m := by cases u <;> simp_all
      have := of_decide_eq_true (fit hl)
      simp only [Fact.Says, rest hc (List.subset_append_left ..), make_lookup hl, hp, List.map_nil]
      convert folds_start G.distinct this.2.1 this.2.2 few (z := fun raw => (Made.many g m).val G.gen (raw l)) (fun raw j hj => clip_in _ (In.single (by omega))) (todo.map (Prod.map id σ)) (by rwa [List.map_map]) using 3
      rw [List.map_map]; rfl
    · obtain ⟨⟨hc, hk, past, hl, two, le, last⟩, rfl⟩ := h
      have same (d) (a : d ∈ s :: done) raw := List.forall_mem_flatMap.1 (fun i b => old hc i (.tail _ (List.mem_append_right _ b)) raw) d a
      simp only [List.forall_mem_cons] at same
      have e : (done.map (·.on σ ρ)).map (·.lap) = done.map (·.lap) := List.map_map
      have (raw : Raw) : done.map (·.on (make G raw made σ) (drawAt ρ z.now (coinsOf p raw))) = done.map (·.on σ ρ) := List.map_congr_left fun d a => by
        simp only [Lain.on, same.2 d a raw, drawAt, if_neg (past d a).ne]
      simp only [Fact.Says, rest hc fun _ a => .tail _ (List.mem_append_left _ a), old hc x (.head _), List.map_cons, this, hp, ← e]
      simp only [Lain.on, same.1, coin hk]
      exact folds_step hl few two (e ▸ le) (lucky _ last) _ _ _
  case sets pre all w =>
    obtain ⟨_, h₀, ⟨apart, hc⟩, rfl⟩ := h
    obtain ⟨rfl, h⟩ := mapM_eq 0 h₀
    generalize hlab : (fun s : Listed => Option.getD _ 0) = lab at apart
    have hl s (a : s ∈ all) : made.lookup s.x = some (lab s, .points) := by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (h s a)
      rw [← hlab]; dsimp only; rw [hl]; exact from_some.1 hl
    refine (Pr_mono fun raw bad => ?_).trans ((Pr_list (box pre) (fun l raw => ¬ setsF all (bag σ l ·.parts) (fun s => tallied (σ s.V) (fun v => σ s.c (l ++ v)) s.top)
      (fun s => Made.points.val G.gen (raw (lab s))) ∧ ¬¬ ∀ s ∈ all, ∀ v ≤ s.top, (σ s.c (l ++ [v])).val < 2 ^ w) _ fun l _ => Pr_unless fun small =>
        sets_catch G.gen all lab apart (fun s a => fit (hl s a)) few _ _ (fun s => max s.parts.size ((s.top + 1) * 2 ^ w)) fun s a =>
          max_le_max (bag_length _ _).le (tallied_le (not_not.1 small s a))).trans_eq (by simp [box_length, hp]))
    simp only [Fact.Says, not_forall] at bad
    obtain ⟨l, a, b, c⟩ := bad
    refine ⟨l, mem_box.2 a, mt (setsF_congr fun s a => ?_).2 c, not_not.2 fun s a => old (hc s a) s.c (by simp) raw ▸ b s a⟩
    simp only [old (hc s a) s.V (by simp), old (hc s a) s.c (by simp), make_lookup (hl s a), bag_congr (parts := s.parts) fun q hq => old (hc s a) q.1 (.tail _ (.tail _ (List.mem_map_of_mem hq))) raw, and_self]
  case rowSets pre all w =>
    obtain ⟨⟨hc, apart, each⟩, rfl⟩ := h
    have same s (a : s ∈ all) raw := List.forall_mem_flatMap.1 (fun i hi => old hc i hi raw) s a
    simp only [List.forall_mem_cons, List.forall_mem_map] at same
    refine (Pr_mono fun raw bad => ?_).trans ((Pr_list (box pre) (fun l raw => ¬ rowsF all (fun s => rowBag σ s.1.x l s.1.parts) (fun s => rowsTallied s.1.x (σ s.1.V) (fun v => σ s.1.c (l ++ v)) s.1.top)
      (fun s => rowGap s.1.x (coinsOf p raw s.2.2)) ∧ ¬¬ ∀ s ∈ all, ∀ v ≤ s.1.top, (σ s.1.c (l ++ [v])).val < 2 ^ w) _ fun l _ => Pr_unless fun small =>
        rows_catch all (·.2.2) (·.1.x) (by
          rw [← comp_def Prod.snd, ← List.map_map]
          exact apart.map_on (List.forall_mem_map.2 fun s a => List.forall_mem_map.2 fun u b e => Prod.ext ((each s a).1.trans (each u b).1.symm) e)) (fun s a => (each s a).2) few _ _
          (fun s => List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => limbRow_length .., List.forall_mem_flatMap.2 fun _ _ _ m => List.eq_of_mem_replicate m ▸ limbRow_length ..⟩)
          (fun s => max s.1.parts.size ((s.1.top + 1) * 2 ^ w)) fun s a => max_le_max (rowBag_length ..).le ((rowsTallied_length _ (fun v => σ s.1.c (l ++ v)) ..).trans_le (tallied_le (not_not.1 small s a)))).trans_eq (by simp [box_length, hp]))
    simp only [Fact.Says, not_forall] at bad
    obtain ⟨l, a, b, c⟩ := bad
    refine ⟨l, mem_box.2 a, mt (rowsF_congr fun s a => ?_).2 c, not_not.2 fun s a => (same s a raw).2.1 ▸ b s a⟩
    simp only [same s a raw, rowBag_congr (same s a raw).2.2, coin (each s a).1, and_self]
  case pinned g f x rows C =>
    obtain ⟨⟨hc, hj, hl⟩, rfl⟩ := h
    obtain ⟨⟨l, m⟩, hl, e⟩ := (Option.any_eq_true _ _).1 hl
    have e : m.two = .points := of_decide_eq_true e
    simp only [Fact.Says, old hc f (by simp), old hc g (by simp), make_lookup hl, hp, fun x => (two_congr (pt := G.pt) (C := C) ((two_val G.gen (fit hl)).2 x) (σ g) (σ f) rows).2, e]
    exact points_pinned G.gen G.distinct hj l (e ▸ (two_val G.gen (fit hl)).1) few ..
  case subsets y A B row col blocks u u' R =>
    obtain ⟨l, hl, l', hl', ⟨hc, apart⟩, rfl⟩ := h
    simp only [Fact.Says, old hc y (by simp), make_lookup hl, make_lookup hl']
    exact subsets_catch G.gen l l' _ _ _ _ _ _ apart (fit hl) (fit hl') _
  case diagonals y A B row col R =>
    obtain ⟨l, hl, l', hl', ⟨hc, apart⟩, rfl⟩ := h
    simp only [Fact.Says, old hc y (by simp), make_lookup hl, make_lookup hl']
    exact diagonals_catch G.gen l l' _ _ _ apart (fit hl) (fit hl') _
  case luck =>
    obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hc, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 b
    exact Luck.bound G.gen few (fun _ _ _ => make_lookup) (fun _ _ => fit) (fun raw i hi => old hc i hi raw) (hp ▸ a)
end KL
