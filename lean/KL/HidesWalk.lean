-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HidesWalk.lean: what a plan makes true of the leaves, tape by tape, and the play of its prover. -/
import KL.HidesPub
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

variable {p : ℕ} [Big p] {cfg : Config} {G : Ground p} {tosses : Tosses} {slots size : ℕ} {ω : Leaves (ZMod p)}
theorem Same.leaf {t t' : Tape p slots size} {s} (h : Same t t' s) (shape) : tapeLeaf t s shape = tapeLeaf t' s shape := by
  refine clip_congr fun l _ => ?_
  split_ifs with a b
  exacts [by rw [h a.1], by rw [h b.1], rfl]
theorem stacked_congr {σ σ' : Leaves (ZMod p)} {len} : ∀ {blocks : List Block}, (∀ i ∈ blocks.flatMap fun b => [b.τ, b.load], σ i = σ' i) →
    stacked len σ blocks = stacked len σ' blocks
  | [], _ => rfl
  | b :: bs, h => funext fun l => by
    rw [stacked, stacked, h b.τ (by simp), h b.load (by simp), stacked_congr fun i hi => h i (List.mem_append_right _ hi)]
theorem along_congr {σ σ' : Leaves (ZMod p)} : ∀ {parts : List (ℕ × Var)}, (∀ i ∈ parts.map (·.1), σ i = σ' i) → along σ parts = along σ' parts
  | [], _ => rfl
  | q :: qs, h => funext fun l => by rw [along, along, h q.1 (by simp), along_congr fun i hi => h i (.tail _ hi)]
theorem fair_sub (m) (es : List (ℕ × List Term × List Term)) (n) : let e := es.getD n (0, [], []); let all := es.flatMap fun e => e.2.1 ++ masked m e
    e.2.1 ⊆ all ∧ masked m e ⊆ all ∧ e.1 ≤ most (es.map (·.1)) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : es[n]?
  · simp [masked]
  · have := List.mem_of_getElem? e
    exact ⟨fun _ x => List.mem_flatMap.2 ⟨_, this, List.mem_append_left _ x⟩, fun _ x => List.mem_flatMap.2 ⟨_, this, List.mem_append_right _ x⟩, le_foldr_max (List.mem_map_of_mem this)⟩
theorem How.val_congr {σ σ' : Leaves (ZMod p)} {rand ρ} {how : How} (h : ∀ i ∈ how.reads, σ i = σ' i) : how.val ω rand σ ρ = how.val ω rand σ' ρ := by
  have key (ts : List Term) (g : ∀ i ∈ ids ts, σ i = σ' i) (e) : sumT σ e ts = sumT σ' e ts :=
    funext fun _ => sumT_congr ts g (fun _ _ => rfl) fun _ _ _ _ => rfl
  cases how <;> simp only [How.val, How.reads] at h ⊢
  case join => exact along_congr h
  case stack es => exact clip_congr fun l _ => congrFun (key _ (fun i hi => h i (mem_ids.2 ((mem_ids.1 hi).imp fun _ => .imp_left (entry_sub es _ ·)))) _) _
  case body => simp only [bodyVal, key _ h]
  case coefs => simp only [key _ h]
  case binary => rw [h _ (by simp)]
  case count => rw [h _ (by simp), countsF_congr fun q hq => h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))]
  case rows => exact stacked_congr h
  case eval x w _ _ _ => rw [h x (by simp), h w (by simp)]
  case folded => rw [h _ (.head _)]
  case foldAt w _ z _ => rw [h w (by simp), h z (by simp)]
  case ghost => exact Ghost.congr _ h
  case low ts => simp only [bodyVal, cube, fun e => sumT_congr (e := e) (ρ := 0) ts (under_congr h) (fun _ _ => rfl) fun _ _ _ _ => rfl]
  case extCoefs now k rest ts D =>
    refine congrArg _ (funext fun l => congrFun (congrArg _ (funext fun x => ?_)) _)
    refine cube_sumT_congr _ _ (past_congr h).1 (fun j hj _ => ?_) fun _ _ _ _ => rfl
    by_cases e : j = k
    · simp [e]
    · simp only [update_of_ne e]; exact (past_congr h).2 j hj
  case extCube now ks rest ts D =>
    refine congrArg _ (funext fun l => congrFun (congrArg _ (funext fun x => ?_)) _)
    exact cube_sumT_congr _ _ (past_congr h).1 (fun j hj _ => if_congr .rfl rfl ((past_congr h).2 j hj)) fun _ _ _ _ => rfl
  case thirdCoefs now k rest ts D =>
    have g := viewG_congr h
    refine congrArg _ (funext fun l => congrFun (congrArg _ (funext fun x => ?_)) _)
    refine cube_sumT_congr _ _ (fun i a => g i (List.mem_append_left _ a)) (fun j hj _ => ?_) fun _ _ _ _ => rfl
    by_cases e : j = k
    · simp [e]
    · simp only [update_of_ne e]
      unfold past coinsAt; split; swap; · rfl
      rw [g j.2 (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hj, decide_eq_true ‹_›⟩)))]
  case thirdStack n m es =>
    exact thirdStack_congr (ω := ω) (rand := rand) (rand' := rand) (ρ := ρ) (now := n) fun us sub => sumT_congr _ (fun i hi => viewG_congr h i (List.mem_append_left _ (mem_ids.2 ((mem_ids.1 hi).imp fun _ => .imp_left (sub ·))))) (fun k hk => by
      unfold coinsAt; rw [viewG_congr h k.2 (List.mem_append_right _ (List.mem_map_of_mem (mem_names.2 ((mem_names.1 hk).imp fun _ => .imp_left (sub ·)))))]) fun _ _ _ _ => rfl
  case lateMasks | fairFlag => rw [h _ (.head _)]
  case fairStack q _ m slot n es =>
    rw [h q (.head _)]
    generalize oddPart _ = k
    have g := ints_congr (σ := σ) (σ' := σ') ((k / 2 + 1 : ℕ) : ZMod k) fun i a => h i (.tail _ a)
    have key {us} (sub : us ⊆ es.flatMap fun e => e.2.1 ++ masked m e) : sumT (residues σ k) (fun _ => 0) us (coinsAt (residues σ k)) = sumT (residues σ' k) (fun _ => 0) us (coinsAt (residues σ' k)) :=
      sumT_congr _ (fun i hi => g i (List.mem_append_left _ (mem_ids.2 ((mem_ids.1 hi).imp fun _ => .imp_left (sub ·))))) (fun k hk => by
        unfold coinsAt residues; rw [g k.2 (List.mem_append_right _ (List.mem_map_of_mem (mem_names.2 ((mem_names.1 hk).imp fun _ => .imp_left (sub ·)))))]) fun _ _ _ _ => rfl
    exact congrArg _ (funext fun l => by rw [key (fair_sub m es _).1, key (fair_sub m es _).2.1])
  case lateCoefs q now k rest ts D =>
    rw [h q (.head _)]
    generalize oddPart _ = n
    have g := ints_congr (σ := σ) (σ' := σ') ((n / 2 + 1 : ℕ) : ZMod n) fun i a => h i (.tail _ a)
    refine funext fun l => congrArg (fun x : ZMod n => (x.val : ZMod p)) (congrFun (congrArg _ (funext fun x => ?_)) _)
    refine cube_sumT_congr _ _ (fun i a => g i (List.mem_append_left _ a)) (fun j hj _ => ?_) fun _ _ _ _ => rfl
    by_cases e : j = k
    · simp [e]
    · simp only [update_of_ne e]
      unfold past coinsAt residues; split; swap; · rfl
      rw [g j.2 (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hj, decide_eq_true ‹_›⟩)))]
  case lateStack q _ es =>
    rw [h q (.head _)]
    generalize oddPart _ = n
    have g := ints_congr (σ := σ) (σ' := σ') ((n / 2 + 1 : ℕ) : ZMod n) fun i a => h i (.tail _ a)
    refine congrArg _ (funext fun l => congrArg (fun x : ZMod n => (x.val : ZMod p)) ?_)
    exact sumT_congr _ (fun i hi => g i (List.mem_append_left _ (mem_ids.2 ((mem_ids.1 hi).imp fun _ => .imp_left (entry_sub es _ ·))))) (fun k hk => by
      unfold coinsAt residues; rw [g k.2 (List.mem_append_right _ (List.mem_map_of_mem (mem_names.2 ((mem_names.1 hk).imp fun _ => .imp_left (entry_sub es _ ·)))))]) fun _ _ _ _ => rfl
  case extStack es =>
    refine congrArg _ (funext fun l => ?_)
    exact sumT_congr _ (fun i hi => under_congr h i (List.mem_append_left _ (mem_ids.2 ((mem_ids.1 hi).imp fun _ => .imp_left (entry_sub es _ ·))))) (fun k hk => by
      unfold coinsAt; rw [under_congr h k.2 (List.mem_append_right _ (List.mem_map_of_mem (mem_names.2 ((mem_names.1 hk).imp fun _ => .imp_left (entry_sub es _ ·)))))]) fun _ _ _ _ => rfl

variable {h h' : Mind} {σ₀ σ σ' : Tape p slots size → Leaves (ZMod p)} {I : List ℕ}
theorem Priv.grow (a : Priv ω h σ₀ σ I) (fixed : h.z.fixed ⊆ h'.z.fixed) (sub : h.made ⊆ h'.made) (same : ∀ t, ∀ i ∈ h.ids, σ' t i = σ t i)
    (made : ∀ q ∈ h'.made, MadeOk ω h' σ' q ∨ q ∈ h.made) (dep : ∀ q ∈ h'.dep, DepOk h' σ' q ∨ q ∈ h.dep) :
    Priv ω h' σ₀ σ' I := by
  have up : h.ids ⊆ h'.ids := fun i hi => List.mem_append.2 ((List.mem_append.1 hi).imp (List.map_subset _ fixed ·) (List.map_subset _ sub ·))
  refine ⟨fun i hi => ⟨up (a.first i hi).1, fun t => (same t i (a.first i hi).1).trans ((a.first i hi).2 t)⟩, fun q hq => (made q hq).elim id fun hq => ?_,
    fun q hq => (dep q hq).elim id fun hq => ?_⟩
  · obtain ⟨b, now, ρ, c, d, e⟩ := a.made q hq
    refine ⟨fun _ x => up (b x), now, ρ, c, d, fun t => ?_⟩
    rw [same t _ (List.mem_append_right _ (List.mem_map_of_mem hq)), e]
    exact How.val_congr (fun i hi => (same t i (b hi)).symm)
  · obtain ⟨b, c⟩ := a.dep q hq
    exact ⟨up b, fun t t' e => by rw [same t _ b, same t' _ b, c t t' e]⟩
theorem most_some {α : Type} {f : α → Option ℕ} {l : List α} {d} (h : (l.mapM f).map most = some d) : ∀ x ∈ l, ∃ u ≤ d, f x = some u := fun x hx => by
  obtain ⟨_, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, all⟩ := mapM_eq 0 hl
  obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 (all x hx)
  exact ⟨u, le_foldr_max (List.mem_map.2 ⟨x, hx, by simp [e]⟩), e⟩
theorem Priv.deps (a : Priv ω h σ₀ σ I) {is d} (hd : h.look.deps is = some d) : ∀ i ∈ is, i ∈ h.ids ∧ ∀ t t', (∀ s < d, Same t t' s) → σ t i = σ t' i := fun i hi => by
  obtain ⟨u, le, e⟩ := most_some hd i hi
  exact (a.dep _ (mem_of_lookup e)).imp_right fun c t t' g => c t t' fun s hs => g s (hs.trans_le le)
theorem Priv.bound (a : Priv ω h σ₀ σ I) {ts d} (hd : h.look.bound ts = some d) :
    ids ts ⊆ h.ids ∧ ∀ t t', (∀ s < d, Same t t' s) → ∀ us ⊆ ts, ∀ e, Ok e → sumT (σ t) e us = sumT (σ t') e us := by
  have key u (hu : u ∈ ts) f (hf : f ∈ u.fs) : f.1.ids ⊆ h.ids ∧ ∀ t t', (∀ s < d, Same t t' s) → ∀ e ρ, Ok e → f.1.val (σ t) ρ (f.2.map (Aff.val e)) = f.1.val (σ t') ρ (f.2.map (Aff.val e)) := by
    obtain ⟨n, le, e⟩ := most_some hd f (List.mem_flatMap_of_mem hu hf)
    unfold Look.reach at e; split at e
    · rename_i i x slot top g
      cases e
      obtain ⟨-, _, _, -, -, v⟩ := a.made _ (mem_of_lookup g)
      refine ⟨fun j hj => List.mem_singleton.1 hj ▸ List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) (mem_of_lookup g)), fun t t' s e ρ he => ?_⟩
      refine (congrFun (v t) _).trans (Eq.trans ?_ (congrFun (v t') _).symm)
      have := x.val_le he
      simp only [How.val, clip, List.map_cons, List.headD_cons, (s (slot + x.val e) (by omega)).leaf]
    · exact ⟨fun i hi => (a.deps e i hi).1, fun t t' s _ _ _ => Head.congr _ (fun i hi => (a.deps e i hi).2 t t' fun j hj => s j (hj.trans_le le)) (fun _ _ => rfl) _⟩
  refine ⟨fun i hi => ?_, fun t t' s us sub e he => funext fun ρ => congrArg List.sum (List.map_congr_left fun u hu => congrArg _ (sumOver_congr _ he fun e he _ =>
    congrArg List.prod (List.map_congr_left fun f hf => (key u (sub hu) f hf).2 t t' s e ρ he)))⟩
  obtain ⟨u, hu, f, hf, hi⟩ := mem_ids.1 hi
  exact (key u hu f hf).1 hi
theorem Priv.boundL (a : Priv ω h σ₀ σ I) {q ks ts d} (hd : h.look.boundL q ks ts = some d) : q :: under (ids ts ++ ks.map (·.2)) ⊆ h.ids ∧ ∀ t t', (∀ s < d, Same t t' s) → σ t q = σ t' q ∧
    ∀ k, (∀ j ∈ ks, coinsAt (residues (σ t) k) j = coinsAt (residues (σ t') k) j) ∧ ∀ us ⊆ ts, ∀ e, Ok e → sumT (residues (σ t) k) e us = sumT (residues (σ t') k) e us := by
  obtain ⟨b, hb, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hd
  have key u (hu : u ∈ ts) f (hf : f ∈ u.fs) : under f.1.ids ⊆ h.ids ∧ ∀ t t', (∀ s < c, Same t t' s) → ∀ k e ρ, Ok e →
      f.1.val (residues (σ t) k) ρ (f.2.map (Aff.val e)) = f.1.val (residues (σ t') k) ρ (f.2.map (Aff.val e)) := by
    obtain ⟨n, le, e⟩ := most_some hc f (List.mem_flatMap_of_mem hu hf)
    unfold Look.reachL at e; split at e
    · rename_i i x q slot top w g
      obtain ⟨y, z, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨-, _, _, -, -, v⟩ := a.made _ (mem_of_lookup g)
      replace v : ∀ t, σ t (i / 8) = _ := v
      refine ⟨fun j hj => List.mem_singleton.1 (under_sub hj) ▸ List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) (mem_of_lookup g)), fun t t' s k e ρ he => ?_⟩
      have := x.val_le he
      have : σ t (i / 8) [x.val e] = σ t' (i / 8) [x.val e] := by
        simp only [v, How.val, clip, List.headD_cons, (a.deps z q (.head _)).2 t t' fun j hj => s j (by omega), funext (s (slot + x.val e) (by omega)).leaf]
      simp only [Head.val, residues, ints, List.map_cons, List.map_nil, this]; rfl
    · exact ⟨fun i hi => (a.deps e i hi).1, fun t t' s _ _ _ _ => Head.congr _ (ints_congr _ fun i hi => (a.deps e i hi).2 t t' fun j hj => s j (hj.trans_le le)) (fun _ _ => rfl) _⟩
  refine ⟨List.cons_subset.2 ⟨(a.deps hb q (.head _)).1, fun i hi => ?_⟩, fun t t' s => ⟨(a.deps hb q (.head _)).2 t t' fun j x => s j (by omega), fun k => ⟨fun j x => ?_, fun us sub e he => funext fun ρ =>
    congrArg List.sum (List.map_congr_left fun u hu => congrArg _ (sumOver_congr _ he fun e he _ => congrArg List.prod (List.map_congr_left fun f hf => (key u (sub hu) f hf).2 t t' (fun j x => s j (by omega)) k e ρ he)))⟩⟩⟩
  · exact (mem_under hi).elim (fun ⟨u, hu, f, hf, x⟩ => (key u hu f hf).1 x) fun x => (a.deps hb _ (.tail _ x)).1
  · unfold coinsAt residues
    rw [ints_congr _ (fun i y => (a.deps hb i (.tail _ y)).2 t t' fun j x => s j (by omega)) _ (List.mem_map_of_mem x)]
theorem Priv.sumL (a : Priv ω h σ₀ σ I) {q ts d} (hd : h.look.boundL q (names ts) ts = some d) {t t'} (s : ∀ s < d, Same t t' s) (k) {us} (sub : us ⊆ ts) :
    sumT (residues (σ t) k) (fun _ => 0) us (coinsAt (residues (σ t) k)) = sumT (residues (σ t') k) (fun _ => 0) us (coinsAt (residues (σ t') k)) := by
  obtain ⟨x, y⟩ := ((a.boundL hd).2 t t' s).2 k
  rw [y us sub _ ok_zero]
  exact sumT_congr _ (fun _ _ => rfl) (fun j hj => x j (mem_names.2 ((mem_names.1 hj).imp fun _ => .imp_left (sub ·)))) fun _ _ _ _ => rfl
theorem Priv.boundG (a : Priv ω h σ₀ σ I) {ts d} (hd : h.look.boundG ts = some d) : (Ghost.sum [] ts).ids ⊆ h.ids ∧ ∀ t t', (∀ s < d, Same t t' s) → ∀ us ⊆ ts,
    sumT (viewG (σ t)) (fun _ => 0) us (coinsAt (viewG (σ t))) = sumT (viewG (σ t')) (fun _ => 0) us (coinsAt (viewG (σ t'))) := by
  have key u (hu : u ∈ ts) f (hf : f ∈ u.fs) : under (f.1.ids ++ f.1.names.map (·.2)) ⊆ h.ids ∧ ∀ t t', (∀ s < d, Same t t' s) → ∀ e, Ok e →
      f.1.val (viewG (σ t)) (coinsAt (viewG (σ t))) (f.2.map (Aff.val e)) = f.1.val (viewG (σ t')) (coinsAt (viewG (σ t'))) (f.2.map (Aff.val e)) := by
    obtain ⟨n, le, g⟩ := most_some hd f (List.mem_flatMap_of_mem hu hf)
    unfold Look.reachG at g; split at g
    · rename_i i x slot top m
      obtain ⟨two, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 g
      obtain ⟨-, _, _, -, -, v⟩ := a.made _ (mem_of_lookup m)
      replace v : ∀ t, σ t (i / 8) = _ := v
      refine ⟨fun j hj => List.mem_singleton.1 (under_sub hj) ▸ List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) (mem_of_lookup m)), fun t t' s e he => ?_⟩
      have := x.val_le he
      have same k : σ t (i / 8) [x.val e, k] = σ t' (i / 8) [x.val e, k] := by
        rw [v, v]; exact ite_congr rfl (fun _ => by rw [List.dropLast_cons_cons, List.dropLast_singleton]; beta_reduce; rw [List.headD_cons, funext (s (slot + x.val e) (by omega)).leaf]) fun _ => rfl
      simp only [Head.val, viewG, two, pairOf, List.map_cons, List.map_nil, List.cons_append, List.nil_append, same]
    · refine ⟨fun i hi => (a.deps g i hi).1, fun t t' s e _ => ?_⟩
      have := viewG_congr fun i hi => (a.deps g i hi).2 t t' fun j hj => s j (hj.trans_le le)
      exact Head.congr _ (fun i hi => this i (List.mem_append_left _ hi)) (fun k hk => by unfold coinsAt; rw [this _ (List.mem_append_right _ (List.mem_map_of_mem hk))]) _
  refine ⟨fun i hi => ?_, fun t t' s us sub => congrArg List.sum (List.map_congr_left fun u hu => congrArg (HMul.hMul (u.coef : Gf)) (sumOver_congr _ ok_zero fun e he _ =>
    congrArg List.prod (List.map_congr_left fun f hf => (key u (sub hu) f hf).2 t t' s e he)))⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  obtain ⟨hj, x⟩ := List.mem_filter.1 hj
  rcases List.mem_append.1 hj with y | y
  · obtain ⟨u, hu, f, hf, y⟩ := mem_ids.1 y
    exact (key u hu f hf).1 (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_append_left _ y, x⟩))
  · obtain ⟨k, z, rfl⟩ := List.mem_map.1 y
    obtain ⟨u, hu, f, hf, z⟩ := mem_names.1 z
    exact (key u hu f hf).1 (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map_of_mem z), x⟩))
theorem Priv.needs (a : Priv ω h σ₀ σ I) {how d} (hd : h.look.needs how = some d) (ρ) :
    how.reads ⊆ h.ids ∧ ∀ t t', (∀ s < d, Same t t' s) → how.val ω (tapeLeaf t) (σ t) ρ = how.val ω (tapeLeaf t') (σ t') ρ := by
  cases how
  case longs =>
    cases hd
    refine ⟨nofun, fun t t' s => clip_congr fun l hl => ?_⟩
    obtain _ | ⟨b, _⟩ := hl
    rw [funext (s _ (by simp; omega)).leaf]
  case fairFlag q _ _ _ =>
    obtain ⟨y, z, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact ⟨fun i hi => (a.deps z i hi).1, fun t t' s => funext fun _ => if_congr (and_congr (by rw [(a.deps z q (.head _)).2 t t' fun j x => s j (by omega)])
      (forall₂_congr fun j _ => by rw [funext (s _ (by omega)).leaf])) rfl rfl⟩
  case lateMasks q _ _ _ =>
    obtain ⟨y, z, rfl⟩ := Option.map_eq_some_iff.1 hd
    refine ⟨fun i hi => (a.deps z i hi).1, fun t t' s => clip_congr fun l hl => ?_⟩
    obtain _ | ⟨b, _⟩ := hl
    rw [(a.deps z q (.head _)).2 t t' fun j x => s j (by omega), funext (s _ (by simp; omega)).leaf]
  case lateStack es =>
    refine ⟨(a.boundL hd).1, fun t t' s => ?_⟩
    simp only [How.val]; rw [((a.boundL hd).2 t t' s).1]
    exact clip_congr fun l _ => by rw [a.sumL hd s _ (entry_sub es _)]
  case fairStack m _ _ es =>
    obtain ⟨y, z, rfl⟩ := Option.map_eq_some_iff.1 hd
    refine ⟨(a.boundL z).1, fun t t' s => ?_⟩
    have s' j (x : j < y) := s j (by omega)
    simp only [How.val]; rw [((a.boundL z).2 t t' s').1]
    refine clip_congr fun l _ => ?_
    obtain ⟨b, c, d⟩ := fair_sub m es (l.headD 0)
    rw [a.sumL z s' _ b, a.sumL z s' _ c, funext (s _ (by omega)).leaf]
  case lateCoefs q now k rest ts D =>
    refine ⟨(a.boundL hd).1, fun t t' s => ?_⟩
    obtain ⟨x, y⟩ := (a.boundL hd).2 t t' s
    simp only [How.val]; rw [x]
    generalize oddPart _ = n
    refine funext fun l => congrArg (fun x : ZMod n => (x.val : ZMod p)) (congrFun (congrArg _ (funext fun x => ?_)) _)
    rw [(y n).2 _ (fun _ x => x) _ ok_zero]
    refine cube_sumT_congr _ _ (fun _ _ => rfl) (fun j hj _ => ?_) fun _ _ _ _ => rfl
    by_cases e : j = k
    · simp [e]
    · simp only [update_of_ne e]
      unfold past; split; swap; · rfl
      exact (y n).1 j (List.mem_filter.2 ⟨hj, decide_eq_true ‹_›⟩)
  case thirdStack => exact (a.boundG hd).imp_right fun c t t' s => thirdStack_congr (c t t' s)
  case pairs =>
    cases hd
    refine ⟨nofun, fun t t' s => clip_congr fun l hl => ?_⟩
    obtain _ | ⟨b, _ | ⟨_, ⟨⟩⟩⟩ := hl
    simp only [List.dropLast, List.headD_cons]
    rw [funext (s _ (by omega)).leaf]
  case random => cases hd; exact ⟨nofun, fun t t' s => (s _ (Nat.lt_succ_self _)).leaf _⟩
  case scalars =>
    cases hd
    refine ⟨nofun, fun t t' s => clip_congr fun l hl => ?_⟩
    obtain _ | ⟨b, ⟨⟩⟩ := hl
    rw [(s _ (by simp; omega)).leaf]
  case words => cases hd; exact ⟨nofun, fun t t' s => funext fun l => congrFun ((s _ (Nat.lt_succ_self _)).leaf _) _⟩
  case elems =>
    cases hd
    refine ⟨nofun, fun t t' s => clip_congr fun l hl => ?_⟩
    obtain _ | ⟨b, _⟩ := hl
    rw [wordsOf, wordsOf, (s _ (by simp; omega)).leaf]
  case body => exact (a.bound hd).imp_right fun c t t' s => clip_congr fun l hl => by rw [c t t' s _ (fun _ x => x) _ (ok_envAt hl)]
  case coefs => exact (a.bound hd).imp_right fun c t t' s => by simp only [How.val, c t t' s _ (fun _ x => x) _ ok_zero]
  case stack es => exact (a.bound hd).imp_right fun c t t' s => clip_congr fun l _ => by rw [c t t' s _ (entry_sub es _) _ ok_zero]
  all_goals exact ⟨fun i hi => (a.deps hd i hi).1, fun t t' s => How.val_congr (rand := tapeLeaf t) fun i hi => (a.deps hd i hi).2 t t' s⟩
theorem How.clip_val {how : How} {s} (e : how.shape = some s) (t : Tape p slots size) (σ ρ) : clip s (how.val ω (tapeLeaf t) σ ρ) = how.val ω (tapeLeaf t) σ ρ := by
  cases how <;> cases e <;> first | exact clip_clip _ _ | (rename_i g; cases g <;> exact clip_clip _ _)
theorem ghostVal_congr {σ σ' : Leaves (ZMod p)} {f q} (e : ghostLeaf f = some q) (h : ∀ i ∈ q.2.2, σ i = σ' i) : ghostVal G σ f = ghostVal G σ' f := by
  cases f <;> cases e <;> simp only [ghostVal]
  · exact Table.ref_congr _ fun i a b => h i (List.mem_filter.2 ⟨a, decide_eq_true b⟩)
  rotate_right; · rw [Props.world_congr _ h]
  rotate_right; · exact Ghost.congr _ h
  all_goals simp only [Word.ids, List.forall_mem_cons] at h; simp only [Near.val, h]

variable {owed : Props} {plan : Plan}
theorem Priv.own (a : Priv ω h σ₀ σ I) {id how} (hs : h.step cfg owed plan slots size (.own id how) = some h') {ρ} (hρ : Lively h.z.now ρ) :
    Priv ω h' σ₀ (fun t => update (σ t) id (how.val ω (tapeLeaf t) (σ t) ρ)) I ∧ id ∉ h.z.ids ∧ h'.z = h.z ∧ h'.left = h.left := by
  simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hs
  obtain ⟨d, hd, ⟨new, ok⟩, rfl⟩ := hs
  have same (t y) : ∀ i ∈ h.ids, update (σ t) id y i = σ t i := fun i hi => update_of_ne (ne_of_mem_of_not_mem hi new) _ _
  have rd := a.needs hd ρ
  refine ⟨a.grow (fun _ x => x) (List.subset_cons_self _ _) (fun t => same t _) (List.forall_mem_cons.2 ⟨.inl ?_, fun _ => .inr⟩)
    (List.forall_mem_cons.2 ⟨.inl ⟨by simp [Mind.ids], fun t t' e => by simpa only [update_self] using rd.2 t t' e⟩, fun _ => .inr⟩), fun x => new (List.mem_append_left _ x), rfl, rfl⟩
  refine ⟨fun i hi => ?_, _, ρ, hρ, ok, fun t => (update_self ..).trans (How.val_congr fun i hi => (same t _ i (rd.1 hi)).symm)⟩
  have := rd.1 hi
  simp only [Mind.ids, List.mem_append, List.map_cons, List.mem_cons] at this ⊢
  tauto
theorem Priv.next (a : Priv ω h σ₀ σ I) {keep n} (hs : h.step cfg owed plan slots size (.next keep n) = some h') (ρ) :
    ∃ m, h.left = m :: h'.left ∧ step cfg h.z m = some h'.z ∧ (∀ t, Takes h'.z keep (σ t) m) ∧ Priv ω h' σ₀ (fun t => after G tosses h.z.now ρ keep (σ t) m) I := by
  cases keep <;> simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hs
  swap
  · obtain ⟨m, hm, z, hz, q, hq, how, made, fit, rfl⟩ := hs
    obtain ⟨-, _, _, -, -, v⟩ := a.made _ (mem_of_lookup made)
    refine ⟨m, List.eq_cons_of_mem_head? hm, hz, fun t u hu => ?_, a.grow (step_cases hz).fixed_sub (fun _ x => x) (fun t i _ => ?_) (fun _ => .inr) fun _ => .inr⟩
    · obtain rfl := Option.some.inj (hq.symm.trans hu)
      refine ⟨fun s e => ?_, fun e _ => by simpa [e] using fit⟩
      rw [show σ t q.1 = _ from v t]; exact How.clip_val (And.left (b := width q.1 = 16 ∨ how.short) (by simpa [show q.2 = _ from e] using fit)) ..
    · cases m <;> first | rfl | cases hq
  obtain ⟨m, hm, z, hz, ⟨new, plain⟩, rfl⟩ := hs
  have s := step_cases hz
  refine ⟨m, List.eq_cons_of_mem_head? hm, hz, fun t u hu => ⟨by simp [plain u hu], nofun⟩, a.grow s.fixed_sub (fun _ x => x) (fun t i hi => after_old fun x => new i x hi) (fun _ => .inr)
    fun q hq => (List.mem_append.1 hq).imp_left fun x => And.imp_left (a := q.1 ∈ m.news) (fun y => List.mem_append_left _ (s.news.1 ▸ List.mem_append_left _ y)) ?_⟩
  clear hq; revert q
  cases s <;> simp only [Look.newDeps, List.forall_mem_map, Option.mem_toList, List.not_mem_nil, false_imp_iff, implies_true, after, act, Bool.false_eq_true, if_false, update_self]
  case draw apart _ _ _ => exact fun q hq => ⟨List.mem_map_of_mem hq, fun t t' _ => by simp only [make_new apart hq]⟩
  case query f M _ _ _ _ _ _ _ _ _ => exact fun d hd => ⟨List.mem_cons_self, fun t t' g => by simp only [(a.deps hd f (by simp)).2 t t' g, (a.deps hd M (by simp)).2 t t' g]⟩
  case define => exact fun d hd => ⟨List.mem_cons_self, fun t t' g => clip_congr fun l hl => by rw [(a.bound hd).2 t t' g _ (fun _ x => x) _ (ok_envAt hl)]⟩
  case ghost hq _ _ =>
    simp only [hq, Option.bind_some, Option.map_eq_some_iff, Option.elim, Move.news]
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨List.mem_cons_self, fun t t' g => by simp only [update_self]; exact ghostVal_congr hq fun i hi => (a.deps hd i hi).2 t t' g⟩
theorem Priv.other (a : Priv ω h σ₀ σ I) {x} (hs : h.step cfg owed plan slots size x = some h') (h1 : ∀ id how, x ≠ .own id how) (h2 : ∀ src vs, x ≠ .next src vs) :
    Priv ω h' σ₀ σ I ∧ h'.z = h.z ∧ h'.left = h.left := by
  cases x
  case own => exact absurd rfl (h1 _ _)
  case next => exact absurd rfl (h2 _ _)
  all_goals simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hs
  case know => obtain ⟨P, -, -, rfl⟩ := hs; split <;> exact ⟨⟨a.1, a.2, a.3⟩, rfl, rfl⟩
  case hope => obtain ⟨-, rfl⟩ := hs; exact ⟨⟨a.1, a.2, a.3⟩, rfl, rfl⟩
  case drop => subst hs; exact ⟨⟨a.1, a.2, a.3⟩, rfl, rfl⟩

/-- The words that were sent are the columns of their leaves. -/
def Sent (z : State) (σ : Leaves (ZMod p)) (words : Iop.Words ℕ) : Prop := ∀ f ∈ z.oracles, f ∈ z.ids ∧ ∃ word,
  @List.lookup _ _ instBEqOfDecidableEq f words = some word ∧ ∀ a b, (f, [a, b]) ∈ z.fixed → ∀ place ≤ a, word.2 place = columnAt (width f) (b + 1) (σ f) place
theorem Sent.mono {z z' : State} {σ σ' : Leaves (ZMod p)} {words} (a : Sent z σ words) (h1 : z.ids ⊆ z'.ids) (h2 : ∀ q ∈ z'.fixed, q ∈ z.fixed ∨ q.1 ∉ z.ids)
    (same : ∀ i ∈ z.ids, σ' i = σ i) : ∀ f ∈ z.oracles, f ∈ z'.ids ∧ ∃ word,
    @List.lookup _ _ instBEqOfDecidableEq f words = some word ∧ ∀ a b, (f, [a, b]) ∈ z'.fixed → ∀ place ≤ a, word.2 place = columnAt (width f) (b + 1) (σ' f) place := fun f hf => by
  obtain ⟨b, word, c, d⟩ := a f hf
  exact ⟨h1 b, word, c, fun x y e => same f b ▸ d x y ((h2 _ e).resolve_right (· b))⟩
theorem play_next {α : Type} {result : Leaves (ZMod p) → Coins (ZMod p) → α} {keeps rand z₀ z z' done m ms src vs as given sent} {σ : Leaves (ZMod p)}
    (a : Pub cfg G tosses z₀ z done σ) (hz : step cfg z m = some z') (b : Sent z σ (sent.reverse ++ given)) :
    let σ' := after G tosses z.now (tossed G tosses done).coins src σ m
    ∃ sent', Sent z' σ' (sent'.reverse ++ given) ∧
      (prover cfg G ω rand result keeps (.next src vs :: as) (m :: ms) z σ (tossed G tosses done).coins).play tosses given (movesOf σ done) sent =
      (prover cfg G ω rand result keeps as ms z' σ' (tossed G tosses (done ++ [m])).coins).play tosses given (movesOf σ' (done ++ [m])) sent' := by
  intro σ'
  have s := step_cases hz
  have keep : ∀ i ∈ z.ids, σ' i = σ i := s.keeps
  have old := b.mono s.ids s.fixed keep
  rw [movesOf_snoc, a.moves fun i hi => keep i (a.shown hi), tossed_snoc]
  simp only [prover, hz, Option.getD_some]
  cases s
  case draw =>
    refine ⟨sent, old, ?_⟩
    simp only [Iop.Prover.play]
    rw [tossed_count (G := G) (tosses := tosses) (by simp) (by simp) (by simp) (by simp)]
    simp only [σ', after, Tossed.step, Move.seen, a.now, rawAt]
  case send => exact ⟨sent, old, rfl⟩
  case commit id n rows new hn _ hr =>
    refine ⟨_, ?_, rfl⟩
    intro f hf
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append, List.lookup_cons]
    by_cases e : f = id
    · subst e
      refine ⟨List.mem_cons_self, (⟨n, width f * rows⟩, columnAt (width f) rows (σ f)), by simp, fun x y g place hp => ?_⟩
      obtain ⟨rfl, rfl⟩ : x = n - 1 ∧ y = rows - 1 := by simpa using (List.mem_cons.1 g).resolve_right fun g => new (mem_ids_of g)
      rfl
    · simpa [beq_false_of_ne e] using old f ((List.mem_cons.1 hf).resolve_left e)
  case query id f M s i r new hf shape hM _ _ =>
    refine ⟨sent, old, ?_⟩
    obtain ⟨-, word, c, d⟩ := b f hf
    simp only [Iop.Prover.play, Tossed.step, Move.seen, keep M (a.shown hM), List.filterMap_cons, List.filterMap_nil, c, List.map_cons, List.map_nil]
    rw [List.map_congr_left fun place hp => ?_]
    · rfl
    have mem := List.mem_dedup.1 hp
    have lt := List.idxOf_lt_length_iff.2 mem
    have back := List.getElem_idxOf lt
    rw [List.getElem_map, List.getElem_range] at back
    rw [d _ _ (mem_of_lookup shape) place (Nat.le_of_lt_succ (placesOf_lt i.top.succ_pos _ hp))]
    refine writeAt_congr fun l hl => ?_
    simp only [σ', after, act, update_self]
    rw [clip_in (shape := [s.top, r.top]) _ (.cons (Nat.le_of_lt_succ (by simpa using lt)) hl), List.headD_cons, List.tail_cons, back]
  all_goals exact ⟨sent, old, by simp only [Move.seen, List.append_nil]; rfl⟩

theorem How.val_coins {how : How} {now rand ρ ρ'} {τ : Leaves (ZMod p)} (b : how.bare) (ok : how.ok now slots size) (e : Ext now ρ ρ') : how.val ω rand τ ρ = how.val ω rand τ ρ' := by
  cases how <;> cases b <;> replace ok := of_decide_eq_true ok
  case body => exact bodyVal_congr ok.1 (fun _ _ => rfl) e
  case coefs k rest ts D =>
    refine funext fun l => congrArg (coefsOf D · _) (funext fun x => cube_sumT_congr _ _ (fun _ _ => rfl) (fun j hj n => ?_) fun _ _ _ _ => rfl)
    by_cases u : j = k; · subst u; rw [update_self, update_self]
    rw [update_of_ne u, update_of_ne u, e j ((ok.1.1 j hj).resolve_right fun m => (List.mem_cons.1 m).elim u n)]
  case stack es => exact clip_congr fun l _ => sumT_congr _ (fun _ _ => rfl) (fun j hj => (e j ((ok.1 j (mem_names.2 ((mem_names.1 hj).imp fun _ => .imp_left (entry_sub es _ ·)))).resolve_right nofun)).symm) fun _ _ _ _ => rfl
theorem Ran.grow {z₀ done ρ} (k : Ran G tosses h done σ) (a : ∀ t, Pub cfg G tosses z₀ h.z done (σ t)) (same : ∀ t, ∀ i ∈ h.z.ids, σ' t i = σ t i) (e : Ext (tossed G tosses done).now (tossed G tosses done).coins ρ)
    {id ps ts} (m : .define id ps ts ∈ done) (n : h.made.lookup id = none) (t) : σ' t id = bodyVal (σ' t) ρ ps [] ts :=
  let ⟨x, y, c, _⟩ := (a t).did _ m; (same t _ x).trans ((k id ps ts m n t).trans (bodyVal_congr c (fun i hi => (same t i (y hi)).symm) ((a t).now ▸ e)))
theorem Timed.grow {done done'} (k : Timed G tosses h done σ) (a : Priv ω h σ₀ σ I) (same : ∀ t, ∀ i ∈ h.ids, σ' t i = σ t i) (le : (tossed G tosses done).now ≤ (tossed G tosses done').now)
    (e : Ext (tossed G tosses done).now (tossed G tosses done).coins (tossed G tosses done').coins) : Timed G tosses h done' σ' := fun q m b =>
  let ⟨now, u, ok, v⟩ := k q m b
  ⟨now, u.trans le, ok, fun t => (same t _ (List.mem_append_right _ (List.mem_map_of_mem m))).trans ((v t).trans ((How.val_congr fun i hi => (same t i ((a.made q m).1 hi)).symm).trans (How.val_coins b ok fun j c => e j (c.trans_le u))))⟩
theorem Mind.next_same {keep n m} (hs : h.step cfg owed plan slots size (.next keep n) = some h') (hm : h.left = m :: h'.left) (ρ) (τ : Leaves (ZMod p)) : h'.made = h.made ∧ ∀ i ∈ h.ids, after G tosses h.z.now ρ keep τ m i = τ i := by
  cases keep <;> simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hs
  · obtain ⟨m', e, z, -, ⟨new, -⟩, rfl⟩ := hs; rw [hm] at e; cases e
    exact ⟨rfl, fun i hi => after_old fun x => new i x hi⟩
  obtain ⟨m', e, z, -, q, hq, how, -, -, rfl⟩ := hs; rw [hm] at e; cases e
  exact ⟨rfl, fun i _ => by cases m <;> first | rfl | cases hq⟩
/-- **The walk along a plan.** -/
theorem walkTimed {z₀ : State} : ∀ (acts : List Act) {h : Mind} {done} {σ : Tape p slots size → Leaves (ZMod p)}, (∀ t, Pub cfg G tosses z₀ h.z done (σ t)) → Priv ω h σ₀ σ I →
    acts.foldlM (fun h a => h.step cfg owed plan slots size a) h = some h' →
    ∃ done' σ', done' ++ h'.left = done ++ h.left ∧ (∀ t, Pub cfg G tosses z₀ h'.z done' (σ' t)) ∧ (Priv ω h' σ₀ σ' I ∧ (Timed G tosses h done σ → Timed G tosses h' done' σ') ∧ (Ran G tosses h done σ → Ran G tosses h' done' σ')) ∧
      ∀ {α : Type} (result : Leaves (ZMod p) → Coins (ZMod p) → α) keeps t given sent, Sent h.z (σ t) (sent.reverse ++ given) → ∃ sent', Sent h'.z (σ' t) (sent'.reverse ++ given) ∧
        (prover cfg G ω (tapeLeaf t) result keeps acts h.left h.z (σ t) (tossed G tosses done).coins).play tosses given (movesOf (σ t) done) sent =
        ⟨movesOf (σ' t) done', result (visible h'.z (σ' t)) (tossed G tosses done').coins, keeps h'.z (σ' t) (tossed G tosses done').coins, sent'⟩
  | [], h, done, σ, a, b, e => by
    obtain rfl : h = h' := Option.some.inj e
    exact ⟨done, σ, rfl, a, ⟨b, id, id⟩, fun _ _ _ _ sent hs => ⟨sent, hs, by simp only [prover, Iop.Prover.play]⟩⟩
  | x :: acts, h, done, σ, a, b, e₀ => by
    rw [List.foldlM_cons] at e₀
    obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.1 e₀
    cases x
    case own id how =>
      obtain ⟨c, new, hz, hl⟩ := b.own hg ((a 0).now ▸ tossed_lively (G := G) (tosses := tosses) done)
      have same (t y) : ∀ i ∈ h.z.ids, update (σ t) id y i = σ t i := fun i hi => update_of_ne (ne_of_mem_of_not_mem hi new) _ _
      obtain ⟨done', σ', r1, r2, r3, r4⟩ := walkTimed acts (done := done) (fun t => hz ▸ (a t).congr (same t _)) c e
      refine ⟨done', σ', hl ▸ r1, r2, ⟨r3.1, fun k => r3.2.1 fun q m bare => ?_, fun k => r3.2.2 fun i ps ts m n => k.grow a (fun t => same t _) (.refl _ _) m ?_⟩, fun result keeps t given sent hs => ?_⟩
      · simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hg
        obtain ⟨d, hd, ⟨new, ok⟩, rfl⟩ := hg
        have old (t y) : ∀ i ∈ h.ids, update (σ t) id y i = σ t i := fun i hi => update_of_ne (ne_of_mem_of_not_mem hi new) _ _
        obtain rfl | m := List.mem_cons.1 m; swap; · exact k.grow b (fun t => old t _) le_rfl (fun _ _ => rfl) q m bare
        refine ⟨_, (a 0).now.le, ok, fun t => (update_self ..).trans (Eq.trans ?_ (How.val_congr (σ := σ t) fun i hi => (old t _ i ((b.needs hd 0).1 hi)).symm))⟩
        cases how <;> cases bare <;> rfl
      · simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hg
        obtain ⟨d, -, -, rfl⟩ := hg
        simp only [List.lookup_cons] at n; split at n; exacts [(nomatch n), n]
      have := r4 result keeps t given sent (hz ▸ hs.mono (fun _ x => x) (fun _ => .inl) (same t _))
      rw [(a t).moves fun i hi => same t _ i ((a t).shown hi), hz, hl] at this
      simpa only [prover] using this
    case next src vs =>
      obtain ⟨m, hl, hz, fit, c⟩ := b.next (G := G) (tosses := tosses) hg (tossed G tosses done).coins
      obtain ⟨done', σ', r1, r2, r3, r4⟩ := walkTimed acts (fun t => (a t).step hz (fit t)) c e
      refine ⟨done', σ', by simp [r1, hl], r2, ⟨r3.1, fun k => r3.2.1 fun q u => k.grow b (fun t => (Mind.next_same hg hl _ _).2) ?_ (by rw [tossed_snoc]; exact Tossed.ext _ _) q ((Mind.next_same (G := G) (tosses := tosses) hg hl 0 0).1 ▸ u),
        fun k => r3.2.2 fun i ps ts u n t => ?_⟩, fun result keeps t given sent hs => ?_⟩
      · rw [tossed_snoc]; cases m <;> first | exact le_rfl | exact Nat.le_succ _
      · rw [(Mind.next_same (G := G) (tosses := tosses) hg hl 0 0).1] at n
        obtain u | u := List.mem_append.1 u; · exact k.grow a (fun t => (step_cases hz).keeps) (by rw [tossed_snoc]; exact Tossed.ext _ _) u n t
        cases List.mem_singleton.1 u
        cases src; swap
        · simp only [Mind.step, Option.bind_eq_some_iff, hl, List.head?_cons, Option.some.injEq] at hg
          obtain ⟨_, rfl, _, -, _, ⟨⟩, _, x, -⟩ := hg; cases n.symm.trans x
        have s := step_cases hz; generalize g.z = z' at s
        cases s with | define new clean closed _ =>
        rw [tossed_snoc]; exact (update_self ..).trans (bodyVal_congr closed (fun j hj => (update_of_ne (ne_of_mem_of_not_mem (clean j hj).1 new) ..).symm) (.refl _ _))
      obtain ⟨sent', hs', eq⟩ := play_next (a t) hz hs
      rw [hl, eq]
      exact r4 result keeps t given sent' hs'
    all_goals
      obtain ⟨c, hz, hl⟩ := b.other hg nofun nofun
      have made : g.made = h.made := by
        simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hg
        first | (obtain ⟨P, -, -, rfl⟩ := hg; split <;> rfl) | (obtain ⟨-, rfl⟩ := hg; rfl) | (subst hg; rfl)
      obtain ⟨done', σ', r1, r2, r3, r4⟩ := walkTimed acts (done := done) (fun t => hz ▸ a t) c e
      refine ⟨done', σ', hl ▸ r1, r2, ⟨r3.1, fun k => r3.2.1 fun q u => k q (made ▸ u), fun k => r3.2.2 fun i ps ts u n => k i ps ts u (made ▸ n)⟩, fun result keeps t given sent hs => ?_⟩
      have := r4 result keeps t given sent (hz ▸ hs)
      rw [hz, hl] at this
      simpa only [prover] using this
theorem Timed.made {view} {S : Programs} {batch : Bool} {done} (e : done = if batch then S.online false else (S.offline false).moves) (k : Timed G tosses h done σ) (r : Ran G tosses h done σ) (hides : h.look.hides S batch view) (t id how)
    (m : .made id how ∈ view.solve) (b : how.bare) : σ t id = how.val 0 0 (σ t) (tossed G tosses done).coins := by
  obtain ⟨_, -, g⟩ := (Option.any_eq_true ..).1 (of_decide_eq_true hides).2
  obtain u | ⟨n, u⟩ := of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true g).2.2 _ m)
  · obtain ⟨_, -, -, v⟩ := k _ (mem_of_lookup u) b; exact v t
  obtain ⟨x, a, u⟩ := List.any_eq_true.1 u
  split at u; swap; · cases u
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true u; exact r _ _ _ (e ▸ a) n t
end KL
