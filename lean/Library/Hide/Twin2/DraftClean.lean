-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/DraftClean.lean: the batch's half of DraftOk. Where the first attempt is regular and small and its searches find their numbers, the addresses of a
draft's log differ and lie in draftBox N, no input has one of the uses 6, 23, 24, 26, and the log is short (draft_clean, draft_length, draftOk_clean).
About definitions, not programs.
-/
import Hide.Twin2.StartClean
import Hide.Twin2.DraftPlay

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {A Name α : Type}

/-! ## 1. One proof, at any injective addresses -/

def isTree : Ad → Bool
  | .leaf _ _ | .part _ _ _ | .four _ _ | .node _ _ _ => true
  | _ => false

/-- The log's addresses are i of distinct addresses below N with the mark b. -/
def Marks (i : Ad → A) (N : ℕ) (b : Bool) (log : List (Addr.Entry A)) : Prop :=
  ∃ l : List Ad, log.map (·.1) = l.map i ∧ l.Nodup ∧ ∀ a ∈ l, AdBelow N a ∧ isTree a = b

variable (ω : A → Digest) (i : Ad → A) {N : ℕ}

theorem trees_marks (sent : Oracles Name) (few : sent.length ≤ N) (small : (treeLogs ω i sent 0).length < N) : Marks i N true (treeLogs ω i sent 0) := by
  rw [treeLogs_eq] at small ⊢
  refine ⟨(sent.zipIdx).flatMap fun o => (addrs o.1.2.1).map (Loc.ad o.2), ?_, ?_, fun a m => ?_⟩
  · rw [List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun o _ => ?_
    rw [← log_addrs (TL.of ω i o.2) o.1.2.1 o.1.2.2, lift, List.map_map, List.map_map, List.map_map]; rfl
  · rw [List.nodup_flatMap]
    refine ⟨fun o _ => (addrs_nodup _).map (ad_injective _), ?_⟩
    have nd : (sent.zipIdx.map Prod.snd).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range'
    refine List.Pairwise.imp (fun {a b} ne c hc hc' => ?_) (List.pairwise_map.1 nd)
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
    obtain ⟨y, -, e⟩ := List.mem_map.1 hc'
    have t := congrArg (fun | Ad.leaf t _ | .part t _ _ | .four t _ | .node t _ _ => t | _ => 0) e
    cases x <;> cases y <;> exact ne t.symm
  · obtain ⟨o, mo, m⟩ := List.mem_flatMap.1 m
    obtain ⟨l, ml, rfl⟩ := List.mem_map.1 m
    have len := length_le_flatMap (f := fun o : (Name × TreeShape × Leaves) × ℕ => lift i o.2 ((TL.of ω i o.2).log o.1.2.1 o.1.2.2)) mo
    have ho : o.2 < sent.length := by have := List.mem_zipIdx mo; omega
    have same : (lift i o.2 ((TL.of ω i o.2).log o.1.2.1 o.1.2.2)).length = (addrs o.1.2.1).length := by
      rw [lift, List.length_map, ← log_addrs (TL.of ω i o.2) o.1.2.1 o.1.2.2, List.length_map]
    exact ⟨((addrs_below _ ml).mono (by omega)).ad (by omega), by cases l <;> rfl⟩

variable [DecidableEq Name]

theorem attempt_marks (shows : ℕ → TreeShape → HashCore.Hide.Twin2.Shown) (label : String) (statement : Bytes) (moves : List (Move Name))
    (seen : List (Name × HashCore.Hide.Twin2.Shown))
    (small : moves.length + (Addr.labRun ω (attemptA i shows label statement moves seen)).2.length < N) :
    Marks i N false (Addr.labRun ω (attemptA i shows label statement moves seen)).2 := by
  rw [attemptA, labRun_bind] at small ⊢
  generalize (Addr.labRun ω (chainA i 0 (littleEndian 32 0) label statement)).1 = t at small ⊢
  obtain ⟨l, e, nodup, within⟩ := replay_addresses ω i shows moves t seen [] ⟨0, 1, 0, 0⟩ _ le_rfl
  have first : (Addr.labRun ω (chainA i 0 (littleEndian 32 0) label statement)).2.map (·.1) = [i (.state 0)] := rfl
  have one : (Addr.labRun ω (chainA i 0 (littleEndian 32 0) label statement)).2.length = 1 := rfl
  simp only [List.length_append, one] at small
  refine ⟨Ad.state 0 :: l, by rw [List.map_append, first, e]; rfl, List.nodup_cons.2 ⟨fun m => ?_, nodup⟩, fun a ma => ?_⟩
  · have := within _ m
    simp only [Ad.Within] at this
    omega
  · rcases List.mem_cons.1 ma with rfl | ma
    · exact ⟨show 0 < N by omega, rfl⟩
    · have w := within a ma
      cases a <;> simp only [Ad.Within] at w
      all_goals exact ⟨by simp only [AdBelow]; omega, rfl⟩

omit [DecidableEq Name] in
/-- Any trees show something, over leaves without content. -/
theorem alike_any : ∀ trees : List (Name × Tree), Alike trees (trees.map fun t => (t.1, ⟨t.2.root, t.2.opening, fun _ => []⟩))
    (trees.map fun t => (t.1, ⟨0, 0, .whole, false⟩, fun _ => ([], [])))
  | [] => .nil
  | (_, tree) :: trees => .cons ⟨rfl, fun places => by
      have : ∀ l : List ℕ, ((l.zip (l.map fun _ => ([] : Bytes))).flatMap fun p => ([] : Bytes) ++ p.2) = [] := fun l => by
        induction l with
        | nil => rfl
        | cons a l ih => simpa using ih
      simp only [HashCore.Hide.Twin2.Shown.opening]
      rw [this, List.nil_append]⟩ (alike_any trees)

/-- **The first attempt, over any trees.** -/
theorem write_clean (inj : Function.Injective i) (attempts : Attempts Name α) (label : String) (statement : Bytes → Bytes) (trees : List (Name × Tree))
    {shapes} (regular : (attempts false).2.Regular shapes 0)
    (finds : HashCore.Hide.Twin2.Finds ω i ((attempts false).2.play (tossesAt ω i) [] [] []).moves 0)
    (few : ((attempts false).2.play (tossesAt ω i) [] [] []).sent.length ≤ N)
    (small : ((attempts false).2.play (tossesAt ω i) [] [] []).moves.length +
      (Addr.labRun ω (writeA (fun _ => i) attempts false label statement trees)).2.length < N) :
    let log := (Addr.labRun ω (writeA (fun _ => i) attempts false label statement trees)).2
    (log.map (·.1)).Nodup ∧ (∀ e ∈ log, ∃ a, e.1 = i a ∧ AdBelow N a) ∧ ∀ e ∈ log, Quiet4 e.2.1 := by
  intro log
  obtain ⟨bm, -, bs⟩ := play_blind (tossesAt ω i) (trees.map fun t => (t.1, ⟨0, 0, .whole, false⟩, fun _ => ([], []))) [] (attempts false).2 [] [] [] rfl
  have finds' := (finds_blind ω i _ 0).2 finds
  rw [← bm, finds_blind] at finds'
  have len := congrArg List.length bm
  rw [List.length_map, List.length_map] at len
  have perm := (write_replay ω (fun _ => i) attempts false label statement (alike_any trees) finds' nofun).2
  have total := perm.length_eq
  rw [List.length_append] at total
  obtain ⟨l, e, nd, each⟩ := attempt_marks ω i (N := N) _ label (statement (attempts false).1) _ _ 
    (lt_of_le_of_lt (Nat.add_le_add len.le ((Nat.le_add_right _ _).trans total.ge)) small)
  obtain ⟨l', e', nd', each'⟩ := trees_marks ω i (N := N) _ (bs ▸ few) (by omega)
  have all := perm.map (·.1)
  rw [List.map_append, e, e', ← List.map_append] at all
  refine ⟨all.nodup_iff.2 ((nd.append nd' fun a m m' => ?_).map inj), fun x m => ?_,
    (quiet_write ω (fun _ => i) attempts false label statement (alike_any trees) regular finds' nofun).all⟩
  · exact absurd ((each a m).2.symm.trans (each' a m').2) (by decide)
  · obtain ⟨a, ma, q⟩ := List.mem_map.1 (all.subset (List.mem_map_of_mem m))
    exact ⟨a, q.symm, (List.mem_append.1 ma).elim (fun h => (each a h).1) fun h => (each' a h).1⟩

/-! ## 2. A tree over given values -/

omit [DecidableEq Name] in
theorem nodes_length (low : ℕ → Bytes) (node : ℕ → ℕ → Digest) (w h : ℕ) : (nodesAt low node w h).length + width w (h + 1) = width w h := by
  rw [nodesAt, List.length_map]
  show (List.filter _ (List.range ((width w h + 1) / 2))).length + (width w h + 1) / 2 = width w h
  generalize width w h = W
  have e : List.filter (fun j => decide (2 * j + 1 < W)) (List.range ((W + 1) / 2)) = List.range (W / 2) := by
    obtain ⟨d, hd⟩ : ∃ d, (W + 1) / 2 = W / 2 + d := ⟨(W + 1) / 2 - W / 2, by omega⟩
    rw [hd, List.range_add, List.filter_append, List.filter_eq_self.2 fun j m => by have := List.mem_range.1 m; simp; omega,
      List.filter_eq_nil_iff.2 fun j m => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 m; simp; omega, List.append_nil]
  rw [e, List.length_range]; omega

omit [DecidableEq Name] in
theorem levels_length (low : ℕ → Bytes) (node : ℕ → ℕ → Digest) (w : ℕ) : ∀ H : ℕ,
    ((List.range H).flatMap fun h => nodesAt low node w h).length + width w H = w
  | 0 => by simp [width]
  | H + 1 => by
    have a := levels_length low node w H
    have b := nodes_length low node w H
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]; omega

omit [DecidableEq Name] in
/-- **The nodes over a list of values.** -/
theorem levels_clean (level : List Bytes) (lt : level.length + 1 < N) :
    let log := (Addr.labRun ω (levelsA i 0 1 (Nat.clog 2 level.length) level)).2
    Marks i N true log ∧ log.length ≤ level.length := by
  intro log
  have lv : level = levelAt (fun j => level.getD j []) (TL.of ω i 0).node level.length 0 :=
    List.ext_getElem (by simp [levelAt, width]) fun j h _ => by simp [levelAt, width, valAt, List.getD, h]
  have e : log = lift i 0 ((List.range (Nat.clog 2 level.length)).flatMap fun h => nodesAt (fun j => level.getD j []) (TL.of ω i 0).node level.length h) := by
    have := labRun_levels ω i 0 (fun j => level.getD j []) level.length (Nat.clog 2 level.length) 0
    rw [← lv, Nat.zero_add] at this
    show (Addr.labRun ω _).2 = _
    rw [this, lift, List.map_flatMap, List.range_eq_range']; rfl
  have len := levels_length (fun j => level.getD j []) (TL.of ω i 0).node level.length (Nat.clog 2 level.length)
  have high : Nat.clog 2 level.length ≤ level.length := (Nat.clog_le_iff_le_pow (by decide)).2 Nat.lt_two_pow_self.le
  refine ⟨⟨(List.range (Nat.clog 2 level.length)).flatMap fun h =>
    ((List.range (width level.length (h + 1))).filter fun j => 2 * j + 1 < width level.length h).map (Ad.node 0 (h + 1)), ?_, ?_, fun a m => ?_⟩, ?_⟩
  · rw [e, lift, List.map_map, List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun h _ => ?_
    rw [nodesAt, List.map_map, List.map_map]; rfl
  · refine nodup_flatMap_range _ (fun h => (List.nodup_range.filter _).map fun a b q => by cases q; rfl) fun h k ne a m m' => ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    obtain ⟨_, -, q⟩ := List.mem_map.1 m'
    cases q; exact ne rfl
  · obtain ⟨h, mh, m⟩ := List.mem_flatMap.1 m
    obtain ⟨j, mj, rfl⟩ := List.mem_map.1 m
    have := List.mem_range.1 mh
    have := List.mem_range.1 (List.mem_filter.1 mj).1
    have := width_le level.length (h + 1)
    exact ⟨by simp only [AdBelow]; omega, rfl⟩
  · rw [e, lift, List.length_map]; omega

/-! ## 3. A draft -/

/-- **The addresses of a batch below N.** -/
def draftBox (N : ℕ) : Finset Bd := (Finset.range N).image Bd.slot ∪ (adBox N).image Bd.slots ∪ (adBox N).image Bd.proof

variable {Weights Safeguard Verdict : Type} (protocol : Protocol Weights Safeguard Verdict) (kept : Kept) (prover : protocol.Prover)

/-- The attempts of a draft. -/
abbrev draftAttempts := prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy)

omit [DecidableEq Name] in
/-- The log of a draft: the leaves of the tree of slots, its nodes, the first attempt. -/
theorem draft_parts (ω : Bd → Digest) (seals : List Bytes) (statements : Bytes × Bytes) : ∃ statement trees,
    let level := seals.zipIdx.map fun s => digestBytes (ω (.slot s.2))
    (Addr.labRun ω (draftA protocol kept prover seals statements)).2 =
      (seals.zipIdx.map fun s => (Bd.slot s.2, bits (tagged 22 s.1), ω (.slot s.2))) ++
        ((Addr.labRun ω (levelsA Bd.slots 0 1 (Nat.clog 2 level.length) level)).2 ++
          (Addr.labRun ω (writeA (fun _ => Bd.proof) (draftAttempts protocol kept prover) false protocol.label statement trees)).2) := by
  apply Exists.intro
  apply Exists.intro
  simp only [draftA, labRun_bind, labRun_mapM, labRun_ask, labRun_pure, List.append_nil, List.flatMap_singleton', ← List.map_eq_flatMap]
  rfl

omit [DecidableEq Name] in
/-- **A draft's log is short.** -/
theorem draft_length (ω : Bd → Digest) (seals : List Bytes) (statements : Bytes × Bytes) {asks : ℕ}
    (bound : ∀ statement trees, ((draftAttempts protocol kept prover).write (retry := false) protocol.label statement trees).asExperimentStep.QueryBound asks) :
    (Addr.labRun ω (draftA protocol kept prover seals statements)).2.length ≤ 2 * seals.length + asks := by
  obtain ⟨statement, trees, e⟩ := draft_parts protocol kept prover ω seals statements
  have a := (levels_clean ω Bd.slots (seals.zipIdx.map fun s => digestBytes (ω (.slot s.2))) (Nat.lt_succ_self _)).2
  have b := log_length_le ω (writeA (fun _ => Bd.proof) (draftAttempts protocol kept prover) false protocol.label statement trees)
    (by rw [forget_writeA]; exact bound _ _)
  rw [e]
  simp only [List.length_append, List.length_map, List.length_zipIdx] at a ⊢
  omega

omit [DecidableEq Name] in
/-- **The addresses of a draft differ and are listed, and no input has a use of the seals.** -/
theorem draft_clean (ω : Bd → Digest) (seals : List Bytes) (statements : Bytes × Bytes) {asks : ℕ} {shapes}
    (regular : (draftAttempts protocol kept prover false).2.Regular shapes 0)
    (bound : ∀ statement trees, ((draftAttempts protocol kept prover).write (retry := false) protocol.label statement trees).asExperimentStep.QueryBound asks)
    (finds : HashCore.Hide.Twin2.Finds ω Bd.proof (draftPlay protocol kept prover ω).moves 0) (few : (draftPlay protocol kept prover ω).sent.length ≤ N)
    (small : (draftPlay protocol kept prover ω).moves.length + asks < N) (slots : seals.length + 1 < N) :
    let log := (Addr.labRun ω (draftA protocol kept prover seals statements)).2
    (log.map (·.1)).Nodup ∧ (∀ e ∈ log, e.1 ∈ draftBox N) ∧ ∀ e ∈ log, Quiet4 e.2.1 := by
  obtain ⟨statement, trees, e⟩ := draft_parts protocol kept prover ω seals statements
  intro log
  have b := log_length_le ω (writeA (fun _ => Bd.proof) (draftAttempts protocol kept prover) false protocol.label statement trees)
    (by rw [forget_writeA]; exact bound _ _)
  obtain ⟨w1, w2, w3⟩ := write_clean ω Bd.proof (N := N) (fun a b q => by cases q; rfl) (draftAttempts protocol kept prover) protocol.label statement trees
    regular finds few (lt_of_le_of_lt (Nat.add_le_add_left b _) small)
  obtain ⟨⟨l, e', nd, each⟩, -⟩ := levels_clean ω Bd.slots (N := N) (seals.zipIdx.map fun s => digestBytes (ω (.slot s.2))) (by simpa using slots)
  have q := (quiet_levels ω Bd.slots 0 (Nat.clog 2 (seals.zipIdx.map fun s => digestBytes (ω (.slot s.2))).length) 1
    (seals.zipIdx.map fun s => digestBytes (ω (.slot s.2))) fun x m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact length_digestBytes _).all
  have nodes : ∀ x ∈ (Addr.labRun ω (levelsA Bd.slots 0 1 (Nat.clog 2 (seals.zipIdx.map fun s => digestBytes (ω (.slot s.2))).length)
      (seals.zipIdx.map fun s => digestBytes (ω (.slot s.2))))).2, ∃ a, x.1 = Bd.slots a ∧ AdBelow N a := fun x m => by
    have m' := List.mem_map_of_mem (f := fun y : Addr.Entry Bd => y.1) m
    rw [e'] at m'
    obtain ⟨a, ma, r⟩ := List.mem_map.1 m'
    exact ⟨a, r.symm, (each a ma).1⟩
  have el : log = _ := e
  rw [el]
  refine ⟨?_, fun x m => ?_, fun x m => ?_⟩
  · rw [List.map_append, List.map_append]
    refine List.Nodup.append ?_ (List.Nodup.append (e' ▸ nd.map fun a b q => by cases q; rfl) w1 fun c m m' => ?_) fun c m m' => ?_
    · have : (seals.zipIdx.map Prod.snd).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range'
      have := this.map (f := Bd.slot) fun a b q => by cases q; rfl
      rw [List.map_map] at this ⊢
      exact this
    · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
      obtain ⟨y, my, r⟩ := List.mem_map.1 m'
      obtain ⟨a, ea, -⟩ := nodes x mx
      obtain ⟨b, eb, -⟩ := w2 y my
      rw [ea, eb] at r; cases r
    · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 mx
      rcases List.mem_append.1 m' with m' | m' <;> obtain ⟨y, my, r⟩ := List.mem_map.1 m'
      · obtain ⟨a, ea, -⟩ := nodes y my; rw [ea] at r; cases r
      · obtain ⟨a, ea, -⟩ := w2 y my; rw [ea] at r; cases r
  · simp only [draftBox, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rcases List.mem_append.1 m with m | m
    · obtain ⟨s, ms, rfl⟩ := List.mem_map.1 m
      have := List.mem_zipIdx ms
      exact .inl (.inl ⟨s.2, by omega, rfl⟩)
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨a, ea, below⟩ := nodes x m; exact .inl (.inr ⟨a, mem_adBox below, ea.symm⟩)
      · obtain ⟨a, ea, below⟩ := w2 x m; exact .inr ⟨a, mem_adBox below, ea.symm⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 m
      exact quiet_tagged (by decide) (by decide) _
    · exact (List.mem_append.1 m).elim (q x) (w3 x)

/-! ## 4. At the honest side -/

/-- A given oracle keeps its name. -/
theorem lookup_play (τ : Tosses) (given : Oracles Name) (n : Name) (o : TreeShape × Leaves) (s : Strategy Name α) : ∀ moves sent taken,
    s.Regular ((sent.reverse ++ given).map fun o => (o.1, o.2.1)) taken → (sent.reverse ++ given).lookup n = some o →
      ((s.play τ given moves sent).sent.reverse ++ given).lookup n = some o := by
  induction s with
  | done => exact fun _ _ _ _ h => h
  | message _ _ ih => exact fun _ _ _ regular h => ih _ _ _ regular h
  | work _ _ ih => exact fun _ _ _ regular h => ih _ _ _ _ regular.2 h
  | coins _ _ ih => exact fun _ _ _ regular h => ih _ _ _ _ (regular.2 _ (Twin.coins_values ..)) h
  | draw _ _ ih => exact fun _ _ _ regular h => ih _ _ _ _ (regular.2.2 _ (Twin.coins_values ..)) h
  | answer _ _ _ _ ih => exact fun _ _ _ regular h => ih _ _ _ regular.2 h
  | oracle name shape leaves next ih =>
    intro moves sent _ regular h
    refine ih _ _ _ (by simpa using regular.2.2) ?_
    have other : n ≠ name := fun same => by
      have := regular.1
      rw [lookup_shape, ← same, h] at this
      cases this
    simpa [List.lookup_cons, beq_false_of_ne other] using h

omit [DecidableEq Name] in
theorem pelim_cases {β γ : Type*} (o : Option β) (f : ∀ b, o = some b → γ) :
    o = none ∨ ∃ b m, o.pelim [] (fun b m => [f b m]) = [f b m] := by
  cases o
  · exact .inl rfl
  · exact .inr ⟨_, rfl, rfl⟩

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocols : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocols Secrets Tape Report}

/-- All numbers in the addresses of a batch lie below this. -/
def draftBound (sizes : ProverSizes) : ℕ := sizes.moves + sizes.batch + sizes.oracles + sizes.slots + 2 + 2 ^ 97

theorem draftBound_eq (sizes : ProverSizes) : draftBound sizes = sizes.moves + sizes.batch + sizes.oracles + sizes.slots + 2 + 2 ^ 97 := rfl

/-- **The listed addresses of a batch.** -/
def draftAddrs (sizes : ProverSizes) : Finset Bd := draftBox (draftBound sizes)

omit [DecidableEq Name] in
theorem proof_mem_draftBox {a : Ad} (below : AdBelow N a) : Bd.proof a ∈ draftBox N :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_adBox below))

attribute [irreducible] draftBound

omit [DecidableEq Name] in
theorem mem_draftAddrs {sizes : ProverSizes} {a : Ad} (below : AdBelow (draftBound sizes) a) : Bd.proof a ∈ draftAddrs sizes :=
  proof_mem_draftBox below

omit [DecidableEq Name] in
theorem cells_listed (sizes : ProverSizes) : ∀ k < sizes.moves, ∀ j < 2 ^ 97, Bd.proof (.cell k j) ∈ draftAddrs sizes := fun k hk j hj =>
  mem_draftAddrs ⟨by rw [draftBound_eq]; omega, by rw [draftBound_eq]; omega⟩

omit [DecidableEq Name] in
theorem tries_listed (sizes : ProverSizes) : ∀ k < sizes.moves, ∀ n < 2 ^ 64, Bd.proof (.try k n) ∈ draftAddrs sizes := fun k hk j hj =>
  mem_draftAddrs ⟨by rw [draftBound_eq]; omega, by rw [draftBound_eq]; omega⟩

omit [DecidableEq Name] in
/-- **What is left of DraftOk**: the copy is one of the copies, the first attempt is kept, the searches find. -/
theorem draftOk_clean {admits sizes} (small : honest.Small admits sizes) {before : Before T Secrets} (runs : honest.Runs before admits) {tape}
    (drawnTape : tape ∈ (lawOf (honest.seededTape before.batch.mode)).support) {kept : Kept}
    (same : draftAttempts (protocols before.batch.mode) kept (honest.prover before tape) = honest.attempts before tape)
    {v : BitString → Option Digest} (quiet : ∀ x, Quiet4 x → v x = none) (drawn : ℕ → Bytes) (ω : Bd → Digest)
    (one : 1 ≤ (honest.prover before tape).copy) (le : (honest.prover before tape).copy ≤ (protocols before.batch.mode).model.copies)
    (isKept : (honest.play before tape (tossesAt ω Bd.proof)).result.2 = true)
    (finds : HashCore.Hide.Twin2.Finds ω Bd.proof (honest.play before tape (tossesAt ω Bd.proof)).moves 0) :
    DraftOk (fun _ => draftAddrs sizes) v before.batch.mode kept (honest.prover before tape) drawn ω := by
  obtain ⟨⟨-, regular, few⟩, bound⟩ := small.online before runs tape drawnTape
  have e : draftPlay (protocols before.batch.mode) kept (honest.prover before tape) ω =
      (honest.attempts before tape false).2.play (tossesAt ω Bd.proof) [] [] [] := by rw [← same]; rfl
  obtain ⟨bm, br, bs⟩ := play_blind (tossesAt ω Bd.proof) (honest.copies before tape) [] (honest.attempts before tape false).2 [] [] [] rfl
  have len := congrArg List.length bm
  rw [List.length_map, List.length_map] at len
  have finds' := (finds_blind ω Bd.proof _ 0).2 finds
  rw [show (honest.play before tape (tossesAt ω Bd.proof)).moves.map blind = _ from bm, finds_blind, ← e] at finds'
  obtain ⟨f1, -, f3⟩ := few (tossesAt ω Bd.proof)
  refine ⟨one, le, by rw [e, ← br]; exact isKept, finds', fun secret place mem => ?_, fun statements => ?_⟩
  · have inside := (inside_play (tossesAt ω Bd.proof) (honest.copies before tape) (honest.attempts before tape false).2 [] [] 0 regular nofun
      (by simp [FlashProve.Compiler.opened])).2
    have at_ (n : (protocols before.batch.mode).Name) (o) (found : (honest.copies before tape).lookup n = some o)
        (m : place ∈ FlashProve.Compiler.opened (draftPlay (protocols before.batch.mode) kept (honest.prover before tape) ω).moves n) : place < o.1.leaves := by
      rw [e, ← opened_blind, ← bm, opened_blind] at m
      obtain ⟨o', ho, lt⟩ := inside n place m
      have := lookup_play (tossesAt ω Bd.proof) (honest.copies before tape) n o (honest.attempts before tape false).2 [] [] 0 regular found
      cases this.symm.trans ho; exact lt
    unfold copyOpened at mem
    unfold copyShape
    split_ifs at mem ⊢ with zero
    · exact at_ _ (_, _) (List.lookup_cons_self ..) mem
    · unfold openedSecond at mem
      split_ifs at mem with ne
      · cases mem
      · rcases pelim_cases (protocols before.batch.mode).safeguard (fun part m =>
          ((honest.committers before.batch.mode before.secrets before.randomness).safeguard part m).held before.string (before.coins 1)) with no | ⟨part, m, list⟩
        · exact absurd (by simp [copyNames, no]) ne
        · have name : (copyNames (protocols before.batch.mode)).2 = part.copy.1 := by simp [copyNames, m]
          have shape : ((protocols before.batch.mode).safeguard.map (·.copy.2)).getD (protocols before.batch.mode).model.copy.2 = part.copy.2 := by simp [m]
          rw [shape]
          rw [name] at mem ne
          refine at_ _ (part.copy.2, ((honest.committers before.batch.mode before.secrets before.randomness).safeguard part m).copy before.string
            (honest.prover before tape).copy) ?_ mem
          unfold Honest.copies Honest.held Protocol.Committers.held
          rw [list]
          have ne' : (part.copy.1 == (protocols before.batch.mode).model.copy.1) = false := beq_false_of_ne ne
          simp [Committed.Prover.held, List.lookup_cons, ne']
  · have slots : (sealLeaves (protocol := protocols) before.batch.mode drawn).length ≤ sizes.slots := by
      rw [sealLeaves, List.length_map, List.length_range]; exact (small.slots _).2
    obtain ⟨a, b, c⟩ := draft_clean (N := draftBound sizes) (protocols before.batch.mode) kept (honest.prover before tape) ω
      (sealLeaves (protocol := protocols) before.batch.mode drawn) statements (asks := sizes.batch) (by rw [same]; exact regular) (by rw [same]; exact bound) finds'
      (by rw [e, ← bs, draftBound_eq]; omega) (by rw [e, ← len, draftBound_eq]; omega) (by rw [draftBound_eq]; omega)
    exact ⟨a, b, fun x m => quiet _ (c x m)⟩

attribute [irreducible] draftAddrs

end FlashProve.Compiler.Twin2
