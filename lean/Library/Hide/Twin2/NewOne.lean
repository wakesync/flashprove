-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/NewOne.lean: the trees of one proof as a grove and as a wood: its premises from Strategy.Regular, Room and Unguessable's new and apart, and the
inputs of the trees' logs as fixed ones and joints.
About definitions, not programs.
-/
import Hide.Twin2.NewFile
import Hide.Twin2.HitsOne

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler Addr FlashProve.Compiler.Twin

variable {Name α A V : Type} [DecidableEq Name]

/-- The addresses of a proof's coins. -/
def cellsOf (i : Ad → A) : Set A := {a | ∃ t j, a = i (.cell t j)}

def tossesIn (i : Ad → A) (c : cellsOf i → Digest) : Tosses := fun t j => c ⟨i (.cell t j), t, j, rfl⟩

theorem tossesIn_coins (i : Ad → A) (ω : A → Digest) : tossesIn i (coinsIn (cellsOf i) ω) = tossesAt ω i := rfl

theorem leaves_le (s : TreeShape) : s.leaves ≤ (addrs s).length := by
  have := (List.subperm_of_subset ((List.nodup_range (n := s.leaves)).map fun a b (e : Loc.leaf a = .leaf b) => by injection e)
    (l₂ := addrs s) fun l m => by obtain ⟨p, a, rfl⟩ := List.mem_map.1 m; exact leaf_in_addrs (List.mem_range.1 a)).length_le
  simpa using this

theorem split_length (s : TreeShape) (leaf : Leaves) : (fixed s leaf).length + (joints s).length = (addrs s).length := by
  rw [← log_addrs (tl default) s leaf, List.length_map, (tree_split s (tl default) leaf).length_eq]
  simp

omit [DecidableEq Name] in
theorem bare_play {play : Play Name α} {k q j : ℕ} {o : Name × TreeShape × Leaves} (ho : o ∈ play.sent[k]?) (c : o.2.1.Carries o.2.2) {part : Bytes}
    (h : Bare (o.2.1, ∅) (contentOf play k) q j part) : play.part (k, q, j) = some part := by
  obtain ⟨lt, -, h⟩ := h
  have l := c.2.2.2 q lt
  have ho := Option.mem_def.1 ho
  simp only [contentOf, ho, Option.map_some, Option.getD_some] at h
  rcases h with ⟨r, rfl, rfl⟩ | ⟨n, r, hj, rfl⟩
  · simp [Play.part, guard, ho, show o.2.1.rule = _ from r, show q < o.2.1.leaves from lt, ← l]
  · simp [Play.part, guard, ho, show o.2.1.rule = _ from r, show q < o.2.1.leaves from lt, hj, l]

variable (i : Ad → A) (S : Finset A) (O N : ℕ) (play : V → Tosses → Play Name α) (kept : V → Tosses → Prop)

/-- The trees that a proof sends. -/
def proofGrove : Grove V ℕ A where
  coins := cellsOf i
  kept v c := kept v (tossesIn i c) ∧ Room i S O N (play v (tossesIn i c)).moves
  shape v c k := ((play v (tossesIn i c)).sent[k]?).map (·.2.1)
  content v c := contentOf (play v (tossesIn i c))

/-- The same trees with their addresses. -/
def proofWood (sent : Oracles Name) : Wood A := sent.zipIdx.map fun o => (o.1.2.1, fun l => i (l.ad o.2))

variable {i S O N play kept}

/-- What the play of a regular strategy gives. -/
structure Sends (O : ℕ) (play : Play Name α) : Prop where
  shapes : play.sent.map (fun o => (o.1, o.2.1)) = oraclesOf play.moves
  carries : ∀ o ∈ play.sent, o.2.1.Carries o.2.2
  few : play.sent.length ≤ O

theorem Sends.pub {play : Play Name α} (h : Sends O play) (k : ℕ) : (pubOf play.moves k).map (·.1) = (play.sent[k]?).map (·.2.1) := by
  rw [pubOf, ← h.shapes, List.getElem?_map]
  cases play.sent[k]? <;> rfl

theorem Sends.sum {play : Play Name α} (h : Sends O play) (room : Room i S O N play.moves) :
    ((List.range O).map fun k => (play.sent[k]?).elim 0 fun o => (addrs o.2.1).length).sum ≤ N := by
  refine le_trans (le_of_eq ?_) room.1
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := h.pub k
  cases a : play.sent[k]? <;> cases b : pubOf play.moves k <;> simp_all

theorem proofGrove_ok {p : PMF V} {δ : ℝ≥0∞} (sends : ∀ v τ, p v ≠ 0 → Sends O (play v τ))
    (new : ∀ τ y b, eventProbability p {v | kept v τ ∧ (play v τ).part y = some b} ≤ δ)
    (apart : ∀ τ y y', y ≠ y' → eventProbability p {v | kept v τ ∧ (play v τ).part y ≠ none ∧ (play v τ).part y = (play v τ).part y'} ≤ δ) :
    (proofGrove i S O N play kept).Ok p (treeKeys O) (List.range O) (Finset.range O ×ˢ spots N) N δ := by
  have part : ∀ v c y b, p v ≠ 0 → (proofGrove i S O N play kept).Part v c y b →
      ∃ o ∈ (play v (tossesIn i c)).sent[y.1]?, Bare (o.2.1, ∅) (contentOf (play v (tossesIn i c)) y.1) y.2.1 y.2.2 b ∧ (play v (tossesIn i c)).part y = some b := fun v c y b z ⟨s, hs, bare⟩ => by
    obtain ⟨o, ho, rfl⟩ := Option.mem_map.1 hs
    exact ⟨o, ho, bare, bare_play ho ((sends v _ z).carries o (List.mem_of_getElem? ho)) bare⟩
  refine ⟨List.nodup_range, fun v c z k => le_trans (List.sum_le_sum fun t _ => ?_) ((sends v _ z).sum k.2), fun v c z k t s hs => ?_, fun v c y b z k h => ?_,
    fun c y b => (event_support p fun v z h => ?_).trans (new (tossesIn i c) y b), fun c y y' ne => (event_support p fun v z h => ?_).trans (apart (tossesIn i c) y y' ne)⟩
  · simp only [proofGrove]
    cases (play v (tossesIn i c)).sent[t]? with
    | none => exact le_rfl
    | some o => exact leaves_le _
  · obtain ⟨o, ho, rfl⟩ := Option.mem_map.1 hs
    have ca := (sends v _ z).carries o (List.mem_of_getElem? ho)
    have lt := (List.getElem?_eq_some_iff.1 ho).1.trans_le (sends v _ z).few
    refine ⟨ca.2.1, fun q a r => ?_, fun q a _ => mem_treeKeys lt (a.trans_le ca.2.1)⟩
    have reg := ca.1
    simp only [proofGrove, contentOf, Option.mem_def.1 ho, Option.map_some, Option.getD_some, ca.2.2.2 q a]
    simpa only [TreeShape.Regular, r] using reg
  · obtain ⟨o, ho, bare, -⟩ := part v c y b z h
    have lt := (List.getElem?_eq_some_iff.1 ho).1.trans_le (sends v _ z).few
    refine Finset.mem_product.2 ⟨Finset.mem_range.2 lt, bare_spots (s := (o.2.1, ∅)) ((sends v _ z).carries o (List.mem_of_getElem? ho)).1 ?_ bare⟩
    refine le_trans ?_ ((List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_range.2 lt))).trans ((sends v _ z).sum k.2))
    rw [Option.mem_def.1 ho]; rfl
  · obtain ⟨_, -, -, e⟩ := part v c y b z h.2
    exact ⟨h.1.1, e⟩
  · obtain ⟨k, b, h, h'⟩ := h
    obtain ⟨_, -, -, e⟩ := part v c y b z h
    obtain ⟨_, -, -, e'⟩ := part v c y' b z h'
    exact ⟨k.1, by simp [e], e.trans e'.symm⟩

omit [DecidableEq Name] in
theorem range_flat {β γ : Type} (f : β → ℕ → List γ) : ∀ (l : List β) (O j : ℕ), l.length ≤ O →
    ((List.range O).flatMap fun k => (l[k]?).elim [] (f · (j + k))) = (l.zipIdx j).flatMap fun o => f o.1 o.2
  | [], _, _, _ => by simp
  | _ :: _, 0, _, h => by simp at h
  | a :: l, O + 1, j, h => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.zipIdx_cons, List.flatMap_cons, ← range_flat f l O (j + 1) (by simpa using h)]
    simp [Nat.add_assoc, Nat.add_comm 1]

/-- **The trees' logs, with the salts put in, are the fixed inputs and the joints.** -/
theorem treeLogs_split (z : Drawn V ℕ A) (sends : Sends O (play z.1 (tossesAt z.2.2 i))) :
    ((treeLogs z.2.2 i (sentAll (treeKeys O) z.2.1 (play z.1 (tossesAt z.2.2 i)).sent) 0).map (·.2.1)).Perm
      ((proofGrove i S O N play kept).fixedIn (List.range O) z ++ (proofWood i (play z.1 (tossesAt z.2.2 i)).sent).joints.map (jointIn z.2.2)) := by
  generalize hP : play z.1 (tossesAt z.2.2 i) = P at sends
  have len : (sentAll (treeKeys O) z.2.1 P.sent).length ≤ O := by
    by_contra c
    have := sentAll_get z.2.1 P.sent O (treeKeys O)
    rw [List.getElem?_eq_none sends.few, List.getElem?_eq_getElem (by omega)] at this
    cases this
  rw [treeLogs_eq, List.map_flatMap, ← range_flat (fun o k => (lift i k ((TL.of z.2.2 i k).log o.2.1 o.2.2)).map (·.2.1)) _ O 0 len,
    proofWood, Wood.joints, List.flatMap_map, List.map_flatMap,
    ← range_flat (fun o k => ((joints o.2.1).map ((o.2.1, fun l : Loc => i (l.ad k)), ·)).map (jointIn z.2.2)) _ O 0 sends.few, Grove.fixedIn]
  refine List.Perm.trans (List.Perm.flatMap_left _ fun k hk => ?_) (flatMap_append_perm' _ _ _)
  simp only [Grove.fixedOf, proofGrove, tossesIn_coins, hP, sentAll_get, Nat.zero_add]
  cases ho : P.sent[k]? with
  | none => simp
  | some o =>
    have ca := sends.carries o (List.mem_of_getElem? ho)
    simp only [Option.map_some, Option.elim_some, saltsAt, lift, List.map_map]
    rw [log_salts (leaf' := fun q => (z.2.1 (k, q), contentOf P k q)) _ _ fun q a => ?_]
    · refine (((tree_split o.2.1 (TL.of z.2.2 i k) _).map _).trans (List.Perm.of_eq ?_))
      simp only [List.map_append, List.map_map]
      rfl
    · simp only [contentOf, ho, Option.map_some, Option.getD_some]
      exact ⟨by split_ifs <;> rfl, fun s => by rw [if_pos ⟨mem_treeKeys (List.mem_range.1 hk) (a.trans_le ca.2.1), s, a⟩]⟩

omit [DecidableEq Name] in
theorem proofWood_mem {sent : Oracles Name} {t} (m : t ∈ proofWood i sent) : ∃ k, ∃ o ∈ sent[k]?, t = (o.2.1, fun l => i (l.ad k)) := by
  obtain ⟨o, a, rfl⟩ := List.mem_map.1 m
  exact ⟨o.2, o.1, List.mem_zipIdx_iff_getElem?.1 a, rfl⟩

/-- The proof's wood beside another whose addresses lie elsewhere. -/
theorem proofWood_ok (inj : Function.Injective i) {P : Play Name α} (sends : Sends O P) (room : Room i S O N P.moves) {W : Wood A} {M M' : ℕ} (ok : W.Ok S (cellsOf i) M)
    (off : ∀ t ∈ W, ∀ l a, t.2 l ≠ i a) (few : (proofWood i P.sent).joints.length + M ≤ M') : Wood.Ok (proofWood i P.sent ++ W) S (cellsOf i) M' := by
  refine ⟨fun t m => ?_, List.pairwise_append.2 ⟨List.pairwise_map.2 ?_, ok.apart, fun t m t' m' l l' e => ?_⟩, fun t m => ?_, fun t m => ?_, fun t m => ?_, ?_⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨k, o, -, rfl⟩ := proofWood_mem m
      exact fun a b e => (Loc.ad_inj (inj e)).2
    · exact ok.inj t m
  · exact (List.pairwise_map.1 (List.zipIdx_map_snd 0 P.sent ▸ List.nodup_range' : (P.sent.zipIdx.map (·.2)).Nodup)).imp fun ne l l' e => ne (Loc.ad_inj (inj e)).1
  · obtain ⟨k, o, -, rfl⟩ := proofWood_mem m
    exact off t' m' l' _ e.symm
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨k, o, ho, rfl⟩ := proofWood_mem m
      exact (sends.carries o (List.mem_of_getElem? ho)).2.2.1
    · exact ok.parts t m
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨k, o, ho, rfl⟩ := proofWood_mem m
      intro l a
      have := sends.pub k
      rw [Option.mem_def.1 ho] at this
      obtain ⟨s, hs, e⟩ := Option.map_eq_some_iff.1 this
      exact room.2 k s hs l (by rw [e]; exact a)
    · exact ok.inside t m
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨k, o, ho, rfl⟩ := proofWood_mem m
      exact fun _ _ l _ ⟨_, _, c⟩ => by cases l <;> cases inj c
    · exact ok.off t m
  · have := ok.few
    simp only [Wood.joints, List.flatMap_append, List.length_append] at this few ⊢
    omega

end HashCore.Hide.Twin2
