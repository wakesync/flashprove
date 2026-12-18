-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartShown.lean: one commitment with fresh salts: what its start makes public, as a function of the labels, the salts and the offline view without tables.
-/
import Hide.Twin2.StartValue
import Hide.Twin2.HitsRender
import Hide.Twin2.RenderStates

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {Name Secret A : Type} [DecidableEq Name] (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) (hashes : Bytes) (σ : HeldKey → Bytes) (o : Offline Name)

/-! ## The render -/

def shownProof : Bytes × Entries :=
  Twin.proofOf ω (At.proof secret false) (fun k p => σ (.proof k p)) part.label
    (part.configuration ++ hashes ++ o.options ++ HashCore.Hide.Twin2.sealAt ω secret part ++ top (upperAt ω secret part).1) o.moves
    (seenAt ω secret part (fun p => σ (.anchor p)) fun _ => σ .sealed)

/-- The files, without trees. -/
def shownBare : Bare :=
  let weights := o.options ++ HashCore.Hide.Twin2.sealAt ω secret part ++ top (upperAt ω secret part).1 ++ o.index ++ (shownProof ω secret part hashes σ o).1
  { commitment := ω (.commitment secret)
    weightsFile := weights
    namesFile := fun c => littleEndian 4 c ++ copyRootAt ω secret part c ++ neighbours (upperAt ω secret part).1 [c - 1] ++ (o.data c).2
    statement := fun c => do
      pure (digestBytes (ω (.commitment secret)) ++ (← hash (tagged 9 (weights.take (66 + part.indexLength)))) ++
        (← hash (tagged 9 (littleEndian 4 c ++ copyRootAt ω secret part c ++ (o.data c).2))))
    trees := fun _ => []
    data := o.data }

/-- The public entries. -/
def shownNow : Entries :=
  ((TL.of ω (At.anchor secret) 0).now part.anchor.2 (leavesAt o.moves part.anchor.1 fun p => σ (.anchor p)) (FlashProve.Compiler.opened o.moves part.anchor.1)).map (·.2) ++
    logEntries (upperAt ω secret part).2 ++ logEntries (labRun ω (pointA secret part (rootAt ω secret part))).2 ++
    (if (openedSecond o.moves part.anchor.1 part.sealName).Nonempty then
      ((TL.of ω (At.seal secret) 0).log part.sealShape (leavesAt o.moves part.sealName fun _ => σ .sealed)).map (·.2) else []) ++
    [(bits (tagged 7 (part.frame ++ hashes ++ HashCore.Hide.Twin2.sealAt ω secret part)), ω (.commitment secret))] ++ (shownProof ω secret part hashes σ o).2

/-! ## The keys -/

/-- The list holds the keys of all salts that are read. -/
structure Covers (keys : List HeldKey) (copies oracles : ℕ) : Prop where
  anchor : ∀ p < 2 ^ 40, .anchor p ∈ keys
  sealed : .sealed ∈ keys
  copy : ∀ c ≤ copies, ∀ p < 2 ^ 40, .copy c p ∈ keys
  proof : ∀ k < oracles, ∀ p < 2 ^ 40, .proof k p ∈ keys

def keysBelow (n : ℕ) : List HeldKey :=
  ((Finset.range n).image HeldKey.anchor ∪ {HeldKey.sealed} ∪ (Finset.range n ×ˢ Finset.range n).image (fun x => HeldKey.copy x.1 x.2) ∪
    (Finset.range n ×ˢ Finset.range n).image fun x => HeldKey.proof x.1 x.2).toList

theorem keysBelow_nodup (n : ℕ) : (keysBelow n).Nodup := Finset.nodup_toList _

theorem keysBelow_covers {n copies oracles : ℕ} (a : 2 ^ 40 ≤ n) (b : copies < n) (c : oracles ≤ n) : Covers (keysBelow n) copies oracles := by
  refine ⟨fun p h => ?_, ?_, fun k h p h' => ?_, fun k h p h' => ?_⟩ <;> simp [keysBelow] <;> omega

/-! ## The salted Held -/

variable {keys : List HeldKey} {part} {held : Held Name} {oracles : ℕ}

omit [DecidableEq Name] ω secret hashes o in
theorem Like.salt (like : Like part held) : Like part (saltHeld keys σ held) :=
  ⟨by simp only [saltHeld, saltedAt]; rw [like.anchor], by simp only [saltHeld]; rw [like.sealed], like.copies,
    fun c one le => by simp only [saltHeld, saltedAt]; rw [like.copy c one le]⟩

omit [DecidableEq Name] in
theorem filter_lift (i : Ad → A) (k : ℕ) (l : List (Entry Loc)) (p : A → Prop) [DecidablePred p] :
    logEntries ((lift i k l).filter fun e => p e.1) = (l.filter fun e => p (i (e.1.ad k))).map (·.2) := by
  rw [lift, List.filter_map, logEntries, List.map_map]; rfl

omit [DecidableEq Name] in
theorem levelA_in (i : Ad → At) (tree height : ℕ) : ∀ (k : ℕ) (level : List Bytes), ∀ e ∈ (labRun ω (levelA i tree height k level)).2, ∃ a, e.1 = i a
  | _, [], _, m | _, [_], _, m => nomatch m
  | k, _ :: _ :: rest, e, m => by
    simp only [levelA, labRun_bind, labRun_ask, labRun_pure, List.append_nil, List.singleton_append, List.mem_cons] at m
    exact m.elim (fun q => ⟨_, congrArg Prod.fst q⟩) (levelA_in i tree height (k + 1) rest e)

omit [DecidableEq Name] in
theorem levelsA_in (i : Ad → At) (tree : ℕ) : ∀ (height up : ℕ) (level : List Bytes), ∀ e ∈ (labRun ω (levelsA i tree up height level)).2, ∃ a, e.1 = i a
  | 0, _, _, _, m => nomatch m
  | height + 1, up, level, e, m => by
    simp only [levelsA, labRun_bind, labRun_pure, List.append_nil, List.mem_append] at m
    exact m.elim (levelA_in ω i tree up 0 level e) (levelsA_in i tree height _ _ e)

omit [DecidableEq Name] in
theorem upper_in : ∀ e ∈ (upperAt ω secret part).2, (∃ c, e.1 = .root secret c) ∨ ∃ a, e.1 = .roots secret a := fun e m => by
  simp only [upperAt, upperA, labRun_bind, labRun_mapM, labRun_ask, List.mem_append, List.mem_flatMap, List.mem_singleton] at m
  rcases m with ⟨_, -, rfl⟩ | m
  exacts [.inl ⟨_, rfl⟩, .inr (levelsA_in ω _ _ _ _ _ e m)]

/-- What the salted Held needs of the one under it. -/
structure Ready (held : Held Name) (oracles : ℕ) : Prop where
  regular : (held.attempts false).2.Regular ([held.anchor, held.sealed].map fun o => (o.1, o.2.1)) 0
  few : ∀ τ, (held.play τ).sent.length ≤ oracles
  anchor : held.anchor.2.1.leaves ≤ 2 ^ 40

theorem proof_shown (like : Like part held) (ready : Ready held oracles) (covers : Covers keys part.copies oracles) (played : Played ω secret (saltHeld keys σ held)) :
    let H := saltHeld keys σ held
    ((heldProof ω secret part hashes H).1, logEntries (heldProof ω secret part hashes H).2 ++ treesNow ω (At.proof secret false) (heldPlay ω secret H).moves (heldPlay ω secret H).sent) =
      shownProof ω secret part hashes σ (held.offline (tossesAt ω (At.proof secret false))) := by
  intro H
  have play : heldPlay ω secret H = _ := play_saltHeld keys σ held _
  have moves : (heldPlay ω secret H).moves = (held.play (tossesAt ω (At.proof secret false))).moves := by rw [play]
  have inside := regular_inside (tossesAt ω (At.proof secret false)) [held.anchor, held.sealed] (name := held.anchor.1) (shape := held.anchor.2.1) _ _ _ [] [] ready.regular (by simp) (by simp [FlashProve.Compiler.opened])
  refine (congrArg (Prod.mk _) (congrArg (_ ++ ·) (treesNow_eq ω _ played.regular))).trans ?_
  refine Eq.trans (b := Twin.proofOf ω (At.proof secret false) (saltsOf (heldPlay ω secret H).sent) part.label _ (heldPlay ω secret H).moves _) rfl ?_
  rw [moves]
  refine proofOf_congr _ _ (fun _ _ => rfl) (.cons ⟨rfl, .of_salts rfl fun p m => ?_⟩ (.cons ⟨rfl, .of_salts rfl fun p _ => ?_⟩ .nil)) fun k s m => ⟨fun _ _ => rfl, fun z p mp => ?_⟩
  · have lt := inside p ((congrArg (·.1) like.anchor : held.anchor.1 = part.anchor.1) ▸ m)
    have shape : held.anchor.2.1 = part.anchor.2 := congrArg (·.2.1) like.anchor
    simp only [TL.shown, H, saltHeld, saltedAt, covers.anchor p (lt.trans_le ready.anchor), shape ▸ lt, true_and, and_true, shape]
    split_ifs with z
    · rfl
    · rw [not_not.1 z, List.take_zero, List.take_zero]
  · simp only [TL.shown, H, saltHeld, if_pos covers.sealed]
  · have sent := play_sent (tossesAt ω (At.proof secret false)) [held.anchor, held.sealed] (held.attempts false).2 [] [] rfl
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 m
    erw [← sent, List.getElem?_map] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    have lt := opened_inside ready.regular y (List.mem_of_getElem? hy) p mp
    have small := (regular_sent _ _ _ _ _ [] [] ready.regular nofun y (List.mem_of_getElem? hy)).2.1
    rw [play]
    exact saltsOf_sentAll _ hy (List.mem_filterMap.2 ⟨_, covers.proof k ((List.getElem?_eq_some_iff.1 hy).1.trans_le (ready.few _)) p (lt.trans_le small), rfl⟩) z lt

/-- **The files of the salted Held.** -/
theorem bare_shown (like : Like part held) (ready : Ready held oracles) (covers : Covers keys part.copies oracles) (played : Played ω secret (saltHeld keys σ held)) :
    { rangedBare part.copies (bare (labRun ω (heldA secret part hashes (saltHeld keys σ held))).1) with trees := fun _ => [] } =
      rangedBare part.copies (shownBare ω secret part hashes σ (held.offline (tossesAt ω (At.proof secret false)))) := by
  have gives := (held_replay ω secret hashes (Like.salt σ like) played.finds played.kept).1
  have play : heldPlay ω secret (saltHeld keys σ held) = _ := play_saltHeld keys σ held _
  have proof := congrArg Prod.fst (proof_shown ω secret hashes σ like ready covers played)
  rw [show (heldProof ..).1 = _ from proof, play] at gives
  have values : ∀ c, 1 ≤ c ∧ c ≤ part.copies → ((held.offline (tossesAt ω (At.proof secret false))).data c).2 = (held.play (tossesAt ω (At.proof secret false))).result.1.2 c := fun c h => by
    have lt : c - 1 < held.copies := by rw [like.copies]; omega
    simp [Offline.data, Held.offline, List.getD_eq_getElem?_getD, lt, show 1 + (c - 1) = c by omega]
  simp only [rangedBare, bare, shownBare, Bare.mk.injEq, true_and]
  refine ⟨gives.commitment, gives.weights, funext fun c => if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl, funext fun c => if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl,
    funext fun c => if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl⟩
  · rw [gives.names, values c h]
  · rw [gives.statement, gives.weights, values c h]; rfl
  · rw [gives.data]; exact Prod.ext rfl (values c h).symm

/-- **Its public entries.** -/
theorem now_shown (like : Like part held) (ready : Ready held oracles) (covers : Covers keys part.copies oracles) (played : Played ω secret (saltHeld keys σ held))
    {helds : ℕ → Option (Held Name)} (here : helds secret = some (saltHeld keys σ held)) :
    (logEntries ((labRun ω (heldA secret part hashes (saltHeld keys σ held))).2.filter fun e => startClass helds (fun s => tossesAt ω (At.proof s false)) e.1 = .now)).Perm
      (shownNow ω secret part hashes σ (held.offline (tossesAt ω (At.proof secret false)))) := by
  have like' := Like.salt (keys := keys) σ like
  generalize hH : saltHeld keys σ held = H at played here like'
  have play : heldPlay ω secret H = _ := hH ▸ play_saltHeld keys σ held _
  have moves : (H.play (tossesAt ω (At.proof secret false))).moves = (held.offline (tossesAt ω (At.proof secret false))).moves := (congrArg Play.moves play :)
  have a1 : H.anchor.1 = part.anchor.1 := congrArg (·.1) like'.anchor
  have a2 : H.anchor.2.1 = part.anchor.2 := congrArg (·.2.1) like'.anchor
  have s1 : H.sealed.1 = part.sealName := congrArg (·.1) like'.sealed
  refine (((held_replay ω secret hashes like' played.finds played.kept).2.filter _).map _).trans ?_
  have all : ∀ {l : List (Entry At)}, (∀ e ∈ l, startClass helds (fun s => tossesAt ω (At.proof s false)) e.1 = .now) →
      (l.filter fun e => startClass helds (fun s => tossesAt ω (At.proof s false)) e.1 = .now) = l := fun h => List.filter_eq_self.2 fun e m => decide_eq_true (h e m)
  simp only [heldLog, List.filter_append (l₁ := _ ++ _), shownNow]
  rw [List.filter_append, all (l := (upperAt ω secret part).2) fun e m => by rcases upper_in ω secret e m with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] <;> rfl,
    all (l := (labRun ω (pointA secret part _)).2) fun e m => by rcases List.mem_pair.1 m with rfl | rfl <;> rfl, all (l := [_]) fun e m => by rw [List.mem_singleton.1 m]; rfl,
    (List.filter_eq_nil_iff (l := List.flatMap _ _)).2 fun e m => by
      obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
      simp [startClass], List.append_nil]
  simp only [List.map_append]
  refine .append (.append_right _ (.append (.append_right _ (.append_right _ (.of_eq ?_))) (.of_eq ?_))) ?_
  · refine (filter_lift _ _ _ fun a => startClass helds (fun s => tossesAt ω (At.proof s false)) a = .now).trans (congrArg (List.map _) ?_)
    have now := now_leavesAt (τ := tossesAt ω (At.proof secret false)) played.regular (TL.of ω (At.anchor secret) 0) (name := H.anchor.1) (o := H.anchor.2) (.inr (List.lookup_cons_self ..))
    have inside := regular_inside (tossesAt ω (At.proof secret false)) [H.anchor, H.sealed] (name := H.anchor.1) (shape := H.anchor.2.1) _ _ _ [] [] played.regular (by simp) (by simp [FlashProve.Compiler.opened])
    erw [moves, a1, a2] at now inside
    refine Eq.trans (List.filter_congr fun e _ => ?_) (now.trans (Twin.now_salts _ _ fun p m _ => ⟨rfl, fun z => ?_⟩))
    · cases e.1 <;> simp [startClass, here, moves, a1, a2, Seen, locOf, Loc.ad]
    · have shape : held.anchor.2.1 = part.anchor.2 := congrArg (·.2.1) like.anchor
      have lt := inside p m
      simp only [leavesAt, ← hH, saltHeld, saltedAt, shape, covers.anchor p (lt.trans_le (shape ▸ ready.anchor)), lt, z, ne_eq, not_false_eq_true, and_self, if_true]
  · refine (filter_lift _ _ _ fun a => startClass helds (fun s => tossesAt ω (At.proof s false)) a = .now).trans ?_
    simp only [startClass, here, Option.elim_some, moves, a1, s1]
    split_ifs with open_
    · simp only [decide_true, List.filter_true]
      refine congrArg _ (TL.log_inside _ _ fun p lt => Prod.ext ?_ ?_)
      · simp only [leavesAt, ← hH, saltHeld, if_pos covers.sealed]
      · have ne : part.sealName ≠ part.anchor.1 := fun e => by simp [openedSecond, e] at open_
        rw [openedSecond, if_neg ne] at open_
        obtain ⟨q, mq⟩ := open_
        have look : [H.anchor, H.sealed].lookup part.sealName = some H.sealed.2 := by
          rw [like'.anchor, like'.sealed]; simp [List.lookup_cons, beq_false_of_ne ne]
        have inside := regular_inside (tossesAt ω (At.proof secret false)) [H.anchor, H.sealed] (name := part.sealName) (shape := part.sealShape) _ _ _ [] [] played.regular
          (by rw [lookup_shape, look, like'.sealed]; rfl) (by simp [FlashProve.Compiler.opened]) q (moves ▸ mq)
        obtain rfl : p = q := by simp only [Committed.sealShape] at lt inside; omega
        have both := names_nodup (tossesAt ω (At.proof secret false)) [H.anchor, H.sealed] (H.attempts false).2 [] [] 0 played.regular nofun
        exact (moves ▸ contentAt_play played.regular (both.2 _ _ look) (moves ▸ mq) :).symm
    · simp
  · have split := (log_split (ω := ω) (i := At.proof secret false) (play := heldPlay ω secret H) (now := fun a => startClass helds (fun s => tossesAt ω (At.proof s false)) a = .now)
      (fun a => by simp only [startClass, here, Option.elim_some]; rfl) (.refl _) (replay := (heldProof ω secret part hashes H).2) fun e m => by
        obtain ⟨l, e', -, within⟩ := attempt_addresses (Name := Name) ω (At.proof secret false) _ _ _ _ _ _ le_rfl
        obtain ⟨a, mem, q⟩ := List.mem_map.1 (e' ▸ List.mem_map_of_mem (f := Prod.fst) m)
        exact ⟨a, q.symm, fun k l e => by have := within a mem; rw [e] at this; cases l <;> exact this⟩).1
    subst hH
    refine (List.Perm.of_eq ?_).trans (split.trans (.of_eq (congrArg Prod.snd (proof_shown ω secret hashes σ like ready covers played))))
    exact congrArg _ (List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl)

/-! ## Trimming, and the copies -/

omit ω secret hashes σ o in
theorem play_trim (regular : (held.attempts false).2.Regular ([held.anchor, held.sealed].map fun o => (o.1, o.2.1)) 0) (τ : Tosses) : held.trim.play τ = held.play τ :=
  (play_inside _ (given := [held.anchor, held.sealed]) (given' := [held.trim.anchor, held.trim.sealed]) (.cons ⟨rfl, rfl, fun _ h => (if_pos h).symm⟩ (.cons ⟨rfl, rfl, fun _ _ => rfl⟩ .nil)) _ 0 [] [] regular).symm

omit ω secret hashes σ o in
theorem Ready.trim (ready : Ready held oracles) : Ready held.trim oracles := ⟨ready.regular, fun τ => play_trim ready.regular τ ▸ ready.few τ, ready.anchor⟩

omit ω secret hashes σ o in
theorem offline_trim (ready : Ready held oracles) (τ : Tosses) : (held.trim.offline τ).at (fun _ => ∅) = (held.offline τ).at fun _ => ∅ := by
  simp only [Offline.at, Held.offline, play_trim ready.regular, Finset.notMem_empty, if_false]; rfl

theorem kept_of_played (ready : Ready held oracles) (played : Played ω secret (saltHeld keys σ held.trim)) : (held.play (tossesAt ω (At.proof secret false))).result.2 = true := by
  have := played.kept
  rwa [heldPlay, play_saltHeld, play_trim ready.regular] at this

/-- Inside its tree a copy of the salted, trimmed Held has the salts σ and the contents of the Held. -/
theorem copy_salted (like : Like part held) (covers : Covers keys part.copies oracles) {c : ℕ} (one : 1 ≤ c) (le : c ≤ part.copies) (salted : Salted (held.copy c)) :
    ∀ p < part.copy.2.leaves, ((saltHeld keys σ held.trim).copy c).2.2 p = (σ (.copy c p), ((held.copy c).2.2 p).2) := fun p lt => by
  have shape : (held.copy c).2.1 = part.copy.2 := congrArg (·.2.1) (like.copy c one le)
  have inside : 1 ≤ c ∧ c ≤ held.copies := ⟨one, like.copies ▸ le⟩
  have small := salted.2.2.2.1
  have z := salted.1
  rw [shape] at small z
  simp only [saltHeld, saltedAt, Held.trim, inside, and_self, if_true, shape, lt, covers.copy c le p (lt.trans_le small), z, ne_eq, not_false_eq_true]

theorem copy_mem {H : Held Name} {e : Entry At} {s c a} (at_ : e.1 = .copy s c a) : e ∈ heldLog ω secret part hashes H ↔
    s = secret ∧ 1 ≤ c ∧ c ≤ part.copies ∧ e ∈ lift (At.copy secret c) 0 ((TL.of ω (At.copy secret c) 0).log part.copy.2 (H.copy c).2.2) := by
  have lifted : ∀ {i : Ad → At} {k l}, e ∈ lift i k l → ∃ b, e.1 = i b := fun m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨_, rfl⟩
  simp only [heldLog, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton, treeLogs_eq]
  constructor
  · rintro ((((((m | ⟨j, lt, m⟩) | m) | m) | m) | m) | m | ⟨_, -, m⟩)
    · obtain ⟨_, q⟩ := lifted m; cases at_.symm.trans q
    · obtain ⟨_, q⟩ := lifted m; cases at_.symm.trans q; exact ⟨rfl, Nat.le_add_left .., lt, m⟩
    · rcases upper_in ω secret e m with ⟨_, q⟩ | ⟨_, q⟩ <;> cases at_.symm.trans q
    · rcases List.mem_pair.1 m with rfl | rfl <;> cases at_
    · obtain ⟨_, q⟩ := lifted m; cases at_.symm.trans q
    · subst m; cases at_
    · obtain ⟨l, e', -, -⟩ := attempt_addresses (Name := Name) ω (At.proof secret false) _ _ _ _ _ _ le_rfl
      obtain ⟨a, -, q⟩ := List.mem_map.1 (e' ▸ List.mem_map_of_mem (f := Prod.fst) m)
      cases q.trans at_
    · obtain ⟨_, q⟩ := lifted m; cases at_.symm.trans q
  · rintro ⟨rfl, one, le, m⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' one
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨j, le, m⟩)))))

theorem held_trees (H : Held Name) {c : ℕ} (one : 1 ≤ c) (le : c ≤ part.copies) :
    (bare (labRun ω (heldA secret part hashes H)).1).trees c = [(labRun ω (buildA (At.copy secret c) 0 part.copy.2 (H.copy c).2.2)).1] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' one
  simp only [bare, heldA, labRun_bind, labRun_pure, labRun_mapM, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show j < part.copies from le),
    Option.map_some, Option.getD_some, List.map_cons, List.map_nil]

end FlashProve.Compiler.Twin2
