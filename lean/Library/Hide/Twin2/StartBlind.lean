-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartBlind.lean: what a start shows reads neither the labels that stay dark nor the salts of leaves that stay shut; and its shut entries by tree.
About definitions, not programs.
-/
import Hide.Twin2.StartView
import Hide.Twin2.HitsOne
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
variable {Name Secret A : Type}

/-- The trees of one commitment. -/
inductive Tr
  | anchor | seal | proof (k : ℕ) | copy (c : ℕ)

def trAddr (t : ℕ × Tr) (l : Loc) : At :=
  match t.2 with
  | .anchor => .anchor t.1 (l.ad 0)
  | .seal => .seal t.1 (l.ad 0)
  | .proof k => .proof t.1 false (l.ad k)
  | .copy c => .copy t.1 c (l.ad 0)

def whose : At → ℕ
  | .anchor s _ | .copy s _ _ | .root s _ | .roots s _ | .sample s _ | .seal s _ | .commitment s | .proof s _ _ => s

theorem whose_tr (t : ℕ × Tr) (l : Loc) : whose (trAddr t l) = t.1 := by obtain ⟨s, t⟩ := t; cases t <;> rfl

theorem trAddr_inj {t t' : ℕ × Tr} {a b : Loc} (e : trAddr t a = trAddr t' b) : t = t' ∧ a = b := by
  obtain ⟨s, t⟩ := t; obtain ⟨s', t'⟩ := t'
  cases t <;> cases t' <;> simp only [trAddr, reduceCtorEq, At.anchor.injEq, At.seal.injEq, At.proof.injEq, At.copy.injEq, true_and] at e
  · exact ⟨by rw [e.1], (Loc.ad_inj e.2).2⟩
  · exact ⟨by rw [e.1], (Loc.ad_inj e.2).2⟩
  · exact ⟨by rw [e.1, (Loc.ad_inj e.2).1], (Loc.ad_inj e.2).2⟩
  · exact ⟨by rw [e.1, e.2.1], (Loc.ad_inj e.2.2).2⟩

theorem TL.of_congr {ω ω' : A → Digest} {i : Ad → A} {k : ℕ} (h : ∀ l : Loc, ω' (i (l.ad k)) = ω (i (l.ad k))) : TL.of ω' i k = TL.of ω i k := by
  simp only [TL.of, h (.leaf _), h (.part _ _), h (.four _), h (.node _ _), show ∀ p, Ad.leaf k p = (Loc.leaf p).ad k from fun _ => rfl, show ∀ p j, Ad.part k p j = (Loc.part p j).ad k from fun _ _ => rfl,
    show ∀ p, Ad.four k p = (Loc.four p).ad k from fun _ => rfl, show ∀ p j, Ad.node k p j = (Loc.node p j).ad k from fun _ _ => rfl]

variable [DecidableEq Name]

theorem replay_lookup (i : Ad → A) (shows) : ∀ (moves : List (Move Name)) (t) (seen seen' : List (Name × HashCore.Hide.Twin2.Shown)) (file c), (∀ n, seen.lookup n = seen'.lookup n) →
    replayA i shows moves t seen file c = replayA i shows moves t seen' file c := by
  intro moves
  induction moves with
  | nil => intros; rfl
  | cons m l ih =>
    intro t seen seen' file c h
    have one := fun t file c => ih t seen seen' file c h
    cases m with
    | oracle n s => simp only [replayA, fun t x file c => ih t ((n, x) :: seen) ((n, x) :: seen') file c fun a => by simp only [List.lookup_cons, h]]
    | _ => simp only [replayA, one, h]

/-- The places of the seal that count as opened. -/
def sealOpen (moves : List (Move Name)) (anchor sealed : Name) : Finset ℕ := if (openedSecond moves anchor sealed).Nonempty then {0} else ∅

/-- Names and shapes of anchor and seal. -/
def infoOf (part : Committed Name Secret) : (Name × TreeShape) × Name × TreeShape := (part.anchor, part.sealName, part.sealShape)

/-- What the moves tell of each tree. -/
def trPub (p : (Name × TreeShape) × Name × TreeShape) (moves : List (Move Name)) : Tr → Option (TreeShape × Finset ℕ)
  | .anchor => some (p.1.2, FlashProve.Compiler.opened moves p.1.1)
  | .seal => some (p.2.2, sealOpen moves p.1.1 p.2.1)
  | .proof k => pubOf moves k
  | .copy _ => none

def trKey : Tr → ℕ → Option HeldKey
  | .anchor, p => some (.anchor p)
  | .seal, p => if p = 0 then some .sealed else none
  | .proof k, p => some (.proof k p)
  | .copy c, p => some (.copy c p)

/-- **The files and the public entries of one commitment are blind.** -/
theorem shown_congr {ω ω' : At → Digest} {σ σ' : HeldKey → Bytes} (s : ℕ) (part : Committed Name Secret) (hashes : Bytes) (o : Offline Name)
    (other : ∀ a, whose a = s → (∀ l, a ≠ trAddr (s, .anchor) l) → (∀ k l, a ≠ trAddr (s, .proof k) l) → ω' a = ω a)
    (lab : ∀ t, ∀ y ∈ trPub (infoOf part) o.moves t, ∀ l, HashCore.Hide.Twin2.Seen y.1 y.2 l → ω (trAddr (s, t) l) = ω' (trAddr (s, t) l))
    (salt : ∀ t, ∀ y ∈ trPub (infoOf part) o.moves t, y.1.rule.saltLength ≠ 0 → ∀ p ∈ y.2, ∀ k ∈ trKey t p, σ k = σ' k) :
    shownBare ω s part hashes σ o = shownBare ω' s part hashes σ' o ∧ shownNow ω s part hashes σ o = shownNow ω' s part hashes σ' o := by
  have anchor : ∀ l, HashCore.Hide.Twin2.Seen part.anchor.2 (FlashProve.Compiler.opened o.moves part.anchor.1) l → (TL.of ω (At.anchor s) 0).at l = (TL.of ω' (At.anchor s) 0).at l :=
    fun l z => (TL.at_of ..).trans ((lab .anchor _ rfl l z).trans (TL.at_of ..).symm)
  have sealed : TL.of ω' (At.seal s) 0 = TL.of ω (At.seal s) 0 := TL.of_congr fun l => other _ rfl nofun nofun
  have copy : copyRootAt ω' s part = copyRootAt ω s part := funext fun c => by
    rw [copyRootAt, copyRootAt, show TL.of ω' (At.copy s (c - 1 + 1)) 0 = TL.of ω (At.copy s (c - 1 + 1)) 0 from TL.of_congr fun l => other _ rfl nofun nofun]
  have upper : upperAt ω' s part = upperAt ω s part := by
    rw [upperAt, copy]
    exact labRun_congr _ fun e m => by rcases upper_in ω s e m with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] <;> exact other _ rfl nofun nofun
  have root : rootAt ω' s part = rootAt ω s part := (TL.root_seen anchor).symm
  have point : labRun ω' (pointA s part (rootAt ω' s part)) = labRun ω (pointA s part (rootAt ω s part)) := by
    rw [root]
    refine labRun_congr _ fun e m => ?_
    simp only [pointA, chainA, cellA, labRun_bind, labRun_ask, labRun_pure, List.append_nil, List.mem_append, List.mem_singleton] at m
    rcases m with rfl | rfl <;> exact other _ rfl nofun nofun
  have commit : ω' (.commitment s) = ω (.commitment s) := other _ rfl nofun nofun
  have sa : ∀ z, part.anchor.2.rule.saltLength ≠ 0 → ∀ p ∈ FlashProve.Compiler.opened o.moves part.anchor.1, σ (.anchor p) = σ' (.anchor p) := fun (_ : Unit) z p m => salt .anchor _ rfl z p m _ rfl
  have ss : (openedSecond o.moves part.anchor.1 part.sealName).Nonempty → σ .sealed = σ' .sealed := fun n =>
    salt .seal _ rfl (by simp [infoOf, Committed.sealShape, LeafRule.saltLength]) 0 (by simp [infoOf, sealOpen, n]) _ rfl
  have proof : shownProof ω s part hashes σ o = shownProof ω' s part hashes σ' o := by
    have go : ∀ x : Bytes, SameAt o.moves part.sealName ((TL.of ω (At.seal s) 0).shown part.sealShape fun _ => x) ((TL.of ω (At.seal s) 0).shown part.sealShape fun _ => σ' .sealed) →
        Twin.proofOf ω (At.proof s false) (fun k p => σ (.proof k p)) part.label (part.configuration ++ hashes ++ o.options ++ HashCore.Hide.Twin2.sealAt ω s part ++ top (upperAt ω s part).1) o.moves
          (seenAt ω s part (fun p => σ (.anchor p)) fun _ => x) = shownProof ω' s part hashes σ' o := fun x same => by
      rw [shownProof, upper, HashCore.Hide.Twin2.sealAt, HashCore.Hide.Twin2.sealAt, seenAt, seenAt, sealed]
      exact proofOf_congr _ _ (fun a h => other _ rfl nofun fun k l e => h k l (by cases e; rfl)) (.cons ⟨rfl, (shown_same anchor (sa ())).2⟩ (.cons ⟨rfl, same⟩ .nil))
        fun k y hy => ⟨lab (.proof k) y hy, fun z p m => salt (.proof k) y hy z p m _ rfl⟩
    by_cases e : part.sealName = part.anchor.1
    · refine Eq.trans ?_ (go (σ' .sealed) fun _ _ _ _ _ _ => rfl)
      simp only [shownProof, Twin.proofOf, attemptA]
      rw [funext fun t => replay_lookup _ _ _ t _ (seenAt ω s part (fun p => σ (.anchor p)) fun _ => σ' .sealed) _ _ fun n => by
        simp only [seenAt, e, List.lookup_cons]; cases n == part.anchor.1 <;> rfl]
    · exact go _ (.of_salts rfl fun p m => by rw [TL.shown, TL.shown, ss ⟨p, by rwa [openedSecond, if_neg e]⟩])
  refine ⟨by simp only [shownBare, proof, upper, copy, commit, HashCore.Hide.Twin2.sealAt, sealed], ?_⟩
  simp only [shownNow, proof, upper, point, commit, HashCore.Hide.Twin2.sealAt, sealed]
  rw [TL.now_seen anchor, now_salts (TL.of ω' (At.anchor s) 0) _ (leaf := leavesAt o.moves part.anchor.1 fun p => σ (.anchor p)) (leaf' := leavesAt o.moves part.anchor.1 fun p => σ' (.anchor p)) fun p m _ => ⟨rfl, fun z => sa () z p m⟩]
  split_ifs with n
  · rw [ss n]
  · rfl

/-- The trees of a Held by name. -/
def trLeaves (held : Held Name) (τ : Tosses) : Tr → Leaves
  | .anchor => held.anchor.2.2
  | .seal => held.sealed.2.2
  | .proof k => (((held.play τ).sent[k]?).map (·.2.2)).getD default
  | .copy c => (held.copy c).2.2

variable {ω : At → Digest} {s : ℕ} {part : Committed Name Secret} {hashes : Bytes} {H : Held Name}

/-- The logs of anchor, seal and the proof's trees lie in the log of the release. -/
theorem tree_in (t : Tr) {y} (hy : y ∈ trPub (infoOf part) (heldPlay ω s H).moves t) :
    ∀ e ∈ (tl fun l => ω (trAddr (s, t) l)).log y.1 (trLeaves H (tossesAt ω (At.proof s false)) t), (trAddr (s, t) e.1, e.2) ∈ heldLog ω s part hashes H := fun e m => by
  simp only [heldLog, List.mem_append]
  cases t with
  | anchor => cases hy; exact .inl (.inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem m))))))
  | «seal» => cases hy; exact .inl (.inl (.inr (List.mem_map_of_mem m)))
  | proof k =>
    obtain ⟨o, ho, rfl⟩ := pubOf_play hy
    refine .inr (.inr (treeLogs_eq ω _ _ _ ▸ List.mem_flatMap.2 ⟨(o, k), List.mem_zipIdx_iff_getElem?.2 ho, List.mem_map_of_mem (f := fun e : Entry Loc => (At.proof s false (e.1.ad k), e.2)) ?_⟩))
    rwa [trLeaves, show (H.play _).sent[k]? = some o from ho] at m
  | copy => cases hy

theorem trees_length (O : ℕ) : ∑ t ∈ insert Tr.anchor (insert Tr.seal ((Finset.range O).image Tr.proof)), ((trPub (infoOf part) (heldPlay ω s H).moves t).elim 0 fun y => (addrs y.1).length) ≤
    (heldLog ω s part hashes H).length := by
  have own : ∀ (sent : Oracles Name) j O, ∑ k ∈ Finset.range O, ((sent[k]?).elim 0 fun o => (addrs o.2.1).length) ≤ (treeLogs ω (At.proof s false) sent j).length := fun sent => by
    induction sent with
    | nil => simp
    | cons o l ih =>
      intro j O
      obtain _ | O := O
      · simp
      have := ih (j + 1) O
      rw [treeLogs_eq] at this ⊢
      rw [Finset.sum_range_succ', List.zipIdx_cons, List.flatMap_cons, List.length_append, Nat.add_comm]
      exact Nat.add_le_add (by rw [lift, List.length_map, ← List.length_map (·.1), log_addrs]; rfl) this
  have len : ∀ i k t y l, (lift (A := At) i k (TL.log t y l)).length = (addrs y).length := fun i k t y l => by rw [lift, List.length_map, ← List.length_map (·.1), log_addrs]
  have := own (heldPlay ω s H).sent 0 O
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_image fun _ _ _ _ e => by cases e; rfl,
    Finset.sum_congr rfl (g := fun k => ((heldPlay ω s H).sent[k]?).elim 0 fun o => (addrs o.2.1).length) fun k _ => by
      rw [trPub, pubOf, ← show (heldPlay ω s H).sent.map _ = oraclesOf (heldPlay ω s H).moves from play_sent _ _ _ [] [] rfl, List.getElem?_map]
      cases (heldPlay ω s H).sent[k]? <;> rfl]
  simp only [heldLog, List.length_append, len, trPub, infoOf, Option.elim_some]
  omega

/-- **An entry of the class shut is a shut entry of one of these trees.** -/
theorem held_shut (like : Like part H) {helds : ℕ → Option (Held Name)} (here : helds s = some H) {e} (m : e ∈ heldLog ω s part hashes H)
    (cls : startClass helds (fun s => tossesAt ω (At.proof s false)) e.1 = .shut) :
    ∃ t, ∃ y ∈ trPub (infoOf part) (heldPlay ω s H).moves t, ∃ e' ∈ (tl fun l => ω (trAddr (s, t) l)).shut y.1 (trLeaves H (tossesAt ω (At.proof s false)) t) y.2, e'.2 = e.2 := by
  have a1 : H.anchor.1 = part.anchor.1 := congrArg (·.1) like.anchor
  have a2 : H.anchor.2.1 = part.anchor.2 := congrArg (·.2.1) like.anchor
  have s1 : H.sealed.1 = part.sealName := congrArg (·.1) like.sealed
  simp only [heldLog, List.mem_append, List.mem_flatMap, List.mem_singleton] at m
  rcases m with (((((m | ⟨j, -, m⟩) | m) | m) | m) | rfl) | m
  · obtain ⟨e', b, rfl⟩ := List.mem_map.1 m
    refine ⟨.anchor, _, rfl, e', List.mem_filter.2 ⟨b, ?_⟩, rfl⟩
    simp only [startClass, here, Option.elim_some, seen_ad, a1, a2] at cls
    exact decide_eq_true fun z => nomatch (if_pos z).symm.trans cls
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; cases cls
  · rcases upper_in ω s e m with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] at cls <;> cases cls
  · simp only [pointA, chainA, cellA, labRun_bind, labRun_ask, labRun_pure, List.append_nil, List.mem_append, List.mem_singleton] at m
    rcases m with rfl | rfl <;> cases cls
  · obtain ⟨e', b, rfl⟩ := List.mem_map.1 m
    refine ⟨.seal, _, rfl, e', List.mem_filter.2 ⟨b, ?_⟩, rfl⟩
    simp only [startClass, here, Option.elim_some, a1, s1] at cls
    have n : ¬ (openedSecond (heldPlay ω s H).moves part.anchor.1 part.sealName).Nonempty := fun z => nomatch (if_pos z).symm.trans cls
    simp only [infoOf, sealOpen, if_neg n]
    cases e'.1 <;> simp [Loc.Shown]
  · cases cls
  · obtain ⟨k, o, ho, e', b, q⟩ := (log_split (play := heldPlay ω s H) (now := fun a => startClass helds (fun s => tossesAt ω (At.proof s false)) a = .now)
      (fun a => by simp only [startClass, here, Option.elim_some]; rfl) (.refl _) (attempt_states ω _ _ _ _ _ _)).2 e (List.mem_append.2 m) (by rw [cls]; nofun)
    refine ⟨.proof k, (o.2.1, FlashProve.Compiler.opened (heldPlay ω s H).moves o.1), ?_, e', ?_, q⟩
    · rw [trPub, pubOf, ← show (heldPlay ω s H).sent.map _ = oraclesOf (heldPlay ω s H).moves from play_sent _ _ _ [] [] rfl, List.getElem?_map, Option.mem_def.1 ho]; rfl
    · rwa [trLeaves, show (H.play _).sent[k]? = some o from ho]

end FlashProve.Compiler.Twin2
