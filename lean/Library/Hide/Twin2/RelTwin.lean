-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RelTwin.lean: one release (the setup's or a link's) at labels and salts; two such that differ only in rows that aren't shown publish the same.
About definitions, not programs.
-/
import Hide.Twin2.LinkHits
import Hide.Twin2.RowsTwin
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
def rowTr : Tr → Prop
  | .proof _ => False
  | _ => True

section held
variable {Name Secret : Type} [DecidableEq Name] {ω ω' : At → Digest} {s : ℕ} {part : Committed Name Secret} {H H' : Held Name}

theorem heldLog_whose {hashes e} (m : e ∈ heldLog ω s part hashes H) : whose e.1 = s := by
  simp only [heldLog, List.mem_append, List.mem_flatMap, List.mem_singleton, treeLogs_eq] at m
  rcases m with (((((m | ⟨j, -, m⟩) | m) | m) | m) | rfl) | m | ⟨_, -, m⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl
  · rcases upper_in ω s e m with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] <;> rfl
  · rcases List.mem_pair.1 m with rfl | rfl <;> rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl
  · rfl
  · obtain ⟨a, q, -⟩ := attempt_states ω _ _ _ _ _ _ e m; rw [q]; rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl

theorem class_whose {helds : ℕ → Option (Held Name)} (here : helds s = some H) {a : At} (w : whose a = s) :
    startClass helds (fun s => tossesAt ω (At.proof s false)) a = startClass (fun _ => some H) (fun _ => tossesAt ω (At.proof s false)) a := by
  subst w
  cases a with
  | proof _ b _ => cases b <;> simp only [startClass, whose] at here ⊢ <;> rw [here]
  | anchor | «seal» => simp only [startClass, whose] at here ⊢; rw [here]; rfl
  | _ => rfl

/-- **Two Held that agree where the proof opens** give one proof and the same public entries. -/
theorem held_twin (hashes : Bytes) (like : Like part H) (like' : Like part H') (play : heldPlay ω' s H' = heldPlay ω s H) (options : (H'.attempts false).1 = (H.attempts false).1)
    (off : ∀ a, (∀ t l, rowTr t.2 → a ≠ trAddr t l) → ω' a = ω a) (roots : copyRootAt ω' s part = copyRootAt ω s part)
    (la : ∀ l, HashCore.Hide.Twin2.Seen part.anchor.2 (FlashProve.Compiler.opened (heldPlay ω s H).moves part.anchor.1) l → ω' (.anchor s (l.ad 0)) = ω (.anchor s (l.ad 0)))
    (ls : ∀ l, HashCore.Hide.Twin2.Seen part.sealShape (openedSecond (heldPlay ω s H).moves part.anchor.1 part.sealName) l → ω' (.seal s (l.ad 0)) = ω (.seal s (l.ad 0)))
    (sa : ∀ p ∈ FlashProve.Compiler.opened (heldPlay ω s H).moves part.anchor.1, (H'.anchor.2.2 p).2 = (H.anchor.2.2 p).2 ∧ (part.anchor.2.rule.saltLength ≠ 0 → (H'.anchor.2.2 p).1 = (H.anchor.2.2 p).1))
    (ss : (openedSecond (heldPlay ω s H).moves part.anchor.1 part.sealName).Nonempty → H'.sealed.2.2 = H.sealed.2.2) :
    (heldProof ω' s part hashes H' = heldProof ω s part hashes H ∧ HashCore.Hide.Twin2.sealAt ω' s part = HashCore.Hide.Twin2.sealAt ω s part ∧ upperAt ω' s part = upperAt ω s part) ∧
      (heldLog ω' s part hashes H').filter (fun e => startClass (fun _ => some H') (fun _ => tossesAt ω' (At.proof s false)) e.1 = .now) =
        (heldLog ω s part hashes H).filter fun e => startClass (fun _ => some H) (fun _ => tossesAt ω (At.proof s false)) e.1 = .now := by
  have o : ∀ a, (∀ s b, a ≠ .anchor s b) → (∀ s b, a ≠ .seal s b) → (∀ s c b, a ≠ .copy s c b) → ω' a = ω a := fun a x y z => off a fun ⟨_, t⟩ l r => by
    cases t; exacts [x _ _, y _ _, r.elim, z _ _ _]
  have la := fun l z => (TL.at_of ω' (At.anchor s) 0 l).trans ((la l z).trans (TL.at_of ω (At.anchor s) 0 l).symm)
  have ls := fun l z => (TL.at_of ω' (At.seal s) 0 l).trans ((ls l z).trans (TL.at_of ω (At.seal s) 0 l).symm)
  have sealed : HashCore.Hide.Twin2.sealAt ω' s part = HashCore.Hide.Twin2.sealAt ω s part := TL.root_seen ls
  have upper : upperAt ω' s part = upperAt ω s part := by
    rw [upperAt, roots]
    exact labRun_congr _ fun e m => by rcases upper_in ω s e m with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] <;> exact o _ nofun nofun nofun
  have point : labRun ω' (pointA s part (rootAt ω' s part)) = labRun ω (pointA s part (rootAt ω s part)) := by
    rw [show rootAt ω' s part = rootAt ω s part from TL.root_seen la]
    exact labRun_congr _ fun e m => by rcases List.mem_pair.1 m with rfl | rfl <;> exact o _ nofun nofun nofun
  have trees : ∀ k, TL.of ω' (At.proof s false) k = TL.of ω (At.proof s false) k := fun k => TL.of_congr fun l => o (.proof s false _) nofun nofun nofun
  have proof : heldProof ω' s part hashes H' = heldProof ω s part hashes H := by
    have go : ∀ x : ℕ → Bytes, SameAt (heldPlay ω s H).moves part.sealName ((TL.of ω' (At.seal s) 0).shown part.sealShape x) ((TL.of ω (At.seal s) 0).shown part.sealShape fun p => (H.sealed.2.2 p).1) →
        proofAt ω' s part hashes (H.attempts false).1 (heldPlay ω s H).moves (saltsOf (heldPlay ω s H).sent) (fun p => (H'.anchor.2.2 p).1) x = heldProof ω s part hashes H := fun x same => by
      rw [heldProof, proofAt, proofAt, sealed, upper]
      exact attempt_blind (fun a _ => (o (.proof s false a) nofun nofun nofun).symm) _ _ _ (.cons ⟨rfl, (shown_same la fun z p m => (sa p m).2 z).2⟩ (.cons ⟨rfl, same⟩ .nil))
        fun y _ => by simp only [showsAt, trees]; exact ⟨trivial, fun _ _ _ _ _ _ => rfl⟩
    rw [heldProof, play, options]
    by_cases e : part.sealName = part.anchor.1
    · have look : ∀ ω₁ a x, proofAt ω₁ s part hashes (H.attempts false).1 (heldPlay ω s H).moves (saltsOf (heldPlay ω s H).sent) a x =
          labRun ω₁ (attemptA (At.proof s false) (showsAt ω₁ (At.proof s false) (saltsOf (heldPlay ω s H).sent)) part.label (part.configuration ++ hashes ++ (H.attempts false).1 ++
            HashCore.Hide.Twin2.sealAt ω₁ s part ++ top (upperAt ω₁ s part).1) (heldPlay ω s H).moves [(part.anchor.1, (TL.of ω₁ (At.anchor s) 0).shown part.anchor.2 a)]) := fun ω a x => by
        simp only [proofAt, attemptA]
        rw [funext fun t => replay_lookup _ _ _ t _ [(part.anchor.1, (TL.of ω (At.anchor s) 0).shown part.anchor.2 a)] _ _ fun n => by
          simp only [seenAt, e, List.lookup_cons]; cases n == part.anchor.1 <;> rfl]
      rw [heldProof, look, look, sealed, upper]
      exact attempt_blind (fun a _ => (o (.proof s false a) nofun nofun nofun).symm) _ _ _ (.cons ⟨rfl, (shown_same la fun z p m => (sa p m).2 z).2⟩ .nil)
        fun y _ => by simp only [showsAt, trees]; exact ⟨trivial, fun _ _ _ _ _ _ => rfl⟩
    · rw [openedSecond, if_neg e] at ls ss
      exact go _ (shown_same ls fun _ p m => by rw [ss ⟨p, m⟩]).2
  refine ⟨⟨proof, sealed, upper⟩, ?_⟩
  have a1 : H.anchor.1 = part.anchor.1 := congrArg (·.1) like.anchor
  have a2 : H.anchor.2.1 = part.anchor.2 := congrArg (·.2.1) like.anchor
  have s1 : H.sealed.1 = part.sealName := congrArg (·.1) like.sealed
  have cls : startClass (fun _ => some H') (fun _ => tossesAt ω' (At.proof s false)) = startClass (fun _ => some H) fun _ => tossesAt ω (At.proof s false) := funext fun a => by
    have play : H'.play _ = H.play _ := play
    cases a with
    | proof _ b _ => cases b <;> simp only [startClass, Option.elim_some, play]
    | anchor | «seal» => simp only [startClass, Option.elim_some, play, a1, a2, s1, show H'.anchor.1 = _ from congrArg (·.1) like'.anchor, show H'.anchor.2.1 = _ from congrArg (·.2.1) like'.anchor,
        show H'.sealed.1 = _ from congrArg (·.1) like'.sealed]
    | _ => rfl
  have none : ∀ ω₁ H₁, ((List.range part.copies).flatMap fun j => lift (At.copy s (j + 1)) 0 ((TL.of ω₁ (At.copy s (j + 1)) 0).log part.copy.2 (Held.copy (Name := Name) H₁ (j + 1)).2.2)).filter
      (fun e => startClass (fun _ => some H) (fun _ => tossesAt ω (At.proof s false)) e.1 = .now) = [] := fun _ _ => List.filter_eq_nil_iff.2 fun e m => by
    obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    simp [startClass]
  have now : ∀ (t : TL) leaf, (lift (At.anchor s) 0 (t.log part.anchor.2 leaf)).filter (fun e => startClass (fun _ => some H) (fun _ => tossesAt ω (At.proof s false)) e.1 = .now) =
      lift (At.anchor s) 0 (t.now part.anchor.2 leaf (FlashProve.Compiler.opened (heldPlay ω s H).moves part.anchor.1)) := fun t leaf => by
    rw [lift, List.filter_map]
    exact congrArg _ (List.filter_congr fun e _ => by simp only [Function.comp, startClass, Option.elim_some, seen_ad, a1, a2, heldPlay]; split_ifs with z <;> simp [z])
  simp only [heldLog, List.filter_append, cls, none, now, proof, play, upper, point, sealed, o (.commitment s) nofun nofun nofun, treeLogs_eq, trees]
  rw [TL.now_seen la, now_salts _ _ (leaf := H'.anchor.2.2) (leaf' := H.anchor.2.2) fun p m _ => sa p m]
  suffices e : (lift (At.seal s) 0 ((TL.of ω' (At.seal s) 0).log part.sealShape H'.sealed.2.2)).filter (fun e => startClass (fun _ => some H) (fun _ => tossesAt ω (At.proof s false)) e.1 = .now) =
      (lift (At.seal s) 0 ((TL.of ω (At.seal s) 0).log part.sealShape H.sealed.2.2)).filter (fun e => startClass (fun _ => some H) (fun _ => tossesAt ω (At.proof s false)) e.1 = .now) by rw [e]
  by_cases n : (openedSecond (heldPlay ω s H).moves part.anchor.1 part.sealName).Nonempty
  · have l0 : (TL.of ω' (At.seal s) 0).leaf 0 = (TL.of ω (At.seal s) 0).leaf 0 := ls (.leaf 0) (.inl ⟨0, 0, .inl (by simp [Committed.sealShape, TreeShape.InFours, lowWidth]), by
      simp [src, HashCore.Hide.Twin2.locOf, Committed.sealShape, TreeShape.InFours]⟩)
    rw [ss n]
    congr 2
    simp [TL.log, Committed.sealShape, TreeShape.InFours, lowWidth, TL.leafEntries, l0]
  · have n : ¬ (openedSecond (H.play (tossesAt ω (At.proof s false))).moves part.anchor.1 part.sealName).Nonempty := n
    simp [lift, List.filter_map, Function.comp_def, startClass, a1, s1, n]

theorem gives_same {made made' : Release Name} {a b c d} (g : Gives ω s part made a b c d) (g' : Gives ω' s part made' a b c d) (commit : ω' (.commitment s) = ω (.commitment s))
    (sealed : HashCore.Hide.Twin2.sealAt ω' s part = HashCore.Hide.Twin2.sealAt ω s part) (upper : upperAt ω' s part = upperAt ω s part) (roots : copyRootAt ω' s part = copyRootAt ω s part) :
    { bare made' with trees := fun _ => [] } = ({ bare made with trees := fun _ => [] } : Bare) := by
  have w : made'.weightsFile = made.weightsFile := by rw [g.weights, g'.weights, sealed, upper]
  simp only [bare, Bare.mk.injEq, true_and]
  exact ⟨by rw [g.commitment, g'.commitment, commit], w, funext fun c => by rw [g.names, g'.names, upper, roots], funext fun c => by rw [g.statement, g'.statement, w, commit, roots],
    funext fun c => by rw [g.data, g'.data]⟩
end held

variable {Weights Safeguard Verdict : Type} (P : Protocol Weights Safeguard Verdict) (string : List Bytes) (keys : List HeldKey) (cm : P.Committers)

def rowShape (t : ℕ × Tr) : TreeShape :=
  match t.2 with
  | .anchor => anchorShapes P t.1
  | .seal => if t.1 = 0 then P.model.sealShape else (P.safeguard.map (·.sealShape)).getD P.model.sealShape
  | _ => copyShape P t.1
def relBase (ω : At → Digest) : List (Held P.Name) := cm.held string (coinsOf (anchorShapes P) ω)
def relHelds (ω : At → Digest) (σ : Salts2) : List (Held P.Name) := (((relBase P string cm ω).map Held.trim).modify 0 (saltHeld keys σ.1)).modify 1 (saltHeld keys σ.2)
def relOk (ω : At → Digest) (σ : Salts2) : Prop := ∀ entry ∈ (relHelds P string keys cm ω σ).zipIdx, Played ω entry.2 entry.1
def relOut (ω : At → Digest) (σ : Salts2) (hashes : Bytes × Bytes) := labRun ω (bothHeld P (relHelds P string keys cm ω σ) hashes)
def relKept (ω : At → Digest) (σ : Salts2) (hashes : Bytes × Bytes) : Kept := ranged P.model.copies (cutKept P (keptOf (relOut P string keys cm ω σ hashes).1 string hashes))
def relClass (ω : At → Digest) (σ : Salts2) : At → Class := startClass ((relHelds P string keys cm ω σ)[·]?) fun s => tossesAt ω (At.proof s false)
/-- What the release's proofs open of anchor and seal. -/
def relNote (ω : At → Digest) (t : ℕ × Tr) : Finset ℕ :=
  ((startPub P ((relBase P string cm ω).zipIdx.map fun h => h.1.offline (tossesAt ω (At.proof h.2 false))) t).map (·.2)).getD ∅
def relContent (ω : At → Digest) (t : ℕ × Tr) (p : ℕ) : Bytes := ((relBase P string cm ω)[t.1]?).elim [] fun h => (trLeaves h (tossesAt ω (At.proof t.1 false)) t.2 p).2
/-- The row trees of a release. -/
def RowIn (t : ℕ × Tr) : Prop := t.1 < (copiesOf P).length ∧ (t.2 = .anchor ∨ t.2 = .seal ∨ ∃ c, 1 ≤ c ∧ c ≤ P.model.copies ∧ t.2 = .copy c)

structure RelTw (Q : ℕ × Tr → Finset ℕ) (ω ω' : At → Digest) (σ σ' : Salts2) : Prop where
  off : ∀ a, (∀ t l, rowTr t.2 → a ≠ trAddr t l) → ω' a = ω a
  lab : ∀ t l, rowTr t.2 → HashCore.Hide.Twin2.Seen (rowShape P t) (Q t) l → ω' (trAddr t l) = ω (trAddr t l)
  salt : ∀ t p, ¬ rowTr t.2 ∨ p ∈ Q t → toSalts σ' (t, p) = toSalts σ (t, p)

variable {P string keys cm} {Q : ℕ × Tr → Finset ℕ} {ω ω' : At → Digest} {σ σ' : Salts2} {O : ℕ}

theorem RelTw.other (h : RelTw P Q ω ω' σ σ') (a : At) (x : ∀ s b, a ≠ .anchor s b) (y : ∀ s b, a ≠ .seal s b) (z : ∀ s c b, a ≠ .copy s c b) : ω' a = ω a :=
  h.off a fun ⟨_, t⟩ l r => by cases t; exacts [x _ _, y _ _, r.elim, z _ _ _]

theorem RelTw.key (h : RelTw P Q ω ω' σ σ') (s : ℕ) (k : HeldKey) (z : ¬ rowTr (keyTr k).1 ∨ (keyTr k).2 ∈ Q (s, (keyTr k).1)) : saltsFor σ' s k = saltsFor σ s k := by
  simpa only [toSalts, trKey_keyTr, Option.map_some, Option.getD_some] using h.salt (s, (keyTr k).1) (keyTr k).2 z

theorem RelTw.tosses (h : RelTw P Q ω ω' σ σ') (s : ℕ) : tossesAt ω' (At.proof s false) = tossesAt ω (At.proof s false) := funext₂ fun _ _ => h.other _ nofun nofun nofun

theorem RelTw.coins (h : RelTw P Q ω ω' σ σ') : coinsOf (anchorShapes P) ω' = coinsOf (anchorShapes P) ω := funext fun s => by
  simp only [coinsOf, show (TL.of ω' (At.anchor s) 0).root (anchorShapes P s) = (TL.of ω (At.anchor s) 0).root (anchorShapes P s) from
    TL.root_seen fun l z => (TL.at_of ..).trans ((h.lab (s, .anchor) l trivial z).trans (TL.at_of ..).symm), fun a => h.other (.sample s a) nofun nofun nofun, fun a => h.other (.proof s false a) nofun nofun nofun]

theorem RelTw.base (h : RelTw P Q ω ω' σ σ') : relBase P string cm ω' = relBase P string cm ω := congrArg (cm.held string) h.coins

theorem relHelds_get (s : ℕ) : (relHelds P string keys cm ω σ)[s]? = ((relBase P string cm ω)[s]?).map fun h => if s ≤ 1 then saltHeld keys (saltsFor σ s) h.trim else h.trim := by
  simp only [relHelds, List.getElem?_modify, List.getElem?_map]
  cases (relBase P string cm ω)[s]? with
  | none => rfl
  | some h => rcases s with _ | _ | s <;> simp [saltsFor]

theorem RelTw.play (h : RelTw P Q ω ω' σ σ') (s : ℕ) (H : Held P.Name) : heldPlay ω' s (saltHeld keys (saltsFor σ' s) H) = heldPlay ω s (saltHeld keys (saltsFor σ s) H) ∧
    (saltHeld keys (saltsFor σ' s) H).attempts = (saltHeld keys (saltsFor σ s) H).attempts := by
  have p : (fun κ : ℕ × ℕ => saltsFor σ' s (.proof κ.1 κ.2)) = fun κ => saltsFor σ s (.proof κ.1 κ.2) := funext fun κ => h.key s _ (.inl id)
  exact ⟨by simp only [heldPlay, play_saltHeld, h.tosses, p], by simp only [saltHeld, p]⟩

theorem RelTw.each (h : RelTw P Q ω ω' σ σ') {A A' : ℕ → Held P.Name → Prop} (k : ∀ entry ∈ (relHelds P string keys cm ω σ).zipIdx, A entry.2 entry.1)
    (go : ∀ s H H', heldPlay ω' s H' = heldPlay ω s H → H'.attempts = H.attempts → [H'.anchor, H'.sealed].map (fun o => (o.1, o.2.1)) = [H.anchor, H.sealed].map (fun o => (o.1, o.2.1)) → A s H → A' s H') :
    ∀ entry ∈ (relHelds P string keys cm ω' σ').zipIdx, A' entry.2 entry.1 := fun ⟨H, s⟩ m => by
  replace m : (relHelds P string keys cm ω' σ')[s]? = some H := List.mem_zipIdx_iff_getElem?.1 m
  rw [relHelds_get, h.base, Option.map_eq_some_iff] at m
  obtain ⟨H₀, a, rfl⟩ := m
  have := k (if s ≤ 1 then saltHeld keys (saltsFor σ s) H₀.trim else H₀.trim, s) (List.mem_zipIdx_iff_getElem?.2 ((relHelds_get s).trans (congrArg _ a)))
  dsimp only at this ⊢
  split_ifs at this ⊢
  · exact go s _ _ (h.play s _).1 (h.play s _).2 rfl this
  · exact go s _ _ (by rw [heldPlay, h.tosses]; rfl) rfl rfl this

theorem RelTw.note (h : RelTw P Q ω ω' σ σ') : relNote P string cm ω' = relNote P string cm ω ∧ ∀ t, rowTr t.2 → relContent P string cm ω' t = relContent P string cm ω t := ⟨funext fun t => by simp only [relNote, h.base, h.tosses], fun t _ => funext fun p => by simp only [relContent, h.base, h.tosses]⟩

theorem RelTw.ok (h : RelTw P Q ω ω' σ σ') (ok : relOk P string keys cm ω σ) : relOk P string keys cm ω' σ' := h.each (A := Played ω) (A' := Played ω') ok fun s H H' e a b p =>
  ⟨by rw [a, b]; exact p.regular, by rw [e, ← finds_blind, finds_congr (ω := ω) fun _ _ => h.other (.proof s false _) nofun nofun nofun]; exact p.finds, e ▸ p.kept⟩

theorem RelTw.kept (h : RelTw P Q ω ω' σ σ') (k : ∀ entry ∈ (relHelds P string keys cm ω σ).zipIdx, (heldPlay ω entry.2 entry.1).result.2 = true) :
    ∀ entry ∈ (relHelds P string keys cm ω' σ').zipIdx, (heldPlay ω' entry.2 entry.1).result.2 = true := h.each (A := fun s H => (heldPlay ω s H).result.2 = true) (A' := fun s H => (heldPlay ω' s H).result.2 = true) k fun _ _ _ e _ _ p => e ▸ p

theorem shape_at {s p} (hp : p ∈ partAt P s) : rowShape P (s, .anchor) = p.2.anchor.2 ∧ rowShape P (s, .seal) = p.2.sealShape ∧ ∀ c, rowShape P (s, .copy c) = p.2.copy.2 := by
  refine ⟨(partAt_lt hp).2, ?_⟩
  unfold partAt at hp
  split_ifs at hp with a b
  · cases hp; exact ⟨if_pos a, fun _ => if_pos a⟩
  · obtain ⟨part, e, rfl⟩ := Option.mem_map.1 hp
    exact ⟨by simp [rowShape, a, Option.mem_def.1 e], fun _ => by simp [rowShape, copyShape, a, Option.mem_def.1 e]⟩
  · cases hp

theorem base_at (ω) {s} (lt : s < (copiesOf P).length) : ∃ h p, (relBase P string cm ω)[s]? = some h ∧ p ∈ partAt P s ∧ Like p.2 h := by
  have e := congrArg List.length (held_copies P cm string (coinsOf (anchorShapes P) ω) 0)
  rw [List.length_map] at e
  have a : (relBase P string cm ω)[s]? = some _ := List.getElem?_eq_getElem (lt.trans_eq e.symm)
  obtain ⟨p, hp, like⟩ := like_at _ _ _ a
  exact ⟨_, p, a, hp, like⟩

theorem note_at {s h p} (a : (relBase P string cm ω)[s]? = some h) (hp : p ∈ partAt P s) (t) :
    relNote P string cm ω (s, t) = ((trPub (infoOf p.2) (h.play (tossesAt ω (At.proof s false))).moves t).map (·.2)).getD ∅ := by
  simp only [relNote, startPub, List.getElem?_map, List.getElem?_zipIdx, a, Option.mem_def.1 hp, Option.map_some, Option.bind_some, Nat.zero_add]; rfl

theorem rel_at (fit : ∀ held ∈ relBase P string cm ω, Fit P O held) (ok : relOk P string keys cm ω σ) (hashes) {s h p} (a : (relBase P string cm ω)[s]? = some h) (hp : p ∈ partAt P s) (like : Like p.2 h) :
    let H := saltHeld keys (saltsFor σ s) h.trim
    (relHelds P string keys cm ω σ)[s]? = some H ∧ Like p.2 H ∧ Played ω s H ∧ (heldPlay ω s H).moves = (h.play (tossesAt ω (At.proof s false))).moves ∧
      ∀ e ∈ heldLog ω s p.2 (hashAt hashes s) H, e ∈ (relOut P string keys cm ω σ hashes).2 := by
  have e : (relHelds P string keys cm ω σ)[s]? = some (saltHeld keys (saltsFor σ s) h.trim) := by
    rw [relHelds_get, a, Option.map_some, if_pos (by rcases (partAt_lt hp).1 with q | q <;> omega)]
  have pl := ok (_, s) (List.mem_zipIdx_iff_getElem?.2 e)
  refine ⟨e, Like.salt _ like.trim, pl, by rw [heldPlay, play_saltHeld, play_trim (fit h (List.mem_of_getElem? a)).regular], fun x m => ?_⟩
  rw [relOut, both_log]
  refine List.mem_flatMap.2 ⟨s, by rcases (partAt_lt hp).1 with rfl | rfl <;> simp, ?_⟩
  simp only [Option.mem_def.1 hp, e, Option.elim_some]
  exact (held_replay ω s _ (Like.salt _ like.trim) pl.finds pl.kept).2.symm.subset m

theorem rel_form (fit : ∀ held ∈ relBase P string cm ω, Fit P O held ∧ Salted held.anchor ∧ Salted held.sealed) (covers : Covers keys P.model.copies O) {t} (m : RowIn P t) :
    t.1 ≤ 1 ∧ (rowShape P t).rule.saltLength ≠ 0 ∧ (rowShape P t).leaves ≤ 2 ^ 40 ∧ (∀ n, (rowShape P t).rule = .parts n → 2 ≤ n) ∧ ∀ p < (rowShape P t).leaves, ∃ k ∈ keys, keyTr k = (t.2, p) := by
  obtain ⟨s, t⟩ := t
  obtain ⟨h, p, a, hp, like⟩ := base_at (string := string) (cm := cm) ω m.1
  obtain ⟨f, sa, ss⟩ := fit h (List.mem_of_getElem? a)
  obtain ⟨x, y, z⟩ := shape_at hp
  refine ⟨by rcases (partAt_lt hp).1 with q | q <;> omega, ?_⟩
  rcases m.2 with e | e | ⟨c, one, le, e⟩ <;> cases e
  · rw [x]; rw [like.anchor] at sa
    exact ⟨sa.1, sa.2.2.2.1, sa.2.2.2.2.1, fun q lt => ⟨_, covers.anchor q (lt.trans_le sa.2.2.2.1), rfl⟩⟩
  · rw [y]; rw [like.sealed] at ss
    exact ⟨ss.1, ss.2.2.2.1, ss.2.2.2.2.1, fun q lt => ⟨_, covers.sealed, by rw [show q = 0 from Nat.lt_one_iff.1 lt]; rfl⟩⟩
  · have sc := f.salted c one (f.copies ▸ le)
    rw [z]; rw [like.copy c one (like.copies ▸ f.copies ▸ le)] at sc
    exact ⟨sc.1, sc.2.2.2.1, sc.2.2.2.2.1, fun q lt => ⟨_, covers.copy c le q (lt.trans_le sc.2.2.2.1), rfl⟩⟩

theorem RelTw.files (h : RelTw P Q ω ω' σ σ') (fit : ∀ held ∈ relBase P string cm ω, Fit P O held) (covers : Covers keys P.model.copies O) (ok : relOk P string keys cm ω σ)
    (sub : ∀ s, relNote P string cm ω (s, .anchor) ⊆ Q (s, .anchor) ∧ relNote P string cm ω (s, .seal) ⊆ Q (s, .seal)) (hashes) :
    noTrees (relKept P string keys cm ω' σ' hashes) = noTrees (relKept P string keys cm ω σ hashes) ∧
      ∀ e, (e ∈ (relOut P string keys cm ω' σ' hashes).2 ∧ relClass P string keys cm ω' σ' e.1 = .now) ↔ (e ∈ (relOut P string keys cm ω σ hashes).2 ∧ relClass P string keys cm ω σ e.1 = .now) := by
  have ok' := h.ok ok
  have fit' : ∀ held ∈ relBase P string cm ω', Fit P O held := by rw [h.base]; exact fit
  have one : ∀ s H p, (relBase P string cm ω)[s]? = some H → p ∈ partAt P s → let K := saltHeld keys (saltsFor σ s) H.trim; let K' := saltHeld keys (saltsFor σ' s) H.trim
      ({ bare (labRun ω' (heldA s p.2 (hashAt hashes s) K')).1 with trees := fun _ => [] } : Bare) = { bare (labRun ω (heldA s p.2 (hashAt hashes s) K)).1 with trees := fun _ => [] } ∧
      ∀ e, (e ∈ (labRun ω' (heldA s p.2 (hashAt hashes s) K')).2 ∧ relClass P string keys cm ω' σ' e.1 = .now) ↔ (e ∈ (labRun ω (heldA s p.2 (hashAt hashes s) K)).2 ∧ relClass P string keys cm ω σ e.1 = .now) := fun s H p a hp => by
    intro K K'
    obtain ⟨p', hp', like⟩ := like_at _ _ _ a
    cases Option.mem_unique hp' hp
    obtain ⟨here, lk, pl, moves, -⟩ := rel_at fit ok hashes a hp like
    obtain ⟨here', lk', pl', -, -⟩ := rel_at fit' ok' hashes (by rw [h.base]; exact a) hp like
    obtain ⟨x, y, z⟩ := shape_at hp
    obtain ⟨na, ns⟩ := sub s
    rw [note_at a hp, ← moves] at na ns
    replace na : FlashProve.Compiler.opened (heldPlay ω s K).moves p.2.anchor.1 ⊆ Q (s, .anchor) := na
    replace ns : sealOpen (heldPlay ω s K).moves p.2.anchor.1 p.2.sealName ⊆ Q (s, .seal) := ns
    have roots : copyRootAt ω' s p.2 = copyRootAt ω s p.2 := funext fun c => by
      rw [copyRootAt, copyRootAt, TL.root_seen fun l w => (TL.at_of ..).trans ((h.lab (s, .copy _) l trivial (z _ ▸ w)).trans (TL.at_of ..).symm)]
    have inside : openedSecond (heldPlay ω s K).moves p.2.anchor.1 p.2.sealName ⊆ sealOpen (heldPlay ω s K).moves p.2.anchor.1 p.2.sealName := fun q mq => by
      rw [sealOpen, if_pos ⟨q, mq⟩]
      have ne : p.2.sealName ≠ p.2.anchor.1 := fun e => by simp [openedSecond, e] at mq
      rw [openedSecond, if_neg ne] at mq
      have look : [K.anchor, K.sealed].lookup p.2.sealName = some K.sealed.2 := by rw [lk.anchor, lk.sealed]; simp [List.lookup_cons, beq_false_of_ne ne]
      have := regular_inside (tossesAt ω (At.proof s false)) [K.anchor, K.sealed] (name := p.2.sealName) (shape := p.2.sealShape) _ _ _ [] [] pl.regular
        (by rw [lookup_shape, look, lk.sealed]; rfl) (by simp [FlashProve.Compiler.opened]) q mq
      exact Finset.mem_singleton.2 (Nat.lt_one_iff.1 this)
    obtain ⟨⟨pf, sl, up⟩, log⟩ := held_twin (hashAt hashes s) lk lk' (h.play s _).1 (congrArg (fun f => (f false).1) (h.play s _).2) h.off roots
      (fun l w => h.lab (s, .anchor) l trivial (x ▸ w.mono na)) (fun l w => h.lab (s, .seal) l trivial (y ▸ w.mono (inside.trans ns)))
      (fun q mq => by simp only [K, saltHeld, saltedAt, h.key s (.anchor q) (.inr (na mq)), and_self, implies_true]) fun n => by
        simp only [saltHeld, h.key s .sealed (.inr (ns (by rw [sealOpen, if_pos n]; exact Finset.mem_singleton_self _)))]
    obtain ⟨g, perm⟩ := held_replay ω s (hashAt hashes s) lk pl.finds pl.kept
    obtain ⟨g', perm'⟩ := held_replay ω' s (hashAt hashes s) lk' pl'.finds pl'.kept
    rw [pf, (h.play s _).1, (h.play s _).2] at g'
    refine ⟨gives_same g g' (h.other _ nofun nofun nofun) sl up roots, fun e => ?_⟩
    have := congrArg (e ∈ ·) log
    simp only [List.mem_filter, decide_eq_true_eq, eq_iff_iff] at this
    rw [perm.mem_iff, perm'.mem_iff]
    exact (and_congr_right fun m => by rw [relClass, class_whose here' (heldLog_whose m)]).trans (this.trans (and_congr_right fun m => by rw [relClass, class_whose here (heldLog_whose m)]))
  have get : ∀ s ≤ 1, ∀ ω σ, (relHelds P string keys cm ω σ)[s]? = ((relBase P string cm ω)[s]?).map fun h => saltHeld keys (saltsFor σ s) h.trim := fun s le ω σ => by simp only [relHelds_get, if_pos le]
  refine ⟨?_, fun e => ?_⟩
  · have cut : ∀ (a b a' b' : Release P.Name), ({ bare a' with trees := fun _ => [] } : Bare) = { bare a with trees := fun _ => [] } → ({ bare b' with trees := fun _ => [] } : Bare) = { bare b with trees := fun _ => [] } →
        noTrees (ranged P.model.copies (cutKept P (keptOf (a', b') string hashes))) = noTrees (ranged P.model.copies (cutKept P (keptOf (a, b) string hashes))) := fun a b a' b' x y =>
      congrArg₂ (fun x y => ranged P.model.copies (Kept.mk x y string hashes.1)) x y
    refine cut _ _ _ _ ?_ ?_
    · simp only [relOut, bothHeld, labRun_bind, labRun_pure, get 0 zero_le_one, h.base]
      cases a : (relBase P string cm ω)[0]? with
      | none => rfl
      | some H => exact (one 0 H ⟨_, P.model⟩ a rfl).1
    · simp only [relOut, bothHeld, labRun_bind, labRun_pure, get 1 le_rfl, h.base]
      cases g : P.safeguard with
      | none => rfl
      | some part =>
        cases a : (relBase P string cm ω)[1]? with
        | none => rfl
        | some H => exact (one 1 H ⟨_, part⟩ a (by simp [partAt, g])).1
  · simp only [relOut, both_log, List.mem_flatMap, ← exists_and_right, and_assoc]
    refine exists_congr fun s => and_congr_right fun m => ?_
    rw [get s (by simp at m; omega), get s (by simp at m; omega), h.base]
    cases hp : partAt P s with
    | none => simp
    | some p =>
      cases a : (relBase P string cm ω)[s]? with
      | none => simp
      | some H => exact (one s H p a hp).2 e

/-- What the proofs open of anchor and seal stands in the log, in the class now. -/
theorem rel_shows (fit : ∀ held ∈ relBase P string cm ω, Fit P O held ∧ Salted held.anchor ∧ Salted held.sealed) (covers : Covers keys P.model.copies O) (ok : relOk P string keys cm ω σ) (hashes) {t} (m : RowIn P t) (a : t.2 = .anchor ∨ t.2 = .seal) :
    ∀ y ∈ (tl fun l => ω (trAddr t l)).now (rowShape P t) (fun p => (toSalts σ (t, p), relContent P string cm ω t p)) (relNote P string cm ω t),
      (trAddr t y.1, y.2) ∈ (relOut P string keys cm ω σ hashes).2 ∧ relClass P string keys cm ω σ (trAddr t y.1) = .now := fun y hy => by
  obtain ⟨s, t⟩ := t
  obtain ⟨h, p, b, hp, like⟩ := base_at (string := string) (cm := cm) ω m.1
  obtain ⟨here, like', -, moves, mem⟩ := rel_at (fun h m => (fit h m).1) ok hashes b hp like
  obtain ⟨-, -, small, -, ky⟩ := rel_form fit covers m
  obtain ⟨hy, sh⟩ := List.mem_filter.1 hy
  replace sh := of_decide_eq_true sh
  rw [note_at b hp] at sh
  have a1 : (saltHeld keys (saltsFor σ s) h.trim).anchor.1 = p.2.anchor.1 := congrArg (·.1) like'.anchor
  have a2 : (saltHeld keys (saltsFor σ s) h.trim).anchor.2.1 = p.2.anchor.2 := congrArg (·.2.1) like'.anchor
  have s1 : (saltHeld keys (saltsFor σ s) h.trim).sealed.1 = p.2.sealName := congrArg (·.1) like'.sealed
  replace moves : ((saltHeld keys (saltsFor σ s) h.trim).play _).moves = _ := moves
  rcases a with e | e <;> cases e
  · rw [(shape_at hp).1] at hy sh small ky
    refine ⟨mem _ (tree_in (s := s) (part := p.2) (y := (p.2.anchor.2, _)) .anchor rfl y ?_), ?_⟩
    · rwa [log_salts _ _ (leaf' := fun q => (toSalts σ ((s, .anchor), q), relContent P string cm ω (s, .anchor) q)) fun q lt => ?_]
      obtain ⟨key, mk, ek⟩ := ky q lt
      obtain rfl : key = .anchor q := by cases key <;> cases ek; rfl
      have shp : h.anchor.2.1 = p.2.anchor.2 := congrArg (·.2.1) like.anchor
      simp only [relContent, b, Option.elim_some, toSalts, trKey, Option.map_some, Option.getD_some, trLeaves, saltHeld, saltedAt, Held.trim, shp, lt, mk, if_true, true_and, and_true]
      exact ⟨by split_ifs <;> rfl, fun w => by rw [if_pos (by exact w)]⟩
    · simp only [relClass, trAddr, startClass, here, Option.elim_some, seen_ad, a1, a2, moves]
      exact if_pos sh
  · rw [(shape_at hp).2.1] at hy sh ky
    refine ⟨mem _ (tree_in (s := s) (part := p.2) (y := (p.2.sealShape, _)) .seal rfl y ?_), ?_⟩
    · rwa [log_salts _ _ (leaf' := fun q => (toSalts σ ((s, .seal), q), relContent P string cm ω (s, .seal) q)) fun q lt => ?_]
      obtain rfl : q = 0 := Nat.lt_one_iff.1 lt
      simp only [relContent, b, Option.elim_some, toSalts, trKey, if_true, Option.map_some, Option.getD_some, trLeaves, saltHeld, covers.sealed, Held.trim, implies_true, and_self]
    · simp only [relClass, trAddr, startClass, here, Option.elim_some, a1, s1, moves]
      refine if_pos (by_contra fun n => ?_)
      simp only [trPub, infoOf, sealOpen, if_neg n, Option.map_some, Option.getD_some] at sh
      cases q : y.1 <;> simp [q, Loc.Shown] at sh

/-- The copies' trees stand in the log. -/
theorem rel_copy (fit : ∀ held ∈ relBase P string cm ω, Fit P O held) (covers : Covers keys P.model.copies O) (ok : relOk P string keys cm ω σ) (hashes) {s c} (m : RowIn P (s, .copy c)) :
    ∀ y ∈ (tl fun l => ω (trAddr (s, .copy c) l)).log (rowShape P (s, .copy c)) (fun p => (toSalts σ ((s, .copy c), p), relContent P string cm ω (s, .copy c) p)),
      (trAddr (s, .copy c) y.1, y.2) ∈ (relOut P string keys cm ω σ hashes).2 := fun y hy => by
  obtain ⟨h, p, a, hp, like⟩ := base_at (string := string) (cm := cm) ω m.1
  have f := fit h (List.mem_of_getElem? a)
  obtain ⟨one, le⟩ : 1 ≤ c ∧ c ≤ P.model.copies := by rcases m.2 with e | e | ⟨c, one, le, e⟩ <;> cases e; exact ⟨one, le⟩
  have n : p.2.copies = P.model.copies := like.copies.symm.trans f.copies
  refine (rel_at fit ok hashes a hp like).2.2.2.2 _ ((copy_mem ω s _ rfl).2 ⟨rfl, one, n ▸ le, ?_⟩)
  rw [TL.log_inside _ _ (copy_salted _ like (n ▸ covers) one (n ▸ le) (f.salted c one (f.copies ▸ le)))]
  rw [(shape_at hp).2.2] at hy
  simp only [relContent, a, Option.elim_some, trLeaves, toSalts, trKey, Option.map_some, Option.getD_some] at hy
  exact List.mem_map_of_mem (f := fun e : Entry Loc => (At.copy s c (e.1.ad 0), e.2)) hy

end FlashProve.Compiler.Twin2
