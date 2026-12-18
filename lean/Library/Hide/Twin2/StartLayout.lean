-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartLayout.lean: the start of the maker with fresh salts, laid out for NewFile: its draws as Twin.drawn, its trees as a grove and a wood, its log's inputs as others,
questions at states, fixed inputs and joints.
-/
import Hide.Twin2.HitsStart
import Hide.Twin2.StartOthers
import Hide.Twin2.NewOne
import Hide.Twin2.RenderStatesUp

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

/-! ## 1. The salts, by tree and place -/

section salts
variable {K K' X : Type} [Inhabited X] (q : PMF X)

theorem draws_image {g₀ g₁ : K → K'} (i₀ : Function.Injective g₀) (i₁ : Function.Injective g₁) (apart : ∀ a b, g₀ a ≠ g₁ b) (b : List K) : ∀ a : List K,
    (draws q (a.map g₀ ++ b.map g₁)).map (fun u => (u ∘ g₀, u ∘ g₁)) = (draws q a).bind fun x => (draws q b).map (x, ·) := by
  have up : ∀ {g g' : K → K'} (_ : Function.Injective g) (_ : ∀ a b, g' a ≠ g b) (u : K' → X) (κ : K) (x : X),
      Function.update u (g κ) x ∘ g = Function.update (u ∘ g) κ x ∧ Function.update u (g κ) x ∘ g' = u ∘ g' := fun {g g'} inj off u κ x =>
    ⟨funext fun k => by
      by_cases e : k = κ
      · subst e; simp
      · simp [Function.update_of_ne e, Function.update_of_ne (inj.ne e)], funext fun k => Function.update_of_ne (off k κ) ..⟩
  have step : ∀ (l : List K') (κ' : K') (f : X → (K → X) × (K → X) → (K → X) × (K → X)),
      (∀ u x, ((Function.update u κ' x) ∘ g₀, (Function.update u κ' x) ∘ g₁) = f x (u ∘ g₀, u ∘ g₁)) →
      (draws q (κ' :: l)).map (fun u => (u ∘ g₀, u ∘ g₁)) = ((draws q l).map fun u => (u ∘ g₀, u ∘ g₁)).bind fun z => q.map (f · z) := fun l κ' f h => by
    simp only [draws, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def] at h ⊢
    simp only [h]
  intro a
  induction a with
  | nil =>
    simp only [List.map_nil, List.nil_append, draws, PMF.pure_bind]
    induction b with
    | nil => exact (PMF.pure_map _ _).trans (PMF.pure_map _ _).symm
    | cons κ b ih =>
      rw [List.map_cons, step _ _ (fun x z => (z.1, Function.update z.2 κ x)) fun u x => Prod.ext (up i₁ apart u κ x).2 (up i₁ apart u κ x).1, ih]
      simp only [draws, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
  | cons κ a ih =>
    rw [List.map_cons, List.cons_append, step _ _ (fun x z => (Function.update z.1 κ x, z.2)) fun u x =>
      Prod.ext (up i₀ (fun a b => (apart b a).symm) u κ x).1 (up i₀ (fun a b => (apart b a).symm) u κ x).2, ih]
    simp only [draws, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun σ => ?_)
    simp only [PMF.map, Function.comp_def]
    exact PMF.bind_comm ..

end salts

theorem keyTr_inj : Function.Injective keyTr := fun a b e => Option.some.inj ((trKey_keyTr a).symm.trans ((congrArg (fun x : Tr × ℕ => trKey x.1 x.2) e).trans (trKey_keyTr b)))

/-- The keys of both commitments, by tree and place. -/
def startKeys (keys : List HeldKey) : List ((ℕ × Tr) × ℕ) := keys.map (fun k => ((0, (keyTr k).1), (keyTr k).2)) ++ keys.map fun k => ((1, (keyTr k).1), (keyTr k).2)

theorem saltsLaw_eq (keys : List HeldKey) : saltsLaw keys = (draws (lawOf (drawBytes 32)) (startKeys keys)).map ofSalts :=
  (draws_image _ (g₀ := fun k => ((0, (keyTr k).1), (keyTr k).2)) (g₁ := fun k => ((1, (keyTr k).1), (keyTr k).2))
    (fun a b e => keyTr_inj (Prod.ext (congrArg (·.1.2) e) (congrArg (·.2) e))) (fun a b e => keyTr_inj (Prod.ext (congrArg (·.1.2) e) (congrArg (·.2) e)))
    (fun a b e => absurd (congrArg (·.1.1) e) (by simp)) keys keys).symm

/-! ## 2. Tools -/

section tools
variable {A : Type} (ω : A → Digest)

/-- The inputs of one tree's log: fixed ones over leaves that agree inside, and joints. -/
theorem tree_inputs (i : Ad → A) (k : ℕ) (shape : TreeShape) {L L' : Leaves} (same : ∀ q < shape.leaves, (L q).2 = (L' q).2 ∧ (shape.rule.saltLength ≠ 0 → (L q).1 = (L' q).1)) :
    ((lift i k ((TL.of ω i k).log shape L)).map (·.2.1)).Perm
      ((fixed shape L').map (·.2) ++ (joints shape).map fun x => jointIn ω ((shape, fun l : Loc => i (l.ad k)), x)) := by
  rw [log_salts _ _ same]
  refine (((tree_split shape (TL.of ω i k) L').map fun e => e.2.1).trans (.of_eq ?_)) |> fun h => (List.Perm.of_eq (by simp only [lift, List.map_map]; rfl)).trans h
  simp only [List.map_append, List.map_map]
  rfl

/-- Questions at states of several transcripts meet only if two states do. -/
theorem asks_meet {l : List (A × StateAsk)} (once : l.Pairwise fun x y => x ≠ y ∧ ¬ (x.1 = y.1 ∧ x.2.IsNext ∧ y.2.IsNext)) (fits : ∀ x ∈ l, x.2.Fits)
    (dup : ¬ (l.map fun x => HashCore.Hide.Twin2.bits (x.2.input (digestBytes (ω x.1)))).Nodup) : ∃ x ∈ l, ∃ y ∈ l, x.1 ≠ y.1 ∧ ω x.1 = ω y.1 := by
  obtain ⟨x, a, y, b, r, e⟩ := pair_of_dup once dup
  obtain ⟨s, q⟩ := StateAsk.input_inj (length_littleEndian _ _) (length_littleEndian _ _) (fits x a) (fits y b) (bits_inj e)
  refine ⟨x, a, y, b, fun k => ?_, digest_inj s⟩
  rcases q with q | q
  exacts [r.1 (Prod.ext k q), r.2 ⟨k, q⟩]

end tools

section upper
variable {Name Secret : Type} (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret)

def upperLeaves : Leaves := fun p => ([], tagged 21 (copyRootAt ω secret part (p + 1)))

theorem upper_run : upperAt ω secret part = ((tl fun l => ω (upperLoc secret l)).levels (upperShape part),
    ((tl fun l => ω (upperLoc secret l)).log (upperShape part) (upperLeaves ω secret part)).map fun e => (upperLoc secret e.1, e.2)) := by
  generalize hr : ((List.range part.copies).map fun j => copyRootAt ω secret part (j + 1)) = roots
  have len : roots.length = part.copies := by rw [← hr]; simp
  have nf : ¬ (upperShape part).InFours := fun h => by simp [upperShape, TreeShape.InFours] at h
  have w : lowWidth (upperShape part) = part.copies := by rw [lowWidth, if_neg nf]; rfl
  have lv : (roots.zipIdx.map fun x => digestBytes (ω (.root secret (x.2 + 1)))) =
      levelAt ((tl fun l => ω (upperLoc secret l)).low (upperShape part)) (TL.of ω (At.roots secret) 0).node part.copies 0 := by
    rw [levelAt, show (fun x : Bytes × ℕ => digestBytes (ω (.root secret (x.2 + 1)))) = (fun j => digestBytes (ω (.root secret (j + 1)))) ∘ (·.2) from rfl, ← List.map_map, List.zipIdx_map_snd,
      ← List.range_eq_range', len]
    exact List.map_congr_left fun j _ => by simp only [valAt, TL.low, if_neg nf]; rfl
  have L := labRun_levels ω (At.roots secret) 0 ((tl fun l => ω (upperLoc secret l)).low (upperShape part)) part.copies (Nat.clog 2 part.copies) 0
  simp only [upperAt, hr, upperA, labRun_bind, labRun_mapM, labRun_ask, lv]
  rw [show (levelAt _ (TL.of ω (At.roots secret) 0).node part.copies 0).length = part.copies by simp [levelAt, width], L]
  refine Prod.ext ?_ ?_
  · simp only [TL.levels, w, List.range_eq_range']; rfl
  · simp only [TL.log, if_neg nf, w, List.append_nil, List.map_append, List.map_flatMap, List.range_eq_range']
    congr 1
    · rw [show List.range' 0 (upperShape part).leaves = roots.zipIdx.map (·.2) by rw [List.zipIdx_map_snd, len]; rfl, List.flatMap_map]
      refine List.flatMap_congr fun x m => ?_
      have := List.mem_zipIdx_iff_getElem?.1 m
      rw [← hr, List.getElem?_map] at this
      obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 this
      obtain rfl : x.2 = j := by obtain ⟨_, q⟩ := List.getElem?_eq_some_iff.1 hj; simpa using q
      simp [TL.leafEntries, upperShape, upperLeaves, upperLoc, tl, ← e]
    · refine List.flatMap_congr fun k _ => ?_
      simp only [lift, nodesAt, List.map_map]
      rfl

theorem upper_inputs : ((upperAt ω secret part).2.map (·.2.1)).Perm (((List.range part.copies).map fun j => HashCore.Hide.Twin2.bits (tagged 21 (copyRootAt ω secret part (j + 1)))) ++
    (joints (upperShape part)).map fun x => jointIn ω ((upperShape part, upperLoc secret), x)) := by
  rw [upper_run, List.map_map]
  refine ((tree_split (upperShape part) (tl fun l => ω (upperLoc secret l)) (upperLeaves ω secret part)).map _).trans (.of_eq ?_)
  simp only [List.map_append, List.map_map]
  congr 1
  simp [fixed, fixedAt, upperShape, upperLeaves, List.map_flatMap, ← List.map_eq_flatMap, Function.comp_def]

end upper

/-! ## 3. One commitment -/

section one
variable {Name Secret : Type} [DecidableEq Name] (ω : At → Digest) (s : ℕ) (part : Committed Name Secret) (hashes : Bytes) (u : (ℕ × Tr) × ℕ → Bytes) (h : Held Name) (O : ℕ)

/-- The leaves of a tree with the drawn salts. -/
def drawnLeaves (τ : Tosses) (t : Tr) : Leaves := fun q => (u ((s, t), q), (trLeaves h τ t q).2)

def fixedOne (τ : Tosses) (shape : TreeShape) (t : Tr) : List BitString := (fixed shape (drawnLeaves s u h τ t)).map (·.2)
def jointsOne (shape : TreeShape) (addr : Loc → At) : List BitString := (joints shape).map fun x => jointIn ω ((shape, addr), x)

/-- The questions at states: the point's cell, and all of the proof behind its first state. -/
def askedOne (H : Held Name) : List BitString :=
  (labRun ω (pointA s part (rootAt ω s part))).2.tail.map (·.2.1) ++ (heldProof ω s part hashes H).2.tail.map (·.2.1)

variable {part h O} {keys : List HeldKey}

theorem salts_of (hs : s = 0 ∨ s = 1) (k : HeldKey) : saltsFor (ofSalts u) s k = u ((s, (keyTr k).1), (keyTr k).2) := by rcases hs with rfl | rfl <;> rfl

theorem held_inputs (hs : s = 0 ∨ s = 1) (like : Like part h) (ready : Ready h O) (salted : ∀ c, 1 ≤ c → c ≤ part.copies → Salted (h.copy c)) (covers : Covers keys part.copies O)
    (played : Played ω s (saltHeld keys (saltsFor (ofSalts u) s) h.trim)) :
    let τ := tossesAt ω (At.proof s false)
    let H := saltHeld keys (saltsFor (ofSalts u) s) h.trim
    ((labRun ω (heldA s part hashes H)).2.map (·.2.1)).Perm
      (othersAt ω s part hashes (h.attempts false).1 ++ askedOne ω s part hashes H ++
        (fixedOne s u h τ part.anchor.2 .anchor ++ ((List.range part.copies).flatMap fun j => fixedOne s u h τ part.copy.2 (.copy (j + 1))) ++ fixedOne s u h τ part.sealShape .seal ++
          (h.play τ).sent.zipIdx.flatMap fun o => fixedOne s u h τ o.1.2.1 (.proof o.2)) ++
        (jointsOne ω part.anchor.2 (trAddr (s, .anchor)) ++ ((List.range part.copies).flatMap fun j => jointsOne ω part.copy.2 (trAddr (s, .copy (j + 1)))) ++
          jointsOne ω (upperShape part) (upperLoc s) ++ jointsOne ω part.sealShape (trAddr (s, .seal)) ++
          (h.play τ).sent.zipIdx.flatMap fun o => jointsOne ω o.1.2.1 (trAddr (s, .proof o.2)))) := by
  intro τ H
  have like' : Like part H := Like.salt _ like.trim
  have play : heldPlay ω s H = { h.play τ with sent := sentAll (proofKeys keys) (fun κ => saltsFor (ofSalts u) s (.proof κ.1 κ.2)) (h.play τ).sent } := by
    rw [heldPlay, play_saltHeld, play_trim ready.regular]
  have shapeA : h.anchor.2.1 = part.anchor.2 := congrArg (·.2.1) like.anchor
  have A := tree_inputs ω (At.anchor s) 0 part.anchor.2 (L := H.anchor.2.2) (L' := drawnLeaves s u h τ .anchor) fun q lt => by
    have lt' : q < h.anchor.2.1.leaves := shapeA ▸ lt
    simp only [H, saltHeld, saltedAt, Held.trim, drawnLeaves, trLeaves, covers.anchor q (lt'.trans_le ready.anchor), true_and, salts_of s u hs, keyTr, shapeA, lt, if_true, and_true]
    exact ⟨by split_ifs <;> rfl, fun z => by rw [if_pos z]⟩
  have C := fun j (m : j ∈ List.range part.copies) => tree_inputs ω (At.copy s (j + 1)) 0 part.copy.2 (L := (H.copy (j + 1)).2.2) (L' := drawnLeaves s u h τ (.copy (j + 1))) fun q lt => by
    rw [copy_salted _ like covers (Nat.le_add_left ..) (List.mem_range.1 m) (salted _ (Nat.le_add_left ..) (List.mem_range.1 m)) q lt, salts_of s u hs]
    exact ⟨rfl, fun _ => rfl⟩
  have S := tree_inputs ω (At.seal s) 0 part.sealShape (L := H.sealed.2.2) (L' := drawnLeaves s u h τ .seal) fun q lt => by
    obtain rfl : q = 0 := by simpa [Committed.sealShape] using lt
    simp only [H, saltHeld, if_pos covers.sealed, salts_of s u hs]
    exact ⟨rfl, fun _ => rfl⟩
  have P : ((treeLogs ω (At.proof s false) (heldPlay ω s H).sent 0).map (·.2.1)).Perm
      (((h.play τ).sent.zipIdx.flatMap fun o => fixedOne s u h τ o.1.2.1 (.proof o.2)) ++ (h.play τ).sent.zipIdx.flatMap fun o => jointsOne ω o.1.2.1 (trAddr (s, .proof o.2))) := by
    have len : ∀ l : List (ℕ × ℕ), (sentAll l (fun κ => saltsFor (ofSalts u) s (.proof κ.1 κ.2)) (h.play τ).sent).length = (h.play τ).sent.length := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => exact (List.length_modify ..).trans ih
    rw [play, treeLogs_eq, List.map_flatMap,
      ← range_flat (fun o k => (lift (At.proof s false) k ((TL.of ω (At.proof s false) k).log o.2.1 o.2.2)).map (·.2.1)) _ (h.play τ).sent.length 0 (len _).le,
      ← range_flat (fun o k => fixedOne s u h τ o.2.1 (.proof k)) _ (h.play τ).sent.length 0 le_rfl, ← range_flat (fun o k => jointsOne ω o.2.1 (trAddr (s, .proof k))) _ (h.play τ).sent.length 0 le_rfl]
    refine List.Perm.trans (List.Perm.flatMap_left _ fun k hk => ?_) (flatMap_append_perm' _ _ _)
    simp only [sentAll_get, Nat.zero_add]
    cases ho : (h.play τ).sent[k]? with
    | none => simp
    | some o =>
      have ca := regular_sent τ _ _ _ _ [] [] ready.regular nofun o (List.mem_of_getElem? ho)
      simp only [Option.map_some, Option.elim_some, saltsAt]
      refine tree_inputs ω (At.proof s false) k o.2.1 fun q lt => ?_
      simp only [drawnLeaves, trLeaves, ho, Option.map_some, Option.getD_some]
      refine ⟨by split_ifs <;> rfl, fun z => ?_⟩
      rw [if_pos ⟨List.mem_filterMap.2 ⟨_, covers.proof k ((List.mem_range.1 hk).trans_le (ready.few τ)) q (lt.trans_le ca.2.1), rfl⟩, z, lt⟩, salts_of s u hs]
      rfl
  have Cs := (List.Perm.flatMap_left _ C).trans (flatMap_append_perm' _ _ _)
  have first : ∃ rest, (heldProof ω s part hashes H).2 = (At.proof s false (.state 0),
      firstIn part.label (part.configuration ++ hashes ++ (h.attempts false).1 ++ HashCore.Hide.Twin2.sealAt ω s part ++ top (upperAt ω s part).1), ω (At.proof s false (.state 0))) :: rest :=
    ⟨_, by rw [heldProof, proofAt, attemptA, labRun_bind]; rfl⟩
  obtain ⟨rest, first⟩ := first
  refine (((held_replay ω s hashes like' played.finds played.kept).2).map _).trans ?_
  simp only [heldLog, List.map_append, List.map_flatMap]
  refine ((((((A.append Cs).append (upper_inputs ω s part)).append (.refl _)).append S).append (.refl _)).append ((List.Perm.refl _).append P)).trans ?_
  simp only [askedOne, othersAt, first, List.tail_cons, List.map_cons, fixedOne, jointsOne]
  rw [show (labRun ω (pointA s part (rootAt ω s part))).2 = [(At.sample s (.state 0), firstIn part.sampleLabel (rootAt ω s part ++ part.sampleFrame), ω (At.sample s (.state 0))),
    (At.sample s (.cell 0 0), HashCore.Hide.Twin2.bits (tagged 3 (digestBytes (ω (At.sample s (.state 0))) ++ littleEndian 8 0)), ω (At.sample s (.cell 0 0)))] from rfl]
  simp only [List.map_cons, List.map_nil, List.tail_cons]
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil]
  ac_rfl

end one

/-! ## 4. The questions at states of one commitment -/

section asked
variable {Name Secret : Type} [DecidableEq Name] (ω : At → Digest) (s : ℕ) (part : Committed Name Secret) (hashes : Bytes) (H : Held Name)

def askIn (x : At × StateAsk) : BitString := HashCore.Hide.Twin2.bits (x.2.input (digestBytes (ω x.1)))

theorem asked_one (regular : RegularMoves (heldPlay ω s H).moves 0) : ∃ l : List (At × StateAsk), askedOne ω s part hashes H = l.map (askIn ω) ∧
    l.Pairwise (fun x y => x ≠ y ∧ ¬ (x.1 = y.1 ∧ x.2.IsNext ∧ y.2.IsNext)) ∧ ∀ x ∈ l, x.2.Fits ∧
      (x.1 = .sample s (.state 0) ∨ ∃ k ≤ states (heldPlay ω s H).moves false, x.1 = .proof s false (.state k) ∧ x.1 ∈ (heldProof ω s part hashes H).2.map (·.1)) := by
  obtain ⟨l, e, once, each⟩ := attempt_asked' ω (At.proof s false) (showsAt ω (At.proof s false) (saltsOf (heldPlay ω s H).sent)) part.label
    (part.configuration ++ hashes ++ (H.attempts false).1 ++ HashCore.Hide.Twin2.sealAt ω s part ++ top (upperAt ω s part).1)
    (seenAt ω s part (fun place => (H.anchor.2.2 place).1) fun place => (H.sealed.2.2 place).1) regular
  have e : (heldProof ω s part hashes H).2 = _ := e
  have adr : (l.map (·.1)).Nodup := by
    obtain ⟨L, eL, nd, -⟩ := attempt_addresses (Name := Name) ω (At.proof s false) _ _ _ _ _ _ le_rfl
    have eL : (heldProof ω s part hashes H).2.map (·.1) = _ := eL
    have inj : Function.Injective (At.proof s false) := fun _ _ q => by injection q
    have := nd.map inj
    rw [← eL, e, List.map_cons, List.map_map] at this
    exact List.Nodup.of_map (At.proof s false) (by simpa [Function.comp_def, AtState.entry] using (List.nodup_cons.1 this).2)
  refine ⟨(.sample s (.state 0), .cell (.coin 0)) :: l.map fun x => (.proof s false (.state x.2.1), x.2.2), ?_, List.pairwise_cons.2 ⟨fun y m => ?_, List.pairwise_map.2 ?_⟩,
    List.forall_mem_cons.2 ⟨⟨⟨le_rfl, by norm_num⟩, .inl rfl⟩, fun y m => ?_⟩⟩
  · rw [askedOne, e, List.tail_cons, List.map_cons, List.map_map, List.map_map]; rfl
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
    refine ⟨fun q => ?_, fun q => ?_⟩
    · cases congrArg Prod.fst q
    · cases q.1
  · refine (List.Pairwise.and_mem.1 ((List.pairwise_map.1 once).and (List.pairwise_map.1 adr))).imp fun {x y} r => ?_
    obtain ⟨mx, my, r⟩ := r
    have key : ∀ {a b : ℕ}, At.proof s false (.state a) = At.proof s false (.state b) → a = b := fun q => by injection q with _ _ q; injection q
    refine ⟨fun q => r.1 (Prod.ext (key (congrArg Prod.fst q)) (congrArg (fun z : At × StateAsk => z.2) q)), fun q => r.2 ?_⟩
    rw [(each x mx).2.1 q.2.1, (each y my).2.1 q.2.2, key q.1]
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
    refine ⟨(each x mx).1, .inr ⟨_, (each x mx).2.2.1, rfl, ?_⟩⟩
    rw [e, List.map_cons, List.map_map]
    rcases (each x mx).2.2.2 with z | z
    · rw [z]; exact List.mem_cons_self
    · obtain ⟨y, my, q⟩ := List.mem_map.1 z
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, my, congrArg (At.proof s false) q⟩)

end asked

end FlashProve.Compiler.Twin2
