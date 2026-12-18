-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkLaid.lean: the entries that a link writes itself (copies, their roots, the tree over them, the proofs), laid out for file_new and file_apart. The labels of
anchor, seal, point and commitment are the kept ones; all else is as at the start (StartLaid).
About definitions, not programs.
-/
import Hide.Twin2.StartLaid
import Hide.Twin2.LinkHits

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
variable {Weights Safeguard Verdict V : Type}

/-! ## 1. One commitment -/

section one
variable {Name Secret : Type} [DecidableEq Name] (ω : At → Digest) (s : ℕ) (part : Committed Name Secret) (hashes : Bytes) (u : (ℕ × Tr) × ℕ → Bytes) (h : Held Name) (O : ℕ)

/-- The roots of the copies and the proof's first state. -/
def ownOthers (options : Bytes) : List BitString := ((List.range part.copies).map fun j => HashCore.Hide.Twin2.bits (tagged 21 (copyRootAt ω s part (j + 1)))) ++
  [firstIn part.label (part.configuration ++ hashes ++ options ++ HashCore.Hide.Twin2.sealAt ω s part ++ top (upperAt ω s part).1)]

def ownAsked (H : Held Name) : List BitString := (heldProof ω s part hashes H).2.tail.map (·.2.1)

omit [DecidableEq Name] in
theorem lift_own {i : Ad → At} {k : ℕ} {l : List (Entry Loc)} {P : At → Prop} (all : ∀ a, P (i a)) : ∀ e ∈ lift i k l, P e.1 := fun e m => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact all _

variable {part h O} {keys : List HeldKey}

theorem own_inputs (hs : s = 0 ∨ s = 1) (like : Like part h) (ready : Ready h O) (salted : ∀ c, 1 ≤ c → c ≤ part.copies → Salted (h.copy c)) (covers : Covers keys part.copies O)
    (played : Played ω s (saltHeld keys (saltsFor (ofSalts u) s) h.trim)) :
    let τ := tossesAt ω (At.proof s false)
    let H := saltHeld keys (saltsFor (ofSalts u) s) h.trim
    (((labRun ω (heldA s part hashes H)).2.filter fun e => linkOwn e.1).map (·.2.1)).Perm
      (ownOthers ω s part hashes (h.attempts false).1 ++ ownAsked ω s part hashes H ++
        (((List.range part.copies).flatMap fun j => fixedOne s u h τ part.copy.2 (.copy (j + 1))) ++ (h.play τ).sent.zipIdx.flatMap fun o => fixedOne s u h τ o.1.2.1 (.proof o.2)) ++
        (((List.range part.copies).flatMap fun j => jointsOne ω part.copy.2 (trAddr (s, .copy (j + 1)))) ++ jointsOne ω (upperShape part) (upperLoc s) ++
          (h.play τ).sent.zipIdx.flatMap fun o => jointsOne ω o.1.2.1 (trAddr (s, .proof o.2)))) := by
  intro τ H
  have main := held_inputs ω s hashes u hs like ready salted covers played
  have like' : Like part H := Like.salt _ like.trim
  have perm := (held_replay ω s hashes like' played.finds played.kept).2
  have shapeA : h.anchor.2.1 = part.anchor.2 := congrArg (·.2.1) like.anchor
  have A := tree_inputs ω (At.anchor s) 0 part.anchor.2 (L := H.anchor.2.2) (L' := drawnLeaves s u h τ .anchor) fun q lt => by
    have lt' : q < h.anchor.2.1.leaves := shapeA ▸ lt
    simp only [H, saltHeld, saltedAt, Held.trim, drawnLeaves, trLeaves, covers.anchor q (lt'.trans_le ready.anchor), true_and, salts_of s u hs, keyTr, shapeA, lt, if_true, and_true]
    exact ⟨by split_ifs <;> rfl, fun z => by rw [if_pos z]⟩
  have S := tree_inputs ω (At.seal s) 0 part.sealShape (L := H.sealed.2.2) (L' := drawnLeaves s u h τ .seal) fun q lt => by
    obtain rfl : q = 0 := by simpa [Committed.sealShape] using lt
    simp only [H, saltHeld, if_pos covers.sealed, salts_of s u hs]
    exact ⟨rfl, fun _ => rfl⟩
  have yes : ∀ {l : List (Entry At)}, (∀ e ∈ l, linkOwn e.1) → (l.filter fun e => linkOwn e.1) = l := fun all => List.filter_eq_self.2 fun e m => decide_eq_true (all e m)
  have no : ∀ {l : List (Entry At)}, (∀ e ∈ l, ¬ linkOwn e.1) → (l.filter fun e => linkOwn e.1) = [] := fun all => List.filter_eq_nil_iff.2 fun e m => by simpa using all e m
  have point : (labRun ω (pointA s part (rootAt ω s part))).2 = [(At.sample s (.state 0), firstIn part.sampleLabel (rootAt ω s part ++ part.sampleFrame), ω (At.sample s (.state 0))),
    (At.sample s (.cell 0 0), HashCore.Hide.Twin2.bits (tagged 3 (digestBytes (ω (At.sample s (.state 0))) ++ littleEndian 8 0)), ω (At.sample s (.cell 0 0)))] := rfl
  have own : ((heldLog ω s part hashes H).filter fun e => linkOwn e.1) =
      ((List.range part.copies).flatMap fun j => lift (At.copy s (j + 1)) 0 ((TL.of ω (At.copy s (j + 1)) 0).log part.copy.2 (H.copy (j + 1)).2.2)) ++ (upperAt ω s part).2 ++
        ((heldProof ω s part hashes H).2 ++ treeLogs ω (At.proof s false) (heldPlay ω s H).sent 0) := by
    simp only [heldLog, List.filter_append]
    rw [no (lift_own (P := fun a => ¬ linkOwn a) fun _ => id), no (lift_own (P := fun a => ¬ linkOwn a) fun _ => id), no (l := (labRun ω (pointA s part (rootAt ω s part))).2) (by rw [point]; simp [linkOwn]),
      no (l := [_]) (by simp [linkOwn]), yes fun e m => by obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m; exact lift_own (fun _ => trivial) e m,
      yes (l := (upperAt ω s part).2) fun e m => by
        rw [upper_run] at m
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
        obtain ⟨_ | _ | _ | _, _⟩ := y <;> trivial,
      yes (l := (heldProof ω s part hashes H).2) fun e m => by
        obtain ⟨L, eL, -⟩ := attempt_addresses (Name := Name) ω (At.proof s false) _ _ _ _ _ _ le_rfl
        have eL : (heldProof ω s part hashes H).2.map (·.1) = _ := eL
        obtain ⟨a, -, q⟩ := List.mem_map.1 (show e.1 ∈ L.map (At.proof s false) from eL ▸ List.mem_map_of_mem (f := fun e : Entry At => e.1) m)
        rw [← q]; trivial,
      yes (l := treeLogs ..) fun e m => by rw [treeLogs_eq] at m; obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m; exact lift_own (fun _ => trivial) e m]
    simp only [List.nil_append, List.append_nil]
  refine ((perm.filter _).map _).trans ?_
  rw [own]
  have whole := (perm.map (·.2.1)).symm.trans main
  simp only [heldLog, List.map_append, point, askedOne, othersAt, List.map_cons, List.map_nil, List.tail_cons] at whole
  rw [← Multiset.coe_eq_coe] at whole A S ⊢
  simp only [ownOthers, ownAsked, fixedOne, jointsOne, List.map_append, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil] at whole A S ⊢
  rw [A, S] at whole
  refine add_left_cancel (a := ((((fixed part.anchor.2 (drawnLeaves s u h τ .anchor)).map (·.2) : List BitString) : Multiset BitString) +
      (((joints part.anchor.2).map fun x => jointIn ω ((part.anchor.2, fun l : Loc => At.anchor s (l.ad 0)), x) : List BitString) : Multiset BitString)) +
    ((((fixed part.sealShape (drawnLeaves s u h τ .seal)).map (·.2) : List BitString) : Multiset BitString) +
      (((joints part.sealShape).map fun x => jointIn ω ((part.sealShape, fun l : Loc => At.seal s (l.ad 0)), x) : List BitString) : Multiset BitString)) +
    ({firstIn part.sampleLabel (rootAt ω s part ++ part.sampleFrame)} + {HashCore.Hide.Twin2.bits (tagged 3 (digestBytes (ω (At.sample s (.state 0))) ++ littleEndian 8 0))} +
      {HashCore.Hide.Twin2.bits (tagged 7 (part.frame ++ hashes ++ HashCore.Hide.Twin2.sealAt ω s part))})) ?_
  refine Eq.trans ?_ (whole.trans ?_)
  · simp only [add_zero]; ac_rfl
  · simp only [add_zero]; ac_rfl

theorem own_asked (H : Held Name) (regular : RegularMoves (heldPlay ω s H).moves 0) : ∃ l : List (At × StateAsk), ownAsked ω s part hashes H = l.map (askIn ω) ∧
    l.Pairwise (fun x y => x ≠ y ∧ ¬ (x.1 = y.1 ∧ x.2.IsNext ∧ y.2.IsNext)) ∧ ∀ x ∈ l, x.2.Fits ∧
      ∃ k ≤ states (heldPlay ω s H).moves false, x.1 = .proof s false (.state k) ∧ x.1 ∈ (heldProof ω s part hashes H).2.map (·.1) := by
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
  refine ⟨l.map fun x => (.proof s false (.state x.2.1), x.2.2), ?_, List.pairwise_map.2 ?_, fun y m => ?_⟩
  · rw [ownAsked, e, List.tail_cons, List.map_map, List.map_map]; rfl
  · refine (List.Pairwise.and_mem.1 ((List.pairwise_map.1 once).and (List.pairwise_map.1 adr))).imp fun {x y} r => ?_
    obtain ⟨mx, my, r⟩ := r
    have key : ∀ {a b : ℕ}, At.proof s false (.state a) = At.proof s false (.state b) → a = b := fun q => by injection q with _ _ q; injection q
    refine ⟨fun q => r.1 (Prod.ext (key (congrArg Prod.fst q)) (congrArg (fun z : At × StateAsk => z.2) q)), fun q => r.2 ?_⟩
    rw [(each x mx).2.1 q.2.1, (each y my).2.1 q.2.2, key q.1]
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
    refine ⟨(each x mx).1, _, (each x mx).2.2.1, rfl, ?_⟩
    rw [e, List.map_cons, List.map_map]
    rcases (each x mx).2.2.2 with z | z
    · rw [z]; exact List.mem_cons_self
    · obtain ⟨y, my, q⟩ := List.mem_map.1 z
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, my, congrArg (At.proof s false) q⟩)

end one

/-! ## 2. Both, at the joined labels -/

def ownTrees (copies O s : ℕ) : List (ℕ × Tr) := ((List.range copies).map fun j => (s, .copy (j + 1))) ++ (List.range O).map fun k => (s, .proof k)
def ownNames (copies O s : ℕ) : List Nm := ((List.range copies).map fun j => (s, some (.copy (j + 1)))) ++ (s, none) :: (List.range O).map fun k => (s, some (.proof k))
def linkTrees (copies O : ℕ) : List (ℕ × Tr) := ownTrees copies O 0 ++ ownTrees copies O 1
def linkNames (copies O : ℕ) : List Nm := ownNames copies O 0 ++ ownNames copies O 1

theorem linkTrees_sub (copies O : ℕ) : (linkTrees copies O).Sublist (startTrees copies O) := by
  have one : ∀ s, (ownTrees copies O s).Sublist (treesOf copies O s) := fun s => .cons _ ((List.Sublist.refl _).append (.cons _ (.refl _)))
  simpa only [startTrees, linkTrees, List.flatMap_cons, List.flatMap_nil, List.append_nil] using (one 0).append (one 1)

theorem linkNames_sub (copies O : ℕ) : (linkNames copies O).Sublist (startNames copies O) := by
  have one : ∀ s, (ownNames copies O s).Sublist (namesOf copies O s) := fun s => .cons _ ((List.Sublist.refl _).append (.cons₂ _ (.cons _ (.refl _))))
  simpa only [startNames, linkNames, List.flatMap_cons, List.flatMap_nil, List.append_nil] using (one 0).append (one 1)

theorem mem_ownTrees {copies O s : ℕ} {t : ℕ × Tr} (m : t ∈ ownTrees copies O s) : t.1 = s ∧ ∃ c, t.2 = .copy c ∨ t.2 = .proof c := by
  simp only [ownTrees, List.mem_append, List.mem_map] at m
  rcases m with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩
  exacts [⟨rfl, _, .inl rfl⟩, ⟨rfl, _, .inr rfl⟩]

theorem mem_ownNames {copies O s : ℕ} {t : Nm} (m : t ∈ ownNames copies O s) : t.1 = s ∧ ∀ l, linkOwn (addrO t l) := by
  simp only [ownNames, List.mem_append, List.mem_cons, List.mem_map] at m
  rcases m with ⟨_, -, rfl⟩ | rfl | ⟨_, -, rfl⟩
  exacts [⟨rfl, fun _ => trivial⟩, ⟨rfl, fun l => by cases l <;> trivial⟩, ⟨rfl, fun _ => trivial⟩]

variable (protocol : Protocol Weights Safeguard Verdict) (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (O N : ℕ) (keys : List HeldKey) (hashes : Bytes × Bytes)

def ownOthersS (z : Drawn V (ℕ × Tr) At) (s : ℕ) : List BitString :=
  (partAt protocol s).elim [] fun p => ownOthers z.2.2 s p.2 (hashAt hashes s) ((((helds z.1 (coinsOf (anchorShapes protocol) z.2.2))[s]?).map fun h => (h.attempts false).1).getD [])
def ownAskedS (z : Drawn V (ℕ × Tr) At) (s : ℕ) : List BitString :=
  (partAt protocol s).elim [] fun p => ((saltedAt' protocol helds keys z)[s]?).elim [] fun H => ownAsked z.2.2 s p.2 (hashAt hashes s) H

variable {protocol helds O N keys hashes} {n : ℕ} {S : Finset At} {z : Drawn V (ℕ × Tr) At}

theorem link_own_perm (fits : Fits' protocol helds O N keys hashes n S z) {s : ℕ} (hs : s = 0 ∨ s = 1) :
    (((logS protocol helds keys hashes z s).filter fun e => linkOwn e.1).map (·.2.1)).Perm (ownOthersS protocol helds hashes z s ++ ownAskedS protocol helds keys hashes z s ++
      ((ownTrees protocol.model.copies O s).flatMap fun t => ((startGrove protocol helds protocol.model.copies O N).fixedOf z t).map (·.2)) ++
      (ownNames protocol.model.copies O s).flatMap fun t =>
        (shapeO protocol (helds z.1 (coinsOf (anchorShapes protocol) z.2.2)) (coinsOf (anchorShapes protocol) z.2.2) t).elim [] fun sh => jointsOne z.2.2 sh (addrO t)) := by
  obtain ⟨v, u, ω⟩ := z
  have coins := coinsFrom_in protocol fits.pos ω
  cases hp : partAt protocol s with
  | none =>
    have a : ∀ t ∈ ownTrees protocol.model.copies O s, ((startGrove protocol helds protocol.model.copies O N).fixedOf (v, u, ω) t).map (·.2) = [] := fun t m => by
      simp only [Grove.fixedOf, startGrove, shapeAt, (mem_ownTrees m).1, hp, Option.bind_none, Option.elim_none, List.map_nil]
    have b : ∀ t ∈ ownNames protocol.model.copies O s, (shapeO protocol (helds v (coinsOf (anchorShapes protocol) ω)) (coinsOf (anchorShapes protocol) ω) t).elim [] (fun sh => jointsOne ω sh (addrO t)) = [] :=
      fun t m => by
        obtain ⟨s', _ | t⟩ := t <;> obtain rfl : s' = s := (mem_ownNames m).1 <;> simp only [shapeO, shapeAt, hp, Option.bind_none, Option.elim_none]
    simp only [logS, ownOthersS, ownAskedS, hp, Option.elim_none, List.nil_append, List.flatMap_congr a, List.flatMap_congr b]
    simp
  | some p =>
    obtain ⟨h, eh, like, ready, copies, salted, -⟩ := fits.full s p hp
    have get : (saltedAt' protocol helds keys (v, u, ω))[s]? = some (saltHeld keys (saltsFor (ofSalts u) s) h.trim) := by rw [saltedAt', salted_get _ _ _ _ hs]; simp only [eh, Option.map_some]
    have played := fits.played (_, s) (List.mem_zipIdx_iff_getElem?.2 get)
    have main := own_inputs ω s (hashAt hashes s) u hs like ready salted (copies ▸ fits.covers) played
    have F : ∀ t, ((startGrove protocol helds p.2.copies O N).fixedOf (v, u, ω) (s, t)).map (·.2) =
        (trShape p.2 h (tossesAt ω (At.proof s false)) t).elim [] fun sh => fixedOne s u h (tossesAt ω (At.proof s false)) sh t := fun t => by
      simp only [Grove.fixedOf, startGrove, shapeAt, coins, hp, eh, Option.bind_some, Option.elim_some]
      show List.map _ ((trShape p.2 h (tossesAt ω (At.proof s false)) t).elim _ _) = _
      cases trShape p.2 h (tossesAt ω (At.proof s false)) t <;> rfl
    have J : ∀ t, shapeO protocol (helds v (coinsOf (anchorShapes protocol) ω)) (coinsOf (anchorShapes protocol) ω) (s, t) =
        t.elim (some (upperShape p.2)) (trShape p.2 h (tossesAt ω (At.proof s false))) := fun t => by
      cases t <;> simp only [shapeO, shapeAt, hp, eh, Option.bind_some, Option.map_some, Option.elim_some, Option.elim_none]
      rfl
    have cp : ∀ {γ : Type} (G : TreeShape → ℕ → List γ), ((List.range p.2.copies).flatMap fun j => (trShape p.2 h (tossesAt ω (At.proof s false)) (.copy (j + 1))).elim [] (G · j)) =
        (List.range p.2.copies).flatMap fun j => G p.2.copy.2 j := fun G => List.flatMap_congr fun j m => by
      rw [trShape, if_pos ⟨Nat.le_add_left 1 j, List.mem_range.1 m⟩, Option.elim_some]
    have pr : ∀ {γ : Type} (G : TreeShape → ℕ → List γ), ((List.range O).flatMap fun k => (trShape p.2 h (tossesAt ω (At.proof s false)) (.proof k)).elim [] (G · k)) =
        (h.play (tossesAt ω (At.proof s false))).sent.zipIdx.flatMap fun o => G o.1.2.1 o.2 := fun G => by
      rw [← range_flat (fun o k => G o.2.1 k) _ O 0 (ready.few _)]
      simp only [trShape, elim_map, Nat.zero_add]
    rw [← copies]
    simp only [logS, ownOthersS, ownAskedS, hp, get, eh, Option.elim_some, Option.map_some, Option.getD_some, ownTrees, ownNames, List.flatMap_append, List.flatMap_cons, List.flatMap_map, F, J,
      Option.elim_none]
    rw [cp fun sh j => fixedOne s u h _ sh (.copy (j + 1)), pr fun sh k => fixedOne s u h _ sh (.proof k), cp fun sh j => jointsOne ω sh (addrO (s, some (.copy (j + 1)))),
      pr fun sh k => jointsOne ω sh (addrO (s, some (.proof k)))]
    simpa only [List.append_assoc, addrO] using main

/-- The states of the proofs, the two secrets in turn. -/
def linkState (k : ℕ) : At := .proof (k % 2) false (.state (k / 2))

theorem own_facts (fits : Fits' protocol helds O N keys hashes n S z) {s : ℕ} (hs : s = 0 ∨ s = 1) :
    ∃ l : List (At × StateAsk), ownAskedS protocol helds keys hashes z s = l.map (askIn z.2.2) ∧ l.Pairwise (fun x y => x ≠ y ∧ ¬ (x.1 = y.1 ∧ x.2.IsNext ∧ y.2.IsNext)) ∧
      ∀ x ∈ l, x.2.Fits ∧ ∃ k < 2 * (n + 1), linkState k = x.1 ∧ k % 2 = s ∧ x.1 ∈ S := by
  obtain ⟨v, u, ω⟩ := z
  have sub : ∀ e ∈ logS protocol helds keys hashes (v, u, ω) s, e.1 ∈ S := fun e m => fits.listed e (by
    rw [log_eq]; rcases hs with rfl | rfl
    exacts [List.mem_append_left _ m, List.mem_append_right _ m])
  cases hp : partAt protocol s with
  | none => exact ⟨[], by simp [ownAskedS, hp], .nil, nofun⟩
  | some p =>
    obtain ⟨h, eh, like, ready, copies, salted, few⟩ := fits.full s p hp
    have get : (saltedAt' protocol helds keys (v, u, ω))[s]? = some (saltHeld keys (saltsFor (ofSalts u) s) h.trim) := by rw [saltedAt', salted_get _ _ _ _ hs]; simp only [eh, Option.map_some]
    have played : Played ω s (saltHeld keys (saltsFor (ofSalts u) s) h.trim) := fits.played (_, s) (List.mem_zipIdx_iff_getElem?.2 get)
    generalize hH : saltHeld keys (saltsFor (ofSalts u) s) h.trim = H at get played
    have play : heldPlay ω s H = { h.play (tossesAt ω (At.proof s false)) with
        sent := sentAll (proofKeys keys) (fun κ => saltsFor (ofSalts u) s (.proof κ.1 κ.2)) (h.play (tossesAt ω (At.proof s false))).sent } := by
      rw [← hH, heldPlay, play_saltHeld, play_trim ready.regular]
    have perm := (held_replay ω s (hashAt hashes s) (hH ▸ Like.salt _ like.trim : Like p.2 H) played.finds played.kept).2
    obtain ⟨new, en, rm⟩ := regular_moves (tossesAt ω (At.proof s false)) [H.anchor, H.sealed] (H.attempts false).2 _ _ [] [] played.regular
    obtain ⟨l, e, pw, each⟩ := own_asked ω s (part := p.2) (hashAt hashes s) H (show RegularMoves (heldPlay ω s H).moves 0 from (List.nil_append new ▸ en : (heldPlay ω s H).moves = new) ▸ rm)
    refine ⟨l, by simp only [ownAskedS, hp, get, Option.elim_some]; exact e, pw, fun x m => ⟨(each x m).1, ?_⟩⟩
    obtain ⟨k, le, q, mem⟩ := (each x m).2
    have le' : k ≤ n := le.trans (by rw [play]; exact few _)
    refine ⟨2 * k + s, by omega, by rw [linkState, q, show (2 * k + s) % 2 = s by omega, show (2 * k + s) / 2 = k by omega], by omega, ?_⟩
    obtain ⟨e', me, q'⟩ := List.mem_map.1 mem
    rw [← q']
    refine sub e' ?_
    simp only [logS, hp, get, Option.elim_some]
    refine perm.symm.subset ?_
    simp only [heldLog, List.mem_append]
    exact .inr (.inl me)

/-! ## 3. Grove and layout over the link's own draws -/

variable (protocol helds O N keys hashes) (base : At → Digest) (σ₀ : Salts2)

def joinC (c : startCoins protocol → Digest) : startCoins protocol → Digest := fun a => if linkOwn a.1 then c a else base a.1

/-- The link's salts and labels, joined with the kept ones. -/
def joinZ (z : Drawn V (ℕ × Tr) At) : Drawn V (ℕ × Tr) At := (z.1, toSalts (joinS linkOwnS σ₀ (ofSalts z.2.1)), joinL linkOwn base z.2.2)

theorem coins_join (ω : At → Digest) : coinsIn (startCoins protocol) (joinL linkOwn base ω) = joinC protocol base (coinsIn _ ω) := rfl

def linkGrove : Grove V (ℕ × Tr) At where
  coins := startCoins protocol
  kept v c := (startGrove protocol helds protocol.model.copies O N).kept v (joinC protocol base c)
  shape v c := (startGrove protocol helds protocol.model.copies O N).shape v (joinC protocol base c)
  content v c := (startGrove protocol helds protocol.model.copies O N).content v (joinC protocol base c)

def linkLayout : Layout (linkGrove protocol helds O N base) where
  wood v c := (linkNames protocol.model.copies O).filterMap fun t =>
    (shapeO protocol (helds v (coinsFrom protocol (joinC protocol base c))) (coinsFrom protocol (joinC protocol base c)) t).map (·, addrO t)
  state _ _ := linkState
  others z := ownOthersS protocol helds hashes (joinZ base σ₀ z) 0 ++ ownOthersS protocol helds hashes (joinZ base σ₀ z) 1
  asked z := ownAskedS protocol helds keys hashes (joinZ base σ₀ z) 0 ++ ownAskedS protocol helds keys hashes (joinZ base σ₀ z) 1

variable {protocol helds O N keys hashes base σ₀}

theorem Wood.Ok.sub {A : Type} {W W' : Wood A} {S : Finset A} {C : Set A} {N : ℕ} (ok : W.Ok S C N) (sub : W'.Sublist W) : W'.Ok S C N :=
  ⟨fun t m => ok.inj t (sub.subset m), ok.apart.sublist sub, fun t m => ok.parts t (sub.subset m), fun t m => ok.inside t (sub.subset m), fun t m => ok.off t (sub.subset m),
    (sub.flatMap _).length_le.trans ok.few⟩

/-- **A link's own entries are laid out**, where the release at the joined draws is. -/
theorem link_laid (fits : Fits' protocol helds O N keys hashes n S (joinZ base σ₀ z)) {m : ℕ} {inputs : List BitString}
    (whole : (startLayout protocol helds protocol.model.copies O N keys hashes).At (startTrees protocol.model.copies O) S N m inputs (joinZ base σ₀ z)) :
    (linkLayout protocol helds O N keys hashes base σ₀).At (linkTrees protocol.model.copies O) S N (2 * (n + 1))
      (((labRun (joinL linkOwn base z.2.2) (bothHeld protocol (saltedAt' protocol helds keys (joinZ base σ₀ z)) hashes)).2.filter fun e => linkOwn e.1).map (·.2.1)) z := by
  have coins := coinsFrom_in protocol fits.pos (joinL linkOwn base z.2.2)
  have p0 := link_own_perm fits (.inl rfl : (0 : ℕ) = 0 ∨ (0 : ℕ) = 1)
  have p1 := link_own_perm fits (.inr rfl : (1 : ℕ) = 0 ∨ (1 : ℕ) = 1)
  obtain ⟨l0, e0, w0, f0⟩ := own_facts fits (.inl rfl : (0 : ℕ) = 0 ∨ (0 : ℕ) = 1)
  obtain ⟨l1, e1, w1, f1⟩ := own_facts fits (.inr rfl : (1 : ℕ) = 0 ∨ (1 : ℕ) = 1)
  have fx : ∀ s, s = 0 ∨ s = 1 → ∀ t ∈ ownTrees protocol.model.copies O s,
      ((linkGrove protocol helds O N base).fixedOf z t).map (·.2) = ((startGrove protocol helds protocol.model.copies O N).fixedOf (joinZ base σ₀ z) t).map (·.2) := fun s hs t m => by
    obtain ⟨s', t⟩ := t
    obtain ⟨rfl, c, q⟩ := mem_ownTrees m
    have salt : ∀ p, (joinZ base σ₀ z).2.1 ((s', t), p) = z.2.1 ((s', t), p) := fun p => by
      rcases hs with rfl | rfl <;> rcases q with rfl | rfl <;> simp [joinZ, toSalts, trKey, saltsFor, joinS, linkOwnS, ofSalts, keyTr]
    simp only [Grove.fixedOf, salt]
    rfl
  have fixed' : (linkGrove protocol helds O N base).fixedIn (linkTrees protocol.model.copies O) z =
      ((ownTrees protocol.model.copies O 0).flatMap fun t => ((startGrove protocol helds protocol.model.copies O N).fixedOf (joinZ base σ₀ z) t).map (·.2)) ++
        (ownTrees protocol.model.copies O 1).flatMap fun t => ((startGrove protocol helds protocol.model.copies O N).fixedOf (joinZ base σ₀ z) t).map (·.2) := by
    rw [Grove.fixedIn, linkTrees, List.flatMap_append, List.flatMap_congr (fx 0 (.inl rfl)), List.flatMap_congr (fx 1 (.inr rfl))]
  have jn : ∀ s, ∀ t ∈ ownNames protocol.model.copies O s, ∀ sh, jointsOne (joinL linkOwn base z.2.2) sh (addrO t) = jointsOne z.2.2 sh (addrO t) := fun s t m sh => by
    simp only [jointsOne, jointIn, joinL, if_pos ((mem_ownNames m).2 _)]
  have joints' : ((linkLayout protocol helds O N keys hashes base σ₀).wood z.1 (coinsIn _ z.2.2)).joints.map (jointIn z.2.2) =
      ((ownNames protocol.model.copies O 0).flatMap fun t => (shapeO protocol (helds z.1 (coinsOf (anchorShapes protocol) (joinL linkOwn base z.2.2))) (coinsOf (anchorShapes protocol) (joinL linkOwn base z.2.2)) t).elim []
        fun sh => jointsOne (joinL linkOwn base z.2.2) sh (addrO t)) ++
      (ownNames protocol.model.copies O 1).flatMap fun t => (shapeO protocol (helds z.1 (coinsOf (anchorShapes protocol) (joinL linkOwn base z.2.2))) (coinsOf (anchorShapes protocol) (joinL linkOwn base z.2.2)) t).elim []
        fun sh => jointsOne (joinL linkOwn base z.2.2) sh (addrO t) := by
    simp only [linkLayout, Wood.joints, filterMap_flat, List.map_flatMap, linkNames, List.flatMap_append, List.map_append]
    erw [← coins_join, coins]
    refine congrArg₂ _ (List.flatMap_congr fun t m => ?_) (List.flatMap_congr fun t m => ?_) <;> simp only [jn _ t m] <;>
      cases shapeO protocol (helds z.1 (coinsOf (anchorShapes protocol) (joinL linkOwn base z.2.2))) (coinsOf (anchorShapes protocol) (joinL linkOwn base z.2.2)) t <;> simp [jointsOne]
  have full := p0.append p1
  rw [← List.map_append, ← List.filter_append, ← log_eq] at full
  have all : ∀ x ∈ l0 ++ l1, x.2.Fits ∧ ∃ k < 2 * (n + 1), linkState k = x.1 ∧ x.1 ∈ S := fun x m =>
    (List.mem_append.1 m).elim (fun m => ⟨(f0 x m).1, (f0 x m).2.imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩) fun m => ⟨(f1 x m).1, (f1 x m).2.imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
  have askedL : (linkLayout protocol helds O N keys hashes base σ₀).asked z = (l0 ++ l1).map (askIn (joinL linkOwn base z.2.2)) := by
    simp only [linkLayout]; rw [e0, e1, List.map_append]; rfl
  have off : ∀ k, linkState k ∉ startCoins protocol := by rintro k (⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨s, e⟩) <;> cases e
  have own : ∀ k, joinL linkOwn base z.2.2 (linkState k) = z.2.2 (linkState k) := fun k => if_pos trivial
  refine ⟨whole.kept, Wood.Ok.sub whole.wood ((linkNames_sub ..).filterMap _), ?_, ?_, fun x m => ?_, fun x m => ?_, fun dup => ?_⟩
  · refine le_trans ?_ whole.few
    rw [fixed', ← List.flatMap_append]
    exact ((linkTrees_sub ..).flatMap _).length_le
  · rw [fixed', joints']
    refine full.trans ?_
    simp only [linkLayout]
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    ac_rfl
  · have one : ∀ s, ∀ x ∈ ownOthersS protocol helds hashes (joinZ base σ₀ z) s, Other x := fun s x m => by
      unfold ownOthersS at m
      cases hp : partAt protocol s with
      | none => simp [hp] at m
      | some p =>
        rw [hp, Option.elim_some] at m
        rcases List.mem_append.1 m with m | m
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
          exact ⟨21, _, by norm_num, by simp, rfl, by rw [owner_other (by norm_num) (by simp [stateUses])]; nofun⟩
        · rw [List.mem_singleton.1 m]; exact firstIn_other ..
    exact (List.mem_append.1 m).elim (one 0 x) (one 1 x)
  · rw [askedL] at m
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    obtain ⟨-, k, lt, e, inS⟩ := all y my
    refine ⟨k, lt, ?_, off k, ?_⟩
    · show linkState k ∈ S
      rw [e]; exact inS
    · show owner (askIn _ y) = some (digestBytes (z.2.2 (linkState k)))
      rw [← own, e]; exact y.2.owner_input (length_littleEndian _ _)
  · rw [askedL] at dup
    have pw : (l0 ++ l1).Pairwise fun x y => x ≠ y ∧ ¬ (x.1 = y.1 ∧ x.2.IsNext ∧ y.2.IsNext) := List.pairwise_append.2 ⟨w0, w1, fun x mx y my => by
      obtain ⟨-, k, -, e, m2, -⟩ := f0 x mx
      obtain ⟨-, k', -, e', m2', -⟩ := f1 y my
      have ne : x.1 ≠ y.1 := fun q => by
        have := e.trans (q.trans e'.symm)
        simp only [linkState, At.proof.injEq] at this
        omega
      exact ⟨fun q => ne (congrArg Prod.fst q), fun q => ne q.1⟩⟩
    obtain ⟨x, mx, y, my, ne, e⟩ := asks_meet _ pw (fun x m => (all x m).1) dup
    obtain ⟨-, k, lt, ek, -⟩ := all x mx
    obtain ⟨-, k', lt', ek', inS⟩ := all y my
    refine ⟨k, lt, k', lt', ?_, ?_, off k', ?_⟩
    · show linkState k ≠ linkState k'
      rw [ek, ek']; exact ne
    · show linkState k' ∈ S
      rw [ek']; exact inS
    · show z.2.2 (linkState k) = z.2.2 (linkState k')
      rw [← own, ← own, ek, ek']; exact e

end FlashProve.Compiler.Twin2
