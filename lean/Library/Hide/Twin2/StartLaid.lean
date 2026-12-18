-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartLaid.lean: the start of the maker with fresh salts is laid out (NewFile's Layout.At), given that its wood is in order.
-/
import Hide.Twin2.StartGrove

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {Weights Safeguard Verdict V : Type}

/-! ## 1. One secret's trees -/

section one
variable {Name Secret : Type} [DecidableEq Name] (ω : At → Digest) (s : ℕ) {part : Committed Name Secret} (u : (ℕ × Tr) × ℕ → Bytes) {h : Held Name} {O : ℕ} (τ : Tosses)

theorem elim_map {α β γ : Type} (o : Option α) (f : α → β) (d : γ) (g : β → γ) : (o.map f).elim d g = o.elim d fun a => g (f a) := by cases o <;> rfl

/-- A function on the trees of a secret, summed as lists. -/
theorem trees_flat {γ : Type} (F : TreeShape → Tr → List γ) (few : (h.play τ).sent.length ≤ O) :
    ((treesOf part.copies O s).flatMap fun t => (trShape part h τ t.2).elim [] fun sh => F sh t.2) =
      F part.anchor.2 .anchor ++ ((List.range part.copies).flatMap fun j => F part.copy.2 (.copy (j + 1))) ++ F part.sealShape .seal ++ (h.play τ).sent.zipIdx.flatMap fun o => F o.1.2.1 (.proof o.2) := by
  simp only [treesOf, List.cons_append, List.flatMap_cons, List.flatMap_append, List.flatMap_map, trShape, Option.elim_some, elim_map, List.append_assoc]
  rw [List.flatMap_congr fun j m => by rw [if_pos ⟨Nat.le_add_left 1 j, List.mem_range.1 m⟩, Option.elim_some],
    ← range_flat (fun o k => F o.2.1 (.proof k)) _ O 0 few]
  simp only [Nat.zero_add]

theorem names_flat {γ : Type} (F : TreeShape → Option Tr → List γ) (few : (h.play τ).sent.length ≤ O) :
    ((namesOf part.copies O s).flatMap fun t => (t.2.elim (some (upperShape part)) (trShape part h τ)).elim [] fun sh => F sh t.2) =
      F part.anchor.2 (some .anchor) ++ ((List.range part.copies).flatMap fun j => F part.copy.2 (some (.copy (j + 1)))) ++ F (upperShape part) none ++ F part.sealShape (some .seal) ++
        (h.play τ).sent.zipIdx.flatMap fun o => F o.1.2.1 (some (.proof o.2)) := by
  simp only [namesOf, List.cons_append, List.flatMap_cons, List.flatMap_append, List.flatMap_map, trShape, Option.elim_some, Option.elim_none, elim_map, List.append_assoc]
  rw [List.flatMap_congr fun j m => by rw [if_pos ⟨Nat.le_add_left 1 j, List.mem_range.1 m⟩, Option.elim_some],
    ← range_flat (fun o k => F o.2.1 (some (.proof k))) _ O 0 few]
  simp only [Nat.zero_add]

end one

/-! ## 2. Both -/

variable (protocol : Protocol Weights Safeguard Verdict) (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (O N : ℕ) (keys : List HeldKey) (hashes : Bytes × Bytes)

theorem salted_get (l : List (Held protocol.Name)) (σ : Salts2) {s : ℕ} (hs : s = 0 ∨ s = 1) :
    (((l.map Held.trim).modify 0 (saltHeld keys σ.1)).modify 1 (saltHeld keys σ.2))[s]? = (l[s]?).map fun h => saltHeld keys (saltsFor σ s) h.trim := by
  rcases hs with rfl | rfl
  · cases e : l[0]? <;> simp [List.getElem?_map, saltsFor, e]
  · cases e : l[1]? <;> simp [List.getElem?_map, saltsFor, e]

/-- What the layout asks of the helds at z. -/
structure Fits' (n : ℕ) (S : Finset At) (z : Drawn V (ℕ × Tr) At) : Prop where
  pos : ∀ s, 0 < lowWidth (anchorShapes protocol s)
  full : ∀ s, ∀ p ∈ partAt protocol s, ∃ h, (helds z.1 (coinsOf (anchorShapes protocol) z.2.2))[s]? = some h ∧ Like p.2 h ∧ Ready h O ∧ p.2.copies = protocol.model.copies ∧
    (∀ c, 1 ≤ c → c ≤ p.2.copies → Salted (h.copy c)) ∧ ∀ τ, states (h.play τ).moves false ≤ n
  only : ∀ s h, (helds z.1 (coinsOf (anchorShapes protocol) z.2.2))[s]? = some h → (partAt protocol s).isSome
  covers : Covers keys protocol.model.copies O
  played : ∀ entry ∈ (saltedAt' protocol helds keys z).zipIdx, Played z.2.2 entry.2 entry.1
  listed : ∀ e ∈ (labRun z.2.2 (bothHeld protocol (saltedAt' protocol helds keys z) hashes)).2, e.1 ∈ S
  few : (labRun z.2.2 (bothHeld protocol (saltedAt' protocol helds keys z) hashes)).2.length ≤ N

variable {protocol helds O N keys hashes} {n : ℕ} {S : Finset At} {z : Drawn V (ℕ × Tr) At}

/-- The four kinds of inputs of one secret. -/
def othersS (protocol : Protocol Weights Safeguard Verdict) (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (hashes : Bytes × Bytes) (z : Drawn V (ℕ × Tr) At) (s : ℕ) : List BitString :=
  (partAt protocol s).elim [] fun p => othersAt z.2.2 s p.2 (hashAt hashes s) ((((helds z.1 (coinsOf (anchorShapes protocol) z.2.2))[s]?).map fun h => (h.attempts false).1).getD [])
def askedS (protocol : Protocol Weights Safeguard Verdict) (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (keys : List HeldKey) (hashes : Bytes × Bytes) (z : Drawn V (ℕ × Tr) At) (s : ℕ) :
    List BitString := (partAt protocol s).elim [] fun p => ((saltedAt' protocol helds keys z)[s]?).elim [] fun H => askedOne z.2.2 s p.2 (hashAt hashes s) H
def logS (protocol : Protocol Weights Safeguard Verdict) (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (keys : List HeldKey) (hashes : Bytes × Bytes) (z : Drawn V (ℕ × Tr) At) (s : ℕ) :
    List (Entry At) := (partAt protocol s).elim [] fun p => ((saltedAt' protocol helds keys z)[s]?).elim [] fun H => (labRun z.2.2 (heldA s p.2 (hashAt hashes s) H)).2
def fixedS (protocol : Protocol Weights Safeguard Verdict) (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (O N : ℕ) (z : Drawn V (ℕ × Tr) At) (s : ℕ) : List BitString :=
  (treesOf protocol.model.copies O s).flatMap fun t => ((startGrove protocol helds protocol.model.copies O N).fixedOf z t).map (·.2)
def jointsS (protocol : Protocol Weights Safeguard Verdict) (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (O : ℕ) (z : Drawn V (ℕ × Tr) At) (s : ℕ) : List BitString :=
  (namesOf protocol.model.copies O s).flatMap fun t =>
    (shapeO protocol (helds z.1 (coinsOf (anchorShapes protocol) z.2.2)) (coinsOf (anchorShapes protocol) z.2.2) t).elim [] fun sh => jointsOne z.2.2 sh (addrO t)

def roomS (protocol : Protocol Weights Safeguard Verdict) (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (O : ℕ) (z : Drawn V (ℕ × Tr) At) (s : ℕ) : ℕ :=
  ((namesOf protocol.model.copies O s).map fun t =>
    (shapeO protocol (helds z.1 (coinsOf (anchorShapes protocol) z.2.2)) (coinsOf (anchorShapes protocol) z.2.2) t).elim 0 fun sh => (addrs sh).length).sum

theorem flat_add {α β γ δ : Type} {f : α → List β} {g : α → List γ} {r : α → List δ} : ∀ {l : List α}, (∀ a ∈ l, (f a).length + (g a).length = (r a).length) →
    (l.flatMap f).length + (l.flatMap g).length = (l.flatMap r).length
  | [], _ => rfl
  | a :: l, h => by
    have := h a List.mem_cons_self
    have := flat_add (l := l) fun b m => h b (List.mem_cons_of_mem _ m)
    simp only [List.flatMap_cons, List.length_append]; omega

theorem secret_perm (fits : Fits' protocol helds O N keys hashes n S z) {s : ℕ} (hs : s = 0 ∨ s = 1) :
    ((logS protocol helds keys hashes z s).map (·.2.1)).Perm (othersS protocol helds hashes z s ++ askedS protocol helds keys hashes z s ++ fixedS protocol helds O N z s ++ jointsS protocol helds O z s) ∧
      roomS protocol helds O z s ≤ (logS protocol helds keys hashes z s).length := by
  obtain ⟨v, u, ω⟩ := z
  have coins := coinsFrom_in protocol fits.pos ω
  cases hp : partAt protocol s with
  | none =>
    have none : (helds v (coinsOf (anchorShapes protocol) ω))[s]? = none := by
      by_contra c
      obtain ⟨h, e⟩ := Option.ne_none_iff_exists'.1 c
      simpa [hp] using fits.only s h e
    have a : ∀ t ∈ treesOf protocol.model.copies O s, ((startGrove protocol helds protocol.model.copies O N).fixedOf (v, u, ω) t).map (·.2) = [] := fun t m => by
      simp only [Grove.fixedOf, startGrove, shapeAt, mem_treesOf m, hp, Option.bind_none, Option.elim_none, List.map_nil]
    have b : ∀ t ∈ namesOf protocol.model.copies O s, (shapeO protocol (helds v (coinsOf (anchorShapes protocol) ω)) (coinsOf (anchorShapes protocol) ω) t).elim [] (fun sh => jointsOne ω sh (addrO t)) = [] :=
      fun t m => by
        obtain ⟨s', _ | t⟩ := t <;> obtain rfl : s' = s := mem_namesOf m <;> simp only [shapeO, shapeAt, hp, Option.bind_none, Option.elim_none]
    simp only [logS, othersS, askedS, fixedS, jointsS, hp, Option.elim_none, List.map_nil, List.nil_append, List.flatMap_congr a, List.flatMap_congr b]
    refine ⟨by simp, le_of_eq_of_le (List.sum_eq_zero fun x m => ?_) (Nat.zero_le _)⟩
    obtain ⟨t, mt, rfl⟩ := List.mem_map.1 m
    obtain ⟨s', _ | t⟩ := t <;> obtain rfl : s' = s := mem_namesOf mt <;> simp only [shapeO, shapeAt, hp, Option.bind_none, Option.elim_none]
  | some p =>
    obtain ⟨h, eh, like, ready, copies, salted, -⟩ := fits.full s p hp
    have get : (saltedAt' protocol helds keys (v, u, ω))[s]? = some (saltHeld keys (saltsFor (ofSalts u) s) h.trim) := by rw [saltedAt', salted_get _ _ _ _ hs]; simp only [eh, Option.map_some]
    have played := fits.played (_, s) (List.mem_zipIdx_iff_getElem?.2 get)
    have main := held_inputs ω s (hashAt hashes s) u hs like ready salted (copies ▸ fits.covers) played
    have F := (List.flatMap_congr (l := treesOf p.2.copies O s) (f := fun t => ((startGrove protocol helds p.2.copies O N).fixedOf (v, u, ω) t).map (·.2)) fun t m => by
      obtain ⟨s', t⟩ := t
      obtain rfl : s' = s := mem_treesOf m
      show _ = (trShape p.2 h (tossesAt ω (At.proof s' false)) t).elim [] fun sh => fixedOne s' u h (tossesAt ω (At.proof s' false)) sh t
      simp only [Grove.fixedOf, startGrove, shapeAt, coins, hp, eh, Option.bind_some, Option.elim_some]
      show List.map _ ((trShape p.2 h (tossesAt ω (At.proof s' false)) t).elim _ _) = _
      cases trShape p.2 h (tossesAt ω (At.proof s' false)) t <;> rfl).trans (trees_flat s (part := p.2) (h := h) (tossesAt ω (At.proof s false)) (fun sh t => fixedOne s u h (tossesAt ω (At.proof s false)) sh t) (ready.few _))
    have J := (List.flatMap_congr (l := namesOf p.2.copies O s) (f := fun t =>
        (shapeO protocol (helds v (coinsOf (anchorShapes protocol) ω)) (coinsOf (anchorShapes protocol) ω) t).elim [] fun sh => jointsOne ω sh (addrO t)) fun t m => by
      obtain ⟨s', t⟩ := t
      obtain rfl : s' = s := mem_namesOf m
      show _ = (t.elim (some (upperShape p.2)) (trShape p.2 h (tossesAt ω (At.proof s' false)))).elim [] fun sh => jointsOne ω sh (addrO (s', t))
      cases t <;> simp only [shapeO, shapeAt, hp, eh, Option.bind_some, Option.map_some, Option.elim_some, Option.elim_none]
      rfl).trans
        (names_flat s (part := p.2) (h := h) (tossesAt ω (At.proof s false)) (fun sh t => jointsOne ω sh (addrO (s, t))) (ready.few _))
    have R := (List.flatMap_congr (l := namesOf p.2.copies O s) (f := fun t =>
        (shapeO protocol (helds v (coinsOf (anchorShapes protocol) ω)) (coinsOf (anchorShapes protocol) ω) t).elim [] fun sh => List.replicate (addrs sh).length ()) fun t m => by
      obtain ⟨s', t⟩ := t
      obtain rfl : s' = s := mem_namesOf m
      show _ = (t.elim (some (upperShape p.2)) (trShape p.2 h (tossesAt ω (At.proof s' false)))).elim [] fun sh => List.replicate (addrs sh).length ()
      cases t <;> simp only [shapeO, shapeAt, hp, eh, Option.bind_some, Option.map_some, Option.elim_some, Option.elim_none]
      rfl).trans
        (names_flat s (part := p.2) (h := h) (tossesAt ω (At.proof s false)) (fun sh _ => List.replicate (addrs sh).length ()) (ready.few _))
    have room : roomS protocol helds O (v, u, ω) s = ((namesOf p.2.copies O s).flatMap fun t =>
        (shapeO protocol (helds v (coinsOf (anchorShapes protocol) ω)) (coinsOf (anchorShapes protocol) ω) t).elim [] fun sh => List.replicate (addrs sh).length ()).length := by
      rw [roomS, ← copies, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun t _ => by cases shapeO protocol _ _ t <;> simp)
    have key : ∀ sh t addr, (fixedOne s u h (tossesAt ω (At.proof s false)) sh t).length + (jointsOne ω sh addr).length = (List.replicate (addrs sh).length ()).length := fun sh t addr => by
      simp only [fixedOne, jointsOne, List.length_map, List.length_replicate]; exact split_length sh _
    refine ⟨?_, ?_⟩
    · rw [fixedS, jointsS, ← copies, F, J]
      simp only [logS, othersS, askedS, hp, get, eh, Option.elim_some, Option.map_some, Option.getD_some]
      exact main
    · rw [room, R]
      have len := main.length_eq
      have k1 := key p.2.anchor.2 .anchor (trAddr (s, .anchor))
      have k2 := flat_add (l := List.range p.2.copies) fun j _ => key p.2.copy.2 (.copy (j + 1)) (trAddr (s, .copy (j + 1)))
      have k3 := key p.2.sealShape .seal (trAddr (s, .seal))
      have k4 := flat_add (l := (h.play (tossesAt ω (At.proof s false))).sent.zipIdx) fun o _ => key o.1.2.1 (.proof o.2) (trAddr (s, .proof o.2))
      have k5 : p.2.copies + (jointsOne ω (upperShape p.2) (upperLoc s)).length = (List.replicate (addrs (upperShape p.2)).length ()).length := by
        rw [List.length_replicate, ← split_length (upperShape p.2) default, jointsOne, List.length_map]
        simp [fixed, fixedAt, upperShape]
      have k6 : (othersAt ω s p.2 (hashAt hashes s) (h.attempts false).1).length = p.2.copies + 3 := by simp [othersAt]
      simp only [logS, hp, get, Option.elim_some, List.length_append, List.length_map] at len k1 k2 k3 k4 k5 ⊢
      omega

/-! ## 3. Addresses of trees and states lie in the log -/

section inlog
variable {Name Secret : Type} [DecidableEq Name] (ω : At → Digest) (s : ℕ) {part : Committed Name Secret} (hs' : Bytes) {h H : Held Name}

theorem lift_addr (i : Ad → At) (k : ℕ) (sh : TreeShape) (L : Leaves) {l : Loc} (m : l ∈ addrs sh) : i (l.ad k) ∈ (lift i k ((TL.of ω i k).log sh L)).map (·.1) := by
  obtain ⟨e, a, rfl⟩ := List.mem_map.1 (log_addrs (TL.of ω i k) sh L ▸ m)
  exact List.mem_map.2 ⟨_, List.mem_map_of_mem a, rfl⟩

theorem addr_in (shapes : ∀ k : ℕ, ((heldPlay ω s H).sent[k]?).map (·.2.1) = ((h.play (tossesAt ω (At.proof s false))).sent[k]?).map (·.2.1)) (t : Option Tr) {sh : TreeShape}
    (hsh : t.elim (some (upperShape part)) (trShape part h (tossesAt ω (At.proof s false))) = some sh) {l : Loc} (m : l ∈ addrs sh) : addrO (s, t) l ∈ (heldLog ω s part hs' H).map (·.1) := by
  simp only [heldLog, List.map_append, List.mem_append]
  rcases t with _ | _ | _ | k | c
  · cases hsh
    refine .inl (.inl (.inl (.inl (.inr ?_))))
    rw [upper_run]
    obtain ⟨e, a, rfl⟩ := List.mem_map.1 (log_addrs (tl fun l => ω (upperLoc s l)) (upperShape part) (upperLeaves ω s part) ▸ m)
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem a, rfl⟩
  · cases hsh; exact .inl (.inl (.inl (.inl (.inl (.inl (lift_addr ω _ 0 _ _ m))))))
  · cases hsh; exact .inl (.inl (.inr (lift_addr ω _ 0 _ _ m)))
  · have e := (shapes k).trans hsh
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 e
    refine .inr (.inr ?_)
    rw [treeLogs_eq, List.map_flatMap]
    exact List.mem_flatMap.2 ⟨(o, k), List.mem_zipIdx_iff_getElem?.2 ho, lift_addr ω _ k _ _ m⟩
  · simp only [Option.elim_some, trShape] at hsh
    split_ifs at hsh with c1
    cases hsh
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' c1.1
    refine .inl (.inl (.inl (.inl (.inl (.inr ?_)))))
    rw [List.map_flatMap]
    exact List.mem_flatMap.2 ⟨j, List.mem_range.2 c1.2, lift_addr ω _ 0 _ _ m⟩

end inlog

theorem secretOf_state (k : ℕ) : secretOf (stateOf k) = k % 2 := by unfold stateOf; split_ifs <;> rfl

theorem state_off (protocol : Protocol Weights Safeguard Verdict) (k : ℕ) : stateOf k ∉ startCoins protocol := by
  unfold stateOf
  rintro (⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨s, e⟩)
  · split_ifs at e; cases e
  · split_ifs at e; cases e
  · split_ifs at e

theorem log_eq (z : Drawn V (ℕ × Tr) At) : (labRun z.2.2 (bothHeld protocol (saltedAt' protocol helds keys z) hashes)).2 = logS protocol helds keys hashes z 0 ++ logS protocol helds keys hashes z 1 := by
  rw [both_log]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, logS]

/-- One secret: shapes' addresses are listed, and the questions at states. -/
theorem secret_facts (fits : Fits' protocol helds O N keys hashes n S z) {s : ℕ} (hs : s = 0 ∨ s = 1) :
    (∀ t ∈ namesOf protocol.model.copies O s, ∀ sh ∈ shapeO protocol (helds z.1 (coinsOf (anchorShapes protocol) z.2.2)) (coinsOf (anchorShapes protocol) z.2.2) t, ∀ l ∈ addrs sh, addrO t l ∈ S) ∧
    ∃ l : List (At × StateAsk), askedS protocol helds keys hashes z s = l.map (askIn z.2.2) ∧ l.Pairwise (fun x y => x ≠ y ∧ ¬ (x.1 = y.1 ∧ x.2.IsNext ∧ y.2.IsNext)) ∧
      ∀ x ∈ l, x.2.Fits ∧ ∃ k < 2 * (n + 2), stateOf k = x.1 ∧ k % 2 = s ∧ x.1 ∈ S := by
  obtain ⟨v, u, ω⟩ := z
  have sub : ∀ e ∈ logS protocol helds keys hashes (v, u, ω) s, e.1 ∈ S := fun e m => fits.listed e (by
    rw [log_eq]; rcases hs with rfl | rfl
    exacts [List.mem_append_left _ m, List.mem_append_right _ m])
  cases hp : partAt protocol s with
  | none =>
    refine ⟨fun t m sh hsh => ?_, [], by simp [askedS, hp], .nil, nofun⟩
    obtain ⟨s', _ | t⟩ := t <;> obtain rfl : s' = s := mem_namesOf m <;> simp [shapeO, shapeAt, hp] at hsh
  | some p =>
    obtain ⟨h, eh, like, ready, copies, salted, few⟩ := fits.full s p hp
    have get : (saltedAt' protocol helds keys (v, u, ω))[s]? = some (saltHeld keys (saltsFor (ofSalts u) s) h.trim) := by rw [saltedAt', salted_get _ _ _ _ hs]; simp only [eh, Option.map_some]
    have played : Played ω s (saltHeld keys (saltsFor (ofSalts u) s) h.trim) := fits.played (_, s) (List.mem_zipIdx_iff_getElem?.2 get)
    generalize hH : saltHeld keys (saltsFor (ofSalts u) s) h.trim = H at get played
    have play : heldPlay ω s H = { h.play (tossesAt ω (At.proof s false)) with
        sent := sentAll (proofKeys keys) (fun κ => saltsFor (ofSalts u) s (.proof κ.1 κ.2)) (h.play (tossesAt ω (At.proof s false))).sent } := by
      rw [← hH, heldPlay, play_saltHeld, play_trim ready.regular]
    have perm := (held_replay ω s (hashAt hashes s) (hH ▸ Like.salt _ like.trim : Like p.2 H) played.finds played.kept).2
    have inS : ∀ a ∈ (heldLog ω s p.2 (hashAt hashes s) H).map (·.1), a ∈ S := fun a m => by
      obtain ⟨e, me, rfl⟩ := List.mem_map.1 m
      exact sub e (by simp only [logS, hp, get, Option.elim_some]; exact perm.symm.subset me)
    refine ⟨fun t m sh hsh l ml => ?_, ?_⟩
    · obtain ⟨s', t⟩ := t
      obtain rfl : s' = s := mem_namesOf m
      refine inS _ (addr_in ω s' (hashAt hashes s') (part := p.2) (h := h) (fun k => ?_) t ?_ ml)
      · rw [play]; simp only [sentAll_get]; cases (h.play _).sent[k]? <;> rfl
      · cases t <;> simp only [shapeO, shapeAt, hp, eh, Option.bind_some, Option.map_some] at hsh <;> exact hsh
    · obtain ⟨new, en, rm⟩ := regular_moves (tossesAt ω (At.proof s false)) [H.anchor, H.sealed] (H.attempts false).2 _ _ [] [] played.regular
      obtain ⟨l, e, pw, each⟩ := asked_one ω s p.2 (hashAt hashes s) H (show RegularMoves (heldPlay ω s H).moves 0 from (List.nil_append new ▸ en : (heldPlay ω s H).moves = new) ▸ rm)
      refine ⟨l, by simp only [askedS, hp, get, Option.elim_some]; exact e, pw, fun x m => ⟨(each x m).1, ?_⟩⟩
      have two : s % 2 = s ∧ s / 2 = 0 := by rcases hs with rfl | rfl <;> simp
      rcases (each x m).2 with q | ⟨k, le, q, mem⟩
      · refine ⟨s, by omega, by rw [stateOf, if_pos two.2, two.1, q], two.1, q ▸ inS _ ?_⟩
        simp only [heldLog, List.map_append, List.mem_append]
        exact .inl (.inl (.inl (.inr List.mem_cons_self)))
      · have le' : k ≤ n := le.trans (by rw [play]; exact few _)
        refine ⟨2 * (k + 1) + s, by omega, ?_, by omega, inS _ ?_⟩
        · rw [stateOf, if_neg (by omega), q, show (2 * (k + 1) + s) % 2 = s by omega, show (2 * (k + 1) + s) / 2 - 1 = k by omega]
        · simp only [heldLog, List.map_append, List.mem_append]
          exact .inr (.inl mem)

theorem filterMap_flat {α β γ : Type} (φ : α → Option β) (g : β → List γ) : ∀ l : List α, (l.filterMap φ).flatMap g = l.flatMap fun a => (φ a).elim [] g
  | [] => rfl
  | a :: l => by
    rw [List.filterMap_cons, List.flatMap_cons, ← filterMap_flat φ g l]
    cases φ a <;> rfl

/-- **The start is laid out**, where its wood is in order. -/
theorem start_laid (fits : Fits' protocol helds O N keys hashes n S z)
    (wood : (startGrove protocol helds protocol.model.copies O N).kept z.1 (coinsIn _ z.2.2) →
      (∀ t ∈ startNames protocol.model.copies O, ∀ sh ∈ shapeO protocol (helds z.1 (coinsFrom protocol (coinsIn _ z.2.2))) (coinsFrom protocol (coinsIn _ z.2.2)) t, ∀ l ∈ addrs sh, addrO t l ∈ S) →
      ((startLayout protocol helds protocol.model.copies O N keys hashes).wood z.1 (coinsIn _ z.2.2)).Ok S (startCoins protocol) N) :
    (startLayout protocol helds protocol.model.copies O N keys hashes).At (startTrees protocol.model.copies O) S N (2 * (n + 2))
      ((labRun z.2.2 (bothHeld protocol (saltedAt' protocol helds keys z) hashes)).2.map (·.2.1)) z := by
  have coins := coinsFrom_in protocol fits.pos z.2.2
  obtain ⟨p0, r0⟩ := secret_perm fits (.inl rfl : (0 : ℕ) = 0 ∨ (0 : ℕ) = 1)
  obtain ⟨p1, r1⟩ := secret_perm fits (.inr rfl : (1 : ℕ) = 0 ∨ (1 : ℕ) = 1)
  obtain ⟨a0, l0, e0, w0, f0⟩ := secret_facts fits (.inl rfl : (0 : ℕ) = 0 ∨ (0 : ℕ) = 1)
  obtain ⟨a1, l1, e1, w1, f1⟩ := secret_facts fits (.inr rfl : (1 : ℕ) = 0 ∨ (1 : ℕ) = 1)
  have few := fits.few
  rw [log_eq, List.length_append] at few
  have others : (startLayout protocol helds protocol.model.copies O N keys hashes).others z = othersS protocol helds hashes z 0 ++ othersS protocol helds hashes z 1 := by
    simp only [startLayout, startOthers, othersS, partAt, hashAt, if_true, one_ne_zero, if_false, Option.elim_some]
    cases protocol.safeguard <;> rfl
  have asked : (startLayout protocol helds protocol.model.copies O N keys hashes).asked z = askedS protocol helds keys hashes z 0 ++ askedS protocol helds keys hashes z 1 := by
    simp only [startLayout, askedS, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have fixed' : (startGrove protocol helds protocol.model.copies O N).fixedIn (startTrees protocol.model.copies O) z = fixedS protocol helds O N z 0 ++ fixedS protocol helds O N z 1 := by
    simp only [Grove.fixedIn, startTrees, fixedS, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append]
  have joints' : ((startLayout protocol helds protocol.model.copies O N keys hashes).wood z.1 (coinsIn _ z.2.2)).joints.map (jointIn z.2.2) = jointsS protocol helds O z 0 ++ jointsS protocol helds O z 1 := by
    simp only [startLayout, Wood.joints, filterMap_flat, List.map_flatMap, startNames, jointsS, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append, List.map_append]
    erw [coins]
    refine congrArg₂ _ (List.flatMap_congr fun t _ => ?_) (List.flatMap_congr fun t _ => ?_) <;>
      cases shapeO protocol (helds z.1 (coinsOf (anchorShapes protocol) z.2.2)) (coinsOf (anchorShapes protocol) z.2.2) t <;> simp [jointsOne]
  have full := p0.append p1
  rw [← List.map_append, ← log_eq] at full
  have perm : ((labRun z.2.2 (bothHeld protocol (saltedAt' protocol helds keys z) hashes)).2.map (·.2.1)).Perm
      ((startLayout protocol helds protocol.model.copies O N keys hashes).others z ++ (startLayout protocol helds protocol.model.copies O N keys hashes).asked z ++
        (startGrove protocol helds protocol.model.copies O N).fixedIn (startTrees protocol.model.copies O) z ++
        ((startLayout protocol helds protocol.model.copies O N keys hashes).wood z.1 (coinsIn _ z.2.2)).joints.map (jointIn z.2.2)) := by
    rw [others, asked, fixed', joints']
    refine full.trans ?_
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    ac_rfl
  have kept : (startGrove protocol helds protocol.model.copies O N).kept z.1 (coinsIn _ z.2.2) := by
    refine ⟨?_, ?_⟩
    · show ∀ entry ∈ (helds z.1 (coinsFrom protocol (coinsIn _ z.2.2))).zipIdx, _
      rw [coins]
      rintro ⟨h, s⟩ m
      have eh := List.mem_zipIdx_iff_getElem?.1 m
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (fits.only s h eh)
      obtain ⟨h', eh', like, ready, -⟩ := fits.full s p hp
      obtain rfl := Option.some.inj (eh.symm.trans eh')
      have hs := (partAt_lt hp).1
      have get : (saltedAt' protocol helds keys z)[s]? = some (saltHeld keys (saltsFor (ofSalts z.2.1) s) h.trim) := by rw [saltedAt', salted_get _ _ _ _ hs]; simp only [eh, Option.map_some]
      exact kept_of_played z.2.2 s _ ready (fits.played (_, s) (List.mem_zipIdx_iff_getElem?.2 get))
    · show ((startNames protocol.model.copies O).map fun t => (shapeO protocol (helds z.1 (coinsFrom protocol (coinsIn _ z.2.2))) (coinsFrom protocol (coinsIn _ z.2.2)) t).elim 0 _).sum ≤ N
      rw [coins]
      simp only [startNames, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.sum_append]
      exact (Nat.add_le_add r0 r1).trans few
  have len := perm.length_eq
  simp only [List.length_append, List.length_map] at len
  have total := fits.few
  have short : ((startGrove protocol helds protocol.model.copies O N).fixedIn (startTrees protocol.model.copies O) z).length ≤ N := by
    refine le_trans ?_ total
    rw [len]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have all : ∀ x ∈ l0 ++ l1, x.2.Fits ∧ ∃ k < 2 * (n + 2), stateOf k = x.1 ∧ x.1 ∈ S := fun x m =>
    (List.mem_append.1 m).elim (fun m => ⟨(f0 x m).1, (f0 x m).2.imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩) fun m => ⟨(f1 x m).1, (f1 x m).2.imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
  have askedL : (startLayout protocol helds protocol.model.copies O N keys hashes).asked z = (l0 ++ l1).map (askIn z.2.2) := by rw [asked, e0, e1, List.map_append]
  refine ⟨kept, wood kept (by
      rw [coins]
      intro t m
      simp only [startNames, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at m
      exact m.elim (a0 t) (a1 t)), short, perm, fun x m => ?_, fun x m => ?_, fun dup => ?_⟩
  · simp only [startLayout] at m
    exact startOthers_other _ _ _ _ x m
  · rw [askedL] at m
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    obtain ⟨-, k, lt, e, inS⟩ := all y my
    refine ⟨k, lt, ?_, state_off protocol k, ?_⟩
    · show stateOf k ∈ S
      rw [e]; exact inS
    · show owner (askIn z.2.2 y) = some (digestBytes (z.2.2 (stateOf k)))
      rw [e]; exact y.2.owner_input (length_littleEndian _ _)
  · rw [askedL] at dup
    have pw : (l0 ++ l1).Pairwise fun x y => x ≠ y ∧ ¬ (x.1 = y.1 ∧ x.2.IsNext ∧ y.2.IsNext) := List.pairwise_append.2 ⟨w0, w1, fun x mx y my => by
      obtain ⟨-, k, -, e, m2, -⟩ := f0 x mx
      obtain ⟨-, k', -, e', m2', -⟩ := f1 y my
      have ne : x.1 ≠ y.1 := fun q => by
        have := congrArg secretOf (e.trans (q.trans e'.symm))
        rw [secretOf_state, secretOf_state] at this; omega
      exact ⟨fun q => ne (congrArg Prod.fst q), fun q => ne q.1⟩⟩
    obtain ⟨x, mx, y, my, ne, e⟩ := asks_meet z.2.2 pw (fun x m => (all x m).1) dup
    obtain ⟨-, k, lt, ek, -⟩ := all x mx
    obtain ⟨-, k', lt', ek', inS⟩ := all y my
    refine ⟨k, lt, k', lt', ?_, ?_, state_off protocol k', ?_⟩
    · show stateOf k ≠ stateOf k'
      rw [ek, ek']; exact ne
    · show stateOf k' ∈ S
      rw [ek']; exact inS
    · show z.2.2 (stateOf k) = z.2.2 (stateOf k')
      rw [ek, ek']; exact e

end FlashProve.Compiler.Twin2
