-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/DraftNew.lean: the inputs of a draft in world I are new and differ, but for the error. The law is that of HitsDraft's draft_guess.
About definitions, not programs.
-/
import Hide.Twin2.NewOne
import Hide.Twin2.DrawnList
import Hide.Twin2.HitsDraft
import Hide.Twin2.RenderStatesUp
import Hide.Twin2.RenderHeld

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
variable {Safeguard Verdict : Type} {T : ServiceTypes} {Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}

/-! ## The tree of slots -/

theorem width_pos {w : ℕ} (h : 0 < w) : ∀ k, 0 < width w k
  | 0 => h
  | k + 1 => by have := width_pos h k; rw [width]; omega

theorem root_below (t : TL) (s : TreeShape) (h : 0 < lowWidth s) : t.root s = digestBytes (t.get (below (lowLoc s) (lowWidth s) (Nat.clog 2 (lowWidth s)) 0)) := by
  obtain ⟨n, e⟩ : ∃ n, width (lowWidth s) (Nat.clog 2 (lowWidth s)) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (width_pos h _)).symm⟩
  rw [TL.root, TL.levels, top, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat, levelAt, e, List.range_succ_eq_map, ← val_below]
  rfl

def slotShape (n : ℕ) : TreeShape := { leaves := n, leafLength := 0, rule := .whole }

def slotAddr : Loc → Bd
  | .leaf p => .slot p
  | l => .slots (l.ad 0)

theorem slotAddr_inj : Function.Injective slotAddr := fun a b e => by cases a <;> cases b <;> cases e <;> rfl

def slotLeaves (seals : List Bytes) : Leaves := fun p => ([], tagged 22 (seals.getD p []))

theorem slots_run (ω : Bd → Digest) (seals : List Bytes) : labRun ω (slotsA seals) = ((tl fun l => ω (slotAddr l)).levels (slotShape seals.length),
    ((tl fun l => ω (slotAddr l)).log (slotShape seals.length) (slotLeaves seals)).map fun e => (slotAddr e.1, e.2)) := by
  have nf : ¬ (slotShape seals.length).InFours := fun h => by simp [slotShape, TreeShape.InFours] at h
  have w : lowWidth (slotShape seals.length) = seals.length := by rw [lowWidth, if_neg nf]; rfl
  have lv : (seals.zipIdx.map fun x => digestBytes (ω (.slot x.2))) =
      levelAt ((tl fun l => ω (slotAddr l)).low (slotShape seals.length)) (TL.of ω Bd.slots 0).node seals.length 0 := by
    rw [levelAt, show (fun x : Bytes × ℕ => digestBytes (ω (.slot x.2))) = (fun j => digestBytes (ω (.slot j))) ∘ (·.2) from rfl, ← List.map_map, List.zipIdx_map_snd, ← List.range_eq_range']
    exact List.map_congr_left fun j _ => by simp only [valAt, TL.low, if_neg nf]; rfl
  have L := labRun_levels ω Bd.slots 0 ((tl fun l => ω (slotAddr l)).low (slotShape seals.length)) seals.length (Nat.clog 2 seals.length) 0
  simp only [slotsA, labRun_bind, labRun_mapM, labRun_ask, lv]
  rw [show (levelAt _ (TL.of ω Bd.slots 0).node seals.length 0).length = seals.length by simp [levelAt, width], L]
  refine Prod.ext ?_ ?_
  · simp only [TL.levels, w, List.range_eq_range']; rfl
  · simp only [TL.log, if_neg nf, w, List.append_nil, List.map_append, List.map_flatMap, List.range_eq_range']
    congr 1
    · rw [show List.range' 0 (slotShape seals.length).leaves = seals.zipIdx.map (·.2) from (List.zipIdx_map_snd 0 seals).symm, List.flatMap_map]
      refine List.flatMap_congr fun x m => ?_
      have := List.mem_zipIdx_iff_getElem?.1 m
      simp [TL.leafEntries, slotShape, slotLeaves, slotAddr, tl, this]
    · refine List.flatMap_congr fun k _ => ?_
      simp only [lift, nodesAt, List.map_map]
      rfl

theorem slot_fixed (seals : List Bytes) : (fixed (slotShape seals.length) (slotLeaves seals)).map (·.2) = (List.range seals.length).map fun p => HashCore.Hide.Twin2.bits (tagged 22 (seals.getD p [])) := by
  simp [fixed, fixedAt, slotShape, slotLeaves, List.map_flatMap, ← List.map_eq_flatMap]

theorem states_blind {Name : Type} : ∀ (moves : List (Move Name)) (b : Bool), states (moves.map blind) b = states moves b
  | [], _ => rfl
  | m :: rest, b => by
    cases m with
    | answer _ _ marked _ => cases marked <;> simp only [List.map_cons, blind, states, states_blind rest]
    | _ => simp only [List.map_cons, blind, states, states_blind rest]

/-! ## The log of a draft -/

section log
variable {mode : T.Mode} (kept : Kept) (prover : (protocol mode).Prover) (d : ℕ → Bytes) (ω : Bd → Digest) (st : Bytes × Bytes)

/-- What stands before the root of the slots in the first state's statement. -/
def draftHead : Bytes := (protocol mode).configuration ++ kept.hashes ++ st.1 ++ ((prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy)) false).1

def draftStatement : Bytes := draftHead kept prover st ++ (top (labRun ω (slotsA (sealLeaves (protocol := protocol) mode d))).1 ++ prover.free ++ st.2)

def draftReplay : List (Entry Bd) := (labRun ω (attemptA Bd.proof (showsAt ω Bd.proof (saltsOf (draftPlay (protocol mode) kept prover ω).sent)) (protocol mode).label
  (draftStatement kept prover d ω st) (draftPlay (protocol mode) kept prover ω).moves [])).2

theorem draft_perm (finds : HashCore.Hide.Twin2.Finds ω Bd.proof (draftPlay (protocol mode) kept prover ω).moves 0) : (draftRun mode kept prover d ω st).2.Perm
    ((labRun ω (slotsA (sealLeaves (protocol := protocol) mode d))).2 ++ (draftReplay kept prover d ω st ++ treeLogs ω Bd.proof (draftPlay (protocol mode) kept prover ω).sent 0)) := by
  have w := fun statement => (write_replay ω (fun _ => Bd.proof) (prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy)) false (protocol mode).label statement
    .nil finds nofun).2
  simp only [draftRun, draftA, slotsA, labRun_bind, labRun_pure, List.append_nil]
  rw [(write_blind ω _ _ _ _ _ _ []).2.2, ← List.append_assoc]
  refine List.Perm.append_left _ ((w _).trans (List.Perm.of_eq ?_))
  simp only [draftReplay, draftStatement, draftHead, slotsA, labRun_bind]
  rfl
end log

/-! ## The layout -/

section layout
variable {Ω W X : Type} {S : T.Mode → Finset Bd} {v : BitString → Option Digest} {mode : T.Mode} (value : Value protocol Tape) (prover : Ω → (protocol mode).Prover)
  (strat : Ω → Strategy (protocol mode).Name ((protocol mode).Outcome × Bool)) (st : X → Bytes × Bytes) (O N : ℕ)

/-- The tape, the salts of seats, what is told, the seals' bytes, the answers at the heads. -/
abbrev Rest (Ω Report X : Type) : Type := Ω × (ℕ → Bytes) × (ℕ → Bytes) × Told Report × (ℕ → Bytes) × X

def proverAt (u : Drawn (Rest Ω Report X) ℕ Bd) : (protocol mode).Prover := Twin.salted O (u.2.1, u.1.2.1, u.1.2.2.1) (prover u.1.1)

def draftGrove (S : Finset Bd) : Grove (Rest Ω Report X) ℕ Bd :=
  proofGrove Bd.proof S O N (fun w τ => (strat w.1).play τ [] [] []) fun w τ => ((strat w.1).play τ [] [] []).result.2 = true

def draftLayout (S : Finset Bd) : Layout (draftGrove (Report := Report) (X := X) strat O N S) where
  wood w c := proofWood Bd.proof ((strat w.1).play (tossesIn Bd.proof c) [] [] []).sent ++ [(slotShape (protocol mode).slots, slotAddr)]
  state _ _ k := Bd.proof (.state k)
  others u := ((List.range (protocol mode).slots).map fun p => HashCore.Hide.Twin2.bits (tagged 22 ((sealLeaves (protocol := protocol) mode u.1.2.2.2.2.1).getD p []))) ++
    [HashCore.Hide.Twin2.bits ((nextAsk (protocol mode).label (draftStatement value.kept (proverAt prover O u) u.1.2.2.2.2.1 u.2.2 (st u.1.2.2.2.2.2))).input (littleEndian 32 0))]
  asked u := (draftReplay value.kept (proverAt prover O u) u.1.2.2.2.2.1 u.2.2 (st u.1.2.2.2.2.2)).tail.map (·.2.1)

theorem seals_length (d : ℕ → Bytes) : (sealLeaves (protocol := protocol) mode d).length = (protocol mode).slots := by simp [sealLeaves]

theorem slots_listed {prover : (protocol mode).Prover} {d ω} (ok : DraftOk S v mode value.kept prover d ω) : ∀ l ∈ addrs (slotShape (protocol mode).slots), slotAddr l ∈ S mode := fun l m => by
  have perm := draft_perm value.kept prover d ω default ok.2.2.2.1
  rw [slots_run, seals_length] at perm
  obtain ⟨e, a, rfl⟩ := List.mem_map.1 (log_addrs (tl fun l => ω (slotAddr l)) _ (slotLeaves (sealLeaves (protocol := protocol) mode d)) ▸ m)
  exact (ok.2.2.2.2.2 default).2.1 (_, e.2) (perm.symm.subset (List.mem_append_left _ (List.mem_map_of_mem a)))

variable {value prover strat st O N} {given : Ω → Oracles (protocol mode).Name} {n : ℕ}

theorem draft_laid (told : Told Report) {u : Drawn (Rest Ω Report X) ℕ Bd}
    (link : 1 ≤ (prover u.1.1).copy → (prover u.1.1).copy ≤ (protocol mode).model.copies →
      ((prover u.1.1).attempts value.kept.string (value.kept.model.data (prover u.1.1).copy) (value.kept.safeguard.data (prover u.1.1).copy) false).2 = strat u.1.1)
    (reg : (strat u.1.1).Regular ((given u.1.1).map fun o => (o.1, o.2.1)) 0 ∧ ∀ τ, ((strat u.1.1).play τ (given u.1.1) [] []).sent.length ≤ O ∧
      states ((strat u.1.1).play τ (given u.1.1) [] []).moves false ≤ n)
    (ok : DraftOk S v mode value.kept (proverAt prover O u) u.1.2.2.2.2.1 u.2.2)
    (few : (draftRun mode value.kept (proverAt prover O u) u.1.2.2.2.2.1 u.2.2 (st u.1.2.2.2.2.2)).2.length ≤ N) :
    (draftLayout value prover strat st O N (S mode)).At (List.range O) (S mode) N (n + 1)
      ((draftRun mode value.kept (proverAt prover O u) u.1.2.2.2.2.1 u.2.2 (st u.1.2.2.2.2.2)).2.map (·.2.1)) u := by
  obtain ⟨⟨z, b, c, t, d, x⟩, σ, ω⟩ := u
  simp only [proverAt] at ok few
  have pl : draftPlay (protocol mode) value.kept (Twin.salted O (σ, b, c) (prover z)) ω = { (strat z).play (tossesAt ω Bd.proof) [] [] [] with
      sent := sentAll (treeKeys O) σ ((strat z).play (tossesAt ω Bd.proof) [] [] []).sent } := by
    rw [draftPlay, (salted_copy ..).1, salted_attempt, link ((salted_copy ..).1 ▸ ok.1) ((salted_copy ..).1 ▸ ok.2.1)]; exact play_saltAll ..
  obtain ⟨m1, -, m3⟩ := play_blind (tossesAt ω Bd.proof) [] (given z) (strat z) [] [] [] rfl
  have sends : Sends O ((strat z).play (tossesAt ω Bd.proof) [] [] []) :=
    ⟨play_sent _ _ _ [] [] rfl, regular_sent _ _ _ _ _ [] [] reg.1 nofun, m3 ▸ (reg.2 _).1⟩
  have room := (draft_shut (O := O) ok told (st x) few).1
  have kp := ok.2.2.1
  have perm := draft_perm value.kept (Twin.salted O (σ, b, c) (prover z)) d ω (st x) ok.2.2.2.1
  obtain ⟨new, en, rm⟩ := regular_moves (tossesAt ω Bd.proof) [] (strat z) _ _ [] [] reg.1
  obtain ⟨l, el, once, each⟩ := attempt_asked' ω Bd.proof (showsAt ω Bd.proof (saltsOf (draftPlay (protocol mode) value.kept (Twin.salted O (σ, b, c) (prover z)) ω).sent)) (protocol mode).label
    (draftStatement value.kept (Twin.salted O (σ, b, c) (prover z)) d ω (st x)) (moves := (draftPlay (protocol mode) value.kept (Twin.salted O (σ, b, c) (prover z)) ω).moves) []
    (by rw [pl]; exact (List.nil_append new ▸ en) ▸ rm)
  have el : draftReplay value.kept (Twin.salted O (σ, b, c) (prover z)) d ω (st x) = _ := el
  have sub : ∀ e ∈ draftReplay value.kept (Twin.salted O (σ, b, c) (prover z)) d ω (st x), e.1 ∈ S mode := fun e m =>
    (ok.2.2.2.2.2 (st x)).2.1 e (perm.symm.subset (List.mem_append_right _ (List.mem_append_left _ m)))
  have adr : (l.map (·.1)).Nodup := by
    have := ((perm.map _).nodup_iff.1 (ok.2.2.2.2.2 (st x)).1)
    rw [List.map_append, List.map_append, el, List.map_cons, List.map_map] at this
    exact List.Nodup.of_map Bd.proof (by simpa [Function.comp_def, AtState.entry] using (List.nodup_cons.1 this.of_append_right.of_append_left).2)
  have sts : states (draftPlay (protocol mode) value.kept (Twin.salted O (σ, b, c) (prover z)) ω).moves false ≤ n := by
    rw [pl, ← states_blind]; show states (List.map _ ((strat z).play _ [] [] []).moves) false ≤ n
    rw [m1, states_blind]; exact (reg.2 _).2
  have st_in : ∀ y ∈ l, y.2.1 < n + 1 ∧ Bd.proof (.state y.2.1) ∈ S mode ∧ Bd.proof (.state y.2.1) ∉ cellsOf Bd.proof := fun y m => by
    refine ⟨Nat.lt_succ_of_le ((each y m).2.2.1.trans sts), ?_, fun ⟨_, _, e⟩ => by cases e⟩
    rcases (each y m).2.2.2 with e | e
    · rw [e]; exact sub _ (el ▸ List.mem_cons_self)
    · obtain ⟨y', m', e⟩ := List.mem_map.1 e
      rw [← e]; exact sub (AtState.entry ω Bd.proof y') (el ▸ List.mem_cons_of_mem _ (List.mem_map_of_mem m'))
  rw [pl] at room kp
  have full : ((draftRun mode value.kept (Twin.salted O (σ, b, c) (prover z)) d ω (st x)).2.map (·.2.1)).Perm
      ((draftLayout value prover strat st O N (S mode)).others ((z, b, c, t, d, x), σ, ω) ++ (draftLayout value prover strat st O N (S mode)).asked ((z, b, c, t, d, x), σ, ω) ++
        (draftGrove strat O N (S mode)).fixedIn (List.range O) ((z, b, c, t, d, x), σ, ω) ++
        ((draftLayout (Report := Report) value prover strat st O N (S mode)).wood (z, b, c, t, d, x) (coinsIn _ ω)).joints.map (jointIn ω)) := by
    have tr := treeLogs_split (S := S mode) (N := N) (i := Bd.proof) (play := fun (w : Rest Ω Report X) τ => (strat w.1).play τ [] [] [])
      (kept := fun w τ => ((strat w.1).play τ [] [] []).result.2 = true) ((z, b, c, t, d, x), σ, ω) sends
    have sl := ((tree_split (slotShape (sealLeaves (protocol := protocol) mode d).length) (tl fun l => ω (slotAddr l)) (slotLeaves (sealLeaves (protocol := protocol) mode d))).map (·.2.1))
    rw [List.map_append, List.map_map, List.map_map] at sl
    have sf := slot_fixed (sealLeaves (protocol := protocol) mode d)
    refine (perm.map _).trans ?_
    rw [List.map_append, List.map_append, slots_run, List.map_map, pl]
    refine ((List.Perm.append sl (List.Perm.append_left _ tr))).trans ?_
    simp only [draftLayout, draftGrove, proverAt, el, List.tail_cons, List.map_cons, Wood.joints, List.flatMap_append, List.map_append, List.flatMap_singleton,
      List.map_map, seals_length] at sf ⊢
    rw [show List.map ((fun x : Entry Loc => x.2.1) ∘ fun e : Loc × BitString => (e.1, e.2, (tl fun l => ω (slotAddr l)).get e.1)) _ = _ from sf, ← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil]
    ac_rfl
  have len := full.length_eq
  simp only [List.length_append, List.length_map] at len
  refine ⟨⟨kp, room⟩, proofWood_ok (fun _ _ e => by injection e) sends room (M := (Wood.joints [(slotShape (protocol mode).slots, slotAddr)]).length)
    ⟨by simpa using slotAddr_inj, List.pairwise_singleton .., by simp [slotShape], fun t m l a => ?_, fun t m _ _ l _ => ?_, le_rfl⟩ (fun t m l a => ?_) ?_, by omega, full, fun y m => ?_, fun y m => ?_, fun dup => ?_⟩
  · obtain rfl := List.mem_singleton.1 m
    exact slots_listed value ok l a
  · obtain rfl := List.mem_singleton.1 m
    exact fun ⟨_, _, e⟩ => by cases l <;> cases e
  · obtain rfl := List.mem_singleton.1 m
    cases l <;> nofun
  · simp only [draftLayout, Wood.joints, List.flatMap_append, List.length_append] at len ⊢
    rw [show tossesIn Bd.proof (coinsIn (draftGrove (Report := Report) (X := X) strat O N (S mode)).coins ω) = tossesAt ω Bd.proof from rfl] at len
    omega
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 m
      exact ⟨22, _, by norm_num, by simp, rfl, by rw [owner_other (by norm_num) (by simp [stateUses])]; nofun⟩
    · obtain rfl := List.mem_singleton.1 m
      exact ⟨2, _, by norm_num, by simp, rfl, fun s h => (Option.some.inj ((StateAsk.owner_input (length_littleEndian 32 0) _).symm.trans h)).symm⟩
  · simp only [draftLayout, proverAt, el, List.tail_cons, List.map_map] at m
    obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
    exact ⟨a.2.1, (st_in a ma).1, (st_in a ma).2.1, (st_in a ma).2.2, a.owner⟩
  · simp only [draftLayout, proverAt, el, List.tail_cons, List.map_map] at dup
    obtain ⟨a, ma, a', ma', ne, e⟩ := asked_meet once adr (fun y m => ⟨(each y m).1, (each y m).2.1⟩) dup
    exact ⟨a.2.1, (st_in a ma).1, a'.2.1, (st_in a' ma').1, fun e => ne (by injection e with e; injection e), (st_in a' ma').2.1, (st_in a' ma').2.2, e⟩
end layout

/-! ## The bounds -/

section bounds
variable {Ω X : Type} {S : T.Mode → Finset Bd} {v : BitString → Option Digest} {mode : T.Mode} (value : Value protocol Tape) (law : PMF Ω) (prover : Ω → (protocol mode).Prover)
  (strat : Ω → Strategy (protocol mode).Name ((protocol mode).Outcome × Bool)) (given : Ω → Oracles (protocol mode).Name) (told : Ω → PMF (Told Report)) (pre : ℕ → PMF X)
  (st : X → Bytes × Bytes) {O N n : ℕ} {δ : ℝ≥0∞}

/-- The draws of a draft, as in draft_guess. -/
def draftDraws (S : Finset Bd) (O : ℕ) := law.bind fun z => (saltLaw O (protocol mode).slots).bind fun σ => (told z).bind fun t =>
  (lawOf (drawList (4 * (protocol mode).slots) 32)).bind fun d => (Addr.labLaw S).bind fun ω => (pre (prover z).copy).map fun x => (z, σ, t, d, ω, x)

def restLaw : PMF (Rest Ω Report X) := law.bind fun z => (both (draws (lawOf (drawBytes 40)) (List.range (protocol mode).slots)) (both (draws (lawOf (drawBytes 40)) (List.range (protocol mode).slots))
  (both (told z) (both (lawOf (drawList (4 * (protocol mode).slots) 32)) (pre (prover z).copy))))).map (z, ·)

theorem draws_eq : draftDraws law prover told pre (S mode) O = (Twin.drawn (restLaw law prover told pre) (treeKeys O) (S mode)).map
    fun u => (u.1.1, (u.2.1, u.1.2.1, u.1.2.2.1), u.1.2.2.2.1, u.1.2.2.2.2.1, u.2.2, u.1.2.2.2.2.2) := by
  simp only [draftDraws, restLaw, Twin.drawn, both, saltLaw, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine congrArg _ (funext fun z => ?_)
  iterate 4 (rw [PMF.bind_comm]; refine congrArg _ (funext fun _ => ?_))
  rw [PMF.bind_comm (pre _)]
  exact congrArg _ (funext fun _ => PMF.bind_comm ..)

theorem seals_le {E : Set (ℕ → Bytes)} {ε : ℝ≥0∞} (h : eventProbability (lawOf (drawList (4 * (protocol mode).slots) 32)) E ≤ ε) :
    eventProbability (Twin.drawn (restLaw law prover told pre) (treeKeys O) (S mode)) {u | u.1.2.2.2.2.1 ∈ E} ≤ ε :=
  both_le fun _ => bind_le fun z => by
    rw [event_map]
    exact both_le_fst fun _ => both_le_fst fun _ => both_le_fst fun _ => both_le fun _ => h

/-- The first seal of a slot, from its drawn bytes. -/
def sealFront (s : Bytes) : Bytes := digestBytes (digestIn s 0)

theorem seal_front (d : ℕ → Bytes) {p : ℕ} (lt : p < (protocol mode).slots) : ((sealLeaves (protocol := protocol) mode d).getD p []).take 32 = sealFront (d (4 * p)) := by
  have l : ∀ x : Digest, (digestBytes x).length = 32 := fun x => length_littleEndian _ _
  simp [sealLeaves, lt, List.range_succ, sealAt, l, sealFront]

theorem in_inj {s s' : Bytes} (a : s.length = 32) (b : s'.length = 32) (e : sealFront s = sealFront s') : s = s' :=
  (digest_in a).symm.trans (Eq.trans e (digest_in b))

attribute [irreducible] sealFront

theorem seals_apart (s : ℕ) : eventProbability (lawOf (drawList (4 * s) 32)) {d : ℕ → Bytes | ∃ p < s, ∃ p' < s, p ≠ p' ∧
    sealFront (d (4 * p)) = sealFront (d (4 * p'))} ≤ s * (s * (1 / 2 ^ 256)) := by
  refine event_cover _ s (fun p => {d : ℕ → Bytes | ∃ p' < s, p ≠ p' ∧ sealFront (d (4 * p)) = sealFront (d (4 * p'))}) (fun _ m _ => m) fun p _ => ?_
  refine event_cover _ s (fun p' => {d : ℕ → Bytes | p ≠ p' ∧ sealFront (d (4 * p)) = sealFront (d (4 * p'))}) (fun _ m _ => m) fun p' lt => ?_
  refine drawList_fresh (m := 4 * p') (by omega) fun d u u' a b c c' => ?_
  have ne : 4 * p ≠ 4 * p' := by have := c.1; omega
  simp only [Set.mem_setOf_eq, Function.update_self, Function.update_of_ne ne] at c c'
  exact in_inj a b (c.2.symm.trans c'.2)

/-- What the bounds ask of the first attempts. -/
structure Firsts (O n : ℕ) (δ : ℝ≥0∞) : Prop where
  slots : 0 < (protocol mode).slots
  link : ∀ z, 1 ≤ (prover z).copy → (prover z).copy ≤ (protocol mode).model.copies →
    ((prover z).attempts value.kept.string (value.kept.model.data (prover z).copy) (value.kept.safeguard.data (prover z).copy) false).2 = strat z
  reg : ∀ z, law z ≠ 0 → (strat z).Regular ((given z).map fun o => (o.1, o.2.1)) 0 ∧ ∀ τ, ((strat z).play τ (given z) [] []).sent.length ≤ O ∧
    states ((strat z).play τ (given z) [] []).moves false ≤ n
  new : ∀ τ y b, eventProbability law {z | ((strat z).play τ (given z) [] []).result.2 = true ∧ ((strat z).play τ (given z) [] []).part y = some b} ≤ δ
  apart : ∀ τ y y', y ≠ y' → eventProbability law {z | ((strat z).play τ (given z) [] []).result.2 = true ∧ ((strat z).play τ (given z) [] []).part y ≠ none ∧
    ((strat z).play τ (given z) [] []).part y = ((strat z).play τ (given z) [] []).part y'} ≤ δ

variable {value law prover strat given}

theorem Firsts.grove (h : Firsts value law prover strat given O n δ) :
    (draftGrove strat O N (S mode)).Ok (restLaw law prover told pre) (treeKeys O) (List.range O) (Finset.range O ×ˢ spots N) N δ := by
  have same : ∀ z τ, ((strat z).play τ [] [] []).result = ((strat z).play τ (given z) [] []).result ∧ ((strat z).play τ [] [] []).part = ((strat z).play τ (given z) [] []).part := fun z τ => by
    obtain ⟨-, m2, m3⟩ := play_blind τ [] (given z) (strat z) [] [] [] rfl
    exact ⟨m2, by unfold Play.part; rw [m3]⟩
  refine proofGrove_ok (fun w τ z => ⟨play_sent _ _ _ [] [] rfl, regular_sent _ _ _ _ _ [] [] (h.reg _ (kernel_pos z)).1 nofun,
    (play_blind τ [] (given w.1) (strat w.1) [] [] [] rfl).2.2 ▸ ((h.reg _ (kernel_pos z)).2 _).1⟩) (fun τ y b => ?_) fun τ y y' ne => ?_
  · simp only [(same _ τ).1, (same _ τ).2]
    exact (kernel_fst law _ _).le.trans (h.new τ y b)
  · simp only [(same _ τ).1, (same _ τ).2]
    exact (kernel_fst law _ _).le.trans (h.apart τ y y' ne)

/-- **A given string is rarely an input of a draft.** -/
theorem draft_new (h : Firsts value law prover strat given O n δ) (y : BitString) :
    eventProbability (draftDraws law prover told pre (S mode) O) {(z, σ, _, d, ω, x) | DraftOk S v mode value.kept (Twin.salted O σ (prover z)) d ω ∧
      (draftRun mode value.kept (Twin.salted O σ (prover z)) d ω (st x)).2.length ≤ N ∧ y ∈ (draftRun mode value.kept (Twin.salted O σ (prover z)) d ω (st x)).2.map (·.2.1)} ≤
      (n + O + (protocol mode).slots + 2 : ℕ) / 2 ^ 256 + N / 2 ^ 512 + 3 * O * N * δ := by
  let E : Set (Drawn (Rest Ω Report X) ℕ Bd) := {u | DraftOk S v mode value.kept (proverAt prover O u) u.1.2.2.2.2.1 u.2.2 ∧
    (draftRun mode value.kept (proverAt prover O u) u.1.2.2.2.2.1 u.2.2 (st u.1.2.2.2.2.2)).2.length ≤ N}
  have main := file_new (E := E) (draftLayout value prover strat st O N (S mode)) _ (h.grove told pre) (fun u m nz =>
    draft_laid u.1.2.2.2.1 (h.link _) (h.reg _ (kernel_pos (both_pos nz).1)) m.1 m.2) y
  rw [draws_eq, event_map]
  refine le_trans ((event_support _ fun u _ m => ?_).trans main) ?_
  · exact ⟨⟨m.1, m.2.1⟩, m.2.2⟩
  have others : eventProbability (Twin.drawn (restLaw law prover told pre) (treeKeys O) (S mode)) {u | u ∈ E ∧ y ∈ (draftLayout value prover strat st O N (S mode)).others u} ≤
      (protocol mode).slots * (1 / 2 ^ 256) + (1 : ℕ) / 2 ^ 256 := by
    refine (event_or _ (E := {u | u.1.2.2.2.2.1 ∈ {d : ℕ → Bytes | ∃ p < (protocol mode).slots, (parse y).map (·.2.take 32) = some (sealFront (d (4 * p)))}})
      (E' := {u | u ∈ E ∧ y = HashCore.Hide.Twin2.bits ((nextAsk (protocol mode).label (draftStatement value.kept (proverAt prover O u) u.1.2.2.2.2.1 u.2.2 (st u.1.2.2.2.2.2))).input (littleEndian 32 0))})
      fun u m _ => ?_).trans (add_le_add (seals_le law prover told pre (event_cover _ _ (fun p => {d | (parse y).map (·.2.take 32) = some (sealFront (d (4 * p)))})
        (fun _ m _ => m) fun p lt => drawList_fresh (m := 4 * p) (by omega) fun d s s' a b c c' => ?_)) ?_)
    · rcases List.mem_append.1 m.2 with c | c
      · obtain ⟨p, a, rfl⟩ := List.mem_map.1 c
        exact .inl ⟨p, List.mem_range.1 a, by rw [parse_tagged (by norm_num), Option.map_some, seal_front _ (List.mem_range.1 a)]⟩
      · exact .inr ⟨m.1, List.mem_singleton.1 c⟩
    · simp only [Set.mem_setOf_eq, Function.update_self] at c c'
      exact in_inj a b (Option.some.inj (c.symm.trans c'))
    · rw [drawn_assoc]
      refine labels_new (C := ∅) (fun _ _ _ => slotAddr (below (lowLoc (slotShape (protocol mode).slots)) (protocol mode).slots (Nat.clog 2 (protocol mode).slots) 0)) 1
        (fun w _ => (parse y).map fun q => (q.2.drop (36 + (protocol mode).label.toList.length + (draftHead value.kept (Twin.salted O (w.2, w.1.2.1, w.1.2.2.1) (prover w.1.1)) (st w.1.2.2.2.2.2)).length)).take 32)
        fun w m _ => ⟨0, Nat.one_pos, ?_, nofun, ?_⟩
      · exact slots_listed value m.1.1 _ (below_mem (slotShape (protocol mode).slots) _ 0 le_rfl (width_pos h.slots _))
      · have e := m.2
        simp only [proverAt] at e
        rw [e, nextAsk, StateAsk.input, parse_tagged (by norm_num), Option.map_some, draftStatement, slots_run, seals_length]
        have r := root_below (tl fun l => w.2 (slotAddr l)) (slotShape (protocol mode).slots) h.slots
        rw [get_tl] at r
        rw [show top _ = _ from r]
        refine congrArg some ?_
        simp only [← List.append_assoc]
        rw [List.append_assoc, List.append_assoc, List.drop_left' (by simp [length_littleEndian]; omega)]
        exact List.take_left' (length_littleEndian _ _)
  refine (add_le_add others le_rfl).trans ?_
  have c : ((Finset.range O ×ˢ spots N).card : ℝ≥0∞) ≤ 3 * O * N := by
    rw [Finset.card_product, Finset.card_range]
    exact_mod_cast (Nat.mul_le_mul_left O (card_spots N)).trans_eq (by ring)
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add (add_le_add le_rfl (mul_le_mul' c le_rfl)) le_rfl))).trans_eq ?_
  simp only [List.length_range, div_eq_mul_inv, one_mul]
  push_cast
  ring

/-- **Two inputs of a draft rarely meet.** -/
theorem draft_apart (h : Firsts value law prover strat given O n δ) :
    eventProbability (draftDraws law prover told pre (S mode) O) {(z, σ, _, d, ω, x) | DraftOk S v mode value.kept (Twin.salted O σ (prover z)) d ω ∧
      (draftRun mode value.kept (Twin.salted O σ (prover z)) d ω (st x)).2.length ≤ N ∧ ¬ ((draftRun mode value.kept (Twin.salted O σ (prover z)) d ω (st x)).2.map (·.2.1)).Nodup} ≤
      ((protocol mode).slots * (protocol mode).slots + (n + 1) + (n + 1) * (n + 1) + N * O : ℕ) / 2 ^ 256 + 2 * N * N / 2 ^ 512 + ((3 * O * N).choose 2 : ℕ) * δ := by
  let E : Set (Drawn (Rest Ω Report X) ℕ Bd) := {u | DraftOk S v mode value.kept (proverAt prover O u) u.1.2.2.2.2.1 u.2.2 ∧
    (draftRun mode value.kept (proverAt prover O u) u.1.2.2.2.2.1 u.2.2 (st u.1.2.2.2.2.2)).2.length ≤ N}
  have main := file_apart (E := E) (draftLayout value prover strat st O N (S mode)) _ (h.grove told pre) fun u m nz =>
    draft_laid u.1.2.2.2.1 (h.link _) (h.reg _ (kernel_pos (both_pos nz).1)) m.1 m.2
  rw [draws_eq, event_map]
  refine le_trans ((event_support _ fun u _ m => ?_).trans main) ?_
  · exact ⟨⟨m.1, m.2.1⟩, m.2.2⟩
  have others : eventProbability (Twin.drawn (restLaw law prover told pre) (treeKeys O) (S mode)) {u | u ∈ E ∧ ¬ ((draftLayout value prover strat st O N (S mode)).others u).Nodup} ≤
      (protocol mode).slots * ((protocol mode).slots * (1 / 2 ^ 256)) := by
    refine (event_support _ (F := {u | u.1.2.2.2.2.1 ∈ {d : ℕ → Bytes | ∃ p < (protocol mode).slots, ∃ p' < (protocol mode).slots, p ≠ p' ∧
      sealFront (d (4 * p)) = sealFront (d (4 * p'))}}) fun u _ m => ?_).trans (seals_le law prover told pre (seals_apart _))
    · have dup : ¬ ((List.range (protocol mode).slots).map fun p => HashCore.Hide.Twin2.bits (tagged 22 ((sealLeaves (protocol := protocol) mode u.1.2.2.2.2.1).getD p []))).Nodup := fun nd =>
        m.2 (List.nodup_append.2 ⟨nd, List.nodup_singleton _, fun a ma b mb e => by
          obtain ⟨p, -, rfl⟩ := List.mem_map.1 ma
          rw [List.mem_singleton.1 mb] at e
          exact absurd (tagged_use (by norm_num) (by norm_num) (bits_inj e)).1 (by norm_num)⟩)
      obtain ⟨p, a, p', a', ne, e⟩ := pair_of_dup List.nodup_range dup
      exact ⟨p, List.mem_range.1 a, p', List.mem_range.1 a', ne, by
        rw [← seal_front _ (List.mem_range.1 a), ← seal_front _ (List.mem_range.1 a'), (tagged_use (by norm_num) (by norm_num) (bits_inj e)).2]⟩
  refine (add_le_add others le_rfl).trans ?_
  have c : (((Finset.range O ×ˢ spots N).card.choose 2 : ℕ) : ℝ≥0∞) ≤ ((3 * O * N).choose 2 : ℕ) := by
    rw [Finset.card_product, Finset.card_range]
    exact Nat.cast_le.2 (Nat.choose_le_choose 2 ((Nat.mul_le_mul_left O (card_spots N)).trans_eq (by ring)))
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add (add_le_add le_rfl (mul_le_mul' c le_rfl)) le_rfl)))).trans_eq ?_
  simp only [List.length_range, div_eq_mul_inv, one_mul]
  push_cast
  ring
end bounds

end FlashProve.Compiler.Twin2
