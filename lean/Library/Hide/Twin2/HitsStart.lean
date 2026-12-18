-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/HitsStart.lean: the shut entries of the start (anchors, seals, trees of the one-time proofs) against a guess from all that is shown, the full offline view and the shelf.
About definitions, not programs.
-/
import Hide.Twin2.StartBlind
import Hide.Twin2.HitsDraft
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
variable {Weights Safeguard Verdict : Type}

/-! ## Salts by tree and place -/

def keyTr : HeldKey → Tr × ℕ
  | .anchor p => (.anchor, p)
  | .sealed => (.seal, 0)
  | .proof k p => (.proof k, p)
  | .copy c p => (.copy c, p)

theorem trKey_iff {t p k} : trKey t p = some k ↔ keyTr k = (t, p) := by cases t <;> cases k <;> simp [trKey, keyTr, eq_comm]

theorem trKey_keyTr (k : HeldKey) : trKey (keyTr k).1 (keyTr k).2 = some k := trKey_iff.2 rfl

def saltsFor (σ : Salts2) (s : ℕ) : HeldKey → Bytes := if s = 0 then σ.1 else if s = 1 then σ.2 else fun _ => []
def toSalts (σ : Salts2) (κ : (ℕ × Tr) × ℕ) : Bytes := ((trKey κ.1.2 κ.2).map (saltsFor σ κ.1.1)).getD []
def ofSalts (u : (ℕ × Tr) × ℕ → Bytes) : Salts2 := (fun k => u ((0, (keyTr k).1), (keyTr k).2), fun k => u ((1, (keyTr k).1), (keyTr k).2))
theorem of_to (σ : Salts2) : ofSalts (toSalts σ) = σ := Prod.ext (funext fun k => by simp [ofSalts, toSalts, trKey_keyTr, saltsFor]) (funext fun k => by simp [ofSalts, toSalts, trKey_keyTr, saltsFor])
def treeKeysOf (keys : List HeldKey) : List ((ℕ × Tr) × ℕ) := keys.flatMap fun k => [((0, (keyTr k).1), (keyTr k).2), ((1, (keyTr k).1), (keyTr k).2)]

theorem stable_map {G G' : Type} {q : PMF G} {r : G → PMF G} (h : Stable q r) (g : G → G') {r' : G' → PMF G'} (e : ∀ x, (r x).map g = r' (g x)) : Stable (q.map g) r' := fun f => by
  simp only [tsum_map, ← e]; exact h _

attribute [-instance] instDecidableEqProd in
theorem salts_stable (keys : List HeldKey) : ∀ κ ∈ treeKeysOf keys, Stable ((saltsLaw keys).map toSalts) (redraw (lawOf (drawBytes 32)) κ) ∧
    ∀ u, ((saltsLaw keys).map toSalts) u ≠ 0 → (u κ).length = 32 := fun κ m => by
  obtain ⟨k, hk, m⟩ := List.mem_flatMap.1 m
  have up : ∀ (σ σ' : Salts2) s x, (∀ s' k', saltsFor σ' s' k' = if s' = s ∧ k' = k then x else saltsFor σ s' k') → toSalts σ' = Function.update (toSalts σ) ((s, (keyTr k).1), (keyTr k).2) x := fun σ σ' s x h => by
    funext ⟨⟨s', t⟩, p⟩
    by_cases e : ((s', t), p) = ((s, (keyTr k).1), (keyTr k).2)
    · rw [e, Function.update_self]; simp [toSalts, trKey_keyTr, h]
    · rw [Function.update_of_ne e]
      cases q : trKey t p with
      | none => simp [toSalts, q]
      | some k' => simp only [toSalts, q, Option.map_some, Option.getD_some, h]; exact if_neg fun ⟨a, b⟩ => e (by rw [← b, trKey_iff.1 q, a])
  have len : ∀ s, s = 0 ∨ s = 1 → ∀ u, ((saltsLaw keys).map toSalts) u ≠ 0 → (u ((s, (keyTr k).1), (keyTr k).2)).length = 32 := fun s hs u z => by
    obtain ⟨σ, w, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show u ∈ PMF.support _ from z)
    replace z := both_ne (p := draws (lawOf (drawBytes 32)) keys) (q := draws (lawOf (drawBytes 32)) keys) w
    rcases hs with rfl | rfl <;> simp only [toSalts, trKey_keyTr, Option.map_some, Option.getD_some, saltsFor]
    exacts [drawBytes_length (draws_mem hk z.1), drawBytes_length (draws_mem hk z.2)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · refine ⟨stable_map ((draws_stable _ hk).fst _) _ fun σ => ?_, len 0 (.inl rfl)⟩
    simp only [redraw, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun x => up σ (Function.update σ.1 k x, σ.2) 0 x fun s' k' => by
      rcases s' with _ | _ | s' <;> by_cases e : k' = k <;> simp [saltsFor, e])
  · refine ⟨stable_map (Stable.snd _ (draws_stable _ hk)) _ fun σ => ?_, len 1 (.inr rfl)⟩
    simp only [redraw, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun x => up σ (σ.1, Function.update σ.2 k x) 1 x fun s' k' => by
      rcases s' with _ | _ | s' <;> by_cases e : k' = k <;> simp [saltsFor, e])

/-! ## Both commitments -/

section
variable (protocol : Protocol Weights Safeguard Verdict)

def partAt (s : ℕ) : Option (Σ Secret : Type, Committed protocol.Name Secret) := if s = 0 then some ⟨_, protocol.model⟩ else if s = 1 then protocol.safeguard.map (⟨_, ·⟩) else none
def hashAt (hashes : Bytes × Bytes) (s : ℕ) : Bytes := if s = 0 then hashes.1 else hashes.2

/-- What the offline view tells of each tree. -/
def startPub (o : List (Offline protocol.Name)) (t : ℕ × Tr) : Option (TreeShape × Finset ℕ) := (partAt protocol t.1).bind fun p => (o[t.1]?).bind fun y => trPub (infoOf p.2) y.moves t.2

variable {protocol}

theorem partAt_lt {s p} (h : p ∈ partAt protocol s) : (s = 0 ∨ s = 1) ∧ anchorShapes protocol s = p.2.anchor.2 := by
  unfold partAt at h
  split_ifs at h with a b
  · cases h; exact ⟨.inl a, if_pos a⟩
  · obtain ⟨part, e, rfl⟩ := Option.mem_map.1 h
    exact ⟨.inr b, by rw [anchorShapes, if_neg a, Option.mem_def.1 e]; rfl⟩
  · cases h

theorem like_at (committers : protocol.Committers) (string coins) {s h} (m : (committers.held string coins)[s]? = some h) : ∃ p ∈ partAt protocol s, Like p.2 h := by
  obtain ⟨model, safeguard⟩ := committers
  unfold partAt
  simp only [Protocol.Committers.held] at m
  revert safeguard
  generalize protocol.safeguard = guard
  intro safeguard m
  rcases s with _ | _ | s <;> cases guard <;> simp [Option.pelim] at m
  all_goals subst m; exact ⟨_, rfl, like_held ..⟩

theorem both_log (ω : At → Digest) (helds hashes) : (labRun ω (bothHeld protocol helds hashes)).2 =
    [0, 1].flatMap fun s => (partAt protocol s).elim [] fun p => (helds[s]?).elim [] fun H => (labRun ω (heldA s p.2 (hashAt hashes s) H)).2 := by
  simp only [bothHeld, labRun_bind, labRun_pure, partAt, hashAt, List.flatMap_cons, List.flatMap_nil, List.append_nil, if_true, one_ne_zero, if_false, Option.elim_some]
  cases helds[0]? <;> cases helds[1]? <;> cases protocol.safeguard <;> rfl

theorem elim_congr.{u} {X : Type u} {Y : Type} (x : Option X) (d : Y) (f g : X → Y) (e : ∀ y, x = some y → f y = g y) : x.elim d f = x.elim d g := by cases x; exacts [rfl, e _ rfl]

theorem both_congr (string) {ω ω' σ σ'} (o : List (Offline protocol.Name)) (hashes) (h : ∀ s, ∀ p ∈ partAt protocol s, ∀ y ∈ o[s]?,
      shownBare ω s p.2 (hashAt hashes s) (saltsFor σ s) y = shownBare ω' s p.2 (hashAt hashes s) (saltsFor σ' s) y ∧ shownNow ω s p.2 (hashAt hashes s) (saltsFor σ s) y = shownNow ω' s p.2 (hashAt hashes s) (saltsFor σ' s) y) :
    keptJ protocol string ω σ o hashes = keptJ protocol string ω' σ' o hashes ∧ nowJ protocol ω σ o hashes = nowJ protocol ω' σ' o hashes := by
  have a := h 0 _ rfl
  have b := fun part (e : protocol.safeguard = some part) => h 1 ⟨_, part⟩ (by simp [partAt, e])
  simp only [hashAt, saltsFor, if_true, one_ne_zero, if_false, Option.mem_def] at a b
  have one := @elim_congr.{0}
  have one' := @elim_congr.{1}
  unfold keptJ nowJ
  exact ⟨congrArg _ (congrArg₂ (Kept.mk · · string hashes.1) (one _ _ _ _ fun y e => (a y e).1) (one' _ _ _ _ fun part z => one _ _ _ _ fun y e => (b part z y e).1)),
    congrArg₂ _ (one _ _ _ _ fun y e => (a y e).2) (one' _ _ _ _ fun part z => one _ _ _ _ fun y e => (b part z y e).2)⟩

/-- **What the start shows is blind** to a salt or a label that the view leaves shut. -/
theorem start_blind (string) (o : List (Offline protocol.Name)) (hashes) {ω ω' : At → Digest} {u u' : (ℕ × Tr) × ℕ → Bytes}
    (lab : ∀ a, shownBy trAddr (startPub protocol o) (.inr a) → ω' a = ω a) (salt : ∀ κ, shownBy trAddr (startPub protocol o) (.inl κ) → u' κ = u κ) :
    let f ω u := (shelfOf ω (ofSalts u) (keptJ protocol string ω (ofSalts u) (cutAt (fun _ _ => ∅) o) hashes), nowJ protocol ω (ofSalts u) (cutAt (fun _ _ => ∅) o) hashes)
    f ω' u' = f ω u := by
  have sealed : ∀ t, ∀ y ∈ startPub protocol o t, t.2 = .seal → ∀ l ∈ addrs y.1, HashCore.Hide.Twin2.Seen y.1 y.2 l := fun ⟨s, t⟩ y hy e l m => by
    cases e
    simp only [startPub, Option.mem_def, Option.bind_eq_some_iff, trPub, Option.some.injEq] at hy
    obtain ⟨p, -, z, -, rfl⟩ := hy
    have : l = .leaf 0 := by simpa [addrs, TL.log, infoOf, Committed.sealShape, TreeShape.InFours, lowWidth, TL.leafEntries] using m
    exact .inl ⟨0, 0, .inl (by simp [infoOf, Committed.sealShape, TreeShape.InFours, lowWidth]), by simp [this, src, HashCore.Hide.Twin2.locOf, infoOf, Committed.sealShape, TreeShape.InFours]⟩
  have key := both_congr string (ω := ω') (ω' := ω) (σ := ofSalts u') (σ' := ofSalts u) (cutAt (fun _ _ => ∅) o) hashes fun s p hp y hy => by
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ o[s]?, z.at (fun _ => ∅) = y := by simpa [cutAt, List.getElem?_zipIdx, Function.comp_def] using hy
    have pub : ∀ t, startPub protocol o (s, t) = trPub (infoOf p.2) z.moves t := fun t => by simp only [startPub, Option.mem_def.1 hp, Option.mem_def.1 hz, Option.bind_some]
    refine shown_congr s p.2 _ _ (fun a sa x x' => (lab a fun ⟨⟨s', t⟩, y, hy, l, m, e, no⟩ => ?_).symm) (fun t y hy l sn => lab _ fun ⟨t', y', hy', l', _, e, no⟩ => ?_) fun t y hy _ q hq k hk => ?_
    · obtain rfl : s' = s := (whose_tr (s', t) l).symm.trans (e ▸ sa)
      cases t with
      | anchor => exact x l e
      | «seal» => exact no (sealed _ y hy rfl l m)
      | proof k => exact x' k l e
      | copy => rw [pub] at hy; cases hy
    · obtain ⟨rfl, rfl⟩ := trAddr_inj e
      rw [pub] at hy'; cases Option.mem_unique hy hy'; exact no sn
    · have := salt ((s, t), q) fun y' hy' => by rw [pub] at hy'; cases Option.mem_unique hy hy'; exact .inl hq
      rcases (partAt_lt hp).1 with rfl | rfl <;> simpa [saltsFor, ofSalts, trKey_iff.1 hk] using this
  intro f
  simp only [f, key.1, key.2, shelfOf]
  refine congrArg (·, _) (congrArg₂ _ (funext fun a => ?_) (funext₃ fun s c p => ?_))
  · cases a with
    | copy s c a => exact lab _ fun ⟨⟨_, t⟩, y, hy, l, _, e, _⟩ => by cases t <;> cases e; simp [startPub, trPub] at hy
    | _ => rfl
  · split_ifs <;> exact salt _ fun y hy => by simp [startPub, trPub, keyTr] at hy

theorem coins_blind (o : List (Offline protocol.Name)) {ω ω' : At → Digest} (lab : ∀ a, shownBy trAddr (startPub protocol o) (.inr a) → ω' a = ω a) :
    coinsOf (anchorShapes protocol) ω' = coinsOf (anchorShapes protocol) ω := funext fun s => by
  have a : ω' (.sample s (.cell 0 0)) = ω (.sample s (.cell 0 0)) := lab _ fun ⟨⟨_, t⟩, _, _, l, _, e, _⟩ => by cases t <;> cases e
  have b : ∀ a b, ω' (.proof s false (.cell a b)) = ω (.proof s false (.cell a b)) := fun a b => lab _ fun ⟨⟨_, t⟩, _, _, l, _, e, _⟩ => by cases t <;> cases l <;> cases e
  suffices c : (TL.of ω' (At.anchor s) 0).root (anchorShapes protocol s) = (TL.of ω (At.anchor s) 0).root (anchorShapes protocol s) by simp only [coinsOf, a, b, c]
  refine @TL.root_seen _ _ _ (((startPub protocol o (s, .anchor)).map (·.2)).getD ∅) fun l' sn => (TL.at_of ..).trans ((lab _ fun ⟨t, y, hy, l, _, e, no⟩ => ?_).trans (TL.at_of ..).symm)
  obtain ⟨q, rfl⟩ := trAddr_inj (t := (s, .anchor)) e
  subst q
  rw [Option.mem_def.1 hy] at sn
  simp only [startPub, Option.mem_def, Option.bind_eq_some_iff, trPub, Option.some.injEq] at hy
  obtain ⟨p, hp, z, -, rfl⟩ := hy
  exact no ((partAt_lt hp).2 ▸ sn)

end

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}

/-- **No guess from what the start shows, the full offline view and the shelf meets an input of the class shut**, but for the error. pre stands for the hashes of the public files. -/
theorem start_guess {X : Type} {honest : Honest protocol Secrets Tape Report} {leak admits bounds sizes} (hides : honest.Hides leak admits bounds) (small : honest.Small admits sizes)
    {secrets string} (starts : honest.Starts secrets string) {keys} (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (S : Finset At) (pre : PMF X) (hs : X → Bytes × Bytes) (N : ℕ)
    (guess : X × Object honest × Shelf × Set (BitString × Digest) → BitString) :
    eventProbability ((labLaw S).bind fun ω => (lawOf honest.sample).bind fun r => (saltsLaw keys).bind fun σ => pre.map fun x => (ω, r, σ, x))
      {(ω, r, σ, x) | let H := saltBoth honest keys σ (heldOf honest secrets string ω r); let file := startFiledV honest string ω H (hs x); let log := file.result.2.2.log
        startOk honest ω H.1 ∧ log.length ≤ N ∧ (∀ e ∈ log, e.1 ∈ S) ∧ ∃ e ∈ log, classOf honest ω H.1 e.1 = .shut ∧
          e.2.1 = guess (x, honest.offline honest.first secrets string (coinsAt honest ω) r, shelfOf ω σ (noTrees file.result.2.2.kept), {y | y ∈ file.now})} ≤
      2 * (sizes.oracles + 2) / 2 ^ 256 + N / 2 ^ 512 + 6 * sizes.oracles * N * bounds.guess := by
  let P := protocol honest.first
  let held ω r := honest.held honest.first secrets string (coinsAt honest ω) r
  let off ω r : Object honest := honest.offline honest.first secrets string (coinsAt honest ω) r
  let τ (ω : At → Digest) s := tossesAt ω (At.proof s false)
  let one := insert Tr.anchor (insert Tr.seal ((Finset.range sizes.oracles).image Tr.proof))
  let trees := Finset.range 2 ×ˢ one
  let pos : Finset ((ℕ × Tr) × ℕ × ℕ) := (Finset.range 2 ×ˢ Finset.range sizes.oracles ×ˢ spots N).image fun y => ((y.1, .proof y.2.1), y.2.2)
  let room (o : Object honest) : Prop := ∑ t ∈ trees, ((startPub P o t).elim 0 fun y => (addrs y.1).length) ≤ N ∧ ∀ t, ∀ y ∈ startPub P o t, ∀ a ∈ addrs y.1, trAddr t a ∈ S
  let F : Forest (T.Randomness × X) (ℕ × Tr) At (Object honest × X) (X × Object honest × Shelf × Entries) :=
    ⟨trAddr, fun v ω => (off ω v.1, v.2), fun v ω => honest.KeptOffline honest.first secrets string (coinsAt honest ω) v.1 ∧ room (off ω v.1),
      fun v ω t p => ((held ω v.1)[t.1]?).elim [] fun h => (trLeaves h (τ ω t.1) t.2 p).2, fun o => startPub P o.1, fun z => (z.1.2, off z.2.2 z.1.1,
        shelfOf z.2.2 (ofSalts z.2.1) (keptJ P string z.2.2 (ofSalts z.2.1) (cutAt (fun _ _ => ∅) (off z.2.2 z.1.1)) (hs z.1.2)), nowJ P z.2.2 (ofSalts z.2.1) (cutAt (fun _ _ => ∅) (off z.2.2 z.1.1)) (hs z.1.2))⟩
  have get : ∀ ω r s, (off ω r)[s]? = ((held ω r)[s]?).map fun h : Held P.Name => h.offline (τ ω s) := fun ω r s => by
    refine (List.getElem?_map ..).trans ?_
    rw [List.getElem?_zipIdx, Option.map_map, Nat.zero_add]; rfl
  have tree : ∀ ω r t, ∀ y ∈ startPub P (off ω r) t, ∃ h ∈ (held ω r)[t.1]?, ∃ p ∈ partAt P t.1, Like p.2 h ∧ y ∈ trPub (infoOf p.2) (h.play (τ ω t.1)).moves t.2 := fun ω r t y hy => by
    simp only [startPub, get, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨p, hp, _, ⟨h, hh, rfl⟩, hy⟩ := hy
    obtain ⟨p', hp', like⟩ := like_at _ _ _ hh
    cases Option.mem_unique hp' hp
    exact ⟨h, hh, p, hp, like, hy⟩
  have facts : ∀ ω, ∀ r ∈ (lawOf honest.sample).support, ∀ t, ∀ y ∈ startPub P (off ω r) t, ∃ h ∈ (held ω r)[t.1]?, (t.1 = 0 ∨ t.1 = 1) ∧ (y.1.leaves ≤ 2 ^ 40 ∧ ∀ n, y.1.rule = .parts n → 2 ≤ n) ∧
      (∀ q < y.1.leaves, ∃ k ∈ keys, keyTr k = (t.2, q)) ∧ (y.1.rule.saltLength ≠ 0 ∨ ∃ k < sizes.oracles, t.2 = .proof k ∧ ∃ o ∈ (h.play (τ ω t.1)).sent[k]?,
        y = (o.2.1, FlashProve.Compiler.opened (h.play (τ ω t.1)).moves o.1) ∧ o.2.1.Carries o.2.2) := fun ω r nz ⟨s, t⟩ y hy => by
    obtain ⟨h, hh, p, hp, like, hy⟩ := tree ω r _ y hy
    obtain ⟨sm, sa, ss, -⟩ := (small.offline secrets string (coinsAt honest ω) starts r nz).2 h (List.mem_of_getElem? hh)
    refine ⟨h, hh, (partAt_lt hp).1, ?_⟩
    cases t with
    | anchor => cases hy; rw [like.anchor] at sa; exact ⟨⟨sa.2.2.2.1, sa.2.2.2.2.1⟩, fun q lt => ⟨_, covers.anchor q (lt.trans_le sa.2.2.2.1), rfl⟩, .inl sa.1⟩
    | «seal» =>
      cases hy; rw [like.sealed] at ss
      exact ⟨⟨ss.2.2.2.1, ss.2.2.2.2.1⟩, fun q lt => ⟨_, covers.sealed, by rw [show q = 0 from Nat.lt_one_iff.1 lt]; rfl⟩, .inl ss.1⟩
    | proof k =>
      obtain ⟨o, ho, rfl⟩ := pubOf_play hy
      have c := regular_sent _ _ _ _ _ [] [] sm.2.1 nofun o (List.mem_of_getElem? ho)
      have lt := (List.getElem?_eq_some_iff.1 ho).1.trans_le (sm.2.2 _).2.2
      exact ⟨⟨c.2.1, c.2.2.1⟩, fun q b => ⟨_, covers.proof k lt q (b.trans_le c.2.1), rfl⟩, .inr ⟨k, lt, rfl, o, ho, rfl, c⟩⟩
    | copy => cases hy
  have bare : ∀ {y : TreeShape × Finset ℕ} {c q j part}, Twin.Bare y c q j part → y.1.rule.saltLength = 0 := fun b => by
    rcases b.2.2 with ⟨r, -⟩ | ⟨_, r, -⟩ <;> rw [r] <;> rfl
  have blind : ∀ v ω ω', (∀ a, shownBy trAddr (startPub P (off ω v.1)) (.inr a) → ω' a = ω a) →
      (F.kept v ω → F.kept v ω' ∧ F.view v ω' = F.view v ω) ∧ ∀ u, F.out (v, u, ω') = F.out (v, u, ω) := fun v ω ω' h => by
    have c : coinsAt honest ω' = coinsAt honest ω := coins_blind _ h
    have := fun u => start_blind string _ (hs v.2) (u := u) h fun _ _ => rfl
    dsimp only [F, off] at this ⊢
    rw [c]
    exact ⟨fun k => ⟨k, rfl⟩, fun u => congrArg (fun x => (v.2, off ω v.1, x)) (this u)⟩
  have ok : F.Ok (both (lawOf honest.sample) pre) (treeKeysOf keys) S trees pos N bounds.guess :=
    { inj := fun _ _ _ e => (trAddr_inj e).2
      apart := fun v ω a d k un => (blind v ω _ fun a' sh => dif_neg fun e : a' = a => un (e ▸ sh)).1 k
      salt := fun v u ω κ s _ un => congrArg (fun x => (v.2, off ω v.1, x)) (start_blind string _ _ (fun _ _ => rfl) fun κ' sh => dif_neg fun e : κ' = κ => un (e ▸ sh))
      label := fun v u ω a d _ un => (blind v ω _ fun a' sh => dif_neg fun e : a' = a => un (e ▸ sh)).2 u
      reads := fun v v' u ω _ _ e => by simp only [F, Prod.mk.injEq] at e ⊢; rw [e.1, e.2]; exact ⟨rfl, rfl, rfl, rfl⟩
      few := fun v ω _ k => k.2.1
      form := fun v ω z k t y hy => by
        obtain ⟨h, hh, st, a, b, c⟩ := facts ω v.1 (both_ne z).1 t y hy
        refine ⟨a, fun q lt _ => ?_, k.2.2 t y hy, fun q j part w => ?_⟩
        · obtain ⟨key, m, e⟩ := b q lt
          refine List.mem_flatMap.2 ⟨key, m, ?_⟩
          obtain ⟨s, t⟩ := t
          rcases st with rfl | rfl <;> simp [e]
        · obtain ⟨n, lt, e, o, -, rfl, cr⟩ := c.resolve_left (not_not.2 (bare w))
          have mem : t ∈ trees := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), by simp [one, e, lt]⟩
          refine Finset.mem_image.2 ⟨(t.1, n, q, j), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_product.2 ⟨Finset.mem_range.2 lt, bare_spots cr.1 ?_ w⟩⟩, by rw [← e]⟩
          refine le_trans ?_ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) mem).trans k.2.1)
          rw [show startPub P _ t = _ from hy]; rfl
      shut := fun ω t q j g => by
        let k := match t.2 with | .proof k => k | _ => 0
        refine le_trans (event_mono fun v nz ⟨a, y, hy, w⟩ => ?_) (guess_kernel (k := fun _ => pre) (view := off ω) (E := fun r b => honest.KeptOffline honest.first secrets string (coinsAt honest ω) r ∧
          ¬ (∃ one ∈ ((held ω r)[t.1]?).map (Held.play · (τ ω t.1)), Play.Opens one (k, q, j)) ∧ (((held ω r)[t.1]?).map (Held.play · (τ ω t.1))).bind (Play.part · (k, q, j)) = some b)
          (fun g => (hides.leavesOffline secrets string (coinsAt honest ω) starts).shut (t.1, k, q, j) g) (fun _ => pre) (fun _ _ _ _ => rfl) fun o x => g (o, x))
        obtain ⟨h, hh, -, -, -, c⟩ := facts ω v.1 (both_ne nz).1 t y hy
        obtain ⟨n, -, e, o, ho, rfl, cr⟩ := c.resolve_left (not_not.2 (bare w))
        obtain rfl : k = n := by simp only [k, e]
        have w' := (show F.content v ω t = contentOf (h.play (τ ω t.1)) k from funext fun p => by
          simp only [F, Option.mem_def.1 hh, Option.elim_some, e, trLeaves, contentOf, Option.mem_def.1 ho, Option.map_some, Option.getD_some]) ▸ w
        simp only [Set.mem_ofPred_eq, Option.mem_def.1 hh, Option.map_some, Option.bind_some, Option.mem_def, Option.some.injEq, exists_eq_left']
        exact ⟨a.1, (bare_part ho cr w').2, (bare_part ho cr w').1⟩ }
  have law : ((labLaw S).bind fun ω => (lawOf honest.sample).bind fun r => (saltsLaw keys).bind fun σ => pre.map fun x => (ω, r, σ, x)) =
      (both (both (lawOf honest.sample) pre) (both (saltsLaw keys) (labLaw S))).map fun z => (z.2.2, z.1.1, z.2.1, z.1.2) := by
    simp only [both, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun r => ?_)
    rw [PMF.bind_comm, PMF.bind_comm pre]
    exact congrArg _ (funext fun σ => PMF.bind_comm ..)
  have law' : both (both (lawOf honest.sample) pre) (both ((saltsLaw keys).map toSalts) (labLaw S)) =
      (both (both (lawOf honest.sample) pre) (both (saltsLaw keys) (labLaw S))).map fun z => (z.1, toSalts z.2.1, z.2.2) := by
    simp only [both, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine le_trans ?_ ((ok.guess' (salts_stable keys) fun (x, o, s, now) => guess (x, o, s, {y | y ∈ now})).trans ?_)
  · rw [law, law', event_map, event_map]
    refine event_mono fun z nz hE => ?_
    obtain ⟨⟨r, x⟩, σ, ω⟩ := z
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hE ⊢
    obtain ⟨played, few, inside, e, he, cls, y⟩ := hE
    have nz : r ∈ (lawOf honest.sample).support := (both_ne (both_ne nz).1).1
    have fit := fit_of honest string secrets small starts nz (coinsAt honest ω)
    obtain ⟨kept, files, now, -⟩ := both_shown P string ω σ (hs x) (honest.committers honest.first secrets r) covers fit played
    set H := (saltBoth honest keys σ (heldOf honest secrets string ω r)).1
    have at_ : ∀ s h p, (held ω r)[s]? = some h → p ∈ partAt P s → Like p.2 h → H[s]? = some (saltHeld keys (saltsFor σ s) h.trim) ∧ Like p.2 (saltHeld keys (saltsFor σ s) h.trim) ∧
        (heldPlay ω s (saltHeld keys (saltsFor σ s) h.trim)).moves = (h.play (τ ω s)).moves ∧
        (labRun ω (heldA s p.2 (hashAt (hs x) s) (saltHeld keys (saltsFor σ s) h.trim))).2.Perm (heldLog ω s p.2 (hashAt (hs x) s) (saltHeld keys (saltsFor σ s) h.trim)) := fun s h p hh hp like => by
      have e : H[s]? = some (saltHeld keys (saltsFor σ s) h.trim) := by
        rcases (partAt_lt hp).1 with rfl | rfl <;> simp [H, saltBoth, heldOf, saltsFor, show (honest.held _ _ _ _ _)[_]? = _ from hh]
      have pl := played (_, s) (List.mem_zipIdx_iff_getElem?.2 e)
      exact ⟨e, Like.salt _ like.trim, by rw [heldPlay, play_saltHeld, play_trim (fit h (List.mem_of_getElem? hh)).regular], (held_replay ω s _ (Like.salt _ like.trim) pl.finds pl.kept).2⟩
    have log : (startFiledV honest string ω (saltBoth honest keys σ (heldOf honest secrets string ω r)) (hs x)).result.2.2.log = _ := both_log (protocol := P) ω H (hs x)
    dsimp only at few inside he
    rw [log] at few inside he
    have pub : ∀ s h p, (held ω r)[s]? = some h → p ∈ partAt P s → ∀ t, startPub P (off ω r) (s, t) = trPub (infoOf p.2) (h.play (τ ω s)).moves t := fun s h p hh hp t => by
      simp only [startPub, get, hh, Option.mem_def.1 hp, Option.map_some, Option.bind_some]; rfl
    refine ⟨⟨kept, le_trans ?_ few, fun ⟨s, t⟩ z hz a ha => ?_⟩, ?_⟩
    · rw [Finset.sum_product, List.length_flatMap, show Finset.range 2 = [0, 1].toFinset from rfl, List.sum_toFinset _ (by decide)]
      refine List.sum_le_sum fun s _ => ?_
      cases hh : (held ω r)[s]? with
      | none => simp [startPub, get, hh]
      | some h =>
        obtain ⟨p, hp, like⟩ := like_at _ _ _ hh
        obtain ⟨a, -, c, d⟩ := at_ s h p hh hp like
        rw [show partAt P s = some p from hp, a, Option.elim_some, Option.elim_some, d.length_eq]
        simp only [pub s h p hh hp, ← c]
        exact trees_length _
    · obtain ⟨h, hh, p, hp, like, hz⟩ := tree ω r _ z hz
      obtain ⟨b, -, c, d⟩ := at_ s h p hh hp like
      obtain ⟨e', m, rfl⟩ := List.mem_map.1 (log_addrs (tl fun l => ω (trAddr (s, t) l)) z.1 (trLeaves (saltHeld keys (saltsFor σ s) h.trim) (τ ω s) t) ▸ ha)
      refine inside (_, e'.2) (List.mem_flatMap.2 ⟨s, by rcases (partAt_lt hp).1 with rfl | rfl <;> simp, ?_⟩)
      simp only [Option.mem_def.1 hp, b, Option.elim_some]
      exact d.symm.subset (tree_in t (c ▸ hz) e' m)
    · obtain ⟨s, -, he⟩ := List.mem_flatMap.1 he
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun n : partAt P s = none => by simp [n] at he
      obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 fun n : (held ω r)[s]? = none => by
        have : H[s]? = none := by simpa [H, saltBoth, heldOf] using n
        simp [hp, this] at he
      obtain ⟨p', hp', like⟩ := like_at _ _ _ hh
      cases Option.mem_unique hp' hp
      obtain ⟨a, b, c, d⟩ := at_ s h p hh hp like
      simp only [hp, a, Option.elim_some] at he
      obtain ⟨t, z, hz, e', m, q⟩ := held_shut b (helds := (H[·]?)) a (d.subset he) cls
      have hz' : z ∈ startPub P (off ω r) (s, t) := by rw [pub s h p hh hp, ← c]; exact hz
      obtain ⟨h', hh', st, -, ky, -⟩ := facts ω r nz _ z hz'
      cases Option.mem_unique hh' hh
      refine ⟨(s, t), Finset.mem_product.2 ⟨Finset.mem_range.2 (by rcases st with (e | e) <;> simp_all), ?_⟩, z, hz', e', ?_, ?_⟩
      · cases t with
        | proof k =>
          obtain ⟨o, ho, -⟩ := pubOf_play (c ▸ hz)
          simpa [one] using (List.getElem?_eq_some_iff.1 ho).1.trans_le ((fit h (List.mem_of_getElem? hh)).few _)
        | copy => cases hz
        | _ => simp [one]
      · rw [shutOf, TL.shut, log_salts _ _ (leaf' := trLeaves (saltHeld keys (saltsFor σ s) h.trim) (τ ω s) t) fun q lt => ?_]
        · exact m
        obtain ⟨key, mk, ek⟩ := ky q lt
        simp only [F, hh, Option.elim_some, toSalts, trKey_iff.2 ek, Option.map_some, Option.getD_some]
        cases t with
        | anchor =>
          cases hz
          obtain rfl : key = .anchor q := by cases key <;> cases ek; rfl
          have sh : h.anchor.2.1 = p.2.anchor.2 := congrArg (·.2.1) like.anchor
          have lt : q < p.2.anchor.2.leaves := lt
          simp only [trLeaves, saltHeld, saltedAt, Held.trim, sh, lt, mk, if_true, true_and, and_true]
          exact ⟨by split_ifs <;> rfl, fun w => by rw [if_pos (by exact w)]⟩
        | «seal» =>
          obtain rfl : key = .sealed := by cases key <;> cases ek; rfl
          simp only [trLeaves, saltHeld, mk, if_true, Held.trim, implies_true, and_self]
        | proof k =>
          obtain rfl : key = .proof k q := by cases key <;> cases ek; rfl
          obtain ⟨o, ho, rfl⟩ := pubOf_play (c ▸ hz)
          have mp : (k, q) ∈ proofKeys keys := List.mem_filterMap.2 ⟨_, mk, rfl⟩
          have lt : q < o.2.1.leaves := lt
          simp only [trLeaves, play_saltHeld, play_trim (fit h (List.mem_of_getElem? hh)).regular, sentAll_get, show (h.play (τ ω s)).sent[k]? = some o from ho, Option.map_some, Option.getD_some,
            saltsAt, mp, lt, true_and, and_true]
          exact ⟨by split_ifs <;> rfl, fun w => by rw [if_pos (by exact w)]⟩
        | copy => cases hz
      · refine (congrArg Prod.fst q).trans (y.trans (congrArg guess ?_))
        simp only [of_to]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg (shelfOf ω σ) files) (Set.ext fun _ => now.mem_iff)))
  · gcongr
    · have : trees.card ≤ 2 * (sizes.oracles + 2) := by
        rw [Finset.card_product, Finset.card_range]
        exact Nat.mul_le_mul_left 2 ((Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (Nat.succ_le_succ (Finset.card_image_le.trans_eq (Finset.card_range _))))))
      exact_mod_cast this
    · have : pos.card ≤ 6 * sizes.oracles * N := Finset.card_image_le.trans (by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
        exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (card_spots N))).trans_eq (by ring))
      exact_mod_cast this

end FlashProve.Compiler.Twin2
