-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedKeyed.lean: batches over KL/KeyedNotion with a simulator for each list of earlier queries, and the steps that carry games on digests, hiding after given answers and one request at each place. No protocol is named. -/
import KL.ArchBatchMoved
import KL.ArchBatchTries
import KL.ArchBatchWrap
import KL.ArchPickedAll
import KL.PickedSharedFalls
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Picked
open FlashProve FlashProve.Compiler VerifiableInference Counted KL.AnyFiles
/-- A short check that passes only where the hash function shows a collision. -/
def Forged (v : ℕ) : Type := {c : Check Unit // Few c v Any ∧ ∀ X h H qs, HashCore.Game.Good X H → Check.Does h c () qs → ¬Logged h H qs}
def Forged.Passes {v} (h : Hash) (c : Forged v) : Prop := Check.at (endRule.on h) c.1 = some ()
instance {v} : Inhabited (Forged v) := ⟨⟨failure, failC, fun _ _ _ _ _ k => nomatch k.1⟩⟩
theorem forgedGame {t v : ℕ} : Game (8 + t) (fun h _ _ (c : Forged v) => c.Passes h) fun _ n => collisionErrorAt (10 + t) (n + v) + 1 / 2 ^ 250 := by
  refine (game_at (Name := ℕ) ⟨AnyFiles.places fun _ => [], 0, fun _ _ => ⟨Unit, ⊤, .reject, [], []⟩, fun _ _ _ => rfl⟩ (k := 10) (t := t) (fun _ => le_rfl) (Fine := fun _ => True) (string := 0) (B := 0) (by simp)
    (answer := fun c : Forged v => c.1.run) (ruled := fun c => c.1.run.underRule endRule) (bad := fun _ _ _ r => r = some ()) (fun c => FewAlg.queryBound c.2.1) (fun h x e => by rw [evaluate_underRule, e]) ?_).via id
      (fun h _ _ x k => (evaluate_underRule ..).trans k) fun q n => by simp
  exact fun _ h _ _ c _ H _ good _ l yes => (c.2.2 _ h H _ good (Check.does_of_at yes) l).elim
end KL.Picked
namespace CommitAndProve.Preprocessing
open KL.Picked VerifiableInference.Given Picked Proof
variable {Key M G Rq Sh Told Group Room Asked : Type}
/-- BatchedByKey, with a simulator for each list of earlier queries. -/
structure BatchedAfter (lam : ℕ) (Key M G Rq Told Group : Type) where
  argument : Argument lam Key M G Rq
  linking : LinkingByKey argument Group
  batching : Batching argument
  extractor : Extractor argument
  simulator : Trace lam → (batching.linkingByKey linking).Simulator Told
/-- Two unlike requests pass at one place only if a check passes that shows a collision. It holds under all verifier keys, on a link or without. -/
def Batching.Apart {A : Argument 256 Key M G Rq} (B : Batching A) (L : LinkingByKey A Group) (Same : Rq → Rq → Prop) (v : ℕ) : Prop :=
  ∀ vk cm cm' (link : Option L.Link) shared (one other : Rq × B.Own), B.place one.2 = B.place other.2 → ¬Same one.1 other.1 → ∃ c : Forged v, ∀ hash,
    let passes (x : Rq × B.Own) := true ∈ ((link.elim (A.verify vk cm cm') (L.verifyOn vk cm cm') x.1 (B.proof shared x.2)).run hash).support; passes one → passes other → c.Passes hash
namespace BatchedAfter
variable (X : BatchedAfter 256 Key M G Rq Told Group)
def at' (l : Trace 256) : BatchedByKey 256 Key M G Rq Told Group := ⟨X.argument, X.linking, X.batching, X.extractor, X.simulator l⟩
/-- With a batch as the request. -/
def named : ByKeyAfter 256 Key M G (BatchOf Rq) Told Group := ⟨X.batching.argument, X.batching.linkingByKey X.linking, X.batching.extractor X.extractor, X.simulator⟩
/-- A client's steps. The simulator is idle; games on digests don't read it. -/
def one (Sh : Type) : ByKeyAfter 256 Key M G Rq Sh Group := ⟨X.argument, X.linking, X.extractor, fun _ => ⟨⟨Empty, .pure none, nofun, nofun⟩, fun _ => nofun⟩⟩
def refusing : BatchedAfter 256 Key M G Rq Told Group := let X : BatchedByKey 256 Key M G Rq Told Group := .refusing; ⟨X.argument, X.linking, X.batching, X.extractor, fun _ => X.simulator⟩
def ifPasses (Passes : Prop) (keyed : Passes → BatchedAfter 256 Key M G Rq Told Group) : BatchedAfter 256 Key M G Rq Told Group := if passes : Passes then keyed passes else .refusing
def moved [Inhabited Told] (Q : Seats Key Rq Room Asked) (P : RoomKeys X.argument Q.room) : BatchedAfter 256 Room M G Asked (List (Key × Told)) Group :=
  ⟨Q.moves.argument P, Q.moves.byKey P X.linking, Q.batching P X.batching, Q.moves.extractor P X.extractor, fun l => Q.simulator P (X.simulator l)⟩
def inOrder (X : BatchedAfter 256 Key M G Rq Unit Group) {R} (T : X.batching.Try R) (tried : Key → Key) : BatchedAfter 256 Key M G Rq Bool Group :=
  ⟨T.argument tried, T.linking tried X.linking, T.batching tried, ⟨X.extractor.model, X.extractor.safeguards⟩, fun l => T.simulator tried (X.simulator l)⟩
/-- Links that serve all keys, as links of the one group. -/
def ofLinks {A : Argument 256 Key M G Rq} (L : Linking A) (B : Batching A) (E : Extractor A) (S : Trace 256 → (B.linking L).Simulator Told) : BatchedAfter 256 Key M G Rq Told Unit := ⟨A, L.byKey, B, E, fun l => (S l).byKey⟩
abbrev Blind : Prop := ∀ l, (X.simulator l).toSimulator.ReadsOnly BatchOf.marked
abbrev Apart (Same : Rq → Rq → Prop) (v : ℕ) : Prop := X.batching.Apart X.linking Same v
theorem ifPasses_pos {Passes : Prop} {keyed : Passes → BatchedAfter 256 Key M G Rq Told Group} (passes : Passes) : ifPasses Passes keyed = keyed passes := dif_pos passes
theorem ifPasses_cases {Passes : Prop} {keyed : Passes → BatchedAfter 256 Key M G Rq Told Group} (P : BatchedAfter 256 Key M G Rq Told Group → Prop) (yes : ∀ passes, P (keyed passes)) (no : P refusing) : P (ifPasses Passes keyed) := by
  unfold ifPasses; split; exacts [yes _, no]
variable {X} {U V W Y : Type} {most loud all : ℕ} {Ok} {Alone : _ → _ → _ → U → Prop} {Other : _ → _ → _ → V → Prop} {Other' : _ → _ → _ → W → Prop} {Bad : _ → _ → _ → Y → Prop} {group : Key → Group} {N links : Group → ℕ} {turns n few v : ℕ} {ε c : ℝ≥0∞}

/-! ## Where the indexer refuses -/

theorem refusing_falls {R : Relation Key M G (BatchOf Rq) Told} : FallsByKey (refusing (Group := Group)).named R group most loud all Ok Alone Other Other' Bad :=
  ⟨Unit, .pure (), fun _ => none, rfl, Asks.mono (Asks.done _) (Nat.zero_le _) (Nat.zero_le _), nofun, nofun, ⟨⟨nofun, fun _ _ _ _ => nofun⟩, nofun, fun _ _ _ _ => nofun⟩, ⟨⟨nofun, fun _ _ _ _ => nofun⟩, nofun, fun _ _ _ _ => nofun⟩, nofun, fun _ _ _ _ => nofun⟩
theorem refusing_hides {R : Relation Key M G (BatchOf Rq) Told} : (refusing (Group := Group)).named.Hides R group N links turns n few ε c :=
  ⟨⟨trivial, fun _ => ⟨_, rfl⟩⟩, (BatchedByKey.refusing_secure (lam := 256) (content := id) (α := 0) (β := 0) (ε := 0) (ζ := 0)).secure.linked.completeness, fun _ _ => HidesAt.refused rfl (PMF.pure_map ..)⟩
theorem refusing_blind : (refusing : BatchedAfter 256 Key M G Rq Told Group).Blind := fun _ => nofun
theorem refusing_apart {Same} : (refusing : BatchedAfter 256 Key M G Rq Told Group).Apart Same v := nofun

/-! ## From one client to all -/

theorem both_pass {a b : OracleAlgorithm 256 Bool} {f} : true ∈ ((a.bind fun u => b.bind fun v => .pure (u && v)).run f).support ↔ true ∈ (a.run f).support ∧ true ∈ (b.run f).support := by
  simp only [run_bind, OracleAlgorithm.run, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨fun ⟨u, x, v, y, e⟩ => let ⟨p, q⟩ := Bool.and_eq_true_iff.1 e.symm; ⟨p ▸ x, q ▸ y⟩, fun ⟨x, y⟩ => ⟨_, x, _, y, rfl⟩⟩
theorem all_pass {A : Argument 256 Key M G Rq} {keys cm cm' x f} : true ∈ ((A.acceptsAll keys cm cm' x).run f).support ↔
    true ∈ ((A.verifyModel keys.1.1 cm x.2.1.1).run f).support ∧ true ∈ ((A.verifySafeguards keys.1.2 cm' x.2.1.2).run f).support ∧ true ∈ ((A.verify (keys.2 x.1).2 cm cm' x.2.2.1 x.2.2.2).run f).support := by
  simp only [Argument.acceptsAll, bind_eq, pure_eq, run_bind, OracleAlgorithm.run, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨fun ⟨u, x, v, y, w, z, e⟩ => let ⟨p, r⟩ := Bool.and_eq_true_iff.1 e.symm; let ⟨p, q⟩ := Bool.and_eq_true_iff.1 p; ⟨p ▸ x, q ▸ y, r ▸ z⟩, fun ⟨x, y, z⟩ => ⟨_, x, _, y, _, z, rfl⟩⟩
theorem each_pass {Own : Type} {check : Rq → Own → OracleAlgorithm 256 Bool} {f} : ∀ {l os}, true ∈ ((eachMarked check l os).run f).support → ∀ i : ℕ, ∀ m ∈ l[i]?, ∃ o ∈ os[i]?, true ∈ ((check m.1 o).run f).support
  | _ :: _, [], y, _, _, _ => nomatch (PMF.mem_support_pure_iff ..).1 y
  | _ :: _, o :: _, y, 0, _, e => by cases e; exact ⟨o, rfl, (both_pass.1 y).1⟩
  | _ :: _, _ :: _, y, i + 1, m, e => each_pass (both_pass.1 y).2 i m e
/-- **A batch falls where one of its marked clients does**, at the error of one. -/
theorem falls_inBatches {R : Relation Key M G Rq Sh} {room shown} (k : FallsByKey (X.one Sh) R group most loud all Ok Bad Other Other' Bad) : FallsByKey X.named (R.inBatches (Told := Told) room shown) group most loud all Ok Bad Other Other' Bad := by
  obtain ⟨Held, step, keysOf, index, pays, name, few, ⟨⟨a, ka⟩, b, kb⟩, opens, f, kf⟩ := k
  let A := (X.one Sh).linking.argument group; let B := X.named.linking.argument group
  let Below keys cm cm' log x (y : Key × _ × Option Rq × A.Proof) := (∀ hash, true ∈ ((B.acceptsAll (Argument.Keys.withGroups group keys) cm cm' x).run hash).support → true ∈ ((A.acceptsAll (Argument.Keys.withGroups group keys) cm cm' y).run hash).support) ∧
    ¬∃ m ∈ X.extractor.model keys.1.1 cm log, ∃ s ∈ X.extractor.safeguards keys.1.2 cm' log, R.withLinks.holds y.1 m s y.2.2.1
  refine ⟨Held, step, keysOf, index, pays, name, few, ⟨⟨a, ka⟩, b, kb⟩, opens, fun made cm cm' log x => (keysOf made).bind fun keys => if X.extractor.model keys.1.1 cm log = none then a made cm cm' log x.2.1.1
    else if X.extractor.safeguards keys.1.2 cm' log = none then b made cm cm' log x.2.1.2 else if some : ∃ y, Below keys cm cm' log x y then f made cm cm' log some.choose else none, fun hash ok made m keys n cm cm' log x yes no => ?_⟩
  obtain ⟨u, v, w⟩ := all_pass.1 yes
  dsimp only; erw [Option.mem_def.1 n, Option.bind_some]
  split; · exact ka hash ok made m keys n cm cm' log _ u ‹_›
  split; · exact kb hash ok made m keys n cm cm' log _ v ‹_›
  rename_i p q
  obtain ⟨model, p⟩ := Option.ne_none_iff_exists'.1 p; obtain ⟨guard, q⟩ := Option.ne_none_iff_exists'.1 q
  have below : ∃ y, Below keys cm cm' log x y := by
    by_contra none
    refine no ⟨model, p, guard, q, ?_⟩
    obtain ⟨key, π, batch, proof⟩ := x
    rintro batch rfl member mem
    obtain ⟨i, sits⟩ := List.mem_iff_getElem?.1 mem
    by_contra wrong
    have bad : ¬∃ m ∈ X.extractor.model keys.1.1 cm log, ∃ s ∈ X.extractor.safeguards keys.1.2 cm' log, R.withLinks.holds key m s (some member.1) := fun ⟨_, a, _, b, c⟩ => by
      cases p.symm.trans a; cases q.symm.trans b; exact wrong (c _ rfl)
    obtain _ | ⟨_ | link, shared, parts⟩ := proof; · cases (PMF.mem_support_pure_iff ..).1 w
    · obtain ⟨own, o, -⟩ := each_pass w i member sits
      refine none ⟨(key, π, some member.1, .inr (.none, X.batching.proof shared own)), fun h y => ?_, bad⟩
      obtain ⟨u, v, w⟩ := all_pass.1 y; obtain ⟨_, o', z⟩ := each_pass w i member sits; cases o.symm.trans o'
      exact all_pass.2 ⟨u, v, z⟩
    · obtain ⟨own, o, -⟩ := each_pass (both_pass.1 w).2 i member sits
      refine none ⟨(key, π, some member.1, .inr (some link, X.batching.proof shared own)), fun h y => ?_, bad⟩
      obtain ⟨u, v, w⟩ := all_pass.1 y; obtain ⟨_, o', z⟩ := each_pass (both_pass.1 w).2 i member sits; cases o.symm.trans o'
      exact all_pass.2 ⟨u, v, both_pass.2 ⟨(both_pass.1 w).1, z⟩⟩
  rw [dif_pos below]
  exact kf hash ok made m keys n cm cm' log _ (below.choose_spec.1 hash yes) below.choose_spec.2

/-! ## One group -/

theorem _root_.KL.Picked.Falls.ofLinks {A : Argument 256 Key M G Rq} {L : Linking A} {B : Batching A} {E : Extractor A} {S : Trace 256 → (B.linking L).Simulator Told} {S'} {R : Relation Key M G Rq Sh} {Bad : _ → _ → _ → Y → Prop}
    (k : Falls ⟨A, L, E, S'⟩ R most loud all Ok Bad Other Other') : FallsByKey ((ofLinks L B E S).one Sh) R (fun _ => ()) most loud all Ok Bad Other Other' Bad := by
  obtain ⟨Held, step, keysOf, index, pays, name, few, a, b, f, kf⟩ := k
  refine ⟨Held, step, keysOf, index, pays, name, few, a, b, f, fun hash ok made m keys n cm cm' log x yes => kf hash ok made m keys n cm cm' log x ?_⟩
  obtain ⟨u, v, w⟩ := all_pass.1 yes
  exact all_pass.2 ⟨u, v, (congrArg (fun c : OracleAlgorithm 256 Bool => true ∈ (c.run hash).support) (ByKey.verify_eq ..)).mp w⟩
theorem hides_ofLinks {A : Argument 256 Key M G Rq} {L : Linking A} {B : Batching A} {E : Extractor A} {S : Trace 256 → (B.linking L).Simulator Told} {R : Relation Key M G (BatchOf Rq) Told} {N links : ℕ} (plain : Coinless n A.index)
    (complete : Completeness R.withLinks (B.linking L).argument (renewing links N turns) 0) (hides : ∀ l, l.length ≤ few + 2 * n → HidesAt l R.withLinks (B.linking L).argument (renewing links N turns) (S l).linked fun t => if t ≤ few then ε + c * stuckAt l else 1) :
    (ofLinks L B E S).named.Hides R (fun _ => ()) (fun _ => N) (fun _ => links) turns n few ε c := by
  let L' := B.linking L; have e := ByKey.oneGroup (Key := Key) (turns := turns) (budget := renewing (Request := BatchOf Rq) links N turns) fun _ _ k => k.1
  have fair {m s} {Z : (ByKey.one L').Environment} (k : Fair R.withLinks (ByKey.one L') (byGroup (fun _ => ()) turns fun _ => renewing links N turns) m s Z) : Fair R.withLinks L'.argument (renewing links N turns) m s (Z ∘ (ByKey.back L').symm) := fun v => e ▸ k _
  have real m s (V : (ByKey.one L').Watcher) (Z : (ByKey.one L').Environment) := ByKey.realExp_back L' m s (V ∘ (ByKey.plain L').symm) (Z ∘ (ByKey.back L').symm)
  refine ⟨plain, ⟨fun m s => (((ByKey.openExp_up ..).trans (Proof.openExp_up L' m s).symm : openExp (ByKey.one L') m s = _) ▸ complete.opens m s :), fun m s V Z k f => ?_⟩, fun l le m s t V Z k bound E => ?_⟩
  · refine le_of_eq_of_le ?_ (complete.serves m s (V ∘ (ByKey.plain L').symm) _ (fair k) f)
    erw [real, PrCoins_map]
    exact congrArg (PrCoins f _) (Set.ext fun | none => iff_of_false (fun ⟨_, e, _⟩ => nomatch e) (fun ⟨_, e, _⟩ => nomatch e) | some v => ⟨fun ⟨_, rfl, k⟩ => ⟨_, rfl, (ByKey.served_back (L := L') v).not.2 k⟩, fun ⟨_, rfl, k⟩ => ⟨_, rfl, (ByKey.served_back (L := L') v).not.1 k⟩⟩)
  · have := hides l le m s t (V ∘ (ByKey.plain L').symm) _ (fair k) (fun _ => bound _) (Option.map (ByKey.back L') '' E)
    erw [real, ByKey.idealExp_back] at this
    simp only [L', PrCoins_map, prob_map, (Option.map_injective (ByKey.back (B.linking L)).injective).preimage_image] at this
    exact this

/-! ## One key for each room -/

section
variable [Inhabited Told] {Q : Seats Key Rq Room Asked} {P : RoomKeys X.argument Q.room} {Sh'} {R : Relation Key M G Rq Sh} {R' : Relation Room M G Asked Sh'} {room} {shown : Key → M → G → List Rq → Told} {group : Room → Group}
theorem moved_blind (k : X.Blind) : (X.moved Q P).Blind := fun l => BatchedByKey.moved_blind (X := X.at' l) (k l)
theorem moved_apart {Same Same'} (apart : ∀ ρ x y, Q.allows ρ x → Q.allows ρ y → Same (Q.request x) (Q.request y) → Same' x y) (k : X.Apart Same v) : (X.moved Q P).Apart Same' v := by
  rintro vk cm cm' link ⟨key, shared⟩ one other place unlike
  by_cases fits : (Q.room key = vk.1 ∧ Q.allows vk.1 one.1) ∧ Q.room key = vk.1 ∧ Q.allows vk.1 other.1
  · obtain ⟨c, e⟩ := k (P.verifier key (fits.1.1 ▸ vk.2)) cm cm' link shared (Q.request one.1, one.2) (Q.request other.1, other.2) place fun same => unlike (apart _ _ _ fits.1.2 fits.2.2 same)
    refine ⟨c, fun hash a b => e hash ?_ ?_⟩ <;> cases link
    exacts [(congrArg (fun c : OracleAlgorithm 256 Bool => true ∈ (c.run hash).support) (dif_pos fits.1)).mp a, (congrArg (fun c : OracleAlgorithm 256 Bool => true ∈ (c.run hash).support) (dif_pos fits.1)).mp a,
      (congrArg (fun c : OracleAlgorithm 256 Bool => true ∈ (c.run hash).support) (dif_pos fits.2)).mp b, (congrArg (fun c : OracleAlgorithm 256 Bool => true ∈ (c.run hash).support) (dif_pos fits.2)).mp b]
  have no hash (x : Asked × X.batching.Own) (a : true ∈ ((link.elim ((X.moved Q P).argument.verify vk cm cm') ((X.moved Q P).linking.verifyOn vk cm cm') x.1 ((X.moved Q P).batching.proof (key, shared) x.2)).run hash).support) : Q.room key = vk.1 ∧ Q.allows vk.1 x.1 :=
    by_contra fun no => by cases link <;> cases (PMF.mem_support_pure_iff ..).1 ((congrArg (fun c : OracleAlgorithm 256 Bool => true ∈ (c.run hash).support) (dif_neg no)).mp a)
  exact ⟨default, fun hash a b => (fits ⟨no hash one a, no hash other b⟩).elim⟩
variable (faithful : P.Faithful) (same : ∀ key m g x, R'.holds (Q.room key) m g x ↔ Q.allows (Q.room key) x ∧ R.holds key m g (Q.request x))
include faithful same
theorem carries {N links : Group → ℕ} {turns} : (Seats.through (B := X.batching) (L := X.linking) (group := group) faithful).Carries (R.inBatches room shown).withLinks (R'.inBatches (Q.takes room) (Q.shown shown)).withLinks
    (byGroup (group <| Q.room ·) turns fun g => renewing (links g) (N g) turns) (byGroup group turns fun g => renewing (links g) (N g) turns) (fun y => (group (Q.room y.1), y.2.isSome)) fun x => (group x.1, x.2.isSome) := by
  refine ⟨?_, ?_, fun served served' x y same now k => ?_⟩
  · rintro ⟨ρ, _ | b⟩ (l | ⟨l, ⟨key, shared⟩, parts⟩) m g y e right _ ⟨⟩; · cases e
    obtain ⟨fits, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    intro member mem
    obtain ⟨rfl, allowed⟩ := fits _ mem
    have := right _ rfl (Prod.map Q.request id member) (by rw [BatchOf.marked_map]; exact List.mem_map_of_mem mem)
    rw [Seats.keyAt, if_pos rfl] at this
    exact (same ..).2 ⟨allowed, this⟩
  · rintro ⟨ρ, _ | b⟩ m g x y r le
    · exact ⟨⟨nofun, nofun⟩, congrArg (group ·, false) (Q.stays ..), fun | .inl _ => .inl rfl | .inr _ => .inr fun _ _ _ => rfl⟩
    have k member (mem : member ∈ b.marked) := (same (Q.seat ρ b.requests r) m g member.1).1 ((Q.stays ..).symm ▸ x b rfl member mem)
    refine ⟨⟨?_, ?_⟩, congrArg (group ·, true) (Q.stays ..), fun | .inl _ => .inr fun _ _ _ => rfl | .inr _ => .inl ((if_pos fun member mem => ⟨Q.stays .., Q.stays ρ b.requests r ▸ (k member mem).1⟩).trans ?_)⟩
    · rintro _ ⟨⟩ member mem
      rw [BatchOf.marked_map] at mem; obtain ⟨one, sits, rfl⟩ := List.mem_map.1 mem
      exact (k one sits).2
    · rintro _ ⟨⟩; exact (congrArg (room _) (BatchOf.requests_map ..)).mpr (y b rfl r le)
    · exact congrArg (fun key => some ((key, _), _)) (if_pos (Q.stays ..))
  · rw [Moves.byGroup_iff Option.isSome (Q := fun g kinds now => kinds.length < turns ∧ if now then (kinds.reverse.takeWhile id).length < N g else kinds.countP (!·) < links g) fun _ _ _ => Moves.renewing_iff] at k ⊢
    rwa [same, (Prod.mk.inj now).1, (Prod.mk.inj now).2]
omit same in
def simulates (l) : (Seats.through (B := X.batching) (L := X.linking) (group := group) faithful).Simulates (R.inBatches room shown).withLinks (R'.inBatches (Q.takes room) (Q.shown shown)).withLinks ((X.simulator l).linked _) (((X.moved Q P).simulator l).linked group) := by
  refine ⟨id, ?_, fun _ _ => (PMF.map_id _).symm, ?_⟩
  · exact (PMF.map_comp ..).trans (Eq.trans (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)) (PMF.map_comp ..).symm)
  · rintro m g ⟨ρ, _ | b⟩ x y s
    · refine Eq.trans ?_ (Moves.once _).symm
      simp only [Seats.through, LinkingByKey.Simulator.linked, Relation.withLinks, Option.elim, Option.map, Q.stays]; exact Eq.symm (PMF.map_comp ..)
    · let told := Q.shown shown ρ m g b.requests
      have long : told.length - 1 = Q.draws ρ b.requests := by simp [told, Seats.shown]
      have at' r (lt : r < Q.draws ρ b.requests + 1) d : told.getD r d = (Q.seat ρ b.requests r, shown (Q.seat ρ b.requests r) m g (b.requests.map Q.request)) := by simp [told, Seats.shown, lt]
      have draw {α} (p : ℕ → PMF α) {a b : ℕ} (e : a = b) : (PMF.uniformOfFintype (Fin (a + 1))).bind (p ·) = (PMF.uniformOfFintype (Fin (b + 1))).bind (p ·) := e ▸ rfl
      let p (r : ℕ) := let one := told.getD r (Q.seat ρ [] 0, default); ((X.simulator l).prove s.2 (one.1, b.map (Prod.map Q.request id)) one.2).map fun out => (((one.1, out.1.1), out.1.2), out.2)
      have e : ((X.moved Q P).simulator l).prove s.2 (ρ, b) told = _ := draw p long
      refine (congrArg (PMF.map _) e).trans ((PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun r => ?_)))
      simp only [p, at' r r.2, Seats.through, LinkingByKey.Simulator.linked, Relation.withLinks, Relation.inBatches, Option.elim, Option.map, Q.stays, BatchOf.requests_map]; exact (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))
theorem moved_falls (k : FallsByKey X.named (R.inBatches room shown) (group <| Q.room ·) most loud all Ok Alone Other Other' Bad) : FallsByKey (X.moved Q P).named (R'.inBatches (Q.takes room) (Q.shown shown)) group most loud all Ok Alone Other Other' Bad := by
  obtain ⟨Held, step, keysOf, index, pays, name, few, ⟨⟨a, ka⟩, b, kb⟩, ⟨⟨c, kc⟩, e, ke⟩, f, kf⟩ := k
  let T := Seats.through (B := X.batching) (L := X.linking) (group := group) faithful
  refine ⟨Held, step, fun made => (keysOf made).map (Q.moves.keys P), (congrArg (OracleAlgorithm.bind · _) index).trans (Proof.bind_assoc ..), pays, name, few, ⟨⟨a, ?_⟩, b, ?_⟩, ⟨⟨c, ?_⟩, e, ?_⟩, fun made cm cm' log x => (T.below x).bind (f made cm cm' log), ?_⟩ <;>
    intro hash ok made m keys n <;> obtain ⟨own, u, rfl⟩ := Option.map_eq_some_iff.1 n
  exacts [ka hash ok made m own u, kb hash ok made m own u, kc hash ok made m own u, ke hash ok made m own u, fun cm cm' log x yes no => by
    have made' : T.Made (Argument.Keys.withGroups (A := X.batching.argument) _ own) := ⟨own, faithful hash own (by erw [index, run_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨made, m, (PMF.mem_support_pure_iff ..).2 u.symm⟩), rfl⟩
    have yes := (congrArg (true ∈ PMF.support ·) (T.accepts hash made' cm cm' x)).mp yes
    cases z : T.below x with
    | none => erw [z] at yes; cases (PMF.mem_support_pure_iff ..).1 yes
    | some y =>
      erw [z] at yes; show ∃ w ∈ (T.below x).bind _, _; erw [z]
      refine kf hash ok made m own u cm cm' log y yes fun ⟨w, i, s, j, right⟩ => no ⟨w, i, s, j, ?_⟩
      obtain ⟨v, t, rfl⟩ := Option.map_eq_some_iff.1 z
      exact (carries (N := 0) (links := 0) (turns := 0) faithful same).sound _ _ _ _ v t right]
theorem moved_hides (k : X.named.Hides (R.inBatches room shown) (group <| Q.room ·) N links turns n few ε c) : (X.moved Q P).named.Hides (R'.inBatches (Q.takes room) (Q.shown shown)) group N links turns n few ε c :=
  ⟨k.1.map _, Overlay.Through.completeness (carries faithful same) k.2.1, fun l le => Overlay.Through.hidesAt (carries faithful same) (simulates faithful l) (k.2.2 l le)⟩
end

/-! ## Tries in order -/

section
variable {X : BatchedAfter 256 Key M G Rq Unit Group} {R R' : Relation Key M G (BatchOf Rq) Unit} {kept} {T : X.batching.Try (R.showing kept)} {tried : Key → Key}
theorem inOrder_blind (k : X.Blind) : (X.inOrder T tried).Blind := fun l => BatchedByKey.inOrder_blind (X := X.at' l) (k l)
theorem inOrder_apart {Same} (k : X.Apart Same v) : (X.inOrder T tried).Apart Same v := fun vk cm cm' link shared one other place unlike =>
  let ⟨c, e⟩ := k (vk shared.1) cm cm' link shared.2 one other place unlike; ⟨c, fun hash => by cases link <;> exact e hash⟩
theorem inOrder_falls (same : R.holds = R'.holds) (stays : ∀ key, group (tried key) = group key) (stands : ∀ key m g batch, R'.holds (tried key) m g batch → R'.holds key m g batch)
    (k : FallsByKey X.named R' group most loud all Ok Alone Other Other' Bad) : FallsByKey (X.inOrder T tried).named (R.showing kept) group most loud all Ok Alone Other Other' Bad := by
  obtain ⟨Held, step, keysOf, index, pays, name, few, a, b, f, kf⟩ := FallsByKey.inOrder (tried := tried) T.whole same stays stands k
  refine ⟨Held, step, keysOf, index, pays, name, few, a, b, fun made cm cm' log x => f made cm cm' log (x.1, x.2.1, x.2.2.1, Sum.map id (Prod.map id fun π => (π.1.1, π.1.2, π.2)) x.2.2.2), fun hash ok made m keys n cm cm' log x yes no => kf hash ok made m keys n cm cm' log _ ?_ no⟩
  obtain ⟨_, _, _ | _, _ | ⟨_ | _, _⟩⟩ := x <;> exact yes
theorem inOrder_hides (steady : ∀ f, ∃ names, X.argument.index.run f = .pure (some names)) (stays : ∀ key, group (tried key) = group key) (below : X.named.Hides R' group N links turns n few ε c) (asked : Key → Key × Bool) (home : ∀ key, group (asked key).1 = group key)
    (runs : ∀ key m g batch, R.holds key m g batch → R.takes key batch → let bit := kept key m g batch; let ran := ranAt tried key bit
      (R'.holds ran m g batch ∧ R'.takes ran batch) ∧ asked ran = (key, bit)) : (X.inOrder T tried).named.Hides (R.showing kept) group N links turns n few ε c := by
  obtain ⟨plain, complete, hides⟩ := ByKeyAfter.Hides.inOrder T.whole stays below asked home runs
  have named l f : ∃ names, (((X.at' l).named.inOrder T.whole tried).linking.argument group).index.run f = .pure (some names) := let ⟨_, e⟩ := steady f
    ⟨_, by simp only [at', NamedByKey.inOrder, BatchedByKey.named, LinkingByKey.argument, Try.argument, Batching.argument, run_bind, e, PMF.pure_bind, OracleAlgorithm.run]; rfl⟩
  exact ⟨plain, Relays.completeness (X := (X.at' []).relays T tried group) complete fun f => let ⟨n, e⟩ := named [] f; ⟨n, BatchedByKey.runs e, fun _ _ => rfl, fun p x y => ⟨⟨x, y⟩, fun key r π yes => (congrArg (Passes f) (BatchedByKey.verify_eq ..)).mpr yes⟩⟩,
    fun l le => HidesAt.relays (X := (X.at' l).relays T tried group) (fun f => (named l f).imp fun _ => BatchedByKey.runs) BatchedByKey.simulates (hides l le)⟩
theorem inOrder_givesKeys (k : X.argument.GivesKeys) : (X.inOrder T tried).argument.GivesKeys := BatchedByKey.inOrder_givesKeys (X := X.at' []) k
end
end BatchedAfter
end CommitAndProve.Preprocessing
