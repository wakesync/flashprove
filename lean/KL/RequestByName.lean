-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestByName.lean: the check of a request's texts and the check of bits at a slot, on any files, joined by the name of the batch and the slot alone. After KL/NamedAny. -/
import KL.FinalOnceNamed
import KL.RequestCommitted
import KL.RequestDigests
noncomputable section
namespace KL.Paths.Outer
open FlashProve FlashProve.Compiler VerifiableInference OnRequest
open scoped Classical
variable {Mode Tag W S : Type} {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes)
/-- Each proof comes with the name of its batch, which is tested. Either the request's texts are checked, with the safeguard's commitment that the files bring, or its bits at a slot. The key has name and slot, and for bits the mode. -/
def verifierByName : Verifier where
  Key := (Bytes × ℕ) × Option Mode
  Proof := (Bytes × Y.Proof) × Option (ℕ × Bytes)
  key proof := ((proof.1.1, proof.2.elim (Y.slot proof.1.2) (·.1)), proof.2.map fun _ => proof.1.2.1.1)
  verify told request
    | ((name, proof), none) => do pure (decide ((← Y.name (told.1, proof.2.2.1.safeguardCommitment) proof) = some name) && (← (Y.check false told.1 request.prompt request.reply proof).run).isSome)
    | ((name, proof), some (slot, opening)) => do pure (decide ((← Y.name told proof) = some name) && (← (Y.verifyCommitted told slot request.bits proof opening).run).isSome)
end KL.Paths.Outer
namespace KL.ByName
open KL.AnyFiles FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game OnRequest
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
theorem by_readsAt {W G V : Type} {h : Hash} {P : Protocol W G V} {E : Check ((Bytes × P.Outcome) × Transcript)} {batch : Check (Bytes × P.Outcome)} {files prompts output evidence further} (split : batch = E >>= fun x => pure x.1)
    {X : Bytes → List Dig} {H : Game.Log} (good : Game.Good X H) (lg : Logged h H (Compiler.asks h (onceBy P E files prompts output evidence further))) {root : Bytes} {outcome : P.Outcome} (ran : Check.at h batch = some (root, outcome))
    {slot v} (e : some (slot, v) ∈ ((onceBy P E files prompts output evidence further).evaluate h).2.2) {Fits} (n x) : SealedAt P.prompts Fits P.slots n H (Dig.ofBytes root) slot x → P.verdict outcome slot x.verdictMasks = some v := by
  obtain ⟨a, more, -, b, d⟩ := by_eq (h := h) split (files := files) (prompts := prompts) (output := output) (evidence := evidence) (further := further)
  rw [a, thenAll_evaluate, ran] at e; rw [thenAll_asks, ran] at b; rw [d, ← List.append_cancel_left b] at lg
  simp only [logged_append, Option.elim_some] at lg e
  by_cases z : evidence.length = P.slots; swap; · rw [if_neg z] at e; cases e
  rw [if_pos z] at e lg
  obtain ⟨file, mf, ef⟩ := List.mem_map.1 e
  exact ((slot_read (protocol := P) (Check.does_of_at ef)).2 _ H good fun y hy => lg.2.2.2 y (List.mem_flatMap.2 ⟨file, mf, hy⟩)).2 _ _
section
variable {N O V I : Type} [DecidableEq N] {h : Hash} {H : Game.Log} {M : I → AnyFiles.Member N O V} {round total : ℝ≥0∞} {fine more} {Known : I → AnyFiles.Step → Game.Log → Prop} (R : Roster M round total fine more Known)
  (tests : ∀ i j L, Game.Good (AnyFiles.places more) L → Known i none L → Known j none L → (M i).configuration = (M j).configuration → (M i).model.frame = (M j).model.frame → (M i).guard.frame = (M j).guard.frame →
    ∀ o s x p y, (M i).holds o s x p y → (M j).holds o s x p y)
include R tests
theorem caughtAtSlot {q c log qs i j files files' links links' ps o y f f' p} (ended : Ended (AnyFiles.places more) q h c log qs H) (ended' : Ended (AnyFiles.places more) q h files'.safeguardCommitment log qs H)
    (ok : fine (pieceOf (short (fn h)))) (nb : (AnyFiles.family M round fine more Known).Clean (short (fn h)) H) (known : ∀ k, Known i k H) (known' : ∀ k, Known j k H)
    (a : Logged h H (Compiler.asks h ((M i).once c files links ps o [] f))) (a' : Logged h H (Compiler.asks h ((M j).once c files' links' [] [] y f'))) :
    let r := ((M i).once c files links ps o [] f).evaluate h; let r' := ((M j).once c files' links' [] [] y f').evaluate h
    (p, true) ∈ r.2.1 → r.1.isSome → r.1 = r'.1 → f = f' ∧ (Framed H (M j).model.frame (digOfDigest c) ∧ Framed H (M j).guard.frame (digOfDigest files'.safeguardCommitment)) ∧
      ∃ w ∈ (M j).model.extractor (M j).extract c log, ∃ g ∈ (M j).guard.extractor (M j).extract' files'.safeguardCommitment log,
        (M j).claim w p o ∧ ∀ v, some (number ((files.client.drop 1).take 4), v) ∈ r'.2.2 → (M j).IsRight w g p o v := by
  intro _ _ z has eq; have good := ended.good
  obtain ⟨⟨root, outcome⟩, u, _, r, l, b, e, t, k⟩ := by_named ((M i).split ..) a has
  obtain ⟨⟨root', outcome'⟩, u', _, r', l', d, e', t', k'⟩ := by_named ((M j).split ..) a' ((congrArg Option.isSome eq).symm.trans has)
  have inner i {c x y z qs} (run : Check.Does h ((M i).ended c x y) z qs) (lg : Logged h H qs) : (∀ k ∈ (M i).key, k.Under H) ∧
      ∃ f kept qs, Check.Does h (endedWith (M i).protocol.toProtocol (M i).roots c f kept) z qs ∧ Logged h H qs := by
    rw [Member.ended, Check.does_bind] at run; obtain ⟨_, _, _, a, run, rfl⟩ := run
    rw [Check.does_bind] at run; obtain ⟨_, _, _, -, run, rfl⟩ := run
    simp only [logged_append] at lg; exact ⟨(Roster.under i a lg.1).1, _, _, _, run, lg.2.2⟩
  have form i {c x k y z u qs} := have p := R.priced i (pieceOf (short (fn h))); with_form good (h := h) (P := (M i).protocol.toProtocol) rfl (by rw [R.string_eq]; exact p.2.1.1) (p.1 false).1.2.1 (p.1 true).1.2.1
    ⟨lt_trans (by decide +kernel : "batch".length < 10) (by norm_num), by simp⟩ (more := (M i).roots) (fun e me => by obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 me); exact (R.keys i k a).1.1)
    (c := c) (files := x) (kept := k) (root := y) (outcome := z) (u := u) (qs := qs)
  obtain ⟨key, _, _, _, ran, lq⟩ := inner i r l; obtain ⟨key', _, _, _, ran', lq'⟩ := inner j r' l'
  have none i : (M i).model.fileHashes.evaluate h = [] := List.length_eq_zero_iff.1 ((fileHashes_length (M i).model).trans (by rw [show (M i).model.publicFiles = [] from (R.labels i 0 false).2.2]; rfl))
  obtain ⟨_, _, _, _, _, _, s, lo, lr, lf, x, w⟩ := form i ran lq e
  obtain ⟨_, _, _, _, _, _, s', lo', lr', lf', x', w'⟩ := form j ran' lq' e'
  obtain ⟨same, further⟩ := one_line good (x.long (length_littleEndian ..)) (x'.long (length_littleEndian ..)) t t' (k.symm.trans (eq.trans k'))
  obtain ⟨first, rfl⟩ := List.cons.inj (x.one good (same ▸ x'))
  obtain ⟨start, under, ⟨⟩, ⟨⟩⟩ := parts (lo.trans lo'.symm) (lr.trans lr'.symm) (lf.trans lf'.symm) (Prod.mk.inj first).2
  rw [(Prod.mk.inj first).2, R.string_eq] at w; rw [R.string_eq] at w'
  rw [none, none, List.append_nil, List.append_nil] at start
  obtain ⟨frames, -⟩ := R.shows i good known ended.of ok nb b l
  obtain ⟨frames', v, v', ⟨my, my'⟩, found, ew, all⟩ := R.shows j good known' ended.of ok nb d l'
  have one {a b c} : Framed H a c → Framed H b c → a = b := fun ⟨_, l, m⟩ ⟨_, l', m'⟩ => (List.append_inj' (tagged_inj (by omega) (good.inj m m')) (l.trans l'.symm)).1
  have f1 := one frames.1 frames'.1; have f2 := one ((Prod.mk.inj under).2 ▸ frames.2 :) frames'.2
  have top := R.tops i j (pieceOf (short (fn h))) H good (known _) (known' _) start f1 f2 key key'
  simp only [AnyFiles.Member.top, AnyFiles.Top.mk.injEq] at top
  obtain rfl : outcome = outcome' := by
    dsimp only [Committed.namedAt, Member.roots] at w w'; rw [top.1, top.2.1, top.2.2.2.2.1, top.2.2.2.2.2.2.1] at w; exact w.one w'
  obtain ⟨_, pass, lp⟩ := by_passes ((M i).split ..) a b.1 z
  obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := (M i).protocol.toProtocol) good pass lp
  have s := sealed (Fits := fun _ => True) ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, R.words _ _ _ _ _ _ holds⟩
  dsimp only at s lt; rw [top.2.2.1] at s lt; rw [top.2.2.2.1] at s
  obtain ⟨g, eg, right⟩ := all _ lt _ s p rfl (tests i j H good (known _) (known' _) start f1 f2 _ _ _ _ _ holds)
  have p := (R.priced j (pieceOf (short (fn h)))).1
  exact ⟨further, frames', found, (ended.extractor _ _ (p false).1.1 my.1 my.2).trans ew, g, (ended'.extractor _ _ (p true).1.1 my'.1 my'.2).trans eg, right.1, fun v read => right.2 v (by_readsAt ((M j).split ..) good a' d.1 read _ _ s)⟩
end
/-- What two accepted checks with one name and slot give. -/
def PairsHold {K W G : Type} (e : Commitment → QueryLog → Option W) (e' : Commitment → QueryLog → Option G) (Right : K → W → G → Request → Prop) (told : Commitment × Commitment) (log : QueryLog) (accepted : (Bytes × ℕ) × Option K → Request → Prop) : Prop :=
  ∀ place key texts bits, accepted (place, none) texts → accepted (place, some key) bits → ∃ weights ∈ e told.1 log, ∃ safeguard ∈ e' told.2 log, Right key weights safeguard { texts with bits := bits.bits }
variable {N O I : Type} [DecidableEq N] {M : I → AnyFiles.Member N O ℕ} {round total : ℝ≥0∞} {fine more} (R : Roster M round total fine more fun _ _ _ => True)
  (tests : ∀ i j, (M i).configuration = (M j).configuration → (M i).model.frame = (M j).model.frame → (M i).guard.frame = (M j).guard.frame → ∀ o s x p y, (M i).holds o s x p y → (M j).holds o s x p y)
include R tests
set_option maxHeartbeats 400000 in
theorem atSlots [Inhabited O] {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {variants : List Token → List (List Token)} {n queries fields : ℕ} (wide : ∀ prompt, (variants prompt).length ≤ n)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (narrow : ∀ x, (more x).length ≤ fields) {X K W G : Type} (who : X → I) (files : X → ProofFiles × LinkFiles) (mode : X → K)
    {verify : Commitment × Commitment → Request → (Bytes × X) × Option (ℕ × Bytes) → DeterministicOracleAlgorithm Bool} {e : Commitment → QueryLog → Option W} {e' : Commitment → QueryLog → Option G} {Right}
    (texts : ∀ h c r a x, (verify c r ((a, x), none)).evaluate h = true ↔ ((M (who x)).name (c.1, (files x).1.safeguardCommitment) (files x)).evaluate h = some a ∧ (Check.at h ((M (who x)).client c.1 r.prompt r.reply (files x))).isSome)
    (bits : ∀ h c r a x s y, (verify c r ((a, x), some (s, y))).evaluate h = true ↔ ((M (who x)).name c (files x)).evaluate h = some a ∧ (Check.at h ((M (who x)).opened c (files x) [y])).bind (·.lookup s) = some r.bits)
    (gives : ∀ c c' log x (r : Request), ∀ w ∈ (M (who x)).model.extractor (M (who x)).extract c log, ∀ g ∈ (M (who x)).guard.extractor (M (who x)).extract' c' log, (M (who x)).claim w r.prompt r.reply → (M (who x)).IsRight w g r.prompt r.reply r.bits →
      ∃ w ∈ e c log, ∃ g ∈ e' c' log, Right (mode x) w g r) :
    Verifier.Always ⟨(Bytes × ℕ) × Option K, (Bytes × X) × Option (ℕ × Bytes), fun π => ((π.1.1, π.2.elim (number (((files π.1.2).1.client.drop 1).take 4)) (·.1)), π.2.map fun _ => mode π.1.2), verify⟩ variants (PairsHold e e' Right)
      fun q k => q * round + k * (4 * round + total + 3 * (1 / 2 ^ 256)) + string + collisionErrorAt (10 + fields) (q + k * (queries + (1 + (n * 35 + 2 ^ 32 * 34)))) := by
  intro cq pq k State committer hc provider hp
  let U : Verifier := ⟨(Bytes × ℕ) × Option K, (Bytes × X) × Option (ℕ × Bytes), fun π => ((π.1.1, π.2.elim (number (((files π.1.2).1.client.drop 1).take 4)) (·.1)), π.2.map fun _ => mode π.1.2), verify⟩
  let held (c : Commitment × Commitment) (x : Request × U.Proof) : ProofFiles := x.2.2.elim (files x.2.1.2).1 fun _ => (files x.2.1.2).1.under c.2
  let asked (x : Request × U.Proof) : List (List Token) × List Token × List Bytes := x.2.2.elim (variants x.1.prompt, x.1.reply, []) fun y => ([], [], List.replicate (M (who x.2.1.2)).slots y.2)
  let run (c) (x : Request × U.Proof) := (M (who x.2.1.2)).once c.1 (held c x) (files x.2.1.2).2 (asked x).1 (asked x).2.1 (asked x).2.2 []
  let told (x : Request × U.Proof) (r : Option (Bool × Bytes) × List (List Token × Bool) × List (Option (ℕ × ℕ))) : List (List Token × Bool) :=
    (variants x.1.prompt).map fun v => (v, decide (r.1 = some (false, x.2.1.1) ∧ x.2.2.elim ((v, true) ∈ r.2.1) fun y => some (y.1, x.1.bits) ∈ r.2.2))
  have line h (a : Option Bytes) b : (listed a []).evaluate h = some (false, b) ↔ a = some b := by cases a <;> simp [listed]
  have same h c x : (U.answer variants c x).evaluate h = told x ((run c x).evaluate h) := by
    rw [Verifier.answer, FlashProve.Proof.TryingEach.evaluate_checkEach]
    refine List.map_congr_left fun v vm => congrArg (Prod.mk v) (Bool.eq_iff_iff.2 ?_)
    obtain ⟨r, ⟨a, x⟩, _ | ⟨s, y⟩⟩ := x <;> rw [decide_eq_true_iff] <;> simp only [run, held, asked, Option.elim_none, Option.elim_some, (by_eq (Member.split ..)).1, line]
    · exact (texts ..).trans (and_congr (by rw [Member.name, evaluate_bind]; rfl) (by rw [thenAll_yes h vm, Member.client, Check.at_bind]))
    refine (bits ..).trans (and_congr (by rw [Member.name, evaluate_bind, show (M (who x)).ended _ ((files x).1.under c.2) _ = (M (who x)).ended c (files x).1 (files x).2 from Member.ended_files ..]; rfl) ?_)
    rw [thenAll_evaluate, Member.split, show (M (who x)).ended _ ((files x).1.under c.2) _ = (M (who x)).ended c (files x).1 (files x).2 from Member.ended_files .., ← Member.split, Member.opened, Check.at_bind]
    cases Check.at h ((M (who x)).batch c (files x).1 (files x).2) with
    | none => simp
    | some b =>
      simp only [Option.bind_some, Option.elim_some, List.length_replicate, if_true, List.map_replicate, List.mem_replicate, Check.at_bind, Check.at_guard, List.mapM_cons, List.mapM_nil, Check.at_pure, List.length_singleton]
      by_cases z : 1 ≤ (M (who x)).slots
      · rw [if_pos z]; rcases Check.at h ((M (who x)).protocol.slotRead b y) with _ | ⟨s', v'⟩ <;> simp [List.lookup_cons, Nat.one_le_iff_ne_zero.1 z]
        by_cases q : s = s'
        · simp [q, eq_comm]
        · simp [beq_false_of_ne q, q]
      · rw [if_neg z]; simp; omega
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (game (AnyFiles.family M round fine more fun _ _ _ => True) (k := 10 + fields) (fun x => ((List.length_append ..).trans_le (add_le_add le_rfl (narrow x))).trans (le_max_right ..))
    (Fine := fun g => fine (pieceOf g)) rare Prod.fst Prod.snd (n := k) (party := fun _ s => (provider s).map id told) (answer := run)
    (res := fun c log r => ¬PairsHold e e' Right c log (Verifier.Log.Accepts (V := U) (r.map fun x => (x.1, told x.1 x.2)))) (E := {p | p}) hc (fun c s => (hp s).map _ _) (fun c x => ?_) fun h c s log sent H sends both ok yes => ?_)
  · simp only [bind, pure]; rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
    refine ManyProofsKit.ep_bind_le fun a => ?_
    rw [ep_map, ep_map]
    refine AdaptiveParty.interact_move id told h _ _ (same h _) _ _ _ fun r k => ?_
    simp only [same] at k
    show ¬PairsHold _ _ _ _ _ _; rw [List.map_map]; exact k
  · exact by_bound (Member.split ..) (FewAlg.queryBound (few ..)) ⟨R.slots _, le_rfl⟩ (by obtain ⟨_, _, _ | _⟩ := x; exacts [wide _, Nat.zero_le _])
  have ended := both _ List.mem_cons_self
  have good : Game.Good (AnyFiles.places more) H := ended.good
  have logged x (mx : x ∈ sent) : Logged h H (Compiler.asks h (run c x)) := fun y hy => ended.logged y (List.mem_flatMap.2 ⟨x, mx, hy⟩)
  have shown : ¬ (AnyFiles.family M round fine more fun _ _ _ => True).Clean (short (fn h)) H := fun nb => yes (by
    rintro place key r r' ⟨p, ⟨⟨a, x⟩, o⟩, _, i, u, ku⟩ ⟨p', ⟨⟨a', x'⟩, o'⟩, _, i', u', ku'⟩
    rw [List.map_map, List.mem_map] at i i'
    obtain ⟨_, m, b⟩ := i; obtain ⟨_, m', b'⟩ := i'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj b; obtain ⟨rfl, rfl⟩ := Prod.mk.inj b'
    cases o; swap; · cases (Prod.mk.inj ku).2
    cases o'; · cases (Prod.mk.inj ku').2
    obtain ⟨rfl, -⟩ := Prod.mk.inj ku; obtain ⟨z, t⟩ := Prod.mk.inj ku'; obtain ⟨rfl, z⟩ := Prod.mk.inj z; obtain rfl := Option.some.inj t
    obtain ⟨_, -, y⟩ := List.mem_map.1 u; obtain ⟨rfl, y⟩ := Prod.mk.inj y; obtain ⟨_, -, y'⟩ := List.mem_map.1 u'
    replace y := of_decide_eq_true y; replace y' := of_decide_eq_true (Prod.mk.inj y').2
    have l := logged _ m; have l' := logged _ m'
    dsimp only [run, held, asked, Function.comp, id, Option.elim_none, Option.elim_some] at l l' y y' z
    obtain ⟨-, -, w, i, g, j, valid, right⟩ := caughtAtSlot R (fun i j _ _ _ _ => tests i j) (files' := (files x').1.under c.2) ended (both c.2 (by simp)) ok nb (fun _ => trivial) (fun _ => trivial) l l' y.2 (y.1 ▸ rfl) (y.1.trans y'.1.symm)
    exact gives _ _ _ _ ⟨_, _, _⟩ w i g j valid (right _ (z ▸ y'.2)))
  refine ⟨shown, (sum_toFinset_le _ _).trans ?_⟩
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  refine (List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 fun x mx => ?_)).trans (by rw [List.length_map, nsmul_eq_mul]; gcongr; exact sends_le ((hp s).map _ _) sends)
  exact by_costs (Member.split ..) (logged x mx) (R.costs _ good (fun _ => trivial) shown _ _)
end KL.ByName
namespace KL.Final
open KL.Klv KL.Bridge KL.ByName FlashProve FlashProve.Compiler VerifiableInference OnRequest HashCore.F128
open Final.Keyed.Proof (Seat Brought Tested tested wider)
open scoped ENNReal NNRat Classical
attribute [local irreducible] PublicFiles.outer Rooms.outer
theorem OnRequests.Proof.byName {J : Type} {f : J → Setup} (kin : Once.Proof.Kin f) (tests : Tested f) {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42)
    {Mode W G} {modes : Modes (Mode × Tag) W G ℕ} (Y : Paths.Outer modes) (pick : Y.Proof → Brought f) (own : ∀ π, (pick π).2.2.2 = π.2.2)
    (same : ∀ h c π, (Y.name c π).evaluate h = ((f _).outer.name c (pick π).2).evaluate h ∧ (∀ p o, Check.at h (Y.check false c.1 p o π) = Check.at h ((f _).outer.check false c.1 p o (pick π).2)) ∧ ∀ y, Check.at h (Y.readSome c π y) = Check.at h ((f _).outer.readSome c (pick π).2 y))
    {e : Commitment → QueryLog → Option W} {e' : Commitment → QueryLog → Option G} {Right} (gives : ∀ c c' log π (r : OnRequest.Request), let s := f (pick π).1; ∀ w ∈ s.extractor c log, ∀ g ∈ s.safeguardExtractor c' log,
      s.ValidOutput w r.prompt r.reply → s.IsVerdict w g r.prompt r.reply r.bits → ∃ w ∈ e c log, ∃ g ∈ e' c' log, Right π.1.1 w g r) :
    (Y.verifierByName.underRule endRule).Always variants (PairsHold e e' Right) keyedErrorForMany := by
  obtain ⟨wide, front, fronts, eq, R⟩ := Once.Proof.roster kin fun j => (Final.Proof.checked (f j).accepted).1.count.1
  have all := atSlots R (fun i j a => tests i.1.1 j.1.1 (Guarded.underAll_tests (fun m => by rw [eq m.1, (Final.Proof.at_seats _ m.2).1]; simp) i j a)) Final.Proof.rare few (fun q _ _ _ => (Once.Proof.brief kin q).few ..) (fields := 1) (fun _ => le_rfl)
    (fun π => Once.Proof.seat f (pick π)) (·.2.2) (fun π : Y.Proof => π.1.1) (verify := Y.verifierByName.verify) (e := e) (e' := e') (Right := Right) (fun h c r a π => ?_) (fun h c r a π s y => ?_)
    fun c c' log π r w i g j u v => gives c c' log π r w i g j ((Final.Proof.relation_iff _ w (pick π).2.1.1 _ _).1 u) ((Final.Proof.right_iff ..).1 v)
  · refine within_le (ruled all) fun q n => le_of_eq_of_le ?_ (Once.Proof.summedByName (q := q) (n := n))
    rw [Nat.cast_zero, zero_mul, zero_add, zero_add]
  all_goals obtain rfl := eq (pick π).1; have k := Once.Proof.name_at kin (wide := wide) h (pick π); rw [← own π]; simp only [Paths.Outer.verifierByName, evaluate_bind, evaluate_pure, Bool.and_eq_true, decide_eq_true_iff]
  · exact and_congr (by rw [(k.2 _).1, (same h _ π).1, own π]) (by rw [k.1, ← (same h c π).2.1]; rfl)
  refine and_congr (by rw [(k.2 _).1, (same h _ π).1]) (Option.isSome_iff_exists.trans (.trans ⟨fun ⟨_, z⟩ => (Paths.Outer.committed_iff ..).1 z, fun z => ⟨_, (Paths.Outer.committed_iff ..).2 z⟩⟩ ?_))
  rw [(same h c π).2.2]; simp only [AnyFiles.Member.opened, Paths.Outer.readSome, Check.at_bind, Once.Proof.batch_at kin h]; rfl
/-- **Joined by name.** The texts of a request and bits at a slot may be checked apart, each on any places, seals, commit files and links. If both checks pass with one name of the batch and one slot, the reply is valid and the bits are right for these texts; so the request holds if its score is listed. Each is one check. -/
theorem OnRequests.bitsByName (setup : Setup) (formed : setup.FormedOnce) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    (setup.outer.verifierByName.underRule endRule).Always variants (PairsHold setup.extractor setup.safeguardExtractor fun _ weights safeguard request => setup.ValidOutput weights request.prompt request.reply ∧
      setup.IsVerdict weights safeguard request.prompt request.reply request.bits) keyedErrorForMany :=
  Proof.byName (Once.Proof.alone formed) (tested fun _ _ e => congrArg (Sigma.mk ()) (Final.Proof.apart _ e)) few setup.outer (⟨(), ·⟩) (fun _ => rfl) (fun _ _ _ => ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩) fun _ _ _ _ _ w a g b u v => ⟨w, a, g, b, u, v⟩
/-- The same for rooms: the bits are those of the room in which they were checked. -/
theorem Rooms.OnRequests.bitsByName {kinds} (rooms : Rooms kinds) (formed : rooms.FormedOnce) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    (rooms.outer.verifierByName.underRule endRule).Always variants (PairsHold rooms.extractor rooms.safeguardExtractor fun places weights safeguard request => rooms.ValidOutput weights request.prompt request.reply ∧
      (rooms.setup places.1).IsVerdict (weights.at places.1) (safeguard.at places.1) request.prompt request.reply request.bits) keyedErrorForMany :=
  Final.OnRequests.Proof.byName (Once.Proof.kin rooms formed) (tested (Rooms.Proof.apart rooms)) few rooms.outer (Final.OnRequests.Proof.pick rooms) (fun _ => rfl)
    (fun h c π => ⟨congrArg (fun x : Check _ => (x.run >>= _).evaluate h) (Once.Proof.ended_eq rooms formed ..), fun _ _ => congrArg (Check.at h <| · >>= _) (Once.Proof.batch_eq rooms formed ..), fun _ => congrArg (Check.at h <| · >>= _) (Once.Proof.batch_eq rooms formed ..)⟩)
    fun c c' log π r w a g b u v => by
      obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms π.1.1.1 c log).1.symm.trans a)
      obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms π.1.1.1 c' log).2.symm.trans b); exact ⟨w, a', g, b', Rooms.Proof.valid u, v⟩
end KL.Final
