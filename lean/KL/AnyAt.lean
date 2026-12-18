-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyAt.lean: members that are fixed ahead, at a given public string, and with files for some slots only. After KL/AnyFiles and KL/StringFamily. -/
import KL.AnyFiles
import KL.StringFamily
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.AnyFiles
open FlashProve FlashProve.Compiler FlashProve.Compiler.Proof VerifiableInference HashCore HashCore.Game OffString Counted
open scoped ENNReal Classical
local notation "Bytes" => Compiler.Bytes
variable {N O V I : Type} [DecidableEq N]
namespace Member
variable (m : Member N O V) (σ : Bytes → Dig)
/-- The member at these values of its pieces. -/
def «at» : Member N O V :=
  { m with pieces := [], model := m.model.withString (m.string σ), guard := m.guard.withString (m.string σ), link := ⟨m.link.label, fun _ => m.link.rounds (m.string σ)⟩, link' := ⟨m.link'.label, fun _ => m.link'.rounds (m.string σ)⟩
           rounds := fun _ => m.rounds (m.string σ), tied := fun _ => m.tied σ, shown := fun _ => m.shown σ, Parts := fun _ => m.Parts σ, OnceParts := fun b _ => m.OnceParts b σ }
theorem side_at (τ b) : (m.at σ).side τ b = m.side σ b := by cases b <;> rfl
/-- The check of the batch, and of the files of some slots. -/
def opened (c : Commitment × Commitment) (π : ProofFiles × LinkFiles) (evidence : List Bytes) : Check (List (ℕ × V)) :=
  m.batch c π.1 π.2 >>= fun b => _root_.guard (evidence.length ≤ m.slots) >>= fun _ => evidence.mapM (m.protocol.slotRead b)
end Member
variable {M : I → Member N O V} {round total : ℝ≥0∞} {fine more} (R : Roster M round total fine more fun _ _ _ => True)
include R
theorem Roster.at {σ} (ok : fine σ) : Roster (fun i => (M i).at σ) round total (fun _ => True) more fun _ _ _ => True where
  labels i _ b := by rw [Member.side_at]; exact R.labels i σ b
  pieces _ := nofun
  slots := R.slots
  words := R.words
  samples i _ b := by rw [Member.side_at]; exact R.samples i σ b
  sound i _ := by have := R.sound i σ; rw [eq_true ok] at this; simp only [Member.side_at]; exact this
  joins i _ := R.joins i σ
  early _ _ _ _ _ _ _ _ _ := id
  sides i j _ b := by simp only [Member.side_at]; exact R.sides i j σ b
  points i j _ b := by simp only [Member.side_at]; exact R.points i j σ b
  tops i j _ := R.tops i j σ
  keys i k e := let K := R.keys i k e; ⟨⟨K.1.1, K.1.2.1, fun _ => K.1.2.2 σ⟩, K.2⟩
  parts i j L g u v k e k' e' f := let K := R.parts i j L g u v k e k' e' f; ⟨K.1, K.2.1, congrArg (fun P _ => P σ) K.2.2⟩
  onceKeys i b k e := let K := R.onceKeys i b k e; ⟨⟨K.1.1, K.1.2.1, fun _ => K.1.2.2 σ⟩, fun _ => by rw [Member.side_at]; exact K.2.1 σ, K.2.2⟩
  onceParts i j b s L g u v k e k' e' f := by
    have K := R.onceParts i j b s L g u (by cases s <;> exact v) k e k' (by cases s <;> exact e') f
    cases s <;> exact ⟨K.1, K.2.1, congrArg (fun P _ => P σ) K.2.2⟩
omit R in
theorem off_held {S : Type} {part : Committed N S} {link} (a : part.RegularTrees) (b : (part.via link).RegularTrees) {K : Option (Key N)} (key : ∀ k ∈ K, k.shape.Regular) (string c file later) :
    Off (Paths.Once.resolve part link (heldBy part link K) string c file later) Any := by
  rcases K with _ | k; · exact off_part a b ..
  refine seq (offGuardC _) fun _ _ => seq (P := Any) (off_whole (seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ =>
    seq (offLiftR (off_commitment part _)) fun _ _ => seq (offGuardR _) fun _ _ => seq (offLiftR (off_fileHashes part)) fun _ _ => seq (P := Any) (seq (off_unseal part _) fun _ _ =>
      seq (off_start (a.2.2 _ _) _ _ (List.forall_mem_cons.2 ⟨a.1, List.forall_mem_cons.2 ⟨seal_regular part, List.forall_mem_singleton.2 (key k rfl)⟩⟩)) fun _ _ => offGuardR _) fun _ _ => ret trivial)) fun _ _ => ?_
  cases later; · exact seq (offLiftC (off_keep ..)) fun _ _ => ret trivial
  exact seq (offGuardC _) fun _ _ => seq (off_first b ..) fun _ _ => seq (offLiftC (off_keep ..)) fun _ _ => ret trivial
omit R in
theorem held_at {S : Type} (part : Committed N S) (link K s c file later) : Paths.Once.resolve part link (heldBy part link K) s c file later =
    Paths.Once.resolve (part.withString s) ⟨link.label, fun _ => link.rounds s⟩ (heldBy (part.withString s) ⟨link.label, fun _ => link.rounds s⟩ K) [] c file later := by cases K <;> rfl
/-- **Under given values of the string, the checks are those at the string.** -/
theorem Roster.batch_shown {σ} (f h : Hash) (i) (e : (M i).string σ = (drawString (M i).pieces).evaluate f) (c files links) :
    Check.at (hashWithValues (shown f) h) ((M i).batch c files links) = Check.at h (((M i).at σ).batch c files links) := by
  obtain ⟨w, _, a, b, -⟩ := R.sound i σ
  refine .trans ?_ (OffAlg.evaluate_of_agree (fun _ => shown_off f h) (show Off (((M i).at σ).batch c files links) Any from ?_))
  · show _ = Check.at _ _
    simp only [Member.batch_eq, Member.inner, Member.resolve, Paths.resolve, Check.at_bind, Check.at_liftM, Option.bind_some, string_shown, ← e, held_at _ _ _ ((M i).string σ)]; rfl
  rw [Member.batch_eq]
  refine seq (P := Any) ?_ fun _ _ => seq (P := Any) (seq (offLiftC off_drawNothing) fun _ _ => seq (off_held (part := ((M i).at σ).model) (a false).1.trees (a false).2.1.trees (fun k m => (R.onceKeys i false k m).1.1) ..) fun _ _ =>
    seq (off_held (part := ((M i).at σ).guard) (a true).1.trees (a true).2.1.trees (fun k m => (R.onceKeys i true k m).1.1) ..) fun _ _ => ret trivial) fun _ _ =>
    seq (offLiftC off_drawNothing) fun _ _ => seq (off_check _ (show ((M i).at σ).model.RegularTrees from (a false).1.trees) ..) fun _ x => seq (off_check _ (show ((M i).at σ).guard.RegularTrees from (a true).1.trees) ..) fun _ y => off_whole <|
      seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (offLiftR (off_fileHashes _)) fun _ _ => seq (off_start (b.1 ..).trees _ _ ?_) fun _ _ => ret trivial
  · suffices k : ∀ K : Option (Key N), Off (K.elim (pure ()) Key.check) Any from seq (k _) fun _ _ => seq (k _) fun _ _ => k _
    rintro (_ | k); · exact ret trivial
    exact seq (offGuardC _) fun _ _ => seq (offLiftC (off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ => seq (offLiftC (off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ => seq (offLiftC (off_point ..)) fun _ _ => offGuardC _
  · refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨x, y⟩, fun q m => ?_⟩
    obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m); exact (R.keys i k a).1.1
theorem Roster.checks_shown {σ} (f h : Hash) (i) (e : (M i).string σ = (drawString (M i).pieces).evaluate f) (π) :
    (∀ c p o, Check.at (hashWithValues (shown f) h) ((M i).client c p o π) = Check.at h (((M i).at σ).client c p o π)) ∧
    ∀ c y, Check.at (hashWithValues (shown f) h) ((M i).opened c π y) = Check.at h (((M i).at σ).opened c π y) := by
  refine ⟨fun c p o => ?_, fun c y => ?_⟩ <;> simp only [Member.client, Member.opened, Check.at_bind, R.batch_shown f h i e] 
  · refine congrArg _ (funext fun b => ?_)
    refine OffAlg.evaluate_of_agree (fun _ => shown_off f h) (show Off ((M i).protocol.clientRest false p o π.1 b) Any from off_whole ?_)
    refine seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (P := Any) ?_ fun _ _ =>
      seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ => seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ length => seq (off_paths _ _ (List.forall_mem_singleton.2 length)) fun _ _ => offGuardR _
    split
    exacts [seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ => ret trivial, seq (offGuardR _) fun _ _ => seq (off_read _) fun _ _ => ret trivial]
  · refine congrArg _ (funext fun b => ?_)
    refine congrArg₂ Option.bind (by simp only [Check.at_guard]; rfl) (funext fun _ => OffAlg.evaluate_of_agree (fun _ => shown_off f h) (show Off (y.mapM ((M i).protocol.slotRead b)) Any from off_any (off_mapM (P := Any) fun _ _ => off_whole ?_)))
    refine seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ =>
      seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ _ => seq (offLiftR (off_hash (clear_tagged (by omega) (by omega) _))) fun _ length => seq (off_paths _ _ (List.forall_mem_singleton.2 length)) fun _ _ => ?_
    split
    exacts [ret trivial, offFailR]
/-- **Many proofs, each at a member of the prover's choice, with the files of some slots.** -/
theorem Roster.someSlots [Inhabited O] {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {variants : List Token → List (List Token)} {n queries fields : ℕ} (wide : ∀ prompt, (variants prompt).length ≤ n)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (narrow : ∀ x, (more x).length ≤ fields)
    {F Shared Read W G A : Type} (under : Commitment × A → F → Commitment × Commitment) (aim : Commitment × A → Commitment × Commitment) (who : F → I) (files : F → ProofFiles × LinkFiles) (mark : F → Option (List (ℕ × V)) → ℕ → Read)
    {shared : F → Shared} {check : Commitment × A → List Token → List Token → F → DeterministicOracleAlgorithm Bool}
    {read : Commitment × A → Shared → List Bytes → DeterministicOracleAlgorithm (ℕ → Option Read)} {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option G} {IsRight}
    (checks : ∀ h c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = (Check.at h ((M (who π)).client (under c π).1 p o (files π))).isSome)
    (reads : ∀ h c π evidence slot, DeterministicOracleAlgorithm.evaluate h (read c (shared π) evidence) slot =
      some (mark π (if (files π).1.safeguardCommitment = (under c π).2 then some ((Check.at h ((M (who π)).opened (under c π) (files π) evidence)).getD []) else none) slot))
    (gives : ∀ c log π p o r slot, (under c π = aim c → ∃ w ∈ (M (who π)).model.extractor (M (who π)).extract (aim c).1 log, (M (who π)).claim w p o ∧
      ∀ l ∈ r, ∃ g ∈ (M (who π)).guard.extractor (M (who π)).extract' (aim c).2 log, ∀ v, (slot, v) ∈ l → (M (who π)).IsRight w g p o v) → ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, IsRight w g p o (mark π r slot)) :
    VerdictsSoundAdaptiveAtEach (⟨F, Shared, List Bytes, Read, shared, fun π => number (((files π).1.client.drop 1).take 4), check, read⟩ : BitCheck A) variants e e' IsRight
      fun q k => q * round + k * (4 * round + total + 3 * (1 / 2 ^ 256)) + string + collisionErrorAt (10 + fields) (q + k * (queries + n * 35 + 2 ^ 32 * 34)) := by
  intro cq pq k State committer hc provider hp
  let bitCheck : BitCheck A := ⟨F, Shared, List Bytes, Read, shared, fun π => number (((files π).1.client.drop 1).take 4), check, read⟩
  let batch (c : Commitment × A) (π : F) := (M (who π)).batch ((under c π).1, (files π).1.safeguardCommitment) (files π).1 (files π).2
  let once (c : Commitment × A) (v : List Token × List Token × F × List Bytes) : DeterministicOracleAlgorithm (List (List Token × Bool) × List (Option (ℕ × V))) :=
    (M (who v.2.2.1)).protocol.thenAll (batch c v.2.2.1) false (variants v.1) v.2.1 (files v.2.2.1).1 (v.2.2.2 ++ .replicate ((M (who v.2.2.1)).slots - v.2.2.2.length) [])
  let seen' (c : Commitment × A) (π : F) (y : List Bytes) (r : List (Option (ℕ × V))) := if (files π).1.safeguardCommitment = (under c π).2 then
    some (if y.length ≤ (M (who π)).slots then ((r.take y.length).mapM id).getD [] else []) else none
  let told (c : Commitment × A) (v : List Token × List Token × F × List Bytes) (r : List (List Token × Bool) × List (Option (ℕ × V))) : List (List Token × Bool) × (ℕ → Option Read) :=
    ((variants v.1).map fun p => (p, decide ((p, true) ∈ r.1)), fun slot => some (mark v.2.2.1 (seen' c v.2.2.1 v.2.2.2 r.2) slot))
  have full {y : List Bytes} {s} (le : y.length ≤ s) : (y ++ List.replicate (s - y.length) []).length = s := by simp; omega
  have same : ∀ h (c : Commitment × A) v, (bitCheck.answer variants c v).evaluate h = told c v ((once c v).evaluate h) := by
    rintro h c ⟨p, o, π, evidence⟩
    rw [evaluate_answer]
    refine Prod.ext (List.map_congr_left fun v vm => congrArg (Prod.mk v) ((checks h c v o π).trans (Bool.eq_iff_iff.2 ?_))) (funext fun slot => (reads h c π evidence slot).trans (congrArg (some <| mark π · slot) ?_))
    · rw [decide_eq_true_iff, thenAll_yes h vm, Member.client, Check.at_bind]
    · dsimp only [seen', once]
      by_cases z : (files π).1.safeguardCommitment = (under c π).2; swap; · rw [if_neg z, if_neg z]
      rw [if_pos z, if_pos z, thenAll_evaluate, Member.opened, Check.at_bind]
      simp only [batch, z, Check.at_bind, Check.at_guard, Check.at_mapM]
      cases Check.at h ((M (who π)).batch (under c π) (files π).1 (files π).2); · simp only [Option.elim_none, List.take_nil, List.mapM_nil, Option.bind_none, Option.getD_none, Option.pure_def, Option.getD_some, ite_self]
      simp only [Option.elim_some, Option.bind_some]
      split; swap; · rfl
      rw [if_pos (full ‹_›), List.map_append, List.take_left' (List.length_map ..), option_mapM_id]; rfl
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (game (family M round fine more fun _ _ _ => True) (k := 10 + fields) (fun x => ((List.length_append ..).trans_le (add_le_add le_rfl (narrow x))).trans (le_max_right ..)) (Fine := fun g => fine (pieceOf g)) rare (aim · |>.1) (aim · |>.2) (n := k) (party := fun c s => (provider s).map id (told c)) (answer := once)
    (res := fun c log r => ∃ x ∈ r, ∃ q, (q, true) ∈ x.2.1 ∧ ¬ ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, IsRight w g q x.1.2.1 (mark x.1.2.2.1 (seen' c x.1.2.2.1 x.1.2.2.2 x.2.2) (bitCheck.slot x.1.2.2.1)))
    (E := {p | p}) hc (fun c s => (hp s).map _ _) (fun c v => ?_) fun h c s log sent H sends both ok yes => ?_)
  · show eventProbability ((committer.withQueryLog.bind fun a => ((provider a.1.2).interact (bitCheck.answer variants a.1.1)).bind fun r => .done (e a.1.1.1 a.2, e' a.1.1.2 a.2, r)).run h) _ ≤ _
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
    refine ManyProofsKit.ep_bind_le fun a => ?_
    rw [ep_map, ep_map]
    refine AdaptiveParty.interact_move id (told a.1.1) h _ _ (same h _) _ _ _ ?_
    rintro r ⟨p, o, proof, evidence, decisions, readings, variant, mem, yes, u, mu, no⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.1 mem
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((same h _ _).symm.trans e')
    obtain ⟨v, vm, e⟩ := List.mem_map.1 yes
    have e1 : v = variant := (Prod.mk.inj e).1
    have e2 := of_decide_eq_true (Prod.mk.inj e).2
    subst e1
    obtain rfl := Option.some.inj mu
    exact ⟨_, List.mem_map.2 ⟨_, hx, rfl⟩, v, e2, no⟩
  · refine thenAll_bound (rest := fun _ => failure) ?_ ⟨R.slots _, le_rfl⟩ (wide _)
    rw [OptionT.run_bind, Option.elimM]
    have := FewAlg.queryBound (show FewAlg (batch c v.2.2.1).run queries _ from few ..)
    rw [← bind_pure (OptionT.run _)] at this
    exact bound_swap (k := 0) (fun b m _ => by cases b <;> cases m <;> trivial) _ _ this
  · have ended := both _ List.mem_cons_self
    have good : Game.Good (places more) H := ended.good
    have logged : ∀ x ∈ sent, Logged h H (Compiler.asks h (once c x)) := fun x mx y hy => ended.logged y (List.mem_flatMap.2 ⟨x, mx, hy⟩)
    obtain ⟨x, me, q, mem, no⟩ := yes
    obtain ⟨⟨p, o, π, evidence⟩, mv₀, rfl⟩ := List.mem_map.1 me
    have shown : ¬ (family M round fine more fun _ _ _ => True).Clean (short (fn h)) H := fun nb => by
      have l₀ := logged _ mv₀
      dsimp only [once, seen'] at mem no l₀
      rw [thenAll_evaluate] at mem no
      rw [thenAll_asks] at l₀
      rcases eb : Check.at h (batch c π) with _ | ⟨root, outcome⟩
      · rw [eb] at mem
        cases mem
      rw [eb, Option.elim_some] at mem no l₀
      rw [logged_append, logged_append] at l₀
      obtain ⟨q', hq, z⟩ := List.mem_map.1 mem
      obtain ⟨rfl, pass⟩ := Prod.mk.inj z
      obtain ⟨⟨⟩, pass⟩ := Option.isSome_iff_exists.1 pass
      obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := (M (who π)).protocol.toProtocol) good (Check.does_of_at pass) fun y hy => l₀.2.1 y (List.mem_flatMap.2 ⟨q', hq, hy⟩)
      obtain ⟨-, y, y', ⟨my, my'⟩, w, ew, all⟩ := R.shows (who π) good (fun _ => trivial) ended.of ok nb (Check.does_of_at eb) l₀.1
      have s := sealed (Fits := fun _ => True) ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, R.words _ _ _ _ _ _ holds⟩
      obtain ⟨g, eg, right⟩ := all _ lt _ s q' rfl holds
      have p := (R.priced (who π) (pieceOf (short (fn h)))).1
      refine no (gives _ _ π _ _ _ _ fun at' => ?_); rw [at'] at my ⊢
      refine ⟨w, (ended.extractor _ _ (p false).1.1 my.1 my.2).trans ew, right.1, fun l hl => ?_⟩
      obtain ⟨z, hl⟩ := Option.ite_none_right_eq_some.1 hl; obtain rfl := Option.some.inj hl
      refine ⟨g, ((both (aim c).2 (by simp)).extractor _ _ (p true).1.1 (z ▸ my'.1) my'.2).trans eg, fun u mem' => right.2 u ?_⟩
      split at mem'; swap; · cases mem'
      rename_i le; dsimp only at mem'
      rw [if_pos (full le), List.map_append, List.take_left' (List.length_map ..), option_mapM_id] at mem'
      rw [if_pos (full le)] at l₀
      generalize hm : List.mapM (m := Option) _ evidence = vs at mem'; cases vs; · cases mem'
      obtain ⟨file, mf, ef⟩ := (mem_of_mapM hm).2 _ mem'
      exact ((slot_read (protocol := (M (who π)).protocol.toProtocol) (Check.does_of_at ef)).2 _ H good fun y hy => l₀.2.2 y (List.mem_flatMap.2 ⟨file, List.mem_append_left _ mf, hy⟩)).2 _ _ s
    refine ⟨shown, (sum_toFinset_le _ _).trans ?_⟩
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine (List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 fun x mx => ?_)).trans (by rw [List.length_map, nsmul_eq_mul]; gcongr; exact sends_le ((hp s).map _ _) sends)
    have l := logged x mx
    dsimp only [once, Function.comp] at l ⊢
    rw [thenAll_asks] at l ⊢
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ H (qs := Option.elim ..) ?_, add_zero]
    · exact R.costs _ good (fun _ => trivial) shown _ _ (logged_append.1 l).1
    cases Check.at h (batch c x.2.2.1) with
    | none => exact silent_nil
    | some b =>
      refine silent_append.2 ⟨fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent (M (who x.2.2.1)).protocol.toProtocol false p _ _ b h y hy, ?_⟩
      split
      · exact fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent (M (who x.2.2.1)).protocol.toProtocol b file h y hy
      · exact silent_nil
end KL.AnyFiles
