-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsLists.lean: lemmas in the older game of a service (KL/FinalOlder). For the provider that hands out bits, scores and bits tell little, and nothing is learned beyond the lists read off the key's text. After KL/FinalOnceAlike. -/
import KL.FinalBitsAlike
import KL.EntryTold
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference Bits.Proof
open StatementLanguage (Learned Statement)
variable {setup : Setup} {kinds : ℕ → Bool} {rooms : Rooms kinds}
/-- The shown bits at the slots of the served corrupted requests. -/
def ownBits (scores : List (Option ℕ)) (numbers : List ℕ) (shown : Option (List ℕ)) : List (Option ℕ) := (servedSlots (some (scores.map (·.isSome), numbers))).map fun slot => shown.bind (·[slot]?)
/-- **What a word tells of a batch**: own bits are these. -/
def Provider.toldWithBits (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights) (batch : VerifiableInference.Batch setup.Places) : Learned → Told setup.Places
  | .ownBits => .scores (ownBits (provider.scores weights batch) (Provider.numbers batch) (some (provider.shownVerdicts safeguard weights batch.mode batch.members)))
  | word => provider.told safeguard weights batch word
def Rooms.Provider.toldWithBits (provider : rooms.Provider) (safeguard : rooms.Safeguard) (weights : rooms.Weights) (batch : VerifiableInference.Batch (Option rooms.Places)) (asked : rooms.Places) : Learned → Told rooms.Places
  | .ownBits => .scores (ownBits (batch.corrupted.map (provider.scoreIn safeguard weights batch)) (Final.Provider.numbers batch) (provider.verdictsIn safeguard weights batch))
  | word => provider.told safeguard weights batch asked word
theorem Bits.Proof.masked {scores numbers a b C} (e : ownBits scores numbers (some a) = ownBits scores numbers (some b)) (f : Option ℕ → C) : let served := servedSlots (some (scores.map (·.isSome), numbers))
    (fun slot => if slot ∈ served then some (f a[slot]?) else none) = fun slot => if slot ∈ served then some (f b[slot]?) else none :=
  funext fun slot => ite_congr rfl (fun m => congrArg (some <| f ·) (List.map_inj_left.1 e slot m)) fun _ => rfl
namespace Once
variable [Lifetime] (formed : setup.FormedOnce) (provider : Provider setup)
include formed
/-- **Scores and own bits tell little**, if the shown bits have so many values and no slot is asked. -/
theorem scoresAndBitsTellLittle {budget : LinkBudget} (renews : provider.Renews budget) {W : Type} [Fintype W] (secret : W → setup.Weights) (safeguard : W → setup.Safeguard) (endTokens : W → _) (routine : ∀ i, Routine setup provider.plans (safeguard i) (secret i)) (k values : ℕ)
    (small : ∀ i places members, ∀ verdict ∈ Provider.shownVerdicts { provider with endTokens := endTokens i } (safeguard i) (secret i) places members, verdict < values)
    (run : Run ((keyedTurns setup.Places).withBits SlotOpening) { provider.limitsWithLinks with parts := 0 }) (most : ∀ view, ∀ batch ∈ run.scheduler view, batch.corrupted.length ≤ k) (guess : ServiceView _ → W) :
    ∑ i, Prob ((Provider.onceServiceWithLinks { provider with endTokens := endTokens i } (routine i) budget).handsBitsInTurns.world.experiment run.scheduler run.adversary run.batchCount) {view | guess view = i} ≤
      (((43 * (values + 1)) ^ k : ℕ) : ℝ≥0∞) ^ run.batchCount + Fintype.card W * (keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166) := by
  let P i : Provider setup := { provider with endTokens := endTokens i }
  let read {n} (x : Fin (n + 1)) : Option ℕ := if x.val < n then some x.val else none
  have reads {n} (y : Option ℕ) (h : ∀ c ∈ y, c < n) : ∃ x : Fin (n + 1), read x = y := by
    cases y; exacts [⟨.last n, if_neg (lt_irrefl _)⟩, ⟨⟨_, (h _ rfl).trans (Nat.lt_succ_self _)⟩, if_pos (h _ rfl)⟩]
  let told (batch : VerifiableInference.Batch (Option setup.Places)) : Finset (((List (Option ℕ) × Option (List Bool × List ℕ)) × (ℕ → Option (Option (Option ℕ)))) × Unit) := Finset.univ.image fun f : Fin batch.corrupted.length → Fin (42 + 1) × Fin (values + 1) =>
    let scores := List.ofFn fun i => read (f i).1; let now := batch.mode.map fun _ => (scores.map (·.isSome), Provider.numbers batch)
    (((scores, now), fun slot => if slot ∈ servedSlots now then some (some (((Provider.numbers batch).zip (List.ofFn fun i => read (f i).2)).lookup slot).join) else none), ())
  have hides i := noAsks ((servesWithBits formed provider (P i) rfl _ _ (routine i)).2 budget renews).2
  refine guesses_le (values := (43 * (values + 1)) ^ k) _ (fun i => withoutAsks ((P i).bitsLeakWithLinks (safeguard i) (secret i))) told _
    hides run (Nat.one_le_pow _ _ (by omega)) (fun v b m => ?_) (fun v b m i x hx => ?_) guess
  · refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) (most v b m)
  obtain ⟨_ | places, members⟩ := b <;> simp only [withoutAsks, Provider.bitsLeakWithLinks, bitsLeak, Provider.leakWithLinks, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hx <;> subst hx <;> simp only [told, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
  · exact ⟨fun _ => (.last _, 0), Prod.ext (Prod.ext (Prod.ext (List.ext_getElem (by simp) fun _ _ _ => by simp [read]) rfl) (funext fun _ => by simp [servedSlots])) rfl⟩
  let b : VerifiableInference.Batch (Option setup.Places) := ⟨some places, members⟩; let shown := (P i).shownVerdicts (safeguard i) (secret i) places members
  choose f hf using fun r => reads ((P i).score (secret i) r) fun c e => (by simpa using List.mem_rotate.1 (List.mem_of_find?_eq_some e) : c < 42)
  choose g hg using fun slot : ℕ => reads shown[slot]? fun c e => small i places members c (List.mem_of_getElem? e)
  have long : (Provider.numbers b).length = b.corrupted.length := by
    simp only [Provider.numbers, VerifiableInference.Batch.corrupted, List.length_map, ← List.countP_eq_length_filter]; exact (List.countP_map (f := Prod.fst) (p := Prod.snd) (l := members.zipIdx)).symm.trans (by rw [List.zipIdx_map_fst])
  have scores : (List.ofFn fun j : Fin b.corrupted.length => read (f b.corrupted[j])) = (P i).scores (secret i) b := List.ext_getElem (by simp [Provider.scores]) fun n _ _ => by simp [Provider.scores, hf]
  have own : (List.ofFn fun j : Fin b.corrupted.length => read (g ((Provider.numbers b).getD j 0))) = (Provider.numbers b).map (shown[·]?) := List.ext_getElem (by simp [long]) fun n u _ => by simp at u; simp [hg, long, u]
  refine ⟨fun j => (f b.corrupted[j], g ((Provider.numbers b).getD j 0)), ?_⟩
  dsimp only; erw [scores, own]
  refine congrArg (fun z => ((_, z), ())) (funext fun slot => ite_congr rfl (fun m => congrArg (some <| some ·) ?_) fun _ => rfl)
  have m : slot ∈ Provider.numbers b := let ⟨x, u, e⟩ := List.mem_map.1 m; e ▸ (List.of_mem_zip (List.mem_filter.1 u).1).2
  clear * - m; revert m; induction Provider.numbers b <;> simp_all [List.lookup_cons, shown]
  rename_i ih; rintro (rfl | h); · simp
  split <;> simp_all [shown]
/-- **Nothing is learned beyond the lists**, if the text is read with own bits (each key's text is; the lists are read off its spec without judges): the first list without asks, both lists with asks for any slots. -/
theorem listsAreCompleteWithBits {safeguard weights} (routine : Routine setup provider.plans safeguard weights) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (tells : Entry.tellsOwnBits (some text)) : ∃ statement : Statement, text = Says.printed statement ∧
    Says.Legible statement ∧
    ∀ other : Provider setup, other.plans = provider.plans → ∀ safeguard' weights' (routine' : Routine setup other.plans safeguard' weights'),
    (let error := keyedHidingError setup + 1 / 2 ^ 151
      let Alike (words : List Learned) limits := AlikeWhere (provider.onceService routine).handsBits (other.onceService routine').handsBits
        (fun batch => words.map (provider.toldWithBits safeguard weights batch)) (fun batch => words.map (other.toldWithBits safeguard' weights' batch)) limits (error + error)
      Alike statement.clientLearns { provider.limits with parts := 0 } ∧ Alike (statement.clientLearns ++ statement.bitsShown) provider.limits) ∧
    let told (words : List Learned) (provider : Provider setup) safeguard weights (batch : VerifiableInference.Batch (Option setup.Places)) :=
      (batch.corrupted, batch.mode.map fun places => words.map (provider.toldWithBits safeguard weights ⟨places, batch.members⟩))
    ∀ budget, provider.Renews budget → let error := keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166
      let Alike words limits := AlikeWhere (provider.onceServiceWithLinks routine budget).handsBitsInTurns (other.onceServiceWithLinks routine' budget).handsBitsInTurns
        (told words provider safeguard weights) (told words other safeguard' weights') limits (error + error)
      Alike statement.clientLearns { provider.limitsWithLinks with parts := 0 } ∧ Alike (statement.clientLearns ++ statement.bitsShown) provider.limitsWithLinks := by
  obtain ⟨S, s, c, u⟩ := Final.Proof.lists read; have listed := (Entry.tellsOwnBits_iff s.2).1 (s.1 ▸ tells)
  refine ⟨S, s.1, s.2, fun other e g w r' => ?_⟩; have k := lookAlikeWithBits formed provider other e routine r'
  have client (b b') (h : ∀ x ∈ S.clientLearns, provider.toldWithBits safeguard weights b x = other.toldWithBits g w b' x) : b.mode = b'.mode ∧ b.corrupted = b'.corrupted ∧ provider.scores weights b = other.scores w b' ∧ Provider.numbers b = Provider.numbers b' ∧
      ownBits (other.scores w b') (Provider.numbers b') (some (provider.shownVerdicts safeguard weights b.mode b.members)) = ownBits (other.scores w b') (Provider.numbers b') (some (other.shownVerdicts g w b'.mode b'.members)) := by
    have bits := Told.scores.inj (h _ listed); replace h x m := h x (c m)
    have y := Told.scores.inj (h .ownScores (.tail _ (.head _))); have z := Told.numbers.inj (h .orderInBatch (by simp [Says.stated, Says.learnt]))
    refine ⟨?_, Told.requests.inj (h .ownRequests (.head _)), y, z, by rwa [y, z] at bits⟩
    by_cases y : setup.shared → setup.schedules.spans = 0; swap
    · obtain ⟨y, n⟩ := Classical.not_imp.1 y; rw [read.kind] at y
      exact Told.places.inj (h .otherLengthClasses (List.mem_append_left _ (List.mem_append_right _ (by rw [if_neg (by simp_all)]; exact .head _))))
    · exact Final.Proof.onePlace y ..
  have all (b b') (h : ∀ x ∈ S.clientLearns ++ S.bitsShown, provider.toldWithBits safeguard weights b x = other.toldWithBits g w b' x) : provider.shownVerdicts safeguard weights b.mode b.members = other.shownVerdicts g w b'.mode b'.members :=
    (Final.Proof.shown_eq provider safeguard weights b).trans ((congrArg _ (Final.Proof.sameShown u fun x m k => by have := h x (List.mem_append_right _ m); cases x <;> first | exact this | cases k)).trans (Final.Proof.shown_eq other g w b').symm)
  refine ⟨⟨Final.Proof.alikeWhere k.1.1.2 fun b b' h => ?_, Final.Proof.alikeWhere k.1.1.1 fun b b' h => ?_⟩, fun n r => ⟨Final.Proof.alikeWhere (k.2 n r).1.2 fun ⟨m, l⟩ ⟨m', l'⟩ h => ?_, Final.Proof.alikeWhere (k.2 n r).1.1 fun ⟨m, l⟩ ⟨m', l'⟩ h => ?_⟩⟩
  · obtain ⟨a, x, y, z, v⟩ := client _ _ (List.map_inj_left.1 h)
    simp only [withoutAsks, Provider.bitsLeak, bitsLeak, Provider.leakWithBits, PMF.pure_map, y, z]
    exact Prod.ext a (Prod.ext x (congrArg (fun f => PMF.pure ((_, f), ())) (Bits.Proof.masked v id)))
  · have h := List.map_inj_left.1 h; obtain ⟨a, x, y, z, -⟩ := client _ _ fun _ m => h _ (List.mem_append_left _ m)
    simp only [Provider.bitsLeak, bitsLeak, Provider.leakWithBits, PMF.pure_map, y, z, all _ _ h]
    exact Prod.ext a (Prod.ext x rfl)
  all_goals obtain ⟨x, h⟩ := Prod.mk.inj h; cases m <;> cases m' <;> simp only [Option.map, Option.some.injEq, reduceCtorEq, List.map_inj_left] at h <;>
    simp only [withoutAsks, Provider.bitsLeakWithLinks, bitsLeak, Provider.leakWithLinks, PMF.pure_map]
  · rw [x]
  · obtain ⟨a, -, y, z, v⟩ := client _ _ h
    exact Prod.ext (congrArg some a) (Prod.ext x (by erw [y, z]; exact congrArg (fun f => PMF.pure ((_, f), ())) (Bits.Proof.masked v some)))
  · rw [x]
  obtain ⟨a, -, y, z, -⟩ := client _ _ fun _ m => h _ (List.mem_append_left _ m)
  exact Prod.ext (congrArg some a) (Prod.ext x (by have v := all _ _ h; dsimp only at v ⊢; erw [y, z, v]; rfl))
end Once
/-- **For rooms.** The text is one room's. -/
theorem Rooms.Once.listsAreCompleteWithBits [Lifetime] (formed : rooms.FormedOnce) (provider other : rooms.Provider) (same : other.plans = provider.plans ∧ other.first = provider.first)
    (room) (long : (rooms.files room).layout.lineup.lengthy) {pin texts text tokens} (read : (rooms.setup room).Read pin texts (some text) tokens) (tells : Entry.tellsOwnBits (some text)) : ∃ statement : Statement, text = Says.printed statement ∧
    Says.Legible statement ∧
    ((.mode ∈ statement.clientLearns ∨ ∀ one ∈ [provider, other], ∀ weights safeguard asked requests, one.pick weights safeguard asked requests = asked) → ∀ budget, provider.Renews budget → ∀ safeguard safeguard' weights weights'
      (routine : Routine provider.toStaff safeguard weights) (routine' : Routine other.toStaff safeguard' weights'), provider.PicksBy routine ∧ other.PicksBy routine' → let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + Lifetime.turns / 2 ^ 166
    let told (words : List Learned) (one : rooms.Provider) safeguard weights (batch : VerifiableInference.Batch (Option rooms.Places)) := (batch.corrupted, batch.mode.map fun asked => words.map (one.toldWithBits safeguard weights batch asked))
    let Alike words limits := AlikeWhere (Service.handsBitsInTurns (provider.onceService routine budget)) (Service.handsBitsInTurns (other.onceService routine' budget))
      (told words provider safeguard weights) (told words other safeguard' weights') limits (error + error)
    Alike statement.clientLearns { provider.limits with parts := 0 } ∧ Alike (statement.clientLearns ++ statement.bitsShown) provider.limits) := by
  obtain ⟨S, s, c, u⟩ := Final.Proof.lists read; have listed := (Entry.tellsOwnBits_iff s.2).1 (s.1 ▸ tells)
  refine ⟨S, s.1, s.2, fun mode n r safeguard g weights w routine routine' picks => ?_⟩; intro _ _ _
  have client (b b' m m') (h : ∀ x ∈ S.clientLearns, provider.toldWithBits safeguard weights b m x = other.toldWithBits g w b' m' x) : let p := provider.pick weights safeguard m (b.members.map (·.1)); let q := other.pick w g m' (b'.members.map (·.1))
      m = m' ∧ p = q ∧ b.corrupted.map (provider.score weights p.1) = b'.corrupted.map (other.score w q.1) ∧ Final.Provider.numbers b = Final.Provider.numbers b' ∧ provider.toldWithBits safeguard weights b m .ownBits = other.toldWithBits g w b' m' .ownBits := by
    have e : m = m' := Told.places.inj (h .otherLengthClasses (c <| List.mem_append_left _ <| List.mem_append_right _ (by rw [if_neg fun k => k.2 long]; exact .head _)))
    exact ⟨e, mode.elim (fun k => Told.places.inj (h _ k)) fun k => (k _ (.head _) ..).trans (e.trans (k _ (.tail _ (.head _)) ..).symm), Told.scores.inj (h .ownScores (c <| .tail _ (.head _))), Told.numbers.inj (h .orderInBatch (c (by simp [Says.stated, Says.learnt]))),
      h _ listed⟩
  have both := (lookAlikeWithBits formed provider other same n r).1 routine routine' picks
  simp only [Bool.false_eq_true, if_false, add_zero] at both
  have lift {A B : Type} {a a' : A} {z z' : B} {served : A → List ℕ} {C} {bit : B → ℕ → C} (x : a = a') (y : (fun slot => if slot ∈ served a' then some (bit z slot) else none) = fun slot => if slot ∈ served a' then some (bit z' slot) else none) :
      (a, fun slot => if slot ∈ served a then some (bit z slot) else none) = (a', fun slot => if slot ∈ served a' then some (bit z' slot) else none) := by rw [x, y]
  refine ⟨Final.Proof.alikeWhere both.2 fun ⟨m, l⟩ ⟨m', l'⟩ h => ?_, Final.Proof.alikeWhere both.1 fun ⟨m, l⟩ ⟨m', l'⟩ h => ?_⟩ <;>
    obtain ⟨x, h⟩ := Prod.mk.inj h <;> cases m <;> cases m' <;> simp only [Option.map, Option.some.injEq, reduceCtorEq, List.map_inj_left] at h <;>
    simp only [withoutAsks, Provider.bitsLeak, bitsLeak, Provider.leak, PMF.pure_map] <;> refine Prod.ext ?_ (Prod.ext x (congrArg PMF.pure ?_))
  · rfl
  · rw [x]
  · exact congrArg some (client _ _ _ _ h).1
  · obtain ⟨-, p, y, z, v⟩ := client _ _ _ _ h
    have v := Told.scores.inj v; erw [y, z] at v
    exact Prod.ext (lift (served := fun a : Option rooms.Places × List (Option ℕ) × Option (List Bool × List ℕ) => servedSlots a.2.2) (bit := bitsInTurn) (Prod.ext (congrArg some p) (by dsimp only; erw [y, z])) (Bits.Proof.masked v some)) rfl
  · rfl
  · rw [x]
  · exact congrArg some (client _ _ _ _ fun _ m => h _ (List.mem_append_left _ m)).1
  obtain ⟨a, p, y, z, t⟩ := client _ _ _ _ fun _ m => h _ (List.mem_append_left _ m)
  have t := Told.scores.inj t; erw [y, z] at t
  refine Prod.ext (lift (served := fun a : Option rooms.Places × List (Option ℕ) × Option (List Bool × List ℕ) => servedSlots a.2.2) (bit := bitsInTurn) (Prod.ext (congrArg some p) (by dsimp only; erw [y, z])) (Bits.Proof.masked t some)) (congrArg (bitsInTurn <| some ·) ?_)
  have far (i) {P l x} : Told.ofVerdicts (Places := P) (rooms.further i) l x = .ofVerdicts (rooms.further room) l x ∧ (rooms.setup i).shown = (rooms.setup room).shown := by
    have := (rooms.settings i).trans (rooms.settings room).symm; unfold PublicFiles.shown; simp only [setup]; revert this
    rcases rooms.further i with _ | ⟨_, _⟩ <;> rcases rooms.further room with _ | ⟨_, _⟩ <;> rintro ⟨⟩ <;> exact ⟨by cases x <;> rfl, rfl⟩
  have v := Final.Proof.sameShown u fun x m k => by have := h x (List.mem_append_right _ m); cases x <;> first | exact (far _).1.symm.trans (this.trans (far _).1) | cases k
  rw [← p] at v; simp only [List.map_map, Function.comp_def, List.map_inj_left] at v; simp only [PublicFiles.shownAt, fun i => (far i (P := Unit) (l := []) (x := .bits)).2]
  dsimp only at p ⊢; rw [← p, List.map_congr_left fun i m => congrArg (ite _ 0) (v i m)]
end KL.Final
