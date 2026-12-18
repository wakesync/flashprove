-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkFit.lean: the late link that goes on with an empty file where a first attempt is dropped; its cut (failed searches only), its file from its draws, and the
premises of its layout.
-/
import Hide.Twin2.StartAbortL
import Hide.Twin2.LinkLaid
import Hide.Twin2.LinkUnder
import Hide.Twin2.CountsL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

/-! ## 1. Generic parts -/

theorem draws_support {K X : Type} [Inhabited X] (q : PMF X) : ∀ (l : List K) (u : K → X), u ∈ (draws q l).support ↔ (∀ k ∈ l, u k ∈ q.support) ∧ ∀ k ∉ l, u k = default
  | [], u => by
    rw [draws, PMF.mem_support_pure_iff]
    exact ⟨fun e => ⟨nofun, fun _ _ => e ▸ rfl⟩, fun h => funext fun k => h.2 k List.not_mem_nil⟩
  | a :: l, u => by
    rw [draws, PMF.mem_support_bind_iff]
    refine ⟨fun ⟨g, hg, m⟩ => ?_, fun h => ⟨Function.update u a (if a ∈ l then u a else default), (draws_support q l _).2 ⟨fun k m => ?_, fun k m => ?_⟩,
      (PMF.mem_support_map_iff _ _ _).2 ⟨u a, h.1 a List.mem_cons_self, by rw [Function.update_idem, Function.update_eq_self]⟩⟩⟩
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
      obtain ⟨on, off⟩ := (draws_support q l g).1 hg
      refine ⟨fun k m => ?_, fun k m => ?_⟩
      · by_cases e : k = a
        · rw [e, Function.update_self]; exact hx
        · rw [Function.update_of_ne e]; exact on k ((List.mem_cons.1 m).resolve_left e)
      · rw [Function.update_of_ne fun e : k = a => m (e ▸ List.mem_cons_self)]
        exact off k fun m' => m (List.mem_cons_of_mem _ m')
    · by_cases e : k = a
      · subst e; rw [Function.update_self, if_pos m]; exact h.1 k List.mem_cons_self
      · rw [Function.update_of_ne e]; exact h.1 k (List.mem_cons_of_mem _ m)
    · by_cases e : k = a
      · subst e; rw [Function.update_self, if_neg m]
      · rw [Function.update_of_ne e]; exact h.2 k fun m' => (List.mem_cons.1 m').elim e m

theorem draws_join {K X : Type} [Inhabited X] {q : PMF X} {l : List K} {u u' : K → X} (P : K → Prop) (a : u ∈ (draws q l).support) (b : u' ∈ (draws q l).support) :
    (fun k => if P k then u k else u' k) ∈ (draws q l).support := by
  rw [draws_support] at a b ⊢
  refine ⟨fun k m => ?_, fun k m => ?_⟩ <;> split_ifs
  exacts [a.1 k m, b.1 k m, a.2 k m, b.2 k m]

theorem joinS_support {keys : List HeldKey} {σ₀ σ : Salts2} (a : σ₀ ∈ (saltsLaw keys).support) (b : σ ∈ (saltsLaw keys).support) : joinS linkOwnS σ₀ σ ∈ (saltsLaw keys).support := by
  have a := both_pos (p := draws (lawOf (drawBytes 32)) keys) (q := draws (lawOf (drawBytes 32)) keys) a
  have b := both_pos (p := draws (lawOf (drawBytes 32)) keys) (q := draws (lawOf (drawBytes 32)) keys) b
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, draws_join linkOwnS b.1 a.1, (PMF.mem_support_map_iff _ _ _).2 ⟨_, draws_join linkOwnS b.2 a.2, rfl⟩⟩

theorem joinL_support {S : Finset At} {ω₀ ω : At → Digest} (a : ω₀ ∈ (labLaw S).support) (b : ω ∈ (labLaw S).support) : joinL linkOwn ω₀ ω ∈ (labLaw S).support := by
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 a
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 b
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨fun c => if linkOwn c.1 then y c else x c, (by simp [Prob.unif]), funext fun c => ?_⟩
  simp only [joinL]
  split_ifs <;> rfl

theorem runL_known {α : Type} {t : Table} : ∀ {p : Alg α}, Asked t p → runL p t = PMF.pure (p.evaluate (asHash t), t, [])
  | .done _, _ => rfl
  | .query x next, ⟨d, e, rest⟩ => by
    rw [runL, answer_of_some e, PMF.pure_bind, runL_known rest, PMF.pure_map]
    simp only [e, reduceCtorEq, if_false, List.nil_append, DeterministicOracleAlgorithm.evaluate, asHash, Option.getD_some]

section marked
variable {Mode Published Outcome Verdict Report LinkFile : Type} {verdictOf : Report → Option Verdict} {drafter : Drafter Mode Published Outcome Verdict Report verdictOf}
  {programmed : BitString → Prop} {maker : MakerI Mode Published Outcome Report} {table : Table} {slotsOf : Mode → ℕ} {slots : ℕ} {rowsOf : maker.Kept → Entries}
  {link : maker.Kept → ℕ → FileLaw (LinkFile × maker.Kept)}

/-- A link aborts at its cut or at a misfit. -/
theorem marked_link_le {good most t s} (knows : Knows maker rowsOf good most t s) (functional : Functional (rowsOf s.2.1)) (n : ℕ)
    (rows : ∀ r, fileO s.1.table (link s.2.1 n) (some r) ≠ 0 → ∀ e ∈ r.1.again, e ∈ rowsOf s.2.1) :
    markedLink drafter programmed maker table slotsOf slots link s n none ≤ link s.2.1 n none + eventProbability (fileO s.1.table (link s.2.1 n)) (Misfit programmed s.2.2) :=
  cut_or_misfit (fun _ fits e => nomatch (if_neg (not_not.2 fits)).symm.trans e) fun r ne fits => by
    obtain ⟨program, a, run⟩ := fileO_some ne
    have row := rows r ne
    have old (e) (m : e ∈ r.1.again) : layer r.2.1 (tableOf s.2.2) e.1 ≠ none := by
      have := knows.2.1 e (row e m)
      rw [layer_ne] at this ⊢
      exact this.imp_left fun h => (runL_ne _ _ _ run _).2 (.inl h)
    intro e m e' m' same
    rcases List.mem_append.1 m with m | m <;> rcases List.mem_append.1 m' with m' | m'
    · exact congrArg Prod.snd (List.inj_on_of_nodup_map fits.1 (List.mem_append_left _ m) (List.mem_append_left _ m') same)
    · exact (old e' m' (same ▸ fits.2 e (List.mem_append_left _ m))).elim
    · exact (old e m (same ▸ fits.2 e' (List.mem_append_left _ m'))).elim
    · exact functional e (row e m) e' (row e' m') same

end marked

/-! ## 2. The late link -/

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)
  (v : BitString → Option Digest) (secrets : Secrets) (string : List Bytes) (keys : List HeldKey)

/-- The first attempts of a link are kept. -/
def KeptData (d : (At → Digest) × Holds' honest) : Prop := ∀ entry ∈ d.2.1.zipIdx, (heldPlay d.1 entry.2 entry.1).result.2 = true

/-- **The late link**: where a first attempt is dropped it is an empty file that changes nothing. -/
def linkAtS' (k : KeptS later) (n : ℕ) (x : LinkDrawS later) : Option (Alg (Filed (List ProofFiles × KeptS later))) :=
  if KeptData honest (linkData honest later secrets string keys k.1 n x) then linkAtS honest later v secrets string keys k n x else some (pure ⟨([], k), [], [], []⟩)

variable {honest later v secrets string keys}

/-- **The late link misfits** with at most a bound that holds at the hashes and the table that it meets. -/
theorem link_misfit_of (S : Finset At) (k : KeptS later) (n : ℕ) {t : Table} (first : Entries) (pre : Asked t ((preOf (protocol honest.first)).withValues v)) {B : ℝ≥0∞}
    (each : eventProbability (linkDrawsS later S keys) {x | let d := linkData honest later secrets string keys k.1 n x
      let file := linkFiledV honest later string d.1 d.2 (hashesOn honest v t)
      startOk honest d.1 d.2.1 ∧ ¬ (Fits (file.now ++ file.shut) (layer t (tableOf first)) ∧ ∀ e ∈ file.now ++ file.shut, Quiet4 e.1)} ≤ B) :
    eventProbability (fileO t ((linkDrawsS later S keys).map (linkAtS' honest later v secrets string keys k n))) (Misfit (HasUse [6, 23, 24, 26]) first) ≤ B := by
  refine le_trans ?_ each
  rw [fileO, obind, PMF.bind_map, event_eq, event_eq, tsum_bind]
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl ?_
  rw [← event_eq]
  simp only [Function.comp, linkAtS', linkAtS, fileLV, preOf_after]
  split_ifs with kept ok
  · simp only [Option.map_some, Option.elim_some]
    rw [show ∀ (p : Alg (Bytes × Bytes)) f g, DeterministicOracleAlgorithm.bind (p >>= f) g = p >>= fun a => (f a).bind g from fun p f g => DOA.bind_assoc f g p]
    erw [runL_map]
    rw [runL_known pre, PMF.pure_map, PMF.pure_map, event_eq, tsum_eq_single _ fun o ne => by rw [PMF.pure_apply_of_ne _ _ ne, zero_mul], PMF.pure_apply_self, one_mul]
    by_cases bad : x ∈ {x | let d := linkData honest later secrets string keys k.1 n x
        let file := linkFiledV honest later string d.1 d.2 (hashesOn honest v t)
        startOk honest d.1 d.2.1 ∧ ¬ (Fits (file.now ++ file.shut) (layer t (tableOf first)) ∧ ∀ e ∈ file.now ++ file.shut, Quiet4 e.1)}
    · rw [Set.indicator_of_mem bad]
      exact Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one
    · rw [Set.indicator_of_notMem]
      · exact zero_le
      · rintro ⟨r, e, no⟩
        obtain rfl := Option.some.inj e
        exact bad ⟨ok, fun good => no ⟨good.1, fun e m => good.2 e (List.mem_append_right _ m)⟩⟩
  · simp only [Option.map_none, Option.elim_none]
    exact (event_support _ (F := ∅) fun o nz h => by obtain ⟨r, e, -⟩ := h; rw [pure_mass nz] at e; cases e).trans (by simp [eventProbability])
  · simp only [Option.elim_some]
    refine (event_support _ (F := ∅) fun o nz h => ?_).trans (by simp [eventProbability])
    obtain ⟨r, e, bad⟩ := h
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 nz
    obtain rfl := pure_mass hy
    obtain rfl := Option.some.inj e
    exact bad ⟨⟨List.nodup_nil, nofun⟩, nofun⟩

/-! ## 3. The premises of the layout, and the cut -/

variable {admits} {sizes : ProverSizes}

/-- start_fits from the supports of the three draws. -/
theorem fits_of_support (form : honest.Form admits sizes) (starts : honest.Starts secrets string) (nodup : keys.Nodup) (covers : Covers keys (protocol honest.first).model.copies sizes.oracles)
    (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) (h : Hash) (z : Twin.Drawn T.Randomness (ℕ × Tr) At)
    (ok : startOk honest z.2.2 (heldOfDraws honest secrets string keys (drawsOf z)).1) (hr : z.1 ∈ (lawOf honest.sample).support) (hσ : ofSalts z.2.1 ∈ (saltsLaw keys).support)
    (hω : z.2.2 ∈ (labLaw (box (startBound sizes (protocol honest.first).model.copies))).support) :
    Fits' (protocol honest.first) (heldsOf honest secrets string) sizes.oracles sizes.start keys ((preOf (protocol honest.first)).evaluate h) sizes.states
      (box (startBound sizes (protocol honest.first).model.copies)) z := by
  have neat := start_neat form starts (fun _ => none) (fun x => some (h x)) nodup drawn (fun _ _ => rfl) z.2.2 hω z.1 hr _ hσ _ (runL_total h (preOf (protocol honest.first))) ok
  obtain ⟨model, safeguard⟩ := roomy_of_small honest form.toSmall starts (Nat.lt_succ_self (2 ^ 40))
  have each := (form.offline secrets string (coinsOf (anchorShapes (protocol honest.first)) z.2.2) starts z.1 hr).2
  refine ⟨fun s => lowWidth_pos ?_, fun s p hp => ?_, fun s held e => ?_, covers, ok, neat.2.1, neat.1⟩
  · unfold anchorShapes
    split_ifs
    · exact model.anchor.1
    · cases e : (protocol honest.first).safeguard with
      | none => exact model.anchor.1
      | some part => exact (safeguard part e).anchor.1
  · have found : ∃ held, (heldsOf honest secrets string z.1 (coinsOf (anchorShapes (protocol honest.first)) z.2.2))[s]? = some held := by
      rcases (partAt_lt hp).1 with rfl | rfl
      · exact ⟨_, rfl⟩
      · simp only [partAt, one_ne_zero, if_false, if_true, Option.mem_def, Option.map_eq_some_iff] at hp
        obtain ⟨part, mem, -⟩ := hp
        refine ⟨((honest.committers honest.first secrets z.1).safeguard part mem).held string (coinsOf (anchorShapes (protocol honest.first)) z.2.2 1), ?_⟩
        simp only [heldsOf, Honest.held, Protocol.Committers.held]
        rw [pelim_of_eq mem]
        rfl
    obtain ⟨held, e⟩ := found
    obtain ⟨p', hp', like⟩ := like_at _ _ _ e
    obtain rfl : p' = p := Option.mem_unique hp' hp
    obtain ⟨a, b, -, -, d, f⟩ := each held (List.mem_of_getElem? e)
    exact ⟨held, e, like, ⟨a.2.1, fun τ => (a.2.2 τ).2.2, b.2.2.2.1⟩, like.copies.symm.trans d, fun c one le => f c one (like.copies ▸ le), fun τ => (a.2.2 τ).2.1⟩
  · obtain ⟨p, hp, -⟩ := like_at _ _ _ e
    rw [Option.mem_def.1 hp]; rfl

/-- The draws of a link, as drawn gives them. -/
abbrev linkOfZ (z : Twin.Drawn (T.Randomness × later.Fresh) (ℕ × Tr) At) : LinkDrawS later := (z.1.2, z.2.2, ofSalts z.2.1)

theorem linkDrawsS_eq (S : Finset At) (r : T.Randomness) : linkDrawsS later S keys = (Twin.drawn ((lawOf later.draw).map (r, ·)) (startKeys keys) S).map linkOfZ := by
  simp only [linkDrawsS, saltsLaw_eq, Twin.drawn, both, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  exact congrArg _ (funext fun _ => PMF.bind_comm ..)

/-- What a link holds is what the honest side at the link holds at the joined draws. -/
theorem linkData_join (tag : (At → Digest) × T.Randomness × Salts2) (n : ℕ) (z : Twin.Drawn (T.Randomness × later.Fresh) (ℕ × Tr) At) (same : z.1.1 = tag.2.1) :
    (linkData honest later secrets string keys tag n (linkOfZ z)).2.1 =
      saltedAt' (later.after honest.first) (heldsOf (honest.atLink later n) secrets string) keys (joinZ tag.1 tag.2.2 z) := by
  simp only [linkData, saltBoth, linkHolds, saltedAt', joinZ, of_to, coinsAt, anchorShapes_via, ← same]
  rfl

/-- **The premises of a link's layout.** -/
theorem link_fits {links n : ℕ} (formLinks : honest.FormLinks later links admits sizes) (one : 1 ≤ n) (le : n ≤ links) (starts : honest.Starts secrets string) (nodup : keys.Nodup)
    (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) (h : Hash)
    {tag} (tagged : startDraws honest (box (startBound sizes (protocol honest.first).model.copies)) keys tag ≠ 0) {z : Twin.Drawn (T.Randomness × later.Fresh) (ℕ × Tr) At}
    (nz : Twin.drawn ((lawOf later.draw).map (tag.2.1, ·)) (startKeys keys) (box (startBound sizes (protocol honest.first).model.copies)) z ≠ 0)
    (ok : startOk honest (joinL linkOwn tag.1 z.2.2) (linkData honest later secrets string keys tag n (linkOfZ z)).2.1) :
    z.1.1 = tag.2.1 ∧ z.1 ∈ (lawOf (honest.atLink later n).sample).support ∧
    Fits' (later.after honest.first) (heldsOf (honest.atLink later n) secrets string) sizes.oracles sizes.start keys ((preOf (protocol honest.first)).evaluate h) sizes.states
      (box (startBound sizes (protocol honest.first).model.copies)) (joinZ tag.1 tag.2.2 z) := by
  obtain ⟨ω₀, hω₀, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 tagged
  obtain ⟨r, hr, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨σ₀, hσ₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  obtain ⟨hv, rest⟩ := both_pos nz
  obtain ⟨hu, hω⟩ := both_pos rest
  obtain ⟨fresh, hf, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
  have same : z.1.1 = r := (congrArg Prod.fst e).symm
  have mem : z.1 ∈ (lawOf (honest.atLink later n).sample).support := by
    rw [lawOf_atLink, ← e]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨r, hr, (PMF.mem_support_map_iff _ _ _).2 ⟨fresh, hf, rfl⟩⟩
  have hσ : ofSalts z.2.1 ∈ (saltsLaw keys).support := by rw [saltsLaw_eq]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, hu, rfl⟩
  rw [linkData_join _ n z same] at ok
  refine ⟨same, mem, ?_⟩
  rw [← preOf_after later]
  exact fits_of_support (honest := honest.atLink later n) (formLinks.after n ⟨one, le⟩) starts nodup covers drawn h (joinZ ω₀ σ₀ z) ok mem
    (by rw [joinZ, of_to]; exact joinS_support hσ₀ hσ) (joinL_support hω₀ hω)

end FlashProve.Compiler.Twin2
