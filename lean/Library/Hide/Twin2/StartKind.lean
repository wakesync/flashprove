-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartKind.lean: the hits on the start's hidden inputs that are no rows of copies, at the maker with explicit salts: the guess, and the bound.
-/
import Hide.Twin2.StartHits
import Hide.Twin2.HitsStart
import Hide.Twin2.Ideal
import Hide.Twin2.RowsLoose
import Hide.Twin2.StartClean

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

/-! ## 1. The guess -/

theorem massA_none {α : Type} (f : α → ℝ≥0∞) : massA (PMF.pure none) f = 0 := ENNReal.tsum_eq_zero.2 fun _ => by simp

/-- The table with a set of entries. -/
def withSet (t : Table) (entries : Set (BitString × Digest)) : Table := fun x => (t x).or (if h : ∃ d, (x, d) ∈ entries then some h.choose else none)

theorem withSet_eq (t : Table) {l : Entries} (functional : Functional l) : withSet t {e | e ∈ l} = add t l := funext fun x => by
  rw [add_apply, withSet]
  refine congrArg (t x).or ?_
  split_ifs with h
  · obtain ⟨d, e⟩ := lookup_some_of_mem h.choose_spec
    rw [e]
    exact congrArg some (functional (x, h.choose) h.choose_spec (x, d) (mem_of_lookup l x d e) rfl)
  · cases e : l.lookup x with
    | none => rfl
    | some d => exact (h ⟨d, mem_of_lookup l x d e⟩).elim

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}

theorem shut_mem {l : Entries} {x : BitString} (h : x ∈ inputs l) : ∃ e ∈ l, e.1 = x :=
  let ⟨d, e⟩ := Option.ne_none_iff_exists'.1 h; ⟨(x, d), mem_of_lookup l x d e, rfl⟩

/-- The input is one of an entry under a copy. -/
def IsRow (n : ℕ) (log : List (Addr.Entry At)) (x : BitString) : Prop := ∃ e ∈ log, ∃ s c a, 1 ≤ c ∧ c ≤ n ∧ e.1 = At.copy s c a ∧ e.2.1 = x

theorem class_shut {Name : Type} [DecidableEq Name] (held : ℕ → Option (Held Name)) (tosses) {a : At} (later : ¬ startClass held tosses a = .now) (other : ¬ ∃ s c b, a = At.copy s c b) :
    startClass held tosses a = .shut := by
  have proof {α : Type} (play : Play Name α) (b : Ad) : proofClass play b = .now ∨ proofClass play b = .shut := by
    cases b <;> simp only [proofClass] <;> first | exact .inl trivial | (split <;> first | exact .inr rfl | (split_ifs <;> simp))
  have both : startClass held tosses a = .now ∨ startClass held tosses a = .shut := by
    rcases a with _ | _ | _ | _ | _ | _ | _ | ⟨s, _ | _, b⟩ <;> simp only [startClass] <;>
      first | exact .inl trivial | exact .inr trivial | exact (other ⟨_, _, _, rfl⟩).elim | (cases held _ <;> simp only [Option.elim] <;> first | exact .inr trivial | exact proof _ _ | (split_ifs <;> simp))
  exact both.resolve_left later

variable {leak admits bounds} (hides : honest.Hides leak admits bounds) {sizes} (form : honest.Form admits sizes) {secrets : Secrets} {string} (starts : honest.Starts secrets string)
  {keys} (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (S : Finset At) (S' : T.Mode → Finset Bd) (v : BitString → Option Digest) (table : Table)
  (side : Side protocol Report) (programmed : BitString → Prop) {N : ℕ}
  (neat : ∀ ω ∈ (Addr.labLaw S).support, ∀ r ∈ (lawOf honest.sample).support, ∀ σ ∈ (saltsLaw keys).support, ∀ x ∈ (runL ((preOf (protocol honest.first)).withValues v) table).support,
    let H := saltBoth honest keys σ (heldOf honest secrets string ω r)
    startOk honest ω H.1 → (startFiledV honest string ω H x.1).result.2.2.log.length ≤ N ∧ (∀ e ∈ (startFiledV honest string ω H x.1).result.2.2.log, e.1 ∈ S) ∧
      ∀ e ∈ (startFiledV honest string ω H x.1).result.2.2.log, ∀ s c a, e.1 = At.copy s c a → 1 ≤ c ∧ c ≤ (protocol honest.first).model.copies)

/-- One guess against the start. -/
def guessError (bounds : HidingBounds) (sizes : ProverSizes) (N : ℕ) : ℝ≥0∞ := 2 * (sizes.oracles + 2) / 2 ^ 256 + N / 2 ^ 512 + 6 * sizes.oracles * N * bounds.guess

include hides form starts covers neat in
theorem loose_guess (g : Commitment × List ProofFiles × Shelf × Table × Object honest → BitString) :
    ∑' y, looseStart (Outcome := Σ mode, (protocol mode).Outcome) programmed (makerS honest S S' v (startOk honest) secrets string side keys) table (some y) *
      (if g (y.1, y.2.1, pubS honest keys v string S S' secrets side y.2.2.2.1, y.2.2.1.table, honest.offline honest.first secrets string (coinsAt honest y.2.2.2.1.1.1) y.2.2.2.1.1.2.1) ∈
        firstSet (M := makerS honest S S' v (startOk honest) secrets string side keys) (fun k x => ¬ IsRow (protocol honest.first).model.copies k.2.log x) y.2.2.2 then 1 else 0) ≤ guessError bounds sizes N := by
  refine le_trans ?_ (start_guess hides form.toSmall starts covers S (runL ((preOf (protocol honest.first)).withValues v) table) (·.1) N fun w =>
    g ((published (protocol honest.first).model.copies w.2.2.1.kept).1, (published (protocol honest.first).model.copies w.2.2.1.kept).2, w.2.2.1, withSet w.1.2.1 w.2.2.2, w.2.1))
  rw [event_eq_avg, loose_start, tsum_map_some, fileB, fileO, obind_mapO]
  simp only [avg_bind, avg_map]
  refine (massA_obind _ _ _).trans_le ((massA_bind _ _ _).trans_le (avg_mono _ fun ω hω => (massA_bind _ _ _).trans_le (avg_mono _ fun r drawn =>
    (massA_bind _ _ _).trans_le (avg_mono _ fun σ hσ => ?_))))
  rw [mapFile, PMF.pure_map, fileV]
  split_ifs with ok
  swap
  · exact (massA_none _).trans_le zero_le
  refine (massA_pure _ _).trans_le ?_
  dsimp only
  have program : (((preOf (protocol honest.first)).withValues v >>= fun hashes => pure (startFiledV honest string ω (saltBoth honest keys σ (heldOf honest secrets string ω r)) hashes)).bind fun f =>
      .done (⟨(f.result.1, f.result.2.1, (ω, r, σ), f.result.2.2), f.now, f.shut, f.again⟩ : Filed _)) = ((preOf (protocol honest.first)).withValues v).bind fun hashes =>
        let f := startFiledV honest string ω (saltBoth honest keys σ (heldOf honest secrets string ω r)) hashes
        .done ⟨(f.result.1, f.result.2.1, (ω, r, σ), f.result.2.2), f.now, f.shut, f.again⟩ := DOA.bind_assoc _ _ _
  erw [program, runL_done, PMF.map_comp, PMF.map, massA_bind]
  refine avg_mono _ fun x mem => ?_
  dsimp only [Function.comp]
  split_ifs with functional inside
  · exact massA_le_one _ fun _ => by split_ifs <;> simp
  · rw [massA_pure, if_neg]
    rintro ⟨hidden, other⟩
    obtain ⟨few, listed, range⟩ := neat ω hω r drawn σ hσ x mem ok
    obtain ⟨entry, shut, same⟩ := shut_mem hidden
    obtain ⟨e, filtered, rfl⟩ := List.mem_map.1 shut
    obtain ⟨logged, later⟩ := List.mem_filter.1 filtered
    refine inside ⟨ok, few, listed, e, logged, class_shut _ _ (of_decide_eq_true later) fun ⟨s, c, a, row⟩ => other ⟨e, logged, s, c, a, (range e logged s c a row).1, (range e logged s c a row).2, row, same⟩, same.trans ?_⟩
    rw [withSet_eq _ (by simpa [startFiledV] using functional)]
    simp only [afterStart, startFiledV, List.append_nil]
    rfl
  all_goals exact (massA_none _).trans_le zero_le

/-! ## 2. The bound -/

include hides form starts covers neat in
/-- **Hits on the start's hidden inputs that are no rows.** -/
theorem start_kind (members : Batch T.Mode → List (ClientRequest × Bool)) (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
    (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = []) (told)
    (under : ∀ coins, ∀ randomness ∈ (lawOf honest.sample).support, honest.KeptOffline honest.first secrets string coins randomness → ∀ b, ok b → ∀ tosses,
      Under (seenBy honest string secrets members side.told coins randomness b tosses) (online hides string told (honest.offline honest.first secrets string coins randomness) b tosses))
    (slots : ℕ) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary) (n : ℕ) {all : ℕ}
    (count : ∀ y, looseStart programmed (makerS honest S S' v (startOk honest) secrets string side keys) table (some y) ≠ 0 →
      ∀ z, (traced (looseI honest.drafter programmed (makerS honest S S' v (startOk honest) secrets string side keys) table (fun mode => (protocol mode).slots) slots) scheduler
        (adversary y.1 y.2.1) n { commitment := y.1, published := y.2.1 } y.2.2).run (some z) ≠ 0 → Sparse all z.2.1.table) :
    ((World.tested _ (firstTest honest.drafter programmed (makerS honest S S' v (startOk honest) secrets string side keys) table (fun mode => (protocol mode).slots) slots
        fun k x => ¬ IsRow (protocol honest.first).model.copies k.2.log x)).experiment scheduler adversary n).run none ≤
      ((looseI honest.drafter programmed (makerS honest S S' v (startOk honest) secrets string side keys) table (fun mode => (protocol mode).slots) slots).experiment
        scheduler adversary n).run none + all * guessError bounds sizes N :=
  start_hits hides told _ programmed slots (makerViews S S' v table form starts covers side members texts ok may) _ drafter_salts
    (fun _ good => under _ _ good.2.1 good.2.2) fits adversary n count
    (loose_guess hides form starts covers S S' v table side programmed neat)

/-! ## 3. The log of the start at explicit salts is a log of the start -/

omit hides starts covers neat in
include form in
theorem salted_log (nodup : keys.Nodup) {ω r σ x} (hω : ω ∈ (Addr.labLaw S).support) (hr : r ∈ (lawOf honest.sample).support) (hσ : σ ∈ (saltsLaw keys).support)
    (hx : x ∈ (runL ((preOf (protocol honest.first)).withValues v) table).support) (ok : startOk honest ω (saltBoth honest keys σ (heldOf honest secrets string ω r)).1) :
    ∃ r' ∈ (lawOf honest.sample).support, ∃ ω' h, startOk honest ω' (heldOf honest secrets string ω' r').1 ∧
      startFiledV honest string ω (saltBoth honest keys σ (heldOf honest secrets string ω r)) x.1 =
        startFiledV honest string ω' (heldOf honest secrets string ω' r') ((preOf (protocol honest.first)).evaluate h) := by
  let side : Side protocol Report := ⟨fun _ => [], fun _ _ => PMF.pure default, fun _ _ _ => True⟩
  have mass : some (((preOf (protocol honest.first)).withValues v).bind fun hashes => .done (startFiledV honest string ω (saltBoth honest keys σ (heldOf honest secrets string ω r)) hashes)) ∈
      ((makerV honest S (fun _ => ∅) v (startOk honest) secrets string side).start).support := by
    rw [← start_salted honest S (fun _ => ∅) v (startOk honest) secrets string side keys form nodup]
    refine (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_bind_iff _ _ _).2 ⟨ω, hω, (PMF.mem_support_bind_iff _ _ _).2 ⟨r, hr, (PMF.mem_support_bind_iff _ _ _).2 ⟨σ, hσ,
      (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩⟩⟩⟩, ?_⟩
    rw [fileV, if_pos ok]
    exact congrArg some ((DOA.bind_assoc _ _ _).trans (DOA.bind_assoc _ _ _))
  obtain ⟨r', hr', mass⟩ := (PMF.mem_support_bind_iff _ _ _).1 mass
  obtain ⟨ω', -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 mass
  rw [fileV] at e
  split_ifs at e with ok'
  have runs := congrArg (runL · table) (Option.some.inj e)
  have here := (PMF.mem_support_map_iff (fun z => (startFiledV honest string ω (saltBoth honest keys σ (heldOf honest secrets string ω r)) z.1, z.2)) _ _).2 ⟨x, hx, rfl⟩
  rw [← runL_done, ← show runL _ table = runL _ table from runs] at here
  erw [runL_done] at here
  obtain ⟨x', hx', same⟩ := (PMF.mem_support_map_iff _ _ _).1 here
  have value := (asked_after ((preOf (protocol honest.first)).withValues v) table (x'.1, x'.2.1)
    ((congrArg (fun p => (x'.1, x'.2.1) ∈ PMF.support p) (runL_table _ table)).mp ((PMF.mem_support_map_iff _ _ _).2 ⟨x', hx', rfl⟩))).2.2
  rw [evaluate_withValues] at value
  exact ⟨r', hr', ω', _, ok', (congrArg Prod.fst same).symm.trans (congrArg (startFiledV honest string ω' (heldOf honest secrets string ω' r')) value)⟩

omit hides covers neat in
include form starts in
/-- **The premise "neat"**, at the box of the start. -/
theorem start_neat (nodup : keys.Nodup) (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) (quiet : ∀ x, Quiet4 x → v x = none) :
    ∀ ω ∈ (Addr.labLaw (box (startBound sizes (protocol honest.first).model.copies))).support, ∀ r ∈ (lawOf honest.sample).support, ∀ σ ∈ (saltsLaw keys).support,
      ∀ x ∈ (runL ((preOf (protocol honest.first)).withValues v) table).support, let H := saltBoth honest keys σ (heldOf honest secrets string ω r)
      startOk honest ω H.1 → (startFiledV honest string ω H x.1).result.2.2.log.length ≤ sizes.start ∧
        (∀ e ∈ (startFiledV honest string ω H x.1).result.2.2.log, e.1 ∈ box (startBound sizes (protocol honest.first).model.copies)) ∧
        ∀ e ∈ (startFiledV honest string ω H x.1).result.2.2.log, ∀ s c a, e.1 = At.copy s c a → 1 ≤ c ∧ c ≤ (protocol honest.first).model.copies := by
  intro ω hω r hr σ hσ x hx H ok
  obtain ⟨r', hr', ω', h', ok', same⟩ := salted_log form _ v table nodup hω hr hσ hx ok
  rw [same]
  have real : (startRun honest secrets string r' ((preOf (protocol honest.first)).evaluate h') ω').2 = (startFiledV honest string ω' (heldOf honest secrets string ω' r')
      ((preOf (protocol honest.first)).evaluate h')).result.2.2.log := (both_trim (protocol honest.first) (honest.committers honest.first secrets r') string ((preOf (protocol honest.first)).evaluate h') ω').1
  obtain ⟨bound, each⟩ := form.offline secrets string (coinsAt honest ω') starts r' hr'
  refine ⟨real ▸ ?_, real ▸ (cleanStart honest form.toSmall starts drawn quiet (fun _ _ h => h) r' hr' ω' _ ⟨h', rfl⟩ ok').2.1, fun e mem s c a at_ => ?_⟩
  · obtain ⟨h, hstring⟩ := drawn
    refine log_length_le ω' _ ?_
    rw [hstring]
    exact both_fewer _ _ h h' _ _ bound
  · replace mem : e ∈ (Addr.labRun ω' (bothHeld (protocol honest.first) (heldOf honest secrets string ω' r').1 ((preOf (protocol honest.first)).evaluate h'))).2 := mem
    rw [both_log] at mem
    obtain ⟨i, -, mem⟩ := List.mem_flatMap.1 mem
    cases found : (honest.held honest.first secrets string (coinsAt honest ω') r')[i]? with
    | none => cases hp : partAt (protocol honest.first) i <;> simp [heldOf, found, hp] at mem
    | some held =>
      obtain ⟨p, hp, like⟩ := like_at _ _ _ found
      have played := ok' (held.trim, i) (List.mem_zipIdx_iff_getElem?.2 (by simp [heldOf, found]))
      simp only [Option.mem_def.1 hp, heldOf, List.getElem?_map, found, Option.map_some, Option.elim_some] at mem
      have := (copy_mem ω' i _ at_).1 ((held_replay ω' i _ like.trim played.finds played.kept).2.subset mem)
      exact ⟨this.2.1, this.2.2.1.trans (like.copies.symm.trans (each held (List.mem_of_getElem? found)).2.2.2.2.1).le⟩

end FlashProve.Compiler.Twin2
