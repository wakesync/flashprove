-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Worlds.lean: the worlds between the two sides, over a frame of public steps (letters). A batch draws its coins, then a view (copy, shared part, what is told), then a public step renders it.
- viewed: the views of the honest provers at kept first attempts, at secrets (realSeen) or at the simulator's (blankSeen); it aborts when an attempt is dropped or a copy is named too often.
- read: the views of Hides.online over an offline object, with the same abort at overload.   - free: the same without abort (J).
viewed lies under read at the object of its randomness (Hides.batch), the object is exchanged (Hides.commitments), read lies under free: viewed_under_free, with the last states.
-/
import Hide.Twin2.Traced

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

/-! ## 1. Aborting under aborting, step by step -/

section
variable {I : Interface} {O O' σ α β : Type}

theorem UnderA.refl (p : PMF (Option α)) : UnderA p p := fun _ => le_rfl
theorem UnderA.trans {p q r : PMF (Option α)} (h : UnderA p q) (h' : UnderA q r) : UnderA p r := fun a => (h a).trans (h' a)

theorem UnderA.obind {p q : PMF (Option α)} (h : UnderA p q) {f g : α → PMF (Option β)} (hf : ∀ a, p (some a) ≠ 0 → UnderA (f a) (g a)) :
    UnderA (obind p f) (obind q g) := fun b => by
  rw [obind_some, obind_some]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases zero : p (some a) = 0
  · simp [zero]
  · exact mul_le_mul' (h a) (hf a zero b)

theorem UnderA.bind (p : PMF α) {f g : α → PMF (Option β)} (hf : ∀ a ∈ p.support, UnderA (f a) (g a)) : UnderA (p.bind f) (p.bind g) := fun b => by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases zero : p a = 0
  · simp [zero]
  · exact mul_le_mul_right (hf a zero b) _

theorem Under.bind_left (p : PMF α) {f : α → PMF (Option β)} {g : α → PMF β} (hf : ∀ a ∈ p.support, Under (f a) (g a)) : Under (p.bind f) (p.bind g) := fun b => by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases zero : p a = 0
  · simp [zero]
  · exact mul_le_mul_right (hf a zero b) _

theorem obind_map_some (p : PMF α) (f : α → PMF (Option β)) : obind (p.map some) f = p.bind f := PMF.bind_map _ _ _

theorem Under.underA {p : PMF (Option α)} {q : PMF α} (h : Under p q) : UnderA p (q.map some) := fun a => by
  refine (h a).trans_eq ?_
  rw [PMF.map_apply, tsum_eq_single a fun b ne => by simp [ne.symm], if_pos rfl]

/-- Two readers with the same steps but for batches. -/
theorem traced_underA {R : Reader O I σ} {R' : Reader O' I σ} {o : O} {o' : O'} {ok : Batch I.Mode → Prop} (draw : R.draw = R'.draw) (query : R.query o = R'.query o')
    (part : R.part o = R'.part o') (batch : ∀ s b, ok b → UnderA (R.batch o s b).run (R'.batch o' s b).run)
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary : Adversary I) :
    ∀ n view s, UnderA (traced (R.at o) scheduler adversary n view s).run (traced (R'.at o') scheduler adversary n view s).run := by
  induction adversary with
  | stop => exact fun _ _ _ => .refl _
  | query x next ih => intro n view s; simp only [traced, run_bind, query]; exact (UnderA.refl _).obind fun y _ => ih y.1 n _ y.2
  | sample b next ih => intro n view s; simp only [traced, run_bind, draw]; exact (UnderA.refl _).obind fun y _ => ih y n _ s
  | askPart i a next ih => intro n view s; simp only [traced, run_bind, part]; exact (UnderA.refl _).obind fun y _ => ih y.1 n _ y.2
  | nextBatch next ih =>
    intro n view s
    cases n with
    | zero => exact .refl _
    | succ n =>
      simp only [traced]
      cases chosen : scheduler view with
      | none => exact .refl _
      | some b => simp only [Option.elim, run_bind]; exact (batch s b (fits view b chosen)).obind fun y _ => ih y.1 n _ y.2

/-- The exchange with the last states. -/
theorem Reader.Local.exchangeTraced {R : Reader O I σ} {Same Within ok} (h : R.Local Same Within ok) {p : PMF (Option O)} {q : PMF O}
    (under : ∀ s, Within s → ∀ g : O → ℝ≥0∞, (∀ o o', Same s o o' → g o = g o') → ∑' o, p (some o) * g o ≤ ∑' o, q o * g o)
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary : Commitment → I.Published → Adversary I) (n : ℕ) :
    UnderA (α := ServiceView I × σ) (obind p fun o => (tracedExperiment (R.at o) scheduler adversary n).run) (q.bind fun o => (tracedExperiment (R.at o) scheduler adversary n).run) := by
  have later (x : Commitment × I.Published × σ) := h.traced fits (adversary x.1 x.2.1) n { commitment := x.1, published := x.2.1 } x.2.2
  refine exchange_traces (fun t => Same t.2) (fun t => Within t.2) (fun o t ne => ?_) (fun t o o' same => ?_) fun t => under t.2
  · rw [tracedExperiment, run_bind, obind_some, Ne, ENNReal.tsum_eq_zero, not_forall] at ne
    obtain ⟨x, ne⟩ := ne
    exact ((later x (h.started o x (left_ne_zero_of_mul ne))).2 o t (right_ne_zero_of_mul ne)).1
  · simp only [tracedExperiment, run_bind, obind_some]
    refine tsum_congr fun x => ?_
    by_cases w : Within x.2.2
    · rw [(later x w).1 t o o' same]
      by_cases zero : (Twin.traced (R.at o') scheduler (adversary x.1 x.2.1) n { commitment := x.1, published := x.2.1 } x.2.2).run (some t) = 0
      · simp [zero]
      · rw [h.start x o o' (((later x w).2 o' t zero).2 _ _ same)]
    · have none (a) : (R.start a).run (some x) = 0 := by_contra fun ne => w (h.started a x ne)
      simp [none]

theorem keptLaw_under {Ω V : Type} {law : PMF Ω} {kept : Ω → Prop} {view : Ω → V} {q : PMF V} (h : Dominated law kept view q) : Under (keptLaw law kept view) q := fun v => by
  refine le_trans (le_of_eq ?_) (h v)
  rw [keptLaw, PMF.map_apply, eventProbability, PMF.toOuterMeasure_apply]
  exact tsum_congr fun ω => by by_cases k : kept ω <;> simp [Set.indicator, k, eq_comm]

end

/-! ## 2. The frame and the worlds -/

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

abbrev Files : Interface := proofsOnly T.Mode (List ProofFiles) Report
abbrev View (mode : T.Mode) : Type := ℕ × Shared (protocol mode) × BatchLeak Report
abbrev Object : Type := List (Offline (protocol honest.first).Name)
/-- For each batch its copy and the places that it reads, by secret. -/
abbrev Log : Type := List (ℕ × (ℕ → Finset ℕ))

/-- The public steps. The coins of the verifier are drawn ahead (Ahead, AheadOf); all other labels and salts are drawn inside the steps. The start is given the one-time proofs without anchors and copies. -/
structure Frame where
  Ahead : Type
  AheadOf : T.Mode → Type
  State : Type
  law : PMF Ahead
  lawAt : ∀ mode, PMF (AheadOf mode)
  coins : Ahead → ℕ → SetupCoins
  tosses : ∀ mode, AheadOf mode → Tosses
  start : Ahead → Object honest → PMF (Commitment × List ProofFiles × State)
  query : State → BitString → PMF (Digest × State)
  batch : State → (b : Batch T.Mode) → AheadOf b.mode → View (protocol := protocol) (Report := Report) b.mode → PMF (Shown (Files (T := T) (Report := Report)) × State)
  part : State → ℕ → Unit → PMF (Option (Files (T := T) (Report := Report)).Part × State)

variable {honest} {leak admits bounds} (hides : honest.Hides leak admits bounds) (string : List Bytes) (F : Frame honest)

/-- No copy is named more often than it may serve. -/
def Served (bounds : HidingBounds) (log : Log) : Prop := ∀ copy, log.countP (·.1 = copy) ≤ bounds.serves

def logged (log : Log) (mode : T.Mode) (tosses : Tosses) (copy : ℕ) : Log := log ++ [(copy, hides.places mode string tosses)]

/-- The steps at views that depend on a hidden value. -/
def Frame.unveil {O : Type} (ahead : F.Ahead) (object : O → Object honest)
    (seen : O → (b : Batch T.Mode) → Tosses → PMF (Option (View (protocol := protocol) (Report := Report) b.mode))) : Reader O (Files (T := T) (Report := Report)) (F.State × Log) where
  start o := OptionT.mk ((F.start ahead (cutAt (fun _ _ => ∅) (object o))).map fun x => some (x.1, x.2.1, x.2.2, []))
  draw bound := OptionT.mk ((PMF.uniformOfFintype (Fin (bound + 1))).map some)
  query _ s x := OptionT.mk ((F.query s.1 x).map fun z => some (z.1, z.2, s.2))
  batch o s b := OptionT.mk ((F.lawAt b.mode).bind fun own => obind (seen o b (F.tosses _ own)) fun v =>
    let log := logged hides string s.2 b.mode (F.tosses _ own) v.1
    if Served bounds log then (F.batch s.1 b own v).map fun z => some (z.1, z.2, log) else PMF.pure none)
  part _ s n ask := OptionT.mk ((F.part s.1 n ask).map fun z => some (z.1, z.2, s.2))

/-- The index with the values of a copy, and the copy at these places, for each secret. -/
def handed {Name : Type} (places : ℕ → Finset ℕ) (copy : ℕ) (o : List (Offline Name)) : List (Bytes × Bytes) × List (ℕ → Bytes) :=
  let shown := o.zipIdx.map fun (one, i) => one.at fun _ => places i
  (shown.map (·.data copy), shown.map (·.table copy))

variable (told : Batch T.Mode → PMF (BatchLeak Report))

def onlineAt (o : Object honest) (b : Batch T.Mode) (tosses : Tosses) (copy : ℕ) : PMF (View (protocol := protocol) (Report := Report) b.mode) :=
  let given := handed (hides.places b.mode string tosses) copy o
  (hides.online b.mode string tosses copy given.1 given.2).bind fun shared => (told b).map fun told => (copy, shared, told)

/-- The view of a batch without secrets. -/
def online (o : Object honest) (b : Batch T.Mode) (tosses : Tosses) : PMF (View (protocol := protocol) (Report := Report) b.mode) :=
  (PMF.uniformOfFintype (Fin ((protocol honest.first).model.copies - 1 + 1))).bind fun copy => onlineAt hides string told o b tosses (copy.val + 1)

/-- I': the views of "online", aborting at overload. -/
def Frame.read (ahead : F.Ahead) := F.unveil hides string ahead id fun o b tosses => (online hides string told o b tosses).map some

/-- J at its coins and object. -/
def Frame.freeAt (ahead : F.Ahead) (o : Object honest) : World PMF (Files (T := T) (Report := Report)) where
  State := F.State × Log
  start := (F.start ahead (cutAt (fun _ _ => ∅) o)).map fun x => (x.1, x.2.1, x.2.2, [])
  draw bound := PMF.uniformOfFintype (Fin (bound + 1))
  query s x := (F.query s.1 x).map fun z => (z.1, z.2, s.2)
  batch s b := (F.lawAt b.mode).bind fun own => (online hides string told o b (F.tosses _ own)).bind fun v =>
    (F.batch s.1 b own v).map fun z => (z.1, z.2, logged hides string s.2 b.mode (F.tosses _ own) v.1)
  part s n ask := (F.part s.1 n ask).map fun z => (z.1, z.2, s.2)

/-- The views of the honest provers at valid secrets. -/
def realSeen (secrets : Secrets) (coins : ℕ → SetupCoins) (randomness : T.Randomness) (b : Batch T.Mode) (tosses : Tosses) :
    PMF (Option (View (protocol := protocol) (Report := Report) b.mode)) :=
  let before : Before T Secrets := ⟨secrets, string, b, coins, randomness⟩
  keptLaw (lawOf (honest.seededTape b.mode)) (fun tape => (honest.play before tape tosses).result.2) (honest.view before · tosses)

/-- The views at the simulator's secrets on the batch without requests, with what is told drawn apart. -/
def blankSeen (coins : ℕ → SetupCoins) (randomness : T.Randomness) (b : Batch T.Mode) (tosses : Tosses) :
    PMF (Option (View (protocol := protocol) (Report := Report) b.mode)) :=
  obind (realSeen (honest := honest) string honest.blank coins randomness ⟨b.mode, []⟩ tosses) fun v => (told b).map fun told => some (v.1, v.2.1, told)

variable (secrets : Secrets) (seen : (ℕ → SetupCoins) → T.Randomness → (b : Batch T.Mode) → Tosses → PMF (Option (View (protocol := protocol) (Report := Report) b.mode)))

/-- I without its hidden entries, at its coins. -/
def Frame.viewed (ahead : F.Ahead) := F.unveil hides string ahead (honest.offline honest.first secrets string (F.coins ahead)) (seen (F.coins ahead))

variable (scheduler : ServiceView (Files (T := T) (Report := Report)) → Option (Batch T.Mode)) (adversary : Commitment → List ProofFiles → Adversary (Files (T := T) (Report := Report))) (n : ℕ)

/-- The whole experiments, with the last state. -/
def Frame.viewedRun : PMF (Option (ServiceView (Files (T := T) (Report := Report)) × F.State × Log)) :=
  F.law.bind fun ahead => obind (keptLaw (lawOf honest.sample) (honest.KeptOffline honest.first secrets string (F.coins ahead)) id) fun randomness =>
    (tracedExperiment ((F.viewed hides string secrets seen ahead).at randomness) scheduler adversary n).run

def Frame.freeRun : PMF (ServiceView (Files (T := T) (Report := Report)) × F.State × Log) :=
  F.law.bind fun ahead => (hides.offline string (F.coins ahead)).bind fun o => tracedExperiment (F.freeAt hides string told ahead o) scheduler adversary n

/-! ## 3. One release for all modes -/

variable {sizes} (small : honest.Small admits sizes)
include small

omit hides in
theorem at_first (mode : T.Mode) (coins : ℕ → SetupCoins) (randomness : T.Randomness) :
    (protocol mode).randomString = (protocol honest.first).randomString ∧ (protocol mode).model.copies = (protocol honest.first).model.copies ∧
    (honest.KeptOffline mode secrets string coins randomness ↔ honest.KeptOffline honest.first secrets string coins randomness) ∧
    ∀ places copy, handed places copy (honest.offline mode secrets string coins randomness) = handed places copy (honest.offline honest.first secrets string coins randomness) := by
  have same := small.oneRelease mode secrets randomness
  exact ⟨congrArg (·.1.randomString) same, congrArg (·.1.model.copies) same,
    Iff.of_eq (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => ∀ entry ∈ (x.2.held string coins).zipIdx, (entry.1.play (coins entry.2).tosses).result.2 = true) same),
    fun places copy => congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers =>
      handed places copy ((x.2.held string coins).zipIdx.map fun e : Held x.1.Name × ℕ => e.1.offline (coins e.2).tosses)) same⟩

variable {string secrets}

/-- Hides.batch in the form of "online". -/
theorem realSeen_under {coins randomness} {b : Batch T.Mode} (form : Coins (protocol honest.first).randomString.length string)
    (may : honest.Valid secrets ∧ admits b.mode (b.members.map (·.1)) ∨ secrets = honest.blank ∧ b.members = []) (drawn : randomness ∈ (lawOf honest.sample).support)
    (kept : honest.KeptOffline honest.first secrets string coins randomness) (tosses : Tosses) :
    Under (realSeen (honest := honest) string secrets coins randomness b tosses) (online hides string (leak secrets) (honest.offline honest.first secrets string coins randomness) b tosses) := by
  obtain ⟨names, copies, keptIff, given⟩ := at_first string secrets small b.mode coins randomness
  have := keptLaw_under (hides.batch ⟨secrets, string, b, coins, randomness⟩ tosses ⟨may, names ▸ form, drawn, keptIff.2 kept⟩)
  refine fun v => (this v).trans_eq (congrFun (congrArg DFunLike.coe ?_) v)
  refine ((PMF.bind_map _ _ _).trans (congrArg _ (funext fun copy => ?_))).trans (congrArg (fun c : ℕ => (PMF.uniformOfFintype (Fin (c - 1 + 1))).bind fun copy =>
    onlineAt hides string (leak secrets) (honest.offline honest.first secrets string coins randomness) b tosses (copy.val + 1)) copies)
  simp only [onlineAt, ← given]
  rfl

theorem blankSeen_under {coins randomness} (b : Batch T.Mode) (form : Coins (protocol honest.first).randomString.length string) (drawn : randomness ∈ (lawOf honest.sample).support)
    (kept : honest.KeptOffline honest.first honest.blank string coins randomness) (tosses : Tosses) :
    Under (blankSeen (honest := honest) string told coins randomness b tosses) (online hides string told (honest.offline honest.first honest.blank string coins randomness) b tosses) := by
  have first := realSeen_under hides small (b := ⟨b.mode, []⟩) form (.inr ⟨rfl, rfl⟩) drawn kept tosses
  have := first.bind (f := fun v => (told b).map fun told => some (v.1, v.2.1, told)) (g := fun v => (told b).map fun told => (v.1, v.2.1, told))
    fun v _ => by simpa only [PMF.map_comp, Function.comp_def] using Under.of_map ((told b).map fun told => (v.1, v.2.1, told))
  refine fun v => (this v).trans_eq (congrFun (congrArg DFunLike.coe ?_) v)
  simp only [online, onlineAt, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const]

omit small

/-! ## 4. What a run reads -/

omit hides in
theorem handed_eq {Name : Type} {read : ℕ → ℕ → Finset ℕ} {places : ℕ → Finset ℕ} {copy : ℕ} (le : ∀ i, places i ⊆ read i copy) {o o' : List (Offline Name)}
    (same : cutAt read o = cutAt read o') : handed places copy o = handed places copy o' := by
  have through (o : List (Offline Name)) : handed places copy (cutAt read o) = handed places copy o := by
    refine Prod.ext (List.ext_getElem (by simp [handed, cutAt]) fun i _ _ => ?_) (List.ext_getElem (by simp [handed, cutAt]) fun i _ _ => ?_)
    · simp [handed, cutAt, Offline.at, Offline.data]
    · funext place
      by_cases mem : place ∈ places i
      · simp [handed, cutAt, Offline.at, mem, le i mem]
      · simp [handed, cutAt, Offline.at, mem]
  rw [← through o, same, through]

theorem onlineAt_fst {o b tosses copy v} (ne : onlineAt hides string told o b tosses copy v ≠ 0) : v.1 = copy := by
  obtain ⟨_, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 ne
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
  rfl

theorem online_reads {o o' : Object honest} {b tosses v} (same : handed (hides.places b.mode string tosses) v.1 o = handed (hides.places b.mode string tosses) v.1 o') :
    online hides string told o b tosses v = online hides string told o' b tosses v := by
  simp only [online, PMF.bind_apply]
  refine tsum_congr fun copy => congrArg _ ?_
  by_cases e : v.1 = copy.val + 1
  · rw [onlineAt, onlineAt, ← e, same]
  · rw [by_contra fun ne => e (onlineAt_fst hides told (o := o) ne), by_contra fun ne => e (onlineAt_fst hides told (o := o') ne)]

theorem online_pos {o b tosses v} (ne : online hides string told o b tosses v ≠ 0) : v.1 ≠ 0 := by
  obtain ⟨copy, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 ne
  rw [onlineAt_fst hides told mem]
  omega

/-- The log is within the budget. -/
def Budget (bounds : HidingBounds) (log : Log) : Prop := (∀ entry ∈ log, entry.1 ≠ 0 ∧ ∀ i, (entry.2 i).card ≤ bounds.opens) ∧ Served bounds log

omit hides in
theorem map_some_apply {α β : Type} (p : PMF α) (f : α → β) {x : β} (ne : (p.map fun z => some (f z)) (some x) ≠ 0) : ∃ z, f z = x := by
  obtain ⟨z, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ne
  exact ⟨z, Option.some.inj e⟩

theorem read_local (ahead : F.Ahead) : (F.read hides string told ahead).Local (fun s o o' => cutAt (readBy s.2) o = cutAt (readBy s.2) o') (fun s => Budget bounds s.2) fun _ => True := by
  have still {α : Type} (s : F.State × Log) (w : Budget bounds s.2) (p : PMF (α × F.State)) :
      Reads (fun s o o' => cutAt (readBy s.2) o = cutAt (readBy s.2) o') (fun s => Budget bounds s.2) s
        fun _ : Object honest => (OptionT.mk (p.map fun z => some (z.1, z.2, s.2)) : OptionT PMF _) :=
    ⟨fun _ _ _ _ => rfl, fun _ x ne => by
      obtain ⟨z, rfl⟩ := map_some_apply p (fun z => (z.1, z.2, s.2)) ne
      exact ⟨w, fun _ _ h => h⟩⟩
  refine ⟨fun x o o' same => ?_, fun o x ne => ?_, fun s w x => still s w _, fun s w b _ => ⟨fun x o o' same => ?_, fun o x ne => ?_⟩, fun s w n ask => still s w _⟩
  · have : cutAt (fun _ _ => ∅) o = cutAt (fun _ _ => ∅) o' := cutAt_mono (fun _ _ => Finset.empty_subset _) same
    show PMF.map _ (F.start ahead (cutAt _ o)) _ = PMF.map _ (F.start ahead (cutAt _ o')) _
    rw [this]
  · obtain ⟨z, rfl⟩ := map_some_apply _ (fun x : Commitment × List ProofFiles × F.State => (x.1, x.2.1, x.2.2, ([] : Log))) ne
    exact ⟨nofun, fun _ => Nat.zero_le _⟩
  · show PMF.bind _ _ _ = PMF.bind _ _ _
    simp only [obind_map_some, PMF.bind_apply, id]
    refine tsum_congr fun own => congrArg _ (tsum_congr fun v => ?_)
    split_ifs with served
    · by_cases zero : ((F.batch s.1 b own v).map fun z => some (z.1, z.2, logged hides string s.2 b.mode (F.tosses _ own) v.1)) (some x) = 0
      · simp only [zero, mul_zero]
      · obtain ⟨z, rfl⟩ := map_some_apply _ (fun z : _ × F.State => (z.1, z.2, logged hides string s.2 b.mode (F.tosses _ own) v.1)) zero
        rw [online_reads hides told (handed_eq (fun i => ?_) same)]
        simp [logged, readBy_snoc]
    · simp
  · obtain ⟨own, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 ne
    rw [obind_map_some] at mem
    obtain ⟨v, drawn, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
    dsimp only at mem
    split_ifs at mem with served
    · obtain ⟨z, rfl⟩ := map_some_apply _ (fun z : _ × F.State => (z.1, z.2, logged hides string s.2 b.mode (F.tosses _ own) v.1)) mem
      refine ⟨⟨fun entry inside => ?_, served⟩, fun _ _ same => cutAt_mono (fun i copy => ?_) same⟩
      · rcases List.mem_append.1 inside with old | new
        · exact w.1 entry old
        · obtain rfl := List.mem_singleton.1 new
          exact ⟨online_pos hides told drawn, hides.few _ _ _⟩
      · simp [logged, readBy_snoc]
    · simp at mem

theorem read_under_free (ahead : F.Ahead) (o : Object honest) :
    WorldUnder ((F.read hides string told ahead).at o) (F.freeAt hides string told ahead o) id (fun _ => True) fun _ => True := by
  have plain {α β : Type} (p : PMF α) (f : α → β) (g : β → β) (e : ∀ x, g x = x) : Under ((p.map fun z => some (f z)).map (Option.map g)) (p.map f) := by
    obtain rfl : g = id := funext e
    simpa only [PMF.map_comp, Function.comp_def, Option.map_id_fun, id] using Under.of_map (p.map f)
  refine ⟨plain _ _ _ fun _ => rfl, fun _ _ => trivial, fun _ => Under.of_map _, fun s _ x => plain _ _ _ fun _ => rfl, fun _ _ _ _ _ => trivial,
    fun s _ b _ => ?_, fun _ _ _ _ _ _ => trivial, fun s _ n ask => plain _ _ _ fun _ => rfl, fun _ _ _ _ _ _ => trivial⟩
  show Under (PMF.map _ (PMF.bind _ _)) (PMF.bind _ _)
  rw [PMF.map_bind]
  refine Under.bind_left _ fun own _ => ?_
  rw [obind_map_some, PMF.map_bind]
  refine Under.bind_left _ fun v _ => ?_
  dsimp only
  split_ifs
  · exact plain _ _ _ fun _ => rfl
  · rw [PMF.pure_map]; exact Under.abort _

/-! ## 5. From the honest views to J -/

/-- **The honest views lie under J**, whole experiments with their last states. -/
theorem viewed_under_free (starts : honest.Starts secrets string) {ok : Batch T.Mode → Prop}
    (under : ∀ coins, ∀ randomness ∈ (lawOf honest.sample).support, honest.KeptOffline honest.first secrets string coins randomness → ∀ b, ok b → ∀ tosses,
      Under (seen coins randomness b tosses) (online hides string told (honest.offline honest.first secrets string coins randomness) b tosses))
    (fits : ∀ view, ∀ b ∈ scheduler view, ok b) :
    Under (F.viewedRun hides string secrets seen scheduler adversary n) (F.freeRun hides string told scheduler adversary n) := by
  refine Under.bind_left _ fun ahead _ => ?_
  have exchanged := (read_local (string := string) hides F told ahead).exchangeTraced
    (fun s w => commitments_under hides (F.coins ahead) starts (fun s : F.State × Log => readBy s.2) s
      (inBudget_readBy _ (fun e mem => (w.1 e mem).2) (fun e mem => (w.1 e mem).1) w.2)) (scheduler := scheduler) (fun _ _ _ => trivial) adversary n
  refine UnderA.under (UnderA.trans (fun t => ?_) exchanged) (Under.bind_left _ fun o _ => ?_)
  · rw [obind_some, obind_some, keptLaw_sum, keptLaw_sum]
    refine ENNReal.tsum_le_tsum fun randomness => ?_
    by_cases zero : lawOf honest.sample randomness = 0
    · simp [zero]
    refine mul_le_mul_right ?_ _
    split_ifs with kept
    · simp only [tracedExperiment, run_bind, id]
      refine (UnderA.refl _).obind (fun x _ => traced_underA (R := F.viewed hides string secrets seen ahead) (R' := F.read hides string told ahead) (o := randomness)
        (o' := honest.offline honest.first secrets string (F.coins ahead) randomness) (ok := ok) rfl rfl rfl (fun s b okb => UnderA.bind _ fun own _ => ?_) fits _ n _ _) t
      exact (under _ randomness zero kept b okb _).underA.obind fun _ _ => .refl _
    · exact le_rfl
  · have := (read_under_free (string := string) hides F told ahead o).tracedExperiment (scheduler := scheduler) (fun _ _ _ => trivial) adversary n
    exact fun t => le_trans (le_of_eq (congrFun (congrArg DFunLike.coe ((PMF.map_id _).symm.trans (congrArg (PMF.map · _) (funext fun x => by cases x <;> rfl)))) (some t))) (this t)

end FlashProve.Compiler.Twin
