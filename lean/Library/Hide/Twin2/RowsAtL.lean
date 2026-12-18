-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RowsAtL.lean: the rows of the salted makers with links: the entries of the current release but those of the point and the commitment. A link shows again rows only, and its rows are
old rows (anchor, seal) or its own entries. About definitions, not programs.
-/
import Hide.Twin2.LostL
import Hide.Twin2.DarkHolds
import Hide.Twin2.LinkFit
import Hide.Twin2.LinkImage
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

/-! ## 1. The addresses of a program -/

section only
variable {A α β Name : Type} (ω : A → Digest)

/-- At these labels the program asks at addresses with P only. -/
def Only (P : A → Prop) (p : Addr A α) : Prop := ∀ e ∈ (labRun ω p).2, P e.1

variable {ω} {P : A → Prop}

theorem Only.pure (a : α) : Only ω P (pure a) := fun _ m => nomatch m

theorem Only.bind {p : Addr A α} {k : α → Addr A β} (hp : Only ω P p) (hk : ∀ a, Only ω P (k a)) : Only ω P (p >>= k) := fun e m => by
  rw [labRun_bind] at m
  exact (List.mem_append.1 m).elim (hp e) (hk _ e)

theorem Only.ask {a : A} (h : P a) (x : Bytes) : Only ω P (ask a x) := fun e m => by
  obtain rfl := List.mem_singleton.1 m
  exact h

theorem Only.mapM {f : β → Addr A α} (h : ∀ b, Only ω P (f b)) (l : List β) : Only ω P (l.mapM f) := fun e m => by
  rw [labRun_mapM] at m
  obtain ⟨b, -, m⟩ := List.mem_flatMap.1 m
  exact h b e m

variable {i : Ad → A} (h : ∀ a, P (i a))
include h

theorem only_build (tree shape leaf) : Only ω P (buildA i tree shape leaf) := fun e m => by
  rw [labRun_build] at m
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
  exact h _

theorem only_chain (k state label data) : Only ω P (chainA i k state label data) := (Only.ask (h _) _).bind fun _ => .pure _

theorem only_flush (t c) : Only ω P (flushA i t c) := by
  unfold flushA
  split
  exacts [.pure _, (only_chain h _ _ _ _).bind fun _ => .pure _]

theorem only_absorb (t c label data) : Only ω P (absorbA i t c label data) := (only_flush h t c).bind fun _ => (only_chain h _ _ _ _).bind fun _ => .pure _

theorem only_cell (toss index state cell) : Only ω P (cellA i toss index state cell) := by cases cell <;> exact .ask (h _) _

theorem only_search (work bits state) : ∀ tries first, Only ω P (searchA i work bits state tries first)
  | 0, _ => .pure _
  | tries + 1, first => (Only.ask (h _) _).bind fun test => by
    split
    exacts [.pure _, only_search work bits state tries (first + 1)]

theorem only_run [DecidableEq Name] (s : Strategy Name α) : ∀ t trees file c, Only ω P (runA i s t trees file c) := by
  induction s with
  | done result => exact fun _ _ _ _ => .pure _
  | message bytes next ih => exact fun _ _ _ _ => ih _ _ _ _
  | oracle name shape leaves next ih => exact fun _ _ _ _ => (only_build h _ _ _).bind fun _ => (only_absorb h _ _ _ _).bind fun _ => ih _ _ _ _
  | coins count next ih => exact fun _ _ _ _ => (only_flush h _ _).bind fun _ => (Only.mapM (fun _ => only_cell h _ _ _ _) _).bind fun _ => ih _ _ _ _ _
  | draw cells next ih => exact fun _ _ _ _ => (only_flush h _ _).bind fun _ => (Only.mapM (fun _ => only_cell h _ _ _ _) _).bind fun _ => (only_absorb h _ _ _ _).bind fun _ => ih _ _ _ _ _
  | answer names places marked next ih =>
    intro t trees file c
    cases marked
    exacts [(only_flush h _ _).bind fun _ => ih _ _ _ _, (only_absorb h _ _ _ _).bind fun _ => ih _ _ _ _]
  | work bits next ih => exact fun _ _ _ _ => (only_flush h _ _).bind fun _ => (only_search h _ _ _ _ _).bind fun _ => (only_absorb h _ _ _ _).bind fun _ => ih _ _ _ _ _

omit h in
theorem only_write [DecidableEq Name] {i : Bool → Ad → A} (h : ∀ b a, P (i b a)) (attempts : Attempts Name α) (retry label statement trees) :
    Only ω P (writeA i attempts retry label statement trees) := by
  have one := fun second => ((only_chain (ω := ω) (h second) 0 (littleEndian 32 0) label (statement (attempts second).1)).bind fun t => only_run (h second) (attempts second).2 t trees [] ⟨0, 1, 0, 0⟩)
  unfold writeA
  refine Only.bind ((only_chain (h false) _ _ _ _).bind fun t => (only_run (h false) _ _ _ _ _).bind fun _ => .pure _) fun first => ?_
  split
  exacts [(only_chain (h true) _ _ _ _).bind fun t => (only_run (h true) _ _ _ _ _).bind fun _ => .pure _, .pure _]

end only

/-! ## 2. Anchor and seal in a release's log -/

section base
variable {Name Secret : Type} [DecidableEq Name] (ω : At → Digest)

/-- The entries of anchor and seal. -/
def rowPart (s : ℕ) (shapes : TreeShape × TreeShape) (H : Held Name) : List (Entry At) :=
  lift (At.anchor s) 0 ((TL.of ω (At.anchor s) 0).log shapes.1 H.anchor.2.2) ++ lift (At.seal s) 0 ((TL.of ω (At.seal s) 0).log shapes.2 H.sealed.2.2)

theorem held_row (s : ℕ) (part : Committed Name Secret) (hashes : Bytes) (H : Held Name) {e : Entry At} (row : linkRow e.1) :
    e ∈ (labRun ω (heldA s part hashes H)).2 ↔ e ∈ rowPart ω s (part.anchor.2, part.sealShape) H := by
  have off : ∀ {α : Type} {p : Addr At α}, Only ω (¬ linkRow ·) p → (e ∈ (labRun ω p).2 ↔ False) := fun o => iff_false_intro fun m => o e m row
  have levels : ∀ up height level, e ∈ (labRun ω (levelsA (At.roots s) 0 up height level)).2 ↔ False := fun up height level => iff_false_intro fun m => by
    obtain ⟨a, q⟩ := levelsA_in ω _ _ _ _ _ e m
    rw [q] at row; exact row
  have point : ∀ root, Only ω (¬ linkRow ·) (pointA s part root) := fun root => (only_chain (i := At.sample s) (fun _ => id) _ _ _ _).bind fun _ => only_cell (i := At.sample s) (fun _ => id) _ _ _ _
  have commitment : ∀ x, Only ω (¬ linkRow ·) (Addr.query (At.commitment s) x Addr.done : Addr At Commitment) := fun x e m => by obtain rfl := List.mem_singleton.1 m; exact id
  simp only [heldA, labRun_bind, labRun_pure, List.mem_append, List.not_mem_nil, or_false, levels, off (point _), off (commitment _),
    off (only_write (i := At.proof s) (fun _ _ => id) _ _ _ _ _), off (Only.mapM (fun j => only_build (i := At.copy s (j + 1)) (fun _ => id) _ _ _) _),
    off (Only.mapM (fun tree : Tree × ℕ => Only.ask (a := At.root s (tree.2 + 1)) id _) _), false_or, rowPart]
  rw [labRun_build, labRun_build]

variable {Weights Safeguard Verdict : Type} (P : Protocol Weights Safeguard Verdict)

def rowShapes (s : ℕ) : Option (TreeShape × TreeShape) := (partAt P s).map fun p => (p.2.anchor.2, p.2.sealShape)

def rowBase (shapes : ℕ → Option (TreeShape × TreeShape)) (helds : List (Held Name)) : List (Entry At) :=
  [0, 1].flatMap fun s => (shapes s).elim [] fun shapes => (helds[s]?).elim [] (rowPart ω s shapes)

theorem both_row (helds hashes) {e : Entry At} (row : linkRow e.1) : e ∈ (labRun ω (bothHeld P helds hashes)).2 ↔ e ∈ rowBase ω (rowShapes P) helds := by
  rw [both_log, rowBase, List.mem_flatMap, List.mem_flatMap]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  unfold rowShapes
  cases partAt P s with
  | none => rfl
  | some p =>
    cases helds[s]? with
    | none => rfl
    | some H => exact held_row ω s p.2 _ H row

theorem rowShapes_via (l : P.Links) (a) : rowShapes (P.via l a) = rowShapes P := funext fun s => by
  unfold rowShapes partAt
  split_ifs
  · rfl
  · dsimp only [Protocol.via]
    cases P.safeguard <;> rfl
  · rfl

theorem rowPart_join (w : At → Digest) (s shapes keys) (τ₀ τ : HeldKey → Bytes) {b c : Held Name} (anchor : c.anchor = b.anchor) (sealed : c.sealed = b.sealed) :
    rowPart (joinL linkOwn ω w) s shapes (saltHeld keys (fun k => if linkOwnS k then τ k else τ₀ k) c) = rowPart ω s shapes (saltHeld keys τ₀ b) := by
  have p : TL.of (joinL linkOwn ω w) (At.anchor s) 0 = TL.of ω (At.anchor s) 0 := of_same 0 fun _ => if_neg id
  have q : TL.of (joinL linkOwn ω w) (At.seal s) 0 = TL.of ω (At.seal s) 0 := of_same 0 fun _ => if_neg id
  have a : (saltHeld keys (fun k => if linkOwnS k then τ k else τ₀ k) c).anchor = (saltHeld keys τ₀ b).anchor := by
    show saltedAt _ (fun place => if linkOwnS (.anchor place) then _ else _) c.anchor = saltedAt _ _ b.anchor
    rw [anchor]
    exact congrArg (saltedAt _ · _) (funext fun _ => if_neg id)
  have d : (saltHeld keys (fun k => if linkOwnS k then τ k else τ₀ k) c).sealed = (saltHeld keys τ₀ b).sealed := by
    show (c.sealed.1, c.sealed.2.1, fun place => if HeldKey.sealed ∈ keys then (if linkOwnS .sealed then τ .sealed else τ₀ .sealed, (c.sealed.2.2 place).2) else c.sealed.2.2 place) = _
    rw [sealed, if_neg (show ¬ linkOwnS .sealed from id)]
    rfl
  unfold rowPart
  rw [p, q, a, d]

theorem rowBase_join (w : At → Digest) (shapes keys) (σ₀ σ : Salts2) {x y : List (Held Name)} (same : SameBase x y) :
    rowBase (joinL linkOwn ω w) shapes ((y.modify 0 (saltHeld keys (joinS linkOwnS σ₀ σ).1)).modify 1 (saltHeld keys (joinS linkOwnS σ₀ σ).2)) =
      rowBase ω shapes ((x.modify 0 (saltHeld keys σ₀.1)).modify 1 (saltHeld keys σ₀.2)) := by
  have key : ∀ s : ℕ, x[s]? = none ∧ y[s]? = none ∨ ∃ b c, x[s]? = some b ∧ y[s]? = some c ∧ c.anchor = b.anchor ∧ c.sealed = b.sealed := by
    induction same with
    | nil => exact fun _ => .inl ⟨rfl, rfl⟩
    | cons h _ ih => exact fun | 0 => .inr ⟨_, _, rfl, rfl, h.1, h.2.1⟩ | s + 1 => ih s
  refine List.flatMap_congr fun s m => congrArg (Option.elim _ _) (funext fun shapes => ?_)
  rcases List.mem_pair.1 m with rfl | rfl
  · rw [List.getElem?_modify_ne _ _ Nat.one_ne_zero, List.getElem?_modify_ne _ _ Nat.one_ne_zero, List.getElem?_modify_eq, List.getElem?_modify_eq]
    rcases key 0 with ⟨a, b⟩ | ⟨b, c, e, e', p, q⟩
    · simp only [a, b, Option.map_eq_map, Option.map_none, Option.elim_none]
    · simp only [e, e', Option.map_eq_map, Option.map_some, Option.elim_some]
      exact rowPart_join ω w 0 shapes keys σ₀.1 σ.1 p q
  · rw [List.getElem?_modify_eq, List.getElem?_modify_eq, List.getElem?_modify_ne _ _ Nat.zero_ne_one, List.getElem?_modify_ne _ _ Nat.zero_ne_one]
    rcases key 1 with ⟨a, b⟩ | ⟨b, c, e, e', p, q⟩
    · simp only [a, b, Option.map_eq_map, Option.map_none, Option.elim_none]
    · simp only [e, e', Option.map_eq_map, Option.map_some, Option.elim_some]
      exact rowPart_join ω w 1 shapes keys σ₀.2 σ.2 p q

end base

/-! ## 3. Over letters -/

section letters
variable {α G X LinkFile Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict} {drafter : Drafter Mode Published Outcome Verdict Report verdictOf}
  {programmed : BitString → Prop} {M : MakerI Mode Published Outcome Report}

theorem YieldsFile.under {law law' : FileLaw α} {Q : Filed α → Prop} (h : YieldsFile law' Q) (u : UnderA law law') : YieldsFile law Q := fun program hp => h program (UnderA.mass u hp)

theorem YieldsFile.bind {p : PMF G} {f : G → FileLaw α} {Q : Filed α → Prop} (h : ∀ g ∈ p.support, YieldsFile (f g) Q) : YieldsFile (p.bind f) Q := fun program hp =>
  let ⟨g, hg, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hp); h g hg program m

theorem YieldsFile.ahead {C P K : Type} {law : FileLaw (C × P × K)} {ν : PMF G} {start : FileLaw (C × P × K × G)} (u : UnderA start (withAhead law ν)) {Q : Filed (C × P × K × G) → Prop}
    (h : YieldsFile law fun f => ∀ g, Q ⟨(f.result.1, f.result.2.1, f.result.2.2, g), f.now, f.shut, f.again⟩) : YieldsFile start Q :=
  (YieldsFile.bind fun g _ => YieldsFile.map fun program hp hidden t r hr => h program hp hidden t r hr g).under u

theorem RowsOf.ahead {rowsOf : M.Kept → Entries} (h : RowsOf drafter programmed M rowsOf) {ν : PMF G} {start} (u : UnderA start (withAhead M.start ν)) :
    RowsOf drafter programmed (M.ahead G start) fun k => rowsOf k.1 :=
  ⟨YieldsFile.ahead u fun program hp hidden t r hr _ => h.start program hp hidden t r hr, YieldsFile.ahead u fun program hp hidden t r hr _ => h.first program hp hidden t r hr,
    fun k b => h.draft k.1 b, h.programs⟩

/-- The rows at every draw of a link. -/
structure AtRows (M : MakerI Mode Published Outcome Report) (linkAt : M.Kept → ℕ → X → Option (DeterministicOracleAlgorithm (Filed (LinkFile × M.Kept)))) (rowsOf : M.Kept → Entries)
    (good : M.Kept → Prop) : Prop where
  start : YieldsFile M.start fun f => good f.result.2.2
  link : ∀ k n x, good k → YieldsFile (PMF.pure (linkAt k n x)) fun f => (∀ e ∈ f.again, e ∈ rowsOf k) ∧ (∀ e ∈ rowsOf f.result.2, e ∈ rowsOf k ∨ e ∈ f.now ++ f.shut) ∧ good f.result.2

variable {linkAt : M.Kept → ℕ → X → Option (DeterministicOracleAlgorithm (Filed (LinkFile × M.Kept)))} {rowsOf good} (h : AtRows M linkAt rowsOf good) (table : Table) (links : ℕ)
include h

theorem AtRows.late (μ : ℕ → PMF X) : LinkRows M table (fun k m => (μ m).map (linkAt k m)) rowsOf (fun k _ => good k) links :=
  ⟨fun _ _ _ g _ => g, fun program r hp hr => h.start program hp [] table r hr, fun k n t hidden program r g _ _ hp hr =>
    YieldsFile.bind (p := μ n) (f := fun x => PMF.pure (linkAt k n x)) (fun x _ => h.link k n x g) program hp hidden t r hr⟩

theorem AtRows.ahead {ν : PMF (ℕ → X)} {start} (u : UnderA start (withAhead M.start ν)) :
    LinkRows (M.ahead _ start) table (linkAhead linkAt) (fun k => rowsOf k.1) (fun k _ => good k.1) links :=
  ⟨fun _ _ _ g _ => g, fun program r hp hr => YieldsFile.ahead (Q := fun f => good f.result.2.2.1) u (fun program hp hidden t r hr _ => h.start program hp hidden t r hr) program hp [] table r hr,
    fun k n t hidden program r g _ _ hp hr => YieldsFile.map (Q := fun f => (∀ e ∈ f.again, e ∈ rowsOf k.1) ∧ (∀ e ∈ rowsOf f.result.2.1, e ∈ rowsOf k.1 ∨ e ∈ f.now ++ f.shut) ∧ good f.result.2.1)
      (h.link k.1 n (k.2 n) g) program hp hidden t r hr⟩

omit h in
theorem failing_alive {Y : Type} {bad : Y → Prop} {p : PMF (Option Y)} {y : Y} (m : failing bad p (some y) ≠ 0) : p (some y) ≠ 0 := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff ..).1 (show some y ∈ (failing bad p).support from m)
  cases o with
  | none => cases e
  | some z =>
    simp only [Option.bind_some] at e
    split at e
    · cases e
    · exact e ▸ ho

omit h in
theorem less_self {I : Interface} {P K : Type} (k : Steps I P K) (start) (t : Test (k.world start)) (J : K → Prop) (first : ∀ x, start (some x) ≠ 0 → J x.2.2.2) :
    Less (World.tested (k.world start) t) (World.tested (k.world start) t) id id (fun s s' => s = s' ∧ J s.2) fun _ => True where
  start _ := le_rfl
  started x _ hx _ e := ⟨e, first x (failing_alive hx)⟩
  draw _ _ := le_rfl
  query _ _ hi _ := by obtain ⟨rfl, -⟩ := hi; exact fun _ => le_rfl
  queried _ _ hi _ _ _ ha _ e := ⟨e, by obtain ⟨_, -, rfl⟩ := map_support (failing_alive ha); exact hi.2⟩
  batch _ _ hi _ _ := by obtain ⟨rfl, -⟩ := hi; exact fun _ => le_rfl
  batched _ _ hi _ _ _ _ ha _ e := ⟨e, by obtain ⟨_, -, rfl⟩ := map_support (failing_alive ha); exact hi.2⟩
  part _ _ hi _ _ := by obtain ⟨rfl, -⟩ := hi; exact fun _ => le_rfl
  parted _ _ hi _ _ _ _ ha _ e := ⟨e, by obtain ⟨_, -, rfl⟩ := map_support (failing_alive ha); exact hi.2⟩

omit h in
/-- **Links that agree where an invariant of what is kept holds give the same aborts.** -/
theorem watched_swap (N : MakerI Mode Published Outcome Report) {l l' : N.Kept → ℕ → FileLaw (LinkFile × N.Kept)} (budget : LinkBudget) (J : N.Kept → Prop)
    (start : YieldsFile N.start fun f => J f.result.2.2) (link : ∀ k n, J k → 1 ≤ n → n ≤ budget.links → YieldsFile (l k n) fun f => J f.result.2)
    (same : ∀ k n, J k → 1 ≤ n → n ≤ budget.links → l' k n = l k n) (slotsOf slots w scheduler adversary n) :
    ((watchedL drafter programmed N table slotsOf slots l budget w).experiment scheduler adversary n).run none ≤
      ((watchedL drafter programmed N table slotsOf slots l' budget w).experiment scheduler adversary n).run none := by
  have base := less_self (looseSteps drafter programmed N slotsOf slots) (looseStart programmed N table) (w.test (looseI drafter programmed N table slotsOf slots)) (fun g => J g.1) fun x hx => by
    rw [loose_start] at hx
    obtain ⟨r, hr, rfl⟩ := map_support hx
    obtain ⟨program, a, b⟩ := fileB_some hr
    exact start.runL a b
  unfold watchedL looseL
  rw [tested_withLinks, tested_withLinks]
  refine (less_withLinks base (fun _ _ hi => hi.1) budget (fun s t hi m one le => ?_) fun s t hi m one le a b ha _ e => ⟨e, ?_⟩).experiment (fun _ _ _ _ _ => trivial) adversary n
  · obtain ⟨rfl, j⟩ := hi
    have e : looseLink drafter programmed N table slotsOf slots l' s m = looseLink drafter programmed N table slotsOf slots l s m := by unfold looseLink; rw [same _ m j one le]
    show UnderA (PMF.map _ (failing _ (looseLink drafter programmed N table slotsOf slots l' s m).run)) (PMF.map _ (failing _ (looseLink drafter programmed N table slotsOf slots l s m).run))
    rw [e]
    exact UnderA.refl _
  · obtain ⟨r, hr, rfl⟩ := map_support (failing_alive ha)
    obtain ⟨program, a, b⟩ := fileB_some hr
    exact (link _ m hi.2 one le).runL a b

/-- With a further property of the answers, which holds after the start's questions and lasts. -/
theorem AtRows.lateWith (μ : ℕ → PMF X) (more : Table → Prop) (lasts : ∀ t u, more t → t.Within u → more u)
    (first : ∀ program r, M.start (some program) ≠ 0 → runI [] program table (some r) ≠ 0 → more r.2) :
    LinkRows M table (fun k m => (μ m).map (linkAt k m)) rowsOf (fun k t => good k ∧ more t) links :=
  ⟨fun _ t u g le => ⟨g.1, lasts t u g.2 le⟩, fun program r hp hr => ⟨h.start program hp [] table r hr, first program r hp hr⟩, fun k n t hidden program r g one le hp hr =>
    let ⟨a, b, c⟩ := (h.late table links μ).link k n t hidden program r g.1 one le hp hr
    ⟨a, b, c, lasts _ _ g.2 (runI_grows hidden program t r hr)⟩⟩

end letters

/-! ## 4. At the salted makers -/

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape) (links : ℕ) (v : BitString → Option Digest) (secrets : Secrets) (string : List Bytes)
  (S : Finset At) (S' : T.Mode → Finset Bd) (side : Side (T := livesTypes later) protocol Report) (keys : List HeldKey)

/-- The rows of a log: all but the point's and the commitment's entries. -/
def logRows (log : List (Entry At)) : Entries := logEntries (log.filter fun e => linkRow e.1 ∨ linkOwn e.1)

/-- Anchor and seal in the log are the setup's. -/
def OnBase (k : KeptS later) : Prop := ∀ e : Entry At, linkRow e.1 → (e ∈ k.2.2.log ↔ e ∈ rowBase k.1.1 (rowShapes (protocol honest.first))
  (saltBoth honest keys k.1.2.2 (setupHolds honest secrets string (coinsAt honest k.1.1) k.1.2.1)).1)

theorem pure_file {α β : Type} {c : Prop} [Decidable c] {p : DeterministicOracleAlgorithm α} {f : α → Filed β} {Q : Filed β → Prop} (h : ∀ a, Q (f a)) :
    YieldsFile (PMF.pure (if c then some (p >>= fun a => pure (f a)) else none)) Q := by
  intro program hp hidden t r hr
  have e := pure_mass hp
  split at e
  · obtain rfl := Option.some.inj e
    have hr : runI hidden (p.bind fun a => .done (f a)) t (some r) ≠ 0 := hr
    rw [runI_map] at hr
    obtain ⟨z, -, rfl⟩ := map_support hr
    exact h _
  · cases e

theorem makerSL_file : YieldsFile (α := Commitment × List ProofFiles × KeptS later) (makerSL honest later links v secrets string S S' side keys).start fun file => ∃ hashes,
    let made := startFiledV (honest.lives later links) string file.result.2.2.1.1
      (saltBoth honest keys file.result.2.2.1.2.2 (setupHolds honest secrets string (coinsAt honest file.result.2.2.1.1) file.result.2.2.1.2.1)) hashes
    file.result.2.2.2.2 = made.result.2.2 ∧ file.now = made.now ∧ file.shut = made.shut ∧ file.again = [] :=
  .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .map (pure_file fun hashes => ⟨hashes, rfl, rfl, rfl, rfl⟩)

/-- The second half in lives. -/
abbrev drafterL : Drafter T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Verdict Report honest.verdictOf := (honest.lives later links).drafter

theorem rows_makerSL : RowsOf (drafterL honest later links) (HasUse [6, 23, 24, 26]) (makerSL honest later links v secrets string S S' side keys)
    fun k : KeptS later => logRows k.2.2.log where
  start program hp hidden t r hr e mem := by
    obtain ⟨hashes, a, b, c, -⟩ := makerSL_file honest later links v secrets string S S' side keys program hp hidden t r hr
    rw [a] at mem
    rw [b, c]
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
    exact (split_perm (classOf (honest.lives later links) _ _) _).symm.subset (List.mem_map_of_mem (List.mem_of_mem_filter hy))
  first program hp hidden t r hr e mem := by
    obtain ⟨-, -, -, -, d⟩ := makerSL_file honest later links v secrets string S S' side keys program hp hidden t r hr
    exact d ▸ mem
  draft k b := .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => YieldsFile.bind (f := fun ω => PMF.pure _) fun ω _ => pure_file fun _ e mem => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
    obtain ⟨m, c⟩ := List.mem_filter.1 hx
    obtain ⟨s, a, q, -⟩ := of_decide_eq_true c
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true (.inr (by rw [q]; trivial))⟩)
  programs := programs_drafter _

theorem atRows_makerSL : AtRows (makerSL honest later links v secrets string S S' side keys) (linkAtS honest later v secrets string keys) (fun k => logRows k.2.2.log)
    (OnBase honest later secrets string keys) where
  start program hp hidden t r hr e row := by
    obtain ⟨hashes, a, -⟩ := makerSL_file honest later links v secrets string S S' side keys program hp hidden t r hr
    rw [a]
    exact both_row _ _ _ _ row
  link k n x base := by
    have key : ∀ hashes (e : Entry At), linkRow e.1 → (e ∈ (linkFiledV honest later string (linkData honest later secrets string keys k.1 n x).1
        (linkData honest later secrets string keys k.1 n x).2 hashes).result.2.log ↔ e ∈ rowBase k.1.1 (rowShapes (protocol honest.first))
          (saltBoth honest keys k.1.2.2 (setupHolds honest secrets string (coinsAt honest k.1.1) k.1.2.1)).1) := fun hashes e row =>
      (both_row _ (later.after honest.first) _ hashes row).trans (iff_of_eq (congrArg (e ∈ ·) ((congrArg (rowBase _ · _) (rowShapes_via (protocol honest.first) _ _)).trans
        (rowBase_join k.1.1 x.2.1 _ keys k.1.2.2 x.2.2 (link_base honest later secrets string n x.1 (fun i => by simp only [coinsAt, coinsOf_join, and_self]) k.1.2.1)))))
    have e : (PMF.pure (linkAtS honest later v secrets string keys k n x) : FileLaw _) = mapFile (fun y => (y.1, k.1, n, y.2))
        (PMF.pure (fileLV honest later v string (linkData honest later secrets string keys k.1 n x))) := by rw [mapFile, PMF.pure_map]; rfl
    refine YieldsFile.under ?_ (le_of_eq_underA e)
    refine YieldsFile.map (pure_file fun hashes => ⟨fun y m => ?_, fun y m => ?_, key hashes⟩)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 m
      obtain ⟨m, c⟩ := List.mem_filter.1 hz
      have row := (of_decide_eq_true c).1
      exact List.mem_map_of_mem (List.mem_filter.2 ⟨(base z row).2 ((key hashes z row).1 m), decide_eq_true (.inl row)⟩)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 m
      obtain ⟨m, c⟩ := List.mem_filter.1 hz
      rcases of_decide_eq_true c with row | own
      · exact .inl (List.mem_map_of_mem (List.mem_filter.2 ⟨(base z row).2 ((key hashes z row).1 m), decide_eq_true (.inl row)⟩))
      · refine .inr (List.mem_append.2 ?_)
        by_cases now : classOf honest (linkData honest later secrets string keys k.1 n x).1 (linkData honest later secrets string keys k.1 n x).2.1 z.1 = .now
        exacts [.inl (List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true ⟨own, now⟩⟩)), .inr (List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true ⟨own, now⟩⟩))]

theorem atRows_late : AtRows (makerSL honest later links v secrets string S S' side keys) (linkAtS' honest later v secrets string keys) (fun k => logRows k.2.2.log)
    (OnBase honest later secrets string keys) where
  start := (atRows_makerSL honest later links v secrets string S S' side keys).start
  link k n x base := by
    by_cases kept : KeptData honest (linkData honest later secrets string keys k.1 n x)
    · exact ((atRows_makerSL honest later links v secrets string S S' side keys).link k n x base).under (le_of_eq_underA (congrArg PMF.pure (if_pos kept)))
    · intro program hp hidden t r hr
      obtain rfl := Option.some.inj ((pure_mass hp).trans (if_neg kept))
      obtain rfl := Option.some.inj (pure_mass hr)
      exact ⟨nofun, fun _ m => .inl m, base⟩

/-- All links ahead are kept. -/
def AllKept (k : KeptS later × (ℕ → LinkDrawS later)) : Prop := ∀ n, 1 ≤ n → n ≤ links → KeptData honest (linkData honest later secrets string keys k.1.1 n (k.2 n))

theorem startAS_kept : YieldsFile (startAS honest later links v secrets string S keys) fun f => AllKept honest later links secrets string keys f.result.2.2 := by
  refine .bind fun ω _ => .bind fun x _ => .bind fun σ₀ _ => .bind fun σ _ => .map (.map fun program hp hidden t r hr n one le => ?_)
  have e := pure_mass hp
  unfold fileV at e
  split at e
  · next ok =>
    refine ok.2 n _ ?_
    have mem : n ∈ List.range' 1 links := List.mem_range'_1.2 ⟨one, by omega⟩
    simp only [dataOf, familySalted, if_pos mem, Option.map_some, Option.mem_def, linkData, coinsBy, if_neg (show n ≠ 0 by omega)]
  · cases e

theorem link_tag (k : KeptS later) (n x) : YieldsFile (PMF.pure (linkAtS honest later v secrets string keys k n x)) fun f => f.result.2.1 = k.1 := by
  have e : (PMF.pure (linkAtS honest later v secrets string keys k n x) : FileLaw _) = mapFile (fun y => (y.1, k.1, n, y.2))
      (PMF.pure (fileLV honest later v string (linkData honest later secrets string keys k.1 n x))) := by rw [mapFile, PMF.pure_map]; rfl
  exact YieldsFile.under (YieldsFile.map fun _ _ _ _ _ _ => rfl) (le_of_eq_underA e)

/-- **Ahead, the late link is the link.** -/
theorem ahead_swap {verdictOf} (drafter : Drafter T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Verdict Report verdictOf) (programmed) (budget : LinkBudget)
    (table slotsOf slots w scheduler adversary n) :
    ((watchedL drafter programmed (makerAS honest later budget.links v secrets string S S' side keys) table slotsOf slots (linkAhead (linkAtS honest later v secrets string keys)) budget w).experiment
      scheduler adversary n).run none ≤
    ((watchedL drafter programmed (makerAS honest later budget.links v secrets string S S' side keys) table slotsOf slots (linkAhead (linkAtS' honest later v secrets string keys)) budget w).experiment
      scheduler adversary n).run none :=
  watched_swap table (makerAS honest later budget.links v secrets string S S' side keys) (l := linkAhead (linkAtS honest later v secrets string keys))
    (l' := linkAhead (linkAtS' honest later v secrets string keys)) budget (AllKept honest later budget.links secrets string keys) (startAS_kept honest later budget.links v secrets string S keys)
    (fun k m all _ _ => YieldsFile.map (law := PMF.pure (linkAtS honest later v secrets string keys k.1 m (k.2 m))) (κ := fun r => (r.1, r.2, k.2))
      (Q := fun f => AllKept honest later budget.links secrets string keys f.result.2) fun program hp hidden t r hr i one le => by
        have tag : r.1.result.2.1 = k.1.1 := link_tag honest later v secrets string keys k.1 m _ program hp hidden t r hr
        show KeptData honest (linkData honest later secrets string keys r.1.result.2.1 i (k.2 i))
        rw [tag]
        exact all i one le)
    (fun k m all one le => congrArg (fun z => mapFile _ (PMF.pure z)) (if_pos (all m one le))) slotsOf slots w scheduler adversary n

end FlashProve.Compiler.Twin2
