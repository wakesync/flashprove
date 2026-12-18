-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideSpun.lean: a system with a string beside bonds and twins: the premises of KL/Ride hold. -/
import KL.RideTop
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
section
variable {α : Type} {cfg : Config} {z : State} {ms : List Move} {P : Iop.Prover ℕ α} {cards work : ℕ → ℕ}
theorem law_uniform (X : Type) [Fintype X] [Nonempty X] : lawOf (CodeToy.uniform X) = PMF.uniformOfFintype X := CodeToy.map_uniform _
theorem tidy_dress (name : Option ℕ) : ∀ (P : Iop.Prover ℕ α), (∀ a ∈ name, P.Avoids a) → ∀ i j k found, (P.dress (treed cards work) i j k found).Tidy name := by
  intro P
  induction P with
  | done => exact fun _ _ _ _ _ => trivial
  | message _ _ ih => exact ih
  | oracle _ _ _ _ ih => exact fun h _ _ _ _ => ih (fun a m => (h a m).2) ..
  | answer _ _ _ ih => exact fun h _ _ _ _ => ⟨fun a m => (h a m).1, ih (fun a m => (h a m).2) ..⟩
  | toss _ _ ih =>
    intro h i j k found
    unfold Iop.Prover.dress
    dsimp only
    split
    exacts [fun c => ih c (fun a m => h a m c) .., ⟨fun c _ => Iop.Proof.always_dropped _ _ _ _ _ _ (.inl (Bool.and_false _)), fun c => ih c (fun a m => h a m c) ..⟩]
theorem Follows.even (h : Follows cfg z ms P) : ∀ {i j k found}, (P.dress (treed cards work) i j k found).EvenLeaves := by
  induction h with
  | done => exact trivial
  | skip _ _ _ ih | message _ _ ih | answer _ _ _ ih => exact ih
  | oracle _ long _ ih => exact ⟨fun _ _ _ => by erw [long]; exact Even.mul_right (by unfold width; split <;> decide) _, ih⟩
  | toss _ _ ih =>
    intro i j k found
    unfold Iop.Prover.dress
    dsimp only
    split
    exacts [fun _ => ih _, fun _ _ => ih _]
theorem Follows.neat (h : Follows cfg z ms P) (low : ∀ j, work j ≤ 55) (same : ∀ x, work x = ((tosses cfg ms z).map (·.1)).getD x 0) {trees} (t : Trees z trees) {name} (avoids : ∀ a ∈ name, P.Avoids a)
    {moves asks} (a : 2 * spokenIn ms ≤ moves) (b : effort ms ≤ asks) : Neat (P.dress (treed cards work) 0 0 0 true) name trees (shapesAt cards 0 (shapesOf ms)) moves asks :=
  ⟨h.regular' low t, tidy_dress _ _ avoids .., h.even, h.sends', fun τ given => (h.play' τ given 0 0 0 true [] []).imp (·.trans (by simpa)) (·.trans (by simp; omega)),
    fun _ _ _ => few_le (h.runs' (fun x => by rw [Nat.zero_add, same]) _ _ _) b⟩
/-- A plan that uses up the moves sends all oracles and makes all tosses. -/
theorem prover_counts {p} [Big p] {owed plan slots size} {fin : Mind} (done : fin.left = []) (G : Ground p) (ω rand) (result : _ → _ → α) (keeps) : ∀ (as : List Act) (h : Mind),
    as.foldlM (fun h a => h.step cfg owed plan slots size a) h = some fin → ∀ z σ ρ i j k found,
    ((prover cfg G ω rand result keeps as h.left z σ ρ).dress (treed cards work) i j k found).Counts (h.left.countP (· matches .commit ..)) (h.left.countP (· matches .draw ..))
  | [], h, s => by obtain rfl : h = fin := by simpa using s
                   intros; unfold prover; rw [done]; exact ⟨rfl, rfl⟩
  | a :: as, h, s => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at s
    obtain ⟨h', s, t⟩ := s
    have ih := prover_counts done G ω rand result keeps as h' t
    intro z σ ρ i j k found
    cases a
    case next =>
      obtain ⟨m, e, -⟩ := Mind.cp_next_cases s
      rw [e, List.countP_cons, List.countP_cons]; unfold prover
      cases m
      case draw =>
        dsimp only; unfold Iop.Prover.dress; dsimp only
        split
        exacts [⟨Nat.succ_pos _, fun _ => ih ..⟩, fun _ => ⟨Nat.succ_pos _, fun _ => ih ..⟩]
      case commit => exact ⟨Nat.succ_pos _, ih ..⟩
      all_goals exact ih ..
    all_goals
      have e : h'.left = h.left := by simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at s; grind
      rw [← e]; unfold prover; exact ih ..
end
variable {p : ℕ} [Big p]
namespace Guarded
variable (S : Guarded p) (H : PairPlans) (mode : S.Mode) (text : List Token × List Token)
def masksOf (o : System.Outcome p) : Bytes × Bytes × Bytes := (S.unsealed H o ((S.input mode 0 text.1 text.2).getD 0), List.replicate 20 0, S.unsealed H o (S.reading mode 0 0))
variable {S H mode text} {W : S.Witnesses} (yes : S.passes) (plans : H.passes S.toPair) {x : S.Secrets} (hd : W.model.branch x.1 < S.batch.rules.length) (τ : Tosses) (drawn : S.Both H) (u v : Bytes × Bytes)
include yes plans hd
/-- One request at verdict 0, beside any two indices. -/
theorem alone (some : 0 < S.slots) (rel : S.relation x.1 mode text.1 text.2) (none : W.verdict mode x [text] 0 = 0) (a b : ℕ → Bytes)
    (shown : ∀ q ∈ S.copies H x drawn, ∀ place ∈ S.openedOf τ q.1, place < q.2.1.symbols → [a, b].getD (if q.1 = given then 0 else 1) (fun _ => []) place = q.2.2 place) :
    let play t := (S.attemptBoth H W false mode x drawn t [text] u.1 v.1 false).play τ (S.copies H x drawn) [] []
    let view t := let e := S.entry H W mode x t [text] 0; ((play t).moves, e.masks, e.replyMask, e.verdictMasks)
    Dominated (PMF.uniformOfFintype (S.Reel H)) (fun t => (play t).kept) view ((S.simulateBoth H.view H.size mode τ [u, v] [a, b]).map fun z => (z.2.1, S.masksOf H mode text z.2.2)) ∧
    Unguessable (PMF.uniformOfFintype (S.Reel H)) (fun t => (play t).kept) view (fun t => (play t).part (S.batchLayout false)) (fun t => (play t).Opens) (S.guess H) := by
  intro play view
  have fixed := (of_decide_eq_true plans).2.2.2.2.2.1
  let table (f : ℕ) := [a, b].getD (if f = given then 0 else 1) fun _ => []
  let V (s : Tape p H.view.items.length H.size) := let σ := S.fitted H.view τ (S.seenBoth mode u.1 v.1) table s; (movesOf σ (S.online false), S.masksOf H mode text (false, σ, (S.toss true τ).coins))
  have seen {t σ s} (c : S.Fitting H.view τ (S.seenBoth mode u.1 v.1) table s σ) (moves : (play t).moves = movesOf (visible (S.final false) σ) (S.online false))
      (served : S.Served H W mode x t [text] (false, visible (S.final false) σ, (S.toss true τ).coins)) : view t = V s := by
    obtain ⟨mine, input⟩ := Option.isSome_iff_exists.1 (rel.2.2 _ some)
    have one := (served _ some).1 rel; have two := List.find?_some (served _ some).2
    simp only [verdictAt, none] at two
    simp only [client, entry, List.getD_cons_zero, input] at one
    simp only [V, view, fitted_eq fixed c, moves, masksOf, entry, List.getD_cons_zero, input]
    exact congrArg₂ (fun a b => (_, a, _, b)) (S.unsealed_eq H yes plans (of_decide_eq_true one).2).symm (S.unsealed_eq H yes plans two).symm
  have few (f lo cnt T) (hi : Item.rows f lo cnt T ∈ H.view.items) := of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true fixed).2.2 _ hi)
  constructor
  · obtain ⟨seeds, even, core⟩ := both_view yes plans hd τ mode drawn [text] u.1 v.1 table (fun _ _ => ∅) few shown
    rw [simulateBoth, PMF.map_comp]
    exact dominated_seeds even fun t kept => let ⟨_, c, moves, result, served, _⟩ := core t kept; (seen c moves (result ▸ served)).symm
  have one (E) : eventProbability (PMF.uniformOfFintype (S.Reel H)) E ≤ 1 := event_le_one ..
  unfold guess
  split_ifs with salted away
  · exact unguessable_none fun t x => Option.eq_none_iff_forall_ne_some.2 fun _ h => by
      obtain ⟨-, -, -, low, -⟩ := S.toSystem.part_eq h
      simp [Programs.parts, salted] at low
  · by_cases e : H.hidden S.toPair = 0
    · rw [e, pow_zero, div_one]; exact ⟨fun _ _ => one _, fun _ _ _ => one _, fun _ _ => one _⟩
    have shut : H.shut S.toPair (H.hidden S.toPair) := Nat.findGreatest_of_ne_zero rfl e
    refine System.veiled_shut (S := S.toSystem) shut fun c c' => ?_
    obtain ⟨seeds, even, core⟩ := both_view yes plans hd τ mode drawn [text] u.1 v.1 table (fun item _ => if H.roomy S.toPrograms item then {c, c'} else ∅) (fun f lo cnt T hi => by
      split
      next h => exact (Nat.add_le_add_left card_le_two _).trans (of_decide_eq_true h).1
      exact few _ _ _ _ hi) shown
    refine ⟨seeds, even, S.pub true τ (S.seenBoth mode u.1 v.1), V, fun s s' fits => ?_, fun t kept => ?_⟩
    · simp only [V]
      rw [fitted, fitted, show S.Fitting H.view τ _ table s = S.Fitting H.view τ _ table s' from funext fun σ => propext
        ⟨fun c => { c with items := fun j item e => (fits j item σ e).1 (c.items j item e) }, fun c => { c with items := fun j item e => (fits j item σ e).2 (c.items j item e) }⟩]
    obtain ⟨σ, c, moves, result, served, pub, sent, spare⟩ := core t kept
    exact ⟨seen c moves (result ▸ served), System.veiled (S := S.toSystem) shut away _ (play_sent _ _ _ _ _ rfl) moves pub sent spare⟩
  · exact ⟨fun _ _ => one _, fun _ _ _ => one _, fun _ _ => one _⟩
end Guarded

/-- A bond (the root in front) or a twin: its system B, the root's side A, and the honest side of both from the secrets and draws of the service. -/
structure Ridden (p : ℕ) [Big p] (Secrets Both : Type) where
  B : Spun p
  H : PairPlans
  mode : B.Mode
  text : List Token × List Token
  front : Bool
  A : System p
  plans : Plans
  once : Secrets → Witness A
  root : Secrets → A.Weights
  W : Secrets → B.Witnesses
  mix : Secrets → B.Secrets
  join : Both → A.Drawn plans → B.Both H
namespace Ridden
variable {Secrets Both : Type} (D : Ridden p Secrets Both)
abbrev name : ℕ := bif D.front then given else guardWord
abbrev layout := D.A.labelled (bif D.front then "weights" else "safeguard") (bif D.front then "link" else "link2") (bif D.front then "sample" else "sample2")
abbrev word (x d) := column D.A.rows (D.A.wordOf (D.A.tailOf D.plans d 1) (D.root x).1)
abbrev tries (x r d t s u v) := (D.B.at s).attemptBoth D.H ((D.W x).at s (D.mix x)) false D.mode ((D.W x).load s (D.mix x)) (D.join r d) t [D.text] u v
def rider : Rider ℕ Secrets (Both × Salts) where
  Root := D.A.Weights
  Drawn := D.A.Drawn D.plans
  Tape := D.B.Reel D.H
  Outcome := System.Outcome p
  part := (D.A.renamed D.name).dress D.layout
  front := D.front
  pick s := bif D.front then s else []
  configuration := D.B.describe D.mode
  label := "batch"
  head := []
  text := wordBytes D.text.1.tail ++ wordBytes D.text.2
  draw := CodeToy.uniform (D.A.Drawn D.plans)
  tape := CodeToy.uniform (D.B.Reel D.H)
  trees := D.B.forest
  leaves := 2 ^ 35
  width := 16 * volume D.B.maskShape
  secret := D.root
  randomness _ d := D.A.tailOf D.plans d 0
  copy x d _ place := ([], D.word x d place)
  behind x d _ point second := (D.A.attemptOnce D.plans (D.once x) false (D.root x) d second point).dress (D.A.layoutOf false (D.A.offline second).moves) 0 0 0 true
  masks x t := let e := D.B.entry D.H (D.W x) D.mode (D.mix x) t [D.text] 0; (e.masks, e.replyMask, e.verdictMasks)
  attempts x r d t s a b second := ([0, second.toUInt8], (D.tries x r.1 d t s a.1 b.1 second).dress (D.B.batchLayout second) 0 0 0 true)
  once n := 2 * n + 41
  later n := if n = (bif D.front then guardWord else given) then n else 2 * n + 40
/-- The kernel's yeses and the third debt; and B's copies are the root's and the shared one. -/
structure Fits (Shared : Secrets → List Bytes → Both → ℕ × Iop.Size × (ℕ → Bytes) → Bytes → Prop) (V : D.B.Secrets → Prop) (certs : List TailCert) (tails : PairTails) (ε : ℝ≥0∞) (moves asks : ℕ) : Prop where
  passes : D.B.passes ∧ D.H.passes D.B.toPair ∧ D.B.Settled ∧ D.H.hopeful D.B.toPair certs tails ∧ Tailed D.B.toGround certs ∧ up tails.count ≤ ε
  meets : ∀ x, Spun.Valid.Meets D.B D.H (D.W x) V ∧ V (D.mix x) ∧ (D.W x).admits D.mode [⟨0, D.text.1, D.text.2⟩] ∧ D.B.relation (D.mix x).1 D.mode D.text.1 D.text.2 ∧ (D.W x).verdict D.mode (D.mix x) [D.text] 0 = 0
  side : D.A.accepts ∧ D.plans.accepts D.A.toPrograms ∧ D.A.OneSetting ∧ (∀ x, D.A.Total D.plans (D.once x)) ∧ D.H.opens ≤ D.plans.opens * D.plans.serves ∧
    (D.A.codeAt true).n = ((bif D.front then D.B.toPrograms else D.B.guard).codeAt true).n
  drops : ∀ x (point : Digest), ∑' d, PMF.uniformOfFintype _ d * (D.A.attemptOnce D.plans (D.once x) false (D.root x) d false (digestBytes point)).dropped ≤ ε
  sizes : spokenIn (D.A.offline false).moves ≤ D.B.widest ∧ 2 * D.B.widest ≤ moves ∧ D.A.proverSizes.start ≤ asks ∧ effort (D.B.online false) ≤ asks ∧ 47 + queriesOf (D.A.offline · |>.moves) ≤ asks
  shares : ∀ x s r d w u v, Shared x s r w v → D.A.CpIndex (D.root x) (D.A.tailOf D.plans d 1) u → let s := D.rider.pick s; let y := (D.W x).load s (D.mix x)
    let a := D.rider.order (D.name, ⟨(D.A.codeAt true).n, 16 * D.A.rows⟩, D.word x d) w; let b := D.rider.order u v
    (D.B.at s).copies D.H y (D.join r d) = [a.1, a.2] ∧ (D.B.at s).Indexed D.H y (D.join r d) b.1 b.2
variable {D} {Shared V certs tails ε moves asks} (f : D.Fits Shared V certs tails ε moves asks)
include f
theorem form (Valid) {a b : TreeShape} (wide : (bif D.front then b else a).leaves = ((bif D.front then D.B.guard else D.B.toPrograms).codeAt true).n) : D.rider.Form Valid ((given, a), guardWord, b) moves asks := by
  obtain ⟨yes, plans, one, total, -, own⟩ := f.side; obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := f.sizes
  have le : D.B.widest ≤ D.B.forest := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have := D.B.lengths.2.2
  simp only [Programs.proverSizes] at s₃
  refine ⟨⟨fun _ => trivial, fun _ => trivial⟩, ⟨rfl, rfl, show dom ≠ given by decide⟩, ?_, fun _ _ _ => ⟨D.A.salted_word yes _ _ false, D.A.salted_word yes _ _⟩,
    ⟨Nat.le_add_left _ _, show 2 ≤ 2 ^ 35 by norm_num, (D.A.sizes yes).1, (D.A.sizes yes true).1⟩,
    fun _ => ⟨few_le (build_few (small_salted (D.A.sizes yes).1) rfl _) (show (D.A.codeAt false).n * 41 ≤ _ by omega), few_le (build_few (small_salted (D.A.sizes yes true).1) rfl _) (show (D.A.codeAt true).n * 41 ≤ _ by omega)⟩,
    ⟨_, _, _, shapes_fit' (s₁.trans le) (Programs.runs yes false).1, fun x d _ point => ⟨(D.A.once_follows _ _ yes _ d false point).neat (cards := fun _ => 0) (fun j => (D.A.low' _ _ j).1) (fun _ => rfl)
      (D.A.trees_start yes false rfl fun _ _ => rfl) (by rintro _ ⟨⟩; exact (D.A.once_follows _ _ yes _ d false point).avoids ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩) (by omega) (by omega),
      let ⟨_, _, _, e, done, _⟩ := Plans.cp_last_of yes plans false false (total x (D.root x)).1; prover_counts (cards := fun _ => 0) done _ _ _ _ _ _ _ e ..⟩⟩,
    ⟨_, shapes_fit' (this.trans le) (Option.isSome_of_eq_some (Pair.ran f.passes.1 false).1), fun x r d t s u v => ⟨rfl, ((D.B.at s).both_follows _ _ f.passes.1 ..).neat (fun j => (D.B.work_le _ j).1) (fun _ => rfl) ?_ (by simp)
      (show 2 * spokenIn (D.B.online false) ≤ _ by omega) s₄⟩⟩,
    fun _ _ => ⟨writeLeaf_length .., rfl, writeLeaf_length ..⟩, fun x o s root point _ long r q => ?_, fun s t a b => few_le ((D.A.named_cheap D.name "" "" "" yes).2 s [0, 0] a b t) s₅, ?_⟩
  · simp only [rider, Rider.shared, Injective, Iop.Scheme.dress, name, given, guardWord]
    cases D.front <;> simp only [cond, Prod.swap] <;> grind
  · simp only [rider, Rider.order, Rider.shared, name] at wide own ⊢
    revert wide own; cases D.front <;> exact fun wide own => (D.B.at s).trees_begin f.passes.1 (by assumption) (by assumption)
  · obtain ⟨len, h⟩ := (System.once_accepts yes plans one (total x) D.name s (D.root x) o.1.1.1 (next := fun _ _ => True) fun _ _ => trivial).2.2 point false q
    refine ⟨len, ?_⟩
    unfold Rounds.Accepts
    refine .inr ⟨_, [(_, _)], rfl, rfl, List.forall_mem_singleton.2 (List.forall_mem_singleton.2 ⟨Nat.one_pos, ?_, .inr (long _)⟩), ?_⟩
    · exact (List.length_append.trans (congrArg₂ _ (List.length_append.trans (congrArg₂ _ r q)) len))
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, (Iop.Proof.seal_point r q).1, (Iop.Proof.seal_point r q).2]
    have := Iop.Proof.accepts_dress (layout := D.A.layoutOf false (D.A.offline false).moves) (agree' := fun a index => index = a.1.1 ∧ index.length = D.rider.part.indexLength ∧ a.1.2 1 = [])
      (fun b a k => ⟨k.1, k.1 ▸ k.2.1, List.length_eq_zero_iff.1 k.2.2.1⟩) (fun j => ⟨(D.A.low' _ _ j).1, fun _ => Bool.false_ne_true⟩) _ (salts := (o.1.2 ⟨2, ·⟩)) 0 0 0 (fun _ => long _)
      ((Iop.Proof.carried_nil [(dom, D.rider.part.sealShape, fun _ => ((D.rider.answer x o s point).1, root ++ point ++ (D.rider.answer x o s point).2))]).cons _ (.salted 1 false, false) _ fun i => long (0, 0, i)) h
    simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, true_and] at this
    exact this
  · simp only [rider, Iop.Scheme.dress]
    cases D.front <;> simp [Ride.Fit, innerLabels] <;> decide
theorem dressed (x d s c) : Iop.Proof.Dressed D.layout c (D.rider.held x d s c) (Iop.Scheme.Prover.held (scheme := D.A.renamed D.name)
    ⟨D.root x, D.A.tailOf D.plans d 0, fun _ _ => D.word x d, fun _ => D.A.attemptOnce D.plans (D.once x) false (D.root x) d⟩ (D.rider.pick s) c.point) :=
  ⟨rfl, fun _ => rfl, rfl, rfl, rfl, ⟨_, rfl, .self⟩, show dom ≠ given by decide, (D.A.once_follows _ _ f.side.1 _ d false _).avoids ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩, by rintro _ _ ⟨⟩; exact fun _ _ => Cell.place.inj⟩
def hides (Starts) {Ready opens guess} (ready : ∀ x s r H, Ready x s r H → Shared x s r.1 (Iop.Proof.bareWord (H.1.copy 1)) ((H.1.offline H.2).data 1).1 ∧ H.1.copies = 1)
    (room : D.H.opens ≤ opens) (small : D.B.guess D.H ≤ guess) : D.rider.Hides Starts Ready opens ε guess :=
  have few τ g (m : g ∈ D.B.begin.oracles) : #(D.B.openedOf τ g) ≤ D.H.opens := (D.B.openedOf_le τ g).trans ((of_decide_eq_true f.passes.2.1).2.2.1 g m)
  { offline s c := (D.A.simulateOnce D.plans.viewOnce D.plans.size (c.point, c.tosses)).map fun l => Iop.Proof.dressOffline D.layout c (l.headD ⟨[], [], [], [], fun _ _ => []⟩)
    places _ τ := D.rider.order (D.B.openedOf τ given) (D.B.openedOf τ guardWord)
    online s τ a b := let o := D.rider.order a b; let G := D.B.at (D.rider.pick s)
      ((G.simulateBoth D.H.view D.H.size D.mode τ [o.1.1, o.2.1] [o.1.2, o.2.2]).map fun z => (z.2.1, G.masksOf D.H D.mode D.text z.2.2)).map fun z => ([0, 0], Iop.Proof.dressMoves (D.B.batchLayout false) z.1 0 0 0, z.2)
    root x s c τ _ := by
      obtain ⟨yes, plans, -, total, room, -⟩ := f.side
      obtain ⟨sim, e, k⟩ := System.once_view (D.once x) yes plans (D.root x) (total x _).1 D.name (D.rider.pick s) (c.point, c.tosses) (Rider.only (D.rider.order (D.B.openedOf τ given) (D.B.openedOf τ guardWord)).1) fun n => by
        unfold Rider.only Rider.order; split; · simp
        cases D.rider.front <;> exact (few _ _ (by simp [Pair.begin])).trans room
      rw [e, PMF.map_comp, PMF.map_comp]
      refine dominated_seeds ((PMF.map_id _).trans (law_uniform (D.A.Drawn D.plans))) fun t kept => ?_
      rw [(dressed f x t s c).offline]
      exact congrArg (Iop.Proof.dressOffline _ c) (k t ((congrArg (·.2) ((dressed f x t s c).play _).2.1).symm.trans kept))
    few _ τ := by unfold Rider.order; cases D.rider.front <;> exact (few _ _ (by simp [Pair.begin])).trans room
    salted x d s c _ := (congrFun (Iop.Proof.leaves_alike ((dressed f x d s c).play _)).1 _).trans (Option.bind_eq_none_iff.2 fun _ _ => rfl)
    drops x s point _ := Iop.Proof.tsum_at (law_uniform (D.A.Drawn D.plans)) (fun d => Iop.Proof.dropped_dress (dressed f x d s ⟨point, point, default⟩).distinct ..) (f.drops x point)
    batch x r d s c H τ k _ := by
      obtain ⟨yes, plans, one, ok, far, rare⟩ := f.passes; obtain ⟨total, valid, admits, rel, none⟩ := f.meets x
      obtain ⟨shared, single⟩ := ready x s r H k
      have index : D.A.CpIndex (D.root x) (D.A.tailOf D.plans d 1) (((D.rider.held x d s c).offline c.tosses).data 1).1 := by
        rw [(dressed f x d s c).offline]; exact (System.once_index f.side.1 f.side.2.1 f.side.2.2.1 (f.side.2.2.2.1 x) _ _ _ _ _).2
      obtain ⟨copies, indexed⟩ := f.shares x s r.1 d _ _ _ shared index
      have hd := Spun.Valid.branch_lt D.B D.H (D.W x) plans total (D.mix x).1
      have met := total.2.2.2 (D.rider.pick s) _ _ _ valid (.inl admits)
      generalize ea : Rider.seen ((D.rider.held x d s c).offline c.tosses) _ = a
      generalize eb : Rider.seen (H.1.offline H.2) _ = b
      let o := D.rider.order a b
      have tried t : D.rider.attempt x r d s c H t = ([0, 0], (D.tries x r.1 d t (D.rider.pick s) o.1.1.1 o.2.1.1 false).dress (D.B.batchLayout false) 0 0 0 true) := by
        subst ea eb; simp only [o, Rider.attempt, Rider.order]; cases D.rider.front <;> rfl
      let both := D.rider.order ((D.rider.held x d s c).copy 1) (H.1.copy 1)
      have play t := (Iop.Proof.Bares.self (layout := D.B.batchLayout false) (prover := D.tries x r.1 d t (D.rider.pick s) o.1.1.1 o.2.1.1 false)).play τ (given := (D.B.at _).copies D.H _ (D.join r.1 d))
        (given' := [both.1, both.2]) (first := []) rfl (.inr fun n => by
          rw [copies]; simp only [both, Rider.order]; cases D.rider.front <;> exact Iop.Proof.look_cons rfl fun _ => Iop.Proof.look_cons rfl fun _ => rfl)
      have back t := congrArg (fun a : Bytes × Strategy ℕ (System.Outcome p × Bool) => a.2.play τ [both.1, both.2] [] []) (tried t).symm
      replace play t : (D.rider.play x r d s c H τ t).Alike _ := Eq.mp (congrArg (Play.Alike · _) (back t)) (play t)
      obtain ⟨dom, shut⟩ := Guarded.alone (S := D.B.at (D.rider.pick s)) (W := (D.W x).at (D.rider.pick s) (D.mix x)) (x := (D.W x).load (D.rider.pick s) (D.mix x)) yes plans hd τ (D.join r.1 d) o.1.1 o.2.1
        met.1 rel none o.1.2 o.2.2 (by
          have n := congrArg (List.map (·.1)) copies
          rw [copies]; subst ea eb
          simp only [o, Rider.order, Rider.seen, Offline.at, Held.offline, single, name, show D.front = D.rider.front from rfl] at n ⊢
          revert n; cases D.rider.front <;> simp only [cond, List.map, List.cons.injEq, List.forall_mem_cons, true_and, and_true] <;> intro n <;>
            rw [← n] <;> exact ⟨fun place mem lt => (if_pos mem).trans (if_pos (And.intro le_rfl lt)), fun place mem lt => (if_pos mem).trans (if_pos (And.intro le_rfl lt)), nofun⟩)
      rw [Spun.Valid.entry_at D.B D.H (D.W x) plans total] at dom shut
      have k t (h : (D.rider.play x r d s c H τ t).result.2) := (congrArg (·.2) (play t).2.1).symm.trans h
      have v t : D.rider.view x r d s c H τ t = _ := congrArg₂ (fun a b => (a, b, D.rider.masks x t)) (congrArg (·.1) (tried t)) (play t).1
      have law : lawOf D.rider.tape = _ := law_uniform (D.B.Reel D.H)
      simp only [law, tried]
      refine ⟨Iop.Proof.dominated_map _ dom k v, ?_, ?_⟩
      · have := Iop.Proof.unguessable_of (fun z : List (Iop.Move ℕ) × Bytes × Bytes × Bytes => (([0, 0] : Bytes), Iop.Proof.dressMoves (D.B.batchLayout false) z.1 0 0 0, z.2)) shut k v (fun t => (Iop.Proof.leaves_alike (play t)).1) fun t _ => (Iop.Proof.leaves_alike (play t)).2
        exact ⟨fun _ _ => (this.new ..).trans small, fun _ _ n => (this.apart _ _ n).trans small, fun _ _ => (this.shut ..).trans small⟩
      · have := (one (D.rider.pick s)).2
        have e : (D.B.at (D.rider.pick s)).Indexed D.H ((D.W x).load _ (D.mix x)) (D.join r.1 d) o.1.1.1 o.2.1.1 := by subst ea eb; revert indexed; simp only [o, Rider.order]; cases D.rider.front <;> exact id
        exact (tails.tails.mean true _ fun t => (Iop.Proof.dropped_dress (by rintro _ _ ⟨⟩; exact fun _ _ => Cell.place.inj) ..).trans_le ((CpEnds.dropped (Guarded.ends_at (S := D.B.at _) yes plans (one _).1 hd t false met e)).trans
          ((D.B.at _).hazard_at _ _ yes plans ok (one _).1 far hd met t e))).trans ((up_mono le_self_add).trans rare) }
end Ridden
end KL
