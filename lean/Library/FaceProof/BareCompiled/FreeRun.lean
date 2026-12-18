-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/BareCompiled/FreeRun.lean: the run of rounds WITH their work, accounted with no credit for it. In the proof a proof of work stands as a step of the transcript that opens nothing (Rounds.marked);
a family whose rounds have no work charges nothing for a test. run_free and run_freeCosts are RoundRun's run_sound and CostRounds' run_costs again, proofs copied but for the case of a work, in which the test's answer is not read.
-/
import FaceProof.FrontQ.CostCheck
import FaceProof.WithoutWork

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Name α : Type}

/-- The rounds with each proof of work replaced by a marked query of no oracle: a step of the transcript and nothing else. -/
def Rounds.marked : Rounds Name α → Rounds Name α
  | .accept result => .accept result
  | .reject => .reject
  | .message length next => .message length fun message => (next message).marked
  | .oracle name shape next => .oracle name shape next.marked
  | .coins count next => .coins count fun coins => (next coins).marked
  | .draw cells next => .draw cells fun values => (next values).marked
  | .query names places marked next => .query names places marked fun found => (next found).marked
  | .work _ next => .query [] [] true fun _ => next.marked

theorem marked_none : ∀ r : Rounds Name α, r.marked.WorkAtMost 0
  | .accept _ | .reject => trivial
  | .message _ k | .coins _ k | .draw _ k | .query _ _ _ k => fun v => marked_none (k v)
  | .oracle _ _ k => marked_none k
  | .work _ k => fun _ => marked_none k

theorem Cell.Fresh.fewer {a b : ℕ} (le : a ≤ b) : ∀ {c : Cell}, c.Fresh b → c.Fresh a
  | .coin _, h => ⟨le.trans h.1, h.2⟩
  | .place _, h | .bits _ _, h => h

theorem marked_regular {bound : ℝ≥0∞} : ∀ (r : Rounds Name α) {e a b x y}, r.withoutWork.Regular bound e b y → a ≤ b → x ≤ y → r.marked.Regular bound e a x
  | .accept _, _, _, _, _, _, _, _, _ | .reject, _, _, _, _, _, _, _, _ => trivial
  | .message n k, _, _, _, _, _, h, l, l' => fun m => by
    have := h m
    split at this
    · next z => rw [if_pos z]; exact marked_regular (k m) this l l'
    · next z => rw [if_neg z]; exact marked_regular (k m) this le_rfl le_rfl
  | .oracle _ _ k, _, _, _, _, _, h, _, _ => ⟨h.1, marked_regular k h.2 le_rfl le_rfl⟩
  | .coins _ k, _, _, _, _, _, h, l, l' => ⟨(Nat.add_le_add_right l _).trans h.1, (add_le_add l' le_rfl).trans h.2.1,
      fun v => marked_regular (k v) (h.2.2 v) (Nat.add_le_add_right l _) (add_le_add l' le_rfl)⟩
  | .draw _ k, _, _, _, _, _, h, l, l' => ⟨fun c m => (h.1 c m).fewer l, (add_le_add l' le_rfl).trans h.2.1,
      fun v => marked_regular (k v) (h.2.2 v) le_rfl le_rfl⟩
  | .query _ _ marked k, _, _, _, _, _, h, l, l' => ⟨h.1, fun v => by
    have := h.2 v
    cases marked
    · exact marked_regular (k v) this l l'
    · exact marked_regular (k v) this le_rfl le_rfl⟩
  | .work _ k, _, _, _, _, _, h, _, _ => ⟨List.nodup_nil, fun _ => marked_regular k h (Nat.zero_le _) zero_le⟩

variable [DecidableEq Name]

theorem marked_enforces {claim : α → Prop} : ∀ (r : Rounds Name α) (o e), r.marked.Enforces claim o e ↔ r.withoutWork.Enforces claim o e
  | .accept _, _, _ | .reject, _, _ => .rfl
  | .message _ k, _, _ => forall_congr' fun m => imp_congr_right fun _ => marked_enforces (k m) _ _
  | .oracle _ _ k, _, _ => forall_congr' fun _ => imp_congr_right fun _ => marked_enforces k _ _
  | .coins _ k, o, e | .draw _ k, o, e => by
    simp only [Rounds.marked, Rounds.withoutWork, Rounds.Enforces, fun v => marked_enforces (claim := claim) (k v) o e.tail]
  | .query _ _ _ k, _, _ => forall_congr' fun m => imp_congr_right fun _ => marked_enforces (k m) _ _
  | .work _ k, _, _ => ⟨fun h => (marked_enforces k _ _).1 (h [] rfl), fun h _ _ => (marked_enforces k _ _).2 h⟩

/-! ## A family without work charges no test -/

omit [DecidableEq Name] in
theorem feed_none : ∀ (r : Rounds Name α) (b : Bytes), r.WorkAtMost 0 → (feed r b).WorkAtMost 0
  | .message _ k, _, h => feed_none (k _) _ (h _)
  | .accept _, _, h | .reject, _, h | .oracle .., _, h | .coins .., _, h | .draw .., _, h | .query .., _, h | .work .., _, h => h

theorem advance_none (g : _root_.HashCore.Game.Fn) (s : Dig) (τ : Log) : ∀ (r : Rounds Name α) (o e c), r.WorkAtMost 0 → (advance g s τ r o e c).1.WorkAtMost 0
  | .accept _, _, _, _, _ | .reject, _, _, _, _ => trivial
  | .message _ k, _, _, _, h => by
    rw [advance]; split
    exacts [advance_none g s τ (k _) _ _ _ (h _), feed_none _ _ h]
  | .oracle .., _, _, _, h => h
  | .coins _ k, _, _, _, h => advance_none g s τ (k _) _ _ _ (h _)
  | .draw .., _, _, _, h => h _
  | .query _ _ _ k, _, _, _, h => by
    rw [advance]; split
    · split
      exacts [h _, advance_none g s τ (k _) _ _ _ (h _)]
    · trivial
  | .work .., _, _, _, h => by have := h.1.trans h.2.1; omega

theorem awaits_none (g : _root_.HashCore.Game.Fn) (s : Dig) (o) : ∀ (r : Rounds Name α) (c), r.WorkAtMost 0 → awaits g s o r c = none
  | .accept _, _, _ | .reject, _, _ | .oracle .., _, _ | .draw .., _, _ => rfl
  | .message _ k, _, h => by
    rw [awaits]; split
    exacts [awaits_none g s o (k _) _ (h _), rfl]
  | .coins _ k, _, h => awaits_none g s o (k _) _ (h _)
  | .query _ _ _ k, _, h => by
    rw [awaits]; split
    · split
      exacts [rfl, awaits_none g s o (k _) _ (h _)]
    · rfl
  | .work .., _, h => by have := h.1.trans h.2.1; omega

/-- No proof that the family starts has a proof of work. -/
def Family.Workless (Z : Family Name) : Prop := ∀ g τ, (Z.start g τ).rounds.WorkAtMost 0

variable {Z : Family Name} {h : Hash} {H : Log} {claim : α → Prop}

theorem Family.Workless.due (free : Z.Workless) (g L s) : Family.due g Z L s = none := by
  rw [Family.due]; split
  · rfl
  have := (trace_rel (init := Z.start g) (init' := Z.start g) (next := Spot.next g) (next' := Spot.next g) (R := fun p _ => p.rounds.WorkAtMost 0) L
    (free g) (fun _ _ p _ _ r => advance_none _ _ _ _ _ _ _ r) L (List.suffix_refl _)).1 s
  rw [Family.place]
  generalize trace (Z.start g) (Spot.next g) L s = p at this
  cases this with
  | none => rfl
  | some r => exact awaits_none _ _ _ _ _ r

theorem Family.Workless.price (free : Z.Workless) (g) {τ : Log} (u : use (site τ) ≠ 2) : Z.price g τ = 0 := by
  by_cases t : use (site τ) = 44
  · rw [Family.price, Family.job, if_pos t, free.due]; split <;> rfl
  · exact Z.price_silent g ⟨u, t⟩

theorem Family.Workless.weight (free : Z.Workless) (g) (H : Log) {x : Bytes} (u : use x = 44) : Family.weight g Z H x = 0 :=
  le_antisymm (iSup₂_le fun τ e => (free.price g (by rw [e.2, u]; omega)).le) bot_le

/-! ## Runs with work at places without -/

/-- Rounds.run with the test of a work given apart. -/
def Rounds.runT (T : Bytes → DeterministicOracleAlgorithm Bytes) :
    Rounds Name α → Transcript → List (Name × TreeShape × Bytes) → _root_.FlashProve.Compiler.Reading α
  | .accept result, _, _ => pure result
  | .reject, _, _ => failure
  | .message length next, transcript, roots => do
    let message ← read length
    (next message).runT T { transcript with pending := transcript.pending ++ message } roots
  | .oracle name shape next, transcript, roots => do
    let root ← read 32
    next.runT T (← transcript.absorb "root" root) ((name, shape, root) :: roots)
  | .coins count next, transcript, roots => do
    let transcript ← transcript.flush
    let coins ← (List.range count).mapM fun i => (Cell.coin (transcript.counter + i)).value transcript.state
    (next coins).runT T { transcript with counter := transcript.counter + count } roots
  | .draw cells next, transcript, roots => do
    let transcript ← transcript.flush
    let values ← cells.mapM fun cell => cell.value transcript.state
    (next values).runT T (← transcript.absorb "drawn" []) roots
  | .query names places marked next, transcript, roots => do
    let answers ← names.mapM fun name =>
      match roots.lookup name with
      | some (shape, root) => shape.opening root places
      | none => failure
    (next answers).runT T (← (if marked then transcript.absorb "open" [] else transcript.flush)) roots
  | .work bits next, transcript, roots => do
    let transcript ← transcript.flush
    let nonce ← read 8
    let test ← T (transcript.state ++ nonce)
    guard (number nonce < 2 ^ (bits + 9) ∧ number test % 2 ^ bits = 0)
    next.runT T (← transcript.absorb "c" nonce) roots

def Rounds.startT (T : Bytes → DeterministicOracleAlgorithm Bytes) (rounds : Rounds Name α) (label : String) (statement : Bytes)
    (roots : List (Name × TreeShape × Bytes)) : _root_.FlashProve.Compiler.Reading α := do
  rounds.runT T (← chain (littleEndian 32 0) label statement) roots

/-- The compiler's test. -/
def asked (x : Bytes) : DeterministicOracleAlgorithm Bytes := hash (tagged 44 x)

theorem runT_asked : ∀ (r : Rounds Name α) (t roots), r.runT asked t roots = r.run t roots
  | .accept _, _, _ | .reject, _, _ => rfl
  | .message _ k, _, _ | .coins _ k, _, _ | .draw _ k, _, _ | .query _ _ _ k, _, _ => by
    simp only [Rounds.runT, Rounds.run, fun v => runT_asked (k v)] <;> rfl
  | .oracle _ _ k, _, _ | .work _ k, _, _ => by simp only [Rounds.runT, Rounds.run, runT_asked k, asked]

theorem startT_asked : @Rounds.startT Name α _ asked = Rounds.start := by
  funext r label statement roots
  simp only [Rounds.startT, Rounds.start, runT_asked]

/-- The test asks at the use 44 alone. -/
def Tests (T : Bytes → DeterministicOracleAlgorithm Bytes) : Prop := ∀ x h, ∀ y ∈ asks h (T x), use y = 44

theorem tests_asked : Tests asked := fun x h y m => by
  rw [asked, asks_hash, List.mem_singleton] at m
  rw [m, use_tagged (by omega)]

theorem Family.Workless.tests (free : Z.Workless) {T} (tests : Tests T) (g) (H : Log) (x h) : ((asks h (T x)).map (Family.weight g Z H)).sum = 0 :=
  List.sum_eq_zero fun _ m => let ⟨y, m', e⟩ := List.mem_map.1 m; e ▸ free.weight g H (tests x h y m')

theorem runT_query (T) (names : List Name) (places : List ℕ) (marked : Bool) (k : List (List Bytes) → Rounds Name α) (t : Transcript)
    (roots : List (Name × TreeShape × Bytes)) : (Rounds.query names places marked k).runT T t roots =
      openedAll roots places names >>= fun answers => (do
        let t' ← (if marked then liftM (t.absorb "open" []) else liftM t.flush : _root_.FlashProve.Compiler.Reading Transcript)
        (k answers).runT T t' roots) := rfl

variable {T : Bytes → DeterministicOracleAlgorithm Bytes}

/-- An accepted run of r, with its work, from a state at whose place r.marked is reached gives what r.marked owes. -/
theorem run_free (free : Z.Workless) (tests : Tests T) (good : Good Z.X H) (r : Rounds Name α) : ∀ {t : Transcript} {roots : List (Name × TreeShape × Bytes)}
    {file rest : Bytes} {a : α} {qs : List Bytes} {e : List ℝ≥0∞} {s : Dig}, Reading.Does h (r.runT T t roots) file a rest qs →
    Logged h H qs → (∀ x ∈ roots, x.2.1.Regular) → Z.At (short (fn h)) H claim s t r.marked (oraclesAt H roots) e →
    Z.Owed (short (fn h)) H claim s t r.marked (oraclesAt H roots) e (qs.map (Family.weight (short (fn h)) Z H)).sum a := by
  induction r with
  | accept b =>
    intro t roots file rest a qs e s run lg sh here
    rw [Rounds.marked] at here ⊢
    rw [Rounds.runT, Reading.does_pure] at run
    obtain ⟨rfl, -, rfl⟩ := run
    exact ⟨by simp [spentAt], fun _ _ x => x⟩
  | reject =>
    intro t roots file rest a qs e s run lg sh here
    rw [Rounds.marked] at here ⊢
    rw [Rounds.runT, Reading.does_failure] at run
    exact run.elim
  | message n k ih =>
    intro t roots file rest a qs e s run lg sh here
    rw [Rounds.marked] at here ⊢
    simp only [Rounds.runT, Reading.does_bind, Reading.does_read] at run
    obtain ⟨m, mid, _, q, ⟨len, -, rfl⟩, run, eq⟩ := run
    obtain rfl : qs = q := eq
    obtain ⟨st, r₀, o₀, e₀, pl, empty, full⟩ := here
    by_cases z : n = 0
    · obtain rfl : m = [] := List.length_eq_zero_iff.1 (len.trans z)
      subst z
      rw [List.append_nil] at run
      have w := ih [] run lg sh (s := s) (e := e) ⟨st, r₀, o₀, e₀, pl, fun p => ⟨(empty p).1.imp fun _ x => x [], (empty p).2⟩,
        fun p => ⟨(full p).1 [], fun τ more x => (full p).2.1 τ more x, (full p).2.2⟩⟩
      exact ⟨w.1, fun c l x => w.2 c (fun p y => l p ⟨rfl, y⟩) (x [] rfl)⟩
    · have ne : t.pending ++ m ≠ [] := fun x => z (by rw [← len, (List.append_eq_nil_iff.1 x).2]; rfl)
      have fd : ∀ more, feed (.message n fun v => (k v).marked) (m ++ more) = feed (k m).marked more := fun more => by
        rw [feed, List.take_left' len, List.drop_left' len]
      have w := ih m run lg sh (s := s) (e := e) ⟨st, r₀, o₀, e₀, pl, fun p => absurd p ne, fun _ => by
        by_cases p : t.pending = []
        · obtain ⟨⟨_, x⟩, y, aw⟩ := empty p
          refine ⟨by simpa [z] using x m, fun τ more u => ?_, by rw [aw, awaits, if_neg z]⟩
          rw [y, advance, if_neg z, u, p, List.nil_append, fd]
        · refine ⟨by simpa [z] using (full p).1 m, fun τ more u => ?_, (full p).2.2⟩
          rw [(full p).2.1 τ (m ++ more) (by rw [u, List.append_assoc]), fd]⟩
      refine ⟨?_, fun c l x => w.2 c (fun p => absurd p ne) (x m len)⟩
      have := w.1
      simpa [ne, spentAt, z] using this
  | oracle nm shape k ih =>
    intro t roots file rest a qs e s run lg sh here
    rw [Rounds.marked] at here ⊢
    simp only [Rounds.runT, Reading.does_bind, Reading.does_read, Reading.does_lift, Reading.does_liftM] at run
    obtain ⟨root, mid, _, _, ⟨len, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩ := run
    rw [List.nil_append] at lg ⊢
    have lf : Logged h H (asks h t.flush) := by
      have := (logged_append.1 lg).1
      unfold Transcript.absorb at this
      rw [asks_bind] at this
      exact (logged_append.1 this).1
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lf
    obtain ⟨e1, e2⟩ := asks_absorb t "root" root flat
    rw [e1] at lg ⊢
    rw [e2] at run
    simp only [logged_append] at lg
    obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
    obtain ⟨s'', next, step⟩ := absorb_spec good here' flat rfl lg.1.2 reg.2
      (o' := oraclesAt H ((nm, shape, root) :: roots)) fun d L sf => by
        obtain ⟨more, u⟩ := drop_chainIn s' "root" root
        have dg : digAt (chainIn s'.bytes "root" root) 40 = Dig.ofBytes root := by
          rw [digAt, show (chainIn s'.bytes "root" root).drop 40 = root ++ more from u, List.take_left' len]
        have sn : digAt (chainIn s'.bytes "root" root) 40 ∈ seen Z.X ((chainIn s'.bytes "root" root, d) :: L) :=
          seen_place (x := chainIn s'.bytes "root" root) (d := d) List.mem_cons_self (root_mem _)
        have st := oracleAt_stable (shape := shape) good sf sn reg.1
        rw [advance, show site ((chainIn s'.bytes "root" root, d) :: L) = chainIn s'.bytes "root" root from rfl, ← st, dg]
        rfl
    have w := step _ _ (ih run lg.2 (List.forall_mem_cons.2 ⟨reg.1, sh⟩) next)
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, add_assoc]
    exact back _ _ ⟨by simpa [spentAt] using w.1, fun c _ x => w.2 c (x _ (oracleAt_holds _ _ _))⟩
  | coins n k ih =>
    intro t roots file rest a qs e s run lg sh here
    rw [Rounds.marked] at here ⊢
    simp only [Rounds.runT, Reading.does_bind, does_mapM_lift, Reading.does_lift, Reading.does_liftM] at run
    obtain ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩ := run
    simp only [logged_append] at lg
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.1
    rw [List.map_append, List.sum_append]
    refine back _ _ ?_
    generalize t.flush.evaluate h = u at *
    obtain ⟨st, r₀, o₀, e₀, pl, empty, -⟩ := here'
    obtain ⟨⟨_, reg⟩, adv⟩ := empty flat
    obtain ⟨c1, c2⟩ := cells_spec (h := h) s' (List.range n) fun i => Cell.coin (u.counter + i)
    rw [← st] at c1 c2
    rw [c1] at run
    have w := ih _ run lg.2.2 sh (s := s') (e := e.tail)
      ⟨st, r₀, o₀, e₀, pl, fun _ => ⟨⟨_, reg.2.2 _⟩, adv⟩, fun p => absurd flat p⟩
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ _ c2, zero_add]
    refine ⟨?_, fun c l x => w.2 c (fun _ y => l flat (.inr y)) (not_not.1 fun y => l flat (.inl ⟨x, y⟩))⟩
    have := w.1
    rw [if_pos flat] at this ⊢
    rw [spentAt, add_comm (e.headD 0), ← add_assoc, ← head_tail_sum e]
    exact add_le_add this le_rfl
  | draw cells k ih =>
    intro t roots file rest a qs e s run lg sh here
    rw [Rounds.marked] at here ⊢
    simp only [Rounds.runT, Reading.does_bind, does_mapM_lift, Reading.does_lift, Reading.does_liftM] at run
    obtain ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩, rfl⟩ := run
    simp only [logged_append] at lg
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.1
    rw [List.map_append, List.sum_append]
    refine back _ _ ?_
    generalize t.flush.evaluate h = u at *
    obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
    obtain ⟨c1, c2⟩ := cells_spec (h := h) s' cells fun c => c
    rw [← here'.1] at c1 c2
    rw [c1] at run
    obtain ⟨s'', next, step⟩ := absorb_spec good here' flat rfl lg.2.2.1 (reg.2.2 (drawn (short (fn h)) s' cells))
      (o' := oraclesAt H roots) fun d L sf => rfl
    have w := step _ _ (ih _ run lg.2.2.2 sh next)
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ _ c2, zero_add, List.map_append, List.sum_append]
    refine ⟨?_, fun c l x => w.2 c (not_not.1 fun y => l flat ⟨x, y⟩)⟩
    rw [if_pos flat, spentAt, ← head_tail_sum e]
    exact add_le_add w.1 le_rfl
  | query names places marked k ih =>
    intro t roots file rest a qs e s run lg sh here
    rw [Rounds.marked] at here ⊢
    have once : places.Nodup := by
      obtain ⟨-, _, _, _, -, empty, full⟩ := here
      by_cases p : t.pending = []
      exacts [(empty p).1.choose_spec.1, (full p).1.1]
    simp only [Rounds.runT, Reading.does_bind, does_mapM_lift, Reading.does_lift, Reading.does_liftM] at run
    obtain ⟨found, _, q₀, _, opened, ⟨t', _, q₁, q, mid, run, rfl⟩, rfl⟩ := run
    simp only [logged_append] at lg
    obtain ⟨quiet, ans⟩ := mapM_spec (G := fun n => ((oraclesAt H roots).lookup n).bind fun oracle : Oracle =>
        places.mapM fun place => oracle[place]?) (fun n file a rest qs run lg => by
      rw [lookup_oraclesAt]
      cases q : roots.lookup n with
      | none => rw [q] at run; exact (Reading.does_failure.1 run).elim
      | some v =>
        rw [q] at run
        obtain ⟨_, m⟩ := mem_of_lookup q
        exact opening_oracle good (sh _ m) once run lg) _ _ _ _ _ opened lg.1
    replace ans : answers (oraclesAt H roots) names places = some found := ans
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ _ quiet, zero_add, List.map_append, List.sum_append]
    cases marked with
    | false =>
      simp only [Bool.false_eq_true, if_false, Reading.does_liftM] at mid
      obtain ⟨rfl, -, rfl⟩ := mid
      obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.2.1
      refine back _ _ ?_
      generalize t.flush.evaluate h = u at *
      obtain ⟨st, r₀, o₀, e₀, pl, empty, -⟩ := here'
      obtain ⟨⟨_, reg⟩, adv⟩ := empty flat
      have w := ih _ run lg.2.2 sh (s := s') (e := e)
        ⟨st, r₀, o₀, e₀, pl, fun _ => ⟨⟨_, reg.2 found⟩, fun τ => by rw [adv.1, advance, ans]; rfl, by rw [adv.2, awaits, ans]; rfl⟩, fun p => absurd flat p⟩
      refine ⟨?_, fun c l x => w.2 c (fun _ y => l flat ⟨rfl, found, ans, y⟩) (x found ans)⟩
      have := w.1
      rw [if_pos flat] at this ⊢
      rw [spentAt, ans]
      exact this
    | true =>
      simp only [if_true, Reading.does_liftM] at mid
      obtain ⟨rfl, -, rfl⟩ := mid
      have lf : Logged h H (asks h t.flush) := by
        have := lg.2.1
        unfold Transcript.absorb at this
        rw [asks_bind] at this
        exact (logged_append.1 this).1
      obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lf
      obtain ⟨e1, e2⟩ := asks_absorb t "open" [] flat
      rw [e1] at lg ⊢
      rw [e2] at run
      simp only [logged_append] at lg
      obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
      obtain ⟨s'', next, step⟩ := absorb_spec good here' flat (by rw [awaits, ans]; rfl) lg.2.1.2 (reg.2 found) (o' := oraclesAt H roots) fun d L sf => by
        rw [advance, ans]; rfl
      have w := step _ _ (ih _ run lg.2.2 sh next)
      rw [List.map_append, List.sum_append, add_assoc]
      refine back _ _ ⟨?_, fun c _ x => w.2 c (x found ans)⟩
      rw [if_pos flat, spentAt, ans]
      simpa using w.1
  | work b k ih =>
    intro t roots file rest a qs e s run lg sh here
    rw [Rounds.marked] at here ⊢
    simp only [Rounds.runT, Reading.does_bind, Reading.does_read, Reading.does_guard, Reading.does_lift, Reading.does_liftM] at run
    obtain ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨m, _, _, _, ⟨len, -, rfl⟩, ⟨_, _, _, _, ⟨rfl, -, rfl⟩,
      ⟨_, _, _, _, ⟨-, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := run
    simp only [logged_append, List.nil_append] at lg ⊢
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.1
    rw [List.map_append, List.sum_append]
    refine back _ _ ?_
    generalize t.flush.evaluate h = u at *
    obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
    obtain ⟨s'', next, step⟩ := absorb_spec good here' flat rfl lg.2.2.1 (reg.2 []) (o' := oraclesAt H roots) fun d L sf => rfl
    have w := step _ _ (ih run lg.2.2.2 sh next)
    rw [List.map_append, List.sum_append, free.tests tests, zero_add,
      List.map_append, List.sum_append]
    exact ⟨by rw [if_pos flat]; simpa [spentAt, answers] using w.1, fun c _ x => w.2 c (x [] rfl)⟩

/-- Any run, refused or accepted, costs at most the errors in a good log with a bad moment. -/
theorem run_freeCosts (free : Z.Workless) (tests : Tests T) (good : Good Z.X H) (bad : ¬ Z.Clean (short (fn h)) H) (a₀ : α) (r : Rounds Name α) :
    ∀ {t : Transcript} {roots : List (Name × TreeShape × Bytes)} {file : Bytes} {e : List ℝ≥0∞} {s : Dig},
      Logged h H (Reading.asked h (r.runT T t roots) file) → (∀ x ∈ roots, x.2.1.Regular) →
      Z.At (short (fn h)) H claim s t r.marked (oraclesAt H roots) e →
      Z.Owed (short (fn h)) H claim s t r.marked (oraclesAt H roots) e ((Reading.asked h (r.runT T t roots) file).map (Family.weight (short (fn h)) Z H)).sum a₀ := by
  have stop : ∀ {r : Rounds Name α} {t : Transcript} {o : List (Name × Oracle)} {e : List ℝ≥0∞} {s : Dig},
      Z.Owed (short (fn h)) H claim s t r o e (([] : List Bytes).map (Family.weight (short (fn h)) Z H)).sum a₀ := fun {r t o e s} =>
    ⟨by
      rw [List.map_nil, List.sum_nil, zero_add]
      split
      exacts [spentAt_le_sum .., zero_le], fun c => absurd c bad⟩
  induction r with
  | accept b => intro t roots file e s _ _ _; exact stop
  | reject => intro t roots file e s _ _ _; exact stop
  | message n k ih =>
    intro t roots file e s lg sh here
    rw [Rounds.marked] at here ⊢
    simp only [Rounds.runT, Reading.asked_read] at lg ⊢
    split at lg
    swap
    · next no => rw [if_neg no]; exact stop
    next yes =>
    rw [if_pos yes]
    have len : (file.take n).length = n := by simp [yes]
    generalize file.take n = m at *
    obtain ⟨st, r₀, o₀, e₀, pl, empty, full⟩ := here
    by_cases z : n = 0
    · obtain rfl : m = [] := List.length_eq_zero_iff.1 (len.trans z)
      subst z
      rw [List.append_nil] at lg ⊢
      have w := ih [] lg sh (s := s) (e := e) ⟨st, r₀, o₀, e₀, pl, fun p => ⟨(empty p).1.imp fun _ x => x [], (empty p).2⟩,
        fun p => ⟨(full p).1 [], fun τ more x => (full p).2.1 τ more x, (full p).2.2⟩⟩
      exact ⟨w.1, fun c => absurd c bad⟩
    · have ne : t.pending ++ m ≠ [] := fun x => z (by rw [← len, (List.append_eq_nil_iff.1 x).2]; rfl)
      have fd : ∀ more, feed (.message n fun v => (k v).marked) (m ++ more) = feed (k m).marked more := fun more => by
        rw [feed, List.take_left' len, List.drop_left' len]
      have w := ih m lg sh (s := s) (e := e) ⟨st, r₀, o₀, e₀, pl, fun p => absurd p ne, fun _ => by
        by_cases p : t.pending = []
        · obtain ⟨⟨_, x⟩, y, aw⟩ := empty p
          refine ⟨by simpa [z] using x m, fun τ more u => ?_, by rw [aw, awaits, if_neg z]⟩
          rw [y, advance, if_neg z, u, p, List.nil_append, fd]
        · refine ⟨by simpa [z] using (full p).1 m, fun τ more u => ?_, (full p).2.2⟩
          rw [(full p).2.1 τ (m ++ more) (by rw [u, List.append_assoc]), fd]⟩
      refine ⟨?_, fun c => absurd c bad⟩
      have := w.1
      simpa [ne, spentAt, z] using this
  | oracle nm shape k ih =>
    intro t roots file e s lg sh here
    rw [Rounds.marked] at here ⊢
    simp only [Rounds.runT, Reading.asked_read] at lg ⊢
    split at lg
    swap
    · next no => rw [if_neg no]; exact stop
    next yes =>
    rw [if_pos yes]
    have len : (file.take 32).length = 32 := by simp [yes]
    generalize file.take 32 = root at *
    rw [Reading.asked_lift] at lg ⊢
    have lf : Logged h H (asks h t.flush) := by
      have := (logged_append.1 lg).1
      unfold Transcript.absorb at this
      rw [asks_bind] at this
      exact (logged_append.1 this).1
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lf
    obtain ⟨e1, e2⟩ := asks_absorb t "root" root flat
    rw [e1, e2] at lg ⊢
    simp only [logged_append] at lg
    obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
    obtain ⟨s'', next, step⟩ := absorb_spec good here' flat rfl lg.1.2 reg.2
      (o' := oraclesAt H ((nm, shape, root) :: roots)) fun d L sf => by
        obtain ⟨more, u⟩ := drop_chainIn s' "root" root
        have dg : digAt (chainIn s'.bytes "root" root) 40 = Dig.ofBytes root := by
          rw [digAt, show (chainIn s'.bytes "root" root).drop 40 = root ++ more from u, List.take_left' len]
        have sn : digAt (chainIn s'.bytes "root" root) 40 ∈ seen Z.X ((chainIn s'.bytes "root" root, d) :: L) :=
          seen_place (x := chainIn s'.bytes "root" root) (d := d) List.mem_cons_self (root_mem _)
        have st := oracleAt_stable (shape := shape) good sf sn reg.1
        rw [advance, show site ((chainIn s'.bytes "root" root, d) :: L) = chainIn s'.bytes "root" root from rfl, ← st, dg]
        rfl
    have w := step _ _ (ih lg.2 (List.forall_mem_cons.2 ⟨reg.1, sh⟩) next)
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, add_assoc]
    exact back _ _ ⟨by simpa [spentAt] using w.1, fun c => absurd c bad⟩
  | coins n k ih =>
    intro t roots file e s lg sh here
    rw [Rounds.marked] at here ⊢
    simp only [Rounds.runT] at lg ⊢
    rw [Reading.asked_lift, Reading.asked_mapM_lift] at lg ⊢
    simp only [logged_append] at lg
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.1
    rw [List.map_append, List.sum_append]
    refine back _ _ ?_
    generalize t.flush.evaluate h = u at *
    obtain ⟨st, r₀, o₀, e₀, pl, empty, -⟩ := here'
    obtain ⟨⟨_, reg⟩, adv⟩ := empty flat
    obtain ⟨c1, c2⟩ := cells_spec (h := h) s' (List.range n) fun i => Cell.coin (u.counter + i)
    rw [← st] at c1 c2
    rw [c1] at lg ⊢
    have w := ih _ lg.2.2 sh (s := s') (e := e.tail)
      ⟨st, r₀, o₀, e₀, pl, fun _ => ⟨⟨_, reg.2.2 _⟩, adv⟩, fun p => absurd flat p⟩
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ _ c2, zero_add]
    refine ⟨?_, fun c => absurd c bad⟩
    have := w.1
    rw [if_pos flat] at this ⊢
    rw [spentAt, add_comm (e.headD 0), ← add_assoc, ← head_tail_sum e]
    exact add_le_add this le_rfl
  | draw cells k ih =>
    intro t roots file e s lg sh here
    rw [Rounds.marked] at here ⊢
    simp only [Rounds.runT] at lg ⊢
    rw [Reading.asked_lift, Reading.asked_mapM_lift, Reading.asked_lift] at lg ⊢
    simp only [logged_append] at lg
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.1
    rw [List.map_append, List.sum_append]
    refine back _ _ ?_
    generalize t.flush.evaluate h = u at *
    obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
    obtain ⟨c1, c2⟩ := cells_spec (h := h) s' cells fun c => c
    rw [← here'.1] at c1 c2
    rw [c1] at lg ⊢
    obtain ⟨s'', next, step⟩ := absorb_spec good here' flat rfl lg.2.2.1 (reg.2.2 (drawn (short (fn h)) s' cells))
      (o' := oraclesAt H roots) fun d L sf => rfl
    have w := step _ _ (ih _ lg.2.2.2 sh next)
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ _ c2, zero_add, List.map_append, List.sum_append]
    refine ⟨?_, fun c => absurd c bad⟩
    rw [if_pos flat, spentAt, ← head_tail_sum e]
    exact add_le_add w.1 le_rfl
  | query names places marked k ih =>
    intro t roots file e s lg sh here
    rw [Rounds.marked] at here ⊢
    have once : places.Nodup := by
      obtain ⟨-, _, _, _, -, empty, full⟩ := here
      by_cases p : t.pending = []
      exacts [(empty p).1.choose_spec.1, (full p).1.1]
    rw [runT_query, Reading.asked_bind] at lg ⊢
    rw [logged_append] at lg
    rw [List.map_append, List.sum_append, le_antisymm (opened_costs good sh places names file lg.1) bot_le, zero_add]
    cases at_ : Reading.at h (openedAll roots places names) file with
    | none => exact stop
    | some r1 =>
    obtain ⟨found, mid⟩ := r1
    rw [at_] at lg
    simp only [Option.elim_some] at lg ⊢
    have opened : Reading.Does h (openedAll roots places names) file found mid (Reading.asked h (openedAll roots places names) file) := ⟨at_, rfl⟩
    have l1 := lg.1
    unfold openedAll at opened l1
    obtain ⟨-, ans⟩ := mapM_spec (G := fun n => ((oraclesAt H roots).lookup n).bind fun oracle : Oracle =>
        places.mapM fun place => oracle[place]?) (fun n file a rest qs run lg => by
      rw [lookup_oraclesAt]
      cases q : roots.lookup n with
      | none => rw [q] at run; exact (Reading.does_failure.1 run).elim
      | some v =>
        rw [q] at run
        obtain ⟨_, m⟩ := mem_of_lookup q
        exact opening_oracle good (sh _ m) once run lg) _ _ _ _ _ opened l1
    replace ans : answers (oraclesAt H roots) names places = some found := ans
    cases marked with
    | false =>
      simp only [Bool.false_eq_true, if_false] at lg ⊢
      rw [Reading.asked_lift] at lg ⊢
      simp only [logged_append] at lg
      obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.2.1
      rw [List.map_append, List.sum_append]
      refine back _ _ ?_
      generalize t.flush.evaluate h = u at *
      obtain ⟨st, r₀, o₀, e₀, pl, empty, -⟩ := here'
      obtain ⟨⟨_, reg⟩, adv⟩ := empty flat
      have w := ih _ lg.2.2 sh (s := s') (e := e)
        ⟨st, r₀, o₀, e₀, pl, fun _ => ⟨⟨_, reg.2 found⟩, fun τ => by rw [adv.1, advance, ans]; rfl, by rw [adv.2, awaits, ans]; rfl⟩, fun p => absurd flat p⟩
      refine ⟨?_, fun c => absurd c bad⟩
      have := w.1
      rw [if_pos flat] at this ⊢
      rw [spentAt, ans]
      exact this
    | true =>
      simp only [if_true] at lg ⊢
      rw [Reading.asked_lift] at lg ⊢
      have lf : Logged h H (asks h t.flush) := by
        have := (logged_append.1 lg.2).1
        unfold Transcript.absorb at this
        rw [asks_bind] at this
        exact (logged_append.1 this).1
      obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lf
      obtain ⟨e1, e2⟩ := asks_absorb t "open" [] flat
      rw [e1, e2] at lg ⊢
      simp only [logged_append] at lg
      obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
      obtain ⟨s'', next, step⟩ := absorb_spec good here' flat (by rw [awaits, ans]; rfl) lg.2.1.2 (reg.2 found) (o' := oraclesAt H roots) fun d L sf => by
        rw [advance, ans]; rfl
      have w := step _ _ (ih _ lg.2.2 sh next)
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append, add_assoc]
      exact back _ _ ⟨by rw [if_pos flat, spentAt, ans]; simpa using w.1, fun c => absurd c bad⟩
  | work b k ih =>
    intro t roots file e s lg sh here
    rw [Rounds.marked] at here ⊢
    simp only [Rounds.runT] at lg ⊢
    rw [Reading.asked_lift] at lg ⊢
    simp only [logged_append] at lg
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.1
    rw [List.map_append, List.sum_append]
    refine back _ _ ?_
    generalize t.flush.evaluate h = u at *
    obtain ⟨-, lg⟩ := lg
    rw [Reading.asked_read] at lg ⊢
    split at lg
    swap
    · next no => rw [if_neg no]; exact stop
    next yes =>
    rw [if_pos yes]
    generalize file.take 8 = m at *
    rw [Reading.asked_lift, Reading.asked_guard] at lg ⊢
    rw [logged_append] at lg
    rw [List.map_append, List.sum_append, free.tests tests, zero_add]
    obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
    split at lg
    swap
    · next no => rw [if_neg no]; exact stop
    next ps =>
    rw [if_pos ps]
    rw [Reading.asked_lift] at lg ⊢
    rw [logged_append] at lg
    obtain ⟨s'', next, step⟩ := absorb_spec good here' flat rfl lg.2.1 (reg.2 []) (o' := oraclesAt H roots) fun d L sf => rfl
    have w := step _ _ (ih lg.2.2 sh next)
    rw [List.map_append, List.sum_append]
    exact ⟨by rw [if_pos flat]; simpa [spentAt, answers] using w.1, fun c => absurd c bad⟩

variable (Z)

theorem Family.start_free (free : Z.Workless) (tests : Tests T) (good : Good Z.X H) {rounds : Rounds Name α} {label : String}
    {statement file rest : Bytes} {roots : List (Name × TreeShape × Bytes)} {a : α} {qs : List Bytes} {claim : α → Prop}
    {errors : List ℝ≥0∞} (run : Reading.Does h (rounds.startT T label statement roots) file a rest qs) (logged : Logged h H qs)
    (shapes : ∀ e ∈ roots, e.2.1.Regular) (regular : rounds.marked.Regular Z.bound errors 0 0)
    (start : ∀ d L, (firstInput label statement, d) :: L <:+ H →
      Z.start (short (fn h)) ((firstInput label statement, d) :: L) = ⟨α, claim, rounds.marked, oraclesAt H roots, errors⟩) :
    (qs.map (Z.weight (short (fn h)) H)).sum ≤ errors.sum ∧
      ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → rounds.marked.Enforces claim (oraclesAt H roots) errors → claim a) := by
  simp only [Rounds.startT, Reading.does_bind, Reading.does_lift, Reading.does_liftM, evaluate_chain, asks_chain] at run
  obtain ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩ := run
  simp only [logged_append, logged_cons] at logged
  obtain ⟨here, step⟩ := born_spec (g := short (fn h)) (claim := claim) (o := oraclesAt H roots) good logged.1.1 (use_chainIn ..) regular
    fun L sf => by
      have n : name (chainIn (littleEndian 32 0) label statement) = 0 := by rw [zero_bytes]; exact name_chainIn ..
      refine ⟨?_, if_pos n⟩
      rw [Family.born, birth, if_pos (use_chainIn ..), if_pos n]
      exact congrArg some (start _ L sf)
  have w := step _ _ (run_free free tests good rounds run logged.2 shapes here)
  exact ⟨by simpa using w.1, w.2⟩

theorem Family.start_freeCosts (free : Z.Workless) (tests : Tests T) (good : Good Z.X H) (bad : ¬ Z.Clean (short (fn h)) H) (a₀ : α) {rounds : Rounds Name α}
    {label : String} {statement file : Bytes} {roots : List (Name × TreeShape × Bytes)} {claim : α → Prop}
    {errors : List ℝ≥0∞} (shapes : ∀ e ∈ roots, e.2.1.Regular) (regular : rounds.marked.Regular Z.bound errors 0 0)
    (start : ∀ d L, (firstInput label statement, d) :: L <:+ H →
      Z.start (short (fn h)) ((firstInput label statement, d) :: L) = ⟨α, claim, rounds.marked, oraclesAt H roots, errors⟩) :
    Reading.Costs h H (Family.weight (short (fn h)) Z H) (rounds.startT T label statement roots) file errors.sum := by
  intro lg
  unfold Rounds.startT at lg ⊢
  rw [Reading.asked_lift, evaluate_chain, asks_chain] at lg ⊢
  rw [logged_append] at lg
  obtain ⟨here, step⟩ := born_spec (g := short (fn h)) (claim := claim) (o := oraclesAt H roots) good (lg.1 _ List.mem_cons_self) (use_chainIn ..) regular
    fun L sf => by
      have n : name (chainIn (littleEndian 32 0) label statement) = 0 := by rw [zero_bytes]; exact name_chainIn ..
      refine ⟨?_, if_pos n⟩
      rw [Family.born, birth, if_pos (use_chainIn ..), if_pos n]
      exact congrArg some (start _ L sf)
  have w := step _ _ (run_freeCosts free tests good bad a₀ rounds lg.2 shapes here)
  simpa using w.1

end FlashProve.Compiler
