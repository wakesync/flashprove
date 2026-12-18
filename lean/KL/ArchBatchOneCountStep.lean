-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchOneCountStep.lean: from links by group to links for all groups at once, with one count. A link costs a turn for each group. Completeness and zero knowledge carry over at the same errors. General steps. -/
import KL.ArchBatchOneCountLoop
noncomputable section
set_option autoImplicit false
namespace CommitAndProve.Preprocessing.AtOnce
open Wrap Proof Wraps
open scoped ENNReal Classical
variable {K G M S Rq Sh Lw Pw : Type} (A : Argument 256 (K × Option G) M S Rq)
def keys (k : A.Keys) : (A.ModelKey × A.SafeguardsKey) × (K → A.ProverKey × A.VerifierKey) := (k.1, fun name => k.2 (name, none))
/-- The state also counts the links. -/
def counted (prove : A.ProverKey → ℕ × A.State → Rq → OracleAlgorithm 256 (A.Proof × ℕ × A.State)) : Argument 256 K M S Rq :=
  { A with
    State := ℕ × A.State
    index := A.index.bind fun o => .pure (o.map (keys A))
    commitSafeguards := fun ck st s => (A.commitSafeguards ck st s).bind fun o => .pure (o.1, o.2.1, 0, o.2.2)
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    prove }
variable {A} (L : LinkingByKey A G) (X : Row K G (L.Link × L.LinkProof) (Lw × Pw))
def renewRow (ck : A.ModelKey × A.SafeguardsKey) (n : ℕ) : List G → (G → L.Link × L.LinkProof) → A.State → OracleAlgorithm 256 ((G → L.Link × L.LinkProof) × A.State)
  | [], held, s => .pure (held, s)
  | g :: rest, held, s => (L.renew ck g n s).bind fun o => renewRow ck n rest (Function.update held g (o.1, o.2.1)) o.2.2
variable (prove : A.ProverKey → ℕ × A.State → Rq → OracleAlgorithm 256 (A.Proof × ℕ × A.State))
  (check : A.ModelKey × A.SafeguardsKey → A.Commitment → A.Commitment → Lw → Pw → OracleAlgorithm 256 Bool) (on : A.VerifierKey → A.Commitment → A.Commitment → Lw → Rq → A.Proof → OracleAlgorithm 256 Bool)
/-- **A link renews all groups**, one after the other. -/
def linking : Linking (counted A prove) :=
  ⟨Lw, Pw, fun ck st => (renewRow L ck st.1 X.all X.junk st.2).bind fun o => .pure ((X.pack o.1).1, (X.pack o.1).2, st.1 + 1, o.2), check, on⟩
variable {L} in
def simulator (T : L.Simulator Sh) : (linking L X prove check on).Simulator Sh where
  State := T.State
  start := T.start.map (Option.map fun a => ((keys A a.1.1, a.1.2), a.2))
  answer := T.answer
  prove st x := T.prove st ((x.1, none), x.2)
  renew st := (renewAll T.renew X.all X.junk st).map fun o => (X.pack o.1, o.2)
/-- The relation below. A name for a link takes no request. -/
def named (R : Relation K M S Rq Sh) : Relation (K × Option G) M S Rq Sh := ⟨fun name => R.holds name.1, fun name r => R.takes name.1 r ∧ name.2 = none, fun name => R.shown name.1⟩
theorem run_row (f ck n) : ∀ todo held s, (renewRow L ck n todo held s).run f = renewAll (fun g s => ((L.renew ck g n s).run f).map fun o => ((o.1, o.2.1), o.2.2)) todo held s
  | [], _, _ => rfl
  | _ :: rest, _, _ => by simp only [renewRow, renewAll, run_bind, run_row f ck n rest, PMF.bind_map, Function.comp_def]
variable {L X prove check on}
def start (i : (L.argument X.below).Keys × A.Published) : (linking L X prove check on).argument.Keys × A.Published :=
  ((i.1.1, fun name => let own := i.1.2 (name, none); ((own.1.1.1, own.1.2), own.2.1.1, own.2.2)), i.2)
def readBack (v : (L.argument X.below).View) : (linking L X prove check on).argument.View := back X start v
variable {R : Relation K M S Rq Sh} {links N turns : ℕ} {model : M} {guard : S} {V : (linking L X prove check on).argument.Watcher} {Z : (linking L X prove check on).argument.Environment}
abbrev budget (X : Row K G (L.Link × L.LinkProof) (Lw × Pw)) (links N turns : ℕ) : Budget (K × Option G) (Option Rq) := byGroup X.below (turns * X.all.length) fun _ => renewing links N (turns * X.all.length)
variable (R links N turns model guard Z) in
abbrev asks : (L.argument X.below).Environment := asker X start (Ok X (fun k r => R.holds k model guard r ∧ R.takes k r) links N turns) Z
variable (V) in
abbrev watches : (L.argument X.below).Watcher := fun i => down X (V (start i)) none
theorem asks_fair : Fair (named R).withLinks (L.argument X.below) (budget X links N turns) model guard (asks R links N turns model guard Z) := fun _ _ e =>
  have k := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2; ⟨fun r m => (k.1 r m).1.1, fun r m => ⟨(k.1 r m).1.2, (k.1 r m).2⟩, k.2⟩
variable (proves : ∀ f pk n s r, (prove pk (n, s) r).run f = ((A.prove pk s r).run f).map fun o => (o.1, n, o.2)) (fair : Fair R.withLinks (linking L X prove check on).argument (renewing links N turns) model guard Z)
include proves in
def realCores (f) (k : A.Keys) : Cores X (honest (L.argument X.below) (k.withGroups X.below) f) (honest (linking L X prove check on).argument (Argument.Keys.withCommitKeys (A := counted A prove) (keys A k)) f) A.State where
  low ls s := (ls, s)
  high w n s := (w, n, s)
  answer s q := .pure (f q, s)
  prove s x := (A.prove (k.2 (x.1, none)).1 s x.2).run f
  renew n g s := ((L.renew k.1 g n s).run f).map fun o => ((o.1, o.2.1), o.2.2)
  a _ _ _ := by rw [PMF.pure_map]; rfl
  a' _ _ _ _ := by rw [PMF.pure_map]; rfl
  p _ _ _ _ := run_bind ..
  p' _ _ _ _ _ := (run_bind ..).trans ((congrArg (PMF.bind · _) (proves ..)).trans (PMF.bind_map ..))
  l _ _ _ _ := by rw [PMF.map_comp]; exact run_bind ..
  l' _ n s _ := by
    rw [← run_row]
    refine (run_bind ..).trans ((congrArg (PMF.bind · _) (run_bind f (renewRow L k.1 n X.all X.junk s) _)).trans ((PMF.bind_bind ..).trans ?_))
    exact congrArg (PMF.bind _) (funext fun _ => PMF.pure_bind ..)
include fair in
theorem fair' (v x) (e : Z v = some x) : (∀ r ∈ x.2, R.holds x.1 model guard r ∧ R.takes x.1 r) ∧ renewing links N turns (v.sessions.map (·.1)) x :=
  let k := fair v x e; ⟨fun r m => ⟨k.1 r m, k.2.1 r m⟩, k.2.2⟩
theorem index_runs {f} {k : A.Keys} (e : A.index.run f = .pure (some k)) : (L.argument X.below).index.run f = .pure (some (k.withGroups X.below)) ∧
    (linking L X prove check on).argument.index.run f = .pure (some (Argument.Keys.withCommitKeys (A := counted A prove) (keys A k))) := by
  constructor <;> simp only [LinkingByKey.argument, Linking.argument, counted, run_bind, e, PMF.pure_bind, OracleAlgorithm.run] <;> rfl
include proves fair in
theorem real_eq {f} {k : A.Keys} (e : A.index.run f = .pure (some k)) (Y : A.Published → Passing K G Rq (L.Link × L.LinkProof) (Lw × Pw) A.Proof X) : let run := (realExp (L.argument X.below) model guard (watches V) (asks R links N turns model guard Z)).run f
    (realExp (linking L X prove check on).argument model guard V Z).run f = run.map (Option.map readBack) ∧
      ∀ w, some w ∈ run.support → w.ivk.1 = k.withGroups X.below ∧ ((∀ x ∈ w.sessions, (Y w.ivk.2).Low x) → ∀ y ∈ (back X (start (prove := prove) (check := check) (on := on)) w).sessions, (Y w.ivk.2).High y) := by
  have one (p : A.Published) (s) := loop_back (X := X) (Z := Z) (Right := fun k r => R.holds k model guard r ∧ R.takes k r) (links := links) (N := N) (turns := turns) (Y := Y p) (i := (k.withGroups X.below, p)) (start := start (L := L) (X := X) (prove := prove) (check := check) (on := on)) (realCores (check := check) (on := on) proves f k) (fair' fair) (V (start (k.withGroups X.below, p))) [] _ [] none [] [] s At.begin
  have c : ((linking L X prove check on).argument.commits k.1 model guard).run f = ((A.commits k.1 model guard).run f).map fun o => (o.1, none, 0, o.2) := by
    simp only [Argument.commits, Linking.argument, counted, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  have c' : ((L.argument X.below).commits k.1 model guard).run f = ((A.commits k.1 model guard).run f).map fun o => (o.1, fun _ => [], o.2) := by
    simp only [Argument.commits, LinkingByKey.argument, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  intro run
  have r : run = ((A.commits k.1 model guard).run f).bind fun o => (loop (honest (L.argument X.below) (k.withGroups X.below) f) (asks R links N turns model guard Z) (watches V (k.withGroups X.below, o.1)) ⟨(k.withGroups X.below, o.1), [], [], []⟩ (fun _ => [], o.2)).map some :=
    (real_run (index_runs (prove := prove) (check := check) (on := on) e).1 ..).trans ((congrArg (PMF.bind · _) c').trans (PMF.bind_map ..))
  rw [r]
  refine ⟨(real_run (index_runs e).2 ..).trans ((congrArg (PMF.bind · _) c).trans ((PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun o => ?_)) (PMF.map_bind ..).symm))), fun w m => ?_⟩
  · exact (congrArg (PMF.map some) (one o.1 o.2).1).trans ((PMF.map_comp ..).trans (by rw [PMF.map_comp]; rfl))
  · obtain ⟨o, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨_, y, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 m
    have := (one o.1 o.2).2 w y; rw [this.1]; exact ⟨rfl, this.2⟩
def idealCores (T : L.Simulator Sh) : Cores X ⟨(T.linked X.below).State, (T.linked X.below).answer, fun s x => (T.linked X.below).prove s x ((named R).withLinks.shown x.1 model guard x.2)⟩
    ⟨(simulator X prove check on T).linked.State, (simulator X prove check on T).linked.answer, fun s x => (simulator X prove check on T).linked.prove s x (R.withLinks.shown x.1 model guard x.2)⟩ T.State where
  low ls s := (ls, s)
  high w _ s := (w, s)
  answer := T.answer
  prove s x := T.prove s ((x.1, none), x.2) (R.shown x.1 model guard x.2)
  renew _ := T.renew
  a _ _ _ := rfl
  a' _ _ _ _ := rfl
  p _ _ _ _ := rfl
  p' _ _ _ _ _ := rfl
  l _ _ _ _ := rfl
  l' _ _ _ _ := PMF.map_comp ..
def anyPass : Passing K G Rq (L.Link × L.LinkProof) (Lw × Pw) A.Proof X := ⟨fun _ => True, fun _ => True, fun _ _ => True, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
include fair in
theorem ideal_eq (T : L.Simulator Sh) : idealExp R.withLinks (linking L X prove check on).argument (simulator X prove check on T).linked model guard V Z =
    (idealExp (named R).withLinks (L.argument X.below) (T.linked X.below) model guard (watches V) (asks R links N turns model guard Z)).map (Option.map readBack) := by
  simp only [idealExp, ideal_loop]
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.symm ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun o => ?_))))))
  obtain _ | a := o; · exact PMF.pure_map ..
  have k := loop_back (X := X) (Z := Z) (Right := fun k r => R.holds k model guard r ∧ R.takes k r) (links := links) (N := N) (turns := turns) (Y := anyPass) (i := (a.1.1.withGroups X.below, a.1.2)) (start := start (L := L) (X := X) (prove := prove) (check := check) (on := on)) (idealCores (prove := prove) (check := check) (on := on) (R := R) (model := model) (guard := guard) T) (fair' fair) (V (start (a.1.1.withGroups X.below, a.1.2))) [] _ [] none [] [] a.2 At.begin
  exact (PMF.map_comp ..).trans (Eq.symm ((congrArg (PMF.map some) k.1).trans (PMF.map_comp ..)))
theorem both (f) (a b : OracleAlgorithm 256 Bool) : Passes f (a.bind fun x => b.bind fun y => .pure (x && y)) ↔ Passes f a ∧ Passes f b := by
  simp only [Passes, PrCoins, prob, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_singleton_right, run_bind, PMF.mem_support_bind_iff, OracleAlgorithm.run, PMF.mem_support_pure_iff]
  refine ⟨fun k => ⟨fun u => let ⟨y, v⟩ := (b.run f).support_nonempty; k ⟨_, u, y, v, rfl⟩, fun v => let ⟨y, u⟩ := (a.run f).support_nonempty; k ⟨y, u, _, v, (Bool.and_false _).symm⟩⟩, fun k ⟨x, u, y, v, e⟩ => ?_⟩
  cases x; exact k.1 u; cases y; exact k.2 v; cases e
variable (steady : ∀ f, ∃ k, A.index.run f = .pure (some k))
omit fair
include proves steady
/-- **Zero knowledge**, at the same error. -/
theorem zeroKnowledge {T : L.Simulator Sh} {ζ g n} (e : X.below = g) (long : X.all.length = n) (h : ZeroKnowledge (named R).withLinks (L.argument g) (byGroup g (turns * n) fun _ => renewing links N (turns * n)) (T.linked g) ζ) :
    ZeroKnowledge R.withLinks (linking L X prove check on).argument (renewing links N turns) (simulator X prove check on T).linked ζ := by
  subst e long
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := h model guard _ (watches V) _ (asks_fair (R := R) (Z := Z)) fun _ => down_bound _ _ _ _ (bound _)
  rw [ideal_eq fair T]; refine ⟨le_trans (iSup_le fun E => le_iSup_of_le (Option.map readBack ⁻¹' E) (le_of_eq ?_)) near, le_antisymm (le_trans ?_ once.le) zero_le⟩
  · have : Pr (realExp (linking L X prove check on).argument model guard V Z) (fun _ => E) = Pr (realExp (L.argument X.below) model guard (watches V) (asks R links N turns model guard Z)) fun _ => Option.map readBack ⁻¹' E := MeasureTheory.lintegral_congr fun f => by
      obtain ⟨_, k⟩ := steady f; unfold PrCoins; rw [(real_eq proves fair k fun _ => anyPass).1, prob_map]
    simp only [this, prob_map]
  · rw [prob_map]; refine prob_on ?_
    rintro (_ | w) - ⟨v, ⟨⟩, bad⟩
    exact ⟨w, rfl, bad⟩
/-- **Completeness**, if a link passes where those of all groups pass, and step 7 reads the link of the key's group. -/
theorem completeness {α}
    (whole : ∀ f ck c c' w, (∀ g, Passes f (L.verifyLink ck g c c' (X.unpack w g).1 (X.unpack w g).2)) → Passes f (check ck c c' w.1 w.2))
    (own : ∀ f k, A.index.run f = .pure (some k) → ∀ name c c' w r π, Passes f (L.verifyOn (k.2 (name, none)).2 c c' (X.unpack w (X.group name)).1 r π) → Passes f (on (k.2 (name, none)).2 c c' w.1 r π))
    {g n} (e : X.below = g) (long : X.all.length = n) (h : Completeness (named R).withLinks (L.argument g) (byGroup g (turns * n) fun _ => renewing links N (turns * n)) α) : Completeness R.withLinks (linking L X prove check on).argument (renewing links N turns) α := by
  subst e long
  refine ⟨fun model guard => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (h.opens model guard), fun model guard V Z fair f => ?_⟩
  · obtain ⟨k, e⟩ := steady f
    have e' := index_runs (L := L) (X := X) (prove := prove) (check := check) (on := on) e
    simp only [openExp, Argument.withKeys, run_bind, e'.1, e'.2, OracleAlgorithm.run, PMF.pure_bind]
    simp only [Linking.argument, LinkingByKey.argument, counted, bind, pure, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  obtain ⟨(k : A.Keys), e⟩ := steady f
  refine le_trans ?_ (h.serves model guard (watches V) _ (asks_fair (R := R) (Z := Z)) f)
  let Y (p : A.Published) : Passing K G Rq (L.Link × L.LinkProof) (Lw × Pw) A.Proof X :=
    { Low x := Passes f ((L.argument X.below).verify ((k.withGroups X.below).2 x.1.1).2 p.1.1 p.2.1 x.1.2 x.2)
      High y := Passes f ((linking L X prove check on).argument.verify ((Argument.Keys.withCommitKeys (A := counted A prove) (keys A k)).2 y.1.1).2 p.1.1 p.2.1 y.1.2 y.2)
      Link g l := Passes f (L.verifyLink k.1 g p.1.1 p.2.1 l.1 l.2)
      one _ _ _ := id
      all _ w := whole f _ _ _ w
      on name r := fun | none, _, a, _ => a | some w, π, a, b => (both ..).2 ⟨whole f _ _ _ w (b w rfl), own f k e name _ _ w r π ((both ..).1 a).2⟩ }
  obtain ⟨e, k⟩ := real_eq (V := V) proves fair e Y
  unfold PrCoins; rw [e, prob_map]; refine prob_on ?_
  rintro (_ | ⟨⟨_, p⟩, ss, tr, cs⟩) m ⟨v, ⟨⟩, bad⟩
  obtain ⟨rfl, k⟩ := k _ m
  exact ⟨_, rfl, fun g => bad ⟨g.1, k g.2⟩⟩
end CommitAndProve.Preprocessing.AtOnce
