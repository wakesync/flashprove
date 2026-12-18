-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Under
/- The walk of a class, from its parts. -/
open Lean Elab Meta KL KL.Dsl KL.Narrow KL.Menu
namespace Consts.Walked
deriving instance ToExpr for Spec.Ix
deriving instance ToExpr for Spec.Ex
deriving instance ToExpr for Narrow.Word
deriving instance ToExpr for Narrow.Size
deriving instance ToExpr for Narrow.Place
deriving instance ToExpr for Narrow.Line
deriving instance ToExpr for Narrow.Role
/-- The resolved families, what stands for their variables, and their lines. -/
def walkData (n : Lean.Name) (model : String) (files : List String) : CoreM Unit := do
  let file (x : String) : CoreM String := IO.FS.readFile s!"../examples/{x}"
  let spec := (← IO.ofExcept (readWritten [← file model])).resolved (readFiles (← files.mapM file))
  let mut all := []
  for ((H, m), j) in ((@Views.hosts (spec.graded [] "") Spec.dial).zip spec.families).zipIdx do
    let X := scope H (j + 1) m; quoted (n.str s!"roles{j}") X.roles; let raw := (fields X H m [H.on]).toOption.getD []
    quoted (n.str s!"raw{j}") raw; all := all ++ raw
  quoted (n.str "model") spec; quoted (n.str "lines") all.eraseDups
noncomputable def hardest (p : String → Prop) : {s // p s → ∀ t, p t} := ⟨Classical.epsilon (¬p ·), fun h t => by_contra fun n => Classical.epsilon_spec (p := (¬p ·)) ⟨t, n⟩ h⟩
/-- ∀ s : String, p s, from the copy of p at a closed string that the kernel can't open. -/
elab "hidden_text" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal; let t ← instantiateMVars (← g.getType)
  let (g, t) ← match ← (quicker t).run' {} with | some (u, h) => pure (← g.replaceTargetEq u (mkApp4 (mkConst ``eq_of_heq [1]) (.sort 0) t u h), u) | none => pure (g, t)
  let .forallE n d b i := t | throwError "∀"
  let p := Expr.lam n d b i; let q ← withLocalDeclD `x d fun x => do mkLambdaFVars #[x] (← mkArrow (p.beta #[x]) t)
  let name ← mkAuxDeclName `_text
  addDecl (.opaqueDecl { name, levelParams := [], type := mkApp2 (mkConst ``Subtype [1]) d q, value := mkApp (mkConst ``hardest) p, isUnsafe := false })
  let m ← mkFreshExprSyntheticOpaqueMVar (p.beta #[mkApp3 (mkConst ``Subtype.val [1]) d q (mkConst name)])
  g.assign (mkApp (mkApp3 (mkConst ``Subtype.property [1]) d q (mkConst name)) m); Tactic.replaceMainGoal [m.mvarId!]
@[reducible] def relined (P : Depth) (s : String) : Depth := ⟨match P.grade with | .made z _ => .made z s | .far z _ => .far z s | g => g⟩
theorem relined_graded (spec : Dsl.Spec) (b s t) : relined (spec.graded b s) t = spec.graded b t := by unfold relined Spec.graded; cases spec.far <;> rfl
def hostAt (P : Depth) (s : String) (k : ℕ) : Narrow.Host := (@Views.hosts (relined P s) Spec.dial).getD k ⟨.real, own "", [], [], []⟩
def familyAt (spec : Dsl.Spec) (k : ℕ) : Dsl.Model := spec.families.getD k ⟨.real, [], [], []⟩
/-- Host k serves family k alone, with these lines. -/
structure Serves (H : Narrow.Host) (spec : Dsl.Spec) (k : ℕ) (known : List (String × Role)) (raw : List Narrow.Line) : Prop where
  alone : (spec.families.zipIdx 1).filter (·.1.scheme = H.scheme) = [(familyAt spec k, k + 1)]
  roles : roles H (k + 1) (familyAt spec k) = known
  probed : (fields ⟨k + 1, known, true⟩ H (familyAt spec k) [H.on]).toBool
  tried : (fields ⟨k + 1, known, false⟩ H (familyAt spec k) [own s!"{top}/c{k}/p{k + 1}"]).toBool
  raw : fields ⟨k + 1, known, false⟩ H (familyAt spec k) [H.on] = .ok raw
  plain : H.on.hosted ∧ H.view.every (·.plain) 32
theorem okOf {ε α} {x : Except ε α} (h : x.toBool) : ∃ a, x = .ok a := by cases x; exacts [(nomatch h), ⟨_, rfl⟩]
theorem allOk {ε α} {f : α → Except ε Unit} : ∀ {l : List α}, (∀ x ∈ l, f x = .ok ()) → l.forM f = .ok ()
  | [], _ => rfl
  | a :: l, h => by rw [List.forM, h a (.head _)]; exact allOk fun x m => h x (.tail _ m)
variable {spec : Dsl.Spec} {hosts : List Narrow.Host} {raws : List (List Narrow.Line)}
theorem Serves.hosted {H k known raw} (h : Serves H spec k known raw) : Narrow.hosted H spec.families k = .ok raw := by
  obtain ⟨_, e⟩ := okOf h.tried
  simp only [Narrow.hosted, h.alone, Narrow.pick, scope, h.roles, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, e]; exact h.raw
theorem raw_eq {n} (h : List.Forall₂ (fun q r => ∃ known, Serves q.1 spec q.2 known r) (hosts.zipIdx n) raws) : ((hosts.zipIdx n).mapM fun q => Narrow.hosted q.1 spec.families q.2) = .ok raws := by
  generalize hosts.zipIdx n = l at h
  induction h with | nil => rfl | cons a _ ih => rw [List.mapM_cons, a.choose_spec.hosted, ih]; rfl
def fair (l : List Narrow.Line) : Bool := l.all (·.ok) ∧ (names l).Nodup
theorem compiled {lines} (h : List.Forall₂ (fun q r => ∃ known, Serves q.1 spec q.2 known r) hosts.zipIdx raws) (all : ∀ m ∈ spec.families, hosts.any (·.scheme = m.scheme))
    (e : raws.flatten.eraseDups = lines) (ok : fair lines) : Narrow.compile hosts spec.families = .ok lines ∧ rawLines hosts spec.families = .ok raws.flatten ∧ hosts.all fun H => H.on.hosted ∧ H.view.every (·.plain) 32 := by
  have each H (m : H ∈ hosts) : ∃ k known raw, Serves H spec k known raw := by
    obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem m
    have := h.length_eq; obtain ⟨_, s⟩ := List.forall₂_iff_get.1 h |>.2 k (by simpa) (by simpa [← this]); exact ⟨k, _, _, by simpa using s⟩
  have r : rawLines hosts spec.families = .ok raws.flatten := by rw [rawLines, raw_eq h]; rfl
  refine ⟨?_, r, List.all_eq_true.2 fun H m => let ⟨_, _, _, s⟩ := each H m; decide_eq_true s.plain⟩
  rw [Narrow.compile, allOk, r]
  · show Except.mapError _ (Narrow.need (fair raws.flatten.eraseDups) _ _ >>= fun _ => pure raws.flatten.eraseDups) = _
    rw [e, ok]; rfl
  intro q m; rw [all _ (List.fst_mem_of_mem_zipIdx m)]
  refine allOk fun H u => ?_
  obtain ⟨u, v⟩ := List.mem_filter.1 u; obtain ⟨k, _, _, s⟩ := each H u
  obtain rfl := List.mem_singleton.1 (s.alone ▸ List.mem_filter.2 ⟨m, by simpa [eq_comm] using v⟩)
  obtain ⟨_, p⟩ := okOf s.probed; simp only [scope, s.roles, p]; rfl
def printed (lines : List Narrow.Line) : List Char := [';'].intercalate (lines.map (·.shown.toList.map fun c => if c = ' ' then '~' else c))
/-- The tests of the walk, but for the compiler's runs. -/
def rest (P : Depth) (spec : Dsl.Spec) (raw lines : List Narrow.Line) : Bool := let D := Spec.dial
  (spec.hosted.toBool ∧ spec.budgets.toOption = some P.budgets ∧ 1 < spec.families.length) ∧ (raw.eraseDups = lines ∧ fair lines ∧ printed lines = P.lines.toList) ∧
  (wordy raw ∧ raw.all (·.found (Views.tools D)) ∧ (Narrow.more (Views.tools D).all lines).keys.Nodup) ∧ (Narrow.more (levers D) lines).held ∧ cutFits D
theorem walk_class {P : Depth} {lines} {x : Dsl.Spec} (same : x.families = spec.families ∧ x.requires = spec.requires) (bare : spec = spec.modelAlone) (graded : spec.graded P.budgets P.lines = P)
    (runs : ∀ s, let hosts := @Views.hosts (relined P s) Spec.dial; List.Forall₂ (fun q r => ∃ known, Serves q.1 spec q.2 known r) hosts.zipIdx raws ∧ ∀ m ∈ spec.families, hosts.any (·.scheme = m.scheme))
    (plain : spec.plainly Spec.dial) (k : rest P spec raws.flatten lines) (read : narrowing Spec.dial = some lines) : x.walk = .ok (.menu P Spec.dial) := by
  obtain ⟨⟨a, b, n⟩, ⟨e, ok, p⟩, t, u, v⟩ := of_decide_eq_true k
  have c s := compiled (runs s).1 (runs s).2 e ok
  have g s : relined P s = spec.graded P.budgets s := by rw [← relined_graded _ _ P.lines, graded]
  have f : spec.framed = .ok (.menu P Spec.dial) := by
    obtain ⟨_, a⟩ := okOf a
    replace b : spec.budgets = .ok P.budgets := by revert b; cases spec.budgets <;> simp [Except.toOption]
    have w : ";".intercalate (lines.map fun x => .ofList (x.shown.toList.map fun c => if c = ' ' then '~' else c)) = P.lines := String.toList_inj.1 (by rw [← p]; simp [String.toList_intercalate, printed, Function.comp_def])
    have c0 : spec.compile (spec.graded P.budgets "") = .ok lines := g "" ▸ (c "").1
    have c1 := c P.lines; rw [g, graded] at c1
    have y : Narrow.tidy (Views.tools Spec.dial) (Views.hosts Spec.dial) spec.families := decide_eq_true ⟨c1.2.2, by rw [c1.2.1]; exact decide_eq_true (e ▸ t)⟩
    simp only [Spec.framed, a, b, bind, Except.bind, c0]; rw [w, graded]
    simp only [bind, Except.bind, show spec.compile P = .ok lines from c1.1, read, Spec.neat, plain, y, u, v, decide_true, Walk.need, if_true]; rfl
  obtain ⟨fs, r, _, _⟩ := x; obtain ⟨fs', r', _, _⟩ := spec; cases bare; obtain ⟨⟨⟩, ⟨⟩⟩ := same
  obtain _ | ⟨_, _ | _⟩ := fs; · cases n
  · cases Nat.lt_irrefl _ n
  exact Eq.trans (by kern) f
theorem serves_eq {x : Dsl.Spec} (same : x.families = spec.families ∧ x.requires = spec.requires) : x.serves = spec.serves := by cases x; cases spec; obtain ⟨⟨⟩, ⟨⟩⟩ := same; rfl
/-- A miss, whose message isn't read. -/
def missed (l : List Tried) (path why : String) : Tried := .error (false, match deepest l with | .error e => e.2 | _ => s!"{path}: {why}")
theorem missed_eq (l path why) : deepest l *> Narrow.apart path why = missed l path why := by unfold missed deepest; dsimp only; cases List.foldl _ _ l <;> rfl
noncomputable def lazily : {f // @Narrow.run = f} := ⟨_, by delta Narrow.run Narrow.run._f; simp -zeta only [missed_eq]; exact rfl⟩
run_meta do define `Consts.Walked.step (← getConstInfo ``Narrow.run).type (← getConstInfo ``lazily).value!.appFn!.appArg!
#lift step
@[swift] theorem step_eq : @Narrow.run = @ClassWalk.Consts.Walked.step := lazily.2.trans ClassWalk.Consts.Walked.step.eq
set_option maxHeartbeats 0 in
#lift Narrow.compile Narrow.tidy hostAt familyAt rest Dsl.Spec.host Dsl.Spec.plainly Dsl.Spec.serves
end Consts.Walked
