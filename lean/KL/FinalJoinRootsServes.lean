-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinRootsServes.lean: sites that join on the way are served in every run, and each twin passes. -/
import KL.FinalJoinServes
import KL.FinalJoinRoots
import KL.YardRootsServe
import KL.BoundOnCopy
noncomputable section
namespace KL.Final.Joining.Roots.Proof
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function Joining.Proof
open scoped ENNReal Classical
variable {J : Joining} {R : J.Roots} {x : J.Secrets} (hands : R.Hands x) (formed : J.Formed)
theorem sides {X} (P : Committed ℕ X) (one : P.copies = 1) (s q h) : let a := (P.release s q).evaluate h; Star.sideOf a = Star.sideOf { a with statement k := Ride.statementOf P.indexLength a.commitment a.weightsFile (a.namesFile k) } := by
  simp only [Star.sideOf, (Ride.release_one h _ one ..).1]
section
variable (t : Bound ((J.sets J.first).setup 0) ((J.site J.first).provider.plans 0) false) {setup base} (t' : Bound setup base false) (told : t.told = t'.told) {y : t.Hands} {y' : t'.Hands} (rows : y.2.rows = y'.2.rows) (own : y.1.2.1 = x.1.1 J.first) (blank : t'.Hands) (spare : t.Hands)
/-- A twin on a copy and a root. -/
abbrev tying {tag} (a : (((campAt x tag).real fun _ _ _ => True).model.store false).Made) (b : (t'.wide.stock blank).Drawn × Star.Posted × Star.Side) : RandomizedOracleAlgorithm (List Bytes) := let B := t.wide.bond (spare, fun _ _ => 0, fun _ _ => 0)
  B.own.bind fun o => (Yard.Roots.side a).asExperimentStep.bind fun u => (B.make (y, (a.1.1, fun _ _ => 0), Tied.retape [t.told.1.tail - 1, t.told.1.rows - 1] b.1) o [] (B.order b.2.2 fun _ => u)).asExperimentStep
include formed told rows own
set_option maxHeartbeats 400000 in
/-- It passes where the word of the weights' one-time index is held. -/
theorem held (hash tag) (first : Bool → Bytes) (is : first false = (Guarded.stack ((J.sets J.first).setup 0).kernel false).bound ++ tag) : let h := endRule.on hash; let Y := (campAt x tag).real fun _ _ _ => True
    ∀ b ∈ (((t'.wide.stock blank).make y').run h).support, ∀ μ, Yard.Drawn h (Y.model.part false) μ → ∀ a ∈ ((Y.model.make Y.trees Y.leaves false x.1 μ).run h).support, ∀ file ∈ ((tying t t' (y := y) blank spare a b).run h).support, ∀ files : ProofFiles,
      files.weights = a.2.weightsFile ∧ files.names = a.2.namesFile 1 → files.weights.head? = some 0 ∧ (t.wideAt first).Passes h (Star.filed false a.2.commitment files b.2.1 file) := by
  intro h Y b m μ drawn a u file v files shown
  let E := (campAt x tag).model; have firm := (firmAt formed x tag le_rfl).1
  obtain ⟨r, p, u⟩ := Ride.mem_bind u; rw [Star.step_map, PMF.mem_support_pure_iff] at u
  obtain ⟨d, q, w⟩ := Ride.mem_bind m; rw [Star.step_map, PMF.mem_support_pure_iff] at w
  obtain ⟨o, z, v⟩ := Ride.mem_bind v; obtain ⟨_, s, v⟩ := Ride.mem_bind v; rw [Ride.run_step, PMF.mem_support_pure_iff] at s v; subst s
  let σ := (filledUp (Y.model.part false).anchor.2.leaves μ).onto r.2
  have is' : a.2 = (E.store.release x.1 (renew μ.1.tape r.1, σ)).evaluate h := (congrArg (·.2) u).trans ((firm.1.padded firm.2 false x.1 r.1 r.2 h μ).trans (congrArg (·.evaluate h) (Stack.Link.first_eq ..)))
  have side : (Yard.Roots.side (Y := Y) a).evaluate h = (Star.sideOf a.2).evaluate h := by
    have := sides E.store.part.salted rfl [] ((E.store.committer x.1 (renew μ.1.tape r.1)).salted σ) h; dsimp only at this; erw [← is'] at this; exact congrArg (·.evaluate h) this.symm
  have k := t.passesOnStack first (J.site J.first).provider.footing.passes y t' told rows hash blank (spare, fun _ _ => 0, fun _ _ => 0) E rfl x.1
    ⟨rfl, by simp only [Spun.rebound, is]; rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩ (congrArg (·.1) own) ⟨firm.1.yes, firm.1.plans, firm.1.one, firm.1.total⟩ (renew μ.1.tape r.1, σ) (r.1, fun _ _ => 0) (Stack.tail_later (D := E) _ _).symm d o
    ⟨padded_full drawn (salts_full (by exact fun _ => trivial) p), salts_full (by exact fun _ => trivial) q, salts_full (by exact fun _ => trivial) z⟩ files
  dsimp only at k; erw [← is'] at k
  refine ⟨(congrArg List.head? (shown.1.trans (congrArg (·.weightsFile) is'))).trans (Committed.release_mark (Name := ℕ) _ _ fun _ _ _ => rfl), ?_⟩
  rw [v, side, w, show a.1.1 = r.1 from congrArg (·.1.1) u]; exact k shown
attribute [local irreducible] comparesOnce Star.filed in
theorem takes (hash) {model} (m : model () = J.making.evaluate (endRule.on hash) ()) (i : J.Name) : let h := endRule.on hash; let Y := yard x model
    ∀ {b}, b ∈ (((t'.wide.stock blank).make y').run h).support → ∀ {μ}, Yard.Drawn h (Y.model.part false) μ → ∀ {a}, a ∈ ((Y.model.make Y.trees Y.leaves false x.1 μ).run h).support → ∀ {file}, file ∈ ((tying t t' (y := y) blank spare a b).run h).support → ∀ g : Release ℕ,
      let f : ProofFiles := ⟨a.2.weightsFile, a.2.namesFile 1, [], [], g.commitment, g.weightsFile, g.namesFile 1⟩; let z := Star.filed false a.2.commitment (newly (known h model i (a.2.commitment, [f])).2 f) b.2.1 file
      ∀ other : Setup, t.root.on ((J.sets J.first).setup 0).schedules false = t.root.on other.schedules false → (t.root.ahead other.schedules other.layout false ()).isSome →
        (comparesOnce other (some t.root) false z.2.1.safeguardCommitment z.1 ((t.request.1, t.request.2, (z.2.1, none, none), [z.2.2]), (model ()).tag, (model ()).sealed)).evaluate hash = true := by
  intro h Y b drawn μ master a copy file from' g f z other alike taken
  let S := (J.sets J.first).setup 0; let made := S.outer.make.evaluate h
  have first : model () = made false := by rw [m]; exact congrFun ((Joining.Proof.alike formed h).1 J.first).1 false
  obtain ⟨zero, passes⟩ := held formed t t' told rows own blank spare hash (J.indexes.tags model ()) (fun c => (Guarded.stack S.kernel c).bound ++ S.kernel.tagsOf made c) (congrArg _ (if_congr .rfl (congrArg (·.tag.1) first.symm) rfl)) b drawn μ master a copy file from' f ⟨rfl, rfl⟩
  have k := t.takesOnce ((formed J.first).1.2 0).1 passes zero other alike taken
  have model' : (known h model i (a.2.commitment, [f])).2.1 = ((S.outer.paste made (a.2.commitment, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate h).1 := by
    have a' j := (Final.Proof.checked ((J.sets j).accepted 0)).1; have F j := ((formed j).1.2 0).1.2.1
    have e : (known h model i (a.2.commitment, [f])).2 = (((J.sets i).outer.paste (fun c => bif c then guardAt h i else model ()) (a.2.commitment, g.commitment) (f.weights, f.safeguardWeights)).evaluate h) := congrArg Prod.snd (Outer.started ..)
    rw [e]; simp only [Outer.paste, evaluate_bind, evaluate_pure, cond, first]
    exact congrArg (DeterministicOracleAlgorithm.evaluate h) (Guarded.pastes_same (a' i) (a' J.first) (F i) (F _) (sameModel formed i) ((made false).tag, (made false).sealed) ..)
  have same {p q : Bytes × Bytes} (e : p.1 = q.1) (c r v) : Star.filed false c (newly p f) r v = Star.filed false c (newly q f) r v := by simp only [Star.filed, cond, newly, e]; split <;> rfl
  have all (y y' : Commitment × ProofFiles × Bytes) (z z' : Indexed Tag) (p : y = y') (q : z = z') (k : (comparesOnce other (some t.root) false y'.2.1.safeguardCommitment y'.1 ((t.request.1, t.request.2, (y'.2.1, none, none), [y'.2.2]), z'.tag, z'.sealed)).evaluate hash = true) :
      (comparesOnce other (some t.root) false y.2.1.safeguardCommitment y.1 ((t.request.1, t.request.2, (y.2.1, none, none), [y.2.2]), z.tag, z.sealed)).evaluate hash = true := by subst p q; exact k
  exact all _ _ _ _ (same model' ..) first k
end
include formed
omit formed in
theorem walk_bare {h σ} {inner outer τ} (w : R.front.Walk h σ inner outer τ) : J.front.Walk h σ (inner.map fun b => (b.1, b.2.1.1, b.2.2)) (outer.map fun b => (b.1, b.2.1.1, b.2.2)) τ ∧ inner.map (·.2.1.2) = outer.map (·.2.1.2) := by
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | snoc m file own _ a b ih =>
    subst a b; simp only [List.map_append, List.map_cons, List.map_nil, ih.2, front, Front.beside, evaluate_bind, evaluate_pure]
    exact ⟨Front.Walk.snoc (w := J.front) m file.1 own ih.1 rfl rfl, trivial⟩
omit formed in
theorem walk_take {I : Interface} {M P F} {w : Front I M P F} {h σ inner outer τ} (k : w.Walk h σ inner outer τ) : inner.length = outer.length ∧ ∀ t, ∃ τ, w.Walk h σ (inner.take t) (outer.take t) τ := by
  induction k with
  | nil => exact ⟨rfl, fun _ => ⟨_, by simpa using .nil⟩⟩
  | @snoc inner outer _ _ _ m file own k a b ih =>
    refine ⟨by simp [ih.1], fun t => (Nat.lt_or_ge inner.length t).elim (fun lt => ?_) fun le => ?_⟩
    · rw [List.take_of_length_le (by simpa using lt), List.take_of_length_le (by simpa [← ih.1] using lt)]; exact ⟨_, k.snoc m file own a b⟩
    rw [List.take_append_of_le_length le, List.take_append_of_le_length (ih.1 ▸ le)]; exact ih.2 t
set_option maxHeartbeats 800000 in
/-- **Statement 4, where searches find.** -/
theorem found [Lifetime] : HoldsInEveryRun (unruled hands) J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → R.Served x hash view := by
  have inner (model : Unit → Indexed Tag) b p := Yard.Roots.holds (Y := yard x model) (R := R.upon _ rfl) (hands.at id) (x.1, fun g => x.2 g.1) (b := b) (q := 0) (p := p) (servesAt formed (fun tag => (handsAt x tag formed).2) model)
  have added := Front.holds (w := R.front) (outer := ⟨plainTakes x, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (fun h σ m l y => Joining.Proof.picked formed h σ m l y) fun b p => Sealed.holds (first := J.making.asExperimentStep) (inner · b p)
  have all := Routing.holds (I := R.interfaceAsRun) (route := route x) (admits := J.limits.admits) (back := Sum.map (fun m => ⟨m.1, (J.member _).standsFor m.2⟩) id) (Joining.Proof.keeps x)
    (HoldsInEveryRun.onRequests (I := R.interfaceAsRun) (change := (scores x).tag) added fun _ _ => id)
  rintro run _ view seen finds hash rfl
  obtain ⟨⟨u, ⟨m, k, made, drawn, posted, μ, master, tied⟩, ⟨-, shown⟩, ⟨σ, walk⟩, parts⟩, back⟩ := all run _ view seen
  obtain ⟨walk, bonds⟩ := walk_bare walk
  let h := endRule.on hash; let model := u.published.2
  let u' : ServiceView (J.taggedFace.also (Unit → Indexed Tag)) := { commitment := u.commitment, published := ((), model), batches := u.batches.map fun b => (b.1, b.2.1.1, b.2.2), parts := u.parts }
  have outer : ((ServiceView.onRequests (I := R.interfaceAsRun) (scores x).tag (asRun view)).batches.map fun b => (b.1, b.2.1.1, b.2.2)) = (ServiceView.onRequests (I := J.interfaceAsRun) (scores x).tag (asRun (R.bare view))).batches := by
    simp only [ServiceView.onRequests, asRun, bare, List.map_map]; rfl
  rw [outer] at walk
  refine ⟨servedOf formed (u := u') finds m k walk ?_ (List.forall_mem_map.2 back), fun t b at' e => ?_⟩
  · refine parts.trans (List.map_congr_left fun a _ => ?_)
    rw [← outer, List.getElem?_map]; cases (ServiceView.onRequests (I := R.interfaceAsRun) (scores x).tag (asRun view)).batches[a.1]? <;> rfl
  obtain ⟨built, same⟩ := Joining.Proof.alike formed h
  let Y := yard x model; let out := (ServiceView.onRequests (I := J.interfaceAsRun) (scores x).tag (asRun (R.bare view))).batches
  have early t : Walked x h model (u'.batches.take t) (out.take t) ((walk_take walk).2 t).choose := (walked ((walk_take walk).2 t).choose_spec (fun v e j s a => by
    have lt := (List.getElem?_eq_some_iff.1 (e ▸ a)).1; have le : j < t := lt.trans_le (List.length_take_le ..)
    have := k.1.1 j s ((List.getElem?_take_of_lt le).symm.trans (e ▸ a)); dsimp only at this ⊢; erw [e, List.take_take, min_eq_left le.le]; exact this) (k.1.2.1.sublist (List.Sublist.filterMap _ (List.take_sublist ..)))).1
  obtain ⟨-, e₂, -⟩ := turns_tagged (scores x).tag (asRun (R.bare view))
  have len : u.batches.length = view.batches.length := by simpa [ServiceView.onRequests, asRun] using congrArg List.length bonds
  have lt := (List.getElem?_eq_some_iff.1 at').1
  obtain ⟨c, here⟩ : ∃ c, u.batches[t]? = some c := ⟨_, List.getElem?_eq_getElem (len ▸ lt)⟩
  have twins : b.2.1.2.2 = c.2.1.2 := by have := congrArg (·[t]?) bonds; simp only [ServiceView.onRequests, asRun, List.getElem?_map, here, at', Option.map_some] at this; exact (Option.some.inj this).symm
  have ahead : (joined ((asRun (R.bare view)).batches.take t)).length = (Y.members (u'.batches.take t)).length := by erw [← e₂, (early t).members, List.length_map, List.length_map]
  have now : joined [(b.2.1.1, b.2.1.2.1, [])] = (Y.joining ((c.1, c.2.1.1, c.2.2))).toList.map fun z => (z.1.1, z.2.1, (adding h model z.1.1).shows z.2.2 (known h model z.1.1 z.2)) := by
    have p := (early (t + 1)).joins; have q := (early t).joins
    have a : out[t]? = some (b.2.1.1, b.2.1.2.1, b.2.2.map fun o => ((scores x).tag b.2.1.1 o.1, o.2)) := by simp only [out, ServiceView.onRequests, asRun, bare, List.getElem?_map, at', Option.map_some]
    have a' : u'.batches[t]? = some ((c.1, c.2.1.1, c.2.2)) := by simp only [u', List.getElem?_map, here]; rfl
    rw [List.take_add_one, List.take_add_one, a, a'] at p; unfold joined at p q; erw [List.filterMap_append, List.filterMap_append, List.map_append, ← q] at p
    refine Eq.trans ?_ ((List.append_cancel_left p).trans (congrArg _ (by cases e : Y.joining (c.1, c.2.1.1, c.2.2); exacts [List.filterMap_cons_none e, List.filterMap_cons_some e])))
    obtain ⟨_, ⟨_ | _, ⟨_ | _ | _, _⟩⟩, _⟩ := b <;> rfl
  have t₁ := tied t c here
  intro n; simp only [n, ahead, now, twins]; unfold Yard.Roots.Tied Yard.Roots.plain at t₁
  cases z : Y.joining ((c.1, c.2.1.1, c.2.2)) <;> erw [z] at t₁; · exact congrFun t₁ e
  rename_i y; obtain ⟨ν, kept, copies, files, each⟩ := t₁
  have one := each e
  show if _ then _ else _; split <;> rename_i s
  swap; · erw [if_neg s] at one; exact one
  erw [if_pos s] at one; obtain ⟨file, from', is⟩ := one
  obtain ⟨a, copy, rest⟩ := Ride.mem_bind copies; obtain ⟨g, -, rest⟩ := Ride.mem_bind rest; obtain ⟨str, -, rfl⟩ := Ride.mem_map_run rest
  rw [Ride.run_step, PMF.mem_support_pure_iff] at m
  have k := takes formed (R.tie e) (R.tie (R.maker (R.rootOf e))) (R.same e) (hands.rows e) (hands.own e) (R.blank _) (R.blank e) hash (congrFun m ()) y.1.1 (Star.mem_each drawn (R.rootOf e)) master copy from' g.2
  have p : view.published = (fun j => (made j).2.1, (model ()).tag, (model ()).sealed) := shown.trans (congrArg (·, _) posted)
  rw [p]; dsimp only; erw [files]; exact ⟨_, file, rfl, is, k⟩
end KL.Final.Joining.Roots.Proof
