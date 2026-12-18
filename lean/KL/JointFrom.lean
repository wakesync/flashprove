-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointFrom.lean: starts at given draws; kits, roots, bonds and the board follow a permutation of IDs. -/
import KL.JointMoves
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Counted Star Kits Function
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
variable {X Report Tail : Type} {σ : Digest → Digest} {h h' : Hash}
/-- The ID of a commitment alone. -/
def _root_.FlashProve.Compiler.Star.Stock.id (K : Stock) (y : K.Root) (d : K.Drawn × Salts) : DeterministicOracleAlgorithm Commitment := let q := (K.committer y d.1).salted d.2; K.part.salted.commit [] q.secret q.randomness
theorem stock_id (K : Stock) (y d) : ((K.release y d).evaluate h).1.1 = (K.id y d).evaluate h := by
  simp only [Stock.release, evaluate_bind, evaluate_pure]; exact Committed.release_commitment h _ [] _
def Alone (K : Stock) : Prop := K.draw.QueryBound 0 ∧ Plain K.part ∧ Other K.part ∧ ∀ y d a b c, ((K.committer y d).attempts [] a b c).2.EvenLeaves
theorem noAlone (j) : Alone (noStock j) := j.elim0
theorem alone {K : Stock} {room abort once} (good : K.Good room abort once) (other : Other K.part) : Alone K := ⟨good.draw, good.plain, other, good.even⟩
def Ties (B : Bond) : Prop := B.label = "batch" ∧ ∀ D t s a b c, (B.attempts D t s a b c).2.EvenLeaves ∧ (B.attempts D t s a b c).1.length = 2
theorem Turned.stock (t : Turned σ h h') {K : Stock} (k : Alone K) (y d) : let a := (K.release y d).evaluate h; let b := (K.release y d).evaluate h'; b.1 = movedPost σ a.1 ∧ Twin σ a.2 b.2 := by
  have even a b c : (((K.committer y d.1).salted d.2).attempts [] a b c).2.EvenLeaves := (k.2.2.2 ..).salted _
  simp only [Stock.release, evaluate_bind, evaluate_pure]
  exact ⟨by rw [t.release (P := K.part.salted) k.2.1 k.2.2.1 _ even]; rfl, t.side (P := K.part.salted) k.2.1 k.2.2.1 _ even⟩
theorem Turned.stockId (t : Turned σ h h') {K : Stock} (k : Alone K) (y d) : (K.id y d).evaluate h' = σ ((K.id y d).evaluate h) := t.commit (P := K.part.salted) k.2.1 k.2.2.1 ..
def stockDraws {n} (K : Fin n → Stock) : RA (∀ j, (K j).Drawn × Salts) := each fun j => withSalts (K j).draw (K j).trees (K j).leaves 32
theorem stockDraws_quiet {n} {K : Fin n → Stock} (k : ∀ j, Alone (K j)) : (stockDraws K).QueryBound 0 := qb_each (c := 0) fun j => withSalts_noQuery (k j).1 ..
theorem Turned.files (t : Turned σ h h') {T : Star Report} (node : ∀ i, Shaped (T.node i)) (stock : ∀ j, Alone (T.stock j)) (bond : ∀ e, Ties (T.bond e)) (z r) : (T.files z r).run h' = ((T.files z r).run h).map (Prod.map (movedPost σ ∘ ·) id) := by
  have made h : (each fun j => (T.stock j).make (z.y j)).run h = ((stockDraws T.stock).run h).map fun d j => ((d j).1, ((T.stock j).release (z.y j) (d j)).evaluate h) :=
    each_map (fun j (d : _ × Salts) => (d.1, ((T.stock j).release (z.y j) d).evaluate h)) fun j => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..))
  simp only [Star.files, Ride.run_bind _ _ (each _), each_sure, PMF.pure_bind, made, PMF.bind_map, PMF.map_bind, run_quiet h' h _ (stockDraws_quiet stock), comp_def]
  refine congrArg _ (funext fun d => ?_)
  have two (B : Bond) {a a' b b'} (u : Twin σ a a') (v : ∀ c, Twin σ (b c) (b' c)) c : Twin σ (B.order a b c) (B.order a' b' c) := by unfold Bond.order; split; exacts [v c, u]
  rw [each_map (h := h) (h' := h') (fun _ => id) fun e => drawn (own_quiet _) fun o => stepped (φ := id) ((congrArg (fun s => ((T.bond e).make _ o s _).evaluate h') (t.sides (node _) ..).1).trans
    (t.bond (bond e).1 ((bond e).2 _ _ _) (two _ (t.stock (stock _) ..).2 (t.sides (node _) ..).2))), PMF.bind_map]
  exact congrArg _ (funext fun _ => sure (h' := h') (Prod.ext (funext fun j => (t.stock (stock j) ..).1) rfl))

/-! ## Kits -/
section
variable [Fintype Tail] [Nonempty Tail] (S : Sites Report Tail) (first : ∀ e, (S.life e).types.Randomness → (S.node (S.site e)).T.Randomness) (more : (∀ i, (S.node i).T.Randomness) → RA X) (x : ∀ i, (S.node i).Secrets)
def serviceFrom (μ : Fin S.k → Master Tail) : type_of% (service S more x).start := (each fun i => outset _ (x i) (S.write i μ)).bind fun a => (more fun i => (a i).2.2.2.2.1).bind fun f =>
  .done (default, (fun i => ((a i).1, (a i).2.1), f), fun i => (a i).2.2, [])
def programFrom (μ : Fin S.k → Master Tail) : type_of% (program S first more).start := (each fun e => (S.life e).begin (S.blank e) (μ ∘ S.of e)).bind fun y => (more (draws S first (μ, y))).bind fun f =>
  .done (default, (fun i => shown (μ, y) (S.find i 0), f), (shown (μ, y), fun _ => [], []), (feigned S.blank y).1)
theorem service_from : (service S more x).start = S.masters.bind (serviceFrom S more x) := (Ride.assoc ..).trans (congrArg _ (funext fun _ => Ride.assoc ..))
theorem program_from : (program S first more).start = S.masters.bind (programFrom S first more) := by simp only [program, before, copies, begun, Ride.assoc]; rfl
theorem from_asks {S : Sites Report Tail} {more : _ → RA X} {f} (few : ∀ r, (more r).QueryBound f) (μ) : (∀ {a} x, (∀ i, ∃ b z o, Nonempty ((S.node i).Good b z o a)) → (serviceFrom S more x μ).QueryBound (S.m * a + f)) ∧
    ∀ {bounds sizes moves once asks} first, S.Good bounds sizes moves once asks → (programFrom S first more μ).QueryBound (S.n * (9 * once + 14) + f) :=
  ⟨fun {a} x k => ManyProofsKit.qb_bind (qb_each fun i => let ⟨_, _, _, ⟨g⟩⟩ := k i; Nat.zero_add a ▸ ManyProofsKit.qb_bind g.form.draws.1 fun _ => qb_done (Node.start_asks g ..) _) fun _ => qb_done (few _) _,
    fun _ good => ManyProofsKit.qb_bind (qb_each fun e => Life.begin_asks (good.life e) ..) fun _ => qb_done (few _) _⟩
def movedService (σ : Digest → Digest) (s : (service S more x).State) : (service S more x).State := (fun i => movedNode σ (s.1 i), s.2)
def movedProgram (σ : Digest → Digest) (s : (program S first more).State) : (program S first more).State := ((movedOwn σ ∘ s.1.1, s.1.2), fun e => movedLife σ (s.2.1 e), s.2.2)
variable {S more} (t : Turned σ h h') {φ} (files : ∀ r, (more r).run h' = ((more r).run h).map φ)
include t files
theorem Turned.service (node : ∀ i, Shaped (S.node i)) : Moves h h' (bare (service S more x)) (movedBatch (Report := Report) σ) (movedPart σ) (movedService S more x σ) ∧
    ∀ μ, (serviceFrom S more x μ).run h' = ((serviceFrom S more x μ).run h).map (Prod.map id (Prod.map (Prod.map (movedOwn σ ∘ ·) φ) (movedService S more x σ))) :=
  have k := Moves.together (I := Ride.Linked Unit Report) fun i => t.node (node i) (x i)
  ⟨⟨k.1, k.2, k.3, k.4⟩, fun μ => by
    rw [serviceFrom, Ride.run_bind, Ride.run_bind, each_map _ fun i => t.outset (node i) (x i) _, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun _ => moved (files _) fun _ => rfl)⟩
theorem Turned.program {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks) (life : ∀ e, (∀ c, Other ((S.life e).part c)) ∧ ∀ m x r t l, Laid ((S.life e).honest.strategy m x r t l)) :
    Moves h h' (program S first more) (movedBatch (Report := Report) σ) (movedPart σ) (movedProgram S first more σ) ∧ ∀ μ, (programFrom S first more μ).run h' = ((programFrom S first more μ).run h).map (Prod.map id (Prod.map (Prod.map (movedOwn σ ∘ ·) φ) (movedProgram S first more σ))) ∧
      ∀ y ∈ ((programFrom S first more μ).run h).support, (program S first more).laid y.2.2 = fun _ => none := by
  have k := Moves.all (I := Ride.Linked Unit Report) fun e => t.life (good.life e) (life e).2
  refine ⟨⟨fun s => k.laid s.2, fun s u l a => ?_, fun s j a b => ?_, fun s v => ⟨fun u l a z => ?_, fun j a b z => ?_⟩⟩, fun μ => ⟨?_, fun y m => ?_⟩⟩
  · simp only [Joint.program, before, turns, Sites.turns, movedProgram]
    split; swap; · exact sure rfl
    obtain ⟨i, _ | u⟩ := u; exacts [sure rfl, moved (k.batch ..) fun _ => rfl]
  · simp only [Joint.program, before, turns, Sites.turns, movedProgram]; cases placed s.1.2.2 j; exacts [sure rfl, moved (k.part ..) fun _ => rfl]
  · simp only [Joint.program, before]; cases (turns S X).pass s.1 u
    exacts [fun m => let ⟨y, w, e⟩ := mem_map_run m; e ▸ (k.seals s.2 v).1 _ _ _ y w, fun m => (PMF.mem_support_pure_iff ..).1 m ▸ v]
  · simp only [Joint.program, before]; cases (turns S X).place s.1 j
    exacts [fun m => (PMF.mem_support_pure_iff ..).1 m ▸ v, fun m => let ⟨y, w, e⟩ := mem_map_run m; e ▸ (k.seals s.2 v).2 _ _ _ y w]
  · rw [programFrom, Ride.run_bind, Ride.run_bind, each_map _ fun e => t.begin (good.life e) (life e).1 _ _, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun _ => moved (files _) fun _ => rfl)
  obtain ⟨_, -, v⟩ := mem_bind m; obtain ⟨_, -, rfl⟩ := mem_map_run v
  exact funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl
end

/-! ## With the board and commitments alone -/
variable {Mode Note Files Ω : Type} {n : ℕ} (K : Fin n → Stock)
def startFrom {Z : Who 0 → Type} (u : Ω → RA (Commitment × Files × Z .first)) (b : Z .board) (y : ∀ j, (K j).Root) (ω : Ω × ∀ j, (K j).Drawn × Salts) :
    RA (Commitment × ((Fin 2 → Commitment × (Files ⊕ List ProofFiles)) × (Fin n → Posted)) × (∀ i, Z (who i)) × List (Fin 2)) := (u ω.1).bind fun a => (each fun j => ((K j).release (y j) (ω.2 j)).asExperimentStep).bind fun p =>
  .done (default, (![(a.1, .inl a.2.1), (default, .inr [])], fun j => (p j).1), Fin.cons a.2.2 (Fin.cons b finZeroElim), [])
def firstDraw (draw : RA Ω) : RA (Ω × ∀ j, (K j).Drawn × Salts) := draw.bind fun μ => (stockDraws K).bind fun d => .done (μ, d)
def movedCourt (σ : Digest → Digest) (ψ : Files → Files) : (Fin 2 → Commitment × (Files ⊕ List ProofFiles)) × (Fin n → Posted) → (Fin 2 → Commitment × (Files ⊕ List ProofFiles)) × (Fin n → Posted) := Prod.map (Prod.map id (Sum.map ψ id) ∘ ·) (movedPost σ ∘ ·)
def onFirst {Z : Who 0 → Type} (m : Z .first → Z .first) : ∀ w, Z w → Z w | .first => m | .board | .other _ => id
def movedFirst {Z : Who 0 → Type} (m : Z .first → Z .first) (s : (∀ i, Z (who i)) × List (Fin 2)) : (∀ i, Z (who i)) × List (Fin 2) := (fun i => onFirst m _ (s.1 i), s.2)
variable (Note) in
abbrev courtFrom {O : Fin 0 → Type} (s : Service (ownFace Mode Files Report)) (o : ∀ j, Service (Ride.Linked (O j) Report)) (u : Ω → type_of% s.start) (y) (ω : Ω × ∀ j, (K j).Drawn × Salts) : type_of% (court Note K (member Note s o) y).start := startFrom (Z := fun w => (member Note s o w).State) K u () y ω
variable (Note) in
abbrev courtProgramFrom (P : Program (ownFace Mode Files Report) _ _) (o : Fin 0 → Node Report) (u : Ω → type_of% P.start) (ω : Ω × ∀ j, (K j).Drawn × Salts) : type_of% (courtProgram Note K P o).start := startFrom (Z := fun w => (memberProgram Note P o w).State) K u () (fun j => (K j).blank) ω
variable {K} (stock : ∀ j, Alone (K j)) {draw : RA Ω}
theorem mem_from {Z : Who 0 → Type} {u : Ω → RA (Commitment × Files × Z .first)} {b y ω z} (m : z ∈ ((startFrom K u b y ω).run h).support) :
    (∃ a ∈ ((u ω.1).run h).support, z.2.1.1 0 = (a.1, .inl a.2.1) ∧ z.2.2.1 0 = a.2.2) ∧ ∀ j, (z.2.1.2 j).1 = ((K j).id (y j) (ω.2 j)).evaluate h := by
  obtain ⟨a, v, m⟩ := mem_bind m; obtain ⟨p, w, rfl⟩ := mem_map_run m
  rw [each_sure, PMF.mem_support_pure_iff] at w; subst w
  exact ⟨⟨a, v, rfl, rfl⟩, fun _ => stock_id ..⟩
theorem startFrom_asks {Z : Who 0 → Type} {u : Ω → RA (Commitment × Files × Z .first)} {a abort once} {room : Fin n → ℕ} (few : ∀ μ, (u μ).QueryBound a) (good : ∀ j, (K j).Good (room j) abort once) (b y ω) : (startFrom K u b y ω).QueryBound (a + n * (once.start + 2)) :=
  ManyProofsKit.qb_bind (few _) fun _ => qb_done (qb_each fun j => FewAlg.queryBound ((good j).asks _ _ _).2) _
include stock
theorem firstDraw_quiet (quiet : draw.QueryBound 0) : (firstDraw K draw).QueryBound 0 := ManyProofsKit.qb_bind quiet fun _ => qb_done (stockDraws_quiet stock) _
theorem start_from {Z : Who 0 → Type} {u : Ω → RA (Commitment × Files × Z .first)} {b} {a : ∀ w, RA (Commitment × (Files ⊕ List ProofFiles) × Z w)} (e : a .first = (draw.bind u).bind fun y => .done (y.1, .inl y.2.1, y.2.2)) (e' : a .board = .done (default, .inr [], b)) (y) :
    (((each fun i => a (who i)).bind fun a => .done (default, fun i => ((a i).1, (a i).2.1), fun i => (a i).2.2, [])).bind fun a => (posts K y).bind fun x => .done (a.1, (a.2.1, x), a.2.2)).run h = ((firstDraw K draw).bind (startFrom K u b y)).run h := by
  have made : (posts K y).run h = ((stockDraws K).run h).map fun d j => (((K j).release (y j) (d j)).evaluate h).1 :=
    each_map (fun j d => (((K j).release (y j) d).evaluate h).1) fun j => (Ride.run_map ..).trans ((congrArg _ ((Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..)))).trans (PMF.map_comp ..))
  rw [show (each fun i => a (who i)) = (a .first).bind fun u => ((a .board).bind fun v => .done (Fin.cons v finZeroElim)).bind fun rest => .done (Fin.cons u rest) from rfl, e, e']
  simp only [firstDraw, startFrom, Ride.run_bind, RandomizedOracleAlgorithm.run, each_sure, made, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, comp_def]
  refine congrArg _ (funext fun μ => (PMF.bind_comm ..).trans (congrArg _ (funext fun d => congrArg _ (funext fun z => congrArg PMF.pure ?_))))
  congr 3 <;> funext i <;> fin_cases i <;> rfl
theorem court_from {O : Fin 0 → Type} {s : Service (ownFace Mode Files Report)} (o : ∀ j, Service (Ride.Linked (O j) Report)) {u} (e : s.start = draw.bind u) (y) : (court Note K (member Note s o) y).start.run h = ((firstDraw K draw).bind (courtFrom Note K s o u y)).run h :=
  start_from stock (a := fun w => (member Note s o w).start) (congrArg (RandomizedOracleAlgorithm.bind · _) e) rfl y
theorem courtProgram_from {P : Program (ownFace Mode Files Report) _ _} (o : Fin 0 → Node Report) {u} (e : P.start = draw.bind u) : (courtProgram Note K P o).start.run h = ((firstDraw K draw).bind (courtProgramFrom Note K P o u)).run h :=
  start_from stock (a := fun w => (memberProgram Note P o w).start) (congrArg (RandomizedOracleAlgorithm.bind · _) e) rfl _
theorem Turned.startFrom (t : Turned σ h h') {Z : Who 0 → Type} {u : Ω → RA (Commitment × Files × Z .first)} {ψ m} (k : ∀ μ, (u μ).run h' = ((u μ).run h).map (Prod.map id (Prod.map ψ m))) (b y ω) :
    (startFrom K u b y ω).run h' = ((startFrom K u b y ω).run h).map (Prod.map id (Prod.map (movedCourt σ ψ) (movedFirst m))) := by
  simp only [Joint.startFrom, Ride.run_bind, RandomizedOracleAlgorithm.run, k, each_sure, PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def, (t.stock (stock _) ..).1]
  refine congrArg _ (funext fun a => congrArg PMF.pure (Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)))) <;> funext i <;> fin_cases i <;> rfl
omit stock
theorem court_follows {O : Fin 0 → Type} {s : Service (ownFace Mode Files Report)} (o : ∀ j, Service (Ride.Linked (O j) Report)) {m} (k : Moves h h' (bare s) (movedBatch (Report := Report) σ) (movedPart σ) m) (y) :
    Follows h h' (plainly (court Note K (member Note s o) y)) (movedBatch (Report := Report) σ) (movedPart σ) (movedFirst (Z := fun w => (member Note s o w).State) m) :=
  have each : ∀ w, Moves h h' (bare (member Note s o w)) (movedBatch (Report := Report) σ) (movedPart σ) (onFirst (Z := fun w => (member Note s o w).State) m w)
    | .first => ⟨k.1, k.2, k.3, k.4⟩ | .board => .of (fun _ _ _ => sure rfl) fun _ _ _ => sure rfl | .other j => j.elim0
  have all := Moves.together (I := anyFace Files Report) fun i => each (who i)
  Moves.plain ⟨all.1, all.2, all.3, all.4⟩
theorem courtProgram_follows {P : Program (ownFace Mode Files Report) _ _} (o : Fin 0 → Node Report) {m} (k : Moves h h' P (movedBatch (Report := Report) σ) (movedPart σ) m) (told) :
    Follows h h' ((courtProgram Note K P o).layer told) (movedBatch (Report := Report) σ) (movedPart σ) (Prod.map (movedFirst (Z := fun w => (memberProgram Note P o w).State) m) id) :=
  have each : ∀ w, Moves h h' (memberProgram Note P o w) (movedBatch (Report := Report) σ) (movedPart σ) (onFirst (Z := fun w => (memberProgram Note P o w).State) m w)
    | .first => ⟨k.1, k.2, k.3, k.4⟩ | .board => ⟨fun _ => rfl, fun _ _ _ _ => sure rfl, fun _ _ _ _ => sure rfl, fun _ _ => ⟨fun _ _ _ _ _ _ u => absurd rfl u, fun _ _ _ _ _ _ u => absurd rfl u⟩⟩ | .other j => j.elim0
  have all := Moves.all (I := anyFace Files Report) fun i => each (who i)
  Moves.layer (P := courtProgram Note K P o) ⟨all.1, all.2, all.3, all.4⟩ told
theorem courtProgram_bare {P : Program (ownFace Mode Files Report) _ _} (o : Fin 0 → Node Report) {u : Ω → type_of% P.start} {ω} (k : ∀ y ∈ ((u (Prod.fst ω)).run h).support, P.laid y.2.2 = fun _ => none) :
    ∀ y ∈ ((courtProgramFrom Note K P o u ω).run h).support, (courtProgram Note K P o).laid y.2.2 = fun _ => none := fun y m => funext fun z => List.findSome?_eq_none_iff.2 fun i _ => by
  obtain ⟨⟨a, v, -, e⟩, -⟩ := mem_from m
  fin_cases i; exacts [(congrArg (P.laid · z) e).trans (congrFun (k a v) z), rfl]
end FlashProve.Compiler.Joint
