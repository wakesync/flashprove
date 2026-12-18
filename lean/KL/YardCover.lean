-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardCover.lean: the party that stands over the row of the weights' copies and plays the sites. After KL/KeysModelLinked. -/
import KL.YardMade
import KL.KeysAhead
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard
open VerifiableInference Ride Counted Star Kits Keys Function
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} {h : Hash} (x : Y.Secrets)
abbrev row : Keys V Report := lone (Y.model.store false) Y.second (modelDesk x) Y.verdictOf [] Y.trees Y.leaves
abbrev rowFace : Interface := (row x).rowFace Y.size
variable (Y) in
/-- The posts of all copies with both statements, the ground with the files of each batch, and the statement of each site's safeguard. -/
structure Cover where
  posts : ℕ → Posted
  (mine last : ℕ → Bytes)
  ground : Y.Ground fun _ => List ProofFiles
  theirs : Y.Site → Bytes
def fake (a : Y.Print) (p : Posted) : Y.Print := (a.1, { commitment := p.1, weightsFile := p.2.1, namesFile := fun _ => p.2.2 })
def strOf (n : ℕ) (s : List Bytes) : {s // Coins n s} := if c : Coins n s then ⟨s, c⟩ else ⟨_, coins n⟩
def namesFrom (n : ℕ) (M D : ℕ → Bytes) : BitString → BitString := if ∀ e ≤ n, (D e).length = 96 then namedBy false ((List.range (n + 1)).map fun e => (M e, D e)) (D 0) else id
theorem namesFrom_renames (n M D) : Renames First (namesFrom n M D) := by
  unfold namesFrom; split; swap; · exact ⟨fun _ _ => id, fun _ _ => rfl, fun _ => id⟩
  rename_i k; exact namesBy _ (k 0 (Nat.zero_le _)) (List.forall_mem_map.2 fun j m => k j (Nat.lt_succ_iff.1 (List.mem_range.1 m)))
theorem namesFrom_hits {n M D} (long : ∀ e ≤ n, (D e).length = 96 ∧ (M e).length = 96) (apart : ∀ e ≤ n, ∀ e' ≤ n, M e = M e' → e = e') {e} (le : e ≤ n) {G : Bytes} (l : G.length = 96) : Hits (namesFrom n M D) false (M e) G (D e) := fun cfg u lu => by
  have real : realIn false (cfg ++ M e ++ u ++ G) = M e := by
    simp only [realIn, cond]; rw [show (cfg ++ M e ++ u ++ G).length - 258 = cfg.length by simp [l, lu, (long e le).2], List.append_assoc, List.append_assoc, List.drop_left, List.take_left' (long e le).2]
  have look : ((List.range (n + 1)).map fun e => (M e, D e)).lookup (M e) = some (D e) := by
    rw [← List.take_append_drop e (List.range _), List.map_append, List.lookup_append, List.drop_eq_getElem_cons (by simp; omega), List.getElem_range, List.map_cons, List.lookup_cons_self, List.lookup_eq_none_iff.2, Option.none_or]
    refine List.forall_mem_map.2 fun j m => bne_iff_ne.2 fun c => ?_
    have : j < e := by have := List.mem_range.1 (List.take_range ▸ m); omega
    exact absurd (apart e le j (by omega) c) (by omega)
  have c : First (first (cfg ++ M e ++ u ++ G)) := ⟨_, rfl⟩
  rw [namesFrom, if_pos fun e le => (long e le).1, namedBy, dif_pos c, ← first_inj c.choose_spec, real, look]; exact Keys.hits ⟨(long e le).2, l, (long e le).1⟩ _ _ lu
variable (Y) in
/-- First states of the sites' batches. -/
def Ours (y : BitString) : Prop := ∃ data : Bytes, y = Keys.first data ∧ 258 ≤ data.length ∧ ∃ i m, ((Y.desk i).Q m).configuration <+: data.take (data.length - 258)
variable (Y) in
def narrowed (ι : BitString → BitString) (y : BitString) : BitString := if Y.Ours y then ι y else y
theorem narrowed_renames (n M D) : Renames Y.Ours (Y.narrowed (namesFrom n M D)) ∧ Renames First (Y.narrowed (namesFrom n M D)) := by
  have r := namesFrom_renames n M D
  have keeps y (o : Y.Ours y) : Y.Ours (namesFrom n M D y) := by
    unfold namesFrom; split; swap; · exact o
    rename_i k; obtain ⟨data, rfl, long, i, m, p⟩ := o
    have all := List.forall_mem_map (f := fun e => (M e, D e)) (P := fun q => q.2.length = 96).2 fun j m => k j (Nat.lt_succ_iff.1 (List.mem_range.1 m))
    have l := listed_long (k 0 (Nat.zero_le _)) all (realIn false data)
    rw [namedBy_first _ (k 0 (Nat.zero_le _)) all]; generalize Option.getD _ (D 0) = D' at l ⊢
    obtain ⟨c, a, u, g, rfl, w⟩ := Keys.split (not_lt.2 long)
    rw [moved_at _ _ w.1 w.2.1 w.2.2]
    refine ⟨_, rfl, by simp [w, l], i, m, ?_⟩
    rw [show (c ++ a ++ u ++ g).length - 258 = c.length by simp [w], List.append_assoc, List.append_assoc, List.take_left] at p
    rw [show (c ++ (bif false then a ++ g else g ++ a) ++ u ++ _).length - 258 = (c ++ g).length by simp [w, l], cond, ← List.append_assoc, List.append_assoc, List.append_assoc, List.take_left]
    exact p.trans (List.prefix_append ..)
  have one : Injective (Y.narrowed (namesFrom n M D)) := fun a b e => by
    unfold narrowed at e; split at e <;> split at e <;> rename_i p q
    exacts [r.one e, absurd (e ▸ keeps a p) q, absurd (e ▸ keeps b q) p, e]
  exact ⟨⟨one, fun _ o => if_neg o, fun y o => by rw [narrowed, if_pos o]; exact keeps y o⟩, one, fun _ o => if_neg fun ⟨_, e, _⟩ => o ⟨_, e⟩, fun y f => by unfold narrowed; split; exacts [r.keeps y f, f]⟩
abbrev Any : Type := Y.Print × ∀ i, Pub ((Y.guard (Y.ward i)).store false) (x.2 _)
variable {x} (any : Any x) (form : ∀ i m, List Bytes → Bytes → Data → Data → Rounds ℕ ((Y.desk i).Q m).Outcome)
/-- The batch that the row is asked for. -/
def Cover.called (σ : Y.Cover) : Y.face.Mode → (rowFace x).Mode
  | .inl ⟨i, some m⟩ => (σ.ground.site i).bind fun s => if c : (σ.ground.late (Y.ward i)).isSome ∧ (Y.budget i).Allows s.1 (some m) ∧ σ.ground.copy i < Y.size then
    some (⟨_, c.2.2⟩, ⟨0, i, ⟨0, m, .of (any.2 i) (s.2.1.2.2 0) (σ.theirs i)⟩, strOf _ s.2.1.1⟩) else none
  | _ => none
def siteOf : Y.face.Mode → Y.Site | .inl m => m.1 | .inr i => i
def theirsOf (σ : Y.Ground fun _ => List ProofFiles) (i : Y.Site) : DA Bytes := (σ.site i).elim (pure []) fun s => said ((Y.guard (Y.ward i)).whole false).indexLength (posted (s.2.1.2.2 0).2)
def Cover.serve (σ : Y.Cover) (f : (row x).face.BatchFile) (i : Y.Site) (y : (Y.keys i).Kept) (own : List ProofFiles) (m : (Y.desk i).Mode) : RA ((Y.keys i).face.BatchFile × (ℕ → (Y.keys i).face.Package) × List ProofFiles × Unit) :=
  let e := σ.ground.copy i; let g := y.2.2 0
  ((Y.keys i).mending false (fun _ => form i) (Y.at' x i) ⟨0, m⟩ y.1 any.1 g (dataIn (Y.model.whole false).indexLength (σ.posts e), g.2.data 1) (σ.mine e) (σ.theirs i) (σ.last e) f.1.batch).asExperimentStep.bind fun r =>
    let file := { f.1 with batch := r.1, safeguardCommitment := g.2.commitment, safeguardWeights := g.2.weightsFile, safeguardNames := g.2.namesFile 1 }; .done ((file, f.2), fun _ => default, own ++ [file], ())
def Cover.turn (σ : Y.Cover) (f : (row x).face.BatchFile) (move : Y.face.Mode) : RA (Y.face.BatchFile × Y.Cover) :=
  (σ.ground.turnWith x.2 (fun _ e => .done (fake any.1 (σ.posts e))) (fun _ => []) (fun _ => List.length) () (σ.serve any form f) move).bind fun z =>
    (theirsOf z.2.2.1 (siteOf move)).asExperimentStep.bind fun G => .done (z.1, { σ with ground := z.2.2.1, theirs := update σ.theirs (siteOf move) G })
def Cover.fileAt (σ : Y.Cover) (t : ℕ) : ProofFiles := (σ.ground.who[t]?.join.bind fun w => (σ.ground.site w.1).bind (·.2.2[w.2]?)).getD CodeToy.Argument.noFiles
variable (Y) in
def statements (p : Fin Y.size → Posted × (Fin 1 → Posted)) : RA ((ℕ → Bytes) × (ℕ → Bytes)) := (each fun e => (do pure (← said (Y.model.whole false).indexLength (p e).1, ← said 0 ((p e).2 0)) : DA _).asExperimentStep).bind fun s =>
  .done (fun e => if lt : e < Y.size then (s ⟨e, lt⟩).1 else [], fun e => if lt : e < Y.size then (s ⟨e, lt⟩).2 else [])
def bare (μ : Master Tail) {Own} : Y.Ground Own := ⟨μ, fun _ => none, [], fun _ => none, [], 0, fun _ => 0, []⟩
/-- **The party.** -/
def veil (μ : Master Tail) : Veil (rowFace x) Y.face where
  State := Y.Cover
  start _ p := (Y.statements p).bind fun s => .done (default, (), ⟨fun e => if lt : e < Y.size then (p ⟨e, lt⟩).1 else posted any.1.2, s.1, s.2, bare μ, fun _ => []⟩)
  laid _ _ := none
  name σ := Y.narrowed (namesFrom (Y.size - 1) σ.mine σ.last)
  call σ b := some ⟨σ.called any b.mode, if (σ.called any b.mode).isSome then b.members else []⟩
  batch σ b o := (σ.turn any form ((o.bind (·.2.1)).getD (CodeToy.Argument.noFiles, [], default)) b.mode).bind fun z =>
    .done ((b.mode, z.1, if (σ.called any b.mode).isSome then (o.map (·.2.2)).getD [] else b.corrupted.map (·, none)), z.2)
  ask _ t a := some (t, a)
  part σ t _ p := .done (p.map fun q => (σ.fileAt t, q.2), σ)
variable (x) in
/-- The copies that are made ahead, and their statements. -/
abbrev Early : Type := (Fin Y.size → (row x).Kept) × (ℕ → Bytes) × (ℕ → Bytes)
def Early.model (v : Early x) : ℕ → Y.Print := wide any.1 fun e => (v.1 e).2.1
def Early.all (v : Early x) := namesFrom (Y.size - 1) v.2.1 v.2.2
def Early.names (v : Early x) := Y.narrowed v.all
/-- They hold what fits, and their statements differ. -/
def Early.Fine (v : Early x) (h : Hash) (z : Y.model.Root) : Prop := (∀ e : Fin Y.size, ((v.1 e).1 = [] ∧ (Y.model.store false).Holds h z (v.1 e).2.1 ∧ ∃ T, ((v.1 e).2.2 0).2.trees 1 = [(Y.second, T)]) ∧
  v.2.1 e = (said (Y.model.whole false).indexLength (posted (v.1 e).2.1.2)).evaluate h ∧ v.2.2 e = (said 0 (posted ((v.1 e).2.2 0).2)).evaluate h) ∧ ∀ e < Y.size, ∀ e' < Y.size, v.2.1 e = v.2.1 e' → e = e'
/-- The ground with the true copies, this master and these lists. -/
def raise {Own : Y.Site → Type} (v : Early x) (μ : Master Tail) (σ : Y.Ground fun _ => List ProofFiles) (own : ∀ i, Own i) : Y.Ground Own :=
  ⟨μ, σ.late, σ.joined, fun i => (σ.site i).map fun s => (s.1, (s.2.1.1, v.model any (σ.copy i), s.2.1.2.2), own i), σ.who, σ.links, σ.copy, σ.upon⟩
def since (turns : List Served) : ℕ := (turns.reverse.takeWhile (· ≠ .link)).count .batch
/-- What the party holds fits the copies and the row's counts. -/
structure Base (h : Hash) (v : Early x) (σ : Y.Cover) (c : Fin Y.size → ℕ) : Prop where
  posts : σ.posts = (fun e => posted (v.model any e).2) ∧ σ.mine = v.2.1 ∧ σ.last = v.2.2
  sane : σ.ground.Sane
  site : ∀ i s, σ.ground.site i = some s → ∃ lt : σ.ground.copy i < Y.size, (σ.ground.used (σ.ground.copy i) ∧ c ⟨_, lt⟩ = since s.1) ∧ ((Y.guard (Y.ward i)).store false).Holds h (x.2 _) (s.2.1.2.2 0) ∧
    s.2.1.1 = (drawString (Y.pieces i)).evaluate h ∧ σ.theirs i = (theirsOf σ.ground i).evaluate h
  free : ∀ e : Fin Y.size, ¬σ.ground.used e → c e = 0
  apart : ∀ i ∈ σ.ground.joined, ∀ j ∈ σ.ground.joined, σ.ground.copy i = σ.ground.copy j → i = j
/-- A turn without a batch leaves the lists as they are. -/
def Grows {Own : Y.Site → Type} (σ σ' : Y.Ground fun _ => List ProofFiles) (own own' none' : ∀ i, Own i) : Prop := σ'.who = σ.who ++ [none] ∧ σ'.upon = σ.upon ++ [0] ∧
  (∀ j, (σ.site j).isSome → (σ'.site j).isSome) ∧ ∀ j s', σ'.site j = some s' → (σ.site j).elim (s'.2.2 = [] ∧ own' j = none' j) fun s => s'.2.2 = s.2.2 ∧ own' j = own j
variable {any form} {bounds sizes once moves asks} (good : Y.Good x bounds sizes once moves asks) {v : Early x} {σ : Y.Cover} {c} (k : Base any h v σ c)
include k
omit good in
theorem Base.same {g : Y.Ground fun _ => List ProofFiles} {c'} (i) (sane : g.Sane) (more : ∀ e, σ.ground.used e → g.used e) (off : ∀ j ≠ i, g.site j = σ.ground.site j ∧ g.copy j = σ.ground.copy j) (mem : ∀ j ∈ g.joined, j = i ∨ j ∈ σ.ground.joined)
    (at' : ∀ s, g.site i = some s → ∃ lt : g.copy i < Y.size, (g.used (g.copy i) ∧ c' ⟨_, lt⟩ = since s.1) ∧ ((Y.guard (Y.ward i)).store false).Holds h (x.2 _) (s.2.1.2.2 0) ∧ s.2.1.1 = (drawString (Y.pieces i)).evaluate h)
    (new : ∀ j ∈ σ.ground.joined, j ≠ i → g.copy i ≠ σ.ground.copy j) (counts : ∀ e : Fin Y.size, e.1 ≠ g.copy i ∨ ¬g.used e → c' e = c e) :
    Base any h v { σ with ground := g, theirs := update σ.theirs i ((theirsOf g i).evaluate h) } c' := by
  refine ⟨k.posts, sane, fun j s e => ?_, fun e n => (counts e (.inr n)).trans (k.free e (mt (more _) n)), fun a u b w e => ?_⟩
  · by_cases q : j = i
    · subst q; obtain ⟨lt, a, b, d⟩ := at' s e; exact ⟨lt, a, b, d, by simp only [update_self]⟩
    obtain ⟨lt, a, b, d, f⟩ := k.site j s ((off j q).1.symm.trans e)
    have m : j ∈ σ.ground.joined := (k.sane.2.1 j).1.1 (by rw [← (off j q).1, e]; rfl)
    dsimp only; simp only [(off j q).2]
    exact ⟨lt, ⟨more _ a.1, (counts _ (.inl (new j m q).symm)).trans a.2⟩, b, d, by rw [update_of_ne q, f, theirsOf, theirsOf, (off j q).1]⟩
  dsimp only at u w e
  by_cases p : a = i <;> by_cases q : b = i
  · exact p.trans q.symm
  · subst p; exact absurd (e.trans (off b q).2) (new b ((mem b w).resolve_left q) q)
  · subst q; exact absurd (e.symm.trans (off a p).2) (new a ((mem a u).resolve_left p) p)
  exact k.apart a ((mem a u).resolve_left p) b ((mem b w).resolve_left q) ((off a p).2.symm.trans (e.trans (off b q).2))
include good
theorem idle_turn {move} (no : σ.called any move = none) {T} (seals : ∀ y, T y ≠ none → Seal y) {Own : Y.Site → Type} {X β : Type} (μ f) (own none' : ∀ i, Own i) (count) (u : X) (serve) (U : Y.face.BatchFile × Y.Cover → PMF β) (G : Out Own X → PMF β)
    (next : ∀ file σ' own', Base any h v σ' c → Grows σ.ground σ'.ground own own' none' → U (file, σ') = G (file, fun _ => none, raise any v μ σ'.ground own', u)) :
    ((σ.turn any form f move).run (hashWithValues T h)).bind U = (((raise any v μ σ.ground own).turnWith x.2 (fun _ e => .done (v.model any e)) none' count u serve move).run fun y => h (v.names y)).bind G := by
  have r := (narrowed_renames (Y := Y) (Y.size - 1) v.2.1 v.2.2).2
  have both {α : Type} {a : RA α} (p : Avoids h (¬First ·) a) (q : Avoids h (¬Seal ·) a) : a.run (hashWithValues T h) = a.run h ∧ a.run (fun y => h (v.names y)) = a.run h :=
    ⟨q.values fun y n => by_contra fun e => n (seals y e), Avoids.named r p⟩
  have told g i : (theirsOf (Y := Y) g i).asExperimentStep.run (hashWithValues T h) = PMF.pure ((theirsOf g i).evaluate h) := by
    refine ((Avoids.step (ok := (¬Seal ·)) ?_).values fun y n => by_contra fun e => n (seals y e)).trans (run_step ..)
    unfold theirsOf; cases g.site i; exacts [only_pure _, Keys.unsealed.statement _ _ _ _]
  have made i link ν := both ((good.guard (Y.ward i)).avoids link (x.2 _) ν).1 ((good.guard (Y.ward i)).avoids link (x.2 _) ν).2
  have string i := both (Avoids.step (Keys.lets.1.string (Y.pieces i))) (Avoids.step (Keys.unsealed.string (Y.pieces i)))
  have old j (m : j ∈ σ.ground.joined) : σ.ground.used (σ.ground.copy j) := let ⟨s, e⟩ := Option.isSome_iff_exists.1 ((k.sane.2.1 j).1.2 m); let ⟨_, a, _⟩ := k.site j s e; a.1
  have stay i (g : Y.Ground fun _ => List ProofFiles) (a : g.joined = σ.ground.joined ∧ g.links = σ.ground.links ∧ g.copy = σ.ground.copy) (sane : g.Sane) (off : ∀ j ≠ i, g.site j = σ.ground.site j)
      (at' : ∀ s, g.site i = some s → ∃ s₀, σ.ground.site i = some s₀ ∧ since s.1 = since s₀.1 ∧ s.2.1 = s₀.2.1) : Base any h v { σ with ground := g, theirs := update σ.theirs i ((theirsOf g i).evaluate h) } c := by
    have used : g.used = σ.ground.used := by unfold Ground.used; rw [a.1, a.2.1]
    by_cases m : i ∈ σ.ground.joined
    · refine k.same i sane (fun _ => used ▸ id) (fun j n => ⟨off j n, by rw [a.2.2]⟩) (fun j w => .inr (a.1 ▸ w)) (fun s e => ?_) (fun j w n e => n (k.apart j w i m (a.2.2 ▸ e).symm)) fun _ _ => rfl
      obtain ⟨s₀, e₀, p, q⟩ := at' s e; obtain ⟨lt, b, d, f, -⟩ := k.site i s₀ e₀
      simp only [a.2.2, used, p, q]; exact ⟨lt, b, d, f⟩
    refine ⟨k.posts, sane, fun j s e => ?_, fun e n => k.free e (used ▸ n), by rw [show _ = _ from a.1, show Soil.copy _ = _ from a.2.2]; exact k.apart⟩
    have n : j ≠ i := by rintro rfl; exact m (a.1 ▸ (sane.2.1 j).1.1 (by rw [show g.site j = _ from e]; rfl))
    obtain ⟨lt, b, d, f, w⟩ := k.site j s ((off j n).symm.trans e)
    dsimp only; simp only [a.2.2, used]; exact ⟨lt, b, d, f, by rw [update_of_ne n, w, theirsOf, theirsOf, off j n]⟩
  have pass i file : U (file, { σ with ground := σ.ground.passing, theirs := update σ.theirs i ((theirsOf σ.ground.passing i).evaluate h) }) = G (file, fun _ => none, (raise any v μ σ.ground own).passing, u) :=
    next _ _ own (stay i _ ⟨rfl, rfl, rfl⟩ (k.sane.same rfl rfl fun _ => rfl) (fun _ _ => rfl) fun s e => ⟨s, e, rfl, rfl⟩) ⟨rfl, rfl, fun _ => id, fun j s e => by rw [show σ.ground.site j = _ from e]; exact ⟨rfl, rfl⟩⟩
  have up i s j (w : (σ.ground.site j).isSome) : (update σ.ground.site i (some s) j).isSome := by by_cases q : j = i; exacts [by subst q; simp, by rwa [update_of_ne q]]
  have moved i (s : List Served × (Y.keys i).Kept × List ProofFiles) e (o : Own i) : update (raise any v μ σ.ground own).site i (some (s.1, (s.2.1.1, v.model any e, s.2.1.2.2), o)) =
      fun j => (update σ.ground.site i (some s) j).map fun s => (s.1, (s.2.1.1, v.model any (update σ.ground.copy i e j), s.2.1.2.2), update own i o j) := funext fun j => by
    by_cases q : j = i; exacts [by subst q; simp, by simp [q, raise]]
  obtain ⟨i, move⟩ | i := move
  · simp only [Cover.turn, Ground.turnWith, siteOf]
    rcases e : σ.ground.site i with _ | ⟨turns, y, files⟩
    · simp only [raise, e, Option.map, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, told]; exact pass ..
    rcases l : σ.ground.late (Y.ward i) with _ | ν
    · simp only [raise, e, l, Option.map, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, told]; exact pass ..
    rw [show (raise any v μ σ.ground own).site i = some (turns, (y.1, v.model any (σ.ground.copy i), y.2.2), own i) by simp only [raise, e, Option.map], show (raise any v μ σ.ground own).late (Y.ward i) = some ν from l]
    dsimp only
    by_cases a : (Y.budget i).Allows turns move; swap
    · simp only [if_neg a, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, told]
      refine (next _ _ own (stay i (σ.ground.refusing i turns y files) ⟨rfl, rfl, rfl⟩ (k.sane.same rfl rfl (k.sane.kept e (by decide) _ _)) (fun j n => update_of_ne n ..) fun s w => ?_) ⟨rfl, rfl, up _ _, fun j s w => ?_⟩).trans (congrArg (fun g => G (_, _, g, u)) ?_)
      · simp only [Ground.linking, Ground.joining, Ground.refusing, update_self, Option.some.injEq] at w; subst w; exact ⟨_, e, by simp [since], rfl⟩
      · by_cases q : j = i
        · subst q; simp only [Ground.linking, Ground.joining, Ground.refusing, update_self, Option.some.injEq] at w; subst w; rw [e]; exact ⟨rfl, rfl⟩
        · simp only [Ground.linking, Ground.joining, Ground.refusing, update_of_ne q] at w; rw [w]; exact ⟨rfl, rfl⟩
      · have := moved i (turns ++ [.refused], y, files) (σ.ground.copy i) (own i); rw [update_eq_self, update_eq_self] at this
        simp only [Ground.refusing]; rw [this]; rfl
    obtain _ | m := move; swap
    · obtain ⟨lt, -⟩ := k.site i _ e
      simp only [Cover.called, e, Option.bind, l] at no; rw [dif_pos ⟨rfl, a, lt⟩] at no; cases no
    simp only [if_pos a, besides, Ride.run_bind, RandomizedOracleAlgorithm.run, RandomizedOracleAlgorithm.bind, PMF.pure_bind, PMF.bind_bind, told, made, string, run_step]
    refine bind_on fun b m => ?_
    have sane y' := k.sane.links e a y'
    have room := good.room none
    refine (next _ _ own (k.same i (sane _).1 (fun _ w => by simp only [Ground.used, Ground.linking] at w ⊢; omega) (fun j n => ⟨update_of_ne n .., update_of_ne n ..⟩) (fun _ => .inr) (fun s w => ?_) (fun j w _ q => ?_) fun _ _ => rfl) ⟨rfl, rfl, up _ _, fun j s w => ?_⟩).trans (congrArg₂ (fun a g => G (.inl (some (.inr a)), _, g, u)) ?_ ?_)
    · simp only [Ground.linking, Ground.joining, Ground.refusing, update_self, Option.some.injEq] at w; subst w
      have := (sane y).2; have := k.sane.1.2.1
      simp only [Ground.linking, update_self, Ground.used]
      exact ⟨by show _ < _ - 1 + 1 + _; omega, ⟨by omega, (k.free _ (by simp only [Ground.used]; omega)).trans (by simp [since])⟩, (good.guard _).holds m, trivial⟩
    · have := old j w; have := k.sane.1.2.1; simp only [Ground.linking, update_self, Ground.used] at *; omega
    · by_cases q : j = i
      · subst q; simp only [Ground.linking, Ground.joining, Ground.refusing, update_self, Option.some.injEq] at w; subst w; rw [e]; exact ⟨rfl, rfl⟩
      · simp only [Ground.linking, Ground.joining, Ground.refusing, update_of_ne q] at w; rw [w]; exact ⟨rfl, rfl⟩
    · simp only [Yard.files, Life.Kept.files, fake, k.posts.1, posted]; rfl
    · have := moved i (turns ++ [.link], ((drawString (Y.pieces i)).evaluate h, fake any.1 (σ.posts (Y.firsts none + σ.ground.links)), fun _ => b), files) (Y.firsts none + σ.ground.links) (own i); rw [update_eq_self] at this
      exact congrArg (Soil.mk _ _ _ · _ _ _ _) this.symm
  simp only [Cover.turn, Ground.turnWith, siteOf]
  by_cases fits : Y.Fits (σ.ground.joined ++ [i]); swap
  · erw [if_neg fits, if_neg fits]; simp only [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, told]; exact pass ..
  erw [if_pos fits, if_pos fits]
  have first : ((σ.ground.late (Y.ward i)).elim (master Tail ((Y.guard (Y.ward i)).part false).anchor.2.leaves) .done).QueryBound 0 := by cases σ.ground.late (Y.ward i); exacts [master_still _, trivial]
  simp only [besides, Ride.run_bind, RandomizedOracleAlgorithm.run, RandomizedOracleAlgorithm.bind, PMF.pure_bind, PMF.bind_bind, told, made, string, run_step]
  erw [run_quiet _ h _ first, run_quiet (fun y => h (v.names y)) h _ first]
  refine congrArg _ (funext fun ν => bind_on fun b m => ?_)
  have sane y' := k.sane.joins fits ν y' []
  have room := good.room none
  let y : (Y.keys i).Kept := ((drawString (Y.pieces i)).evaluate h, fake any.1 (σ.posts σ.ground.joined.length), fun _ => b)
  refine (next _ _ (update own i (none' i)) (k.same i (sane _).1 (fun _ w => by simp only [Ground.used, Ground.joining, List.length_append] at w ⊢; omega) (fun j n => ⟨update_of_ne n .., update_of_ne n ..⟩) (fun j w => (List.mem_append.1 w).symm.imp_left List.mem_singleton.1)
    (fun s w => ?_) (fun j w _ q => ?_) fun _ _ => rfl) ⟨rfl, rfl, up _ _, fun j s w => ?_⟩).trans (congrArg₂ (fun a g => G (.inr (some a), _, g, u)) ?_ ?_)
  · simp only [Ground.linking, Ground.joining, Ground.refusing, update_self, Option.some.injEq] at w; subst w
    have := (sane y).2.1
    simp only [Ground.joining, update_self, Ground.used, List.length_append, List.length_singleton]
    exact ⟨by show _ < _ - 1 + 1 + _; omega, ⟨by omega, k.free _ (by simp only [Ground.used]; omega)⟩, (good.guard _).holds m, trivial⟩
  · have := old j w; have := (sane y).2.1; simp only [Ground.joining, update_self, Ground.used] at *; omega
  · by_cases q : j = i
    · subst q; simp only [Ground.linking, Ground.joining, Ground.refusing, update_self, Option.some.injEq] at w; subst w
      rw [Option.not_isSome_iff_eq_none.1 (mt (k.sane.2.1 j).1.1 (sane y).2.2)]; exact ⟨rfl, update_self ..⟩
    · simp only [Ground.linking, Ground.joining, Ground.refusing, update_of_ne q] at w; rw [w]; exact ⟨rfl, update_of_ne q ..⟩
  · simp only [Yard.files, Life.Kept.files, fake, k.posts.1, posted]; rfl
  · exact congrArg (Soil.mk _ _ _ · _ _ _ _) (moved i ([], y, []) σ.ground.joined.length (none' i)).symm
omit good in
theorem Base.served {i turns y files} (e : σ.ground.site i = some (turns, y, files)) (lt : σ.ground.copy i < Y.size) (files' number) : let g := σ.ground.serving i turns y files' number
    Base any h v { σ with ground := g, theirs := update σ.theirs i ((theirsOf g i).evaluate h) } (update c ⟨_, lt⟩ (c ⟨_, lt⟩ + 1)) := by
  obtain ⟨_, a, b, d, -⟩ := k.site i _ e
  refine k.same i (k.sane.same rfl rfl (k.sane.kept e (by decide) _ _)) (fun _ => id) (fun j n => ⟨update_of_ne n .., rfl⟩) (fun _ => .inr) (fun s w => ?_)
    (fun j w n q => n (k.apart j w i ((k.sane.2.1 i).1.1 (by rw [e]; rfl)) q.symm)) fun u w => update_of_ne (by rintro rfl; exact w.elim (· rfl) (· a.1)) ..
  simp only [Ground.serving, update_self, Option.some.injEq] at w; subst w
  exact ⟨lt, ⟨a.1, (update_self ..).trans (by rw [a.2]; simp [since])⟩, b, d⟩
omit good in
theorem Base.firm {z} (fine : v.Fine h z) {i turns y files} (e : σ.ground.site i = some (turns, y, files)) (lt : σ.ground.copy i < Y.size) : let n := σ.ground.copy i
    (Y.keys i).Firm (Y.at' x i) h z v.all ⟨y.1, y.2.2, fun _ => σ.theirs i, σ.mine n, σ.last n, dataIn (Y.model.whole false).indexLength (σ.posts n), files⟩ (y.1, (v.1 ⟨n, lt⟩).2) ∧ v.model any n = (v.1 ⟨n, lt⟩).2.1 ∧ (strOf (Y.pieces i).length y.1).1 = y.1 := by
  obtain ⟨_, -, b, d, t⟩ := k.site i _ e; obtain ⟨a, M, D⟩ := fine.1 ⟨_, lt⟩
  have w : v.model any (σ.ground.copy i) = (v.1 ⟨_, lt⟩).2.1 := dif_pos lt
  simp only [theirsOf, e, Option.elim] at t
  refine ⟨⟨rfl, a.2.1, fun j => ?_, (congrFun k.posts.2.1 _).trans M, ?_, (congrFun k.posts.2.2 _).trans D, a.2.2⟩, w, by rw [strOf, dif_pos (show Coins _ y.1 from (show y.1 = _ from d) ▸ by simp [Coins, drawString])]⟩
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    refine ⟨b, t, ?_⟩
    dsimp only; rw [k.posts.2.1, k.posts.2.2]
    exact namesFrom_hits (fun u le => let p := fine.1 ⟨u, by omega⟩; ⟨p.2.2 ▸ length_said .., p.2.1 ▸ length_said ..⟩) (fun u le u' le' => fine.2 u (by omega) u' (by omega)) (by omega) (t ▸ length_said ..)
  · dsimp only; rw [k.posts.1]; dsimp only; rw [w]; exact a.2.1.2.1
omit k good
/-- The lists of the sites are the row's list with the party's files. -/
structure Items {α : Type} {Item : Y.Site → Type} (ψ : ℕ → ∀ i, ProofFiles → α → Item i → Prop) (g : Y.Ground fun _ => List ProofFiles) (own : ∀ i, List (Item i)) (log : List (Option α)) : Prop where
  long : log.length = g.who.length ∧ g.upon.length = g.who.length ∧ ∀ i s, g.site i = some s → s.2.2.length = (own i).length
  idle : ∀ t : ℕ, g.who[t]?.join = none → log[t]?.join = none
  held : ∀ (t : ℕ) i n, g.who[t]?.join = some (i, n) → ∃ s f a b, g.site i = some s ∧ s.2.2[n]? = some f ∧ log[t]?.join = some a ∧ (own i)[n]? = some b ∧ ψ (g.upon.getD t 0) i f a b
  one : ∀ (t t' : ℕ) w, g.who[t]?.join = some w → g.who[t']?.join = some w → t = t'
theorem join_more {α : Type} (l : List (Option α)) (a) (t : ℕ) : (l ++ [a])[t]?.join = if t = l.length then a else l[t]?.join := by
  rcases lt_trichotomy t l.length with c | rfl | c
  exacts [by rw [if_neg c.ne, List.getElem?_append_left c], by simp, by rw [if_neg c.ne', List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none c.le]]
theorem join_lt {α : Type} {l : List (Option α)} {t : ℕ} {a} (e : l[t]?.join = some a) : t < l.length := by_contra fun c => by rw [List.getElem?_eq_none (by omega)] at e; cases e
namespace Items
variable {α : Type} {Item : Y.Site → Type} {ψ : ℕ → ∀ i, ProofFiles → α → Item i → Prop} {g g' : Y.Ground fun _ => List ProofFiles} {own own' : ∀ i, List (Item i)} {log} (it : Items ψ g own log)
include it
theorem grown (m : Grows g g' own own' fun _ => []) : Items ψ g' own' (log ++ [none]) := by
  have who (t : ℕ) : g'.who[t]?.join = g.who[t]?.join := by rw [m.1, join_more]; split; exacts [by subst t; simp, rfl]
  have logs (t : ℕ) : (log ++ [none])[t]?.join = log[t]?.join := by rw [join_more]; split; exacts [by subst t; simp, rfl]
  refine ⟨⟨by simp [m.1, it.long.1], by simp [m.1, m.2.1, it.long.2.1], fun i s e => ?_⟩, fun t => who t ▸ logs t ▸ it.idle t, fun t i n e => ?_, fun t t' w => who t ▸ who t' ▸ it.one t t' w⟩
  · have := m.2.2.2 i s e; cases u : g.site i <;> rw [u] at this; exacts [by rw [this.1, this.2]; rfl, by rw [this.1, this.2]; exact it.long.2.2 i _ u]
  obtain ⟨s, f, a, b, p, q, r, u, w⟩ := it.held t i n (who t ▸ e)
  obtain ⟨s', e'⟩ := Option.isSome_iff_exists.1 (m.2.2.1 i (by rw [p]; rfl))
  have := m.2.2.2 i s' e'; rw [p] at this
  refine ⟨s', f, a, b, e', this.1 ▸ q, logs t ▸ r, this.2 ▸ u, ?_⟩
  rwa [m.2.1, List.getD_append _ _ _ _ (it.long.2.1 ▸ join_lt (who t ▸ e))]
theorem served {i turns y files} (e : g.site i = some (turns, y, files)) {f a b} (new : ψ (g.copy i) i f a b) : Items ψ (g.serving i turns y (files ++ [f]) files.length) (update own i (own i ++ [b])) (log ++ [some a]) := by
  have len := it.long.2.2 i _ e; dsimp only at len
  have less {t n : ℕ} (u : g.who[t]?.join = some (i, n)) : n < files.length := by
    obtain ⟨s, _, _, _, p, q, -⟩ := it.held t i n u; cases e.symm.trans p; exact (List.getElem?_eq_some_iff.1 q).1
  refine ⟨⟨by simp [Ground.serving, it.long.1], by simp [Ground.serving, it.long.2.1], fun j s w => ?_⟩, fun t => ?_, fun t j n => ?_, fun t t' w => ?_⟩
  · by_cases q : j = i
    · subst q; simp only [Ground.serving, update_self, Option.some.injEq] at w ⊢; subst w; simp [len]
    · simp only [Ground.serving, update_of_ne q] at w ⊢; exact it.long.2.2 j s w
  · simp only [Ground.serving, join_more, it.long.1]; split; exacts [nofun, it.idle t]
  · simp only [Ground.serving, join_more, it.long.1]; split
    · rintro ⟨⟩; subst t
      exact ⟨_, f, a, b, update_self .., by simp, rfl, by simp [len], by rwa [← it.long.2.1, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]⟩
    intro u
    obtain ⟨s, f', a', b', p, q, r, w, z⟩ := it.held t j n u
    rw [List.getD_append _ _ _ _ (it.long.2.1 ▸ join_lt u)]
    by_cases c : j = i; swap; · exact ⟨s, f', a', b', (update_of_ne c ..).trans p, q, r, by rwa [update_of_ne c], z⟩
    subst c; cases e.symm.trans p
    exact ⟨_, f', a', b', update_self .., (List.getElem?_append_left (less u)).trans q, r, by rw [update_self, List.getElem?_append_left (len ▸ less u)]; exact w, z⟩
  simp only [Ground.serving, join_more]; split <;> split
  exacts [fun _ _ => by omega, by rintro ⟨⟩ u; exact absurd (less u) (lt_irrefl _), by rintro u ⟨⟩; exact absurd (less u) (lt_irrefl _), it.one t t' w]
theorem set {t : ℕ} {i n} (e : g.who[t]?.join = some (i, n)) {a b} (new : ∀ s f, g.site i = some s → s.2.2[n]? = some f → ψ (g.upon.getD t 0) i f a b) : Items ψ g (update own i ((own i).set n b)) (log.set t (some a)) := by
  obtain ⟨s, f, _, b₀, p, q, -, w, -⟩ := it.held t i n e
  have lt := join_lt e
  refine ⟨⟨by simp [it.long.1], it.long.2.1, fun j s' z => ?_⟩, fun u c => ?_, fun u j m c => ?_, it.one⟩
  · by_cases q : j = i; exacts [by subst q; simpa using it.long.2.2 j s' z, by simpa [q] using it.long.2.2 j s' z]
  · rw [List.getElem?_set_ne (by rintro rfl; cases e.symm.trans c)]; exact it.idle u c
  by_cases same : u = t
  · subst same; cases e.symm.trans c
    exact ⟨s, f, a, b, p, q, by rw [List.getElem?_set_self (it.long.1 ▸ lt)]; rfl, by rw [update_self, List.getElem?_set_self (List.getElem?_eq_some_iff.1 w).1], new s f p q⟩
  obtain ⟨s', f', a', b', p', q', r', w', z'⟩ := it.held u j m c
  refine ⟨s', f', a', b', p', q', by rwa [List.getElem?_set_ne (Ne.symm same)], ?_, z'⟩
  by_cases d : j = i; swap; · rwa [update_of_ne d]
  subst d; rwa [update_self, List.getElem?_set_ne (by rintro rfl; exact same (it.one _ _ _ c e))]
end Items
end FlashProve.Compiler.Yard
