-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.LinkedLazy
import Proofs.Family.Seated

/-! Linked provers of closed descriptions are those of an installation. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal Proofs.Conditions
namespace Proofs
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Core.At Proofs.Extra Proofs.Extra.Deploy Proofs.Extra.Equal KL.Klp.Rooms

namespace Linked
variable {n : ℕ} (s : Fin (n + 1) → Seated) (number : Fin (n + 1) → ForBoth ℕ)
abbrev named (i : Fin (n + 1)) (g : Bool) : ℕ := bif g then (number i).safeguard else (number i).weights
abbrev names : Finset (Bool × ℕ) := Finset.univ.image fun x : _ × Bool => (x.2, named number x.1 x.2)
def place (i : Fin (n + 1)) (g : Bool) : Fin (names number).card := (names number).equivFin ⟨(g, named number i g), Finset.mem_image_of_mem _ (Finset.mem_univ (i, g))⟩
theorem place_eq {i g j g'} : place number i g = place number j g' ↔ g = g' ∧ named number i g = named number j g' := by simp [place]
theorem place_onto (k) : ∃ i g, place number i g = k := by
  obtain ⟨⟨_, m⟩, rfl⟩ := (names number).equivFin.surjective k
  obtain ⟨⟨i, g⟩, -, rfl⟩ := Finset.mem_image.1 m; exact ⟨i, g, rfl⟩

/-- What isn't public. -/
structure Fill where
  tables : ∀ i, Tables (s i).c.V
  alone : ∀ i, List Token × List Token → (s i).c.V.iop.BatchLayout
  scores : Fin (n + 1) → ClientRequest → List ℕ
  σ : Arrays Scalar
  σ' : Fin (n + 1) → List Bytes → Arrays Scalar
  Fits : ∀ i, (s i).iop.Provability
variable {s}
def Fill.provers (f : Fill s) : LinkedProvers (s · |>.iop) (s · |>.comparison) where
  provers i := ((f.tables i).provers (s i).X (f.alone i) (f.scores i)).labelled (ownLabels (s i).c.V)
  Shared := Fin (names number).card → RandomTape × Salts
  draw := inOrder fun _ => drawShared (Finset.univ.sup fun x : (_ ⊕ Fin 0) × Bool => (Sum.elim (s · |>.program) Fin.elim0 x.1 x.2).cells)
  use shared i := withShared (s i).program (s i).c.V.format (shared ∘ place number i)
  Tape := RandomTape
  committer x := let E := (s 0).tie; do
    let offline := oneTimeProgramOf E.sameWeights.joint E.joint true false ((s 0).c.V.IsWeights, ⊤)
    let ρ ← RandomTape.sample offline.lines offline.cells
    let M := arrayOf x.1
    let own := E.sameWeights.format.committer false offline (fun _ => M) (fun _ => Function.update f.σ 5 M) ρ
    pure ({ own with }, ρ)
  onlineProver e memory x ρ := let E := (s e).tie; do
    let online := batchProgramOf E.sameWeights.joint E.joint
    let τ ← RandomTape.sample online.lines online.cells
    pure (E.onlineProver memory.1.1 (arrayOf x.1) (f.σ' e) (memory.2.1.1 false) ρ τ)
  batchLayout _ := ()
  Provable i x p l := (s i).marks p.1 → f.Fits i x p l
abbrev Fill.able (f : Fill s) := (f.provers fun _ => ⟨0, 0⟩).Provable
def Fill.Holds (f : Fill s) (x : (∀ i, (s i).iop.Secrets) × (s 0).comparison.Safeguard) : Prop := (∀ i, (f.tables i).AreWitnesses (s i).X (x.1 i) fun p texts =>
    (s i).c.V.iop.Admitted p (withoutScores texts) ∧ ((s i).marks p.1 → ∃ l, f.able i (x.1 i) p l ∧ texts = l.map fun r => (r.score :: r.prompt, r.output))) ∧
  (∀ i j g, named number i g = named number j g → (f.tables i).matrix (x.1 i) g = (f.tables j).matrix (x.1 j) g) ∧ ∀ i, (s i).t.E.Matches (x.1 i).1 (arrayOf x.2.1)
variable (s) in
/-- **The provers.** -/
def provers (secrets : Set ((∀ i, (s i).iop.Secrets) × (s 0).comparison.Safeguard)) : Set (LinkedProvers (s · |>.iop) (s · |>.comparison)) :=
  {H | ∃ f : Fill s, H = f.provers number ∧ secrets.Nonempty ∧ ∀ x ∈ secrets, f.Holds number x}

variable (s) (chosen : Fin (n + 1) → ChosenProofBound) in
structure Facts : Prop where
  few : n < 16
  ready : ∀ i, (s i).Ready
  told : ∀ (f : Fill s) i x p l, (s i).marks p.1 → f.able i x p l → f.Fits i x p l
  bounds : ∀ i, let b := (s i).c.bound; b.batches ≤ 2 ^ 15 ∧ (chosen i).batches + 3 ≤ b.batches ∧ ∑ j, ((chosen j).links + 1) ≤ b.links + 1
  linked : ∀ i j, (s i).Linkable (s j)
  shared : ∀ i j g, named number i g = named number j g → (s i).Sharing (s j) g

variable {number chosen} (k : Facts s number chosen) (f : Fill s)
theorem Facts.renews (k : Facts s number chosen) (i) : AllowsLinks (s i).T ((s i).X 0) (chosen i).links (chosen i).batches := by
  have b := k.bounds i
  have := Finset.single_le_sum (f := fun j => (chosen j).links + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (k.ready i).renews (by dsimp only at *; omega) (by dsimp only at *; omega)
abbrev site (i : Fin (n + 1)) : CoService := ⟨(s i).c.V, Long.plansOf (k.ready i).planned (f.able i), chosen i, k.renews i, f.alone i⟩
theorem alike (i g j g') (e : place number i g = place number j g') : g = g' ∧ (site k f i).form g = (site k f j).form g := by
  obtain ⟨rfl, e⟩ := (place_eq _).1 e; exact ⟨rfl, (k.shared i j g e).form⟩
abbrev co : CoServices := ⟨n + 1, site k f, 0, fun _ => f.tables, _, place number, place_onto number, alike k f⟩
variable (s) in
abbrev ties : Ties (s · |>.c.V) (s · |>.X 0) := ⟨1, n + 1, fun _ => 0, id, (s · |>.tie), fun e => (ownLabels (s e).c.V, ownThree (s e).t.contents), fun _ => 0, fun _ => Subsingleton.elim ..⟩
abbrev install : Installation (names number).card := ⟨co k f, (ownLabels <| s · |>.c.V), ties s, 0, Fin.elim0, .refl _, Fin.elim0, Fin.elim0⟩

theorem consistent : (install k f).Consistent := by
  refine ⟨fun e e' _ => have r := (k.linked e e').root; ⟨r.1, r.2.1, congrArg (·.frame) r.1, congrArg (·.bound) r.1⟩, fun _ => rfl, fun c => let ⟨i, g, e⟩ := place_onto number c; ⟨.inl i, g, e⟩, ?_⟩
  rintro (i | i) g (j | j) g' e <;> try exact Fin.elim0 ‹_›
  obtain ⟨rfl, u⟩ := alike k f i g j g' e
  refine Prod.ext rfl (Prod.ext u ?_)
  cases g <;> exact congrArg (·.1.2.2.2) u

theorem fit : (install k f).Fit .univ := by
  let V := install k f
  have sum (u : V.Server → ℕ) : ∑ i : (Finset.univ : Finset V.Server), u i = ∑ i, u (.inl i) := by rw [Finset.sum_coe_sort _ u, Fintype.sum_sum_type]; exact Nat.add_zero _
  have few := k.few
  refine ⟨by simpa using few, ⟨(sum fun i => (V.server i).bound.links + 1).trans_le ((k.bounds 0).2.2.trans (Nat.succ_le_of_lt ((min_le_right ..).trans_lt (by norm_num)))), ?_⟩,
    ⟨by show n + 1 ≤ 32; omega, fun e d m => ?_, fun j => ?_⟩, fun i => ⟨_, le_rfl, 3, by omega, Nat.mul_le_mul_left _ ((k.bounds i).2.1.trans_eq (Counts.serves_eq ..).symm), ?_, fun _ _ => by omega⟩⟩
  · rintro ⟨i | i, -⟩; swap; · exact i.elim0
    refine ⟨le_of_add_le_left ((k.bounds i).2.1.trans (k.bounds i).1), fun g => ⟨by have := (k.shared i i g rfl).room.1; cases g <;> exact @of_decide_eq_true _ (_) this, ?_⟩⟩
    obtain ⟨j, m, most⟩ := Finset.exists_max_image {j | named number j g = named number i g} (fun j => max ((s j).side g).once ((s j).side g).link) ⟨i, by simp⟩
    refine le_trans (Nat.add_le_add_right ?_ 2) (k.shared i j g (Finset.mem_filter.1 m).2.symm).room.2
    rw [Finset.sum_filter]
    refine (sum fun j => if (V.server j).commitmentOf g = (V.server (.inl i)).commitmentOf g then symbolsOpened (listedOneTimeProgram (V.server j).schedules (V.server j).proverDescription g false).moves.1 1 +
      (V.server j).bound.links * symbolsOpened (listedOneTimeProgram (V.server j).schedules (V.server j).proverDescription g true).moves.1 1 else 0).trans_le (le_trans ?_ (Nat.mul_le_mul_left _ (k.bounds i).2.2))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    split; swap; · exact Nat.zero_le _
    obtain ⟨x, y⟩ := max_le_iff.1 (most l (Finset.mem_filter.2 ⟨Finset.mem_univ _, ((place_eq _).1 ‹_›).2⟩))
    refine (Sites.opens_eq (site k f l) g).trans_le ((Nat.add_le_add x (Nat.mul_le_mul_left _ y)).trans_eq ?_)
    rw [Nat.mul_succ, Nat.mul_comm, Nat.add_comm]
  · obtain ⟨⟨i | i, _⟩, m⟩ := Set.mem_iUnion.1 m; swap; · exact i.elim0
    obtain ⟨c, -, rfl⟩ := m
    exact (k.linked e i).apart _
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 16 by omega)
    rw [Finset.mul_sum]
    exact (Finset.sum_le_card_nsmul _ _ _ fun e _ => (k.linked e 0).places.2).trans (Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simpa using few)))
  · exact (Finset.sum_eq_single_of_mem i (by simp) fun _ m ne => absurd (Finset.mem_filter.1 m).2 ne).trans_le (k.linked i i).places.1

abbrev more : More (install k f).publicPart ⟨0, rfl⟩ := ⟨fun | .inl i => .of (Core.interp (s i).c.files (s i).c.V (ownLabels (s i).c.V)), Sum.elim (s · |>.c.onTensors.IsValid) Fin.elim0, Sum.elim (s · |>.marks) Fin.elim0⟩
abbrev held {x} (h : f.Holds number x) : (install k f).Secrets := ⟨⟨x.1, f.scores, fun _ i j g e => h.2.1 i j g ((place_eq _).1 e).2, fun _ => h.1⟩, ⟨fun _ => x.2.1, h.2.2, fun _ => f.σ, f.σ'⟩, (·.elim0),
  fun | _, .inl i, .inl j, g, e => h.2.1 i j g ((place_eq _).1 e).2, fun _ => (·.elim0)⟩
theorem down_eq {x} (h : f.Holds number x) : f.provers number = down (number := place number) (A := (partsOf (more k f)).component) (proversOf (more k f) (held k f h) 0) f.able :=
  congrArg (fun c => { f.provers number with draw := inOrder fun _ => drawShared c }) (congrArg _ (funext fun | (.inl _, _) => rfl))
theorem lifted_eq {x} (h : f.Holds number x) : lifted (place number) (A := (partsOf (more k f)).component) x = secretsOf (more k f) (held k f h) () :=
  congrArg (KeyedSystem.Secrets.mk · _) (funext fun | .inl _ => rfl)
theorem fitted (y) : Fitted (more k f) y (·.elim0) () (able (number := place number) (A := (partsOf (more k f)).component) (proversOf (more k f) y 0) f.able) := by
  refine ⟨?_, fun i p l a b => ⟨by rw [withoutScores, List.map_map]; exact a, fun k => ⟨l, b k, rfl⟩⟩, fun _ => rfl, fun e h C M π o u => ?_, rfl⟩
  · rintro (i | j) p u v w; swap; · exact j.elim0
    have meant := (Closed.tells (s i).c).1
    have k := (meant.valid p _ _ u).1 ⟨v, w⟩
    exact ⟨k.1, k.2.1, k.2.2, meant.small _ (meant.listed u ((meant.lists p u).1 k.1))⟩
  · exact (Equal.checkAll_iff (P := (s e).comparison) (p := ()) (fun _ => trivial) (byKernel% (s e).t.slots) (byKernel% (Equal.bits_zero (Φ := (s e).t.E.parameters) (s e).t.bits ()))).2 ⟨rfl, u⟩

include k in
theorem exist_with (F i w) (hush : ∀ j x p l, F j x p l → (s j).marks p.1 → SiteChecks.Hush (s j).c.V (arrayOf w.1) ∨
    Existence.Open (s j).c.V p.1 ∧ Existence.Narrow (s j).c.V x p (l.map fun r => (r.score :: r.prompt, r.output))) (g : ∀ j, Option (s j).iop.Safeguard) (single : Set.InjOn (number · |>.safeguard) {j | (g j).isSome}) :
    ∃ x m, ∃ f : Fill s, (f.Holds number (x, m) ∧ (x i).1 = w ∧ ∀ j, ∀ own ∈ g j, (x j).2 = own) ∧
      f.Fits = F ∧ ∀ j, arrayOf (x j).1.1 = arrayOf w.1 := by
  let f : Fill s := ⟨fun _ => ⟨0, 0, 0⟩, fun i _ => ⟨0, (served (s i).c.V 0).choose⟩, fun _ _ => [], 0, 0, F⟩
  have faithful i : (s i).c.V.Faithful := (site k f i).faithful
  choose u e using fun j => (spread (k.linked i j).written (k.ready j).free w).1
  obtain ⟨m, fine⟩ := (Proved.masterMatricesExist (s 0).tie).1 (u 0)
  obtain ⟨T, x, a, b⟩ := shared_secrets (co k f) (fun i j _ c => (k.shared i j true ((place_eq _).1 c).2).near rfl) u (fun i j _ => (e i).trans (e j).symm) (fun j y p _ z c => let ⟨l, z, t⟩ := z.2 c; (hush j y p l (k.told f j y p l c z) c).imp (e j ▸ ·) (t ▸ ·)) i g
    fun i p j q c => single p q ((place_eq _).1 c).2
  refine ⟨x.own, ⟨m, trivial⟩, { f with tables := T }, ⟨⟨x.areWitnesses 0, fun i j g c => x.tied 0 i j g ((place_eq _).2 ⟨rfl, c⟩), fun j => ?_⟩, (a i).trans ((s i).c.V.weightsEquiv.injective (Subtype.ext (e i))), b⟩, rfl,
    fun j => (congrArg (arrayOf ·.1) (a j)).trans (e j)⟩
  unfold SameWeightsVerifierDescription.Matches at fine ⊢
  rw [(k.linked j 0).root.2.2, show arrayOf (x.own j).1.1 = _ from (congrArg (arrayOf ·.1) (a j)).trans ((e j).trans (e 0).symm)]; exact fine

include k in
theorem exist (i w) (g : ∀ j, Option (s j).iop.Safeguard) (single : Set.InjOn (number · |>.safeguard) {j | (g j).isSome}) :
    ∃ x m, ∃ f : Fill s, f.Holds number (x, m) ∧ (x i).1 = w ∧ ∀ j, ∀ own ∈ g j, (x j).2 = own :=
  let ⟨x, m, f, h, _⟩ := exist_with k ⊥ i w nofun g single; ⟨x, m, f, h⟩
include k in
/-- Secrets at which all is provable. -/
theorem quiet : ∃ f : Fill s, ∃ x, ∃ h : f.Holds number x, f.Fits = ⊤ ∧ (held k f h).coServices.Quiet := by
  let f : Fill s := ⟨fun _ => ⟨0, 0, 0⟩, fun i _ => ⟨0, (served (s i).c.V 0).choose⟩, fun _ _ => [], 0, 0, ⊤⟩
  have faithful i : (s i).c.V.Faithful := (site k f i).faithful
  have hush i := SiteChecks.some_secrets (site k f i) ⟨(Existence.partial_exist (s i).c.V.full_outputsAgree (s i).c.V.full_verdictsAgree (.inl (k.ready i).free) (k.ready i).planned).1.choose.1⟩
  obtain ⟨i, w, q⟩ : ∃ i, ∃ w : (s i).c.V.iop.Weights, ∀ j (c : Fin ((s j).c.V.last + 1)), (s j).marks c → SiteChecks.Hush (s j).c.V (arrayOf w.1) := by
    by_cases part : ∃ i, ∃ c : Fin ((s i).c.V.last + 1), (s i).marks c; swap; · exact ⟨0, (hush 0).choose.1, fun j c p => absurd ⟨j, c, p⟩ part⟩
    obtain ⟨i, c, part⟩ := part; obtain ⟨x, q⟩ := hush i
    exact ⟨i, x.1, fun j c' p => (spread (k.linked i j).written (k.ready j).free x.1).2 (q c part) ⟨_, (hush j).choose_spec c' p⟩⟩
  obtain ⟨x, m, f, ⟨h, -⟩, top, e⟩ := exist_with k ⊤ i w (fun j _ p _ _ => (.inl <| q j p.1 ·)) (fun _ => none) nofun
  refine ⟨f, _, h, top, (Sites.quiet_each _).2 fun j set part _ _ _ _ _ named => ?_⟩
  obtain ⟨_, _, _, _, _, named', q⟩ := (Sites.hushed_iff ..).1 (e j ▸ q j set part)
  cases named.symm.trans named'; exact q

abbrev parts := (partsOf (more k f)).component
abbrev prover (y : (install k f).Secrets) (secrets) := above (number := place number) (A := parts k f) (T := (s · |>.comparison)) (proversOf (more k f) y 0) f.able secrets
open Keys in
attribute [local irreducible] drawSalts withWorkFallback drawShared in
theorem cheap (y secrets) : (prover k f y secrets).QueryBound 0 (2 ^ 56) := by
  choose links linked cheap using Joint.server_cheap 0 y
  have first {β : Type} {x : RandomizedAlgorithm β} {n} (k : x.QueryBound n) : ∀ made : Option β, (made.elim x pure).QueryBound n
    | none => k
    | some _ => bound_pure _ _
  refine ⟨fun _ _ => bound_before (bound_before (Sites.bound_inOrder (q := 0) fun _ => Sites.bound_drawShared _) fun _ => bound_pure ..) fun _ => bound_pure .., fun keys ⟨⟨x, a, b, latest⟩, m, r⟩ t u => ?_⟩
  rw [prove_eq _ _ _ (x, m) keys (a, b, latest, fun _ => r)]
  refine bound_before ?_ fun _ => bound_pure ..
  have start i := first (Hold.start_few (cheap (.inl i)) (x i) (useOf y 0 a (.inl i))) (b i)
  obtain (i | ⟨i, t⟩) | e := t
  · exact bound_before (bound_mono (start i) (by norm_num)) fun _ => bound_pure ..
  · exact bound_mono (Keys.bound_bind (start i) fun _ => bound_before (Hold.service_few (I := ((more k f).face (.inl i)).on) (valid := (more k f).valid (.inl i)) (bound := chosen i) (own := .univ) (cheap (.inl i)) (linked (.inl i)) _ _ _ _) fun _ => bound_pure ..) (by norm_num)
  · refine bound_mono (Keys.bound_bind (start _) fun z => Keys.bound_bind (first (n := 2 ^ 50) ?_ _) fun w => bound_before (n := 3 * 2 ^ 53) (bound_before ?_ fun _ => bound_pure ..) fun _ => bound_pure ..) (by norm_num)
    · exact (congrArg (RandomizedAlgorithm.QueryBound · _) (released_eq (more k f) y 0 _ _)).mpr (MasterRuns.bound_release _ _)
    · exact (congrArg (RandomizedAlgorithm.QueryBound · _) (tied_eq (more k f) y 0 _ e z w rfl)).mpr (bound_before (MasterRuns.bound_under _ _ _ _ _ _ _) fun _ => bound_pure ..)

open Lift.Deployed (keysAt eager eager_start front rescored)
theorem keys_eq {m} {P : Fin m → HolographicProtocol} {h keys} (e : (allIndexers fun i => (P i).generateKeys).evaluate h = some keys) : keys = fun i => keysAt (P i) h :=
  Option.some.inj (e.symm.trans (all_some fun _ => generated_keys ..))

theorem complete (y secrets hash q j) (session : (prover k f y secrets).Session q j) (e : lifted (place number) session.secrets.1 = secretsOf (more k f) y ()) :
    let keys i := keysAt (s i).iop hash; ∀ view ∈ ((session.real keys).run hash).support, Passes (T := (s · |>.comparison)) (place number) (fun _ => ()) session.secrets.1 hash keys view.proofs := by
  have fit := fitted k f y
  refine serves session (Good := Good y) e (fun i p r k => (fit.valid i p r k.1 k.2).imp_right (And.imp_right And.left)) (fun _ _ _ => good fit) fun _ b drawn => ⟨?_, ?_⟩
  · obtain ⟨a, u, v, -⟩ := (eager_start (secrets := .univ) (x := ⟨_, trivial⟩) (Fits := able (number := place number) (A := parts k f) (proversOf (more k f) y 0) f.able) (beside 0 fit hash)).right drawn
    exact v ▸ begins 0 fit (Joint.each_serves y (consistent k f) _ _ 0 0 0) u
  obtain ⟨shared, u, drawn⟩ := Hold.mem_then drawn
  obtain ⟨g, v, drawn⟩ := Hold.mem_then drawn
  iterate 3 obtain ⟨_, -, drawn⟩ := Hold.mem_then drawn
  cases Hold.mem_pure drawn
  obtain ⟨_, a, v⟩ := Hold.mem_then v
  obtain ⟨_, b, v⟩ := Hold.mem_then v
  cases Hold.mem_pure v
  exact fun | .inl i => ready y 0 u (.inl i) _ (Sites.mem_inOrder a i)

omit k f in
attribute [local irreducible] Shared.Stand.Backs Under in
theorem eager_hides {n S} {V : Installation n} {m : More V.publicPart S} {y M c secrets Fits} (fit : Fitted m y M () Fits) {d T t q k ε keys} (near : Backs (classed y) c (fun _ A => A) M d T t (q + k) ε) (le : k ≤ t)
    (made : ∀ h, (partsOf m).index.evaluate (HashCore.ZK.ovr T h) = some keys) : ∀ session : (eager (proversOf m y c) secrets Fits).Session q k, session.secrets.1 = secretsOf m y () →
    Under T (session.real keys).run (ideal ((front (see m)).simulator _ d) session keys).run (ε + Shared.opened q k) := by
  let φ (H : (partsOf m).Provers) (e : H.Tape = RandomTape) := ∀ session : (eager H secrets Fits).Session q k, session.secrets.1 = secretsOf m y () →
    Under T (session.real keys).run (ideal ((front (see m)).simulator _ d) session keys).run (ε + Shared.opened q k)
  have main : φ (rescored (proversOf m (classed y) c)) rfl := classed_under (y := classed y) (records := ()) ⟨fit.1, fit.2, fit.3, fit.4, fit.5⟩ rfl near le made
  exact provers_ext (P := (rescored (proversOf m (classed y) c)).provers) (use := (rescored (proversOf m (classed y) c)).use) (online := (rescored (proversOf m (classed y) c)).onlineProver)
    (P' := (rescored (proversOf m y c)).provers) (use' := (rescored (proversOf m y c)).use) (online' := (rescored (proversOf m y c)).onlineProver) (funext fun | .inl _ | .inr _ => rfl) (Function.hfunext rfl fun _ _ e => by cases e; exact Function.hfunext rfl fun i _ e => by cases e; cases i <;> rfl) .rfl φ main

def Says (P T : Fin (n + 1) → HolographicProtocol) (IsValid : ∀ i, (P i).Secrets → ProofRequest → Prop) (chosen : Fin (n + 1) → ChosenProofBound) (number : Fin (n + 1) → ForBoth ℕ)
    (provers : Set ((∀ i, (P i).Secrets) × (T 0).Safeguard) → Set (LinkedProvers P T)) : Prop :=
  (∀ i w (g : ∀ j, Option (P j).Safeguard), Set.InjOn (number · |>.safeguard) {j | (g j).isSome} → ∃ x m, (provers {(x, m)}).Nonempty ∧ (x i).weights = w ∧ ∀ j, ∀ own ∈ g j, (x j).safeguard = own) ∧
  ∃ simulator, ∀ secrets, ∀ H ∈ provers secrets, let Z := linkedProver P T IsValid chosen H secrets; let index := allIndexers fun i => (P i).generateKeys
    Z.QueryBound 0 (2 ^ 56) ∧ (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ n k (session : Z.Session n k), ∀ view ∈ ((session.real keys).run hash).support,
      Passes (named number) H.batchLayout session.secrets.val hash keys view.proofs) ∧
    ∀ t : StepCount, Z.Hides index simulator t fun n _ => if n ≤ 2 ^ 64 then ((∑ i, ((chosen i).links + 1) : ℕ) + 1) * (t : ℕ) / 2 ^ 156 else 1

set_option smartUnfolding false in
theorem public_eq (f' : Fill s) : (install k f).publicPart = (install k f').publicPart := rfl
theorem hasQuiet : (install k f).publicPart.HasQuietSecrets := let ⟨g, _, h, _, q⟩ := quiet k; ⟨_, held k g h, public_eq k g f, q⟩
def simulator (d : Joint.LateFor (install k f).publicPart ⟨0, rfl⟩) : StatefulSimulator (∀ i, (s i).iop.Keys) Unit ((Fin (n + 1) ⊕ Σ i, DisclosedStep (s i).iop) ⊕ Fin (n + 1)) (Publication × StepAnswer) :=
  let S := (front (see (more k f))).simulator (Lift.Deployed.Keys (partsOf (more k f))) d.toStand
  ((showing (place number) (parts k f) (s · |>.comparison)).layer _).simulator { S with start u := S.start (both (β := fun i => (parts k f i).translated.iop.Keys) u) }
set_option smartUnfolding false in
theorem simulator_eq (f' : Fill s) : simulator k f ≍ simulator k f' := .rfl

attribute [local irreducible] Shared.Stand.Backs Under in
theorem hides (y secrets) {d U t q ε keys} (near : Backs (classed y) 0 (fun _ A => A) (·.elim0) d.toStand U t (q + t) ε) (got : ∀ h, (allIndexers fun i => (s i).iop.generateKeys).evaluate (HashCore.ZK.ovr U h) = some keys)
    (session : (prover k f y secrets).Session q t) (e : lifted (place number) session.secrets.1 = secretsOf (more k f) y ()) :
    Under U (session.real keys).run (ideal (simulator k f d) session keys).run (ε + Shared.opened q t) :=
  under session fun low u => eager_hides (keys := both keys) (fitted k f y) near le_rfl (fun a => (Deploy.index_eq ..).trans (congrArg some (by rw [keys_eq (got a)]; exact funext fun | .inl _ => rfl))) { low with } (u.trans e)

omit f in
include k in
attribute [local irreducible] Shared.Stand.Backs Under in
theorem secure {IsValid} (right : ∀ i x r, IsValid i x r ↔ (s i).c.onTensors.IsValid (weightsOf (s i).c.V x.1) (safeguardOf (s i).c.V x.2) r) :
    Says (s · |>.iop) (s · |>.comparison) IsValid chosen number (provers s number) := by
  obtain rfl := funext₃ fun i x r => propext (right i x r)
  refine ⟨fun i w g single => let ⟨x, m, f, a, b⟩ := exist k i w g single; ⟨x, m, ⟨_, f, rfl, ⟨_, rfl⟩, by rintro _ rfl; exact a⟩, b⟩, ?_⟩
  obtain ⟨D, stands⟩ := Joint.ring_late (n := (names number).card) (S := ⟨0, rfl⟩) rfl
  obtain ⟨f₀, -⟩ := quiet k
  have backed f := stands (install k f) ⟨consistent k f, fit k f⟩ (hasQuiet k f)
  obtain ⟨d, at₀, -⟩ := backed f₀
  refine ⟨simulator k f₀ d, ?_⟩
  rintro secrets _ ⟨f, rfl, ⟨x, mx⟩, holds⟩
  obtain ⟨d', at', near⟩ := backed f
  have same : simulator k f₀ d = simulator k f d' := by
    have one {K K'} (e : K = K') {a b} (u : a ∈ D K) (v : b ∈ D K') : a ≍ b := by subst e; exact heq_of_eq (Option.mem_unique u v)
    have two {α β γ : Type 1} {g : α → γ} {g' : β → γ} (e : α = β) (u : g ≍ g') {a b} (v : a ≍ b) : g a = g' b := by subst e; cases u; cases v; rfl
    exact two (congrArg (Joint.LateFor · _) (public_eq k f₀ f)) (simulator_eq k f₀ f) (one (public_eq k f₀ f) at₀ at')
  rw [down_eq k f (holds x mx), same]
  refine ⟨cheap k f _ secrets, fun hash keys made q j session view seen => ?_, fun t => Family.hides_one (picked 5 (u := 2 ^ 60)
    (ε := fun q m _ => if q + m ≤ 2 ^ 66 then (∑ i, ((chosen i).links + 1) : ℕ) * t / 2 ^ 156 + t / 2 ^ 160 + (5 * t / 2 ^ 160 + t / 2 ^ 160) else 1) (fun _ => ?_) (fun _ q m j session keys Q short got => ?_) fun q m _ => ?_)⟩
  · obtain rfl := keys_eq made
    obtain ⟨shown, C, C', ρ, all⟩ := complete k f (held k f (holds _ session.secrets.2)) secrets hash q j session (lifted_eq ..) view seen
    let on (C : Fin (names number).card → Commitment) g := Function.extend (named number · g) (fun i => C (place number i g)) default
    have back C g i : on C g (named number i g) = C (place number i g) :=
      Function.FactorsThrough.extend_apply (fun _ _ e => congrArg C ((place_eq _).2 ⟨rfl, e⟩)) _ i
    exact ⟨shown, on C false, on C' true, ρ, fun i => ⟨(all i).1.trans (Prod.ext (back C false i).symm (back C' true i).symm), (all i).2⟩⟩
  · have := k.few
    exact Keys.bound_mono (Shared.all_few fun i => (Honest.index_few (I := Core.interp (s i).c.files (s i).c.V (ownLabels _)) (spec := (s i).c.onTensors) (test := pure true) (by exact trivial) (string_short _) (light_with _ _)).bound) (by omega)
  · dsimp only; split; swap; · exact Under.one le_self_add
    have := t.2.2
    have h := holds _ session.secrets.2
    have near := near t 0 (classed (held k f h)) (·.elim0) Q (q + t) (by omega)
    rw [Fintype.sum_sum_type, show ∑ j : Fin 0, _ = 0 from rfl] at near
    refine (hides k f (held k f h) secrets near got ⟨session.1, session.2, session.3.trans (min_le_right ..), session.4, session.5, session.6, session.7⟩ (lifted_eq ..)).mono ?_
    rw [add_right_comm]
    exact add_le_add (add_le_add le_rfl (le_self_add.trans (late_small t (by omega)))) le_rfl
  · split; swap; · exact .inl le_rfl
    exact .inr (by rw [if_pos (by omega)]; exact (sums_le _ 0 t).2)
end Linked
end Proofs
