-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.SharedTree
import Proofs.Core.SharedTurns

/-! A prover with a state plays a plan against the implementation's service. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.Shared
open Statements Proofs.Prover Proofs.Joint Proofs.Core.At Proofs.Core.Hand
open FlashProve.Compiler (endRule openingAt bitsInTurn)
open FlashProve.Compiler.Star (Program)
open FlashProve.Compiler.Joint (ownFace)

def srcOf (r : ClientRequest) : VerifiableInference.ClientRequest := ⟨r.nonce, r.nonce.unpair.1 :: r.prompt, r.output⟩
def pageOf (r : VerifiableInference.ClientRequest) : ClientRequest := ⟨r.prompt.tail, r.output, r.nonce⟩

def reply (setup : Setups) (shown : Shows) (z : KeyedTurn) (own : List (VerifiableInference.ClientRequest × Option (ℕ × Option Bytes))) (d : Digest) (o : ℕ → Option (Bytes × Option ℕ)) : OpenAnswer :=
  match z with
  | some (.inl f) => (pageFiles setup f.2.1, shown.1.map fun y =>
      (((ownOf (own.map (Prod.map pageOf id)) y.1).bind (pageTurnPackage setup d z)).elim [] (·.slotString), (o y.1).elim [] (·.1)), shown.2.map fun y => (o y.1).elim [] (·.1))
  | some (.inr l) => (pageFiles setup (firstFiles l), [], [])
  | none => (.empty, [], [])

variable {Mode A Keys K X W Pf M B' : Type} (F : Front Mode A K X W Pf) (τ : Turns Mode M) (read : B' → A × (Mode → Setups))

@[reducible] def plan : Plan (keyedFace M B') K X W Pf (Option (List Bool × List ℕ)) (Bytes × Option ℕ) (Option (Option ℕ)) where
  M := Mode → Setups
  begin c p := (F.key c (read p).1, (read p).2)
  batch y u := ⟨τ.mode (F.mode y), (F.batch y u).members.map (Prod.map srcOf id)⟩
  mode y := τ.mode (F.mode y)
  corrupted y := (F.seen y).elim [] fun s => ((marked s.1).map Hand.ask).map srcOf
  told y := (F.seen y).map fun s => ((marked s.1).map fun _ => true, (marked s.1).map (·.2))
  slots y := {i | ∃ s ∈ F.seen y, ∃ b, (i, b) ∈ bitsOf s}
  bits y i := some (some ((F.seen y).elim 0 fun s => ((bitsOf s).lookup i).getD 0))
  input s := (turnInput s.2.1).getD []
  answer setup y s d o := F.out (reply (setup (F.mode y)) ((F.seen y).getD ([], [])) s.2.1 s.2.2 d o)

/-- The turn is a fair one of honest provers. -/
def Front.Serves (score : Mode → ClientRequest → Option ℕ) (slots : Mode → Option ℕ) (leak : Batch Mode → PMF (List (Option ℕ × ℕ) × List ℕ)) (y : X) (u : W) : Prop :=
  ∃ (P : HolographicProtocol) (H : HonestProvers P) (x : P.Secrets) (t : OpenTurn P), H.scoresToTry = classesOf ∧ F.seen y = t.map (·.2) ∧ score (F.mode y) = H.score x.1 ∧
    slots (F.mode y) = t.map (P.maxBatchSize ·.1) ∧ leak (F.batch y u) = H.renewingLeak x ⟨t.map (·.1), (F.batch y u).members⟩ ∧ ∀ p s, t = some (p, s) → Fair x p s (F.requests y u)

section
variable {F} {score slots leak y u} (fair : F.Serves score slots leak y u)
include fair
theorem with_score : ∀ r ∈ (F.batch y u).members, withScore (score (F.mode y)) r.1 = srcOf r.1 := by
  obtain ⟨P, H, x, t, classes, seen, same, -, -, fair⟩ := fair
  rw [Front.batch, seen, same]
  obtain _ | ⟨p, shown⟩ := t; · nofun
  intro r m
  obtain ⟨w, m', rfl⟩ := List.mem_map.1 m
  obtain a | ⟨a, b⟩ := (fair p shown rfl).valid _ (List.fst_mem_of_mem_zipIdx m')
  · simp only [withScore, Hand.score_ask classes a, srcOf]; simp [Hand.ask]
  · simp [withScore, HonestProvers.score, classes, classesOf, Hand.ask, srcOf, a, b]

theorem placed : ∀ s ∈ F.seen y, ∀ i r, (i, r) ∈ s.1 → (F.requests y u)[i]? = some r := by
  obtain ⟨P, H, x, _ | t, -, seen, -, -, -, fair⟩ := fair <;> rw [seen] <;> rintro _ ⟨⟩
  exact (fair _ _ rfl).placed
end

theorem opens {score leak y u takes tells} (fair : F.Serves score τ.slots leak y u) (told : Tells τ score takes tells leak (F.batch y u)) :
    takes ((plan F τ read).batch y u).mode (((plan F τ read).batch y u).members.map (·.1)) ∧ (plan F τ read).Open (fun b => PMF.pure (tells b)) bitsInTurn y u := by
  have e := with_score fair
  obtain ⟨P, H, x, t, classes, seen, -, slots, same, fair⟩ := fair
  obtain ⟨a, z, b, -, c⟩ := told
  rw [List.map_map, List.map_congr_left (g := srcOf ∘ (·.1)) e] at a
  rw [show List.map (fun r : ClientRequest × Bool => (withScore (score (F.batch y u).mode) r.1, r.2)) _ = List.map (Prod.map srcOf id) _ from List.map_congr_left fun r m => Prod.ext (e r m) rfl, show τ.slots (F.batch y u).mode = _ from slots] at c
  refine ⟨by rw [List.map_map]; exact a, rfl, ?_⟩
  rw [same] at b
  simp only [Front.batch, seen] at b c ⊢
  generalize F.requests y u = u at *
  obtain _ | ⟨p, shown⟩ := t
  · exact ⟨rfl, none, congrArg PMF.pure c, nofun⟩
  have k := fair p shown rfl
  have told : H.told x.1 ⟨p, members shown.1 u⟩ = (marked shown.1).map fun m => (some m.1.score, m.2) :=
    (filter_members k.placed fun r j => (H.score x.1 r, j)).trans (List.map_congr_left fun m v => by rw [Hand.score_ask classes (k.shown _ _ ((mem_marked k.placed).1 v))])
  obtain rfl : z = _ := (PMF.mem_support_pure_iff ..).1 (b ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  refine ⟨?_, _, congrArg PMF.pure (c.trans (Prod.ext ?_ rfl)), ?_⟩
  · refine .trans ?_ (congrArg (List.map srcOf) (corrupted_members k.placed p))
    simp [VerifiableInference.Batch.corrupted, Batch.corrupted, List.filter_map, Function.comp_def]
  · simp only [Option.map_some, Option.elim_some, told, List.map_map]; rfl
  · rintro s ⟨_, ⟨⟩, r, m⟩
    obtain ⟨r', e'⟩ : ∃ r', (bitsOf shown).lookup s = some r' := Option.ne_none_iff_exists'.1 fun c => by simpa using List.lookup_eq_none_iff.1 c _ m
    obtain ⟨_, _, d, -⟩ := List.lookup_eq_some_iff.1 e'
    obtain ⟨lt, v⟩ := k.right s r' (d ▸ List.mem_append_right _ (.head _))
    simp only [Option.map_some, Option.elim_some, members_fst, k.scored classes, e', bitsInTurn, List.getElem?_map, List.getElem?_range lt, v, Option.getD_some]

theorem reply_eq {y : Option Shows} {u} (placed : ∀ w ∈ y, ∀ i r, (i, r) ∈ w.1 → u[i]? = some r) {setup slots z d π} {package : ℕ → Option (ℕ × Option Bytes)} {package'}
    {e : Option (SrcFiles × List Bytes × List ℕ)} {Q : Set ℕ} (asked : ∀ w ∈ y, ∀ a ∈ bitsOf w, a.1 ∈ Q) (same : ∀ i < (y.elim [] (members ·.1 u)).length, package' i = pageTurnPackage setup d z (package i))
    (k : Answered y (pageTurnFile setup slots z) package' (e.map (pageEvidence setup ∘ newPart z)) π) :
    reply setup (y.getD ([], [])) z (((((y.elim [] (members ·.1 u)).map (Prod.map srcOf id)).zipIdx.filter (·.1.2))).map fun m => (m.1.1, package m.2)) d
      (only Q fun slot => (e.map (newPart z)).bind (openingAt · slot)) = π := by
  obtain _ | ⟨shown, opened⟩ := y
  · obtain ⟨a, b⟩ := k
    obtain _ | f | l := z; · cases a
    · cases a
    exact Prod.ext (Sum.inr.inj (Option.some.inj a)) b.symm
  obtain ⟨⟨_, a⟩, all, b, c⟩ := k
  obtain _ | f | l := z; · cases a
  swap; · cases a
  obtain _ | e := e; · cases b
  obtain ⟨strings, _⟩ := π; cases b
  have one i (m : i ∈ Q) : (only Q (fun slot => ((some e).map (newPart (some (.inl f)))).bind (openingAt · slot)) i).elim [] (·.1) = e.2.1[i]?.getD [] := by
    simp only [Option.bind_some, only, if_pos m, Option.map_some, openingAt, newPart]
    cases e.2.1[i]? <;> rfl
  refine Prod.ext rfl (Eq.trans ?_ c.symm)
  refine Prod.ext (List.map_congr_left fun w m => ?_) (List.map_congr_left fun w m => one _ (asked _ rfl _ (List.mem_append_right _ m)))
  refine Prod.ext ?_ (one _ (asked _ rfl _ (List.mem_append_left _ (List.mem_map_of_mem m))))
  have at' := placed _ rfl _ _ m
  have list : (((((members shown u).map (Prod.map srcOf id)).zipIdx.filter (·.1.2))).map fun m => (m.1.1, package m.2)).map (Prod.map pageOf id) = (marked shown).map fun m => (Hand.ask m, package m.2) := by
    rw [← filter_members (placed _ rfl) fun r i => (r, package i), List.zipIdx_map, List.filter_map, List.map_map, List.map_map]; rfl
  simp only [Option.elim_some, list, ownOf_eq (placed _ rfl) package m, Option.bind_some]
  rw [same _ (by simpa [members] using (List.getElem?_eq_some_iff.1 at').1)]

variable {Z : StatefulProver Keys K X Pf} (F : Front Mode A K X Z.Witness Pf) {S : Service (turnFace Mode A)} {score : Mode → ClientRequest → Option ℕ} {admits : Mode → List ClientRequest → Prop}
  {leak : Batch Mode → PMF (List (Option ℕ × ℕ) × List ℕ)}

theorem plays {Mode' B : Type} {Z' : Src Mode' B} {Y : Adds Mode' B M B'} (plain : Plain Y) {x h keys n} (starts : Starts τ score S Z' admits h Y read) (acts : F.Acts S x keys n h)
    (fair : ∀ earlier y u, Z.Admits x earlier y u → admits (F.mode y) ((F.batch y u).members.map (·.1)) ∧ F.Serves score τ.slots leak y u) :
    Plan.Plays (plan F τ read) () openingAt ((Z'.recast Y).underRule endRule :) x keys n h := by
  obtain ⟨All, first, turn⟩ := acts
  refine ⟨fun setup earlier (b : (Z'.recast Y).State) t => ∃ (log : List (_ × KeyedTurn)) (a : S.State), log.length = earlier.length ∧ b.2.1 = log.map (·.2) ∧ All earlier a t ∧
    ∃ R, Sim score S Z' admits h τ.slots (nowOf τ h Y b.1 setup) R ∧ R log a b.2.2, fun _ f g k => ?_, ?_⟩
  · erw [run_endRuled, run_bind']
    simp only [run_bind', Src.run_step, PMF.pure_bind, run_done, PMF.bind_bind]
    exact glue starts first fun a b c s t => k _ _ ⟨(congrArg₂ F.key s.1 s.2.1).symm.trans t.1, [], _, rfl, rfl, t.2, s.2.2⟩
  rintro setup earlier y u ⟨k, _, b⟩ t lt ok ⟨log, a, long, ⟨⟩, all, R, sim, r⟩ _ f g next
  obtain ⟨admitted, fine⟩ := fair earlier y u ok
  have c := sim.batch log a b _ _ r admitted
  rw [List.map_map, List.map_congr_left (g := srcOf ∘ (·.1)) (with_score fine)] at c
  refine .trans ?_ (glue c (turn _ _ _ _ _ lt ok all) (f := fun w => let z := (nowOf τ h Y k setup).file (F.mode y) w.1
    ((((Z'.recast Y).underRule endRule).part (k, log.map (·.2) ++ [z], w.2.2) earlier.length ()).run h).bind fun p => f ((plan F τ read).answer setup y
      (τ.mode (F.mode y), z, (((F.batch y u).members.map (Prod.map srcOf id)).zipIdx.filter (·.1.2)).map fun m => (m.1.1, w.2.1 m.2)) (h ((turnInput z).getD []))
        (only ((plan F τ read).slots y) fun slot => p.1.bind (openingAt · slot)), p.2)) ?_)
  · simp only [Plan.turn, PMF.bind_bind, PMF.bind_map, List.map_map]
    erw [run_endRuled, run_bind']
    simp only [run_bind', Src.run_step, PMF.pure_bind, run_done, PMF.bind_bind, plain.packages]
    exact congrArg _ (funext fun _ => PMF.bind_map ..)
  rintro v w π ⟨file, packages, r'⟩ ⟨e, π', bitCheck, answered, out, all'⟩
  obtain ⟨e', bitCheck', part⟩ := sim.bitCheck log _ _ [] _ _ r'
  rw [long] at bitCheck' part
  rw [bitCheck'] at bitCheck
  rw [file, ← (Prod.mk.inj (RandomizedAlgorithm.done.inj bitCheck)).1] at answered
  dsimp only
  erw [run_endRuled, run_bind', part]
  simp only [run_done, PMF.pure_bind]
  refine next _ _ ⟨?_, _, _, by simp [long], by simp, all', R, sim, r'⟩
  rw [← long, ← List.length_map (f := (·.2)) («as» := log), List.getElem?_concat_length, Option.bind_some, plain.part, out]
  exact congrArg F.out (reply_eq (placed fine) (fun w e a m => ⟨w, e, a.2, m⟩)
    (fun i lt => packages _ (fun input e => congrArg (h <| ·.getD []) e) i (by rw [List.length_map]; exact lt)) answered)

abbrev Sets (I : VerifiableInference.Interface) := Program I (Option (List Bool × List ℕ)) (Option (List ℕ))

/-- The implementation's simulator, and how its files are read. -/
structure Stand (Mode A : Type) (slots : Mode → Option ℕ) where
  (M B' : Type)
  mode : Mode → M
  read : B' → A × (Mode → Setups)
  program : Sets (keyedFace M B')
  opener : Opener (I := keyedFace M B') () openingAt bitsInTurn (2 ^ 24) program

variable {slots : Mode → Option ℕ} (D : Stand Mode A slots)

variable (S score admits leak) in
/-- The service starts as one of the implementation, which is simulated after given answers. -/
def Stand.Backs (T : VerifiableInference.Table) (k q : ℕ) (ε : ℝ≥0∞) : Prop := ∃ (Mode' B : Type) (Z' : Src Mode' B) (Y : Adds Mode' B D.M D.B'), ∃ takes tells parts, Plain Y ∧ k ≤ parts ∧
  (∀ h, Starts ⟨D.mode, slots⟩ score S Z' admits h Y D.read) ∧ (∀ b : Batch Mode, admits b.mode (b.members.map (·.1)) → Tells ⟨D.mode, slots⟩ score takes tells leak b) ∧
  Near (I := keyedFace D.M D.B') T ((Z'.recast Y).underRule endRule).world D.program.at (fun b => PMF.pure (tells b)) ⟨takes, k, q, parts⟩ ε

variable (Keys) in
def Front.simulator {W} (F : Front Mode A K X W Pf) : StatefulSimulator Keys K X Pf := (plan F ⟨D.mode, slots⟩ D.read).simulator Keys D.opener

/-- The error for openings that are set late. -/
def opened (n k : ℕ) : ℝ≥0∞ := (n + k + k * (2 ^ 24 + 2 ^ 24) : ℕ) * ((k * (2 ^ 24 + 2 ^ 24) : ℕ) * (1 / 256 ^ 32))

theorem Front.hides {T t q ε n k} (backs : D.Backs S score admits leak T t q ε) (session : Z.Session n k) (keys) (few : k ≤ t) (asks : n + k ≤ q)
    (acts : ∀ f, F.Acts S session.secrets keys k (HashCore.ZK.ovr T f))
    (fair : ∀ earlier y u, Z.Admits session.secrets earlier y u → admits (F.mode y) ((F.batch y u).members.map (·.1)) ∧ F.Serves score slots leak y u) :
    Under T (session.real keys).run (ideal (F.simulator Keys D) session keys).run (ε + opened n k) := by
  obtain ⟨_, _, Z', Y, takes, tells, parts, plain, room, starts, told, near⟩ := backs
  exact Plan.hides D.opener (plan F ⟨D.mode, slots⟩ D.read) session keys near few (few.trans room) asks
    (fun l y u a => opens F _ _ (fair l y u a).2 (told _ (fair l y u a).1)) fun f => plays _ _ F plain (starts _) (acts f) fair

section
variable {Mode' B V : Type} {first : VerifiableInference.DeterministicOracleAlgorithm V} {Y : Adds Mode' (B × V) M B'} {a : ℕ} (fine : Fine Y a) {G : V → Sets (ownFace Mode' B ℕ)}

variable (first Y G) in
/-- A first step, the programs below, and what is added to their files. -/
def above : Sets (keyedFace M B') := recasting (I := ownFace Mode' (B × V) ℕ) Y (At.behind (I := ownFace Mode' B ℕ) first.asExperimentStep G)

theorem fewer {α : Type} : ∀ {a : VerifiableInference.RandomizedOracleAlgorithm α}, a.AsksOnly (¬ FlashProve.Compiler.HasUse [6, 23, 24, 26] ·) → a.AsksOnly (¬ FlashProve.Compiler.HasUse [24, 26] ·)
  | .done _, _ => trivial
  | .query .., k => ⟨fun ⟨u, m, e⟩ => k.1 ⟨u, List.mem_append_right [6, 23] m, e⟩, fun d => fewer (k.2 d)⟩
  | .sample .., k => fun d => fewer (k d)
theorem always {α} {Q : α → Prop} (v : ∀ x, Q x) (a : VerifiableInference.RandomizedOracleAlgorithm α) : a.Always Q := by
  induction a; exact v _; all_goals assumption

include fine
theorem above_opens (g : ∀ v, Opener (I := ownFace Mode' B ℕ) () openingAt bitsInTurn (2 ^ 24) (G v)) : Nonempty (Opener (I := keyedFace M B') () openingAt bitsInTurn (2 ^ 24) (above first Y G)) :=
  (Opener.after (first := first.asExperimentStep) g).elim fun g => Opener.recast (I := ownFace Mode' (B × V) ℕ) (R := Y) g
    ⟨fun _ _ _ => ⟨fewer (fine.blind ..), always (fun _ _ => rfl) _⟩, by rw [fine.plain.part]; exact fun | some (.inl _), _ | some (.inr _), _ | none, _ => rfl⟩

theorem near_above {n} (few : first.asExperimentStep.QueryBound n) {takes tells takes' tells'} (keeps : Keeps Y takes tells takes' tells') {s : V → Src Mode' B} {l : Trace} {k q parts ε c}
    (each : ∀ v (l' : Trace), l'.length ≤ l.length + n → VerifiableInference.Given.Close l' ((G v).simulatorFrom (l'.lookup ·)) (s v) (fun b => PMF.pure (tells' b))
      ⟨takes', k, q + k * (5 * 2 ^ 47 + 4) + a, parts⟩ (ε + c * VerifiableInference.Given.stuckAt l')) :
    Near (I := keyedFace M B') (l.lookup ·) (((VerifiableInference.Service.after (I := ownFace Mode' B ℕ) first.asExperimentStep s).recast (I := ownFace Mode' (B × V) ℕ) Y).underRule endRule).world
      (above first Y G).at (fun b => PMF.pure (tells b)) ⟨takes, k, q, parts⟩ (ε + (c + 1) * stuckAt (l.lookup ·)) := by
  have w := Near.after (l := l) few (fun _ => ⟨_, rfl⟩) fun v l' le => of_close (each v l' le) fun _ => ⟨_, rfl⟩
  have y := Near.recast (I := ownFace Mode' (B × V) ℕ) (R := Y) (limits := ⟨takes', k, q, parts⟩) (told := fun b => PMF.pure (tells b)) keeps.takes (fun k b => congrArg PMF.pure (keeps.tells k b)) fine.asks w
  rw [add_one_mul, ← add_assoc]
  exact y.ruled
end

end Proofs.Core.Shared
