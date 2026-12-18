-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/LinkRound.lean: the family of a protocol with links, and what an accepted batch behind links shows in a good log.
-/
import Face.RoundLink
import Face.CompilerService
import VerifiableInference.LabelledZeroKnowledgeTools
import FaceProof.CountGaps
import FaceProof.RoundSplice
import HashCoreProof.TieIds.Fam3

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

universe u

/-- The entry of the first label that the input carries. -/
def byLabel {α : Type u} (l : List (String × α)) (d : α) (x : Bytes) : α := ((l.find? fun e => decide (Starts e.1 x)).map (·.2)).getD d

theorem byLabel_at {α : Type u} {d a : α} {label : String} (st : Bytes) : ∀ {l : List (String × α)}, (l.map (·.1)).Nodup → (∀ e ∈ l, ShortLabel e.1) →
    (label, a) ∈ l → byLabel l d (firstInput label st) = a
  | e :: l, nd, short, m => by
    rcases List.mem_cons.1 m with rfl | m'
    · simp [byLabel, starts_first]
    · have : ¬ Starts e.1 (firstInput label st) := fun s =>
        (List.nodup_cons.1 nd).1 (List.mem_map.2 ⟨_, m', (eq_of_starts (short _ List.mem_cons_self) (short _ m) s).symm⟩)
      rw [← byLabel_at (d := d) st (List.nodup_cons.1 nd).2 (fun e q => short e (List.mem_cons_of_mem _ q)) m']
      simp [byLabel, this]

theorem byLabel_all {α : Type u} {p : α → Prop} {l : List (String × α)} {d : α} (hd : p d) (all : ∀ e ∈ l, p e.2) (x : Bytes) : p (byLabel l d x) := by
  unfold byLabel
  cases e : l.find? _ with
  | none => exact hd
  | some a => exact all a (List.mem_of_find?_eq_some e)

variable {Name Secret Weights Safeguard Verdict : Type}

/-- The setup's file alone, where a link is used. -/
def Committed.before [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (c : Commitment) (file : Bytes) (asked : Bool) : Check Unit :=
  if asked then part.first string c file none >>= fun _ => pure () else pure ()

/-- The setups' files alone where links are used, then the batch on the links, nothing left out. -/
def Protocol.checkVia (protocol : Protocol Weights Safeguard Verdict) (links : protocol.Links) (asked : Bool × Bool) (cc : Commitment × Commitment)
    (setups files : ProofFiles) : Check (Bytes × protocol.Outcome) := do
  let string ← drawString protocol.randomString
  protocol.model.before string cc.1 setups.weights asked.1
  (match protocol.safeguard with
    | some part => part.before string cc.2 setups.safeguardWeights asked.2
    | none => pure ())
  (protocol.via links asked).checkBatch cc files (none, none)

/-- The claim of TiesAt. -/
abbrev Committed.tiesClaim (part : Committed Name Secret) (tied : Oracle → Bytes × Bytes → Oracle → Prop) (anchor : Oracle) (copies : ℕ → Oracle) (index : Bytes) : Prop :=
  index.length = part.indexLength → ∀ copy values, 1 ≤ copy → copy ≤ part.copies → part.linked index copy values → tied anchor (index, values) (copies copy)

section side
variable [DecidableEq Name] {part : Committed Name Secret} {link : LinkProof Name} {round sampleError : ℝ≥0∞} {Fine : List Bytes → Prop} {Sep : Oracle → Bytes → Prop}
  {errors linkErrors : Bytes → List ℝ≥0∞} {tied : List Bytes → Oracle → Bytes × Bytes → Oracle → Prop}
  (ls : part.LinkSound link round Fine Sep errors linkErrors tied)

/-- The three first steps of one commitment: the setup's proof, the point, the link's proof. -/
def Committed.LinkSound.sites (sampleError : ℝ≥0∞) (string : List Bytes) (L : Log) (x : Bytes) : List (String × Spot Name) :=
  [(part.label, part.spotOf string errors (fun a cps ix => ls.established.choose string a ∧ part.tiesClaim (tied string) a cps ix) L x),
   (part.sampleLabel, ⟨Bytes, Sep (oracleAt L part.anchor.2 (digAt x part.pointAt)), sampling Name, [], [sampleError]⟩),
   (link.label, (part.via link).spotOf string linkErrors (part.tiesClaim fun a data copy => ls.established.choose string a → tied string a data copy) L x)]

/-- **One commitment**: its check, through a link or not, ties the named copy. -/
theorem Committed.LinkSound.side {h : Hash} {H : Log} (Z : Family Name) (good : Good Z.X H) (of : Of (fn h) H) (bound : Z.bound = round) {string : List Bytes} (fine : Fine string)
    (regular : part.Regular round errors) (small : sampleError ≤ round) (sample : part.Samples Sep sampleError)
    (start : ∀ label st d L a, (label, a) ∈ ls.sites sampleError string ((firstInput label st, d) :: L) (firstInput label st) →
      Z.start (short (fn h)) ((firstInput label st, d) :: L) = a)
    (places : ∀ asked st, digAt (firstInput (part.via link asked).label st) ((part.via link asked).at + 2) ∈ Z.X (firstInput (part.via link asked).label st) ∧
      digAt (firstInput (part.via link asked).label st) ((part.via link asked).at + 34) ∈ Z.X (firstInput (part.via link asked).label st))
    (place' : ∀ st, digAt (firstInput part.sampleLabel st) part.pointAt ∈ Z.X (firstInput part.sampleLabel st))
    {asked : Bool} {c : Commitment} {setup file names : Bytes} {found : Link Name} {q0 q1 : List Bytes}
    (r0 : Check.Does h (part.before string c setup asked) () q0) (l0 : Logged h H q0)
    (r1 : Check.Does h ((part.via link asked).check string c file names none) found q1) (l1 : Logged h H q1) :
    (∃ o o', (q0.map (Z.weight (short (fn h)) H)).sum + (q1.map (Z.weight (short (fn h)) H)).sum ≤
      (sampleError + (errors o).sum) + (sampleError + (linkErrors o').sum)) ∧ LinkForm Z h H part (tied string) c found := by
  subst bound
  have own := fun {file r q} => first_sound (part := part) (weights := file) (r := r) (qs := q) (c := c) Z good of regular small sample
    (claim := fun a cps ix => ls.established.choose string a ∧ part.tiesClaim (tied string) a cps ix)
    (fun a p k l s => (ls.established.choose_spec string fine a p k l s).1) (fun st d L => start _ st d L _ List.mem_cons_self) (places false)
    (fun st d L => start _ st d L _ (List.mem_cons_of_mem _ List.mem_cons_self)) place'
  rw [check_split, Check.does_bind] at r1
  obtain ⟨⟨head, root, index⟩, q2, q3, r1, r2, rfl⟩ := r1
  obtain ⟨l1, l2⟩ := logged_append.1 l1
  have fin : (∃ a : Bytes, a.length = 66 ∧ head = a ++ index) → ∀ y, (y, digOfDigest c) ∈ H → use y = 7 → index.length = part.indexLength →
      ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → part.tiesClaim (tied string) (part.openAt H (digAt y part.rootAt)) (part.copyAt H (Dig.ofBytes root)) index) →
      Silent q3 ∧ LinkForm Z h H part (tied string) c found := by
    rintro ⟨a, la, rfl⟩ y my uy li sound
    obtain ⟨quiet, hd, nm, rt, values, copy, e1, e2, e3, e4, e5, one, le, linked, e6⟩ := second_named (part := part) good la r2 l2
    exact ⟨quiet, hd, nm, rt, y, e1, e2, e3, e4, my, uy, fun nb => by rw [e5, ← e6]; exact sound nb li copy values one le linked⟩
  cases asked
  · obtain ⟨-, rfl⟩ := Check.does_pure.1 r0
    obtain ⟨⟨o, cost⟩, form, li, y, my, uy, sound⟩ := own r1 l1
    obtain ⟨quiet, k⟩ := fin form y my uy li fun nb => (sound nb).2
    refine ⟨⟨o, o, ?_⟩, k⟩
    rw [List.map_append, List.sum_append, Z.weight_silent _ H quiet, add_zero, List.map_nil, List.sum_nil, zero_add]
    exact cost.trans le_self_add
  · rw [Committed.before, if_pos rfl, Check.does_bind] at r0
    obtain ⟨r, q, _, r0, r0', rfl⟩ := r0
    obtain ⟨-, rfl⟩ := Check.does_pure.1 r0'
    rw [List.append_nil] at l0 ⊢
    obtain ⟨⟨o, cost⟩, -, -, y, my, -, shown⟩ := own r0 l0
    obtain ⟨⟨o', cost'⟩, form, li, y', my', uy', sound⟩ := first_sound (part := part.via link) Z good of ls.regular small sample
      (claim := part.tiesClaim fun a data copy => ls.established.choose string a → tied string a data copy)
      (fun a p k l s => (ls.established.choose_spec string fine a p k l s).2)
      (fun st d L => start _ st d L _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (places true)
      (fun st d L => start _ st d L _ (List.mem_cons_of_mem _ List.mem_cons_self)) place' r1 l1
    obtain rfl : y = y' := good.inj my my'
    obtain ⟨quiet, k⟩ := fin form y my uy' li fun nb a copy values b c d => sound nb a copy values b c d (shown nb).1
    refine ⟨⟨o, o', ?_⟩, k⟩
    rw [List.map_append, List.sum_append, Z.weight_silent _ H quiet, add_zero]
    exact add_le_add cost cost'
end side

variable {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard} {goal : protocol.Goal}
  {error : Errors} {S : protocol.RoundByRound extract extract' goal error} {links : protocol.Links} {total : ℝ≥0∞} {h : Hash} {H : Log}

namespace Protocol.RoundByRound.WithLinks
variable (W : S.WithLinks links total) (K : S.Regular)

/-- The first steps by label. -/
def sites (string : List Bytes) (L : Log) (x : Bytes) : List (String × Spot protocol.Name) :=
  (protocol.label, K.batchSpot string L x) :: (W.model.sites S.sampleError string L x ++
    protocol.safeguard.attach.toList.flatMap fun part => (W.safeguard part.1 part.2).sites S.sampleError string L x)

/-- The places of the links' first steps. -/
def linkPlaces (_ : S.WithLinks links total) (x : Bytes) : List Dig :=
  byLabel ((links.model.label, [digAt x ((protocol.model.via links.model).at + 2), digAt x ((protocol.model.via links.model).at + 34)]) ::
    protocol.safeguard.toList.map fun part => (links.safeguard.label, [digAt x ((part.via links.safeguard).at + 2), digAt x ((part.via links.safeguard).at + 34)])) [] x

def places (x : Bytes) : List Dig := K.places x ++ if (K.places x).length ≤ 3 then W.linkPlaces x else []

theorem few (x : Bytes) : (W.places K x).length ≤ 5 := by
  have : (W.linkPlaces x).length ≤ 2 := byLabel_all (p := fun l : List Dig => l.length ≤ 2) (by simp) (by simp) x
  have := K.few x
  unfold places
  split <;> simp <;> omega

def family : Family protocol.Name where
  X := W.places K
  bound := error.round
  start g τ := byLabel (W.sites K (stringAt g protocol.randomString) τ (site τ)) (K.batchSpot (stringAt g protocol.randomString) τ (site τ)) (site τ)
  string g g' e := by
    have : stringAt g protocol.randomString = stringAt g' protocol.randomString :=
      List.map_congr_left fun piece _ => by rw [e _ (use_tagged (by omega) _)]
    simp only [this]

theorem good (k : Game.Good (W.places K) H) : Game.Good K.places H := good_of_sub (fun _ _ m => List.mem_append_left _ m) k

include W in
theorem shortLink : ShortLabel links.model.label := W.model.regular.2.2.2 _ List.mem_cons_self
include W in
theorem shortLink' {part} (e : part ∈ protocol.safeguard) : ShortLabel links.safeguard.label := (W.safeguard part e).regular.2.2.2 _ List.mem_cons_self

theorem start {label st d L a} (m : (label, a) ∈ W.sites K (stringAt (short (fn h)) protocol.randomString) ((firstInput label st, d) :: L) (firstInput label st)) :
    (W.family K).start (short (fn h)) ((firstInput label st, d) :: L) = a := by
  have nd := W.labels
  have flat : ∀ (o : Option (Committed protocol.Name Safeguard)) (f : _ → List String), (o.attach.toList.flatMap fun p => f p.1) = o.toList.flatMap f := by
    rintro (_ | _) f <;> simp
  refine byLabel_at st ?_ ?_ m <;> unfold sites Committed.LinkSound.sites
  · simp only [List.map_cons, List.map_append, List.map_nil, List.map_flatMap, flat protocol.safeguard fun p => [p.label, p.sampleLabel, links.safeguard.label]]
    refine (List.Perm.nodup_iff ?_).1 nd
    exact (List.Perm.swap ..).trans (.cons _ ((List.Perm.swap ..).trans (.cons _ (.swap ..))))
  · have := K.shortModel; have := K.shortSample; have := W.shortLink; have := K.shortBatch
    simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, *]
    exact fun part _ => ⟨(K.safeguard _ part.2).2.2.2 _ (by simp), (K.safeguard _ part.2).2.2.2 _ (by simp), W.shortLink' part.2⟩

theorem link_places {label st ps} (short : ShortLabel label) (ne : label ≠ protocol.label)
    (e : W.linkPlaces (firstInput label st) = ps) : ∀ d ∈ ps, d ∈ W.places K (firstInput label st) := fun d m => by
  have : (K.places (firstInput label st)).length ≤ 3 := by
    unfold Regular.places
    rw [if_neg (c := Starts protocol.label _) fun s => ne (eq_of_starts K.shortBatch short s).symm]
    split_ifs <;> try simp
    cases protocol.safeguard <;> simp
  rw [places, if_pos this, e]
  exact List.mem_append_right _ m

theorem linkPlaces_at {label st ps} (m : (label, ps) ∈ (links.model.label, [digAt (firstInput label st) ((protocol.model.via links.model).at + 2),
      digAt (firstInput label st) ((protocol.model.via links.model).at + 34)]) :: protocol.safeguard.toList.map fun part => (links.safeguard.label,
      [digAt (firstInput label st) ((part.via links.safeguard).at + 2), digAt (firstInput label st) ((part.via links.safeguard).at + 34)])) :
    W.linkPlaces (firstInput label st) = ps := by
  have nd := W.labels
  refine byLabel_at st ?_ ?_ m
  · cases e : protocol.safeguard <;> simp only [e] at nd <;> simp at nd ⊢
    grind
  · simp only [List.forall_mem_cons, List.forall_mem_map, Option.mem_toList]
    exact ⟨W.shortLink, fun part e => W.shortLink' e⟩

/-- **What an accepted batch behind links costs and shows.** -/
theorem batch_sound (good : Game.Good (W.places K) H) (of : Of (fn h) H) (fine : S.Good (stringAt (short (fn h)) protocol.randomString))
    {asked : Bool × Bool} {c c' : Commitment} {setups files : ProofFiles} {root : Bytes} {outcome : protocol.Outcome} {qs : List Bytes}
    (run : Check.Does h (protocol.checkVia links asked (c, c') setups files) (root, outcome) qs) (logged : Logged h H qs) :
    (qs.map ((W.family K).weight (short (fn h)) H)).sum ≤ total ∧
      ((∀ τ, τ <:+ H → ¬ (W.family K).Bad (short (fn h)) τ) → K.Shows H c c' root outcome) := by
  unfold Protocol.checkVia Protocol.checkBatch at run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [K.string_eq, Check.does_bind] at run
  obtain ⟨⟨⟩, p1, _, s1, run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨⟨⟩, p2, _, s2, run, rfl⟩ := run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [show (drawString (protocol.via links asked).randomString).evaluate h = _ from K.string_eq, Check.does_bind] at run
  obtain ⟨model, q1, _, r1, run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨guard, q2, q3, r2, run, rfl⟩ := run
  simp only [logged_append] at logged
  obtain ⟨-, m1, m2, -, l1, l2, l3⟩ := logged
  have nd := W.labels
  obtain ⟨⟨a, a', cost1⟩, k1⟩ := W.model.side (W.family K) good of rfl fine K.model K.sample S.sample.1
    (fun _ _ _ _ _ m => W.start K (List.mem_cons_of_mem _ (List.mem_append_left _ m)))
    (fun
      | false, st => ⟨List.mem_append_left _ (K.model_places st).1, List.mem_append_left _ (K.model_places st).2⟩
      | true, st =>
        have := W.link_places K W.shortLink (fun e => by simp [e] at nd) (W.linkPlaces_at (st := st) List.mem_cons_self)
        ⟨this _ List.mem_cons_self, this _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    (fun st => List.mem_append_left _ (K.model_pointPlace st)) s1 m1 r1 l1
  have k2 : ∀ part ∈ protocol.safeguard, (∃ o o', (p2.map ((W.family K).weight (short (fn h)) H)).sum + (q2.map ((W.family K).weight (short (fn h)) H)).sum ≤
      (S.sampleError + (S.safeguardErrors o).sum) + (S.sampleError + (W.safeguardErrors o').sum)) ∧ LinkForm (W.family K) h H part
        (fun anchor data copy => S.FixesSafeguard (stringAt (short (fn h)) protocol.randomString) data copy (extract' anchor)) c' guard := fun part es => by
    have es' : protocol.safeguard = some part := es
    simp only [Protocol.via, es', Option.map_some] at s2 r2 nd
    exact (W.safeguard part es).side (W.family K) good of rfl fine (K.safeguard part es) K.sample (S.sample.2 part es)
      (fun _ _ _ _ _ m => W.start K (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨part, es⟩, by simpa using es', m⟩))))
      (fun
        | false, st => ⟨List.mem_append_left _ (by rw [show (part.via links.safeguard false).label = part.label from rfl, K.guard_places es' (by simp)]; exact List.mem_cons_self),
            List.mem_append_left _ (by rw [show (part.via links.safeguard false).label = part.label from rfl, K.guard_places es' (by simp)]; exact List.mem_cons_of_mem _ List.mem_cons_self)⟩
        | true, st =>
          have := W.link_places K (W.shortLink' es) (fun e => by simp [e] at nd)
            (W.linkPlaces_at (st := st) (List.mem_cons_of_mem _ (List.mem_map_of_mem (Option.mem_toList.2 es))))
          ⟨this _ List.mem_cons_self, this _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
      (fun st => List.mem_append_left _ (by rw [K.guard_places es' (by simp)]; simp)) s2 m2 r2 l2
  have k0 : protocol.safeguard = none → guard = { statement := List.replicate 96 0, roots := [], data := ([], []) } ∧ q2 = [] ∧ p2 = [] := fun es => by
    simp only [Protocol.via, es, Option.map_none] at s2 r2
    exact ⟨(Check.does_pure.1 r2).1, (Check.does_pure.1 r2).2, (Check.does_pure.1 s2).2⟩
  obtain ⟨⟨o3, cost3⟩, sound⟩ := K.batch_rest (W.family K) good (W.good K good) rfl (fun st d L => W.start K List.mem_cons_self) of fine k1
    (fun part es => (k2 part es).2) (fun es => (k0 es).1) run l3
  obtain ⟨b, b', cost2⟩ : ∃ o o', (p2.map ((W.family K).weight (short (fn h)) H)).sum + (q2.map ((W.family K).weight (short (fn h)) H)).sum ≤
      protocol.safeguard.elim 0 fun _ => (S.sampleError + (S.safeguardErrors o).sum) + (S.sampleError + (W.safeguardErrors o').sum) := by
    cases es : protocol.safeguard with
    | none => exact ⟨[], [], by simp [(k0 es).2]⟩
    | some part => exact (k2 part es).1
  refine ⟨le_trans ?_ (W.sum a a' b b' o3), sound⟩
  simp only [List.map_append, List.sum_append]
  rw [(W.family K).weight_silent _ H Regular.silent_string]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add cost1 cost2) cost3)
  ring

/-- The game of a regular protocol, at the family with links. -/
theorem game {C β γ State ρ : Type} (one two : C → Commitment) {cq pq V : ℕ}
    {committer : Alg (C × State)} {second : State → Alg γ} {third : C → γ → DeterministicOracleAlgorithm β}
    {res : C → QueryLog → γ → β → ρ} {E : Set ρ}
    (hc : committer.QueryBound cq) (hp : ∀ s, (second s).QueryBound pq) (hv : ∀ c v, (third c v).asExperimentStep.QueryBound V)
    (cover : ∀ h c log v H, Game.Good (W.places K) H → Of (fn h) H → Logged h H (asks h (third c v)) →
      S.Good (stringAt (short (fn h)) protocol.randomString) →
      (∀ found, protocol.model.Under H (one c) extract found → protocol.model.extractor extract (one c) log = found) →
      (∀ part ∈ protocol.safeguard, ∀ found, part.Under H (two c) extract' found → part.extractor extract' (two c) log = found) →
      res c log v ((third c v).evaluate h) ∈ E → ((asks h (third c v)).map ((W.family K).weight (short (fn h)) H)).sum ≤ total ∧
        ¬ ∀ τ, τ <:+ H → ¬ (W.family K).Bad (short (fn h)) τ) :
    Prob (committer.withQueryLog.bind fun a => (second a.1.2).bind fun v => (third a.1.1 v).asExperimentStep.bind fun r =>
        .done (res a.1.1 a.2 v r)) E ≤ ({ error with total } : Errors).compiled V (cq + pq) := by
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := (W.family K).fair (((cq + pq : ℕ) : ℝ≥0∞) * error.round + total)
  refine (game₂ one two (W.few K) fair bound {g | ¬ S.Good (stringAt g protocol.randomString)} hc hp hv
    fun h c log v H both fine z => ?_).trans ?_
  · have ended := both _ List.mem_cons_self
    obtain ⟨cost, shown⟩ := cover h c log v H ended.good ended.of ended.logged (not_not.1 fine)
      (fun _ ⟨y, my, uy, e⟩ => (ended.extractor _ extract K.model.1 my (List.mem_append_left _ (K.seven y uy))).trans e)
      (fun part m _ ⟨y, my, uy, e⟩ => ((both (two c) (by simp)).extractor _ extract' (K.safeguard part m).1 my
        (List.mem_append_left _ (K.seven' m y uy))).trans e) z
    have spent := (ended.account _ _ _ ((W.family K).price_le _) (fun _ => (W.family K).price_silent _)
      fun _ => (W.family K).price_le_weight _).trans (add_le_add le_rfl cost)
    by_contra n
    exact shown fun τ s b => n (bad _ _ τ spent s b)
  · have s := (lintegral_string K.pieces fun s => ¬ S.Good s).le.trans S.string
    refine (add_le_add (le_trans (le_of_eq (by congr!)) s) le_rfl).trans (le_of_eq ?_)
    rw [Errors.compiled]; ring

end Protocol.RoundByRound.WithLinks

end FlashProve.Compiler
