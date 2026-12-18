-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueTroupe.lean: several programs on one pair of commitments, with tables that are part of the secrets. As KL/IndexTwoZk and IndexTwoLink, whose lemmas hold for each member. -/
import KL.IndexTwoLink
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Troupe
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal NNRat Classical
open _root_.KL.Guarded (sides planSides tries both renewBoth_uniform)
variable {p : ℕ} [Big p] {I : Type} {C : Troupe p I} {w b n : ℕ} {g ε : ℝ≥0∞}
section
variable {L : PairLinks} {K : I → PairLinks} (first : C.Mode) (blank : C.Secrets) (V : C.Secrets → Prop) (trees : ℕ)
variable (C) in
def openedAtLink (coins : ℕ → SetupCoins) (i : ℕ) := if i = 0 then (Spun.atLink C.S).model.openedOnce (coins 0).tosses else (Spun.atLink C.S).safe.openedOnce (coins 1).tosses
variable (C L K) in
/-- The law of a link's view. It reads the plans alone. -/
def linkLaw (string : List Bytes) (coins : ℕ → SetupCoins) (known : List (Offline ℕ)) : PMF (List (Offline ℕ)) :=
  ((C.S.at string).simulateLinks C.H L (Iop.Proof.bareCoins coins) known).map (List.map markOffline ∘ Iop.Proof.dressAll ((C.atLink L K).laidAll first) coins)
variable (k : C.Steady w b n g ε) (r' : (C.atLink L K).Steady w b n g ε) (links : L.passes C.S.toPair C.H)
include k r' links in
set_option maxHeartbeats 800000 in
theorem Steady.linkView (n w string setup coins r) (shown : ℕ → ℕ → Finset ℕ) (before : (C.dressed first blank V trees).BeforeLink w string setup coins r)
    (small : ∀ i copy, (shown i copy).card ≤ if copy = 0 then 0 else C.H.opens * C.H.serves) : let honest := C.dressed first blank V trees; let later := C.later' L first blank V trees
    let cut (places : ℕ → ℕ → Finset ℕ) (files : List (Offline ℕ)) := files.zipIdx.map fun (one, i) => one.at (places i)
    let known := cut (fun i copy => if copy = 0 then C.openedAtLink coins i else ∅) (honest.offline first w string setup r)
    Dominated (lawOf later.draw) (fun fresh => (honest.afterLink later n fresh).KeptOffline first w string coins r)
      (fun fresh => cut shown ((honest.afterLink later n fresh).offline first w string coins r)) ((C.linkLaw L K first string coins known).map (cut shown)) := by
  have yes' : (Spun.atLink C.S).passes := r'.one.base.1.passes
  obtain ⟨plans', each⟩ := of_decide_eq_true links
  have apart := k.setApart first blank (Valid := V)
  have apart' := r'.setApart first blank (Valid := V)
  let opened := C.openedAtLink
  let g coins := List.map markOffline ∘ Iop.Proof.dressAll ((C.atLink L K).laidAll first) coins
  intro _ _ cut known
  have k : known = _ := congrArg (cut fun i copy => if copy = 0 then opened coins i else ∅)
    ((offline_ofUnsalted (C.clad first blank V) trees (2 ^ 35) first w string setup r).trans (Iop.Proof.offline_dress apart first w string setup r.1))
  have answer : System.answerIn known = C.S.model.scheme.answer string w.1 (C.S.model.tailOf _ r.1.1 0) (digestBytes (coins 0).point) := by
    rw [k, (before.same 0).2]
    exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes (setup 0).root) (length_digestBytes (setup 0).point)).2
  have answer' : System.answerIn known.tail = (C.S.at string).safe.scheme.answer string (C.W.load string w).2 (C.S.safe.tailOf _ r.1.2 0) (digestBytes (coins 1).point) := by
    rw [k, (before.same 1).2]
    exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes (setup 1).root) (length_digestBytes (setup 1).point)).2
  obtain ⟨a, ea, ha⟩ := (Spun.atLink C.S).model.link_view ((Spun.atLink C.S).plansOf (C.S.after C.H L) false) (C.W.atLink C.S).model (sides yes').1 (planSides (S := (Spun.atLink C.S)) plans').1 (each false).2 w.1 (r'.one.once.1 _).1 given string (Iop.Proof.bareCoins coins 0) r.1.1
    (System.tableIn known) (shown 0) (small 0) fun place mem => by
      rw [k]
      change (if place ∈ (Spun.atLink C.S).model.openedOnce (coins 0).tosses then if 0 ≤ 1 ∧ place < C.S.code.n then _ else [] else []) = _
      erw [if_pos mem]
      exact ite_congr (by simp; rfl) (fun _ => rfl) fun _ => rfl
  obtain ⟨b, eb, hb⟩ := ((Spun.atLink C.S).at string).safe.link_view ((Spun.atLink C.S).plansOf (C.S.after C.H L) true) ((C.W.atLink C.S).safe string) (sides yes').2 (planSides (S := (Spun.atLink C.S)) plans').2 (each true).2 (C.W.load string w).2 ((r'.1 string w).once.2 _).1 guardWord string (Iop.Proof.bareCoins coins 1) r.1.2
    (System.tableIn known.tail) (shown 1) (small 1) fun place mem => by
      rw [k]
      change (if place ∈ (Spun.atLink C.S).safe.openedOnce (coins 1).tosses then if 0 ≤ 1 ∧ place < C.S.guard.code.n then _ else [] else []) = _
      erw [if_pos mem]
      exact ite_congr (by simp; rfl) (fun _ => rfl) fun _ => rfl
  have law : (C.S.at string).simulateLinks C.H L (Iop.Proof.bareCoins coins) known = (PMF.uniformOfFintype (C.S.Both C.H)).map fun t => [a t.1, b t.2] := by
    refine (congrArg₂ (fun u v : PMF (List (Iop.Offline ℕ)) => u.bind fun a => v.map (a ++ ·)) (answer ▸ ea) (answer' ▸ eb)).trans ?_
    simp only [uniform_pair, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    rfl
  let honest := ((C.atLink L K).customs first blank V).honest
  let cut₀ (l : List (Iop.Offline ℕ)) := l.zipIdx.map fun (one, i) => one.at (shown i)
  have base : Dominated (PMF.uniformOfFintype (C.S.Both C.H)) (fun t => honest.KeptOffline first w string (Iop.Proof.bareCoins coins) (C.S.renewBoth C.H r.1 t))
      (fun t => cut₀ (honest.offline first w string (Iop.Proof.bareCoins coins) (C.S.renewBoth C.H r.1 t))) (((C.S.at string).simulateLinks C.H L (Iop.Proof.bareCoins coins) known).map cut₀) :=
    dominated_seeds law.symm fun t kept => congrArg₂ (fun u v => [u, v]) (ha t.1 (kept (_, 0) (.head _))) (hb t.2 (kept (_, 1) (.tail _ (.head _))))
  have comm (x) : cut shown (g coins x) = g coins (cut₀ x) := (cut_mark shown _).trans (congrArg _ (Iop.Proof.cut_dressAll ..))
  have := System.dominated_comm (law' := lawOf (CodeToy.uniform (C.S.Both C.H))) (CodeToy.map_uniform _) base comm
  refine fun seen => le_trans (Iop.Proof.event_mono fun f _ m => ?_) ((dominated_withSalts (trees := trees) (leaves := 2 ^ 35) (first := 32) (fun _ => rfl) fun _ => rfl).2 this seen)
  have kept := C.kept_linked L K first blank V trees n first w string coins (r, f) m.1
  rw [kept_ofUnsalted] at kept
  refine ⟨(Iop.Proof.kept_dress apart' ..).1 kept, .trans ?_ m.2⟩
  exact (comm _).symm.trans (congrArg (cut shown) ((C.offline_linked L K first blank V trees n first w string coins (r, f)).trans (congrArg (List.map markOffline)
    ((offline_ofUnsalted ((C.atLink L K).clad first blank V) trees (2 ^ 35) first w string coins (C.S.both C.H (r, f))).trans (Iop.Proof.offline_dress apart' first w string coins _)))).symm)
theorem linkLeaves (yes' : (Spun.atLink C.S).passes) (n w string coins r fresh i position) :
    (((((C.dressed first blank V trees).afterLink (C.later' L first blank V trees) n fresh).held first w string coins r)[i]?).map (Held.play (Name := ℕ) · (coins i).tosses)).bind (Play.part · position) = none := by
  refine (congrArg (fun l : List (Held ℕ) => (l[i]?.map (Held.play · (coins i).tosses)).bind (Play.part · position)) (C.held_linked L first blank V trees n first w string coins (r, fresh))).trans ?_
  have key (R : System p) (P V w t c answer s) (x : Held ℕ) (y : R.accepts) (e : x.attempts = tries R P V w c t) (a : x.anchor.1 = given) (b : x.sealed.1 = dom)
      (d : (x.sealed.2.2 0).2 = digestBytes c.root ++ digestBytes c.point ++ answer) : ((markHeld (Held.salted x s)).play c.tosses).part position = none :=
    have d : Iop.Proof.Dressed R.schemeLayout c x ⟨Iop.Proof.bareWord x.anchor, fun n => Iop.Proof.bareWord (x.copy n), x.copies, answer, R.attemptOnce P V false w t false (digestBytes c.point)⟩ :=
      ⟨rfl, fun _ => rfl, rfl, b, d, ⟨_, by rw [e]; rfl, .self⟩, fun k => absurd (k.trans a) (show dom ≠ given by decide),
        (R.once_follows P V y w t false _).avoids ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩, fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj⟩
    (congrFun (Held.play_salted x s c.tosses).leaves.1 position).trans ((congrFun (Iop.Proof.leaves_alike (d.play _)).1 position).trans (part_salted R _ _ _ _))
  rcases i with _ | _ | i
  exacts [key (Spun.atLink C.S).model _ _ _ _ _ _ _ _ (sides yes').1 rfl rfl rfl rfl, key ((Spun.atLink C.S).at string).safe _ _ _ _ _ _ _ _ (sides yes').2 rfl rfl rfl rfl, rfl]
end

variable (C) in
/-- Secrets that come with their tables. Of C the programs, plans and seats are read. -/
structure Band (X : Type) where
  W : X → Spun.Witnesses C.S
  tables : X → List Bytes → C.Mode → C.Secrets → Texts → Leaves (ZMod p)
  verdict : X → C.Mode → C.Secrets → Texts → ℕ → ℕ
  secret : X → C.Secrets
  blank : X
  Valid : X → Prop
variable (C) in
/-- C with other tables. -/
abbrev taking (W : Spun.Witnesses C.S) (tables : List Bytes → C.Mode → C.Secrets → Texts → Leaves (ZMod p)) (verdict : C.Mode → C.Secrets → Texts → ℕ → ℕ) : Troupe p I := { C with W, tables, verdict }
variable (C) in
/-- C at x (true), and other tables at the simulator's secrets (false). -/
abbrev duo (x : C.Secrets) (W : Spun.Witnesses C.S) (tables : List Bytes → C.Mode → C.Secrets → Texts → Leaves (ZMod p)) (verdict : C.Mode → C.Secrets → Texts → ℕ → ℕ) (blank : C.Secrets) : C.Band Bool := ⟨(bif · then C.W else W), (bif · then C.tables else tables), (bif · then C.verdict else verdict), (bif · then x else blank), false, (· = true)⟩
namespace Band
variable {X : Type} (B : C.Band X) (L : PairLinks) (K : I → PairLinks) (first : C.Mode) (trees number : ℕ)
abbrev member (y : X) : Troupe p I := C.taking (B.W y) (B.tables y) (B.verdict y)
def honest : Iop.Honest (T := C.kinds (C.S.Both C.H)) C.strings.at X (fun _ => C.S.Reel C.H) ℕ :=
  let one y := ((B.member y).customs first (B.secret y) fun _ => True).honest
  { one B.blank with
    committers m y := (one y).committers m (B.secret y), prover m y := (one y).prover m (B.secret y), slot _ i := i
    relation y := (one y).relation (B.secret y), reports y := (one y).reports (B.secret y), Valid := B.Valid, blank := B.blank }
def tells (y : X) := (B.member y).tells (B.secret y)
def even : (B.honest first).Draws := ⟨CodeToy.uniform (C.S.Both C.H), fun _ => CodeToy.uniform (C.S.Reel C.H), CodeToy.map_uniform _, fun _ => CodeToy.map_uniform _⟩
abbrev clad := (B.honest first).dress C.laidAll (B.even first)
/-- The compiled honest side. -/
abbrev dressed := (B.honest first).laidOut C.laidAll (B.even first) trees (2 ^ 35)
abbrev atLink : (C.atLink L K).Band X := ⟨fun y => (B.W y).atLink C.S, B.tables, B.verdict, B.secret, B.blank, B.Valid⟩
def laterIn (layout layout' : Iop.SchemeLayout ℕ) : LinkStrategies (T := C.dressedTypes) C.firstAt X fun _ => C.S.Reel C.H × Salts :=
  let one y := (B.member y).laterIn L first (B.secret y) (fun _ => True) trees layout layout'
  { links := (one B.blank).links, Fresh := C.S.Both C.H × Salts, draw := withSalts (CodeToy.uniform (C.S.Both C.H)) trees (2 ^ 35) 32
    provers m y := (one y).provers m (B.secret y), strategy m y := (one y).strategy m (B.secret y) }
/-- The links. -/
abbrev later := B.laterIn L first trees C.S.model.schemeLayout C.S.guardLayout
abbrev later' := B.laterIn L first trees (Spun.atLink C.S).model.schemeLayout (Spun.atLink C.S).guardLayout
theorem later_eq : B.later L first trees = B.later' L first trees := by
  have a : C.S.model.schemeLayout.proof true = (Spun.atLink C.S).model.schemeLayout.proof true := funext fun s => by
    show C.S.model.layoutOf false _ = (Spun.atLink C.S).model.layoutOf false _
    unfold System.layoutOf; erw [C.S.side_layout false s]; rfl
  have b : C.S.guardLayout.proof true = (Spun.atLink C.S).guardLayout.proof true := funext fun s => by
    show C.S.safe.layoutOf false _ = (Spun.atLink C.S).safe.layoutOf false _
    unfold System.layoutOf; erw [C.S.side_layout true s]; rfl
  simp only [later, later', laterIn, Troupe.laterIn, Iop.LinkProver.laidOut, a, b]; rfl
/-- All members are steady. -/
def Steady (w b n : ℕ) (g ε : ℝ≥0∞) : Prop := ∀ y, (B.member y).Steady w b n g ε
/-- Valid secrets meet the debts of admitted batches with their tables, the simulator's those of empty ones. -/
def Met (admits : C.Mode → List ClientRequest → Prop) : Prop := ∀ y m requests, B.Valid y ∧ admits m requests ∨ y = B.blank ∧ requests = [] → (B.member y).Met (B.secret y) m requests
abbrev down {T} (a : Iop.Before T X) : Iop.Before T C.Secrets := ⟨B.secret a.secrets, a.string, a.batch, a.coins, a.randomness⟩
abbrev down' {T} (a : Before T X) : Before T C.Secrets := ⟨B.secret a.secrets, a.string, a.batch, a.coins, a.randomness⟩
abbrev asOnce := (B.atLink L K).dressed first trees
abbrev linkedSide := (B.dressed first trees).atLink (B.later' L first trees) number
abbrev linkPart (mode : C.Mode) : Committed ℕ C.S.model.Weights × Option (Committed ℕ C.S.Bare) := let P := (B.later' L first trees).after mode; (P.model, P.safeguard)
def side₁ : Honest (T := C.linkTypes) (upon (T := C.dressedTypes) (Q := C.firstAt) (B.linkPart L first trees)) X (fun _ => C.S.Reel C.H × Salts) ℕ := B.linkedSide L first trees number
def side₂ : Honest (T := C.linkTypes) (upon (T := C.dressedTypes) (Q := C.onceAt L K) (B.linkPart L first trees)) X (fun _ => C.S.Reel C.H × Salts) ℕ := B.side₁ L first trees number
theorem linked_eq : B.side₂ L K first trees number = relink (T := C.dressedTypes) (B.asOnce L K first trees) (B.linkPart L first trees)
    (B.side₂ L K first trees number).sample (B.side₂ L K first trees number).committers (C.S.both C.H) :=
  relink_of (T := C.dressedTypes) (Q := C.onceAt L K) (B := B.asOnce L K first trees) (B.side₂ L K first trees number) (C.S.both C.H) rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) rfl
    fun m y r t q => by exact (B.member y).linked_strategy L K first (B.secret y) (fun _ => True) trees number m (B.secret y) r t q
theorem held_relink (mode y string coins r) : (relink (T := C.dressedTypes) (B.asOnce L K first trees) (B.linkPart L first trees)
    (B.side₂ L K first trees number).sample (B.side₂ L K first trees number).committers (C.S.both C.H)).held mode y string coins r =
    ((B.asOnce L K first trees).held mode y string coins (C.S.both C.H r)).map markHeld :=
  (B.member y).held_relink L K first (B.secret y) (fun _ => True) trees number mode (B.secret y) string coins r
theorem both_law : (lawOf (B.side₂ L K first trees number).sample).map (C.S.both C.H) = lawOf (B.asOnce L K first trees).sample := C.both_law L K first (B.secret B.blank) (fun _ => True) trees number

variable {B L K} {admits : C.Mode → List ClientRequest → Prop} (r : B.Steady w b n g ε)
include r
set_option maxHeartbeats 800000 in
open Compiler.Proof _root_.KL.Guarded in
/-- **One pair of simulators for all tables.** -/
def Steady.hides (met : B.Met admits) : (B.honest first).Hides B.tells admits C.H.opens C.H.serves C.H.spare ε where
  offline string coins := (C.S.at string).simulateStart C.H coins
  places m _ tosses i := (C.room m.1).openedOf tosses (if i = 0 then given else guardWord)
  online m string tosses _ := ((C.fed string).at m.1).simulateBoth (C.plan m.1).view C.H.size m.2 tosses
  abort _ := ε
  commitments y string coins places _ few := by
    let x := B.secret y
    intro cut
    have k := (r y).1 string x
    obtain ⟨a, ea, ha⟩ := System.once_view (B.W y).model (Guarded.sides k.base.1.passes).1 k.sides.1 x.1 (k.once.1 _).1 given string (coins 0) (places 0) (few 0)
    obtain ⟨b, eb, hb⟩ := System.once_view ((B.W y).safe string) (Guarded.sides k.base.1.passes).2 k.sides.2 ((B.W y).load string x).2 (k.once.2 _).1 guardWord string (coins 1) (places 1) (few 1)
    have : (C.S.at string).simulateStart C.H coins = (PMF.uniformOfFintype (C.S.Both C.H)).map fun t => [a t.1, b t.2] := by
      refine (congrArg₂ (fun u v : PMF (List (Iop.Offline ℕ)) => u.bind fun a => v.map (a ++ ·)) ea eb).trans ?_
      simp only [uniform_pair, PMF.bind_map, PMF.map_bind, PMF.map_comp]
      rfl
    refine dominated_seeds this.symm fun t kept => ?_
    exact congrArg₂ (fun u v => [u, v]) (ha t.1 (kept (_, 0) List.mem_cons_self)) (hb t.2 (kept (_, 1) (List.mem_cons_of_mem _ List.mem_cons_self)))
  batch before tosses _ := by
    obtain ⟨seeds, even, core⟩ := ((r before.secrets).1 before.string (B.secret before.secrets)).view first (ahead (C := B.member before.secrets) (B.down before)).secrets (Valid := fun _ => True) (ahead (C := B.member before.secrets) (B.down before)) tosses
    refine dominated_copy (even := even) fun t kept => ?_
    obtain ⟨moves, result, -⟩ := core t kept
    exact congrArg₂ (fun m r => (1, (([0, 0] : Bytes), m, r), _)) moves.symm result.symm
  few m _ tosses i := (((C.room m.1).openedOf_le tosses _).trans ((of_decide_eq_true ((r B.blank).one.plans m.1).1).2.2.1 _ (by split <;> simp [Pair.begin]))).trans ((r B.blank).one.small.2 _).2.2.2
  masks before tosses runs _ t _ kept := by
    obtain ⟨seeds, -, core⟩ := ((r before.secrets).1 before.string (B.secret before.secrets)).view first (ahead (C := B.member before.secrets) (B.down before)).secrets (Valid := fun _ => True) (ahead (C := B.member before.secrets) (B.down before)) tosses
    obtain ⟨-, result, served⟩ := core t kept
    have yes : (C.room before.batch.mode.1).passes := ((r before.secrets).one.each before.batch.mode.1).passes
    have plans : (C.plan before.batch.mode.1).passes (C.room before.batch.mode.1).toPair := ((r before.secrets).one.plans before.batch.mode.1).1
    rw [Guarded.Served] at served
    erw [(r before.secrets).entry_at before.string before.batch.mode (B.secret before.secrets)] at served
    erw [result]
    refine ⟨fun member mem => ?_, fun _ slot (lt : slot < (C.room before.batch.mode.1).slots) => ?_⟩
    · have found := List.mem_zipIdx_iff_getElem?.1 mem
      have lt : member.2 < (C.room before.batch.mode.1).slots := by
        have := (List.getElem?_eq_some_iff.1 found).1
        have : _ ≤ (C.room before.batch.mode.1).slots := (met before.secrets _ _ (runs.1.imp_right (And.imp_right (congrArg _))) []).1
        rw [List.length_map] at this; omega
      have text : (before.batch.members.map fun member => (member.1.prompt, member.1.output)).getD member.2 ([], []) = (member.1.1.prompt, member.1.1.output) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, found]; rfl
      refine ⟨lt, fun _ h => ne_of_lt h, fun rel => ⟨congrArg Prod.fst text, congrArg Prod.snd text, ?_⟩⟩
      obtain ⟨mine, input⟩ : ∃ mine, (C.room before.batch.mode.1).input before.batch.mode.2 member.2 member.1.1.prompt member.1.1.output = some mine := Option.isSome_iff_exists.1 (rel.2.2 _ lt)
      have := (served _ lt).1
      change _ → (C.room before.batch.mode.1).client .. = true at this
      change ((C.room before.batch.mode.1).input _ member.2 _ _).map _ = some (((B.member before.secrets).entry _ _ t _ member.2).masks, _)
      simp only [entry, Guarded.entry, text, client, input] at this ⊢
      exact congrArg (fun x => some (x, List.replicate 20 0)) (Guarded.unsealed_eq _ _ yes plans (of_decide_eq_true (this rel)).2)
    · have pass := List.find?_some (served _ lt).2
      refine (Guarded.unsealed_eq _ _ yes plans pass).symm.trans (congrArg (fun v => (C.room before.batch.mode.1).unsealed (C.plan before.batch.mode.1) _ ((C.room before.batch.mode.1).reading before.batch.mode.2 slot v)) ?_)
      show B.verdict before.secrets .. = Option.getD (((B.member before.secrets).reports _ _ _)[slot]?.bind some) 0
      simp [reports, lt, System.texts, comp_def]
  rare := by rw [Compiler.mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  abortOffline y string coins _ := by
    let x := B.secret y
    have k := (r y).1 string x
    obtain ⟨certs, tails, h, le⟩ := k.base.2
    obtain ⟨once, -⟩ := of_decide_eq_true h.hopes
    have a := Guarded.sides k.base.1.passes; have b := k.sides; have one := k.base.1.settled; have c : C.S.model.OneSetting := ⟨one.1.1, nofun⟩
    refine ((ENNReal.tsum_le_tsum fun drawn => mul_le_mul_right (add_le_add ?_ ((add_zero _).trans_le ?_)) _).trans ((mean_pair _ _).trans_le ((add_le_add
      (tails.tails.mean false ((B.W y).model.branch x.1) fun _ => le_rfl) ((tails.side true).mean false (((B.W y).safe string).branch ((B.W y).load string x).2) fun _ => le_rfl)).trans_eq (up_add _ _).symm))).trans le
    · obtain ⟨q, t, -⟩ := System.cp_core_once (ω := (B.W y).model.once x.1) (w := x.1) a.1 b.1 drawn.1 (digestBytes (coins 0).1) false
      exact (System.once_dropped a.1 b.1 c k.once.1 _ _ _).trans
        (System.tails_run (b := false) (tails := tails.side false) a.1 b.1 (k.once.1 _).1 h.overflow (once false) c.1 q t rfl fun P sub _ => (k.once.1 _).2.1.sub sub)
    · obtain ⟨q, t, -⟩ := System.cp_core_once (S := (C.S.at string).safe) (ω := ((B.W y).safe string).once ((B.W y).load string x).2) (w := ((B.W y).load string x).2) a.2 b.2 drawn.2 (digestBytes (coins 1).1) false
      exact (System.once_dropped (S := (C.S.at string).safe) a.2 b.2 one.2 k.once.2 _ _ _).trans
        (System.tails_run (S := (C.S.at string).safe) a.2 b.2 (k.once.2 _).1 h.overflow (once true) one.2.1 q t rfl fun P sub _ => (k.once.2 _).2.1.sub sub)
  abortOnline before runs := by
    obtain ⟨y, string, batch, coins, drawn⟩ := before
    let x := B.secret y
    have k := (r y).1 string x
    obtain ⟨plans, -, certs, tails, ok, far, le⟩ := k.plans batch.mode.1
    have c := k.each batch.mode.1; have := c.fed; have yes := Guarded.sides k.base.1.passes; have one := k.base.1.settled
    have fit := met y _ _ (by exact (runs.1.imp_right fun h => ⟨h.1, congrArg (List.map Prod.fst) h.2⟩ : _ ∨ _ ∧ batch.members.map (·.1) = [])) string
    refine ((tails.tails.mean true ((B.W y).model.branch x.1) fun tape => ?_).trans (up_mono le_self_add)).trans le
    have key (a a') (e : (((B.member y).crew string x).at batch.mode.1).Indexed (C.plan _) ((B.W y).load string x) drawn a a') := (CpEnds.dropped (ends_at c.passes plans c.settled (k.branch _ _) tape false fit e)).trans
      (Guarded.hazard_at _ _ _ c.passes plans ok c.settled far (k.branch _ _) fit tape e)
    rw [System.texts, List.map_map] at key
    exact key _ _ ⟨(System.once_index yes.1 k.sides.1 ⟨one.1.1, nofun⟩ k.once.1 _ _ _ _ _).2, (System.once_index yes.2 k.sides.2 one.2 k.once.2 _ _ _ _ _).2⟩
theorem Steady.noGuess : (B.honest first).LeavesUnguessable C.laidAll admits g := have a y := (r y).noGuess first (B.secret y) (Valid := fun _ => True) (admits := fun _ _ => True)
  ⟨fun y s c k => (a y).1 _ s c ⟨.inl trivial, k.2⟩, fun u t k => (a u.secrets).2 (B.down u) t ⟨.inl ⟨trivial, trivial⟩, k.2⟩⟩
theorem Steady.cladSmall : (B.clad first).Small admits ⟨2 * w + 1, 4 * w + 2, w, n, C.S.toPair.sizes.start, b⟩ := have a y := (r y).cladSmall first (B.secret y) (Valid := fun _ => True) (admits := fun _ _ => True)
  ⟨(a B.blank).draws, fun _ _ _ => rfl, (a B.blank).slots, fun y s c k => (a y).offline _ s c ⟨.inl trivial, k.2⟩, fun u k => (a u.secrets).online (B.down' u) ⟨.inl ⟨trivial, trivial⟩, k.2⟩⟩
theorem Steady.cladWithin {trees} (wide : w + n + 2 ≤ trees) : (B.clad first).Within trees (2 ^ 35) := have a y := (r y).cladWithin first (B.secret y) (Valid := fun _ => True) wide
  ⟨(a B.blank).two, fun y => (a y).offline _, fun m y => (a y).online m _⟩
theorem Steady.setApart : (B.honest first).Apart C.laidAll := have a y := (r y).setApart first (B.secret y) (Valid := fun _ => True)
  ⟨(a B.blank).1, (a B.blank).2, (a B.blank).3, fun m y => (a y).4 m _⟩
theorem Steady.laidHides (met : B.Met admits) (wide : w + n + 2 ≤ trees) {start} (le : C.S.toPair.sizes.start ≤ start) :
    (∃ h : (B.dressed first trees).Hides B.tells admits ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩, h.abort = fun _ => ε) ∧ (B.dressed first trees).Form admits ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ :=
  Iop.Proof.laidOutHidesAndForm (bounds := ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩) (r.hides first met) (r.noGuess first) (r.setApart first)
    (small_mono (r.cladSmall first) ⟨le_rfl, le_rfl, le_rfl, le_rfl, le, le_rfl⟩) (r.cladWithin first wide)
variable (r' : (B.atLink L K).Steady w b n g ε) (links : L.passes C.S.toPair C.H)
include r'
theorem Steady.formLinks (wide : w + n + 2 ≤ trees) {start} (le : (Spun.atLink C.S).toPair.sizes.start ≤ start) (count) :
    (B.dressed first trees).FormLinks (B.later' L first trees) count admits ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ :=
  have a y := (B.member y).formLinks L K first (B.secret y) (fun _ => True) trees (r y).one.base.1.passes (r' y).one.base.1.passes (sizes := ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩) (admits := fun _ _ => True) count
    ((r y).cladWithin first _ wide) ((r' y).cladWithin first _ wide) le (form_ofUnsalted (small_mono ((r' y).cladSmall first _) ⟨le_rfl, le_rfl, le_rfl, le_rfl, le, le_rfl⟩) ((r' y).cladWithin first _ wide))
  { after := fun i u => have f y := (a y).after i u
      { draws := (f B.blank).draws, oneRelease := fun _ _ _ => rfl, slots := (f B.blank).slots, offline := fun y s c k => (f y).offline _ s c ⟨.inl trivial, k.2⟩
        online := fun v k => (f v.secrets).online (B.down' v) ⟨.inl ⟨trivial, trivial⟩, k.2⟩, saltsOffline := fun y => (f y).saltsOffline _, saltsOnline := fun m y => (f y).saltsOnline m _ }
    saltsBefore := fun y => (a y).saltsBefore _
    saltsOfLink := fun i u y => (a y).saltsOfLink i u _ }
include links
theorem Steady.hidesLinks {bounds} (e : bounds = ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩) (h : (B.dressed first trees).Hides B.tells admits bounds)
    (h' : (B.asOnce L K first trees).Hides B.tells admits { bounds with spare := 0 }) (le : h'.abort ≤ h.abort) (count) :
    Nonempty ((B.dressed first trees).HidesLinks (B.later' L first trees) h count L.opens) := by
  obtain ⟨-, each⟩ := of_decide_eq_true links
  have after (n) : ∃ k : (B.linkedSide L first trees n).Hides B.tells admits { bounds with spare := 0 }, k.abort = h'.abort := by
    refine (show ∃ k : (B.side₁ L first trees n).Hides B.tells admits _, k.abort = h'.abort from
      show ∃ k : (B.side₂ L K first trees n).Hides B.tells admits _, k.abort = h'.abort from ?_)
    rw [linked_eq]
    exact relink_hides (B.both_law L K first trees n) (B.held_relink L K first trees n) (fun _ => Eq.trans (b := 1) rfl rfl) h' fun _ _ => rfl
  choose after same using after
  subst e
  exact ⟨{
    after := fun n _ => after n
    abort := fun n _ => (same n).le.trans le
    places := fun _ _ => C.openedAtLink
    few := fun _ _ coins i => by unfold openedAtLink; split; exacts [((Spun.atLink C.S).model.openedOnce_le _).trans (each false).1, ((Spun.atLink C.S).safe.openedOnce_le _).trans (each true).1]
    law := fun _ => C.linkLaw L K first
    link := fun n _ y string setup coins u shown before small => Troupe.Steady.linkView (C := B.member y) first (B.secret y) (fun _ => True) trees (r y) (r' y) links n _ string setup coins u shown ⟨⟨.inl trivial, before.1.2⟩, before.2, before.3, before.4⟩ small
    leaves := fun n _ y string setup coins u before => unguessable_none fun fresh (i, position) => linkLeaves (C := B.member y) first (B.secret y) (fun _ => True) trees (r' y).one.base.1.passes n _ string coins u fresh i position }⟩
omit r r' links
variable (B L)
theorem linkingService_eq (y first' blank V) : (B.dressed first trees).linkingService (B.later L first trees) y = ((B.member y).dressed first' blank V trees).linkingService ((B.member y).later L first' blank V trees) (B.secret y) := rfl
theorem linkingSimulator_eq (V table) : (B.dressed first trees).linkingSimulator (B.later L first trees) table =
    ((B.member B.blank).dressed first (B.secret B.blank) V trees).linkingSimulator ((B.member B.blank).later L first (B.secret B.blank) V trees) table := rfl
end Band
end KL.Troupe
