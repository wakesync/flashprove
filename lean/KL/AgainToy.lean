-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainToy.lean: KL/KitsToy, where the draw holds more than the serving try's, and the proofs tell something of it. -/
import KL.KitsToy
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
section
variable {α β γ : Type} [Countable γ] (τ : Tosses) (a b : ℕ) (y : β)
section
variable (w : γ)
/-- What the moves show but for the given trees. -/
def retelling (moves : List (Move ℕ)) : List (Move ℕ) := [.message (spelt (w, skeleton a b moves [])), .answer [] [] false []] ++ moves.flatMap (ownMove a b)
theorem retelling_le (l : List (Move ℕ)) : (retelling a b w l).length ≤ l.length + 2 := by
  refine Nat.add_le_add_right (?_ : (l.flatMap (ownMove a b)).length ≤ _) 2
  induction l with
  | nil => rfl
  | cons y _ ih => cases y <;> simp only [List.flatMap_cons, ownMove, List.length_append, List.length_cons, List.length_nil] <;> omega
end
variable (w : γ) {s : Strategy ℕ (α × Bool)} {A B : TreeShape × Leaves} {shapes moves once} (neat : Neat s none [(a, A.1), (b, B.1)] shapes moves once)
include neat in
theorem telling_form : let p := s.play τ [(a, A), (b, B)] [] []; let g := telling (spelt (w, skeleton a b p.moves [])) (trail τ a b y s 0)
    g.dropped = 0 ∧ g.Sends shapes ∧ g.EvenLeaves ∧ (∀ C D, g.Regular [(a, C), (b, D)] 0) ∧ (∀ t trees file, Few (g.run t trees file) (once + 1) Any) ∧
    (∀ τ' C D l, g.play τ' [(a, C), (b, D)] l [] = ⟨l ++ retelling a b w p.moves, (y, true), p.sent⟩) ∧ ∀ h (σ : ℕ × ℕ → Bytes) t T T' file, (∀ i, (σ i).length = 32) →
      ((g.salted σ).run t [(a, T), (b, T')] file).evaluate h = (file ++ code (w, (steps τ a b (s.salted σ) 0 []).evaluate h), y, true) := by
  have facts := along_facts (τ := τ) A B s [] [] 0 neat.regular nofun
  simp only [List.nil_append, exists_eq_left'] at facts
  obtain ⟨p, q, r, u, v, w', x⟩ := trail_form τ a b y s 0
  refine ⟨p, q _ neat.sends, r neat.even, fun C D => ⟨nofun, ?_⟩, few_telling fun t trees file e => w' _ _ _ _ _ _ ((few_along τ a b s 0 once ⟨[], 0, []⟩ [] [] (neat.asks ..)).2 t trees file e), fun τ' C D l => ?_, fun h σ t T T' file long => ?_⟩
  · simp only [ite_self, Bool.false_eq_true, if_false]; exact x [] _ _ _ _ _ neat.regular
  · refine (u ..).trans ?_
    erw [facts.2.1]; simp [retelling]
  obtain ⟨e, e'⟩ := facts.2.2.2 h σ [] long .nil
  simp only [telling, Strategy.salted, Strategy.run, evaluate_bind]
  refine (v h σ _ [] ..).trans ?_
  erw [e']
  simp only [code, List.filterMap_nil, List.flatMap_nil, List.append_nil, List.append_assoc]
  erw [e]; rfl
end
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail]
/-- A wider draw, of which the first part serves; what more it must keep, and what the proofs tell of it. -/
structure Many (A : Life Report Tail) extends Fixed A where
  (R α : Type)
  [few : Countable α]
  draw : RA R
  first : R → A.T.Randomness
  More : Bool → R → List Bytes → Prop
  tell : Bool → Bool → R → List Bytes → α
attribute [instance] Many.few
namespace Many
variable {A : Life Report Tail} (F : Many A)
abbrev held (b c o s) := A.held c (F.secret b) (F.tails b c s) (F.first o) s (F.coins c)
def Keeps (b : Bool) (o : F.R) (s : List Bytes) : Prop := (∀ c, ((F.held b c o s).play (F.τ c)).result.2) ∧ F.More b o s
def tries (b c : Bool) (o : F.R) (s : List Bytes) : Attempts ℕ (Bytes × (ℕ → Bytes)) := fun second => let P := A.part c; let y := F.held b c o s; let p := y.play (F.τ c)
  Prod.map id (Kits.opening P.anchor.1 P.sealName) <| if second = false ∧ F.Keeps b o s then ((y.attempts false).1, telling (spelt (F.tell b c o s, skeleton P.anchor.1 P.sealName p.moves [])) (trail (F.τ c) P.anchor.1 P.sealName p.result.1 (y.attempts false).2 0))
  else ([0, 0], .done ((List.replicate P.indexLength 0, fun _ => []), second || c))
def prover (b c : Bool) (o : F.R) : (toy (A.part c)).Prover := ⟨(), (), fun s _ place => ([], A.copy c (F.secret b) (F.first o) s place), fun s _ _ => F.tries b c o s⟩
abbrev types : ServiceTypes := { A.T with Weights := Unit, Randomness := F.R }
abbrev protocol (_ : Many A) (m : A.T.Mode) : Protocol Unit Unit A.Verdict := on (A.Q m) (A.rounds m) A.pieces (toy (A.part false)) (toy (A.part true))
def carry {m} (q : (on (A.Q m) (A.rounds m) A.pieces A.model A.guard).Prover) : (F.protocol m).Prover := ⟨q.copy, q.free, q.seat, q.attempts⟩
def bare : Honest (T := F.types) F.protocol Bool A.Tape Report where
  committers _ b o := ⟨F.prover b false o, fun _ e => Option.some.inj e ▸ F.prover b true o⟩
  strategy m b o t texts := F.carry (A.bare.strategy m (F.secret b) (F.first o) t texts)
  slot := A.bare.slot
  seededTape := A.bare.seededTape
  sample := F.draw
  first := A.bare.first
  relation b := A.bare.relation (F.secret b)
  reports b := A.bare.reports (F.secret b)
  verdictOf := A.bare.verdictOf
  Valid b := b = false
  blank := true
  masks := A.bare.masks
  verdictMasks := A.bare.verdictMasks
def back (v : Before F.types Bool) : Before A.T A.Secrets := ⟨F.secret v.secrets, v.string, v.batch, fun i => F.coins (i != 0), A.put (F.tails v.secrets · v.string) (F.first v.randomness)⟩
/-- What such a proof shows, from what the given one does. -/
def told (z : ℕ → SetupCoins) (w : Bool → F.α) (f : Bool → Offline ℕ) : List (Offline ℕ) := [false, true].map fun c => let a := (A.part c).anchor.1; let b := (A.part c).sealName; { f c with
  moves := [.answer [a] [0] false [[[]]], .answer [b] [0] false [[digestBytes (z c.toNat).root ++ digestBytes (z c.toNat).point ++ []]]] ++ retelling a b (w c) (f c).moves
  table n := if n = 0 then fun _ => [] else (f c).table n }
def lost (b : Bool) (s : List Bytes) : ℝ≥0∞ := eventProbability (lawOf F.draw) {o | ¬ F.Keeps b o s}
variable {bounds sizes moves once asks} (good : A.Good bounds sizes moves once asks)
include good
theorem form (b c o s y) : ∃ shapes, FitTable shapes A.trees A.leaves ∧ Neat ((F.held b c o s).attempts false).2 none [(A.part c).anchor, ((A.part c).sealName, (A.part c).sealShape)] shapes moves once ∧
    type_of% (fun n => telling_form (F.τ c) (A.part c).anchor.1 (A.part c).sealName (y : Bytes × (ℕ → Bytes)) (F.tell b c o s) (s := ((F.held b c o s).attempts false).2) (A := (F.held b c o s).anchor.2) (B := (F.held b c o s).sealed.2) (shapes := shapes) (moves := moves) (once := once) n) :=
  (good.neat ..).imp fun _ k => ⟨k.1, (k.2 _).1, telling_form _ _ _ _ _⟩
theorem play_eq (b c o s z τ) : ((F.prover b c o).held s z).play τ = let a := (A.part c).anchor.1; let b' := (A.part c).sealName; let p := (F.held b c o s).play (F.τ c)
    let l : List (Move ℕ) := [.answer [a] [0] false [[[]]], .answer [b'] [0] false [[digestBytes z.root ++ digestBytes z.point ++ []]]]
    if F.Keeps b o s then ⟨l ++ retelling a b' (F.tell b c o s) p.moves, (p.result.1, true), p.sent⟩ else ⟨l, ((List.replicate (A.part c).indexLength 0, fun _ => []), c), []⟩ := by
  obtain ⟨_, -, n, k⟩ := F.form good b c o s ((F.held b c o s).play (F.τ c)).result.1
  have ne := beq_false_of_ne (good.plain.2.2.2 c).2.2.1.symm
  simp only [Held.play, Committed.Prover.held, prover, tries, true_and, Prod.map, Kits.opening, Strategy.play, List.reverse_nil, List.nil_append, List.filterMap_cons, List.lookup_cons, ne, beq_self_eq_true]
  split; exacts [(k n).2.2.2.2.2.1 .., rfl]
theorem keeps {m b s z o} (k : F.bare.KeptOffline m b s z o) : F.Keeps b o s := by_contra fun no => by
  have := k (_, 0) (.head _)
  erw [F.play_eq good, if_neg no] at this; cases this
theorem offline_eq (m) {b s o} (z) (k : F.Keeps b o s) : F.bare.offline m b s z o = F.told z (F.tell b · o s) fun c => (F.held b c o s).offline (F.τ c) := by
  have one c z : ((F.prover b c o).held s z).offline z.tosses = { (F.held b c o s).offline (F.τ c) with
      moves := [.answer [(A.part c).anchor.1] [0] false [[[]]], .answer [(A.part c).sealName] [0] false [[digestBytes z.root ++ digestBytes z.point ++ []]]] ++ retelling (A.part c).anchor.1 (A.part c).sealName (F.tell b c o s) ((F.held b c o s).offline (F.τ c)).moves
      table n := if n = 0 then fun _ => [] else ((F.held b c o s).offline (F.τ c)).table n } := by
    rw [Held.offline, F.play_eq good]; dsimp only; rw [if_pos k]
    refine Offline.mk.injEq .. ▸ ⟨(show (F.tries b c o s false).1 = _ by simp only [tries, k, and_self, if_true]; rfl), rfl, rfl, rfl, funext₂ fun n p => ?_⟩
    cases n; exacts [ite_self _, rfl]
  exact congrArg₂ ([·, ·]) (one false _) (one true _)
theorem two (m v) : ∃ p q, A.bare.held m (F.back v).secrets v.string (F.back v).coins (F.back v).randomness = [p, q] ∧ KL.markHeld p = KL.markHeld (F.held v.secrets false v.randomness v.string) ∧ KL.markHeld q = KL.markHeld (F.held v.secrets true v.randomness v.string) :=
  have e := List.cons.inj (good.same m (F.secret v.secrets) v.string (F.back v).coins (F.tails v.secrets · v.string) (F.first v.randomness)); ⟨_, _, rfl, e.1, (List.cons.inj e.2).1⟩
theorem prover_eq (v t) : F.bare.prover v t = F.carry (A.bare.prover (F.back v) t) := congrArg (fun f : _ → _ → _ => F.carry (f t _)) ((good.blind ..).1 ..).symm
omit good in
/-- The serving draw is a draw, and all that is told has one law beside the copies at few places. -/
structure Fine (bounds : HidingBounds) where
  quiet : F.draw.QueryBound 0
  lands : ∀ o ∈ (lawOf F.draw).support, F.first o ∈ (lawOf A.bare.sample).support
  law : List Bytes → PMF ((Bool → Offline ℕ) × (Bool → F.α))
  beside : ∀ b s (places : Bool → Finset ℕ), A.bare.Starts (F.secret b) s → (∀ c, (places c).card ≤ bounds.opens * bounds.serves) → let cut (f : Bool → Offline ℕ) c := (f c).at (Rider.only (places c))
    Dominated (lawOf F.draw) (F.Keeps b · s) (fun o => (cut fun c => (F.held b c o s).offline (F.τ c), (F.tell b · o s))) ((law s).map (Prod.map cut id))
variable (valid : A.bare.Valid F.x) (fine : F.Fine bounds)
include valid fine
omit good fine in
theorem starts {b s} (k : F.bare.Starts b s) : A.bare.Starts (F.secret b) s := ⟨by cases b; exacts [.inl valid, .inr rfl], k.2⟩
theorem runs {v} (run : F.bare.Runs v A.admits) : A.bare.Runs (F.back v) A.admits ∧ (∀ (places : ℕ → Finset ℕ) n, let cut (l : List (Offline ℕ)) := l.zipIdx.map fun (one, i) => one.at fun _ => places i
      let l := cut (F.bare.offline v.batch.mode v.secrets v.string v.coins v.randomness); let l' := cut (A.bare.offline v.batch.mode (F.back v).secrets v.string (F.back v).coins (F.back v).randomness)
      l.map (·.data (n + 1)) = l'.map (·.data (n + 1)) ∧ l.map (·.table (n + 1)) = l'.map (·.table (n + 1))) ∧ ∀ t, F.bare.attempts v t = A.bare.attempts (F.back v) t ∧ F.bare.copies v t = A.bare.copies (F.back v) t ∧
      ∀ τ, F.bare.play v t τ = A.bare.play (F.back v) t τ ∧ F.bare.view v t τ = A.bare.view (F.back v) t τ := by
  have k := F.keeps good run.2.2.2
  obtain ⟨p, q, e, u, w⟩ := F.two good v.batch.mode v
  have both {γ : Type} (f : Bool → Held ℕ → γ) : [f false (KL.markHeld (F.held v.secrets false v.randomness v.string)), f true (KL.markHeld (F.held v.secrets true v.randomness v.string))] = [f false (KL.markHeld p), f true (KL.markHeld q)] := by rw [u, w]
  refine ⟨⟨run.1.imp (.imp_left fun e => by rw [back, show v.secrets = false from e]; exact valid) (.imp_left fun e => by rw [back, show v.secrets = true from e]; rfl), run.2.1, (good.blind ..).2 (fine.lands _ run.2.2.1), ?_⟩, fun places n => ?_, fun t => ?_⟩
  · unfold Honest.KeptOffline; erw [e]
    exact List.forall_mem_cons.2 ⟨(congrArg (fun y : Held ℕ => (y.play (F.τ false)).result.2) u).trans (k.1 false), List.forall_mem_singleton.2 ((congrArg (fun y : Held ℕ => (y.play (F.τ true)).result.2) w).trans (k.1 true))⟩
  · rw [F.offline_eq good _ _ k, Honest.offline, e]
    exact ⟨both fun c y => (y.offline (F.τ c)).data (n + 1), both fun c y => ((y.offline (F.τ c)).at fun _ => places c.toNat).table (n + 1)⟩
  have a : F.bare.attempts v t = A.bare.attempts (F.back v) t := by
    unfold Honest.attempts
    rw [F.offline_eq good _ _ k, F.prover_eq good, Honest.offline]; erw [e]
    exact congrArg (fun l : List _ => (A.bare.prover (F.back v) t).attempts v.string (l.getD 0 ([], [])) (l.getD 1 ([], []))) (both fun c y => (y.offline (F.τ c)).data (A.bare.prover (F.back v) t).copy)
  have b : F.bare.copies v t = A.bare.copies (F.back v) t := by
    unfold Honest.copies
    rw [F.prover_eq good]; erw [e]
    exact both fun c y => y.copy (A.bare.prover (F.back v) t).copy
  have c τ : F.bare.play v t τ = A.bare.play (F.back v) t τ := by unfold Honest.play Honest.attempt; rw [a, b]; rfl
  refine ⟨a, b, fun τ => ⟨c τ, ?_⟩⟩
  unfold Honest.view Honest.attempt; rw [c, a, F.prover_eq good]; rfl
def hides : F.bare.Hides (fun b v => PMF.pure (A.told (F.secret b) v)) A.admits { bounds with abort := bounds.abort + (mean A.pieces (F.lost false) + mean A.pieces (F.lost true)) } where
  offline s z := (fine.law s).map fun f => F.told z f.2 fun c => { f.1 c with table n := if n = 1 then (f.1 c).table 1 else fun _ => [] }
  places := good.hides.places
  online := good.hides.online
  abort s := good.hides.abort s + (F.lost false s + F.lost true s)
  few := good.hides.few
  rare := by rw [mean_add', mean_add']; exact add_le_add good.hides.rare le_rfl
  commitments b s z places starts small := by
    intro cut
    let g (f : (Bool → Offline ℕ) × (Bool → F.α)) := F.told z f.2 fun c => { f.1 c with table n := if n = 1 then (f.1 c).table 1 else fun _ => [] }
    have comm f : cut (g f) = g (fun c => (f.1 c).at (Rider.only (places c.toNat 1)), f.2) := by
      refine congrArg₂ ([·, ·]) (congrArg (Offline.mk _ _ _ _) (funext₂ fun n p => ?_)) (congrArg (Offline.mk _ _ _ _) (funext₂ fun n p => ?_)) <;> rcases n with _ | _ | n <;> first | exact ite_self _ | rfl
    have := dominated_on (kept' := F.bare.KeptOffline F.bare.first b s z) (v' := cut ∘ F.bare.offline F.bare.first b s z) g
      (fine.beside b s (places ·.toNat 1) (F.starts valid starts) fun c => small c.toNat 1) fun o _ k => ⟨F.keeps good k, .trans (congrArg cut ((F.offline_eq good _ z (F.keeps good k)).trans
        (show _ = g (fun c => (F.held b c o s).offline (F.τ c), (F.tell b · o s)) from List.map_congr_left fun c _ => congrArg (Offline.mk _ _ _ _) (funext fun n => by
          rcases n with _ | _ | n; iterate 2 rfl
          exact funext fun p => if_neg fun u => by have := (good.plain.2.2.2 c).1.2.2.2.le; have : n + 1 + 1 ≤ (A.part c).copies := u.1; omega)))) (comm _)⟩
    refine cast (congrArg _ ?_) this
    rw [PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext comm).symm
  batch v τ run := by
    obtain ⟨r, d, e⟩ := F.runs good valid fine run
    have := good.hides.batch _ τ r
    obtain ⟨p, q, u, w, -⟩ := F.two good v.batch.mode v
    have copies : (A.part false).copies = A.model.copies := (congrArg (·.copies) w).symm.trans (congrArg (·.copies) (List.cons.inj u).1).symm
    simp only [fun t => ((e t).2.2 τ).1, fun t => ((e t).2.2 τ).2, bind, PMF.bind_map, Function.comp_def] at this ⊢
    have d n := d (good.hides.places v.batch.mode v.string τ) n
    simp only at d
    simp only [fun n => (d n).1, fun n => (d n).2]
    rw [copies]; exact this
  masks v τ run ok t m kept := by
    obtain ⟨r, -, e⟩ := F.runs good valid fine run
    rw [((e t).2.2 τ).1] at kept ⊢
    have := good.hides.masks _ τ r (by rw [back, show v.secrets = false from ok]; exact valid) t m kept
    unfold Honest.MasksFollow at this ⊢; rw [F.prover_eq good]; exact this
  abortOffline b s z _ := by
    refine le_trans (le_of_eq ((tsum_congr fun o => congrArg _ ?_).trans (event_eq _ {o | ¬ F.Keeps b o s}).symm)) (le_add_left (by cases b; exacts [le_self_add, le_add_self]))
    have one c : (F.tries b c o s false).2.dropped = if F.Keeps b o s ∨ c then 0 else 1 := by
      obtain ⟨_, -, n, k⟩ := F.form good b c o s ((F.held b c o s).play (F.τ c)).result.1
      simp only [tries, true_and]; split
      exacts [(k n).1.trans (if_pos (.inl ‹_›)).symm, if_congr (by simp [*]) rfl rfl]
    refine (congrArg₂ (fun u v => u + (v + 0)) (one false) (one true)).trans ?_
    by_cases k : F.Keeps b o s <;> simp [k]
  abortOnline v run := by
    obtain ⟨r, -, e⟩ := F.runs good valid fine run
    unfold Honest.attempt; simp only [fun t => (e t).1]
    exact le_add_right (good.hides.abortOnline _ r)
  leavesOffline b s z _ := KL.unguessable_none fun o ⟨i, p⟩ => by
    have one c z τ : (((F.prover b c o).held s z).play τ).part p = none := by
      rw [F.play_eq good]; dsimp only; split; exacts [(good.opened c _ _ _ s (F.coins c)).1 p, rfl]
    rcases i with _ | _ | i; exacts [one .., one .., rfl]
  leavesOnline v τ run := by
    obtain ⟨r, -, e⟩ := F.runs good valid fine run
    simp only [fun t => ((e t).2.2 τ).1, fun t => ((e t).2.2 τ).2]
    exact good.hides.leavesOnline _ τ r
omit good valid fine
abbrev honest := F.bare.ofUnsalted A.trees A.leaves
abbrev wide : ServiceTypes := { F.types with Randomness := F.R × Salts }
abbrev node : Node Report := ⟨F.wide, _, _, _, _, fun m => (F.protocol m).salted, F.honest, idle (T := F.wide) F.honest, ⟨0, A.batches⟩, fun b => A.told (F.secret b), A.admits⟩
open Fixed (larger)
open Fixed (even build_one few_both)
include good
theorem tries_form (b c o s) : (∀ second, let a := F.tries b c o s second; a.1.length = 2 ∧ a.2.EvenLeaves ∧ (∀ t trees file, Few (a.2.run t trees file) (once + 3) Any) ∧
    a.2.Regular [(toy (A.part c)).anchor, ((A.part c).sealName, (toy (A.part c)).sealShape)] 0) ∧ ∃ shapes, FitTable shapes A.trees A.leaves ∧ (F.tries b c o s false).2.Sends shapes := by
  obtain ⟨shapes, fit, n, k⟩ := F.form good b c o s ((F.held b c o s).play (F.τ c)).result.1
  have ne := beq_false_of_ne (good.plain.2.2.2 c).2.2.1.symm
  refine ⟨fun second => ?_, shapes, fit, by simp only [tries]; split; exacts [(k n).2.1, trivial]⟩
  have all {o : Bytes} {g : Strategy ℕ ((Bytes × (ℕ → Bytes)) × Bool)} (u : o.length = 2) (v : g.EvenLeaves) (w : ∀ t trees file, Few (g.run t trees file) (once + 1) Any) (x : ∀ C D, g.Regular [((A.part c).anchor.1, C), ((A.part c).sealName, D)] 0) :
      let g := Kits.opening (A.part c).anchor.1 (A.part c).sealName g; o.length = 2 ∧ g.EvenLeaves ∧ (∀ t trees file, Few (g.run t trees file) (once + 3) Any) ∧ g.Regular [(toy (A.part c)).anchor, ((A.part c).sealName, (toy (A.part c)).sealShape)] 0 :=
    ⟨u, v, fun _ _ _ => step (few_flush _) (fun _ _ => step (few_flush _) (fun _ _ => few_le (w ..) (by omega)) (by omega)) (by omega),
      by simp, by simp [List.lookup_cons, ne, Committed.sealShape], x ..⟩
  simp only [tries]; split
  exacts [all (((good.neat ..).choose_spec.2 _).2 false).1 (k n).2.2.1 (k n).2.2.2.2.1 (k n).2.2.2.1, all rfl trivial (fun _ _ _ => done trivial) fun _ _ => trivial]
include valid fine
theorem formed : F.honest.Form A.admits (larger sizes moves once) := by
  have one b c o s z : let y := (F.prover b c o).held s z; y.attempts.Small [y.anchor, y.sealed] (larger sizes moves once) ∧ Salted y.anchor ∧ Salted y.sealed ∧ 0 < y.copies ∧ y.copies = (A.part false).copies ∧ ∀ n, 1 ≤ n → n ≤ y.copies → Salted (y.copy n) := by
    have k := (F.tries_form good b c o s).1 false; have copies c := (good.plain.2.2.2 c).1.2.2.2
    refine ⟨⟨k.1, k.2.2.2, fun τ => ?_⟩, ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩, ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun,
      fun _ _ => show (digestBytes z.root ++ digestBytes z.point ++ []).length = 64 by simp [length_digestBytes]⟩, Nat.one_pos.trans_eq (copies c).symm, (copies c).trans (copies false).symm, fun _ _ _ => (good.long c _ (F.tails b c s) _ s z).2.2⟩
    obtain ⟨_, -, n, -⟩ := F.form good b c o s default
    have short : ((F.held b c o s).play (F.τ c)).moves.length ≤ moves ∧ ((F.held b c o s).play (F.τ c)).sent.length ≤ moves := n.short ..
    have : (((F.prover b c o).held s z).play τ).moves.length ≤ moves + 4 ∧ (((F.prover b c o).held s z).play τ).sent.length ≤ moves := by
      rw [F.play_eq good]; dsimp only; split
      exacts [⟨Nat.add_le_add_right ((retelling_le ..).trans (Nat.add_le_add_right short.1 2)) 2, short.2⟩, ⟨Nat.le_add_left 2 (moves + 2), Nat.zero_le _⟩]
    exact ⟨this.1.trans (by dsimp only; omega), (KL.states_le ..).trans ((Nat.mul_le_mul_left 2 this.1).trans (by dsimp only; omega)), this.2.trans (Nat.le_add_left ..)⟩
  refine form_ofUnsalted ⟨⟨fine.quiet, good.small.draws.2⟩, fun _ _ _ => rfl, good.small.slots, fun b s z _ o _ => ⟨FewAlg.queryBound (Q := Any) (step (m := DA) (few_both good (p := F.protocol F.bare.first) (c := F.bare.committers F.bare.first b o) rfl rfl (by rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact ⟨_, rfl, rfl, rfl, rfl⟩)
    (fun s _ _ second => ((F.tries_form good b false o s).1 second).2.2.1) fun s _ _ second => ((F.tries_form good b true o s).1 second).2.2.1) (fun _ _ => done trivial) (by dsimp only; omega)),
    List.forall_mem_cons.2 ⟨one .., List.forall_mem_singleton.2 (one ..)⟩⟩, fun v run t m => ?_⟩ ⟨good.within.two, fun b s z o => ?_, fun m b o => good.within.online m _ _⟩
  · obtain ⟨r, -, e⟩ := F.runs good valid fine run
    rw [(e t).1, (e t).2.1]
    exact (good.small.online _ r t m).imp_left (.imp_right (.imp_right fun k τ => ⟨(k τ).1.trans (by dsimp only; omega), (k τ).2.1.trans (by dsimp only; omega), (k τ).2.2.trans (Nat.le_add_right ..)⟩))
  let v : Before F.types Bool := ⟨b, s, ⟨A.bare.first, []⟩, z, o⟩
  obtain ⟨p, q, e, u, w⟩ := F.two good A.bare.first v
  have := good.within.offline (F.back v).secrets s (F.back v).coins (F.back v).randomness; erw [e] at this
  have low : 1 ≤ A.leaves := Nat.le_of_succ_le good.within.two.2
  exact List.forall_mem_cons.2 ⟨⟨low, fun _ => (congrArg (·.copy 0 |>.2.1.leaves) u).ge.trans ((this _ (.head _)).2.1 0), (good.plain.2.2.2 _).1.2.2.2.trans_lt good.within.two.1, (F.tries_form good ..).2⟩,
    List.forall_mem_singleton.2 ⟨low, fun _ => (congrArg (·.copy 0 |>.2.1.leaves) w).ge.trans ((this _ (.tail _ (.head _))).2.1 0), (good.plain.2.2.2 _).1.2.2.2.trans_lt good.within.two.1, (F.tries_form good ..).2⟩⟩
theorem nodeGood : Nonempty (F.node.Good { bounds with abort := bounds.abort + (mean A.pieces (F.lost false) + mean A.pieces (F.lost true)) } (larger sizes moves once) 0 (turn sizes once asks)) := by
  obtain ⟨h⟩ := (hides_ofUnsalted_iff F.bare A.trees A.leaves _ _ _).2 ⟨F.hides good valid fine⟩
  have form := F.formed good valid fine
  have none n : n ∉ Set.Icc 1 0 := fun m => absurd (m.1.trans m.2) (by decide)
  have pieces := good.plain.2.1
  have online m b r t texts s u v second : (((F.honest.strategy m b r t texts).attempts s u v second).2).EvenLeaves := (even ((good.turn m _ (F.first r.1) t.1 texts).2 s u v second).1).salted _
  have first m b (r : _ × Salts) := few_both good (p := (F.protocol m).salted) (c := F.honest.committers m b r) rfl rfl (by rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact ⟨_, rfl, rfl, rfl, rfl⟩)
    (fun s _ _ second => few_run ((F.tries_form good b false r.1 s).1 second).2.2.1 _) fun s _ _ second => few_run ((F.tries_form good b true r.1 s).1 second).2.2.1 _
  have later m b (r : _ × Salts) n := few_both good (p := F.node.later.after m) (c := (F.node.honest.afterLink F.node.later n ()).committers m b r) rfl rfl (by rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact ⟨_, rfl, rfl, rfl, rfl⟩)
    (fun _ _ _ _ _ _ _ => done trivial) fun _ _ _ _ _ _ _ => done trivial
  have side {a : Release ℕ} (u : ∀ c, Few (a.statement c) 2 Any) : Few (Star.sideOf a) 2 Any := step (u 1) (fun _ _ => done trivial) le_rfl
  have most m : 9 * once + 30 + A.pieces.length + 6 * (A.Q m).slots + 2 * asks + 8 ≤ turn sizes once asks := by have : (A.Q m).slots ≤ _ := (good.small.slots m).2; unfold turn; omega
  have := most A.bare.first
  refine ⟨h, form, ⟨fun n m => (none n m).elim, fun n m => (none n m).elim, fun _ _ _ _ => ∅, fun _ _ _ _ => le_rfl, fun _ _ _ => PMF.pure, fun n m => (none n m).elim, fun n m => (none n m).elim⟩,
    ⟨fun n m => (none n m).elim, fun b s z i _ kind => fresh_to (form.saltsOffline b s z i _ kind) (fun y => (y.1, y.2, fun m _ => y.2 m, fun n f z => ((F.node.honest.afterLink F.node.later n f).held A.bare.first b s z ((lawOf F.draw).support_nonempty.some, fun _ => [])).map fun y => (y.trim.copy, y.attempts)))
      (fun _ => rfl) fun _ _ => rfl, fun n m => (none n m).elim⟩, Nat.zero_le _, fun _ => ⟨⟨nofun, (good.plain.2.2.2 _).1.2⟩, _, rfl, ⟨nofun, (good.plain.2.2.2 _).1.2⟩, good.plain.1⟩, trivial,
    fun m b r => ⟨fun s _ _ second => ((F.tries_form good b false r.1 s).1 second).2.1.salted _, ?_, online m b r⟩, fun m b r _ _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, online m b r⟩,
    ⟨by show A.pieces.length ≤ _; omega, fun b r => ⟨⟨Counted.mono (first _ b r) (fun _ _ => trivial) (by omega), step (first _ b r) (fun _ u => step (side u.1) (fun _ _ => step (side u.2) (fun _ _ => step (few_strings A.pieces) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)) (by omega)⟩,
      fun m t texts names => few_le (few_prove (by exact Life.few_online good m _ (F.first r.1, r.2) t texts) (first m b r) (good.plain.2.2.2 _).1.2.2.1 names) (most m)⟩⟩,
    fun b r n _ => ⟨step (later _ b r n) (fun _ _ => done trivial) (by omega), fun m t texts names => few_le (few_prove (by exact Life.few_online good m _ (F.first r.1, r.2) t texts) (later m b r n) (good.plain.2.2.2 _).1.2.2.1 names) (most m)⟩,
    fun m b r _ texts n _ kind => fresh_to (form.saltsOnline m b r texts n _ kind) (·.1) (fun _ => rfl) fun _ _ => rfl, fun b s z r m => ?_⟩
  · rintro _ ⟨⟩ s _ _ second; exact ((F.tries_form good b true r.1 s).1 second).2.1.salted _
  have long i : (r.2 i).length = 32 := (length_tableOver (mem_withSalts.1 m).2).trans (ite_self _)
  exact List.forall_mem_cons.2 ⟨fun _ => long _, List.forall_mem_singleton.2 fun _ => long _⟩
omit valid fine
/-- **The release**: behind head and index the two salts, what the seal holds, and the moves. -/
theorem release_eq (b c) (r : F.R × Salts) (s h) (σ : Salts) (same : ∀ n ∈ [1, 2], ∀ i, σ (n, i) = half c r.2 (n, i)) (long : ∀ i, (σ i).length = 32) :
    let y := (nothing (σ (0, 0, 0))).evaluate h; let sealed := (hash (Kits.sealInput (σ (0, 1, 0)) y)).evaluate h; let a := ((toy (A.part c)).salted.release s ((F.prover b c r.1).salted σ)).evaluate h
    (∃ head rest : Bytes, head.length = 66 + (A.part c).indexLength ∧ a.weightsFile = head ++ (σ (0, 0, 0) ++ (σ (0, 1, 0) ++ rest))) ∧ (F.Keeps b r.1 s → ∃ C tree head result l,
      (A.thin c (F.secret b) (F.tails b c s) (F.first r.1, r.2) s (F.z c) (F.τ c) sealed).evaluate h = some ((head, l), released (A.part c) C tree head result) ∧ head.length = 66 ∧ result.1.length = (A.part c).indexLength ∧
      ∃ salts : Bytes, salts.length = 128 ∧ a = released (A.part c) C tree head result (salts ++ code (F.tell b c r.1 s, l))) := by
  obtain ⟨⟨-, -, files, one⟩, -, ne, -⟩ := good.plain.2.2.2 c
  obtain ⟨_, -, n, k⟩ := F.form good b c r.1 s ((F.held b c r.1 s).play (F.τ c)).result.1
  have take i : (σ i).take 32 = σ i := List.take_of_length_le (long i).le
  have e₁ : (fun p => σ (1, 1, p)) = fun p => half c r.2 (1, 1, p) := funext fun _ => same _ (.head _) _
  have e₂ : (fun p => σ (2, p)) = fun p => half c r.2 (2, p) := funext fun _ => same _ (.tail _ (.head _)) _
  intro y sealed a
  let u := (A.copied c (F.secret b) (F.first r.1, r.2) s).evaluate h; let C := ((A.part c).commitment sealed).evaluate h
  obtain ⟨statement, T, T', p, q, ea⟩ : ∃ (statement : _) (T T' : Tree), T.opening [0] = σ (0, 0, 0) ∧ T'.opening [0] = σ (0, 1, 0) ++ y ∧ let w := (((F.tries b c r.1 s).salted σ).write true (A.part c).label statement [((A.part c).anchor.1, T), ((A.part c).sealName, T')]).evaluate h
      a = released (A.part c) C u.1 (w.1 ++ sealed ++ u.2) w.2.2.1 w.2.1 := by
    simp only [a, u, C, y, sealed, nothing, Life.copied, Committed.release, Committed.point, Committed.commitment, Committed.fileHashes, Committed.sealShape, build_one, files, one, List.range_one, List.mapM_cons, List.mapM_nil, levels_one, evaluate_bind, evaluate_pure,
      ← fun p => congrFun e₁ p, neighbours, List.append_nil (_ ++ Tree.root _)]
    refine ⟨_, _, _, ?_, ?_, rfl⟩ <;> simp [Committed.Prover.salted, TreeShape.salted, Committed.sealLeaf, take]
  have lengths : sealed.length = 32 ∧ u.2.length = 32 ∧ y.length = 64 := by simp [sealed, u, y, nothing, Life.copied, Cell.value, LeafRule.hash]
  simp only [Attempts.write, Attempts.salted, tries, Prod.map, Kits.opening, Strategy.salted, Strategy.run, List.filterMap_cons, List.lookup_cons, beq_false_of_ne ne.symm, beq_self_eq_true, true_and, Bool.true_eq_false, false_and, if_false,
    evaluate_bind, evaluate_pure, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, p, q, List.append_nil, List.nil_append, id] at ea
  by_cases kept : F.Keeps b r.1 s
  · simp only [if_pos kept] at ea
    erw [(k n).2.2.2.2.2.2 h _ _ _ _ _ fun _ => long _] at ea
    simp only [not_true, if_false, evaluate_pure] at ea
    have two := (((good.neat c (F.secret b) (F.tails b c s) (F.first r.1) s).choose_spec.2 (digestBytes (F.z c))).2 false).1
    have index := ((good.opened c _ _ _ s (F.coins c)).2 (kept.1 c)).1
    have head : (((F.held b c r.1 s).attempts false).1 ++ sealed ++ u.2).length = 66 := by simp only [List.length_append, lengths]; erw [two]
    refine ⟨⟨_, _, (List.length_append.trans (congrArg₂ (· + ·) head index)), by rw [ea]; simp only [released, List.append_assoc]; rfl⟩, fun _ => ⟨C, u.1, _, _, (steps (F.τ c) (A.part c).anchor.1 (A.part c).sealName (((F.held b c r.1 s).attempts false).2.salted (σ ⟨2, ·⟩)) 0 []).evaluate h, ?_, head, index, σ (0, 0, 0) ++ (σ (0, 1, 0) ++ y), by simp [long, lengths], ea⟩⟩
    simp only [Life.thin, evaluate_bind, evaluate_pure]
    exact (if_pos (kept.1 c)).trans (by erw [e₂]; rfl)
  refine ⟨⟨[0, 0] ++ sealed ++ u.2 ++ List.replicate (A.part c).indexLength 0, y, by simp [lengths]; omega, ?_⟩, (absurd · kept)⟩
  rw [ea]; cases c <;> simp [if_neg kept, released, Strategy.salted, Strategy.run]
end Many
end FlashProve.Compiler.Kits
