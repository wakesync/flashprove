-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysToy.lean: one commitment beside one that holds nothing meets what the compiler asks. -/
import KL.KeysToyKit
import KL.Keys
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits
open Function (comp_def)
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
variable {V Report : Type}
def deafProver {S : Type} {P : Committed ℕ S} (q : P.Prover) : (deaf P).Prover := ⟨q.secret, q.randomness, fun _ => q.copy [], fun _ => q.attempts []⟩
abbrev larger (sizes once : ProverSizes) : ProverSizes := ⟨sizes.moves + once.moves, sizes.states + once.states, sizes.oracles + once.oracles, sizes.slots, 2 * once.start + 9, sizes.batch⟩
def loneError (bounds : HidingBounds) (sizes once : ProverSizes) (asks b q : ℕ) : ℝ≥0∞ :=
  hidingErrorWithLinks { bounds with spare := 0 } (larger sizes once) 1 ⟨0, bounds.serves⟩ b q + (4 * sizes.slots * b * q : ℕ) * (1 / 2 ^ 256)
namespace LoneGood
variable {A : Store} {name : ℕ} {B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report} {vo : Report → Option V} {pieces trees leaves x z bounds sizes once asks} (g : LoneGood A name B vo pieces trees leaves x z bounds sizes once asks)
def secret (_ : LoneGood A name B vo pieces trees leaves x z bounds sizes once asks) (b : Bool) : A.Root := bif b then z else x
abbrev types (_ : LoneGood A name B vo pieces trees leaves x z bounds sizes once asks) : ServiceTypes := KL.bitCheckTypes B.Mode A.Secret A.Drawn Unit
abbrev protocol (_ : LoneGood A name B vo pieces trees leaves x z bounds sizes once asks) (m : B.Mode) := on (B.Q m) (B.rounds m) pieces (deaf A.part) (hollow name)
def bare : Honest (T := g.types) g.protocol Bool B.Tape Report where
  committers _ b d := ⟨deafProver (A.committer (g.secret b) d), fun _ e => Option.some.inj e ▸ hollowProver name⟩
  strategy m b d t l := B.prover pieces _ _ m (g.secret b, ()) (d, ()) t l
  slot {m} _ := B.slot m
  seededTape := B.tape
  sample := A.draw
  first := g.plain.2.2.some
  relation b := B.relation (g.secret b, ())
  reports b m r _ := B.reports (g.secret b, ()) m r
  verdictOf := vo
  Valid b := b = false
  blank := true
  masks := B.masks
  verdictMasks := B.verdictMasks
abbrev held (b d c) := (A.committer (g.secret b) d).held [] c
def back (v : Before g.types Bool) : B.Before := ⟨(g.secret v.secrets, ()), (v.randomness, ()), v.string, ((g.held v.secrets v.randomness (v.coins 0)).offline (v.coins 0).tosses).data 1, ([], []), v.batch⟩
include g in
theorem one : A.part.copies = 1 := g.store.stock.plain.2.2.2
theorem runs {v} (run : g.bare.Runs v B.admits) : let v := g.back v; (v.x.1 = x ∧ B.admits v.batch.mode (v.batch.members.map (·.1)) ∨ v.x.1 = z ∧ v.batch.members = []) ∧
    Coins pieces.length v.string ∧ A.Fit v.x.1 v.d.1 v.a ∧ v.b = ([], []) := by
  refine ⟨run.1.imp (.imp_left fun e => by rw [back, show v.secrets = false from e]; rfl) (.imp_left fun e => by rw [back, show v.secrets = true from e]; rfl), run.2.1, ?_, rfl⟩
  have := (always_play (v.coins 0).tosses [(g.held v.secrets v.randomness (v.coins 0)).anchor, (g.held v.secrets v.randomness (v.coins 0)).sealed] _ [] [] (g.store.fits (g.secret v.secrets) v.randomness (digestBytes (v.coins 0).root) (digestBytes (v.coins 0).point) false).2).1
  simp only [back, Held.offline, Offline.data, Committed.Prover.held, g.one] at this ⊢
  exact this
def empty : Offline ℕ := ⟨[0, 0], [], [], [[]], fun _ _ => []⟩
theorem hollow_offline (s c τ) : ((hollowProver name).held s c).offline τ = empty := congrArg (Offline.mk _ _ _ _) (funext₂ fun n _ => by cases n <;> exact ite_self _)
theorem held_eq (m b s c d) : g.bare.held m b s c d = [g.held b d (c 0), (hollowProver name).held s (c 1)] := rfl
theorem prover_eq (v t) : g.bare.prover v t = B.prover pieces _ _ _ (g.back v).x (g.back v).d t (Desk.texts (v.batch.members.map (·.1))) := congrArg (B.prover pieces _ _ _ (g.back v).x (g.back v).d t) (by symm; exact List.map_map)
theorem attempts_eq (v t) : g.bare.attempts v t = (g.back v).attempt t := by
  unfold Honest.attempts Honest.offline; rw [held_eq, prover_eq]; rfl
theorem copies_eq (v t) : g.bare.copies v t = (lone A name B vo pieces trees leaves).copies 0 (g.back v).x (g.back v).d := by
  unfold Honest.copies; rw [held_eq]; rfl
theorem play_eq (v t τ) : g.bare.play v t τ = (g.back v).play ((lone A name B vo pieces trees leaves).copies 0) t τ := by
  unfold Honest.play Honest.attempt; rw [attempts_eq, copies_eq]; rfl
theorem view_eq (v t τ) : g.bare.view v t τ = (1, (zeros, (g.back v).view ((lone A name B vo pieces trees leaves).copies 0) t τ), B.told (g.back v).x v.batch) := by
  unfold Honest.view Honest.attempt; rw [play_eq, attempts_eq]; rfl
def hides : g.bare.Hides (fun b v => PMF.pure (B.told (g.secret b, ()) v)) B.admits { bounds with spare := 0 } where
  offline _ c := (g.store.stock.offline (c 0)).map fun o => [{ o with table n := if n = 1 then o.table 1 else fun _ => [] }, empty]
  places m s τ _ := g.desk.places m s τ A.part.copy.1
  online m s τ _ data tables := (g.desk.online m s τ (data.getD 0 default) (data.getD 1 default) fun n => if n = A.part.copy.1 then tables.getD 0 default else fun _ => []).map (zeros, ·)
  abort _ := bounds.abort
  few _ _ _ _ := g.desk.few ..
  rare := (mean_const' ..).le
  commitments b s c at' starts small := by
    have zero : at' 0 0 = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (small 0 0))
    have none p : empty.at p = empty := congrArg (Offline.mk _ _ _ _) (funext₂ fun _ _ => ite_self _)
    let f (o : Offline ℕ) : List (Offline ℕ) := [{ o with table n := if n = 1 then o.table 1 else fun _ => [] }, empty]
    have := dominated_on (kept' := g.bare.KeptOffline g.bare.first b s c) (v' := fun d => [((g.held b d (c 0)).offline (c 0).tosses).at (at' 0), (((hollowProver name).held s (c 1)).offline (c 1).tosses).at (at' 1)]) f
      (g.store.stock.hides (g.secret b) (c 0) (at' 0 1) (small 0 1)) fun d _ y => ⟨y (_, 0) (.head _), congrArg₂ (fun t u => [Offline.mk _ _ _ _ t, u]) (funext₂ fun n p => by
        rcases n with _ | _ | n
        · simp [zero]
        · rfl
        · simp [Held.offline, Committed.Prover.held, g.one]) (by rw [hollow_offline, none])⟩
    refine cast (congrArg _ ?_) this
    rw [PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun o => congrArg₂ (fun t u => [Offline.mk _ _ _ _ t, u]) (funext₂ fun n p => by by_cases e : n = 1 <;> simp [e, Offline.at, Rider.only]) (none _).symm)
  batch v τ run := by
    have one : (PMF.uniformOfFintype (Fin (A.part.copies - 1 + 1))).map (·.val + 1) = PMF.pure 1 :=
      (congrArg (PMF.map · _) (funext fun j => by have := j.2; have := g.one; show _ = 1; omega)).trans (PMF.map_const _ 1)
    have := dominated_on (kept' := fun t => (g.bare.play v t τ).result.2) (v' := (g.bare.view v · τ))
      (fun u => ((1, (zeros, u), B.told (g.back v).x v.batch) : ℕ × Shared (g.protocol v.batch.mode) × BatchLeak Report)) (g.desk.hides _ τ (g.runs run)).1 fun t _ y => ⟨by rwa [play_eq] at y, g.view_eq ..⟩
    refine cast (congrArg _ ?_) this
    erw [one]
    simp only [bind, pure, PMF.pure_bind, PMF.bind_map, comp_def]
    refine congrArg (PMF.map _ <| g.desk.online _ _ _ _ _ ·) (funext₂ fun n p => ?_)
    by_cases e : n = A.part.copy.1
    · simp [e, copies, Store.copy, Honest.offline, Honest.held, Protocol.Committers.held, Offline.at, Held.offline, Committed.Prover.held, bare, deafProver, g.one, back]
    · simp only [if_neg e, copies, Store.copy, List.lookup_cons, beq_false_of_ne e]; split; split; exacts [ite_self _, rfl, rfl]
  masks v τ run ok t _ kept := by unfold Honest.MasksFollow; rw [play_eq] at kept ⊢; rw [prover_eq]; exact ((g.desk.hides _ τ (g.runs run)).2.2 t kept).imp_right fun y _ => y
  abortOffline b s c _ := le_of_eq_of_le (tsum_congr fun _ => congrArg _ ((congrArg _ ((add_zero _).trans (if_pos rfl))).trans (add_zero _))) (g.store.stock.drops _ (c 0))
  abortOnline v run := by unfold Honest.attempt; simp only [attempts_eq]; exact g.desk.drops _ (g.runs run)
  leavesOffline b s c _ := KL.unguessable_none fun d ⟨i, p⟩ => by rcases i with _ | _ | i; exacts [g.store.stock.salted _ d (c 0) p, rfl, rfl]
  leavesOnline v τ run := Iop.Proof.unguessable_of (fun u => ((1, (zeros, u), B.told (g.back v).x v.batch) : ℕ × Shared (g.protocol v.batch.mode) × BatchLeak Report)) (g.desk.hides _ τ (g.runs run)).2.1
    (fun _ y => by rwa [play_eq] at y) (fun _ => g.view_eq ..) (fun _ => by rw [play_eq]; rfl) fun _ _ _ y => by rwa [play_eq]
abbrev honest := g.bare.ofUnsalted trees leaves
abbrev wide : ServiceTypes := { g.types with Randomness := A.Drawn × Salts }
abbrev node : Node Report := ⟨g.wide, _, _, _, _, fun m => (g.protocol m).salted, g.honest, idle (T := g.wide) g.honest, ⟨0, bounds.serves⟩, fun b => B.told (g.secret b, ()), B.admits⟩
omit g in
theorem few_hollow {X} {P : Committed ℕ X} (form : P.anchor.2 = hollowShape ∧ P.copy.2 = hollowShape ∧ P.publicFiles = [] ∧ P.copies = 1) (s) {q : P.Prover} (idle : ∀ u v c, ∃ r, (q.attempts s u v c).2 = .done r) :
    Few (P.release s q) 9 fun r => ∀ c, Few (r.statement c) 2 Any :=
  few_made (a := 1) (n := 0) ⟨by rw [form.1]; nofun, by rw [form.2.1]; nofun, form.2.2⟩ (by
    rw [form.1, form.2.1]; exact fun y m _ => by rw [show y = hollowShape by simpa using m, Fixed.build_one]; exact ⟨one_pos, fun _ => trivial⟩) s fun u v c _ _ _ => by obtain ⟨_, e⟩ := idle u v c; rw [e]; exact done trivial
omit g in
theorem few_two {W G} {p : Protocol W G V} {P} (has : p.safeguard = some P) {c : p.Committers} {a b} (u : ∀ s, Few (p.model.release s c.model) a fun r => ∀ c, Few (r.statement c) 2 Any)
    (v : ∀ s, Few (P.release s (c.safeguard P has)) b fun r => ∀ c, Few (r.statement c) 2 Any) :
    Few (p.release c) (p.randomString.length + a + b) fun r => (∀ c, Few (r.1.statement c) 2 Any) ∧ ∀ c, Few (r.2.statement c) 2 Any := by
  simp only [Protocol.release, Iop.Proof.pelim_of_some has]
  exact step (few_strings _) (fun s _ => step (u s) (fun _ x => step (v s) (fun _ y => done ⟨x, y⟩) (by omega)) (by omega)) (by omega)
theorem formed : g.honest.Form B.admits (larger sizes once) := by
  have good := g.store.stock; have few := g.plain.2.1
  refine form_ofUnsalted ⟨⟨good.draw, g.desk.quiet⟩, fun _ _ _ => rfl, fun m => ⟨(g.desk.plain m).2.1, (g.desk.plain m).2.2.1⟩, fun b s c _ d _ => ⟨FewAlg.queryBound (Q := Any) (step (m := DA)
    (few_two (p := g.protocol g.bare.first) (c := g.bare.committers g.bare.first b d) rfl (fun s => few_stated (few_same (.release (A.committer (g.secret b) d) default []) (good.asks _ d _).1)) fun s => few_hollow ⟨rfl, rfl, rfl, rfl⟩ s fun _ _ _ => ⟨_, rfl⟩)
    (fun _ _ => done trivial) (by (try dsimp only); omega)), List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ⟨⟨rfl, trivial, fun _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩⟩, ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩,
      ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => show (digestBytes (c 1).root ++ digestBytes (c 1).point ++ []).length = 64 by simp [length_digestBytes]⟩, Nat.one_pos, g.one.symm,
      fun _ _ _ => ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩⟩⟩⟩, fun v run t _ => ?_⟩
    ⟨⟨good.table.1, good.table.2.1⟩, fun b _ c d => List.forall_mem_cons.2 ⟨⟨good.table.2.2.1, fun _ => good.table.2.2.2, g.one.trans_lt good.table.1, (good.small (g.secret b) d (c 0)).2.2.2.2⟩,
      List.forall_mem_singleton.2 ⟨Nat.le_of_succ_le good.table.2.1, fun _ => Nat.le_of_succ_le good.table.2.1, good.table.1, [], ⟨Nat.zero_le _, nofun⟩, trivial⟩⟩,
      fun m _ _ _ _ => ⟨(g.desk.plain m).2.2.2, (g.desk.sends m).imp fun _ y => ⟨y.1, fun _ _ _ => y.2 ..⟩⟩⟩
  · obtain ⟨a, b', e, f, -⟩ := good.small (g.secret b) d (c 0)
    refine ⟨⟨a.1, a.2.1, fun τ => ⟨(a.2.2 τ).1.trans (Nat.le_add_left ..), (a.2.2 τ).2.1.trans (Nat.le_add_left ..), (a.2.2 τ).2.2.trans (Nat.le_add_left ..)⟩⟩, b', e, Nat.one_pos.trans_eq g.one.symm, rfl, fun i u v => ?_⟩
    obtain rfl : i = 1 := le_antisymm (v.trans g.one.le) u
    exact f
  have a := (g.desk.small (g.back v) t).1
  rw [attempts_eq, copies_eq]
  refine ⟨⟨a.1, a.2.1, fun τ => ⟨(a.2.2 τ).1.trans (Nat.le_add_right ..), (a.2.2 τ).2.1.trans (Nat.le_add_right ..), (a.2.2 τ).2.2.trans (Nat.le_add_right ..)⟩⟩,
    fun _ _ => FewAlg.queryBound (Q := Any) (step (m := DA) (a := asks + 1) (P := Any) (step (few_chain ..) (fun _ _ => step ((g.desk.turn ..).2 ..) (fun _ _ => done trivial) le_rfl) (by omega)) (fun _ _ => ?_) g.desk.quick)⟩
  rw [if_neg fun c => Bool.false_ne_true c.1]; exact done trivial
theorem few_first (m b) (r : A.Drawn × Salts) : Few ((g.protocol m).salted.release (g.honest.committers m b r)) (pieces.length + once.start + 9) fun r => (∀ c, Few (r.1.statement c) 2 Any) ∧ ∀ c, Few (r.2.statement c) 2 Any :=
  few_two (P := (hollow name).salted) rfl (fun s => few_stated (by exact (g.store.stock.asks (g.secret b) r.1 r.2).1)) fun s => few_hollow ⟨rfl, rfl, rfl, rfl⟩ s fun _ _ _ => ⟨_, rfl⟩
theorem few_later (m b) (r : A.Drawn × Salts) (i) : Few ((g.node.later.after m).release ((g.node.honest.afterLink g.node.later i ()).committers m b r)) (pieces.length + (2 * once.start + 2 * 0 + 7) + 9) fun r => (∀ c, Few (r.1.statement c) 2 Any) ∧ ∀ c, Few (r.2.statement c) 2 Any := by
  have plain := g.store.stock.plain
  have all : ∀ shape ∈ [A.part.anchor.2, A.part.copy.2], ∀ leaves, Few (shape.build leaves) once.start Any := few_trees (P := A.part.salted) (g.store.stock.asks (g.secret b) r.1 r.2).1 plain
  have u s := few_made (P := (deaf A.part).salted.via ⟨"", fun _ _ => .reject⟩) (n := 0) ⟨plain.1, plain.2.1, plain.2.2.1, plain.2.2.2⟩ all s (q := ((g.node.honest.afterLink g.node.later i ()).committers m b r).model) fun _ _ _ _ _ _ => done trivial
  have v s := few_hollow (P := (hollow name).salted.via ⟨"", fun _ _ => .reject⟩) ⟨rfl, rfl, rfl, rfl⟩ s (q := ((g.node.honest.afterLink g.node.later i ()).committers m b r).safeguard _ rfl) fun _ _ _ => ⟨_, rfl⟩
  exact few_two (p := g.node.later.after m) rfl u v
theorem nodeGood : Nonempty (g.node.Good { bounds with spare := 0 } (larger sizes once) 0 (4 * once.start + 6 * sizes.slots + 2 * asks + 40)) := by
  obtain ⟨h⟩ := (hides_ofUnsalted_iff g.bare trees leaves _ _ _).2 ⟨g.hides⟩
  have form := g.formed; have good := g.store.stock; have few := g.plain.2.1
  have none i : i ∉ Set.Icc 1 0 := fun m => absurd (m.1.trans m.2) (by decide)
  have online m b r t texts s u v c : (((g.honest.strategy m b r t texts).attempts s u v c).2).EvenLeaves := (Fixed.even (g.desk.turn ..).1).salted _
  have quick m b r t texts s u v c a trees file : Few (((g.honest.strategy m b r t texts).attempts s u v c).2.run a trees file) asks Any := few_run (g.desk.turn ..).2 ..
  have first := g.few_first; have later := g.few_later
  have side {a : Release ℕ} (u : ∀ c, Few (a.statement c) 2 Any) : Few (Star.sideOf a) 2 Any := step (u 1) (fun _ _ => done trivial) le_rfl
  have slots m := (g.desk.plain m).2.2.1
  refine ⟨h, form, ⟨fun i m => (none i m).elim, fun i m => (none i m).elim, fun _ _ _ _ => ∅, fun _ _ _ _ => le_rfl, fun _ _ _ => PMF.pure, fun i m => (none i m).elim, fun i m => (none i m).elim⟩,
    ⟨fun i m => (none i m).elim, fun b s z i _ kind => fresh_to (form.saltsOffline b s z i _ kind) (fun y => (y.1, y.2, fun m _ => y.2 m, fun i f z => ((g.node.honest.afterLink g.node.later i f).held g.bare.first b s z (lawOf g.honest.sample).support_nonempty.some).map fun y => (y.trim.copy, y.attempts)))
      (fun _ => rfl) fun _ _ => rfl, fun i m => (none i m).elim⟩, Nat.zero_le _, fun _ => ⟨good.plain, _, rfl, ⟨nofun, nofun, rfl, rfl⟩, g.plain.1⟩, trivial,
    fun m b r => ⟨fun s _ _ c => (good.even ..).salted _, ?_, online m b r⟩, fun m b r _ _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, online m b r⟩,
    ⟨by show pieces.length ≤ _; omega, fun b r => ⟨⟨Counted.mono (first _ b r) (fun _ _ => trivial) (by (try dsimp only); omega), step (first _ b r) (fun _ u => step (side u.1) (fun _ _ => step (side u.2) (fun _ _ => step (few_strings pieces) (fun _ _ => done trivial) (by (try dsimp only); omega)) (by (try dsimp only); omega)) (by (try dsimp only); omega)) (by (try dsimp only); omega)⟩,
      fun m t texts names => few_le (few_prove (by exact quick m b r t texts) (first m b r) good.plain.2.2.1 names) (by have := slots m; dsimp only; omega)⟩⟩,
    fun b r i _ => ⟨step (later _ b r i) (fun _ _ => done trivial) (by (try dsimp only); omega), fun m t texts names => few_le (few_prove (by exact quick m b r t texts) (later m b r i) good.plain.2.2.1 names) (by have := slots m; dsimp only; omega)⟩,
    fun m b r _ texts i _ kind => fresh_to (form.saltsOnline m b r texts i _ kind) (·.1) (fun _ => rfl) fun _ _ => rfl, fun b s z r m => ?_⟩
  · rintro _ ⟨⟩ s _ _ c; trivial
  have long i : (r.2 i).length = 32 := (length_tableOver (mem_withSalts.1 m).2).trans (ite_self _)
  exact List.forall_mem_cons.2 ⟨fun _ => long _, List.forall_mem_singleton.2 fun _ => long _⟩
end LoneGood
end FlashProve.Compiler.Keys
