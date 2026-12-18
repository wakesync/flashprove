-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysToyLinks.lean: one commitment with links, beside one that holds nothing, meets what the compiler asks. -/
import KL.KeysLinked
import KL.KeysRe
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
theorem salted_hides {T : ServiceTypes} {G X} {Tape} {P : T.Mode → Protocol T.Weights G V} {H : Honest P X Tape Report} {leak admits bounds} (h : H.Hides leak admits bounds) (trees leaves) :
    ∃ y : (H.ofUnsalted trees leaves).Hides leak admits bounds, y.abort = h.abort :=
  let ⟨y⟩ := (hides_ofUnsalted_iff H trees leaves leak admits bounds).2 ⟨h⟩
  ⟨{ y with
    abort := h.abort, rare := h.rare, abortOffline := fun x s c long => (abort_offline _ trees leaves _ _ _).le.trans (h.abortOffline x s c long)
    abortOnline := fun after run => let before : Before T X := { after with randomness := after.randomness.1 }
      (abort_online _ trees leaves before after.randomness.2).le.trans (h.abortOnline before ((runs_ofUnsalted _ trees leaves before _ admits).1 run).1) }, rfl⟩
/-- A `Desk` on renewed draws. -/
def Desk.renewed {X D D' : Type} (B : Desk X D V Report) (f : D' → D) : Desk X D' V Report := { B with attempts := fun m x d => B.attempts m x (f d) }
namespace LoneGood
variable {A : Store} {name : ℕ} {B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report} {vo : Report → Option V} {pieces trees leaves x z bounds sizes once asks} (g : LoneGood A name B vo pieces trees leaves x z bounds sizes once asks)
  {R : A.Renewal} {opens} (r : R.Good trees leaves (bounds.opens * bounds.serves) bounds.spare opens bounds.abort once)
theorem within : g.bare.Within trees leaves := have good := g.store.stock
  ⟨⟨good.table.1, good.table.2.1⟩, fun b _ c d => List.forall_mem_cons.2 ⟨⟨good.table.2.2.1, fun _ => good.table.2.2.2, g.one.trans_lt good.table.1, (good.small (g.secret b) d (c 0)).2.2.2.2⟩,
    List.forall_mem_singleton.2 ⟨Nat.le_of_succ_le good.table.2.1, fun _ => Nat.le_of_succ_le good.table.2.1, good.table.1, [], ⟨Nat.zero_le _, nofun⟩, trivial⟩⟩,
    fun m _ _ _ _ => ⟨(g.desk.plain m).2.2.2, (g.desk.sends m).imp fun _ y => ⟨y.1, fun _ _ _ => y.2 ..⟩⟩⟩
/-- After a link it is such a commitment again. -/
def anew : LoneGood R.store name (B.renewed fun d : (A.Drawn × A.Drawn) × Unit => (R.renew d.1.1 d.1.2, d.2)) vo pieces trees leaves x z bounds sizes once asks :=
  let f (v : (B.renewed fun d : (A.Drawn × A.Drawn) × Unit => (R.renew d.1.1 d.1.2, d.2)).Before) : B.Before := ⟨v.x, (R.renew v.d.1.1 v.d.1.2, v.d.2), v.string, v.a, v.b, v.batch⟩
  ⟨r.later, { g.desk with
    hides v := g.desk.hides (f v), drops v := g.desk.drops (f v), small v := g.desk.small (f v)
    sends m := (g.desk.sends m).imp fun _ y => ⟨y.1, fun _ _ => y.2 _ _⟩, turn m x d := g.desk.turn m x _ }, g.plain⟩
variable (R) in
def later : LinkStrategies (T := g.wide) (fun m => (g.protocol m).salted) Bool (B.Tape · × Salts) where
  links _ := ⟨⟨R.link.label, fun _ => R.link.rounds []⟩, ⟨"", fun _ _ => .reject⟩⟩
  Fresh := A.Drawn × Salts
  draw := withSalts A.draw trees leaves 32
  provers _ b d _ f := let p := (R.store.committer (g.secret b) (d.1, f.1)).salted (KL.mergeSalts d.2 f.2); let q := (hollowProver name).salted (KL.mergeSalts (KL.upper d.2) (KL.upper f.2))
    (⟨fun _ => p.copy [], fun _ => p.attempts []⟩, ⟨q.copy, q.attempts⟩)
  strategy m b d f := g.honest.strategy m b (R.renew d.1 f.1, d.2)
variable (R) in
abbrev linkedNode (budget : LinkBudget) : Node Report := { g.node with later := g.later R, budget }
def both (d : (A.Drawn × Salts) × A.Drawn × Salts) : (A.Drawn × A.Drawn) × Salts := ((d.1.1, d.2.1), KL.mergeBoth d.1.2 d.2.2)
theorem held_linked (i m b s c d f) : @Eq (List (Held ℕ)) ((g.honest.afterLink (g.later R) i f).held m b s c d)
    [((R.store.committer (g.secret b) (d.1, f.1)).held [] (c 0)).salted (KL.mergeSalts d.2 f.2), ((hollowProver name).held s (c 1)).salted (KL.mergeSalts (KL.upper d.2) (KL.upper f.2))] := rfl
abbrev parts (m : B.Mode) : Committed ℕ A.Secret × Option (Committed ℕ Unit) := let P := (g.later R).after m; (P.model, P.safeguard)
abbrev relinked (i : ℕ) := KL.relink (T := (g.anew r).wide) (Q := fun m => ((g.anew r).protocol m).salted) (g.anew r).honest g.parts (g.honest.atLink (g.later R) i).sample (g.honest.atLink (g.later R) i).committers both
theorem both_law (i) : (lawOf (g.honest.atLink (g.later R) i).sample).map both = lawOf (g.anew r).honest.sample := by
  change (lawOf (do pure (← withSalts A.draw trees leaves 32, ← withSalts A.draw trees leaves 32))).map _ = lawOf (withSalts (A.draw >>= fun d => A.draw >>= fun f => pure (d, f)) trees leaves 32)
  simp only [drawn_bind, drawn_pure, drawn_withSalts]
  conv_rhs => rw [saltLaw, ← KL.mergeBoth_table, ← saltLaw]
  simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, both]
  exact congrArg _ (funext fun a => PMF.bind_comm _ _ _)
theorem held_both (i m b s c d) : (g.relinked r i).held m b s c d = ((g.anew r).honest.held m b s c (both d)).map KL.keepHeld :=
  (g.held_linked i m b s c d.1 d.2).trans (congrArg₂ (fun u v => [u, v]) (KL.mergeBoth_low ..).1.symm (KL.mergeBoth_low ..).2.symm)
include r
theorem few_linked (i m b d f) : Few (((g.later R).after m).release ((g.honest.afterLink (g.later R) i f).committers m b d)) (pieces.length + once.start + 9) fun r => (∀ c, Few (r.1.statement c) 2 Any) ∧ ∀ c, Few (r.2.statement c) 2 Any := by
  have u s : Few (((g.later R).after m).model.release s ((g.honest.afterLink (g.later R) i f).committers m b d).model) once.start Any := (r.later.stock.asks (g.secret b) (d.1, f.1) (KL.mergeSalts d.2 f.2)).1
  have v s := few_hollow (P := (hollow name).salted.via ⟨"", fun _ _ => .reject⟩) ⟨rfl, rfl, rfl, rfl⟩ s (q := ((g.honest.afterLink (g.later R) i f).committers m b d).safeguard _ rfl) fun _ _ _ => ⟨_, rfl⟩
  exact few_two (p := (g.later R).after m) rfl (fun s => few_stated (u s)) v
theorem formLinks (links) : g.honest.FormLinks (g.later R) links B.admits (larger sizes once) where
  after i _ := by
    have free : (withSalts A.draw trees leaves 32).QueryBound 0 := withSalts_noQuery g.store.stock.draw ..
    have few := g.plain.2.1
    have := KL.plain_form (g.both_law r i) (g.held_both r i) (fun _ => rfl) (g.anew r).formed (noQuery_bind (fun _ => noQuery_bind (fun _ => by trivial) _ free) _ free) (fun _ _ _ => rfl)
      fun b d => FewAlg.queryBound (Q := Any) (step (m := DA) (g.few_linked r i _ b d.1 d.2) (fun _ _ => done trivial) (by dsimp only; omega))
    exact this
  saltsBefore b s c i replace resalts := freshIn_withSalts fun d =>
    KL.writes_beside resalts ((g.honest.strategy · b (d, default)), ((g.later R).strategy · b (d, default)), fun n f c => ((g.honest.afterLink (g.later R) n f).held g.bare.first b s c (d, default)).map fun held : Held ℕ => (held.trim.copy, held.attempts))
      (writes_list g.within.two resalts (length_held ..) (g.within.offline b s c d) i) fun σ => Prod.ext (congrArg (List.map Held.trim) (held_ofUnsalted _ trees _ _ b s c d σ)) (Prod.ext rfl (Prod.ext rfl
        (funext₃ fun n f c => by
          dsimp only; erw [held_linked, held_linked]
          exact congrArg₂ (fun u v => [u, v]) (Prod.ext rfl (funext fun e => by cases e <;> rfl)) (Prod.ext rfl (funext fun e => by cases e <;> rfl)))))
  saltsOfLink n _ b s c d i replace resalts keeps := freshIn_withSalts fun f =>
    KL.writes_beside resalts ((g.later R).strategy · b d (f, default)) (KL.writes_links g.within.two ((g.anew r).within.offline b s c (d.1, f)) resalts keeps d.2 i)
      fun σ => Prod.ext (congrArg (List.map Held.trim) ((g.held_linked n _ b s c d (f, σ)).trans (congrArg₂ (fun u v => [u, v])
        (Held.salted_congr _ fun n lt _ => by interval_cases n <;> simp [KL.mergeBoth, KL.mergeSalts]) (Held.salted_congr _ fun n lt _ => by interval_cases n <;> simp [KL.upper, KL.mergeBoth, KL.mergeSalts])))) rfl
omit r in
theorem empty_at (p) : empty.at p = empty := congrArg (Offline.mk _ _ _ _) (funext₂ fun _ _ => ite_self _)
/-- With spare places of the anchor. -/
def hidesAll : g.bare.Hides (fun b v => PMF.pure (B.told (g.secret b, ()) v)) B.admits bounds :=
  { g.hides with
    offline _ c := (r.offline (c 0)).map ([·, empty])
    commitments b s c at' starts small := by
      have := dominated_on (kept' := g.bare.KeptOffline g.bare.first b s c) (v' := fun d => [((g.held b d (c 0)).offline (c 0).tosses).at (at' 0), (((hollowProver name).held s (c 1)).offline (c 1).tosses).at (at' 1)]) ([·, empty])
        (r.hides (g.secret b) (c 0) (at' 0) (small 0)) fun d _ y => ⟨y (_, 0) (.head _), by rw [hollow_offline, empty_at]⟩
      refine cast (congrArg _ ?_) this
      rw [PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun o => congrArg (fun u => [_, u]) (empty_at _).symm) }
theorem hidesLinks {h : g.honest.Hides (fun b v => PMF.pure (B.told (g.secret b, ()) v)) B.admits bounds} (e : h.abort = fun _ => bounds.abort) (links) : Nonempty (g.honest.HidesLinks (g.later R) h links opens) := by
  obtain ⟨h', e'⟩ := salted_hides (g.anew r).hides trees leaves
  have after i : ∃ y : (g.honest.atLink (g.later R) i).Hides (fun b v => PMF.pure (B.told (g.secret b, ()) v)) B.admits { bounds with spare := 0 }, y.abort = h'.abort := by
    have := KL.plain_hides (g.both_law r i) (g.held_both r i) (fun _ => rfl) h' fun _ _ => rfl
    exact this
  choose after same using after
  let F (o : Offline ℕ) : List (Offline ℕ) := [{ o with table n := if n = 1 then o.table 1 else fun _ => [] }, empty]
  have shown i b s c d f : @Eq (List (Offline ℕ)) ((g.honest.afterLink (g.later R) i f).offline g.bare.first b s c d) [((R.store.committer (g.secret b) (d.1, f.1)).held [] (c 0)).offline (c 0).tosses, empty] := by
    unfold Honest.offline; erw [held_linked]; exact congrArg₂ (fun u v => [u, v]) (Held.offline_salted ..) ((Held.offline_salted ..).trans (hollow_offline ..))
  refine ⟨{
    after := fun i _ => after i
    abort := fun i _ => ((same i).trans (e'.trans e.symm)).le
    places := fun _ _ c _ => r.places (c 0)
    few := fun _ _ _ _ => r.few _
    law := fun _ _ c known => (r.law (c 0) (known.headD empty)).map F
    link := fun i _ b s setup c d at' before small => ?_
    leaves := fun i _ b s setup c d before => KL.unguessable_none fun f (j, p) => ?_ }⟩
  · intro cut known
    have zero : at' 0 0 = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (small 0 0))
    have first : known.headD empty = ((g.held b d.1 (setup 0)).offline (setup 0).tosses).at fun n => if n = 0 then r.places (c 0) else ∅ :=
      congrArg (fun l => (cut (fun _ copy => if copy = 0 then r.places (c 0) else ∅) l).headD empty) (offline_ofUnsalted g.bare trees leaves g.bare.first b s setup d)
    have kept := before.kept; erw [kept_ofUnsalted] at kept
    let held (f : A.Drawn) := (R.store.committer (g.secret b) (d.1, f)).held [] (c 0)
    have := dominated_on (kept' := fun f => ((held f).play (c 0).tosses).result.2) (v' := fun f => [((held f).offline (c 0).tosses).at (at' 0), empty]) F
      (r.ties (g.secret b) d.1 (setup 0) (c 0) (at' 0 1) (mem_withSalts.1 before.drawn).1 (kept (_, 0) (.head _)) (before.same 0).1 (before.same 0).2 (small 0 1)) fun f _ y => ⟨y, congrArg (fun t => [Offline.mk _ _ _ _ t, empty]) (funext₂ fun n p => by
        rcases n with _ | _ | n
        · simp [zero]
        · rfl
        · simp [held, Held.offline, Committed.Prover.held, Committed.via, g.one])⟩
    rw [first]
    refine fun seen => le_trans (Iop.Proof.event_mono fun f _ m => ?_) (((dominated_withSalts (trees := trees) (leaves := leaves) (first := 32) (fun _ => rfl) fun _ => rfl).2 this seen).trans_eq (congrFun (congrArg _ ?_) _))
    · have y := m.1; unfold Honest.KeptOffline at y; dsimp only at y; erw [held_linked] at y
      refine ⟨(congrArg (·.2) (Held.play_salted _ _ _).2.1).symm.trans (y (_, 0) (.head _)), .trans ?_ m.2⟩
      dsimp only; erw [shown]; exact congrArg (fun u => [_, u]) (empty_at _).symm
    rw [PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun o => congrArg₂ (fun t u => [Offline.mk _ _ _ _ t, u]) (funext₂ fun n p => by by_cases e : n = 1 <;> simp [e, Offline.at, Rider.only]) (empty_at _).symm)
  · dsimp only; erw [held_linked]
    rcases j with _ | _ | j
    exacts [(congrFun (Held.play_salted _ _ _).leaves.1 p).trans (r.later.stock.salted _ (d.1, f.1) (c 0) p), rfl, rfl]
theorem linkedGood {budget : LinkBudget} (room : budget.links * opens ≤ bounds.spare) : Nonempty ((g.linkedNode R budget).Good bounds (larger sizes once) opens (4 * once.start + 6 * sizes.slots + 2 * asks + 40)) := by
  obtain ⟨old⟩ := g.nodeGood
  obtain ⟨h, e⟩ := salted_hides (g.hidesAll r) trees leaves
  obtain ⟨l⟩ := g.hidesLinks r e budget.links
  have few := g.plain.2.1; have slots m := (g.desk.plain m).2.2.1
  have quick m b d t texts s u v c a trees file : Few (((g.honest.strategy m b d t texts).attempts s u v c).2.run a trees file) asks Any := few_run (g.desk.turn ..).2 ..
  exact ⟨h, old.form, l, g.formLinks r _, room, old.plain, withSalts_noQuery g.store.stock.draw .., old.even,
    fun m b d _ f => ⟨fun _ _ _ _ => ⟨(r.later.stock.even _ (d.1, f.1) ..).salted _, trivial⟩, (old.even m b _).2.2⟩, old.turn,
    fun b d i f => ⟨step (g.few_linked r i _ b d f) (fun _ _ => done trivial) (by omega), fun m t texts names => few_le (few_prove (by exact quick m b _ t texts) (g.few_linked r i m b d f) g.store.stock.plain.2.2.1 names) (by have := slots m; dsimp only; omega)⟩,
    fun m b d f => old.seats m b _ (), old.long⟩
end LoneGood
end FlashProve.Compiler.Keys
