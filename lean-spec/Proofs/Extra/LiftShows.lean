-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftCalls
import Proofs.Extra.LiftLate
import Proofs.Extra.LiftStand

/-! A prover with a state that shows requests and bits later plays a script against the implementation's service. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.Shared
open Statements Proofs.Prover Proofs.Joint Proofs.Core.At
open FlashProve.Compiler (endRule openingAt bitsInTurn)
open FlashProve.Compiler.Later (everyone)

abbrev lateFace (M B' : Type) : VerifiableInference.Interface := ((keyedFace M B').withBits (Bytes × Option ℕ)).later
def stringsOf (setup : Setups) (z : KeyedTurn) : Option ProofStrings := (z.bind (·.getLeft?)).map (pageFiles setup ·.2.1)

variable {Mode A Keys K X Pf M B' : Type} (F : Calls Mode A K X Pf) (τ : Turns Mode M) (read : B' → A × (Mode → Setups))

@[reducible] def script : Script (lateFace M B') K X Pf (Option (Option ℕ) ⊕ Option (VerifiableInference.ClientRequest × Bool)) where
  M := (Mode → Setups) × List (Setups × KeyedTurn × Digest)
  begin c p := (F.key c (read p).1, (read p).2, [])
  mode y := (F.call y).getLeft?.map τ.mode
  input z := (turnInput z).getD []
  note m y z d := (m.1, (F.call y).elim (fun μ => m.2 ++ [(m.1 μ, z, d)]) fun _ => m.2)
  asks y := (F.call y).elim (fun _ => []) fun z => (z.1, .inl z.2.1, .inl (some (some z.2.2.2))) :: (z.2.2.1.map fun r => (z.1, .inr z.2.1, .inr (some (⟨r.1.nonce, r.2 :: r.1.prompt, r.1.output⟩, true)))).toList
  answer m y l := (F.call y).elim (fun μ => let z := m.2.getLast?.bind (·.2.1); F.turn y (pageTurnFile (m.1 μ) ((τ.slots μ).getD 0) z) (stringsOf (m.1 μ) z)) fun z => F.shown y <| m.2[z.1]?.bind fun w =>
    (stringsOf w.1 w.2.1).map (·, (l[1]?.join.bind (·.getRight?)).elim [] fun p => (pageTurnPackage w.1 w.2.2 w.2.1 p.2.1).elim [] (·.slotString), (l[0]?.join.bind (·.getLeft?)).elim [] (·.1))

variable (requests : X → List ClientRequest) (score : Mode → ClientRequest → Option ℕ)
def Calls.members (y : X) : List VerifiableInference.ClientRequest := (F.call y).elim (fun μ => (requests y).map (withScore (score μ))) fun _ => []

theorem script_batches (l) : (script F τ read).batches (F.members requests score) l = (F.turns requests l).map fun b => ⟨τ.mode b.1, (b.2.map (withScore (score b.1))).map (·, false)⟩ := by
  rw [Calls.turns, List.map_filterMap]
  refine congrArg (List.filterMap · l) (funext fun y => ?_)
  unfold Script.batchOf Calls.members; dsimp only; cases F.call y <;> rfl

structure Past (Mode : Type) where
  turn : Mode × List ClientRequest
  file : KeyedTurn
  digest : Digest
  logged : Logged
  opened : ℕ → Option (Bytes × Option ℕ)
  held : List (VerifiableInference.ClientRequest × Option (ℕ × Option Bytes) × Option (Bytes × Option ℕ))
def Past.Agrees (setup : Setups) (r : Past Mode) : Prop := r.logged.1.map (·.1) = stringsOf setup r.file ∧ (∀ e ∈ r.logged.1, ∀ slot : ℕ, e.2[slot]?.getD [] = (r.opened slot).elim [] (·.1)) ∧
  ∀ i < r.turn.2.length, ∃ q ∈ r.held[i]?, r.logged.2 i = pageTurnPackage setup r.digest r.file q.2.1

variable {Z : StatefulProver Keys K X Pf} {S : Service (turnFace Mode A)} {score} {admits : Mode → List ClientRequest → Prop} {leak : Batch Mode → PMF (List (Option ℕ × ℕ) × List ℕ)} {bits : Mode → List ClientRequest → List ℕ} {t : ℕ}

variable (Z S) in
/-- As Acts, where only batches are logged with their openings. -/
def Calls.Follows (x : Z.Secrets) (keys : Keys) (h : Hash) : Prop :=
  ∃ All : List X → List Logged → S.State → Z.State → Prop, Coupled (fun a b => F.key a.1 a.2.1 = b.1 ∧ All [] [] a.2.2 b.2) (S.start.run h) ((Z.start keys x).run h) ∧
    ∀ earlier log y u s t, log.length = (F.turns requests earlier).length → Z.Admits x earlier y u → All earlier log s t →
      (∀ m, F.call y = .inl m → Coupled (fun a b => ∃ e₀ e, S.ask a.2.2 log.length () = .done (e₀, a.2.2) ∧ (e = none ∨ e = e₀) ∧ (e.isSome ↔ ∃ f, a.1 = some (.inl f)) ∧ b.1 = F.turn y a.1 (e.map (·.1)) ∧ All (earlier ++ [y]) (log ++ [(e, a.2.1)]) a.2.2 b.2)
        ((S.batch s m (requests y)).run h) ((Z.prove keys t y u).run h)) ∧
      ∀ z, F.call y = .inr z → ∃ t', (Z.prove keys t y u).run h = PMF.pure (F.shown y (lookUp log z), t') ∧ All (earlier ++ [y]) log s t'

theorem Calls.Acts.follows {x keys h} (k : F.Acts requests Z S x keys h) : F.Follows requests Z S x keys h :=
  k.imp fun _ => .imp_right fun k l log y u s t a b c => (k l log y u s t a b c).imp_left fun k m e => (k m e).mono fun _ _ _ _ ⟨e, k⟩ => ⟨e, e, k.1, .inr rfl, k.2⟩

theorem script_plays {Mode' B : Type} {Z' : Src Mode' B} {Y : Adds Mode' B M B'} (plain : Plain Y) {x h keys} (starts : Starts τ score S Z' admits h Y read) (acts : F.Follows requests Z S x keys h)
    (fair : ∀ earlier y u, Z.Admits x earlier y u → F.Fair requests score admits τ.slots bits t earlier y) :
    (script F τ read).Plays (F.members requests score) (VerifiableInference.Service.withBits (I := keyedFace M B') () openingAt (fun _ => none) ((Z'.recast Y).underRule endRule :)).later x keys h := by
  obtain ⟨All, first, turn⟩ := acts
  refine ⟨fun earlier σ t => ∃ (past : List (Past Mode)) (a : S.State) (k : Y.Known) (b : Z'.State), σ.1.2 = past.map (fun r => (σ.1.1 r.turn.1, r.file, r.digest)) ∧ σ.2 = (((k, past.map (·.file), b), past.map (·.opened)), past.map (·.held)) ∧
    F.turns requests earlier = past.map (·.turn) ∧ (∀ r ∈ past, r.Agrees (σ.1.1 r.turn.1)) ∧ All earlier (past.map (·.logged)) a t ∧
    ∃ R, Sim score S Z' admits h τ.slots (nowOf τ h Y k σ.1.1) R ∧ R (past.map fun r => (r.turn.1, r.file)) a b, fun _ f g k => ?_, ?_⟩
  · erw [run_bind', run_bind', run_endRuled, run_bind']
    simp only [run_bind', Src.run_step, PMF.pure_bind, run_done, PMF.bind_bind]
    exact glue starts first fun a b c s t => k _ _ ⟨(congrArg₂ F.key s.1 s.2.1).symm.trans t.1, [], _, _, _, rfl, rfl, rfl, nofun, t.2, s.2.2⟩
  rintro earlier y u ⟨⟨setup, _⟩, _⟩ t ok ⟨past, a, k, b, e₁, e₂, turns, agree, all, R, sim, r⟩ _ f g next
  dsimp only at e₁ e₂ agree sim; subst e₁ e₂
  have fine := fair earlier y u ok
  obtain ⟨onTurn, onShow⟩ := turn earlier _ y u a t (by simp [turns]) ok all
  rcases c : F.call y with μ | ⟨j, slot, shown, bit⟩ <;> rw [Calls.Fair, c] at fine
  · refine .trans ?_ (glue (sim.batch _ a b _ _ r fine.2) (onTurn μ c) (f := fun w => let z := (nowOf τ h Y k setup).file μ w.1
      ((((Z'.recast Y).underRule endRule).part (k, past.map (·.file) ++ [z], w.2.2) past.length ()).run h).bind fun p =>
        f (F.turn y (pageTurnFile (setup μ) ((τ.slots μ).getD 0) z) (stringsOf (setup μ) z), (setup, past.map (fun r => (setup r.turn.1, r.file, r.digest)) ++ [(setup μ, z, h ((turnInput z).getD []))]),
          (p.2, past.map (·.opened) ++ [fun slot => p.1.bind (openingAt · slot)]), past.map (·.held) ++ [((requests y).map (withScore (score μ))).zipIdx.map fun q => (q.1, w.2.1 q.2, none)])) ?_)
    · simp only [Script.stepIn, Script.step, c, Sum.getLeft?_inl, Option.map_some, Option.elim_some, Sum.elim_inl, Script.parts, Wrapper.bind_is, Wrapper.pure_is, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def,
        Script.batchOf, Calls.members, List.map_map, List.getLast?_concat, Option.bind_some]
      erw [run_bind', run_bind', run_endRuled, run_bind']
      simp only [run_bind', Src.run_step, PMF.pure_bind, run_done, PMF.bind_bind, plain.packages, List.length_map]
      rfl
    rintro v w π ⟨file, packages, r'⟩ ⟨_, e, bitCheck, or, full, out, all'⟩
    obtain ⟨e', bitCheck', part⟩ := sim.bitCheck _ _ _ [] _ _ r'
    simp only [List.length_map] at bitCheck bitCheck' part
    rw [bitCheck'] at bitCheck
    obtain rfl := (Prod.mk.inj (RandomizedAlgorithm.done.inj bitCheck)).1
    dsimp only
    erw [run_endRuled, run_bind', part]
    simp only [run_done, PMF.pure_bind]
    rw [← List.length_map (f := (·.file)) («as» := past), List.getElem?_concat_length, Option.bind_some, plain.part]
    generalize (nowOf τ h Y k setup).file μ w.1 = z at *
    have strings : e.map (·.1) = stringsOf (setup μ) z := by
      rw [file] at full
      obtain rfl | rfl := or <;> obtain _ | e' := e' <;> obtain _ | z | z := z <;> first | rfl | simp [pageTurnFile] at full
    let new : Past Mode := ⟨(μ, requests y), z, h ((turnInput z).getD []), (e, v.2.1), fun slot => (e'.map (newPart z)).bind (openingAt · slot),
      ((requests y).map (withScore (score μ))).zipIdx.map fun q => (q.1, w.2.1 q.2, none)⟩
    refine next _ _ ⟨by rw [out, file]; exact congrArg _ strings.symm, past ++ [new], _, k, w.2.2, by simp [new], by simp [new], by rw [List.map_append, ← turns]; simp [Calls.turns, c, new],
      List.forall_mem_append.2 ⟨agree, List.forall_mem_singleton.2 ⟨strings, ?_, fun i lt => ?_⟩⟩, by rw [List.map_append]; exact all', R, sim, by rw [List.map_append]; exact r'⟩
    · obtain rfl | rfl := or <;> obtain _ | e' := e' <;> rintro _ ⟨⟩ slot
      simp only [new, Option.map_some, Option.bind_some, openingAt, pageEvidence, Function.comp]
      cases (newPart z e').2.1[slot]? <;> rfl
    · exact ⟨(withScore (score μ) (requests y)[i], w.2.1 i, none), by simp [new, show i < (requests y).length from lt], packages _ (fun input e => congrArg (h <| ·.getD []) e) i lt⟩
  obtain ⟨t', made, all'⟩ := onShow _ c
  obtain ⟨_, at', -, -, -, placed⟩ := fine
  rw [turns, List.getElem?_map] at at'
  obtain ⟨r₀, e, rfl⟩ := Option.map_eq_some_iff.1 at'
  obtain ⟨p₁, p₂, p₃⟩ := agree r₀ (List.mem_of_getElem? e)
  rw [made, PMF.pure_bind]
  refine Eq.trans ?_ (next (_, (setup, past.map fun r => (setup r.turn.1, r.file, r.digest)), _) _ ⟨rfl, past, a, k, b, rfl, rfl, by rw [← turns]; simp [Calls.turns, c], agree, all', R, sim, r⟩)
  have opens : ((r₀.opened slot).map (Sum.inl (β := VerifiableInference.ClientRequest × Option (ℕ × Option Bytes) × Option (Bytes × Option ℕ)))).bind (·.getLeft?) = r₀.opened slot := by cases r₀.opened slot <;> rfl
  dsimp only at e p₁
  obtain _ | q := shown
  on_goal 2 => obtain ⟨w, p₄, p₅⟩ := p₃ slot (List.getElem?_eq_some_iff.1 (placed q rfl).1).1; replace p₄ : r₀.held[slot]? = some w := p₄
  all_goals
    simp only [Script.stepIn, Script.step, c, Sum.getLeft?_inr, Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, Sum.elim_inr, Option.toList, Script.parts, Wrapper.bind_is, Wrapper.pure_is, PMF.bind_bind, PMF.pure_bind,
      VerifiableInference.Service.later, VerifiableInference.Service.withBits, run_bind', run_done, List.getElem?_map, e, Option.bind_some, lookUp, ← p₁, Option.map_map]
    refine congrArg (fun z => f (F.shown y z, _)) (Option.map_congr fun z m => ?_)
    simp [*, p₂ z m slot]

variable {slots : Mode → Option ℕ} (D : LateStand Mode A slots)
variable (Keys) in
def Calls.simulator : StatefulSimulator Keys K X Pf := (script F ⟨D.mode, slots⟩ D.read).simulator Keys D.shower.program

/-- The simulator reads only what the calls read. -/
def Calls.Blind (S : StatefulSimulator Keys K X Pf) : Prop := ∀ σ y y', F.call y = F.call y' → F.turn y = F.turn y' → F.shown y = F.shown y' → S.simulateProof σ y = S.simulateProof σ y'
theorem Calls.blind : F.Blind (F.simulator Keys D) := fun σ y y' a b c => by simp only [Calls.simulator, Script.simulator, Script.step, a, b, c]

/-- **Zero knowledge after given answers**, for t turns and any number of showings. -/
theorem Calls.hides' {T ε n k} (backs : D.toStand.Backs S score admits leak T t (n + t) ε) (session : Z.Session n k) (keys)
    (splits : ∀ m l, admits m l → l.length ≤ 2 ^ 32 ∧ leak ⟨m, l.map (·, true)⟩ = PMF.pure (l.zipIdx.map (Prod.map (score m) id), bits m l))
    (acts : ∀ f, F.Follows requests Z S session.secrets keys (HashCore.ZK.ovr T f)) (fair : ∀ earlier y u, Z.Admits session.secrets earlier y u → F.Fair requests score admits slots bits t earlier y) :
    Under T (session.real keys).run (ideal (F.simulator Keys D) session keys).run (ε + opened n t + lateError (n + t) t) := by
  obtain ⟨_, _, Z', Y, takes, tells, parts, plain, room, starts, told, near⟩ := backs
  have key m l (a : admits m l) : takes (D.mode m) (l.map (withScore (score m))) ∧ ∀ l' : List (_ × Bool), l'.map (·.1) = l.map (withScore (score m)) →
      tells (everyone ⟨D.mode m, l'⟩) = (D.join (D.mode m) (l'.map fun r => (score m (pageOf r.1)).isSome), (slots m).map fun _ => bits m l) := by
    obtain ⟨u, z, v, -, w⟩ := told ⟨m, l.map (·, true)⟩ (by simpa [Function.comp_def] using a)
    obtain rfl : z = _ := (PMF.mem_support_pure_iff ..).1 ((splits m l a).2 ▸ v ▸ (PMF.mem_support_pure_iff ..).2 rfl)
    refine ⟨by simpa [Function.comp_def] using u, fun l' e => ?_⟩
    rw [everyone, show l'.map (·.1, true) = (l'.map (·.1)).map (·, true) by simp, show l'.map (fun r => (score m (pageOf r.1)).isSome) = (l'.map (·.1)).map fun r => (score m (pageOf r)).isSome by simp, e, D.joins]
    simp only [List.map_map] at w ⊢
    refine w.trans (Prod.ext (congrArg (Option.map · _) (funext fun _ => Prod.ext ?_ ?_)) rfl)
    exacts [List.ext_getElem (by simp) (by simp [pageOf, withScore]), List.ext_getElem (by simp) (by simp)]
  let Own (b : VerifiableInference.Batch D.M) (f : _ → Bool) := (tells (everyone b)).1 = D.join b.mode (b.members.map (f ·.1))
  have own m l l' a e : Own ⟨D.mode m, l'⟩ (Classical.epsilon (Own ⟨D.mode m, l'⟩)) := Classical.epsilon_spec ⟨fun r => (score m (pageOf r)).isSome, congrArg (·.1) ((key m l a).2 l' e)⟩
  have late := Near.late (I := keyedFace D.M D.B') D.shower (check := fun b => (tells (everyone b)).2) (own := fun b => Classical.epsilon (Own b))
    (near.fewer (admits := fun μ l' => ∃ m l, admits m l ∧ μ = D.mode m ∧ l' = l.map (withScore (score m))) (by rintro _ _ ⟨m, l, a, rfl, rfl⟩; exact (key m l a).1)) room (by
      rintro ⟨_, l'⟩ ⟨m, l, a, ⟨⟩, e⟩
      exact ⟨by have := congrArg List.length e; have := (splits m l a).1; simp only [List.length_map] at *; omega, congrArg PMF.pure (Prod.ext (own m l l' a e) rfl)⟩) (k * 2)
  refine Script.hides _ (F.members requests score) _ session keys late D.shower.mimics (fun l y u a => ?_) fun f => script_plays F _ _ requests plain (starts _) (acts f) fair
  have fine := fair l y u a
  simp only [script_batches, List.length_map, Calls.members]
  rcases c : F.call y with μ | ⟨j, slot, shown, bit⟩ <;> rw [Calls.Fair, c] at fine
  · exact ⟨by rintro _ ⟨⟩; exact ⟨fine.1, _, _, fine.2, rfl, rfl⟩, Nat.zero_le _, nofun⟩
  obtain ⟨⟨m, l₀⟩, at', ok, live, right, placed⟩ := fine
  obtain ⟨n₀, live⟩ := Option.isSome_iff_exists.1 live
  dsimp only at at' ok live right placed
  let l' := (l₀.map (withScore (score m))).map (·, false)
  have e : l'.map (·.1) = l₀.map (withScore (score m)) := by simp [l']
  have here : ((F.turns requests (l ++ [y])).map fun b => (⟨D.mode b.1, (b.2.map (withScore (score b.1))).map (·, false)⟩ : VerifiableInference.Batch D.M))[j]? = some ⟨D.mode m, l'⟩ := by
    rw [List.getElem?_map, show F.turns requests (l ++ [y]) = F.turns requests l by simp [Calls.turns, c], show _ = some _ from at']; rfl
  refine ⟨nofun, by cases shown <;> simp, List.forall_mem_cons.2 ⟨⟨_, here, _, rfl, ?_⟩, ?_⟩⟩
  · simp only [(key m l₀ ok).2 l' e, live, bitsInTurn, Option.map_some, right]
  obtain _ | q := shown; · nofun
  obtain ⟨p₁, p₂⟩ := placed q rfl
  have p₃ : l'[slot]? = some (withScore (score m) q.1, false) := by simp only [l', List.getElem?_map, p₁, Option.map_some]
  have p₄ := (congrArg (·.1) ((key m l₀ ok).2 l' e)).symm.trans (own m l₀ l' ok e)
  simp only [D.joins, live, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.map_inj_left] at p₄
  have p₅ := p₄.1 _ (List.mem_of_getElem? p₃)
  refine List.forall_mem_singleton.2 ⟨_, here, _, ?_, rfl⟩
  simp only [VerifiableInference.Batch.toldAt, p₃, Option.map_some, ← p₅]
  simp [withScore, pageOf, p₂]

theorem Calls.hides {T ε n k} (backs : D.toStand.Backs S score admits leak T t (n + t) ε) (session : Z.Session n k) (keys)
    (splits : ∀ m l, admits m l → l.length ≤ 2 ^ 32 ∧ leak ⟨m, l.map (·, true)⟩ = PMF.pure (l.zipIdx.map (Prod.map (score m) id), bits m l))
    (acts : ∀ f, F.Acts requests Z S session.secrets keys (HashCore.ZK.ovr T f)) (fair : ∀ earlier y u, Z.Admits session.secrets earlier y u → F.Fair requests score admits slots bits t earlier y) :
    Under T (session.real keys).run (ideal (F.simulator Keys D) session keys).run (ε + opened n t + lateError (n + t) t) :=
  F.hides' requests D backs session keys splits (fun f => (acts f).follows) fair

end Proofs.Core.Shared
