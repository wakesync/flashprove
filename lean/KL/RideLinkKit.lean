-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideLinkKit.lean: for services with roots: what the start shows, hash queries, keys and the sum of the errors. -/
import KL.RideLinkGiven
import KL.FinalKeys
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler Ride
variable {I : Interface} {X : Type} {s : Service I} {m : s.State → RandomizedOracleAlgorithm X}
theorem asks_also {a b c n} (k : s.AsksAtMost a b c) (few : ∀ σ, (m σ).QueryBound n) : (s.also m).AsksAtMost (a + n) b c := by
  have all {α β : Type} {f : α → RandomizedOracleAlgorithm β} {P : α → Prop} {Q : β → Prop} (u : RandomizedOracleAlgorithm α) (h : u.Always P) (k : ∀ a, P a → (f a).Always Q) : (u.bind f).Always Q := by
    induction u with
    | done => exact k _ h
    | query _ _ ih | sample _ _ ih => exact fun d => ih d (h d)
  obtain ⟨R, x, y, z⟩ := k
  exact ⟨R, ManyProofsKit.qb_bind x fun _ => qb_done (few _) _, all _ y fun _ r => all _ (KL.always_true _) fun _ _ => r, z⟩
theorem asks_more {a b c a' b'} (k : s.AsksAtMost a b c) (u : a ≤ a') (v : b ≤ b') : s.AsksAtMost a' b' c :=
  let ⟨R, x, y, z⟩ := k; ⟨R, QueryBound.mono' _ u x, y, fun σ r => ⟨fun _ _ => ((z σ r).1 _ _).imp_left (QueryBound.mono' _ v), (z σ r).2⟩⟩
variable {A B : Type} {n : ℕ} {S : Fin (n + 1) → Service I} {Y : _ → ServiceSimulator I A B} {limits : Limits I.Mode} (keys : Option (KL.KeyPlan I.Call))
/-- From each service to the one that draws among them, from keys or not, under the rule. -/
theorem keyed_holds {P} (blind : ∀ hash view log, P hash view → P hash { view with queryLog := log }) (k : ∀ i, HoldsInEveryRun (S i) limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → P hash view) :
    HoldsInEveryRun ((KL.Final.fromKeys keys (KL.drawnService S)).underRule endRule) limits P :=
  have : HoldsInEveryRun (KL.Final.fromKeys keys (KL.drawnService S)) limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → P hash view := by
    obtain _ | K := keys; exacts [KL.drawn_holds k, (derivedViewsAreViews _ _).2 _ (KL.drawn_holds k)]
  fun run h view seen => Compiler.Proof.underRule_of_found this (fun _ _ _ y _ e => blind _ _ _ (y _ e)) run h view seen h rfl
theorem keyed_hides {leak a b e e' price} (k : ∀ i, (S i).AsksAtMost a b 0 ∧ ZeroKnowledgeBy (Y i) (S i) leak limits e) (small : e + 1 / 2 ^ 250 ≤ e') (cheap : KL.KeyPlan.price (limits.queries + a + limits.batches * b) limits.batches ≤ price) :
    ZeroKnowledgeBy (KL.drawnSimulator Y) ((KL.Final.fromKeys keys (KL.drawnService S)).underRule endRule) leak limits (e' + if keys.isSome then price else 0) := by
  have hides := KL.drawn_hides fun i => (k i).2
  obtain _ | K := keys
  · exact fun run => (hides.underRule endRule_rare run).imp_left (·.trans (small.trans le_self_add))
  exact fun run => (((derivedDrawsHide _ _ (KL.drawn_asks fun i => (k i).1) (K.costs _ _ _)).2 _ _ _ hides).underRule endRule_rare run).imp_left (·.trans ((add_right_comm ..).trans_le (add_le_add small cheap)))
end VerifiableInference
namespace FlashProve.Compiler.Ride
open VerifiableInference Counted
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report ι : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {R : ι → Rider (protocol honest.first).Name Secrets T.Randomness} {l : List ι} {x : Secrets}
theorem roots_asks {r a n e Q} (free : ∀ i, (R i).draw.QueryBound 0 ∧ (R i).tape.QueryBound 0) (made : Few (released honest x r) a fun y => (∀ c, Few (y.1.statement c) 2 Any) ∧ ∀ c, Few (y.2.statement c) 2 Any)
    (string : Few (drawString (protocol honest.first).randomString) n Q) (each : ∀ i o s (y : Release _), (∀ c, Few (y.statement c) 2 Any) → Few ((R i).make x r o s y) e Any) :
    (roots honest R l x r).QueryBound (a + n + l.length * e) := by
  have owns {β : Type} {q} : ∀ (l : List ι) (f : List (Σ i, (R i).Own) → RandomizedOracleAlgorithm β), (∀ os : List _, os.length = l.length → (f os).QueryBound q) →
      ((l.mapM fun i => (R i).own.bind fun o => .done (⟨i, o⟩ : Σ i, (R i).Own)).bind f).QueryBound q := fun l => by
    induction l with
    | nil => exact fun f k => k [] rfl
    | cons i l ih =>
      intro f k
      simp only [List.mapM_cons, bind, pure, Ride.assoc]
      exact QueryBound.bind' (fun o => ih _ fun os e => k _ (congrArg (· + 1) e)) _ (withSalts_noQuery (withSalts_noQuery (quiet_pair (free i).1 (free i).2) ..) ..)
  refine owns l _ fun os len => FewAlg.queryBound (Q := Any) (step (m := DeterministicOracleAlgorithm) made (fun y k => step string (fun s _ => Counted.mono (few_mapM (c := e) fun o _ => each _ _ _ _ ?_) (fun _ _ => trivial) (by rw [len]; omega)) (by omega)) (by omega))
  unfold Rider.shared; cases (R o.1).front; exacts [k.1, k.2]
end FlashProve.Compiler.Ride
namespace KL
open FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
variable {p : ℕ} [Big p]
theorem Ridden.few_make {Secrets Both : Type} {D : Ridden p Secrets Both} {Shared V certs tails ε moves asks} (f : D.Fits Shared V certs tails ε moves asks) (second : effort (D.B.online true) ≤ asks)
    (x r o s) (y : Release ℕ) (k : ∀ c, Few (y.statement c) 2 Any) : Few (D.rider.make x r o s y) (3 * asks + 11) Any := by
  have a := f.side.1; obtain ⟨-, -, u, v, -⟩ := f.sizes
  simp only [Programs.proverSizes] at u
  have runs (c d second) : Runs (D.rider.tries x r o s c d second).2 (effort (D.B.online second)) := by
    refine (((D.B.at _).both_follows _ _ f.passes.1 ..).runs' fun x => ?_).salted _
    rw [Nat.zero_add]; cases second <;> rfl
  refine Counted.step (Spun.few_release _ (small_salted (D.A.sizes a).1) (small_salted (D.A.sizes a true).1) ⟨rfl, rfl, rfl, rfl⟩ _ _ fun _ point => ⟨Spun.runs_once _ _ _ a _ _ point false _, Spun.runs_once _ _ _ a _ _ point true _⟩)
    (fun root k' => Counted.step (a := 5) (P := Any) ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩⟩⟩⟩ (fun _ _ => Counted.step (k' 1) (fun _ _ => Counted.step (k 1) (fun _ _ =>
      Counted.step (few_write (runs _ _ false) (runs _ _ true) ..) (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_
  all_goals simp only [show D.rider.part.anchor.2.leaves = (D.A.codeAt false).n from rfl, show D.rider.part.copy.2.leaves = (D.A.codeAt true).n from rfl]; omega
end KL
