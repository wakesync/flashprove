-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HidesPick
import Proofs.Earlier.Ahead
import Proofs.Extra.BridgeTree

/-! A prover with a state plays a script against a world: each proof is a few batches and asks. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Bridge
open Statements Proofs.Held Proofs.Wrapper
variable {J : Interface} {A C α K X Y W Pf : Type}

/-- The moves for one proof. A batch has a label and an ask a value, which are what a simulator is told. -/
inductive Moves (J : Interface) (A C α : Type) : Type
  | done (x : α)
  | batch (a : A) (k : Shown J → Moves J A C α)
  | ask (i : ℕ) (w : J.Ask) (c : C) (k : Option J.Answer → Moves J A C α)

def Moves.run {σ : Type} (batch : σ → A → PMF (Shown J × σ)) (ask : σ → ℕ → J.Ask → C → PMF (Option J.Answer × σ)) : Moves J A C α → σ → PMF (α × σ)
  | .done x, s => .pure (x, s)
  | .batch a k, s => (batch s a).bind fun y => (k y.1).run batch ask y.2
  | .ask i w c k, s => (ask s i w c).bind fun y => (k y.1).run batch ask y.2

/-- The moves in a world, where the batches are filled in. -/
abbrev Moves.on (U : World PMF J) (fill : A → Batch J.Mode) : Moves J A C α → U.State → PMF (α × U.State) := Moves.run (fun σ a => U.batch σ (fill a)) fun σ i w _ => U.ask σ i w

/-- What is counted on, and what is owed after the batches so far. -/
structure Rules (J : Interface) (A C : Type) where
  Shows : Batch J.Mode → Shown J → Prop
  named : ∀ b s, Shows b s → s.1 = b.mode
  Now : List (Batch J.Mode) → Batch J.Mode → A → Prop
  Later : List (Batch J.Mode) → ℕ → J.Ask → C → Prop
  asks : ℕ

def Moves.Ok (D : Rules J A C) (fill : A → Batch J.Mode) (post : α → ServiceView J → List (Batch J.Mode) → Prop) : Moves J A C α → ServiceView J → List (Batch J.Mode) → Prop
  | .done x, u, past => post x u past
  | .batch a k, u, past => D.Now past (fill a) a ∧ ∀ s, D.Shows (fill a) s → (k s).Ok D fill post { u with batches := u.batches ++ [s] } (past ++ [fill a])
  | .ask i w c k, u, past => (u.asks.length < D.asks ∧ i < past.length ∧ D.Later past i w c) ∧ ∀ p, (k p).Ok D fill post { u with asks := u.asks ++ [(i, w, p)] } past

structure Script (J : Interface) (A C K Y Pf : Type) where
  M : Type
  begin : Commitment → J.Published → K × M
  turn : M → Y → Moves J A C (Pf × M)

def bare (u : ServiceView J) : ServiceView J := { u with trace := [], randomSamples := [] }

variable (L : Script J A C K Y Pf) (read : X → W → Y) (fill : X → W → A → Batch J.Mode) (Admits : List X → X → W → Prop) (k : ℕ)

/-- For k admitted proofs the script keeps the rules. The view has no log and no draws. -/
structure Script.Keeps (D : Rules J A C) (Inv : List (X × Pf) → L.M → ServiceView J → List (Batch J.Mode) → Prop) : Prop where
  start : ∀ c p, Inv [] (L.begin c p).2 { commitment := c, published := p } []
  turn : ∀ l μ u past x w, l.length < k → Admits (l.map (·.1)) x w → Inv l μ u past →
    (L.turn μ (read x w)).Ok D (fill x w) (fun y u past => Inv (l ++ [(x, y.1)]) y.2 u past) u past

/-- For k admitted proofs, a prover acts as the script does in the world. -/
def Script.Acts (U : World PMF J) {St : Type} (start : PMF (K × St)) (answer : St → BitString → PMF (Digest × St)) (prove : St → X → W → PMF (Pf × St)) : Prop :=
  ∃ R : List (X × Pf) → L.M → U.State → St → Prop, Lift (fun a b => (L.begin a.1 a.2.1).1 = b.1 ∧ R [] (L.begin a.1 a.2.1).2 a.2.2 b.2) U.start start ∧
    (∀ l μ σ τ q, R l μ σ τ → Lift (fun a b => a.1 = b.1 ∧ R l μ a.2 b.2) (U.query σ q) (answer τ q)) ∧
    ∀ l μ σ τ x w, l.length < k → Admits (l.map (·.1)) x w → R l μ σ τ →
      Lift (fun a b => a.1.1 = b.1 ∧ R (l ++ [(x, b.1)]) a.1.2 a.2 b.2) ((L.turn μ (read x w)).on U (fill x w) σ) (prove τ x w)

def Moves.tree {Out : Type} (o : Out) (fill : A → Batch J.Mode) (next : α → Tree J Out) : Moves J A C α → Tree J Out
  | .done x => next x
  | .batch a k => .nextBatch o (fill a) fun s => (k s).tree o fill next
  | .ask i w _ k => .bitCheck i w fun p => (k p).tree o fill next

theorem Moves.play_tree {Out : Type} (U : World PMF J) {o : Out} {fill next} : ∀ (m : Moves J A C α) σ, play U (m.tree o fill next) σ = (m.on U fill σ).bind fun y => play U (next y.1) y.2
  | .done _, _ => by simp only [tree, run, PMF.pure_bind]
  | .batch _ k, _ | .ask _ _ _ k, _ => Eq.symm ((PMF.bind_bind ..).trans (congrArg _ (funext fun _ => ((k _).play_tree U _).symm)))

theorem Moves.Ok.fine {Out : Type} {D : Rules J A C} {P : List J.Mode → Batch J.Mode → Prop} (now : ∀ past b a, D.Now past b a → P (past.map (·.mode)) b) {o : Out} {fill next post E q} :
    ∀ {m : Moves J A C α} {u past}, m.Ok D fill post (bare u) past → u.batches.map (·.1) = past.map (·.mode) →
      (∀ x u' past', post x (bare u') past' → u'.batches.map (·.1) = past'.map (·.mode) → (u'.commitment, u'.published, u'.trace) = (u.commitment, u.published, u.trace) →
        Fine D.Shows (fun l => P (l.map (·.1))) D.asks E (next x) u' q) → Fine D.Shows (fun l => P (l.map (·.1))) D.asks E (m.tree o fill next) u q
  | .done _, _, _, g, e, n => n _ _ _ g e rfl
  | .batch .., _, _, g, e, n => ⟨(congrArg (P · _) e).mpr (now _ _ _ g.1), fun s f => Moves.Ok.fine now (g.2 s f) (by simp [e, D.named _ _ f]) n⟩
  | .ask .., _, _, g, e, n => ⟨⟨g.1.1, g.1.2.1.trans_eq (by simpa using (congrArg List.length e).symm)⟩, fun p => Moves.Ok.fine now (g.2 p) e n⟩

variable (o : Option Hash) (Z : InstanceView K X Pf → Option (X × W))

/-- Given a hash function, the tree answers the queries itself. -/
def Script.tree : InstanceVerifier X Pf → ℕ → InstanceView K X Pf → L.M → Tree J (InstanceView K X Pf)
  | .stop, _, v, _ | .requestProof _, 0, v, _ => .stop v
  | .query q next, n, v, μ => let go d := tree (next d) n { v with trace := v.trace ++ [(q, d)] } μ; o.elim (.query q go) fun h => go (h q)
  | .sample b next, n, v, μ => .sample b fun d => tree (next d) n { v with randomDraws := v.randomDraws ++ [d.val] } μ
  | .requestProof next, n + 1, v, μ => (Z v).elim (.stop v) fun x => (L.turn μ (read x.1 x.2)).tree v (fill x.1 x.2) fun y =>
    tree (next x.1 y.1) n { v with proofs := v.proofs ++ [(x.1, y.1)] } y.2

variable {read fill Admits k Z}

/-- How the two views end. -/
def Script.Ends (Inv : List (X × Pf) → L.M → ServiceView J → List (Batch J.Mode) → Prop) (v : InstanceView K X Pf) (u : ServiceView J) : Prop :=
  v.key = (L.begin u.commitment u.published).1 ∧ (o = none → v.trace = u.trace) ∧ ∃ μ past, Inv v.proofs μ (bare u) past

variable {L o} (fair : ∀ v x w, Z v = some (x, w) → Admits (v.proofs.map (·.1)) x w)
include fair

theorem Script.Keeps.fine {D Inv} (keeps : L.Keeps read fill Admits k D Inv) {P : List J.Mode → Batch J.Mode → Prop} (now : ∀ past b a, D.Now past b a → P (past.map (·.mode)) b) :
    ∀ (V : InstanceVerifier X Pf) n v μ u past q, v.proofs.length + n ≤ k → (o = none → V.QueryBound q) → v.key = (L.begin u.commitment u.published).1 ∧ (o = none → v.trace = u.trace) →
      Inv v.proofs μ (bare u) past → u.batches.map (·.1) = past.map (·.mode) → Fine D.Shows (fun l => P (l.map (·.1))) D.asks (L.Ends o Inv) (L.tree read fill o Z V n v μ) u q
  | .stop, _, _, _, _, _, _, _, _, a, b, _ | .requestProof _, 0, _, _, _, _, _, _, _, a, b, _ => by rw [Script.tree]; exact ⟨a.1, a.2, _, _, b⟩
  | .sample _ next, _, _, _, _, _, _, l, q, a, b, c => by rw [Script.tree]; exact fun d => keeps.fine now (next d) _ _ _ _ _ _ l (q · d) a b c
  | .query _ next, _, _, _, _, _, _, l, q, a, b, c => by
    rw [Script.tree]
    have ih d := keeps.fine now (next d)
    cases o
    · exact ⟨(q rfl).1, fun d => ih d _ _ _ _ _ _ l (fun _ => (q rfl).2 d) ⟨a.1, fun _ => congrArg (· ++ _) (a.2 rfl)⟩ b c⟩
    · exact ih _ _ _ _ _ _ _ l nofun ⟨a.1, nofun⟩ b c
  | .requestProof next, n + 1, v, _, _, _, _, l, q, a, b, c => by
    rw [Script.tree]
    rcases e : Z v with _ | ⟨x, w⟩; · exact ⟨a.1, a.2, _, _, b⟩
    refine (keeps.turn _ _ _ _ x w (by omega) (fair _ _ _ e) b).fine now c fun y u past r s t => keeps.fine now (next ..) _ _ _ _ _ _ (by simp; omega) (q · _ _) ?_ r s
    simp only [Prod.mk.injEq] at t; rw [t.1, t.2.1, t.2.2]; exact a

theorem Script.Acts.plays {U : World PMF J} {St : Type} {start : PMF (K × St)} {answer prove} (acts : L.Acts read fill Admits k U start answer prove) (sure : ∀ h ∈ o, ∀ σ q, U.query σ q = .pure (h q, σ))
    (V : K → InstanceVerifier X Pf) {n} (few : n ≤ k) :
    (U.start.bind fun y => play U (L.tree read fill o Z (V (L.begin y.1 y.2.1).1) n { key := (L.begin y.1 y.2.1).1 } (L.begin y.1 y.2.1).2) y.2.2) =
      start.bind fun y => (V y.1).steps U.draw answer prove Z n { key := y.1 } y.2 := by
  obtain ⟨R, first, query, turn⟩ := acts
  have all (V : InstanceVerifier X Pf) : ∀ n v μ σ τ, v.proofs.length + n ≤ k → R v.proofs μ σ τ → play U (L.tree read fill o Z V n v μ) σ = V.steps U.draw answer prove Z n v τ := by
    induction V with
    | stop => intros; simp only [Script.tree, InstanceVerifier.steps]; rfl
    | sample b next ih => intro n v μ σ τ l r; simp only [Script.tree, InstanceVerifier.steps]; exact congrArg (PMF.bind _) (funext fun d => ih d _ _ _ _ _ l r)
    | query q next ih =>
      intro n v μ σ τ l r
      simp only [Script.tree, InstanceVerifier.steps]
      refine .trans ?_ (query _ _ _ _ q r _ (fun y => play U (L.tree read fill o Z (next y.1) n { v with trace := v.trace ++ [(q, y.1)] } μ) y.2) _ ?_)
      · cases o; · rfl
        rw [sure _ rfl, PMF.pure_bind]; rfl
      · rintro ⟨d, σ⟩ ⟨_, τ⟩ ⟨⟨⟩, r⟩; exact ih d _ _ _ _ _ l r
    | requestProof next ih =>
      rintro (_ | n) v μ σ τ l r <;> simp only [Script.tree, InstanceVerifier.steps]; · rfl
      rcases e : Z v with _ | ⟨x, w⟩; · rfl
      refine (Moves.play_tree ..).trans (turn _ _ _ _ x w (by omega) (fair _ _ _ e) r _ _ _ ?_)
      rintro ⟨⟨π, μ⟩, σ⟩ ⟨_, τ⟩ ⟨⟨⟩, r⟩; exact ih _ _ _ _ _ _ _ (by simp; omega) r
  refine first _ _ _ ?_
  rintro a ⟨_, τ⟩ ⟨⟨⟩, r⟩; exact all _ _ _ _ _ _ (by simpa using few) r

/-- **The step.** A session is a run, from whose view its view is read, in each world in which a prover acts as the script. -/
theorem Script.Keeps.run {D Inv} (keeps : L.Keeps read fill Admits k D Inv) {P : List J.Mode → Batch J.Mode → Prop} (now : ∀ past b a, D.Now past b a → P (past.map (·.mode)) b)
    {N} (most : ∀ l b, P l b → l.length < N) (V : K → InstanceVerifier X Pf) {n q} (few : n ≤ k) (bound : o = none → ∀ key, (V key).QueryBound q) :
    ∃ (sched : _) (adv : _ → _ → Adversary J) (back : ServiceView J → _), (∀ u, ∀ b ∈ sched u, P (u.batches.map (·.1)) b) ∧ (∀ c p, (adv c p).Bounded q D.asks 0) ∧
      ∀ (U : World PMF J) (St : Type) (start : PMF (K × St)) answer prove, L.Acts read fill Admits k U start answer prove → (∀ h ∈ o, ∀ σ q, U.query σ q = .pure (h q, σ)) →
        (∀ σ b, ∀ y ∈ (U.batch σ b).support, D.Shows b y.1) → let old := U.experiment sched adv N
        (start.bind fun y => (V y.1).steps U.draw answer prove Z n { key := y.1 } y.2) = old.map back ∧ ∀ u ∈ old.support, L.Ends o Inv (back u) u := by
  have fine c p := keeps.fine fair (o := o) now (V (L.begin c p).1) n { key := (L.begin c p).1 } _ { commitment := c, published := p } [] q (by simpa using few) (bound · _) ⟨rfl, fun _ => rfl⟩ (keeps.start c p) rfl
  let root c p := prune D.Shows (L.tree read fill o Z (V (L.begin c p).1) n { key := (L.begin c p).1 } (L.begin c p).2)
  refine ⟨scheduler root, _, back root, fun u b m => by simpa using (fine _ _).fits _ _ _ _ b m, fun c p => (fine c p).bounded, fun U St start answer prove acts sure shows => ?_⟩
  have e := experiment shows (fun l b p => (List.length_map _).symm.trans_lt (most _ _ p)) fine
  rw [acts.plays fair sure V few] at e
  refine ⟨?_, fun u m => ?_⟩
  · simpa only [PMF.map_comp, Function.comp_def, show ∀ p : PMF (InstanceView K X Pf), p.map (fun x => x) = p from PMF.map_id] using (congrArg (PMF.map Prod.fst) e).symm
  · obtain ⟨_, -, z⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨u, m, rfl⟩)
    exact of_eq_true (congrArg Prod.snd z).symm

end Proofs.Bridge
