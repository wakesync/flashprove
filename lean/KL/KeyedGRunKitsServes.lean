-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsServes.lean: completeness with links by kit for the provider that deals. After KL/KeyedGKitsServes and KL/KeyedGRunServes. -/
import KL.KeyedGRunKits
import KL.KeyedGKitsServes
import KL.KeyedGRunServes
import KL.KeyedInOrderRooms
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Completeness renewing byGroup)
open scoped ENNReal Classical
namespace Kits
/-- Each request of a batch lies in the slot of its number. -/
def InOrder {K : Kits} (provider : K.Provider) : Prop := ∀ model safeguards kit state mode requests hash,
  ∀ made ∈ (((provider.service model safeguards kit).batch state mode requests).run hash).support, ∀ j, (made.2.1 j).1 = j
namespace Proof.Dealing
open Keyed.Proof.Serving hiding opening keys committed Kept
open Kits.Proof.Serving (Stands forM_passes each_step shows)
open Kits.Proof.ServingByKit hiding Kept
section
variable {Mode Weights Safeguard : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop}
  {S : LinkingService (face Mode) (List ProofFiles)} {budget : LinkBudget} {f : Hash} {admits : Mode → List ClientRequest → Prop} {turns : ℕ} {weights safeguard} (has : modes.safeguard = some part)
  (serves : HoldsInEveryRun ((S.within budget).underRule endRule) (limits admits (turns + 1)) fun hash => Serves modes part Valid IsVerdict budget weights safeguard (endRule.on hash))
  (few : turns < 2 ^ 64) {c files last t st}
include has serves few
theorem serveAt (a : Stands S budget f admits turns c files last t st) (le : t.length ≤ turns) {mode : Mode} (allows : budget.Allows t (some mode)) {scoreClass} {request : Request} {l slot}
    (fits : admits mode l) (sits : l[slot]? = some (alone scoreClass request)) {file package st'} (m : (file, package, st') ∈ ((S.batch st mode l).run (endRule.on f)).support) (ordered : (package slot).1 = slot) {bitCheck st''}
    (m' : (bitCheck, st'') ∈ ((if request.bits.isSome then S.part st' (t.count .batch) () else pure (none, st')).run (endRule.on f)).support)
    (valid : Valid mode weights (scoreClass :: request.words) request.reply) (fit : Fits mode (scoreClass :: request.words) request.reply)
    (one : ∀ bits ∈ request.bits, ∀ b, IsVerdict mode weights safeguard (scoreClass :: request.words) request.reply b → b = bits) :
    let setup := files.headD CodeToy.Argument.noFiles; let link := last.map (linkOf modes part)
    Stands S budget f admits turns c files last (t ++ [.batch]) st'' ∧ Check.at (endRule.on f) (checkRequest modes part Fits mode scoreClass (c, link.elim (setup.weights.take (headLength modes.model)) (·.1.1))
      (setup.safeguardCommitment, link.elim (setup.safeguardWeights.take (headLength part)) (·.1.2)) request (proofOf file.1 (package slot).2 (bitCheck.map (slotPart (some slot))))) = some () := by
  obtain ⟨view, a, rfl, rfl, rfl⟩ := a
  obtain ⟨view', a', hc, hp, hl, ⟨own, here⟩, before, here', ask⟩ := a.serve allows fits m m'
  obtain ⟨-, -, k⟩ := AsRun.Proof.servedAt (Fits := Fits) has (shows serves few a' (by simpa using le)) here (before.trans (hl ▸ rfl)) here'
  have k := k scoreClass request slot (package slot).2 bitCheck (List.mem_map.2 ⟨(_, slot), List.mem_zipIdx_iff_getElem?.2 sits, congrArg (_, ·, _) ordered⟩) ask valid fit one
  rw [hl, hc, hp] at k
  exact ⟨⟨view', a', hc, hp, by rw [hl]⟩, k⟩
end
variable {K : Kits} {n : ℕ} {p : Fin (n + 1) → K.Provider} {seating : Seating K.Place} {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest}
  {Key Shown : Type} {key : Key → K.Place × ℕ} {model : K.Model} {safeguards : K.Safeguards} {f : Hash}
section
variable {h : Hash} {i : Fin (n + 1)} {kit : K.Kit} {s : ((p i).service model safeguards kit).State} {slot : ℕ}
theorem link_step {number y} (m : y ∈ ((((Provider.dealing p seating company).service model safeguards kit).link (⟨i, s⟩, slot) number).run h).support) :
    ∃ z ∈ ((((p i).service model safeguards kit).link s number).run h).support, y = (z.1, (⟨i, z.2⟩, slot)) := by
  obtain ⟨a, m₁, e⟩ := mem_bind.1 m; obtain rfl := mem_pure.1 e
  obtain ⟨z, mz, e⟩ := mem_bind.1 m₁; obtain rfl := mem_pure.1 e
  exact ⟨z, mz, rfl⟩
theorem batch_step {mode x y} (m : y ∈ ((((Provider.dealing p seating company).service model safeguards kit).batch (⟨i, s⟩, slot) mode [x]).run h).support) :
    ∃ r ≤ seating.bound ⟨kit, mode⟩ x, ∃ z ∈ ((((p i).service model safeguards kit).batch s mode (company model safeguards ⟨kit, mode⟩ x r)).run h).support,
      y = (z.1, fun _ => z.2.1 (seating.slot ⟨kit, mode⟩ x r), (⟨i, z.2.2⟩, seating.slot ⟨kit, mode⟩ x r)) := by
  obtain ⟨r, m₀⟩ := AsRun.Proof.mem_sample m
  obtain ⟨a, m₁, e⟩ := mem_bind.1 m₀; obtain rfl := mem_pure.1 e
  obtain ⟨z, mz, e⟩ := mem_bind.1 m₁; obtain rfl := mem_pure.1 e
  exact ⟨r, r.is_le, z, mz, rfl⟩
theorem part_step {b y} (m : y ∈ ((((Provider.dealing p seating company).service model safeguards kit).part (⟨i, s⟩, slot) b ()).run h).support) :
    ∃ z ∈ ((((p i).service model safeguards kit).part s b ()).run h).support, y = (z.1.map (slotPart (some slot)), (⟨i, z.2⟩, slot)) := by
  obtain ⟨a, m₁, e⟩ := mem_bind.1 m; obtain rfl := mem_pure.1 e
  obtain ⟨z, mz, e⟩ := mem_bind.1 m₁; obtain rfl := mem_pure.1 e
  exact ⟨z, mz, rfl⟩
end
variable {budget : K.Kit → LinkBudget} {turns : ℕ} {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop}
variable (p seating company key model safeguards f budget turns admits) in
/-- Each kit stands at a reachable point of the drawn service, its counts are those of its keys' sessions, and every proof so far passes. -/
def Kept (i : Fin (n + 1)) (r : (Provider.dealing p seating company).Randomness) (c : K.Kit → Commitment) (files : K.Kit → List ProofFiles)
    (sessions : List ((Key × Option Request) × (linked (Provider.dealing p seating company) key).Proof)) (st : (linked (Provider.dealing p seating company) key).State) : Prop :=
  ∃ (made : K.Kit → List (List ProofFiles)) (t : K.Kit → List Served) (σ : ∀ kit, ((Provider.dealing p seating company).service model safeguards kit).State),
    let served := sessions.map (·.1); let own := ofGroup (fun name => (key name).1.1) served; let setup kit := (files kit).headD CodeToy.Argument.noFiles
    (∀ kit, (∃ s slot, σ kit = (⟨i, s⟩, slot) ∧ Stands ((p i).service model safeguards kit) (budget kit) f (admits kit) turns (c kit) (files kit) (made kit).head? (t kit) s) ∧
      (Linked (K.modes kit) (K.part kit) (endRule.on f) (c kit) (setup kit).safeguardCommitment ((made kit).head?.map (linkOf (K.modes kit) (K.part kit))) ∧
      (t kit).length ≤ served.length) ∧ ((t kit).count .link = (own kit).countP (·.2.isNone) ∧ (made kit).length = (t kit).count .link) ∧
      ((t kit).reverse.takeWhile (· ≠ .link)).count .batch ≤ ((own kit).reverse.takeWhile (·.2.isSome)).length) ∧
    st = (fun kit => (made kit).map (linkOf (K.modes kit) (K.part kit)), ⟨model, safeguards, r, σ, fun kit => (t kit).count .batch, 0⟩) ∧
    ∀ x ∈ sessions, CommitAndProve.Preprocessing.Passes f ((linked (Provider.dealing p seating company) key).verify ((((), ()), (key x.1.1).1.1), key x.1.1)
      (fun kit => (cut (headLength (K.modes kit).model) (c kit, (setup kit).weights)).1) (fun kit => (cut (headLength (K.part kit)) ((setup kit).safeguardCommitment, (setup kit).safeguardWeights)).1) x.1.2 x.2)
variable {Valid : ∀ kit, K.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, K.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
theorem Kept.step {i} (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit))
    (serves : ∀ kit, HoldsInEveryRun ((((p i).service model safeguards kit).within (budget kit)).underRule endRule) (limits (admits kit) (turns + 1))
      fun hash => Serves (K.modes kit) (K.part kit) (Valid kit) (IsVerdict kit) (budget kit) (K.weights model kit) (K.safeguard safeguards kit) (endRule.on hash))
    (few : turns < 2 ^ 64) {links N : K.Kit → ℕ} (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches ∧ 1 ≤ (budget kit).batches) (ordered : InOrder (p i)) (empty : ∀ kit, ∃ mode, admits kit mode [])
    {r c files sessions st} {x : Key × Option Request} {out} (inv : Kept p seating company key model safeguards f budget turns admits i r c files sessions st)
    (right : ∀ request ∈ x.2, let kit := (key x.1).1.1; let mode := (key x.1).1.2; let prompt := (key x.1).2 :: request.words; let a := alone (key x.1).2 request
      (∀ d ≤ seating.bound ⟨kit, mode⟩ a, admits kit mode (company model safeguards ⟨kit, mode⟩ a d) ∧ (company model safeguards ⟨kit, mode⟩ a d)[seating.slot ⟨kit, mode⟩ a d]? = some a) ∧
      Valid kit mode (K.weights model kit) prompt request.reply ∧ K.Fits kit mode prompt request.reply ∧
      ∀ bits ∈ request.bits, ∀ b, IsVerdict kit mode (K.weights model kit) (K.safeguard safeguards kit) prompt request.reply b → b = bits)
    (allowed : byGroup (fun name => (key name).1.1) turns (fun kit => renewing (links kit) (N kit) turns) (sessions.map (·.1)) x)
    (made : out ∈ (((linked (Provider.dealing p seating company) key).prove ((((), ()), (key x.1).1.1), key x.1) st x.2).run f).support) :
    Kept p seating company key model safeguards f budget turns admits i r c files (sessions ++ [(x, out.1)]) out.2 := by
  obtain ⟨last, t, σ, a, rfl, all⟩ := inv
  obtain ⟨short, -, left⟩ := allowed
  obtain ⟨name, _ | request⟩ := x
  · let kit := (key name).1.1
    replace left : (ofGroup (fun name => (key name).1.1) (sessions.map (·.1)) kit).countP (·.2.isNone) < links kit := left
    obtain ⟨y, m₂, rfl⟩ := renewed made
    clear made
    obtain ⟨s, slot, es, stands⟩ := (a kit).1
    replace m₂ : y ∈ ((((Provider.dealing p seating company).service model safeguards kit).link (σ kit) (((last kit).map (linkOf (K.modes kit) (K.part kit))).length + 1)).run (endRule.on f)).support := m₂
    rw [es] at m₂
    obtain ⟨z, m₃, ez⟩ := link_step m₂
    have number : ((last kit).map (linkOf (K.modes kit) (K.part kit))).length = (t kit).count .link := (List.length_map ..).trans (a kit).2.2.1.2
    have k := stands.link (has kit) (serves kit) few ((a kit).2.1.2.trans_lt short) ((a kit).2.2.1.1.trans_lt (left.trans_le (within kit).1)) (within kit).2.2 (empty kit).choose_spec
      (file := z.1) (st' := z.2) (number ▸ m₃ :)
    have y1 : y.1 = z.1 := congrArg Prod.fst ez
    have y2 : y.2 = (⟨i, z.2⟩, slot) := congrArg Prod.snd ez
    rw [← y1] at k
    refine ⟨Function.update last kit (y.1 :: last kit), Function.update t kit (t kit ++ [.link]), Function.update σ kit y.2, fun j => ?_, ?_, fun z hz => (List.mem_append.1 hz).elim (all z) fun hz => ?_⟩
    · obtain ⟨u, ⟨v, w⟩, ⟨y, y'⟩, z⟩ := a j
      rw [List.map_append, List.map_singleton]
      by_cases e : j = kit
      · subst e; rw [Function.update_self, Function.update_self, Function.update_self, ofGroup_self]
        exact ⟨⟨_, _, y2, k.1⟩, ⟨k.2, by simpa using w⟩, ⟨by simpa using y, by simpa using y'⟩, by simp⟩
      · rw [Function.update_of_ne e, Function.update_of_ne e, Function.update_of_ne e, ofGroup_other _ _ _ e]
        exact ⟨u, ⟨v, by simpa using w.trans (Nat.le_succ _)⟩, ⟨y, y'⟩, z⟩
    · have : (fun j => (t j).count .batch) = fun i => (Function.update t kit (t kit ++ [.link]) i).count .batch := funext fun i => by by_cases e : i = kit <;> simp [e]
      rw [← this, ← map_update (fun j => linkOf (K.modes j) (K.part j)) last kit y.1]
    obtain rfl := List.mem_singleton.1 hz
    refine Keyed.Proof.Serving.passes (verify_renewed ?_)
    exact k.2
  · obtain ⟨seats, valid, fit, one⟩ := right request rfl
    let kit := (key name).1.1
    replace left : ((ofGroup (fun name => (key name).1.1) (sessions.map (·.1)) kit).reverse.takeWhile (·.2.isSome)).length < N kit := left
    obtain ⟨y, m₂, u, m₄, rfl⟩ := ServingByKit.answered (mode := (key name).1.2) (scoreClass := (key name).2) made
    clear made
    obtain ⟨s, slot, es, stands⟩ := (a kit).1
    replace m₂ : y ∈ ((((Provider.dealing p seating company).service model safeguards kit).batch (σ kit) (key name).1.2 [alone (key name).2 request]).run (endRule.on f)).support := m₂
    rw [es] at m₂
    obtain ⟨d, le, ⟨file, package, s'⟩, m₃, rfl⟩ := batch_step m₂
    clear m₂
    obtain ⟨admitted, sits⟩ := seats d le
    generalize seating.slot ⟨(key name).1.1, (key name).1.2⟩ (alone (key name).2 request) d = at' at *
    obtain ⟨⟨bitCheck, s''⟩, m₅, rfl⟩ : ∃ x ∈ ((if request.bits.isSome then ((p i).service model safeguards kit).part s' ((t kit).count .batch) () else pure (none, s')).run (endRule.on f)).support,
        u = (x.1.map (slotPart (some at')), (⟨i, x.2⟩, at')) := by
      dsimp only at m₄
      split at m₄ <;> rename_i b <;> simp only [b, if_true, if_false, Bool.false_eq_true]
      · exact part_step m₄
      · obtain rfl := mem_pure.1 m₄; exact ⟨_, mem_pure.2 rfl, rfl⟩
    have k := serveAt (Fits := K.Fits kit) (has kit) (serves kit) few stands ((a kit).2.1.2.trans short.le) (mode := (key name).1.2) ((a kit).2.2.2.trans_lt (left.trans_le (within kit).2.1)) admitted sits m₃ (ordered _ _ _ _ _ _ _ _ m₃ at') m₅ valid fit one
    refine ⟨last, Function.update t kit (t kit ++ [.batch]), Function.update σ kit (⟨i, s''⟩, at'), fun j => ?_, ?_, fun z hz => (List.mem_append.1 hz).elim (all z) fun hz => ?_⟩
    · obtain ⟨u, ⟨v, w⟩, ⟨y, y'⟩, z⟩ := a j
      rw [List.map_append, List.map_singleton]
      by_cases e : j = kit
      · subst e; rw [Function.update_self, Function.update_self, ofGroup_self]
        exact ⟨⟨_, _, rfl, k.1⟩, ⟨v, by simpa using w⟩, ⟨by simpa using y, by simpa using y'⟩, by simpa using z⟩
      · rw [Function.update_of_ne e, Function.update_of_ne e, ofGroup_other _ _ _ e]
        exact ⟨u, ⟨v, by simpa using w.trans (Nat.le_succ _)⟩, ⟨y, y'⟩, z⟩
    · have : Function.update (fun kit => (t kit).count .batch) kit ((t kit).count .batch + 1) = fun i => (Function.update t kit (t kit ++ [.batch]) i).count .batch :=
        funext fun i => by by_cases e : i = kit <;> simp [e]
      rw [← this]
    obtain rfl := List.mem_singleton.1 hz
    refine Keyed.Proof.Serving.passes (verify_request (name := name) (link := ((last kit).map (linkOf (K.modes kit) (K.part kit))).head?) ?_ ?_) <;> rw [List.head?_map]
    exacts [(a kit).2.1.1, k.2]
end Proof.Dealing
variable {K : Kits} {n : ℕ} {p : Fin (n + 1) → K.Provider} {seating : Seating K.Place} {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest}
  {Key Shown Drawn : Type} {key : Key → K.Place × ℕ} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ i model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((p i).service model safeguards kit).within (budget kit)).State)}
open KL.Keyed.Proof.Serving hiding opening keys committed Kept in open KL.Keyed.Kits.Proof.Serving (Stands forM_passes) in open KL.Keyed.Kits.Proof.ServingByKit hiding Kept in
/-- **Completeness with links by kit**, with error 0, for the provider that deals. -/
theorem completenessDealing {R : CommitAndProve.Preprocessing.Relation Key K.Model K.Safeguards Request Shown} {links N : K.Kit → ℕ} {turns : ℕ} {admits : Fin (n + 1) → K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {Valid : ∀ kit, K.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, K.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
    (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (starts : ∀ i, Starts (p i) budget draw (outset i)) (begins : ∀ i, Begins (p i) budget draw (outset i)) (opens : ∀ i, Opens (p i)) (ordered : ∀ i, InOrder (p i))
    (few : turns < 2 ^ 64) (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches ∧ 1 ≤ (budget kit).batches) (empty : ∀ i model safeguards kit, ∃ mode, admits i model safeguards kit mode [])
    (right : ∀ name model safeguards request, R.holds name model safeguards request → R.takes name request → let kit := (key name).1.1; let mode := (key name).1.2; let prompt := (key name).2 :: request.words; let a := alone (key name).2 request
      (∀ i, ∀ d ≤ seating.bound ⟨kit, mode⟩ a, admits i model safeguards kit mode (company model safeguards ⟨kit, mode⟩ a d) ∧ (company model safeguards ⟨kit, mode⟩ a d)[seating.slot ⟨kit, mode⟩ a d]? = some a) ∧
      Valid kit mode (K.weights model kit) prompt request.reply ∧ K.Fits kit mode prompt request.reply ∧
      ∀ bits ∈ request.bits, ∀ b, IsVerdict kit mode (K.weights model kit) (K.safeguard safeguards kit) prompt request.reply b → b = bits)
    (serves : ∀ i model safeguards kit, HoldsInEveryRun ((((p i).service model safeguards kit).within (budget kit)).underRule endRule) (limits (admits i model safeguards kit) (turns + 1))
      fun hash => Serves (K.modes kit) (K.part kit) (Valid kit) (IsVerdict kit) (budget kit) (K.weights model kit) (K.safeguard safeguards kit) (endRule.on hash)) : let kitOf name := (key name).1.1
    Completeness R.withLinks ((byKit (Provider.dealing p seating company) key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) 0 := by
  refine ⟨opening (fun w s r h => opens r.1 w s r.2 h), fun model safeguards V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m₀ ⟨w, hw, bad⟩ => bad ?_))⟩
  obtain ⟨w', m, e⟩ := keys m₀
  obtain rfl : w' = w := Option.some.inj (e.symm.trans hw)
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨⟨i, r⟩, hr, e₁⟩ := committed m₁ m₂
  replace hr : r ∈ ((p i).sample.run (endRule.on f)).support := by
    obtain ⟨j, k⟩ := AsRun.Proof.mem_sample (f := fun i => (p i).sample.bind fun drawn => .done (⟨i, drawn⟩ : Σ i, (p i).Randomness)) hr
    obtain ⟨r', k, e⟩ := mem_bind.1 k
    cases mem_pure.1 e; exact k
  obtain ⟨_, started, e₃⟩ := (PMF.mem_support_map_iff ..).1 ((starts i model safeguards (endRule.on f)).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩ :)
  obtain ⟨ν, d, u⟩ := Ride.mem_bind started
  obtain ⟨y, u', rfl⟩ := Ride.mem_map_run u
  have b := begins i model safeguards _ ν d y (Star.mem_each u')
  simp only [Prod.mk.injEq] at e₃
  obtain ⟨e₄, e₅, e₆⟩ := e₃
  replace e₆ := (Prod.mk.inj e₆).1
  replace e₁ : let a kit := cut (headLength (K.modes kit).model) (((p i).releaseModel model r kit).evaluate (endRule.on f)); let b kit := cut (headLength (K.part kit)) (((p i).releaseSafeguard model safeguards r kit).evaluate (endRule.on f))
      cm = (a · |>.1) ∧ π = (a · |>.2) ∧ mst = (model, ⟨i, r⟩) ∧ cm' = (b · |>.1) ∧ π' = (b · |>.2) ∧ st = (fun _ => [], ⟨model, safeguards, ⟨i, r⟩, fun kit => (⟨i, (p i).begin model safeguards r kit⟩, 0), fun _ => 0, 0⟩) := e₁
  simp only [← congrFun e₄, ← congrFun e₅] at e₁
  obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := e₁
  have begun kit : Stands ((p i).service model safeguards kit) (budget kit) f (admits i model safeguards kit) turns (y kit).1 (y kit).2.1 none [] ((p i).begin model safeguards r kit) := by
    obtain ⟨z, hz, e⟩ := mem_bind.1 (b kit).1
    have e := mem_pure.1 e
    have e' := congrFun e₆ kit
    rw [e] at e' ⊢
    exact .start ((Prod.mk.inj e').2 ▸ hz)
  have once kit := ((begun kit).probe (has kit) (serves i model safeguards kit) few (Nat.zero_le _) (within kit).2.2 (empty i model safeguards kit).choose_spec).1
  obtain ⟨ivk, _, _, _, _, -, -, all⟩ := loop (A := linked (Provider.dealing p seating company) key) (Z := Z) (f := f) (start := _)
    (Proof.Dealing.Kept p seating company key model safeguards f budget turns (admits i model safeguards) i ⟨i, r⟩ (y · |>.1) (y · |>.2.1))
    (fun v st x out _ inv asked made => Proof.Dealing.Kept.step has (serves i model safeguards) few within (ordered i) (empty i model safeguards) inv
      (fun request e => (right _ _ _ _ ((fair v x asked).1 request e) ((fair v x asked).2.1 request e)).imp_left (· i)) (fair v x asked).2.2 (by exact made))
    (V _) ⟨_, [], [], []⟩ _ rfl ⟨fun _ => [], fun _ => [], _, fun kit => ⟨⟨_, 0, rfl, begun kit⟩, ⟨nofun, le_rfl⟩, ⟨rfl, rfl⟩, le_rfl⟩, rfl, fun _ k => nomatch k⟩ _ m
  unfold CommitAndProve.Preprocessing.Served
  rw [ivk]
  refine ⟨⟨Keyed.Proof.Serving.passes (run_decides ?_), Keyed.Proof.Serving.passes (run_decides ?_)⟩, all⟩
  · rw [checkModel, Check.at_bind, Check.at_guard, if_pos (by exact fun kit => (b kit).2.1)]; exact forM_passes (fun kit => (once kit).1) _
  · rw [checkSafeguards, Check.at_bind, Check.at_guard, if_pos (by exact fun kit => (b kit).2.2)]; exact forM_passes (fun kit => (once kit).2) _
end Kits
namespace Beside
open KL.Klv KL.Final
variable {J : Final.Beside}
theorem namedInOrder (rule : Rule J) (kit N) : InOrder (rule.namedAt kit N) :=
  let staff := (J.site kit).provider.toStaff; let C := staff.tagged.named N
  inOrder_ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (first := staff.someTagged)
    (honest := fun w s => Cards.Rooms.sideUnder (rule.routines w s kit).tagged staff.someTagged (w.1 kit, s.1 kit) N) (secrets := fun w (s : Safeguards J) => (w.1 kit, s.1 kit)) (model := fun w => Once.modelProver C.S C.H { rule.model w kit with } (w.1 kit))
    (part := (C.firstAt staff.someTagged).safeguard.get rfl) (has := rfl) (later := fun w s => Cards.Rooms.renewalsUnder (rule.routines w s kit).tagged staff.links staff.someTagged (w.1 kit, s.1 kit) N)
    (sample := withSalts (CodeToy.uniform _) (2 ^ 26) (2 ^ 35) 32) fun _ _ _ _ _ => rfl
theorem onceInOrder (rule : Rule J) (made : J.Made) : Kits.InOrder (rule.onceProvider made) := fun w s kit => namedInOrder rule kit _ w s
variable {seating} (run : Run J seating) (made : J.Made)
theorem Run.opens : Kits.Opens (run.provider made) := fun w s r h => onceOpens (run.rules r.1) made w s r.2 h
set_option maxHeartbeats 800000 in
/-- **Completeness with links by kit where the one-time indexes are held**, with error 0, for all requests that it deals. -/
theorem Run.servesHeld [Lifetime] (formed : J.FormedOnce) {Key : Type} (key : Key → (tagged J).Place × ℕ) {links N : Fin (J.last + 1) → ℕ} {turns}
    (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns) : let kitOf name := (key name).1.1
    Completeness (run.fitting fun name => (untagged J (key name).1, (key name).2)).withLinks ((Kits.byKit ((outers J).heldBy made (run.provider made)) key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) 0 := by
  let own i w s kit := Final.Rooms.Proof.adopting ((run.rules i).routines w s kit)
  have F : J.Formed := fun kit => (formed kit).1
  refine Kits.completenessDealing (K := (outers J).held made) (p := fun i => (outers J).heldBy made ((run.rules i).onceProvider made)) (seating := seating.on (untagged J)) (company := fun w s m => run.dealer.batch w s (untagged J m))
    (budget := (J.site · |>.budget)) (draw := J.masters) (outset := fun i => (run.rules i).onceOutset made)
    (admits := fun i w s kit => (own i w s kit).tagged.Fits (w.1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (fun i => onceStarts (run.rules i) made) (fun i => onceBegins (run.rules i) made F) (fun i => heldOpens (onceOpens (run.rules i) made)) (fun i => onceInOrder (run.rules i) made)
    (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, (some kit).trans (within kit).2⟩) (fun i w s kit => ?_) (fun name w s request right _ => ?_) fun i w s kit => onceServes (run.rules i) kit (made kit) (formed kit) w s _ _
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own i w s kit) ⟨0, _⟩ _ _ (absurd · (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1) (OneSetup.Proof.idle _))⟩
  · exact ⟨fun i d le => (right.2 _ (.head _) d le).imp_left fun y => (Final.Keyed.Proof.fits (F _) ..).2 ((congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr (y i)), right.1.1, right.1.1.1,
      fun bits e b is => (Final.Proof.oneVerdict _ _ _ right.1.1.1).unique is (right.1.2 bits e)⟩
end Beside
end KL.Keyed
