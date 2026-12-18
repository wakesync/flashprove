-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchKitsServes.lean: completeness of batches with links by kit, from services that each serve in every run. After KL/KeyedGRunKitsServes and KL/ArchBatchServes. -/
import KL.ArchBatchKits
import KL.ArchBatchServes
import KL.KeyedGRunKitsServes
noncomputable section
namespace KL.Keyed.InBatches.Kits
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (BatchOf)
open CommitAndProve.Preprocessing (Completeness renewing byGroup Relation)
open scoped ENNReal Classical
namespace Proof.Serving
open KL.Keyed.Proof.Serving hiding opening keys committed Kept
open KL.Keyed.Kits.Proof.Serving (Stands forM_passes shows)
open KL.Keyed.Kits.Proof.ServingByKit (ofGroup ofGroup_self ofGroup_other map_update verify_link)
open KL.Keyed.InBatches.Proof.Serving (eachMarked_yes proof_eq)
open KL.Keyed.InBatches.Proof.Hides (request_at)
section
variable {Mode Weights Safeguard : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop}
  {S : LinkingService (face Mode) (List ProofFiles)} {budget : LinkBudget} {f : Hash} {admits : Mode → List ClientRequest → Prop} {turns : ℕ} {weights safeguard}
theorem serveAll (has : modes.safeguard = some part) (serves : HoldsInEveryRun ((S.within budget).underRule endRule) (limits admits (turns + 1)) fun hash => Serves modes part Valid IsVerdict budget weights safeguard (endRule.on hash))
    (few : turns < 2 ^ 64) {c files last t st} (a : Stands S budget f admits turns c files last t st) (le : t.length ≤ turns) {mode : Mode} (allows : budget.Allows t (some mode)) {batch : BatchOf Asked}
    (fits : admits mode (batch.requests.map Asked.client)) {file package st'} (m : (file, package, st') ∈ ((S.batch st mode (batch.requests.map Asked.client)).run (endRule.on f)).support) (ordered : ∀ j, (package j).1 = j) {all st''}
    (m' : (all, st'') ∈ ((S.part st' (t.count .batch) ()).run (endRule.on f)).support)
    (right : ∀ x ∈ batch.marked, let prompt := x.1.score :: x.1.words; Valid mode weights prompt x.1.reply ∧ Fits mode prompt x.1.reply ∧ ∀ bits ∈ x.1.bits, ∀ b, IsVerdict mode weights safeguard prompt x.1.reply b → b = bits) :
    let setup := files.headD CodeToy.Argument.noFiles; let link := last.map (linkOf modes part)
    Stands S budget f admits turns c files last (t ++ [.batch]) st'' ∧ ∀ x ∈ batch.marked, Check.at (endRule.on f) (checkRequest modes part Fits mode x.1.score (c, link.elim (setup.weights.take (headLength modes.model)) (·.1.1))
      (setup.safeguardCommitment, link.elim (setup.safeguardWeights.take (headLength part)) (·.1.2)) x.1.request (proofFor (sharedOf file.1) (ownAt batch.requests package all x.2))) = some () := by
  obtain ⟨view, a, rfl, rfl, rfl⟩ := a
  obtain ⟨view', a', hc, hp, hl, ⟨own, here⟩, before, here', ask⟩ := a.serve (asked := true) allows fits m m'
  obtain ⟨-, -, k⟩ := AsRun.Proof.servedAt (Fits := Fits) has (shows serves few a' (by simpa using le)) here (before.trans (hl ▸ rfl)) here'
  refine ⟨⟨view', a', hc, hp, by rw [hl]⟩, fun x mem => ?_⟩
  obtain ⟨valid, fit, one⟩ := right x mem
  have k := k x.1.score x.1.request x.2 (package x.2).2 (if x.1.bits.isSome then all else none)
    (List.mem_map.2 ⟨(_, x.2), List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_map, request_at mem]; rfl), congrArg (_, ·, _) (ordered _)⟩) (fun b => (if_pos b).symm ▸ ask rfl) valid fit one
  rw [hl, hc, hp] at k
  exact proof_eq _ _ _ _ (request_at mem) ▸ k
end
variable {K : Keyed.Kits} {n : ℕ} {p : Fin (n + 1) → K.Provider} {Key : Type} {key : Key → K.Place} {model : K.Model} {safeguards : K.Safeguards} {f : Hash}
abbrev linked (P : K.Provider) (key : Key → K.Place) := ((directBatches P key).linkingByKey (directLinks P key)).argument fun name => (key name).1
theorem verify_batch {P : K.Provider} {a b : K.Kit → Sealed} {name link} {batch : BatchOf Asked} {shared} {mine : ℕ → Own} : let kit := (key name).1
    Linked (K.modes kit) (K.part kit) (endRule.on f) (a kit).1 (b kit).1 link →
    (∀ x ∈ batch.marked, Check.at (endRule.on f) (checkRequest (K.modes kit) (K.part kit) (K.Fits kit) (key name).2 x.1.score ((a kit).1, link.elim (a kit).2 (·.1.1)) ((b kit).1, link.elim (b kit).2 (·.1.2)) x.1.request (proofFor shared (mine x.2))) = some ()) →
    ((linked P key).verify ((((), ()), kit), zero key name) a b (some batch) (.inr (link, shared, batch.marked.map (mine ·.2)))).run f = PMF.pure true := by
  intro kit ok k
  cases link with
  | none => exact eachMarked_yes _ fun m y => run_decides (k m y)
  | some l =>
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (verify_link (provider := P) (key := zero key) (ck := ((), ())) ok)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (eachMarked_yes _ fun m y => run_decides (k m y))).trans (PMF.pure_bind ..))
theorem verify_renewed {P : K.Provider} {kit named} {a b : K.Kit → Sealed} {link} (k : Linked (K.modes kit) (K.part kit) (endRule.on f) (a kit).1 (b kit).1 (some link)) :
    ((linked P key).verify ((((), ()), kit), named) a b none (.inl link)).run f = PMF.pure true := verify_link (provider := P) (key := zero key) (ck := ((), ())) k
theorem relinked {P : K.Provider} {kit named} {L : K.Kit → List ((Bytes × Bytes) × Bytes × Bytes)} {st : P.State} {out} (m : out ∈ (((linked P key).prove ((((), ()), kit), named) (L, st) none).run f).support) :
    ∃ y ∈ (((P.service st.model st.safeguards kit).link (st.state kit) ((L kit).length + 1)).run (endRule.on f)).support, let link := linkOf (K.modes kit) (K.part kit) y.1
      out = (.inl link, Function.update L kit (link :: L kit), { st with state := Function.update st.state kit y.2 }) := by
  obtain ⟨mid, m₁, e⟩ := mem_then.1 m
  obtain ⟨y, m₂, e'⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
  obtain rfl := mem_pure.1 e'
  exact ⟨y, m₂, (mem_done.1 e).trans (Prod.ext rfl (Prod.ext (congrArg (@Function.update _ (fun _ => List ((Bytes × Bytes) × Bytes × Bytes)) · L kit _) (Subsingleton.elim (fun _ _ => Classical.propDecidable _) _)) rfl))⟩
theorem keyed {P : K.Provider} {α : Type} {rest : (linked P key).Keys → CommitAndProve.OracleAlgorithm 256 α} {out} (m : out ∈ (((linked P key).withKeys rest).run f).support) :
    ∃ a ∈ ((rest (((), ()), fun name => (((((), ()), (key name).1), zero key name), (((), ()), (key name).1), zero key name))).run f).support, out = some a := by
  obtain ⟨a, m, e⟩ := mem_then.1 (show out ∈ (CommitAndProve.OracleAlgorithm.run f (CommitAndProve.OracleAlgorithm.bind (rest _) _)).support from m)
  exact ⟨a, m, mem_done.1 e⟩
theorem answered {P : K.Provider} {kit mode c} {L : K.Kit → List ((Bytes × Bytes) × Bytes × Bytes)} {st : P.State} {batch : BatchOf Asked} {out} (m : out ∈ (((linked P key).prove ((((), ()), kit), ⟨kit, mode⟩, c) (L, st) (some batch)).run f).support) :
    let S := P.service st.model st.safeguards kit
    ∃ y ∈ ((S.batch (st.state kit) mode (batch.requests.map Asked.client)).run (endRule.on f)).support, ∃ z ∈ ((S.part y.2.2 (st.batches kit) ()).run (endRule.on f)).support,
      out = (.inr ((L kit).head?, sharedOf y.1.1, batch.marked.map (ownAt batch.requests y.2.1 z.1 ·.2)), L, { st with state := Function.update st.state kit z.2, batches := Function.update st.batches kit (st.batches kit + 1) }) := by
  obtain ⟨mid, m₁, e⟩ := mem_then.1 m
  obtain ⟨mid', m₁, e₀⟩ := mem_then.1 m₁
  obtain ⟨y, m₂, m₃⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
  obtain ⟨z, m₄, e'⟩ := mem_bind.1 m₃
  exact ⟨y, m₂, z, m₄, by rw [mem_done.1 e, mem_done.1 e₀, mem_pure.1 e']; rfl⟩
variable {budget : K.Kit → LinkBudget} {turns : ℕ} {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop}
variable (p key model safeguards f budget turns admits) in
/-- Each kit stands at a reachable point of the drawn service, its counts are those of its keys' sessions, and every proof so far passes. -/
def Kept (i : Fin (n + 1)) (r : (Keyed.Kits.Provider.drawn p).Randomness) (c : K.Kit → Commitment) (files : K.Kit → List ProofFiles)
    (sessions : List ((Key × Option (BatchOf Asked)) × (linked (.drawn p) key).Proof)) (st : (linked (.drawn p) key).State) : Prop :=
  ∃ (made : K.Kit → List (List ProofFiles)) (t : K.Kit → List Served) (σ : ∀ kit, ((Keyed.Kits.Provider.drawn p).service model safeguards kit).State),
    let served := sessions.map (·.1); let own := ofGroup (fun name => (key name).1) served; let setup kit := (files kit).headD CodeToy.Argument.noFiles
    (∀ kit, (∃ s, σ kit = ⟨i, s⟩ ∧ Stands ((p i).service model safeguards kit) (budget kit) f (admits kit) turns (c kit) (files kit) (made kit).head? (t kit) s) ∧
      (Linked (K.modes kit) (K.part kit) (endRule.on f) (c kit) (setup kit).safeguardCommitment ((made kit).head?.map (linkOf (K.modes kit) (K.part kit))) ∧
      (t kit).length ≤ served.length) ∧ ((t kit).count .link = (own kit).countP (·.2.isNone) ∧ (made kit).length = (t kit).count .link) ∧
      ((t kit).reverse.takeWhile (· ≠ .link)).count .batch ≤ ((own kit).reverse.takeWhile (·.2.isSome)).length) ∧
    st = (fun kit => (made kit).map (linkOf (K.modes kit) (K.part kit)), ⟨model, safeguards, r, σ, fun kit => (t kit).count .batch, 0⟩) ∧
    ∀ x ∈ sessions, CommitAndProve.Preprocessing.Passes f ((linked (.drawn p) key).verify ((((), ()), (key x.1.1).1), zero key x.1.1)
      (fun kit => (cut (headLength (K.modes kit).model) (c kit, (setup kit).weights)).1) (fun kit => (cut (headLength (K.part kit)) ((setup kit).safeguardCommitment, (setup kit).safeguardWeights)).1) x.1.2 x.2)
variable {Valid : ∀ kit, K.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, K.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
theorem Kept.step {i} (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit))
    (serves : ∀ kit, HoldsInEveryRun ((((p i).service model safeguards kit).within (budget kit)).underRule endRule) (limits (admits kit) (turns + 1))
      fun hash => Serves (K.modes kit) (K.part kit) (Valid kit) (IsVerdict kit) (budget kit) (K.weights model kit) (K.safeguard safeguards kit) (endRule.on hash))
    (few : turns < 2 ^ 64) {links N : K.Kit → ℕ} (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches ∧ 1 ≤ (budget kit).batches) (ordered : Keyed.Kits.InOrder (p i)) (empty : ∀ kit, ∃ mode, admits kit mode [])
    {r c files sessions st} {x : Key × Option (BatchOf Asked)} {out} (inv : Kept p key model safeguards f budget turns admits i r c files sessions st)
    (right : ∀ batch ∈ x.2, let kit := (key x.1).1; let mode := (key x.1).2; admits kit mode (batch.requests.map Asked.client) ∧ ∀ m ∈ batch.marked, let prompt := m.1.score :: m.1.words
      Valid kit mode (K.weights model kit) prompt m.1.reply ∧ K.Fits kit mode prompt m.1.reply ∧ ∀ bits ∈ m.1.bits, ∀ b, IsVerdict kit mode (K.weights model kit) (K.safeguard safeguards kit) prompt m.1.reply b → b = bits)
    (allowed : byGroup (fun name => (key name).1) turns (fun kit => renewing (links kit) (N kit) turns) (sessions.map (·.1)) x)
    (made : out ∈ (((linked (.drawn p) key).prove ((((), ()), (key x.1).1), zero key x.1) st x.2).run f).support) :
    Kept p key model safeguards f budget turns admits i r c files (sessions ++ [(x, out.1)]) out.2 := by
  obtain ⟨last, t, σ, a, rfl, all⟩ := inv
  obtain ⟨short, -, left⟩ := allowed
  obtain ⟨name, _ | batch⟩ := x
  · let kit := (key name).1
    replace left : (ofGroup (fun name => (key name).1) (sessions.map (·.1)) kit).countP (·.2.isNone) < links kit := left
    obtain ⟨y, m₂, rfl⟩ := relinked made
    clear made
    obtain ⟨s, es, stands⟩ := (a kit).1
    replace m₂ : y ∈ ((((Keyed.Kits.Provider.drawn p).service model safeguards kit).link (σ kit) (((last kit).map (linkOf (K.modes kit) (K.part kit))).length + 1)).run (endRule.on f)).support := m₂
    rw [es] at m₂
    obtain ⟨z, m₃, ez⟩ := mem_bind.1 m₂; replace ez := mem_pure.1 ez
    have number : ((last kit).map (linkOf (K.modes kit) (K.part kit))).length = (t kit).count .link := (List.length_map ..).trans (a kit).2.2.1.2
    have k := stands.link (has kit) (serves kit) few ((a kit).2.1.2.trans_lt short) ((a kit).2.2.1.1.trans_lt (left.trans_le (within kit).1)) (within kit).2.2 (empty kit).choose_spec
      (file := z.1) (st' := z.2) (number ▸ m₃ :)
    have y1 : y.1 = z.1 := congrArg Prod.fst ez
    have y2 : y.2 = ⟨i, z.2⟩ := congrArg Prod.snd ez
    rw [← y1] at k
    refine ⟨Function.update last kit (y.1 :: last kit), Function.update t kit (t kit ++ [.link]), Function.update σ kit y.2, fun j => ?_, ?_, fun z hz => (List.mem_append.1 hz).elim (all z) fun hz => ?_⟩
    · obtain ⟨u, ⟨v, w⟩, ⟨y, y'⟩, z⟩ := a j
      rw [List.map_append, List.map_singleton]
      by_cases e : j = kit
      · subst e; rw [Function.update_self, Function.update_self, Function.update_self, ofGroup_self]
        exact ⟨⟨_, y2, k.1⟩, ⟨k.2, by simpa using w⟩, ⟨by simpa using y, by simpa using y'⟩, by simp⟩
      · rw [Function.update_of_ne e, Function.update_of_ne e, Function.update_of_ne e, ofGroup_other _ _ _ e]
        exact ⟨u, ⟨v, by simpa using w.trans (Nat.le_succ _)⟩, ⟨y, y'⟩, z⟩
    · have : (fun j => (t j).count .batch) = fun i => (Function.update t kit (t kit ++ [.link]) i).count .batch := funext fun i => by by_cases e : i = kit <;> simp [e]
      rw [← this, ← map_update (fun j => linkOf (K.modes j) (K.part j)) last kit y.1]
    obtain rfl := List.mem_singleton.1 hz
    refine Keyed.Proof.Serving.passes (verify_renewed ?_)
    exact k.2
  · obtain ⟨admitted, each⟩ := right batch rfl
    let kit := (key name).1
    replace left : ((ofGroup (fun name => (key name).1) (sessions.map (·.1)) kit).reverse.takeWhile (·.2.isSome)).length < N kit := left
    obtain ⟨y, m₂, u, m₄, rfl⟩ := answered (mode := (key name).2) (c := 0) made
    clear made
    obtain ⟨s, es, stands⟩ := (a kit).1
    replace m₂ : y ∈ ((((Keyed.Kits.Provider.drawn p).service model safeguards kit).batch (σ kit) (key name).2 (batch.requests.map Asked.client)).run (endRule.on f)).support := m₂
    rw [es] at m₂
    obtain ⟨⟨file, package, s'⟩, m₃, e⟩ := mem_bind.1 m₂; obtain rfl := mem_pure.1 e
    obtain ⟨⟨bits, s''⟩, m₅, e'⟩ := mem_bind.1 m₄; obtain rfl := mem_pure.1 e'
    clear m₂ m₄ e e'
    have k := serveAll (Fits := K.Fits kit) (has kit) (serves kit) few stands ((a kit).2.1.2.trans short.le) (mode := (key name).2) ((a kit).2.2.2.trans_lt (left.trans_le (within kit).2.1)) admitted m₃ (ordered _ _ _ _ _ _ _ _ m₃) m₅ each
    refine ⟨last, Function.update t kit (t kit ++ [.batch]), Function.update σ kit ⟨i, s''⟩, fun j => ?_, ?_, fun z hz => (List.mem_append.1 hz).elim (all z) fun hz => ?_⟩
    · obtain ⟨u, ⟨v, w⟩, ⟨y, y'⟩, z⟩ := a j
      rw [List.map_append, List.map_singleton]
      by_cases e : j = kit
      · subst e; rw [Function.update_self, Function.update_self, ofGroup_self]
        exact ⟨⟨_, rfl, k.1⟩, ⟨v, by simpa using w⟩, ⟨by simpa using y, by simpa using y'⟩, by simpa using z⟩
      · rw [Function.update_of_ne e, Function.update_of_ne e, ofGroup_other _ _ _ e]
        exact ⟨u, ⟨v, by simpa using w.trans (Nat.le_succ _)⟩, ⟨y, y'⟩, z⟩
    · have : Function.update (fun kit => (t kit).count .batch) kit ((t kit).count .batch + 1) = fun i => (Function.update t kit (t kit ++ [.batch]) i).count .batch :=
        funext fun i => by by_cases e : i = kit <;> simp [e]
      rw [← this]
    obtain rfl := List.mem_singleton.1 hz
    refine Keyed.Proof.Serving.passes (verify_batch (name := name) (link := ((last kit).map (linkOf (K.modes kit) (K.part kit))).head?) ?_ ?_) <;> rw [List.head?_map]
    exacts [(a kit).2.1.1, k.2]
end Proof.Serving
variable {K : Keyed.Kits} {n : ℕ} {p : Fin (n + 1) → K.Provider} {Key Shown Drawn : Type} {key : Key → K.Place} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ i model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((p i).service model safeguards kit).within (budget kit)).State)}
open KL.Keyed.Proof.Serving hiding opening keys committed Kept in open KL.Keyed.Kits.Proof.Serving (Stands forM_passes) in open KL.Keyed.Kits in
/-- **Completeness with links by kit**, with error 0, for a provider that draws one of several. -/
theorem directServes {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Shown} {links N : K.Kit → ℕ} {turns : ℕ} {admits : Fin (n + 1) → K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {Valid : ∀ kit, K.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, K.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
    (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (starts : ∀ i, Keyed.Kits.Starts (p i) budget draw (outset i)) (begins : ∀ i, Keyed.Kits.Begins (p i) budget draw (outset i)) (opens : ∀ i, Keyed.Kits.Opens (p i)) (ordered : ∀ i, Keyed.Kits.InOrder (p i))
    (few : turns < 2 ^ 64) (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches ∧ 1 ≤ (budget kit).batches) (empty : ∀ i model safeguards kit, ∃ mode, admits i model safeguards kit mode [])
    (right : ∀ name model safeguards batch, R.holds name model safeguards batch → R.takes name batch → let kit := (key name).1; let mode := (key name).2
      (∀ i, admits i model safeguards kit mode (batch.requests.map Asked.client)) ∧ ∀ m ∈ batch.marked, let prompt := m.1.score :: m.1.words
      Valid kit mode (K.weights model kit) prompt m.1.reply ∧ K.Fits kit mode prompt m.1.reply ∧ ∀ bits ∈ m.1.bits, ∀ b, IsVerdict kit mode (K.weights model kit) (K.safeguard safeguards kit) prompt m.1.reply b → b = bits)
    (serves : ∀ i model safeguards kit, HoldsInEveryRun ((((p i).service model safeguards kit).within (budget kit)).underRule endRule) (limits (admits i model safeguards kit) (turns + 1))
      fun hash => Serves (K.modes kit) (K.part kit) (Valid kit) (IsVerdict kit) (budget kit) (K.weights model kit) (K.safeguard safeguards kit) (endRule.on hash)) : let kit name := (key name).1
    Completeness R.withLinks (((directBatches (.drawn p) key).linkingByKey (directLinks (.drawn p) key)).argument kit) (byGroup kit turns fun kit => renewing (links kit) (N kit) turns) 0 := by
  refine ⟨fun w s => (Proof.ServingByKit.opening (provider := .drawn p) (key := zero key) (fun w s r h => opens r.1 w s r.2 h) w s :), fun model safeguards V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m₀ ⟨w, hw, bad⟩ => bad ?_))⟩
  obtain ⟨w', m, e⟩ := Proof.Serving.keyed m₀
  obtain rfl : w' = w := Option.some.inj (e.symm.trans hw)
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨⟨i, r⟩, hr, e₁⟩ := Proof.ServingByKit.committed (provider := .drawn p) (key := zero key) m₁ m₂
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
      cm = (a · |>.1) ∧ π = (a · |>.2) ∧ mst = (model, ⟨i, r⟩) ∧ cm' = (b · |>.1) ∧ π' = (b · |>.2) ∧ st = (fun _ => [], ⟨model, safeguards, ⟨i, r⟩, fun kit => ⟨i, (p i).begin model safeguards r kit⟩, fun _ => 0, 0⟩) := e₁
  simp only [← congrFun e₄, ← congrFun e₅] at e₁
  obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := e₁
  have begun kit : Stands ((p i).service model safeguards kit) (budget kit) f (admits i model safeguards kit) turns (y kit).1 (y kit).2.1 none [] ((p i).begin model safeguards r kit) := by
    obtain ⟨z, hz, e⟩ := mem_bind.1 (b kit).1
    have e := mem_pure.1 e
    have e' := congrFun e₆ kit
    rw [e] at e' ⊢
    exact .start ((Prod.mk.inj e').2 ▸ hz)
  have once kit := ((begun kit).probe (has kit) (serves i model safeguards kit) few (Nat.zero_le _) (within kit).2.2 (empty i model safeguards kit).choose_spec).1
  obtain ⟨ivk, _, _, _, _, -, -, all⟩ := loop (A := Proof.Serving.linked (.drawn p) key) (Z := Z) (f := f) (start := _)
    (Proof.Serving.Kept p key model safeguards f budget turns (admits i model safeguards) i ⟨i, r⟩ (y · |>.1) (y · |>.2.1))
    (fun v st x out _ inv asked made => Proof.Serving.Kept.step has (serves i model safeguards) few within (ordered i) (empty i model safeguards) inv
      (fun request e => (right _ _ _ _ ((fair v x asked).1 request e) ((fair v x asked).2.1 request e)).imp_left (· i)) (fair v x asked).2.2 (by exact made))
    (V _) ⟨_, [], [], []⟩ _ rfl ⟨fun _ => [], fun _ => [], _, fun kit => ⟨⟨_, rfl, begun kit⟩, ⟨nofun, le_rfl⟩, ⟨rfl, rfl⟩, le_rfl⟩, rfl, fun _ k => nomatch k⟩ _ m
  unfold CommitAndProve.Preprocessing.Served
  rw [ivk]
  refine ⟨⟨Keyed.Proof.Serving.passes (run_decides ?_), Keyed.Proof.Serving.passes (run_decides ?_)⟩, all⟩
  · rw [checkModel, Check.at_bind, Check.at_guard, if_pos (by exact fun kit => (b kit).2.1)]; exact forM_passes (fun kit => (once kit).1) _
  · rw [checkSafeguards, Check.at_bind, Check.at_guard, if_pos (by exact fun kit => (b kit).2.2)]; exact forM_passes (fun kit => (once kit).2) _
end KL.Keyed.InBatches.Kits
