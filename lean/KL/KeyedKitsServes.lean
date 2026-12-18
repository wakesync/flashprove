-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsServes.lean: completeness with links for several kits, from services that each serve in every run. -/
import KL.KeyedKitsStarts
noncomputable section
namespace KL.Keyed.Kits
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
namespace Proof.Serving
open Keyed.Proof.Serving
section
variable {Mode Weights Safeguard : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop}
  (S : LinkingService (face Mode) (List ProofFiles)) (budget : LinkBudget) (f : Hash) (admits : Mode → List ClientRequest → Prop) (turns : ℕ)
/-- One kit after these turns, with its first files and its last link. -/
def Stands (c : Commitment) (files : List ProofFiles) (last : Option (List ProofFiles)) (t : List Served) (st : S.State) : Prop :=
  ∃ view, At S budget endRule f (limits admits (turns + 1)).admits view t st ∧ view.commitment = c ∧ view.published = files ∧ view.links.getLast? = last
variable {S budget f admits turns} {weights safeguard} (has : modes.safeguard = some part)
  (serves : HoldsInEveryRun ((S.within budget).underRule endRule) (limits admits (turns + 1)) fun hash => Serves modes part Valid IsVerdict budget weights safeguard (endRule.on hash))
  (few : turns < 2 ^ 64) {c files last t st}
include serves few in
theorem shows {view} (a : At S budget endRule f (limits admits (turns + 1)).admits view t st) (le : t.length ≤ turns + 1) : Serves modes part Valid IsVerdict budget weights safeguard (endRule.on f) view :=
  Reach.holds (h := f) serves a.reach (a.length.le.trans le) (a.parts.trans (le.trans (show turns + 1 ≤ 2 ^ 64 from few)))
theorem Stands.start (m : (c, files, st) ∈ (S.start.run (endRule.on f)).support) : Stands S budget f admits turns c files none [] st := ⟨_, .start m, rfl, rfl, rfl⟩
include has serves few
/-- One more batch, an empty one, shows that the one-time files and the last link pass. -/
theorem Stands.probe (a : Stands S budget f admits turns c files last t st) (le : t.length ≤ turns) {mode : Mode} (allows : budget.Allows t (some mode)) (empty : admits mode []) :
    let setup := files.headD CodeToy.Argument.noFiles
    Keyed.Proof.Serving.Once modes part (endRule.on f) (cut (headLength modes.model) (c, setup.weights)) (cut (headLength part) (setup.safeguardCommitment, setup.safeguardWeights)) ∧
      Linked modes part (endRule.on f) c setup.safeguardCommitment (last.map (linkOf modes part)) := by
  obtain ⟨view, a, rfl, rfl, rfl⟩ := a
  obtain ⟨⟨file, package, st'⟩, m⟩ := ((S.batch st mode []).run (endRule.on f)).support_nonempty
  obtain ⟨v, a', c, p, l, ⟨own, here⟩, before, here', -⟩ := a.serve allows (requests := []) empty m (asked := false) (ask := ()) (mem_pure.2 rfl)
  have k := served (Fits := fun _ _ _ => True) has (shows serves few a' (by simpa using le)) here (before.trans (l ▸ rfl)) here'
  rw [c, p, l] at k
  exact ⟨k.1, k.2.1⟩
theorem Stands.link (a : Stands S budget f admits turns c files last t st) (lt : t.length < turns) (allows : t.count .link < budget.links) (any : 1 ≤ budget.batches) {mode : Mode} (empty : admits mode [])
    {file st'} (m : (file, st') ∈ ((S.link st (t.count .link + 1)).run (endRule.on f)).support) :
    Stands S budget f admits turns c files (some file) (t ++ [.link]) st' ∧ Linked modes part (endRule.on f) c (files.headD CodeToy.Argument.noFiles).safeguardCommitment (some (linkOf modes part file)) := by
  obtain ⟨view, a, rfl, rfl, rfl⟩ := a
  obtain ⟨view', a', hc, hp, hl⟩ := a.link allows rfl m
  have b : Stands S budget f admits turns view.commitment view.published (some file) (t ++ [.link]) st' := ⟨view', a', hc, hp, by rw [hl, List.getLast?_concat]⟩
  exact ⟨b, (b.probe has serves few (by simpa using lt) (mode := mode) (by simpa [LinkBudget.Allows] using Nat.lt_of_succ_le any) empty).2⟩
theorem Stands.serve (a : Stands S budget f admits turns c files last t st) (le : t.length ≤ turns) {mode : Mode} (allows : budget.Allows t (some mode)) {scoreClass} {request : Request}
    (fits : admits mode [alone scoreClass request]) {file package st'} (m : (file, package, st') ∈ ((S.batch st mode [alone scoreClass request]).run (endRule.on f)).support) (first : (package 0).1 = 0) {bitCheck st''}
    (m' : (bitCheck, st'') ∈ ((if request.bits.isSome then S.part st' (t.count .batch) () else pure (none, st')).run (endRule.on f)).support)
    (valid : Valid mode weights (scoreClass :: request.words) request.reply) (fit : Fits mode (scoreClass :: request.words) request.reply)
    (one : ∀ bits ∈ request.bits, ∀ b, IsVerdict mode weights safeguard (scoreClass :: request.words) request.reply b → b = bits) :
    let setup := files.headD CodeToy.Argument.noFiles; let link := last.map (linkOf modes part)
    Stands S budget f admits turns c files last (t ++ [.batch]) st'' ∧ Check.at (endRule.on f) (checkRequest modes part Fits mode scoreClass (c, link.elim (setup.weights.take (headLength modes.model)) (·.1.1))
      (setup.safeguardCommitment, link.elim (setup.safeguardWeights.take (headLength part)) (·.1.2)) request (proofOf file.1 (package 0).2 bitCheck)) = some () := by
  obtain ⟨view, a, rfl, rfl, rfl⟩ := a
  obtain ⟨view', a', hc, hp, hl, ⟨own, here⟩, before, here', ask⟩ := a.serve allows fits m m'
  obtain ⟨-, -, k⟩ := served (Fits := Fits) has (shows serves few a' (by simpa using le)) here (before.trans (hl ▸ rfl)) here'
  have k := k scoreClass request (package 0).2 bitCheck (List.mem_singleton.2 (congrArg (_, ·, _) first.symm)) ask valid fit one
  rw [hl, hc, hp] at k
  exact ⟨⟨view', a', hc, hp, by rw [hl]⟩, k⟩
end
theorem forM_passes {α : Type} {h : Hash} {check : α → Check Unit} (k : ∀ a, Check.at h (check a) = some ()) : ∀ l : List α, Check.at h (l.forM check) = some ()
  | [] => rfl
  | a :: l => (Check.at_bind ..).trans ((congrArg (Option.bind · _) (k a)).trans (forM_passes k l))
variable {K : Kits} {provider : K.Provider} {Key Shown : Type} {key : Key → K.Place × ℕ} {model : K.Model} {safeguards : K.Safeguards} {f : Hash}
theorem each_step {n} {α : Fin n → Type} {x : ∀ i, DeterministicOracleAlgorithm (α i)} {h a} (m : a ∈ ((RandomizedOracleAlgorithm.each fun i => (x i).asExperimentStep).run h).support) : a = fun i => (x i).evaluate h :=
  funext fun i => by have := Star.mem_each m i; rwa [through_run_step, PMF.mem_support_pure_iff] at this
/-- What the two commit steps return. -/
theorem committed {cm π mst cm' π' st} (m : (cm, π, mst) ∈ (((linking provider key).argument.commitModel () model).run f).support)
    (m' : (cm', π', st) ∈ (((linking provider key).argument.commitSafeguards () mst safeguards).run f).support) : ∃ r ∈ (provider.sample.run (endRule.on f)).support,
      let a kit := cut (headLength (K.modes kit).model) ((provider.releaseModel model r kit).evaluate (endRule.on f)); let b kit := cut (headLength (K.part kit)) ((provider.releaseSafeguard model safeguards r kit).evaluate (endRule.on f))
      cm = (a · |>.1) ∧ π = (a · |>.2) ∧ mst = (model, r) ∧ cm' = (b · |>.1) ∧ π' = (b · |>.2) ∧ st = (none, ⟨model, safeguards, r, provider.begin model safeguards r, fun _ => 0, 0⟩) := by
  obtain ⟨r, hr, m⟩ := mem_bind.1 ((run_ruled f _) ▸ m :)
  obtain ⟨x, hx, m⟩ := mem_bind.1 m
  obtain rfl := each_step hx
  obtain ⟨rfl, rfl, rfl⟩ := mem_pure.1 m
  obtain ⟨out, m', e⟩ := mem_then.1 m'
  obtain ⟨y, hy, m'⟩ := mem_bind.1 ((run_ruled f _) ▸ m' :)
  obtain rfl := each_step hy
  obtain rfl := mem_pure.1 m'
  obtain ⟨rfl, rfl, rfl⟩ := mem_done.1 e
  exact ⟨r, hr, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem keys {α : Type} {rest : (linking provider key).argument.Keys → CommitAndProve.OracleAlgorithm 256 α} {out} (m : out ∈ (((linking provider key).argument.withKeys rest).run f).support) :
    ∃ a ∈ ((rest (((), ()), fun name => ((((), ()), key name), ((), ()), key name))).run f).support, out = some a := by
  obtain ⟨a, m, e⟩ := mem_then.1 (show out ∈ (CommitAndProve.OracleAlgorithm.run f (CommitAndProve.OracleAlgorithm.bind (rest _) _)).support from m)
  exact ⟨a, m, mem_done.1 e⟩
theorem opening (opens : Opens provider) (model safeguards) : CommitAndProve.Pr (CommitAndProve.Preprocessing.openExp (linking provider key).argument model safeguards) (fun _ => {some false}) ≤ 0 := by
  refine Keyed.Proof.Serving.never fun f out m₀ bad => ?_
  obtain ⟨yes, m, rfl⟩ := keys m₀
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨r, -, rfl, rfl, rfl, rfl, rfl, rfl⟩ := committed m₁ m₂
  obtain ⟨a, ha, m⟩ := mem_then.1 m
  obtain ⟨b, hb, m⟩ := mem_then.1 m
  have k := opens model safeguards r (endRule.on f)
  have said {a} {check : Check Unit} (m : a ∈ ((decides check).run f).support) (yes : Check.at (endRule.on f) check = some ()) : a = true := (PMF.mem_support_pure_iff ..).1 (run_decides yes ▸ m)
  have ha := said ha (by rw [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]; exact if_pos k.1.symm)
  have hb := said hb (forM_passes (fun master => by rw [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]; exact if_pos (k.2 master).symm) _)
  rw [mem_done.1 m, ha, hb] at bad
  cases bad
/-- The link that these files of all kits make. -/
def linkOfAll (files : K.Kit → List ProofFiles) : (linking provider key).Link × (linking provider key).LinkProof := let link kit := linkOf (K.modes kit) (K.part kit) (files kit); ((link · |>.1), (link · |>.2))
theorem verify_link {ck} {a b : K.Kit → Sealed} {files} (k : ∀ kit, Linked (K.modes kit) (K.part kit) (endRule.on f) (a kit).1 (b kit).1 (some (linkOf (K.modes kit) (K.part kit) (files kit)))) :
    ((linking provider key).verifyLink ck a b (linkOfAll files).1 (linkOfAll files).2).run f = PMF.pure true :=
  run_decides (forM_passes (fun kit => by rw [Check.at_bind]; exact (congrArg (Option.bind · _) (k kit _ rfl).1).trans (k kit _ rfl).2) _)
theorem verify_request {a b : K.Kit → Sealed} {last : Option (K.Kit → List ProofFiles)} {name request proof}
    (linked : ∀ kit, Linked (K.modes kit) (K.part kit) (endRule.on f) (a kit).1 (b kit).1 ((last.map (· kit)).map (linkOf (K.modes kit) (K.part kit))))
    (k : let kit := (key name).1.1; let link := (last.map (· kit)).map (linkOf (K.modes kit) (K.part kit))
      Check.at (endRule.on f) (checkRequest (K.modes kit) (K.part kit) (K.Fits kit) (key name).1.2 (key name).2 ((a kit).1, link.elim (a kit).2 (·.1.1)) ((b kit).1, link.elim (b kit).2 (·.1.2)) request proof) = some ()) :
    ((linking provider key).argument.verify (((), ()), key name) a b (some request) (.inr (last.map linkOfAll, proof))).run f = PMF.pure true := by
  cases last with
  | none => exact run_decides k
  | some l =>
    refine (CommitAndProve.run_bind ..).trans ?_
    rw [verify_link linked, PMF.pure_bind]
    refine (CommitAndProve.run_bind ..).trans ?_
    exact (congrArg (PMF.bind · _) (run_decides k)).trans (PMF.pure_bind ..)
variable {budget : K.Kit → LinkBudget} {turns : ℕ} {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop}
variable (provider key model safeguards f budget turns admits) in
/-- Each kit stands at a reachable point of its service, its turns are among those so far, and every proof so far passes. -/
def Kept (r : provider.Randomness) (c : K.Kit → Commitment) (files : K.Kit → List ProofFiles)
    (sessions : List ((Key × Option Request) × (linking provider key).argument.Proof)) (st : (linking provider key).argument.State) : Prop :=
  ∃ (last : Option (K.Kit → List ProofFiles)) (t : K.Kit → List Served) (s : ∀ kit, (provider.service model safeguards kit).State), let served := sessions.map (·.1); let setup kit := (files kit).headD CodeToy.Argument.noFiles
    (∀ kit, Stands (provider.service model safeguards kit) (budget kit) f (admits kit) turns (c kit) (files kit) (last.map (· kit)) (t kit) (s kit) ∧
      (Linked (K.modes kit) (K.part kit) (endRule.on f) (c kit) (setup kit).safeguardCommitment ((last.map (· kit)).map (linkOf (K.modes kit) (K.part kit))) ∧
      (t kit).length ≤ served.length) ∧ (t kit).count .link = served.countP (·.2.isNone) ∧ ((t kit).reverse.takeWhile (· ≠ .link)).count .batch ≤ (served.reverse.takeWhile (·.2.isSome)).length) ∧
    st = (last.map linkOfAll, ⟨model, safeguards, r, s, fun kit => (t kit).count .batch, served.countP (·.2.isNone)⟩) ∧
    ∀ x ∈ sessions, CommitAndProve.Preprocessing.Passes f ((linking provider key).argument.verify (((), ()), key x.1.1)
      (fun kit => (cut (headLength (K.modes kit).model) (c kit, (setup kit).weights)).1) (fun kit => (cut (headLength (K.part kit)) ((setup kit).safeguardCommitment, (setup kit).safeguardWeights)).1) x.1.2 x.2)
variable {Valid : ∀ kit, K.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, K.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
theorem Kept.step (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit))
    (serves : ∀ kit, HoldsInEveryRun (((provider.service model safeguards kit).within (budget kit)).underRule endRule) (limits (admits kit) (turns + 1))
      fun hash => Serves (K.modes kit) (K.part kit) (Valid kit) (IsVerdict kit) (budget kit) (K.weights model kit) (K.safeguard safeguards kit) (endRule.on hash))
    (few : turns < 2 ^ 64) {links N} (within : ∀ kit, links ≤ (budget kit).links ∧ N ≤ (budget kit).batches ∧ 1 ≤ (budget kit).batches) (first : FirstSlot provider) (empty : ∀ kit, ∃ mode, admits kit mode [])
    {r c files sessions st} {x : Key × Option Request} {out} (inv : Kept provider key model safeguards f budget turns admits r c files sessions st)
    (right : ∀ request ∈ x.2, let kit := (key x.1).1.1; let mode := (key x.1).1.2; let prompt := (key x.1).2 :: request.words
      admits kit mode [alone (key x.1).2 request] ∧ Valid kit mode (K.weights model kit) prompt request.reply ∧ K.Fits kit mode prompt request.reply ∧
      ∀ bits ∈ request.bits, ∀ b, IsVerdict kit mode (K.weights model kit) (K.safeguard safeguards kit) prompt request.reply b → b = bits)
    (allowed : CommitAndProve.Preprocessing.renewing links N turns (sessions.map (·.1)) x)
    (made : out ∈ (((linking provider key).argument.prove (((), ()), key x.1) st x.2).run f).support) :
    Kept provider key model safeguards f budget turns admits r c files (sessions ++ [(x, out.1)]) out.2 := by
  obtain ⟨last, t, s, a, rfl, all⟩ := inv
  obtain ⟨short, left⟩ := allowed
  obtain ⟨name, _ | request⟩ := x
  · obtain ⟨mid, m₁, e⟩ := mem_then.1 made
    obtain ⟨y, m₂, e'⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
    have e : out = (.inl (linkOfAll fun kit => (y kit).1), some (linkOfAll fun kit => (y kit).1), ⟨model, safeguards, r, fun kit => (y kit).2, fun kit => (t kit).count .batch, (sessions.map (·.1)).countP (·.2.isNone) + 1⟩) := by
      rw [mem_done.1 e, mem_pure.1 e']; rfl
    clear made m₁; subst e
    have k kit := (a kit).1.link (has kit) (serves kit) few ((a kit).2.1.2.trans_lt short) ((a kit).2.2.1.trans_lt (left.trans_le (within kit).1)) (within kit).2.2 (empty kit).choose_spec
      (file := (y kit).1) (st' := (y kit).2) ((a kit).2.2.1 ▸ Star.mem_each m₂ kit :)
    refine ⟨some fun kit => (y kit).1, fun kit => t kit ++ [Served.link], fun kit => (y kit).2, fun kit => ⟨(k kit).1, ⟨(k kit).2, by simpa using (a kit).2.1.2⟩, by simpa using (a kit).2.2.1, by simp⟩, by simp,
      fun z hz => (List.mem_append.1 hz).elim (all z) fun hz => ?_⟩
    obtain rfl := List.mem_singleton.1 hz
    exact Keyed.Proof.Serving.passes (verify_link (provider := provider) (key := key) (ck := ((), ())) fun kit => (k kit).2)
  · obtain ⟨fits, valid, fit, one⟩ := right request rfl
    let kit := (key name).1.1
    obtain ⟨mid, m₁, e⟩ := mem_then.1 made
    obtain ⟨⟨file, package, s'⟩, m₂, m₃⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
    obtain ⟨⟨bitCheck, s''⟩, m₄, e'⟩ : ∃ x ∈ ((if request.bits.isSome then (provider.service model safeguards kit).part s' ((t kit).count .batch) () else pure (none, s')).run (endRule.on f)).support,
        mid = (proofOf file.1 (package 0).2 x.1, ⟨model, safeguards, r, Function.update s kit x.2, Function.update (fun kit => (t kit).count .batch) kit ((t kit).count .batch + 1), (sessions.map (·.1)).countP (·.2.isNone)⟩) := by
      dsimp only at m₃
      split at m₃ <;> rename_i b <;> simp only [b, if_true, if_false, Bool.false_eq_true] <;> obtain ⟨x, hx, e'⟩ := mem_bind.1 m₃ <;> exact ⟨x, hx, mem_pure.1 e'⟩
    have e : out = (.inr (last.map linkOfAll, mid.1), last.map linkOfAll, mid.2) := mem_done.1 e
    clear made m₁ m₃; subst e e'
    have k := (a kit).1.serve (Fits := K.Fits kit) (has kit) (serves kit) few ((a kit).2.1.2.trans short.le) (mode := (key name).1.2) ((a kit).2.2.2.trans_lt (left.trans_le (within kit).2.1)) fits m₂ (first _ _ _ _ _ _ _ _ m₂) m₄ valid fit one
    refine ⟨last, Function.update t kit (t kit ++ [.batch]), Function.update s kit s'', fun i => ?_, ?_, fun z hz => (List.mem_append.1 hz).elim (all z) fun hz => ?_⟩
    · obtain ⟨u, ⟨v, w⟩, y, z⟩ := a i
      by_cases e : i = kit
      · subst e; rw [Function.update_self, Function.update_self]
        exact ⟨k.1, ⟨v, by simpa using w⟩, by simpa using y, by simpa using z⟩
      · rw [Function.update_of_ne e, Function.update_of_ne e]
        exact ⟨u, ⟨v, by simpa using w.trans (Nat.le_succ _)⟩, by simpa using y, by simpa using z.trans (Nat.le_succ _)⟩
    · have : Function.update (fun kit => (t kit).count .batch) kit ((t kit).count .batch + 1) = fun i => (Function.update t kit (t kit ++ [.batch]) i).count .batch :=
        funext fun i => by by_cases e : i = kit <;> simp [e]
      simp [this]
    obtain rfl := List.mem_singleton.1 hz
    exact Keyed.Proof.Serving.passes (verify_request (fun i => (a i).2.1.1) k.2)
end Proof.Serving
variable {K : Kits} {provider : K.Provider} {Key Shown Drawn : Type} {key : Key → K.Place × ℕ} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × ((provider.service model safeguards kit).within (budget kit)).State)}
variable (provider budget draw outset) in
/-- After the common draw each kit begins as it may alone, and kits on one master name one digest. -/
def Begins : Prop := ∀ model safeguards hash, ∀ drawn ∈ (draw.run hash).support, ∀ begun : ∀ kit, Commitment × List ProofFiles × ((provider.service model safeguards kit).within (budget kit)).State, (∀ kit, begun kit ∈ ((outset model safeguards kit drawn).run hash).support) →
  let guard kit := ((begun kit).2.1.headD CodeToy.Argument.noFiles).safeguardCommitment
  ∀ kit, begun kit ∈ (((provider.service model safeguards kit).within (budget kit)).start.run hash).support ∧ (begun kit).1 = (begun 0).1 ∧ guard kit = guard (K.leader kit)
open KL.Keyed.Proof.Serving hiding opening keys committed Kept in open KL.Keyed.Kits.Proof.Serving in
/-- **Completeness with links for kits**, with error 0, at any relation whose right requests are right at the key's kit and admitted there. -/
theorem completeness {R : CommitAndProve.Preprocessing.Relation Key K.Model K.Safeguards Request Shown} {links N turns : ℕ} {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {Valid : ∀ kit, K.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, K.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
    (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (starts : Starts provider budget draw outset) (begins : Begins provider budget draw outset) (opens : Opens provider) (first : FirstSlot provider)
    (few : turns < 2 ^ 64) (within : ∀ kit, links ≤ (budget kit).links ∧ N ≤ (budget kit).batches ∧ 1 ≤ (budget kit).batches) (empty : ∀ model safeguards kit, ∃ mode, admits model safeguards kit mode [])
    (right : ∀ name model safeguards request, R.holds name model safeguards request → R.takes name request → let kit := (key name).1.1; let mode := (key name).1.2; let prompt := (key name).2 :: request.words
      admits model safeguards kit mode [alone (key name).2 request] ∧ Valid kit mode (K.weights model kit) prompt request.reply ∧ K.Fits kit mode prompt request.reply ∧
      ∀ bits ∈ request.bits, ∀ b, IsVerdict kit mode (K.weights model kit) (K.safeguard safeguards kit) prompt request.reply b → b = bits)
    (serves : ∀ model safeguards kit, HoldsInEveryRun (((provider.service model safeguards kit).within (budget kit)).underRule endRule) (limits (admits model safeguards kit) (turns + 1))
      fun hash => Serves (K.modes kit) (K.part kit) (Valid kit) (IsVerdict kit) (budget kit) (K.weights model kit) (K.safeguard safeguards kit) (endRule.on hash)) :
    CommitAndProve.Preprocessing.Completeness R.withLinks (linking provider key).argument (CommitAndProve.Preprocessing.renewing links N turns) 0 := by
  refine ⟨opening opens, fun model safeguards V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m₀ ⟨w, hw, bad⟩ => bad ?_))⟩
  obtain ⟨w', m, e⟩ := keys m₀
  obtain rfl : w' = w := Option.some.inj (e.symm.trans hw)
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨r, hr, e₁⟩ := committed m₁ m₂
  obtain ⟨_, started, e₃⟩ := (PMF.mem_support_map_iff ..).1 ((starts model safeguards (endRule.on f)).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩ :)
  obtain ⟨ν, d, u⟩ := Ride.mem_bind started
  obtain ⟨y, u', rfl⟩ := Ride.mem_map_run u
  have b := begins model safeguards _ ν d y (Star.mem_each u')
  simp only [Prod.mk.injEq] at e₃
  obtain ⟨e₄, e₅, e₆⟩ := e₃
  replace e₆ := (Prod.mk.inj e₆).1
  simp only [← congrFun e₄, ← congrFun e₅] at e₁
  obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := e₁
  have begun kit : Stands (provider.service model safeguards kit) (budget kit) f (admits model safeguards kit) turns (y kit).1 (y kit).2.1 none [] (provider.begin model safeguards r kit) := by
    obtain ⟨z, hz, e⟩ := mem_bind.1 (b kit).1
    have e := mem_pure.1 e
    have e' := congrFun e₆ kit
    rw [e] at e' ⊢
    exact .start ((Prod.mk.inj e').2 ▸ hz)
  have once kit := ((begun kit).probe (has kit) (serves model safeguards kit) few (Nat.zero_le _) (within kit).2.2 (empty model safeguards kit).choose_spec).1
  obtain ⟨ivk, _, _, _, _, -, -, all⟩ := loop (A := (linking provider key).argument) (Z := Z) (f := f) (start := _)
    (Kept provider key model safeguards f budget turns (admits model safeguards) r (y · |>.1) (y · |>.2.1))
    (fun v st x out _ inv asked made => Kept.step has (serves model safeguards) few within first (empty model safeguards) inv
      (fun request e => right _ _ _ _ ((fair v x asked).1 request e) ((fair v x asked).2.1 request e)) (fair v x asked).2.2 (by exact made))
    (V _) ⟨_, [], [], []⟩ _ rfl ⟨none, fun _ => [], _, fun kit => ⟨begun kit, ⟨nofun, le_rfl⟩, rfl, le_rfl⟩, rfl, fun _ k => nomatch k⟩ _ m
  unfold CommitAndProve.Preprocessing.Served
  rw [ivk]
  refine ⟨⟨Keyed.Proof.Serving.passes (run_decides ?_), Keyed.Proof.Serving.passes (run_decides ?_)⟩, all⟩
  · rw [checkModel, Check.at_bind, Check.at_guard, if_pos (by exact fun kit => (b kit).2.1)]; exact forM_passes (fun kit => (once kit).1) _
  · rw [checkSafeguards, Check.at_bind, Check.at_guard, if_pos (by exact fun kit => (b kit).2.2)]; exact forM_passes (fun kit => (once kit).2) _
end KL.Keyed.Kits
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Completeness renewing)
variable {J : Final.Beside} (rule : Rule J)
namespace Proof
theorem committed {T : ServiceTypes} {G X W S : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G ℕ} {honest : W → S → Honest protocol X Tape ℕ} {later secrets sample first model part has} (w s r h) :
    let own := Provider.ofHonest honest later secrets sample first model part has; let P := protocol first
    ((own.releaseModel w r).evaluate h).1 = (P.model.commit P.randomString (model w r).secret (own.modelCoins w r)).evaluate h ∧
    ((own.releaseSafeguard w s r).evaluate h).1 = (part.commit P.randomString (((honest w s).committers first (secrets w s) r).safeguard part has).secret (own.safeguardCoins w s r)).evaluate h := by
  simp only [Provider.ofHonest, evaluate_bind, evaluate_pure]
  exact ⟨Committed.release_commitment .., release_commitments.2 part has⟩
theorem drawn {h ν} (d : ν ∈ (J.masters.run h).support) (kit c) : ν (J.master kit c) ∈ ((Compiler.Kits.master _ ((J.site kit).half c).code.n).run h).support := by
  have e : ((J.site kit).half c).code = ((J.site (J.owner (J.master kit c)).1).half (J.owner (J.master kit c)).2).code := by
    cases c; exacts [congrArg (·.1) (J.alike kit).1, congrArg (·.1) (J.alike kit).2.1]
  rw [e]; exact Star.mem_each d (J.master kit c)
end Proof
end KL.Keyed.Beside
