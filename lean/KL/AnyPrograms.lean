-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyPrograms.lean: programs that are equal but for certificates, unread kinds and meaning give one verifier, which enforces all their claims at once. -/
import KL.IndexModes
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
variable {p : ℕ} [Big p]
def Draws (G G' : Ground p) (ms : List Move) : Prop := ∀ {work counts made watch}, .draw work counts made watch ∈ ms → ∀ q ∈ made, q.2.2.val G.gen = q.2.2.val G'.gen
theorem make_congr {G G' : Ground p} {made} (k : ∀ q ∈ made, q.2.2.val G.gen = q.2.2.val G'.gen) (raw) : make G raw made = make G' raw made := funext₂ fun σ i => by
  unfold make; cases e : made.lookup i; exacts [rfl, congrFun (k _ (mem_of_lookup e)) _]
theorem step_certs {cfg : Config} {certs z m y y'} (a : step cfg z m = some y) (b : step { cfg with certs } z m = some y') : y = y' := by
  cases m
  case draw => simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at a b; exact a.2.symm.trans b.2
  all_goals exact Option.some.inj (a.symm.trans b)
theorem runs_alike {cfg : Config} {certs} {G G' : Ground p} {α : Type} {out : _ → _ → α} : ∀ {ms z y y'}, run cfg ms z = some y → run { cfg with certs } ms z = some y' →
    y = y' ∧ (tosses cfg ms z).map (·.1) = (tosses { cfg with certs } ms z).map (·.1) ∧ (Draws G G' ms → verifier cfg G out ms z = verifier { cfg with certs } G' out ms z)
  | [], _, _, _, a, b => ⟨Option.some.inj (a.symm.trans b), rfl, fun _ => rfl⟩
  | m :: ms, z, _, _, a, b => by
    simp only [run, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at a b
    obtain ⟨u, a, a'⟩ := a; obtain ⟨_, b, b'⟩ := b; obtain rfl := step_certs a b
    obtain ⟨x, y, w⟩ := runs_alike (G := G) (G' := G') (out := out) a' b'
    refine ⟨x, by simp only [tosses, a, b, List.map_append, y]; cases m <;> rfl, fun k => funext₂ fun σ ρ => ?_⟩
    simp only [verifier, a, b, w fun m => k (.tail _ m)]
    cases m <;> first | rfl | simp only [make_congr (k (.head _))]
theorem Debt.moved {G G' : Ground p} {σ} {d : Debt} (pt : G.pt = G'.pt) (h : d.Holds G σ) (k : d = .format → G'.Format (σ wts)) : d.Holds G' σ := by
  obtain ⟨⟩ := G; obtain ⟨⟩ := G'; cases pt; cases d <;> first | exact h | exact k rfl
section
variable {J : Type} [Nonempty J] {G : Ground p} {E : J → Ground p} (pt : ∀ j, G.pt = (E j).pt) (all : ∀ w, G.Format w ↔ ∀ j, (E j).Format w)
include pt all
theorem holds_all {σ} {P : Props} : P.Holds G σ 0 0 ↔ ∀ j, P.Holds (E j) σ 0 0 :=
  ⟨fun h j => ⟨h.1, fun d m => Debt.moved (pt j) (h.2 d m) fun e => (all _).1 (e ▸ h.2 d m : Debt.format.Holds G σ) j⟩,
    fun h => let j := Classical.arbitrary J; ⟨(h j).1, fun d m => Debt.moved (pt j).symm ((h j).2 d m) fun e => (all _).2 fun i => (e ▸ (h i).2 d m : Debt.format.Holds (E i) σ)⟩⟩
theorem setting_all {book : Book} {data} (h : ∀ j, book.OneSetting (E j) data) : book.OneSetting G data := fun σ k =>
  ⟨fun t m r => (h (Classical.arbitrary J) σ k).1 t m ((holds_all pt all).1 r _), fun L m r => (holds_all pt all).2 fun j => (h j σ k).2 L m ((holds_all pt all).1 r j)⟩
end

/-! ## One-time programs -/
namespace System
structure SameOnce (A B : System p) : Prop where
  sizes : (A.code, A.longer, A.rows, A.tail, A.maskShape) = (B.code, B.longer, B.rows, B.tail, B.maskShape)
  texts : (A.once, A.offline, A.link, A.bound, A.frame) = (B.once, B.offline, B.link, B.bound, B.frame)
  pt : A.pt = B.pt
  data : A.onceData = B.onceData
  draws : ∀ l s, Draws A.toGround B.toGround (A.tie l s).moves
def Formats (S : System p) : Prop := ∀ σ : Leaves (ZMod p), (∀ i ∈ S.once.book.base, σ i = S.onceData i) → ∀ R ∈ S.once.rules, R.Holds S.toGround σ 0 0 → S.Format (σ wts)
/-- Each row of the copy has a member of its list that fits the answers. -/
def Listed (S : System p) (index : Bytes) (word : Oracle) : Prop := ∀ j < S.rows, ∃ u, rowF S.pt u (oracleLeaf (S.codeAt true).n S.rows word) (readLeaf [1, S.rows - 1] (index.drop 32)) (readLeaf [1] index) (0 + j) (S.codeAt true)
variable {A B : System p}
theorem tie_ok (a : A.accepts) (l s) : A.ties (A.tie l s) (!l) := by
  obtain ⟨-, -, x, y, -⟩ := (of_decide_eq_true a).2.2.2.2.2 s; cases l; exacts [x, y]
theorem SameOnce.trans {C} (a : SameOnce A B) (b : SameOnce B C) : SameOnce A C := ⟨a.1.trans b.1, a.2.trans b.2, a.3.trans b.3, a.4.trans b.4, fun l s _ _ _ _ m q k => (a.5 l s m q k).trans (b.5 l s (by
  have := a.2; simp only [Prod.mk.injEq] at this; simpa only [Programs.tie, this] using m) q k)⟩
theorem SameOnce.eq (k : SameOnce A B) (a : A.accepts) (b : B.accepts) : (∀ l s, A.proofOnce (A.tie l s) = B.proofOnce (B.tie l s)) ∧ A.schemeLayout = B.schemeLayout ∧ A.Fixes = B.Fixes ∧ @load _ _ A = @load _ _ B := by
  have ran {A : System p} (a : A.accepts) (l s) : ∃ y, run (A.cfg false) (A.tie l s).moves (A.start false) = some y := let ⟨y, e, _⟩ := (Option.any_eq_true _ _).1 (of_decide_eq_true (tie_ok a l s)).1; ⟨y, e⟩
  replace a := ran a; replace b := ran b
  obtain ⟨⟨⟩, ⟨⟩, rfl⟩ := A; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := B; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, k⟩ := k
  refine ⟨fun l s => funext₂ fun _ _ => congrFun₂ ((runs_alike (a l s).choose_spec (b l s).choose_spec).2.2 (k l s)) _ _, ?_, rfl, rfl⟩
  simp only [schemeLayout, layoutOf, Programs.tossesOf]
  congr; funext l s; congr; funext j
  exact congrArg (List.getD · j 0) (runs_alike (out := fun _ _ => ()) (a l s).choose_spec (b l s).choose_spec (G := ⟨_, ‹_›, 0, ⊤⟩) (G' := ⟨_, ‹_›, 0, ⊤⟩)).2.1
theorem copy_eq (pt : A.pt = B.pt) (c : A.codeAt true = B.codeAt true) (r : A.rows = B.rows) (t : A.tail = B.tail) : A.Fixes = B.Fixes ∧ A.shape = B.shape := by
  have l : A.code.len = B.code.len := congrArg (·.len) c
  exact ⟨by funext _ _ _; simp only [Fixes, payload, Programs.shape, *], by simp only [Programs.shape, *]⟩
theorem once_all {J : Type} [Nonempty J] {B : J → System p} (same : ∀ j, SameOnce A (B j)) (yes : A.accepts) (far : Certified A.toGround A.certs) (one : ∀ j, (B j).once.book.OneSetting (B j).toGround (B j).onceData ∧ (B j).Formats)
    (l s) {word point} (answer other) (apart : outsideF A.pt (oracleLeaf A.code.n A.rows word) (samplePoints p point) A.rows A.code) {claim : Bytes → Prop}
    (h : ∀ index, let w := A.load word (readLeaf [1, A.rows - 1] answer) (samplePoints p point) false; ((!l) → ∀ j, (B j).Format w) → A.Fixes index other w → claim index) :
    (A.proofOnce (A.tie l s) point answer).Enforces claim [(given, word)] ((A.tossesOf false (A.tie l s).moves).map (up ·.2)) := by
  let C : System p := { A with Format w := ∀ j, (B j).Format w, Mode := Empty, describe := nofun, batchData := nofun, inputs := nofun, claim := nofun }
  have once j : (B j).once = A.once := (congrArg (·.1) (same j).texts).symm
  rw [(SameOnce.eq (A := A) (B := C) ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩ yes yes).1]
  exact once_enforces (S := C) yes far ⟨setting_all (G := C.toGround) (E := fun j => (B j).toGround) (same · |>.pt) (fun _ => .rfl) fun j => by have := (one j).1; rwa [once, ← (same j).data] at this, nofun⟩
    ⟨fun σ k R m r j => (one j).2 σ (by rw [once, ← (same j).data]; exact k) R (once j ▸ m) ((holds_all (G := C.toGround) (E := fun j => (B j).toGround) (same · |>.pt) fun _ => .rfl).1 r j), nofun⟩ (tie_ok yes l s) answer other apart h
end System

/-! ## Batches -/
namespace Guarded
def Claims (S : Guarded p) (mode : S.Mode) : Prop := (∀ slot prompt output mine (σ : Leaves (ZMod p)), slot < S.slots → S.input mode slot prompt output = some mine → (∀ i ∈ S.batch.book.base, σ i = S.batchData mode i) →
    (∀ q ∈ S.batch.own, σ q.1 = mine q.1) → S.Format (σ wts) → ∀ R ∈ S.batch.rules, R.Holds S.toGround σ 0 0 → S.claim mode (σ wts) prompt output) ∧
  ∀ slot prompt output mine verdict (σ σ' : Leaves (ZMod p)), slot < S.slots → verdict < S.verdicts → S.input mode slot prompt output = some mine →
    (∀ i ∈ S.batch.book.base, σ i = S.batchData mode i) → (∀ i ∉ S.config.own, σ' i = σ i) →
    (∀ q ∈ S.batch.own, σ q.1 = mine q.1 ∧ σ' q.1 = S.reading mode slot verdict q.1) → S.Format (σ wts) → S.Shaped (σ guardWts) →
    (∃ R ∈ S.batch.rules, R.Holds S.toGround σ 0 0) → (∃ R ∈ S.batch.rules, R.Holds S.toGround σ' 0 0) → S.IsRight mode (σ wts) (σ guardWts) prompt output verdict
def Gives (S : Guarded p) (mode : S.Mode) (w s : List ℕ → ZMod p) (outcome : System.Outcome p) (slot : ℕ) (e : Sealed) (prompt : List Token) : Prop :=
  S.claim mode w prompt e.output ∧ ∀ v ∈ S.read mode outcome slot e.verdictMasks, S.IsRight mode w s prompt e.output v
/-- batch_enforces from the batch's debts alone; a client's yes also shows that both copies have their lists. -/
theorem batch_alone {S : Guarded p} (yes : S.passes) (far : { S with index := {} }.Grounded) (mode : S.Mode) (told : (∀ f ∈ S.index.sure ++ S.index.far, f.Says S.toGround (S.batchData mode) 0) ∧ ∀ rows, S.Shaped rows → S.Carries (S.batchData mode) rows)
    (one : S.batch.book.OneSetting S.toGround (S.batchData mode)) (forcing : S.Claims mode) (second : Bool) (index index' : Bytes) (word word' : Oracle) (entries : ℕ → Sealed) {claim : System.Outcome p → Prop}
    (h : ∀ outcome, (∀ (w : S.model.Weights) (s : S.safe.Weights), S.model.Fixes index word w.1 → S.safe.Fixes index' word' s.1 → ∀ slot < S.slots,
      ∀ prompt : List Token, prompt.tail = (entries slot).prompt → S.client mode outcome slot (entries slot).masks prompt (entries slot).output →
        (S.model.Listed index word ∧ S.safe.Listed index' word') ∧ S.Gives mode w.1 s.1 outcome slot (entries slot) prompt) → claim outcome) :
    (S.proofBatch mode second index index').Enforces claim [(given, word), (guardWord, word')] ((S.dues second).map (up ·.2)) := by
  by_cases some : ∃ (w : S.model.Weights) (s : S.safe.Weights), S.model.Fixes index word w.1 ∧ S.safe.Fixes index' word' s.1
  swap; · exact enforces_always (fun _ => h _ fun w s a b => absurd ⟨w, s, a, b⟩ some) _ _ _
  obtain ⟨w₀, s₀, fixes, fixes'⟩ := some
  let client (q : ℕ × ℕ) : Leaves (ZMod p) :=
    update ((S.input mode q.1 (q.2 :: (entries q.1).prompt) (entries q.1).output).getD 0) mask (readLeaf S.maskShape (entries q.1).masks)
  let read (q : ℕ × ℕ) : Leaves (ZMod p) := update (S.reading mode q.1 q.2) mask (readLeaf S.maskShape (entries q.1).verdictMasks)
  have see := start_sees yes (mode := mode) (index := index) (index' := index') (oracleLeaf (S.codeAt true).n S.rows word)
    (S.model.load word (readLeaf [1, S.rows - 1] (index.drop 32)) (readLeaf [1] index)) (oracleLeaf (S.guard.codeAt true).n S.guard.rows word')
    (S.safe.load word' (readLeaf [1, S.guard.rows - 1] (index'.drop 32)) (readLeaf [1] index'))
    (b := valueF S.pt (oracleLeaf (S.codeAt true).n S.rows word) (readLeaf [1, S.rows - 1] (index.drop 32)) (readLeaf [1] index) S.rows (S.codeAt true))
    (b' := valueF S.pt (oracleLeaf (S.guard.codeAt true).n S.guard.rows word') (readLeaf [1, S.guard.rows - 1] (index'.drop 32)) (readLeaf [1] index') S.guard.rows (S.guard.codeAt true))
  have hush i (a : i ∈ S.mute.1 ∨ i ∈ S.mute.2) {mine : Leaves (ZMod p)} (e : mine i = 0) {x} : i ∈ S.config.own ∧ update mine mask x i = 0 :=
    have own := far.2.1.1 i (List.mem_append.2 a)
    ⟨List.mem_cons_of_mem _ own, (update_of_ne (by have := Pair.big yes (List.mem_append_right _ own); unfold mask; omega) _ _).trans e⟩
  have base i (hi : i ∈ S.batch.book.base) := (see i (List.mem_append_right [_, _, _, _, _] hi)).symm.trans (seen_base yes hi)
  have sure := begin_sure (ρ := 0) yes see rfl rfl rfl rfl (List.forall_mem_cons.2 ⟨clip_clip _ _, List.forall_mem_singleton.2 (by rw [start_copy yes]; exact funext fun _ => ite_self _)⟩) (clip_clip _ _)
  generalize hσ : S.startWith _ _ _ _ _ _ _ _ _ = σ₀ at sure
  obtain ⟨ms, live, starts, last, dead, blank, ran, met, checks, ops, le, arg⟩ := Pair.true_start yes σ₀ second
  subst hσ
  rw [proofBatch, verifier_ops, ← ops, ← verifier_ops]
  refine enforces_more _ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (le.imp fun _ _ => up_mono))) ?_
  have all : Holders S.config ((List.range S.slots ×ˢ List.range S.classes).map client ++ (List.range S.slots ×ˢ List.range S.verdicts).map read) :=
    ⟨_, _, rfl, by simp [Pair.config, Programs.cfg, List.length_product], by simp [Pair.config, List.length_product],
      List.forall_mem_map.2 fun q _ i a => hush i (.inl a) (by cases e : S.input mode q.1 _ _; exacts [rfl, far.2.2.1 _ _ _ _ _ e i a]),
      List.forall_mem_map.2 fun q _ i a => hush i (.inr a) (far.2.2.2 _ _ _ i a)⟩
  refine KL.enforce one S.prime far.1 all _ (arg p _ _ _ _ _ S.prime one far.1 all) ⟨{ sure with live := fun c m => (dead c m).1, sides := fun s m => by simp [blank s m, Props.ids] }, fun c m => (dead c m).2,
      List.forall_mem_cons.2 ⟨fixes'.1, List.forall_mem_cons.2 ⟨fixes.1, List.forall_mem_cons.2 ⟨fun good => (congrArg S.Format (fixes.load (sides yes).1 good)).mpr w₀.2.2,
        List.forall_mem_cons.2 ⟨fun τ _ _ same _ good => ?_, fun f m => have m := List.mem_of_mem_filter m; told_at yes base m (told.1 f m)⟩⟩⟩⟩,
      fun _ _ s m => blank s m ▸ fun h => ⟨_, List.mem_singleton_self _, h⟩⟩ see
    (List.forall_mem_cons.2 ⟨⟨word, rfl, fun a c h => ?_⟩, List.forall_mem_singleton.2 ⟨word', rfl, fun a c h => ?_⟩⟩)
    fun y σ τ ρ run final t see kept shared => h _ fun w s fixes fixes' slot hs prompt tail holds => ?_
  · have good := good.2 _ List.mem_cons_self
    have low i (m : i ∈ [guardWord, guardAns, guardZ, guardWts]) := same i (List.mem_append_left _ m)
    simp (disch := decide) only [Debt.Holds, Pair.other, low] at good
    exact Carries.here (told.2 _ ((congrArg S.Shaped ((low guardWts (by decide)).trans (fixes'.load (sides yes).2 good))).mpr s₀.2.2))
      fun i m => (same i (List.mem_append_right _ m)).trans (base i ((of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.2.2.1.1 m))
  · obtain ⟨rfl, rfl⟩ : (S.codeAt true).n - 1 = a ∧ S.rows - 1 = c := by
      simpa using show some [(S.codeAt true).n - 1, S.rows - 1] = some [a, c] from lookup_of_mem (Pair.tidy yes).apart h
    rfl
  · obtain ⟨rfl, rfl⟩ : (S.guard.codeAt true).n - 1 = a ∧ S.guard.rows - 1 = c := by
      simpa using show some [(S.guard.codeAt true).n - 1, S.guard.rows - 1] = some [a, c] from lookup_of_mem (Pair.tidy yes).apart h
    rfl
  obtain rfl : last = y := Option.some.inj (ran.symm.trans run)
  have low i (hi : i < 13 ∧ i ≠ 7) mine : withOwn S.config σ mine i = _ := (if_neg (Pair.low yes hi).2).trans (kept i (Pair.low yes hi).1)
  have goal {mine masks} (hm : update mine mask (readLeaf S.maskShape masks) ∈ (List.range S.slots ×ˢ List.range S.classes).map client ++
      (List.range S.slots ×ˢ List.range S.verdicts).map read) (pass : S.ownPass (second, τ, ρ) mine masks) : let μ := withOwn S.config σ (update mine mask (readLeaf S.maskShape masks))
      μ wts = w.1 ∧ μ guardWts = s.1 ∧ (∀ q ∈ S.batch.own, μ q.1 = mine q.1) ∧ (∃ R ∈ S.batch.rules, R.Holds S.toGround μ 0 0) ∧ S.model.Listed index word ∧ S.safe.Listed index' word' := by
    obtain ⟨g, hg, k⟩ := t.goal final see hm shared fun c a b => List.all_eq_true.1 pass c (List.mem_filter.2 ⟨checks ▸ a, by simpa using b⟩)
    obtain ⟨a, R, b, c⟩ := (of_decide_eq_true met).2 g hg
    have good := k.2 _ (a List.mem_cons_self)
    have good' := k.2 _ (a (List.mem_cons_of_mem _ List.mem_cons_self))
    simp (disch := decide) only [Debt.Holds, Programs.word, Pair.other, low] at good good'
    refine ⟨(low wts (by decide) _).trans (fixes.load (sides yes).1 good), (low guardWts (by decide) _).trans (fixes'.load (sides yes).2 good'), fun q hq => ?_,
      ⟨R, b, (Props.holds_nameless ((of_decide_eq_true yes).2.2.2.1.1 R b)).1 (k.sub c)⟩, good, good'⟩
    have := Pair.big yes (List.mem_append_right _ (List.mem_map_of_mem hq))
    exact (if_pos (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))).trans (update_of_ne (by unfold mask; omega) _ _)
  obtain ⟨formed, pass⟩ := of_decide_eq_true holds
  obtain ⟨mine, input, passes⟩ := (Option.any_eq_true _ _).1 pass
  obtain ⟨ne, cls, -⟩ := of_decide_eq_true formed
  obtain ⟨k, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain rfl : rest = _ := tail
  obtain ⟨hw, hg, own, rule, good⟩ := goal (List.mem_append_left _ (List.mem_map.2 ⟨(slot, k), List.pair_mem_product.2 ⟨List.mem_range.2 hs, List.mem_range.2 cls⟩,
    by simp only [client, input, Option.getD_some]⟩)) passes
  have base := fun m => (t.toSure.withOwn m).based.2
  refine ⟨good, rule.elim fun R a => hw ▸ forcing.1 slot _ _ mine _ hs input (base _) own (hw.symm ▸ w.2.2) R a.1 a.2, fun v hv => ?_⟩
  have pass' := List.find?_some hv
  have lt := List.mem_of_find?_eq_some hv
  obtain ⟨-, -, own', rule', -⟩ := goal (List.mem_append_right _ (List.mem_map_of_mem (a := (slot, v)) (List.pair_mem_product.2 ⟨List.mem_range.2 hs, lt⟩))) pass'
  exact hw ▸ hg ▸ forcing.2 slot _ _ mine _ _ _ hs (List.mem_range.1 lt) input (base _) (fun i hi => (if_neg hi).trans (if_neg hi).symm) (fun q hq => ⟨own q hq, own' q hq⟩)
    (hw.symm ▸ w.2.2) (hg.symm ▸ s.2.2) rule rule'
structure SameBatch (A : Guarded p) (m : A.Mode) (B : Guarded p) (n : B.Mode) : Prop where
  sizes : (A.rows, A.tail, A.guard.rows, A.guard.tail, A.slots, A.classes, A.verdicts, A.told, A.maskShape, A.cards) = (B.rows, B.tail, B.guard.rows, B.guard.tail, B.slots, B.classes, B.verdicts, B.told, B.maskShape, B.cards)
  texts : (A.batch, A.online, A.mute, A.index) = (B.batch, B.online, B.mute, B.index)
  pt : A.pt = B.pt
  codes : A.codeAt true = B.codeAt true ∧ A.guard.codeAt true = B.guard.codeAt true
  data : A.batchData m = B.batchData n ∧ (∀ x y, ∀ z ∈ B.inputs n x y, z ∈ A.inputs m x y) ∧ A.unveil m = B.unveil n
  draws : ∀ s, Draws A.toGround B.toGround (A.online s)
theorem SameBatch.trans {A B C : Guarded p} {m n o} (a : SameBatch A m B n) (b : SameBatch B n C o) : SameBatch A m C o := ⟨a.1.trans b.1, a.2.trans b.2, a.3.trans b.3, ⟨a.4.1.trans b.4.1, a.4.2.trans b.4.2⟩,
  ⟨a.5.1.trans b.5.1, fun x y z k => a.5.2.1 x y z (b.5.2.1 x y z k), a.5.2.2.trans b.5.2.2⟩, fun s _ _ _ _ m q k => (a.6 s m q k).trans (b.6 s ((Prod.mk.inj (Prod.mk.inj a.2).2).1 ▸ m) q k)⟩
theorem SameBatch.eq {A B : Guarded p} {m n} (k : SameBatch A m B n) (a : A.passes) (b : B.passes) : (A.proofBatch m = B.proofBatch n ∧ A.batchLayout = B.batchLayout) ∧ ((∀ o s x y z, B.client n o s x y z → A.client m o s x y z ∧ B.inputs n y z = A.inputs m y z) ∧ A.read m = B.read n) ∧
    (A.model.Fixes = B.model.Fixes ∧ A.model.shape = B.model.shape) ∧ A.safe.Fixes = B.safe.Fixes ∧ A.safe.shape = B.safe.shape := by
  have ran {A : Guarded p} (a : A.passes) (s) : ∃ y, run A.config (A.online s) A.begin = some y := let ⟨y, e, _⟩ := (Option.any_eq_true _ _).1 ((of_decide_eq_true a).2.2.2.2 s).1; ⟨y, e⟩
  replace a := ran a; replace b := ran b
  have l : A.code.len = B.code.len := congrArg (·.len) k.codes.1
  have l' : A.guard.code.len = B.guard.code.len := congrArg (·.len) k.codes.2
  obtain ⟨sizes, texts, pt, ⟨c, c'⟩, ⟨d, i, r⟩, k⟩ := k
  simp only [Prod.mk.injEq] at sizes texts
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s0⟩ := sizes; obtain ⟨t1, t2, t3, t4⟩ := texts
  have z : B.begin = A.begin := by simp only [Pair.begin, Programs.start, Programs.lent_batch, Programs.part, Programs.shape, Programs.past, Programs.word, Pair.other, Pair.carry, if_true, *]
  have g : B.config = { A.config with certs := B.certs } := by simp only [Pair.config, Programs.cfg, Programs.part, if_true, A.prime, B.prime, *]
  simp only [z, g, ← t2] at b
  have e (s) (out : _ → _ → System.Outcome p) := runs_alike (out := out) (G := A.toGround) (G' := B.toGround) (a s).choose_spec (b s).choose_spec
  have f : A.ownPass = B.ownPass := by
    funext o _ _; rw [ownPass, ownPass, Pair.final, Pair.final, z, g, ← t2, (b _).choose_spec, ← (e _ default).1, ← (a _).choose_spec, s9]; rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, System.copy_eq pt c s1 s2, System.copy_eq pt c' s3 s4⟩
  · funext s x y; rw [proofBatch, proofBatch, (e s _).2.2 (k s), z, g, ← t2]; congr 1
    funext j; simp only [seenBoth, System.seenBatch, System.seen, System.beyond_batch, Programs.part, domLeaf, if_true, *]
  · funext s; simp only [batchLayout, Pair.draws, z, g, ← t2, (e s default).2.1, s0]
  · intro o s x y z h
    have : B.inputs n y z = A.inputs m y z := by
      have := (of_decide_eq_true h).2; unfold System.input at this
      cases q : B.inputs n y z; exacts [(by rw [q] at this; cases this), (i _ _ _ q).symm]
    simpa only [client, System.wellFormed, System.input, decide_eq_true_eq, this, s6, f, and_true] using h
  · funext _ _ _; simp only [read, reading, *]
/-- One verifier enforces the claims of all systems that have it. -/
theorem batch_all {J : Type} {A : Guarded p} {m} {B : J → Guarded p} {n : ∀ j, (B j).Mode} (same : ∀ j, SameBatch A m (B j) (n j)) (yes : A.passes) (yes' : ∀ j, (B j).passes) (far : { A with index := {} }.Grounded)
    (told : ∀ F, ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData m) 0)
    (debts : ∀ j, (B j).batch.book.OneSetting (B j).toGround ((B j).batchData (n j)) ∧ (B j).Claims (n j) ∧ ∀ rows, (B j).Shaped rows → (B j).Carries ((B j).batchData (n j)) rows) (second index index' word word') (entries : ℕ → Sealed) :
    (A.proofBatch m second index index').Enforces (fun outcome => ∀ j (w : (B j).model.Weights) (s : (B j).safe.Weights), (B j).model.Fixes index word w.1 → (B j).safe.Fixes index' word' s.1 → ∀ slot < (B j).slots,
      ∀ prompt : List Token, prompt.tail = (entries slot).prompt → (B j).client (n j) outcome slot (entries slot).masks prompt (entries slot).output → (B j).Gives (n j) w.1 s.1 outcome slot (entries slot) prompt)
      [(given, word), (guardWord, word')] ((A.dues second).map (up ·.2)) := by
  let Has j := ∃ (w : (B j).model.Weights) (s : (B j).safe.Weights), (B j).model.Fixes index word w.1 ∧ (B j).safe.Fixes index' word' s.1
  by_cases some : ∃ j, Has j
  swap; · exact enforces_always (fun _ j w s a b => absurd ⟨j, w, s, a, b⟩ some) _ _ _
  obtain ⟨j₀, has⟩ := some
  let K := {j // j = j₀ ∨ Has j ∧ A.model.Listed index word ∧ A.safe.Listed index' word'}
  have : Nonempty K := ⟨⟨j₀, .inl rfl⟩⟩
  let C : Guarded p := { A with
    Format w := ∀ j : K, (B j).Format w, Shaped s := ∀ j : K, (B j).Shaped s, claim _ w x y := ∀ j : K, (B j).inputs (n j) x y = A.inputs m x y → (B j).claim (n j) w x y
    IsRight _ w s x y v := ∀ j : K, (B j).inputs (n j) x y = A.inputs m x y → (B j).IsRight (n j) w s x y v }
  have e j := (same j).eq yes (yes' j)
  have all {σ P} := holds_all (G := C.toGround) (E := fun j : K => (B j).toGround) (same · |>.pt) (fun _ => .rfl) (σ := σ) (P := P)
  have part j : (B j).batch = A.batch ∧ (B j).index = A.index ∧ (B j).slots = A.slots ∧ (B j).verdicts = A.verdicts ∧ (B j).told = A.told := by
    have a := (same j).sizes; have b := (same j).texts; simp only [Prod.mk.injEq] at a b; simp only [*, and_self]
  have one (j) (w : (B j).model.Weights) (s : (B j).safe.Weights) (a : (B j).model.Fixes index word w.1) (b : (B j).safe.Fixes index' word' s.1) (g : A.model.Listed index word ∧ A.safe.Listed index' word') :=
    And.intro (System.Fixes.load (sides yes).1 ((e j).2.2.1.1 ▸ a) g.1) (System.Fixes.load (sides yes).2 ((e j).2.2.2.1 ▸ b) g.2)
  obtain ⟨w₀, s₀, a₀, b₀⟩ := has
  have both (j : K) : (B j).Format w₀.1 ∧ (B j).Shaped s₀.1 := by
    obtain ⟨j, rfl | ⟨⟨w, s, a, b⟩, g⟩⟩ := j; · exact ⟨w₀.2.2, s₀.2.2⟩
    rw [← (one _ _ _ a₀ b₀ g).1, ← (one _ _ _ a₀ b₀ g).2, (one _ _ _ a b g).1, (one _ _ _ a b g).2]; exact ⟨w.2.2, s.2.2⟩
  rw [(SameBatch.eq (A := A) (B := C) (n := m) ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, fun _ _ _ => id, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl⟩ yes yes).1.1]
  refine batch_alone (S := C) yes ⟨far.1, ⟨far.2.1.1, fun _ => ⟨nofun, fun _ _ => nofun⟩⟩, far.2.2⟩ m ⟨told _, fun rows k => ?_⟩ (setting_all (G := C.toGround) (E := fun j : K => (B j).toGround) (same · |>.pt) (fun _ => .rfl) fun j => ?_)
    ⟨fun slot x y mine σ a b c d f R g r j q => ?_, fun slot x y mine v σ σ' a b c d f g i k r r' j q => ?_⟩ second index index' word word' entries fun o k j w s a b slot lt x y z => ?_
  · have := (debts j₀).2.2 rows (k ⟨j₀, .inl rfl⟩); rwa [Carries, (part _).2.1, ← (same _).data.1] at this
  · have := (debts j).1; rwa [(part _).1, ← (same _).data.1] at this
  · have := (debts j).2.1.1 slot x y mine σ; rw [System.input, (part _).1, (part _).2.2.1, ← (same _).data.1, q] at this
    exact this a b c d (f j) R g (all.1 r j)
  · have := (debts j).2.1.2 slot x y mine v σ σ'
    rw [System.input, reading, show (B j).config.own = A.config.own from congrArg (fun x : KL.Part => mask :: x.own.map Prod.fst) (part j).1, (part _).1, (part _).2.2.1, (part _).2.2.2.1, (part _).2.2.2.2, ← (same _).data.1, q, ← (same _).data.2.2] at this
    exact this a b c d f g (i j) (k j) (r.imp fun _ q => ⟨q.1, all.1 q.2 j⟩) (r'.imp fun _ q => ⟨q.1, all.1 q.2 j⟩)
  · obtain ⟨g, u, v⟩ := k ⟨w₀.1, (congrArg (clip · _) (e j₀).2.2.1.2).trans w₀.2.1, (both · |>.1)⟩ ⟨s₀.1, (congrArg (clip · _) (e j₀).2.2.2.2).trans s₀.2.1, (both · |>.2)⟩ ((congrFun₃ (e j₀).2.2.1.1 ..).mpr a₀) ((congrFun₃ (e j₀).2.2.2.1 ..).mpr b₀)
      slot ((part j).2.2.1 ▸ lt) x y ((e j).2.1.1 _ _ _ _ _ z).1
    rw [Gives, ← (one _ _ _ a b g).1, ← (one _ _ _ a b g).2, (one _ _ _ a₀ b₀ g).1, (one _ _ _ a₀ b₀ g).2, ← (e j).2.1.2]
    exact ⟨u ⟨j, .inr ⟨⟨w, s, a, b⟩, g⟩⟩ ((e j).2.1.1 _ _ _ _ _ z).2, fun t q => v t q ⟨j, .inr ⟨⟨w, s, a, b⟩, g⟩⟩ ((e j).2.1.1 _ _ _ _ _ z).2⟩
end Guarded
end KL
