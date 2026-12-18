-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Labels
/- The tests that read a key's text, from closed tests on papers without programs. -/
namespace Texts
open KL KL.Dsl KL.Klv KL.Says
open KL.Bridge hiding tag indexed
def isClass (L : Setup) : Bool := L.lineup matches .menu ..
def spelling (T : Papers) := T.unfed.guard.part.data.filterMap fun q => match T.guard.data.lookup q.1 with | some (.digit a low 8) => if q.2 = [a.size / 4 - 1, 255] then some (low, q.1, a) else none | _ => none
/-- All that these tests read of the papers, beside labels. No public expression has a file. -/
structure Like (T Z : Papers) : Prop where
  same : T.terms = Z.terms ∧ T.slots = Z.slots ∧ T.spans = Z.spans ∧ T.lists.isEmpty = Z.lists.isEmpty ∧ T.scores = Z.scores ∧ T.hottest = Z.hottest
  unspelt : spelling T = [] ∧ spelling Z = []
def small (terms : Ends.Terms) (slots spans : ℕ) (shared : Bool) (scores hottest : ℕ) : Papers := let h := Main.bare ⟨0, 0, 0, 0, 0⟩ 0 0 [] none []
  ⟨h, h, slots, 42, 256, 0, [], h.part, [], ([], none), [], [], [], [], terms, spans, if shared then [(0, false, #[])] else [], #[], {}, [], [], scores, hottest⟩
variable (x : Inputs) (Z : Papers) (L : Setup) (A M G text : String)
/-- Of spec and parameters. -/
def ofKey : Bool := joins x A text ∧ x.judged ∧ x.keyed ∧ x.ordered ∧ x.filed ∧ x.tokens = "" ∧ x.given.isSome ∧ x.spec.outerFaults = [] ∧ (atKey x.parameters x.key).fields.lookup "commitment" = some (x.parameters.field "commitment") ∧
  x.own.guardText.toOption = some G ∧ (readBlocks G).toOption = some x.own.blocks
structure OfSpec : Prop where
  whole : x.spec.text.toOption = some A
  model : x.spec.modelAlone.text.toOption = some M ∧ meant (tag ++ M) = some (blank (tag ++ M))
  turns : (x.own.filled x.contents).turnsFound
  plain : x.spec.readsPlainly x.contents
  paired : x.spec.paired.toOption.isSome
/-- Of the papers, with the resolved spec R. -/
def ofPapers (R : Spec) : Bool := (x.batched Z L text ∧ x.manner Z L ∧ x.scores Z ∧ x.reveals Z L text ∧ (Further.ofText Z L text "").expressions = []) ∧
  (R.decoding = x.own.decoding ∧ { R.guards with tokenizer := x.guards.tokenizer } = x.guards ∧ R.vocab = x.spec.vocab) ∧ Eval.seated Z L text "" R ∧ Eval.apart R (Further.ofText Z L text "").steps.shown
def legible (S : StatementLanguage.Statement) : Bool := Legible S ∧ Legible (guardPart S)
section
open KL.Ends StatementLanguage
variable (X : Further)
/-- Further.states, behind labels and suits. -/
def states : Bool := let S := X.statement Z L text; (((pair Z L).length = L.laid.length ∧ L.laid.length ≤ 3) ∧ ((Z.terms.prompted.isSome → promptRows Z.terms.rows ≤ Says.rows Z L) ∧ Z.terms.test.told = 0) ∧ Z.terms.rows ≤ Says.rows Z L ∧ (X.expressions ≠ [] → L.laid.length = 1)) ∧
  ((∀ p ∈ X.shown.map (Policy.named X.flags) ++ X.policy.toList, p.names ⊆ X.all.map (·.1)) ∧ X.outer ∧ X.low ∧ X.top + 1 = Z.terms.bits + Z.terms.prompted.isSome.toNat ∧ X.classes = Z.terms.prompted.isSome) ∧ ∀ P ∈ pair Z L, let E := P.ends; X.pattern E = S.safeguards ∧ (∀ j < E.many, (X.rows E j).Nodup ∧ X.rows E j ⊆ List.range E.body.probes) ∧ (∀ x ∈ X.first, x + E.question ≤ E.vocabulary) ∧ (E.start = Z.terms.start ∧ E.vocabulary = Z.terms.vocabulary ∧ (E.question = Z.terms.question ∧ E.prompted = Z.terms.prompted ∧ E.flags = Z.terms.bits) ∧ ∃ P' ∈ pairAt Z L oneSlot, P'.ends.lines = E.lines) ∧ X.spelt E ∧ E.expects < E.vocabulary
def further : Bool := let X := Further.ofText Z L text ""; let S := X.said Z L text
  ¬((∀ P ∈ pair Z L, stock P.ends) ∧ (Legible (stated Z L text) ∨ Legible (Menu.stated Z L text))) ∧ (X.echoed Z L text "" ∧ S.WellFormed ∧ legible S) ∧ (¬isClass L ∧ X.expressions = []) ∧ states Z L text X
end
def stocked : Bool := legible (bif isClass L then Menu.stated Z L text else stated Z L text) ∧ ∀ P ∈ pair Z L, stock P.ends ∧ P.ends.differs = 0
/-- Sizes, and what the walk asks of a key. -/
def sizes (R : Spec) : Bool := let rows := Says.rows Z L
  ((∀ P ∈ pair Z L, (P.ends.added = x.guards.asked + x.guards.ahead ∧ x.rows ≤ Says.room P.ends) ∧ P.ends.vocabulary = x.spec.vocab ∧ P.ends.start = x.spec.start) ∧ (isClass L → x.rows ≤ rows) ∧ x.rows ≤ R.context) ∧
  (Z.terms.upTo rows ≤ R.context ∧ (R.folded → Z.terms.start.isSome) ∧ (isClass L → R.serves rows)) ∧ Z.scores ≠ 0 ∧ Z.terms.added + 2 ≤ Z.terms.upTo (min rows 1024) ∧ (pair Z L).length = 1
def fine (more : Bool) (R : Spec) : Bool := ofPapers x Z L text R ∧ sizes x Z L R ∧ bif more then further Z L text else stocked Z L text
/-! A model of public numbers with one RoPE. -/
def odd (y : Value) : Bool := y.isNode "RoPE" || y.isNode "bit_curve" || y.isNode "Attention" && (y.field "q_spectral_bound").isWord "none"
def even (rope v : Value) : Bool := v.parts.all fun y => odd y → y = rope
def roped (rope : Value) (base : ℕ) (R : Spec) : Bool := (rope.isNode "RoPE" ∧ ¬rope.isNode "bit_curve" ∧ ¬rope.isNode "Attention" ∧ ¬rope.byTheta ∧ rope.leveled = rope ∧ rope.parts.tail.all (!·.isNode "RoPE") ∧ rope.field "theta" = .atom (.real (.of false base))) ∧
  ∀ m ∈ R.families, rope ∈ m.layers.parts ∧ m.depth ≤ 254 ∧ 1024 ≤ m.context
theorem even_model {rope front ls} (a : even rope (.node "model" front)) (b : ∀ l ∈ ls, even rope l) : even rope (.node "model" (front ++ [("layers", .list ls)])) := by
  simp only [even, List.all_eq_true, Value.parts, List.forall_mem_cons] at a b ⊢
  refine ⟨by simp [odd, Value.isNode], ?_⟩; replace a := a.2
  induction front with
  | cons y f ih => rw [List.cons_append]; rw [Value.partsOfFields, List.forall_mem_append] at a ⊢; exact ⟨a.1, ih a.2⟩
  | nil =>
    simp only [List.nil_append, Value.partsOfFields, Value.parts, List.append_nil, List.forall_mem_cons]; refine ⟨rfl, ?_⟩
    induction ls with
    | nil => nofun
    | cons l ls ih => exact List.forall_mem_append.2 ⟨b l (.head _), ih fun l m => b l (.tail _ m)⟩
theorem of_roped {rope base} {R : Spec} (a : roped rope base R) (b : ∀ m ∈ R.families, even rope m.value) : R.families.map (·.turned) = R.families ∧ R.turnsFound ∧ R.keyed = .ok () ∧
    ∀ m ∈ R.families, ∀ y ∈ m.value.parts, y.isNode "RoPE" → y.field "theta" = .atom (.real (.of false base)) := by
  obtain ⟨⟨r, n1, n2, t, l, u, θ⟩, a⟩ := of_decide_eq_true a
  have k m (h : m ∈ R.families) y (p : y ∈ m.value.parts) (o : odd y) : y = rope := of_decide_eq_true (List.all_eq_true.1 (b m h) y p) o
  have sub (m : Model) y (p : y ∈ m.layers.parts) (o : odd y) : y ∈ m.value.parts := by
    unfold Model.layers Model.field Model.value Value.field at p; dsimp only at p; cases e : m.fields.lookup "layers" <;> rw [e] at p
    · cases List.mem_singleton.1 p; cases o
    · exact .tail _ (Value.parts_field (x := (_, _)) (by obtain ⟨_, _, u, -⟩ := List.lookup_eq_some_iff.1 e; rw [u]; exact List.mem_append_right _ (.head _)) p)
  have one m (h : m ∈ R.families) y (p : y ∈ (m.layers.parts.filter (·.isNode "RoPE")).eraseDups) : y = rope :=
    have p := List.mem_filter.1 (List.mem_eraseDups.1 p); have o : odd y := by simp [odd, p.2]
    k m h y (sub m y p.1 o) o
  have each {f : Model → Except String Unit} : ∀ {l : List Model}, (∀ m ∈ l, f m = .ok ()) → l.forM f = .ok () := fun {l} h => by
    induction l; rfl; rename_i ih; show f _ >>= _ = _; rw [h _ (.head _)]; exact ih fun m k => h m (.tail _ k)
  refine ⟨(List.map_congr_left fun m h => if_pos (List.all_eq_true.2 (List.forall_mem_map.2 fun y p => ?_))).trans (List.map_id' _), List.all_eq_true.2 fun m h => Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun y p => decide_eq_true fun o => ?_, List.all_eq_true.2 fun y p => ?_⟩, ?_,
    fun m h y p o => k m h y p (by simp [odd, o]) ▸ θ⟩
  · simp [one m h y p, t, l]
  · rw [k m h y p (by simp [odd, o])]; exact List.mem_eraseDups.2 (List.mem_filter.2 ⟨(a m h).1, r⟩)
  · rw [one m h y p, u]; simp [t]
  unfold Spec.keyed; split; rfl
  refine each fun m h => ?_
  have x : ((m.valuesOf "Attention" []).all fun x => !(x.field "q_spectral_bound").isWord "none") = true := List.all_eq_true.2 fun y p => by
    obtain ⟨z, q, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 p); replace p := List.mem_filter.1 q
    by_contra c; have o : odd z := by simp_all [odd]
    exact n2 (k m h z (sub m z p.1 o) o ▸ p.2)
  have y : m.value.parts.any (·.isNode "bit_curve") = false := List.any_eq_false.2 fun z p o => n1 (k m h z p (by simp [odd, o]) ▸ o)
  simp only [Walk.need, x, y, (a m h).2, Bool.not_false, and_self, decide_true, if_true]; rfl
/-- Without variants. -/
def plainly (spec R : Spec) : Bool := let own := spec.inner
  ((∀ t ∈ R.blocks, ∀ y ∈ t.items, y.2 matches .node ..) ∧ (R.vocab = own.vocab ∧ own.vocab ≤ 2 ^ 32 ∧ R.start = own.start ∧ R.decoding = own.decoding) ∧
    own.guards.asked + own.guards.ahead ≤ ((R.blocksIn 0).map (·.addedTokens)).sum + 1 ∧ ∃ c < 42, own.decoding.lists c) ∧ ∀ x ∈ spec.families, x.variants = []
theorem plain {spec : Spec} {c} (h : plainly spec (spec.inner.resolved c)) : spec.readsPlainly c := decide_eq_true ((of_decide_eq_true h).imp_right .inl)
variable {x Z L A M G text} {T : Papers}
theorem Like.all (h : Like T Z) (L) : (stated T L = stated Z L ∧ Menu.stated T L = Menu.stated Z L ∧ (∀ t, Menu.stated T L t = Menu.stated Z L t) ∧ learnt T L = learnt Z L) ∧ pair T L = pair Z L ∧ pairAt T L = pairAt Z L ∧ Says.rows T L = Says.rows Z L := by
  obtain ⟨⟨a, b, c, d, -⟩, -⟩ := h; replace d : T.lists = [] ↔ Z.lists = [] := by rw [← List.isEmpty_iff, d, List.isEmpty_iff]
  have r : Bridge.reach T L = Bridge.reach Z L := by simp only [Bridge.reach, a, c]
  have p : pair T L = pair Z L := by simp only [pair, pairAt, unshared, r, a, b]
  have l : learnt T L = learnt Z L := by simp only [learnt, c, d]
  have w : Says.rows T L = Says.rows Z L := by simp only [Says.rows, a]
  have s : stated T L = stated Z L := funext fun t => by simp only [stated, programs, unshared, a, b, c, d, r, p, l, w]
  have m t : Menu.stated T L t = Menu.stated Z L t := by simp only [Menu.stated, s, l]
  exact ⟨⟨s, m _, m, l⟩, p, funext fun _ => by rw [pairAt, pairAt, a], w⟩
theorem Like.ofText (h : Like T Z) (L text tokens) : Further.ofText T L text tokens = Further.ofText Z L text tokens := by
  have p := (h.all L).2.1; obtain ⟨⟨a, -⟩, u, v⟩ := h; unfold spelling at u v
  simp only [Further.ofText, Further.ofWith, a, p]; erw [u, v]
/-- The line-up alone. -/
def unlaid (U : Ends.Lineup) : Setup := ⟨⟨[], [[]]⟩, U⟩
theorem unspelt {X : Further} (h : X.expressions = []) (E) : X.spelt E := by rw [Further.spelt, h]; rfl
section
variable (one : L.laid.length = 1)
include one
theorem laid {P : Setup → Prop} (h : ∀ w E U, P ⟨⟨w, [E]⟩, U⟩) : P L := by obtain ⟨⟨_, _ | ⟨_, _ | _⟩⟩, _⟩ := L <;> first | exact h .. | cases one
theorem ofPapers_laid {R} : ofPapers x Z (unlaid L.lineup) text R → ofPapers x Z L text R := laid (P := fun L => ofPapers x Z (unlaid L.lineup) text R → ofPapers x Z L text R) one fun _ _ _ p =>
  have ⟨a, f, u, v⟩ := of_decide_eq_true p; have ⟨b, c, d⟩ := of_decide_eq_true u
  decide_eq_true ⟨a, f, decide_eq_true ⟨b, fun P m => ⟨(c P m).1, unspelt a.2.2.2.2 _, (c P m).2.2⟩, d⟩, v⟩
theorem stated_laid : stated Z L = stated Z (unlaid L.lineup) ∧ Menu.stated Z L text = Menu.stated Z (unlaid L.lineup) text ∧ pair Z L = pair Z (unlaid L.lineup) :=
  laid (P := fun L => stated Z L = stated Z (unlaid L.lineup) ∧ Menu.stated Z L text = Menu.stated Z (unlaid L.lineup) text ∧ pair Z L = pair Z (unlaid L.lineup)) one fun _ _ _ => ⟨rfl, rfl, rfl⟩
theorem further_laid : further Z (unlaid L.lineup) text → further Z L text := laid (P := fun L => further Z (unlaid L.lineup) text → further Z L text) one fun _ _ _ p =>
  have ⟨a, b, c, d⟩ := of_decide_eq_true p; have ⟨e, f, g⟩ := of_decide_eq_true d
  decide_eq_true ⟨a, b, c, decide_eq_true ⟨e, f, fun P m => have ⟨u, v, y, z, _, t⟩ := g P m; ⟨u, v, y, z, unspelt c.2 _, t⟩⟩⟩
end
variable (one : L.laid.length = 1) (s : OfSpec x A M) (k : ofKey x A G text) (like : Like T Z) (n : Labelled T L text)
include s k in
theorem keyed : x.whole text := whole s.whole (of_decide_eq_true k).1
include one s k like n
/-- **The tie**, but for sizes, walk and layout. -/
theorem ties (p : ofPapers x Z (unlaid L.lineup) text x.read) (sized : x.sized T L) (walked : x.walked T L text) (readable : Blocks.readFaults T L = []) (rows : Blocks.rowFaults T L = []) (holds : Cards.holdsAll T L) : x.Ties T L text := by
  obtain ⟨-, judged, keyed', ordered, filed, tokens, given, outer, made, g⟩ := of_decide_eq_true k
  obtain ⟨⟨a, b, c, d, e⟩, f, u, v⟩ := of_decide_eq_true (ofPapers_laid one p)
  obtain ⟨⟨e1, -, e2, e3⟩, e4, e5, e6⟩ := like.all L; obtain ⟨e7, -, -, -, e8, e9⟩ := like.same; have e0 := like.ofText L text
  have no {P} (h : x.given.isNone) : P := by simp [Option.isNone_iff_eq_none.1 h] at given
  exact ⟨keyed s k, n.framed (keyed s k) s.model.1 g, filed, ⟨no, outer, no, s.turns, s.paired⟩, keyed', by simpa only [Inputs.batched, Inputs.shown, e1, e3, e6, e7] using a, sized, walked, by simpa only [Inputs.manner, e7] using b,
    by simpa only [Inputs.scores, e8, e9] using c, by simpa only [Inputs.reveals, e0, e1, e2, e4] using d, ordered, fun y => (y (by rw [tokens, e0, e])).elim,
    ⟨f, by simpa only [tokens, Eval.seated, e0, e1, e2, e4, e5, e7] using u⟩, readable, by rw [Eval.roomFaults, e0, v, rows]; rfl, n.headed (keyed s k) s.model.1 made, holds, judged, s.plain⟩
omit one like in
theorem named {S} (e : text = printed S) (l : legible S) : text = printed S ∧ Keyed T S ∧ Names T.model.frame (modelPart S) ∧ tied T L := by
  replace l := of_decide_eq_true l; have m := Labelled.model_eq (keyed s k) s.model.1; subst e
  exact ⟨rfl, ⟨l.1, n.states, l.2, n.lasts.2⟩, ⟨by rw [modelPart, m]; exact s.model.2, n.lasts.1⟩, n.tied⟩
/-- **The stock safeguard.** -/
theorem stated_stock (index : T.index ≠ {}) (p : stocked Z (unlaid L.lineup) text) (suits : bif isClass L then Menu.suits T L else Says.suits T L text) : Entry.stated (some text) T L := by
  obtain ⟨⟨e1, -, e2, -⟩, e4, -⟩ := like.all L; have ⟨a, c, b⟩ := @stated_laid Z L text one; replace p := of_decide_eq_true p
  rw [← a, ← b, ← c, ← e1, ← e2, ← e4, show isClass (unlaid L.lineup) = isClass L from rfl] at p
  refine decide_eq_true ⟨⟨index, fun P m => (p.2 P m).1⟩, ?_⟩; cases y : isClass L <;> rw [y] at p suits
  · exact .inl (decide_eq_true ⟨named s k n rfl p.1, suits, fun P m => (p.2 P m).2⟩)
  · exact .inr (Bool.and_eq_true_iff.2 ⟨decide_eq_true (named s k n rfl p.1), suits⟩)
/-- **Further settings.** -/
theorem further_eq (index : T.index ≠ {}) (p : further Z (unlaid L.lineup) text) (suits : Says.suits T L text) :
    let X := Further.ofText Z L text ""; ¬Entry.stated (some text) T L ∧ X.takes T L text ∧ Entry.further (some text) x.tokens T L = some (X, text) := by
  obtain ⟨⟨e1, -, e2, e3⟩, e4, e5, e6⟩ := like.all L; have e7 := like.same.1; have e0 := like.ofText L
  obtain ⟨a, ⟨b, c, d⟩, ⟨no, -⟩, e⟩ := of_decide_eq_true (further_laid one p); intro X
  have st t : X.statement T L t = X.statement Z L t := by simp only [Further.statement, e1, e3, e4]
  have sd : X.said T L text = X.said Z L text := by simp only [Further.said, Further.classed, st, e2]
  have nm := named s k n (S := X.said T L text) (by unfold Further.said; split <;> rfl) (sd ▸ d)
  have t : X.takes T L text := by
    rw [show X.said T L text = _ from if_neg no] at nm; refine (if_neg no).trans ?_
    exact decide_eq_true ⟨nm, ⟨suits, rfl⟩, by simpa only [st, e4, e5, e6, e7] using of_decide_eq_true e⟩
  refine ⟨fun y => a ?_, t, ?_⟩
  · rw [← e1, ← e2, ← e4]; replace y := of_decide_eq_true y
    exact ⟨y.1.2, y.2.imp (fun y => (of_decide_eq_true y).1.2.1.1) fun y => (of_decide_eq_true (Bool.and_eq_true_iff.1 y).1).2.1.1⟩
  rw [(of_decide_eq_true k).2.2.2.2.2.1, Entry.further, Option.bind_some, e0]
  exact if_pos ⟨⟨⟨index, by unfold Further.echoed Further.counted at b ⊢; rw [sd, e0, e7]; exact b⟩, by rw [sd]; exact c⟩, t⟩
omit one s k like n
/-- **All that is closed.** -/
structure Room (x : Inputs) (Z : Papers) (U : Ends.Lineup) (text : String) (more : Bool) : Prop where
  theta : U matches .ten _ | .every .. → ∀ family ∈ x.read.families, ∀ y ∈ family.value.parts, y.isNode "RoPE" → y.field "theta" = .atom (.real (.of false (baseOf text)))
  texts : ∃ A M G, OfSpec x A M ∧ ofKey x A G text
  fine : fine x Z (unlaid U) text more x.read
  walk : x.read.walk = .ok U.bare ∧ x.read.offered = .ok () ∧ x.read.keyed = .ok ()
  suits : bif isClass (unlaid U) then Menu.suits Z (unlaid U) else Says.suits Z (unlaid U) text
/-- **A key's tie to its spec**, but for the layout's tests. -/
theorem Room.tied {more} (r : Room x Z L.lineup text more) (one : L.laid.length = 1) (like : Like T Z) (n : Labelled T L text) (index : T.index ≠ {})
    (readable : Blocks.readFaults T L = []) (rows : Blocks.rowFaults T L = []) (holds : Cards.holdsAll T L) : let F := if more then some (Further.ofText T L text "", text) else none
    (x.Ties T L text ∧ T.scores ≠ 0) ∧ (if Entry.stated text T L then F = none else F ≠ none ∧ F = Entry.further text x.tokens T L) ∧ (∀ q ∈ F, q.1.fixes.idle ∧ q.1.takes T L text) ∧
    T.terms.added + 2 ≤ T.terms.upTo (min (Says.rows T L) 1024) ∧ (pair T L).length = 1 := by
  obtain ⟨A, M, G, s, k⟩ := r.texts; obtain ⟨p, z, f⟩ := of_decide_eq_true r.fine; replace z := of_decide_eq_true z; have u := r.suits
  obtain ⟨⟨e1, -⟩, e4, -, e6⟩ := like.all L; obtain ⟨e7, e2, e3, -, e8, -⟩ := like.same; have ⟨a, _, b⟩ := @stated_laid Z L text one
  have c : unshared T L = unshared Z (unlaid L.lineup) := by simp only [unshared, Bridge.reach, e7, e2, e3]; rfl
  rw [← b, ← e4, show Says.rows Z (unlaid L.lineup) = Says.rows Z L from rfl, ← e6, ← e7, ← e8] at z
  replace u : bif isClass L then Menu.suits T L else Says.suits T L text := by
    have f D P : @Says.Menu.fits T L D P = @Says.Menu.fits Z (unlaid L.lineup) D P := by unfold Says.Menu.fits Says.Menu.whole; rw [c, e6, e7]; rfl
    unfold Says.suits Says.Menu.suits; rw [c, e1, e4, e6, e7, a, b, one]; simp only [f]; exact u
  have w : x.walked T L text := ⟨by
    have m : L.lineup.bare matches .menu .. → isClass L := by unfold isClass; cases L.lineup <;> first | exact fun _ => rfl | nofun
    have i : (Further.ofText T L text "").fixes.idle := rfl
    simp only [Spec.derives, r.walk, i, bind, Except.bind, Walk.need, z.2.1.1, decide_eq_true z.2.1.2.1, and_self, decide_true, if_true]
    rw [if_pos]; exacts [rfl, decide_eq_true fun y => z.2.1.2.2 (m y)], r.theta⟩
  refine ⟨⟨ties one s k like n p z.1 w readable rows holds, z.2.2.1⟩, and_assoc.1 ⟨?_, z.2.2.2⟩⟩
  cases more
  · exact ⟨if_pos (stated_stock one s k like n index f u) ▸ rfl, nofun⟩
  have y : ¬isClass L := (of_decide_eq_true f).2.2.1.1
  rw [Bool.eq_false_iff.2 y] at u; have ⟨a, b, c⟩ := further_eq one s k like n index f u; rw [← like.ofText] at b c
  exact ⟨if_neg a ▸ ⟨nofun, c.symm⟩, fun _ m => by cases m; exact ⟨rfl, b⟩⟩
theorem covered {l : List Value} {n} {f : ℕ → Value} (h : (∀ k ∈ l, ∃ i < n, f i = k) ∧ ∀ i < n, f i ∈ l) {k} : k ∈ l ↔ ∃ i : Fin n, f i = k :=
  ⟨fun m => let ⟨i, a, b⟩ := h.1 k m; ⟨⟨i, a⟩, b⟩, fun ⟨i, e⟩ => e ▸ h.2 i i.2⟩
/-- Keys on one layout have the same further settings. -/
theorem settings {T' Z' L' text'} (one : L.laid.length = 1) (same : L'.toLayout = L.toLayout) (a : Like T Z) (b : Like T' Z')
    (e : Further.ofText Z (unlaid L.lineup) text "" = .ofText Z' (unlaid L'.lineup) text' "") : Further.ofText T L text "" = .ofText T' L' text' "" := by
  rw [a.ofText, b.ofText]; obtain ⟨_, _⟩ := L'; cases same; obtain ⟨⟨w, _ | ⟨E, _ | _⟩⟩, _⟩ := L <;> try cases one
  let l := Layout.only ⟨w, [E]⟩ .guard
  exact congrArg (fun X : Further => let s := X.steps; { X with steps := ⟨s.1, s.2, (rawSizes l).2 / 128, s.4, s.5, s.6, s.7, (rawSizes l).2 / rawLength l⟩ }) e
end Texts
