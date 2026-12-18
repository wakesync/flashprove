-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSpecRuns.lean: all weights of tied files run as the spec says. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslHolds
import KL.DslMachine
import KL.MemberKit
import KL.FinalEntry
import KL.FinalMore
import KL.FinalExit
import Language.DecodeFacts
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve VerifiableInference
open StatementLanguage (Architecture SafeguardNumbers Policy Statement Rule Term)
open Dsl (Inputs Machine)

/-- **The weights are a member of the spec**, the valid outputs are within their score on its logits and, at listed scores, all those, and a verdict on a request that fits the key holds the revealed bits. -/
def Setup.RunsAs (setup : Setup) (weights : setup.Weights) (inputs : Inputs) : Prop := inputs.read.Commits weights.tensors ∧
  (∀ prompt output, let scored := inputs.read.Scores weights.tensors (request prompt output); (setup.ValidOutput weights prompt output → setup.WellFormed prompt output ∧ scored) ∧
    (inputs.Lists (request prompt output) → setup.WellFormed prompt output → scored → setup.ValidOutput weights prompt output)) ∧
  ∀ (safeguard : setup.Safeguard) prompt output verdict, setup.WellFormed prompt output →
    (setup.IsVerdict weights safeguard prompt output verdict ↔ inputs.read.Yields weights.tensors (safeguard.tensors weights) prompt output verdict)

/-! ## Steps -/
/-- **The verdict** holds the revealed bits, the first lowest. -/
def Reveals (guards : Dsl.Safeguards) (bits : List (String × Bool)) (verdict : ℕ) : Prop :=
  verdict = Says.number (guards.revealed.map (Policy.at · bits))
/-- Public expressions read the bytes of the file that the tokenizer names, and skip the start token. -/
def Spells (inputs : Inputs) (detectors : StatementLanguage.Safeguards) (secret : SafeguardNumbers (ℕ → ℤ) ℚ) : Prop :=
  detectors.tokenBytes.isSome → secret.bytes = ((Says.bytesOf inputs.tokens inputs.rule.vocabulary).getD · none) ∧ secret.skipsStartToken = inputs.rule.startToken.isSome
attribute [-instance] KL.Menu.Depth.plain in
/-- **What is read from the tensors**, as in cards 13 and 14: program and numbers from the weights', and the detectors' numbers from the safeguard's. In a class the rows of the taps past the model's depth add up. -/
def Setup.Reads (setup : Setup) (text : String) (weights : setup.Weights) (program : Architecture) (machine : Machine) (detectors : StatementLanguage.Safeguards)
    (secret : Spec.Tensors → SafeguardNumbers (ℕ → ℤ) ℚ) : Prop := let T := setup.schedules; let L := setup.layout; let branch := L.branch weights.1
  ∃ (ends : Model) (rows : Spec.Tensors → Spec.Tensors),
    ((∃ (P : Menu.Depth) (D : _), L.lineup = .menu P D ∧ let held := Says.Menu.held D (Says.Menu.whole T L D) weights.tensors; let depth := held.1.layers.length
        program = held.1 ∧ machine = .ofClass held.2 ∧ ends = Says.Menu.short (Says.Menu.whole T L D) depth ∧ rows = Says.Menu.joined depth) ∨
      ∃ function ∈ weights.function, ∃ read ∈ (Says.programs T L text)[branch]?, let held := read weights.tensors; (ends = function.ends ∧ rows = id) ∧ match setup.further with
        | none => program = held.1 ∧ machine = .stock held.2
        | some (X, _) => (X.fixesAt branch).plain program = held.1 ∧ machine = .worded (X.fixesAt branch) held.2) ∧
    match setup.further with
    | none => detectors = Says.guards ends ∧ secret = (Says.guardNumbers ends <| rows ·)
    | some (X, _) => ∃ tokens, let Y := { X with tokens }; detectors = Y.guards ends ∧ secret = (Y.numbers ends <| rows ·)
/-- The program in the weights gives scores and bits. -/
def Setup.Gives (setup : Setup) (text : String) (weights : setup.Weights) (inputs : Inputs) : Prop :=
  ∃ program machine detectors secret, setup.Reads text weights program machine detectors secret ∧ machine.Lawful program inputs.rows ∧
    ((∃ values, inputs.guards.inner.printed.admits values detectors.toTerm) ∧ Rule.AllHold (detectors.rules program)) ∧
    (∀ prompt output, setup.ValidOutput weights prompt output ↔ setup.WellFormed prompt output ∧ Says.Scored inputs.rule (machine.meaning program) (request prompt output)) ∧
    ∀ safeguard : setup.Safeguard, let secret := secret (safeguard.tensors weights); Spells inputs detectors secret ∧ ∀ prompt output verdict, let asked := request prompt output
      setup.IsVerdict weights safeguard prompt output verdict → 0 < asked.length → asked.length ≤ inputs.rule.maximumLength →
      ∃ bits ∈ detectors.bits (machine.meaning program) secret (asked.text.take asked.promptLength) (asked.text.drop asked.promptLength) asked.piece, Reveals inputs.guards.inner bits verdict

namespace Proof
variable {x : Inputs} {S : Statement}
theorem lookup_all (l : List (String × Bool)) (apart : (l.map (·.1)).Nodup) : ((l.map (·.1)).map Policy.bit).map (Policy.at · l) = l.map (·.2) := by
  rw [List.map_map, List.map_map]; refine List.map_congr_left fun q m => ?_
  simp only [Function.comp, Policy.at, Policy.holds]
  induction l with
  | nil => cases m
  | cons y l ih =>
    obtain ⟨a, b⟩ := y; obtain ⟨new, apart⟩ := List.nodup_cons.1 apart; rw [List.lookup_cons]
    rcases List.mem_cons.1 m with rfl | m; · simp
    rw [show (q.1 == a) = false from beq_false_of_ne fun e => new (List.mem_map.2 ⟨q, m, e⟩)]; exact ih apart m
theorem learns_of_told {E m N r verdict} (all : .bits ∈ S.bitsShown) (none : S.policy = none ∧ S.flags = []) (apart : (Says.guards E).names.Nodup) (h : Says.Told (Says.guards E) m N r verdict) :
    Says.Further.Learns S (Says.guards E) m N r verdict := by
  obtain ⟨bits, b, rfl⟩ := h
  have names : bits.map (·.1) = (Says.guards E).names := by
    unfold StatementLanguage.Safeguards.bits at b; dsimp only at b; split at b; · cases b
    cases b; rw [List.map_map]; exact (List.map_map (f := Prod.fst) (g := Prod.fst)).symm.trans (congrArg _ (List.zipIdx_map_fst ..))
  have some : (Says.guards E).names ≠ [] := by simp [Says.guards, StatementLanguage.Safeguards.names, Model.flags]
  refine ⟨bits, b, _, _, .inr ⟨all, List.dropLast_append_getLast some⟩, ?_⟩
  rw [none.1, none.2, Policy.named_nil, Option.toList_none, List.append_nil, ← List.map_singleton, ← List.map_append, List.dropLast_append_getLast, ← names, lookup_all _ (names ▸ apart)]
  simp [Says.number, List.foldr_map]
theorem names_of_admits {G : StatementLanguage.Safeguards} {guards : Dsl.Safeguards} {v} (h : guards.printed.admits v G.toTerm) : G.names = guards.bits.map (·.1) := by
  replace h : Term.admits v (ite ..) _ := h
  rw [apply_ite (Term.admits v · _)] at h; replace h := (ite_eq_iff.1 h).resolve_right (by simp [Dsl.refused, StatementLanguage.Safeguards.toTerm, StatementLanguage.safeguardsNode]) |>.2
  simp only [StatementLanguage.Safeguards.toTerm, StatementLanguage.safeguardsNode, Term.admits_node, Term.admitsFields_cons, Bool.and_eq_true, Term.admits_list_listOf] at h
  have k := h.2.2.1.2; unfold StatementLanguage.Safeguards.names; clear * - k; generalize G.detectors = l, guards.bits = bits at *
  induction bits generalizing l with
  | nil => cases l; exacts [rfl, by simp at k]
  | cons y bits ih => cases l; · simp at k
                      simp only [List.map_cons, Term.admitsList_cons, Bool.and_eq_true] at k ⊢; rw [ih _ k.2]; simp at k; rw [k.1.1]
/-- The statement has the spec's words on bits. -/
def Said (x : Inputs) (S : Statement) : Prop := S.safeguards = x.guards.inner.printed ∧ (S.policy = none ∧ S.flags = x.guards.inner.formulas) ∧ ∃ parameters, S.bitsShown = x.guards.inner.learned ++ Dsl.shown parameters
theorem key {T L text} (tie : x.Ties T L text) : ∃ parameters key, Dsl.readKey text = .ok (x.spec, parameters, key) := ⟨_, _, Dsl.readKey_keyText (Dsl.ok_of tie.whole.1)⟩
theorem same {T L text} (tie : x.Ties T L text) (e : text = Says.printed S) (n : Says.Keyed T S) : Said x S := by
  obtain ⟨p, _, r⟩ := key tie; have k := n.1; rw [Says.Legible, ← e, Dsl.meant_key r] at k; replace k := (Option.some.inj k).symm
  exact ⟨congrArg (·.safeguards) k, ⟨congrArg (·.policy) k, congrArg (·.flags) k⟩, p, congrArg (·.bitsShown) k⟩
theorem reveals {G m N r verdict v} (order : x.ordered) (said : Said x S) (h : x.guards.inner.printed.admits v G.toTerm) (k : Says.Further.Learns S G m N r verdict) :
    ∃ bits ∈ G.bits m N (r.text.take r.promptLength) (r.text.drop r.promptLength) r.piece, Reveals x.guards.inner bits verdict := by
  obtain ⟨bits, b, names, last, listed, rfl⟩ := k; obtain ⟨-, policy, p, shown⟩ := said
  have other (y) (m : y ∈ Dsl.shown p) : y ≠ .bits ∧ ∀ l, y ≠ .bitsOf l := by
    unfold Dsl.shown at m; dsimp only at m; split at m; swap; · cases List.mem_singleton.1 m; simp
    obtain ⟨_, -, e⟩ := List.mem_filterMap.1 m; simp only [List.lookup_cons, List.lookup_nil] at e; repeat' split at e
    all_goals cases e <;> simp
  have told : x.guards.inner.reveal = names ++ [last] := by
    rw [shown, names_of_admits h] at listed; simp only [List.mem_append, Dsl.Safeguards.learned, List.mem_cons] at listed
    obtain ((y | y) | y) | ⟨(y | y) | y, z⟩ := listed
    exacts [by split at y; exacts [(nomatch y), (StatementLanguage.Learned.bitsOf.inj y).symm], by simp at y, absurd rfl ((other _ y).2 _),
      by split at y; exacts [Eq.trans ‹_› z.symm, nomatch y], by simp at y, absurd rfl (other _ y).1]
  refine ⟨bits, b, ?_⟩
  rw [Reveals, order, told, policy.1, policy.2]; simp only [Option.toList_none, List.append_nil, List.dropLast_concat, List.getLast?_concat, Option.toList_some, List.map_singleton]
theorem member {supports G} {a : Architecture} {H : Statement} (h : H.Admits supports ⟨a, G, none⟩) (guards : H.safeguards = x.guards.inner.printed) :
    Rule.AllHold a.rules ∧ ((∃ v, x.guards.inner.printed.admits v G.toTerm) ∧ Rule.AllHold (G.rules a)) ∧ supports a := by
  obtain ⟨⟨v, -, -, two⟩, well, -, sup⟩ := h; rw [guards] at two
  have w := (Rule.allHold_append ..).1 ((Rule.allHold_append ..).1 well).1
  exact ⟨w.1, ⟨⟨v, two⟩, w.2⟩, sup⟩
theorem classRows {T L} (k : Says.Menu.suits T L) : (Says.rule T.terms (Says.rows T L)).maximumLength + T.terms.added = T.terms.upTo (Says.rows T L) := by
  unfold Says.Menu.suits at k; split at k; exacts [(of_decide_eq_true k).1.2.2.2.1.1, nomatch k]
theorem furtherTakes (setup : Setup) {X text} (further : setup.further = some (X, text)) : X.takes setup.schedules setup.layout text := by
  obtain ⟨⟨_, _, _⟩, yes, _⟩ := setup; cases further
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).1).2
attribute [local irreducible] Says.Menu.held in
attribute [-instance] KL.Menu.Depth.plain in
theorem readsClass {setup : Setup} {text} [P : Menu.Depth] {D} (w : setup.Weights) (U : setup.layout.lineup = .menu P D) : let M := Says.Menu.whole setup.schedules setup.layout D; let x := Says.Menu.held D M w.tensors; let E := Says.Menu.short M x.1.layers.length
    (setup.further = none → setup.Reads text w x.1 (.ofClass x.2) (Says.guards E) (Says.guardNumbers E <| Says.Menu.joined x.1.layers.length ·)) ∧
    ∀ X a tokens, setup.further = some (X, a) → let Y : Says.Further := { X with tokens }; setup.Reads text w x.1 (.ofClass x.2) (Y.guards E) (Y.numbers E <| Says.Menu.joined x.1.layers.length ·) :=
  ⟨fun e => ⟨_, _, .inl ⟨P, D, U, rfl, rfl, rfl, rfl⟩, by rw [e]; exact ⟨rfl, rfl⟩⟩, fun _ _ _ e => ⟨_, _, .inl ⟨P, D, U, rfl, rfl, rfl, rfl⟩, by rw [e]; exact ⟨_, rfl, rfl⟩⟩⟩
open Classical in
/-- Card 14 with another file of tokens. -/
theorem further (setup : Setup) {X text tokens settings} (further : setup.further = some (X, text)) (same : settings = { X with tokens }) (k : settings.takes setup.schedules setup.layout text) :
    settings.Named setup.schedules setup.layout text ∧ ∀ weights : setup.Weights,
    let Gives (Scores : Request → Prop) program ends (joined : Spec.Tensors → Spec.Tensors) := ∀ prompt output, let asked := request prompt output
      (setup.ValidOutput weights prompt output ↔ setup.WellFormed prompt output ∧ Scores asked) ∧ ∀ safeguard verdict, setup.IsVerdict weights safeguard prompt output verdict →
        Says.Further.Learns (settings.said setup.schedules setup.layout text) (settings.guards ends) program (settings.numbers ends (joined (safeguard.tensors weights))) asked verdict
    if ∃ depth dial, setup.layout.lineup = .menu depth dial then settings.HoldsClass setup.schedules setup.layout text weights.1 Gives
    else settings.Holds setup.schedules setup.layout text weights.1 (Gives · · · id) := by
  have v := Proof.valid_iff setup; have r := Proof.right_iff setup; obtain ⟨⟨_, _, _⟩, _, _⟩ := setup; cases further
  unfold Says.Further.Named Says.Further.said; unfold Says.Further.takes at k; dsimp only at k ⊢
  have imp {T L w Q Q'} (h : settings.Holds T L text w Q) (k : ∀ d m E, Q d m E → Q' d m E) : settings.Holds T L text w Q' := let ⟨_, a, _, b, _, c, e, f, g, i, j⟩ := h; ⟨_, a, _, b, _, c, e, f, g, i, k _ _ _ j⟩
  have imp' {T L a w Q Q'} (h : settings.HoldsClass T L a w Q) (k : ∀ d m E j, Q d m E j → Q' d m E j) : settings.HoldsClass T L a w Q' := let ⟨_, _, a, _, b, e, f, g, i, j⟩ := h; ⟨_, _, a, _, b, e, f, g, i, k _ _ _ _ j⟩
  split_ifs at k ⊢ with a b b; rotate_left
  · exact absurd (by revert a; generalize Bridge.Setup.lineup _ = U; cases U <;> simp) b
  · obtain ⟨_, _, b⟩ := b; rw [b] at a; exact absurd rfl a
  subst same; rotate_left; subst same; all_goals refine ⟨(of_decide_eq_true k).1, fun w => ?_⟩
  · exact imp' (Says.Further.class_card k _ w.2.2) fun _ _ _ _ y p o => ⟨v w p o (y.1 p o), fun s n h => y.2 _ _ _ _ s.2.2 ((r w s p o n).2 h)⟩
  · exact imp (Says.Further.card k _ w.2.2) fun _ _ _ y p o => ⟨v w p o (y.1 p o), fun s n h => y.2 _ _ _ _ s.2.2 ((r w s p o n).2 h)⟩
end Proof

attribute [local irreducible] Says.Menu.held in
theorem Proof.gives [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Inputs} (tie : inputs.Ties setup.schedules setup.layout text) (w : setup.Weights) : setup.Gives text w inputs := by
  have one {P D} (U : setup.layout.lineup = .menu P D) : (@Says.Menu.whole setup.schedules setup.layout D P).player ∈ pair setup.schedules setup.layout := by
    rw [show pair setup.schedules setup.layout = [(@Says.Menu.whole setup.schedules setup.layout D P).player] by rw [pair, pairAt, Bridge.Setup.members, U]; rfl]; exact .head _
  have rule {d} (e : StatementLanguage.Decoding.scored (Says.rule setup.schedules.terms (Says.rows setup.schedules setup.layout)) = .scored d) : inputs.rule = d := tie.batched.1.1.symm.trans (StatementLanguage.Decoding.scored.inj e)
  have st := read.stated; split_ifs at st with stock
  · obtain k | k := (of_decide_eq_true stock).2
    · obtain ⟨⟨e, n, -⟩, all⟩ := overTheStatement setup st text k; have said := Proof.same tie e n
      obtain ⟨P, p, _, r, d, dec, -, admits, law, room, gives⟩ := all w
      cases rule dec; obtain ⟨⟨added, fits⟩, -⟩ := tie.sized.1 P (List.mem_of_getElem? p); rw [added] at law room
      obtain ⟨well, guards, sup⟩ := Proof.member admits said.1
      exact ⟨_, .stock _, _, _, ⟨_, _, .inr ⟨P, p, _, r, ⟨rfl, rfl⟩, by rw [st]; exact ⟨rfl, rfl⟩⟩, by rw [st]; exact ⟨rfl, rfl⟩⟩, ⟨⟨well, room, law.2⟩, sup, law.1⟩, guards, fun p o => (gives p o).1, fun g => ⟨nofun, fun p o v y a b =>
        Proof.reveals tie.ordered said guards.1.choose_spec (Proof.learns_of_told (.head _) ⟨rfl, rfl⟩ (of_decide_eq_true (guards.2 _ (.head _))) ((gives p o).2 g v y ⟨a, by unfold Inputs.rows Manner.added at *; omega⟩))⟩⟩
    · obtain ⟨⟨e, n, -⟩, all⟩ := overTheStatementOfAClass setup st text k; have said := Proof.same tie e n
      obtain ⟨P, D, U, d, dec, -, admits, law, room, gives⟩ := all w
      have rows := Proof.classRows (Bool.and_eq_true_iff.1 k).2; rw [tie.batched.1.1] at rows
      cases rule dec; obtain ⟨⟨added, -⟩, -⟩ := tie.sized.1 _ (one U); have fits := tie.sized.2.1 (by rw [U])
      replace added : setup.schedules.terms.added = _ := added; erw [added] at law room
      obtain ⟨well, guards, sup⟩ := Proof.member admits said.1
      exact ⟨_, _, _, _, (Proof.readsClass (P := P) w U).1 st, ⟨⟨well, room, law.2⟩, sup, law.1⟩, guards, fun p o => (gives p o).1, fun g => ⟨nofun, fun p o v y a b =>
        Proof.reveals tie.ordered said guards.1.choose_spec (Proof.learns_of_told (.head _) ⟨rfl, rfl⟩ (of_decide_eq_true (guards.2 _ (.head _))) ((gives p o).2 g v y ⟨a, by unfold Inputs.rows Manner.added at *; omega⟩))⟩⟩
  · obtain ⟨Y, X, file, f, same, takes, own⟩ : ∃ Y X file, setup.further = some (Y, text) ∧ X = { Y with tokens := file } ∧ X.takes setup.schedules setup.layout text ∧ (X.expressions ≠ [] → X.tokens = inputs.tokens) := by
      obtain ⟨⟨Y, a⟩, f⟩ := Option.ne_none_iff_exists'.1 st.1
      obtain ⟨u, v, -, k⟩ := Entry.further_some (st.2.symm.trans f); cases u; dsimp only at v k
      by_cases z : Y.expressions = []; · exact ⟨Y, Y, _, f, rfl, k, absurd z⟩
      subst v; exact ⟨_, _, inputs.tokens, f, rfl, tie.spelt z, fun _ => rfl⟩
    obtain ⟨⟨e, n, -⟩, all⟩ := Proof.further setup f same takes; have said := Proof.same tie e n
    have spells {E : Model} {g} (k : E.vocabulary = inputs.spec.vocab ∧ E.start = inputs.spec.start) : Spells inputs (X.guards E) (X.numbers E g) := fun m => by
      replace k : E.vocabulary = inputs.rule.vocabulary ∧ E.start = inputs.rule.startToken := ⟨k.1, k.2.trans (by show _ = inputs.spec.inner.start; unfold Dsl.Spec.start Dsl.Spec.inner; cases inputs.spec.blocks <;> rfl)⟩
      refine ⟨k.1 ▸ own ?_ ▸ rfl, k.2 ▸ rfl⟩
      simp only [Says.Further.guards] at m; split_ifs at m; exacts [(nomatch m), ‹¬_›]
    have h := all w; have s := said.1; unfold Says.Further.said at s; dsimp only at h; split_ifs at h s with a b b
    · obtain ⟨P, D, U, d, dec, -, admits, law, room, gives⟩ := h
      cases rule dec; obtain ⟨⟨added, -⟩, k⟩ := tie.sized.1 _ (one U)
      replace added : setup.schedules.terms.added = _ := added; erw [added] at law room
      obtain ⟨well, guards, sup⟩ := Proof.member admits s
      have reads := (Proof.readsClass (text := text) (P := P) w U).2 _ _ file f; rw [← same] at reads
      exact ⟨_, _, _, _, reads, ⟨⟨well, room, law.2⟩, sup, law.1⟩, guards, fun p o => (gives p o).1,
        fun g => ⟨spells k, fun p o v y _ _ => Proof.reveals tie.ordered said guards.1.choose_spec ((gives p o).2 g v y)⟩⟩
    · obtain ⟨_, _, a⟩ := a; rw [a] at b; exact absurd rfl b
    · exact absurd (by revert b; generalize Bridge.Setup.lineup _ = U; cases U <;> simp) a
    · obtain ⟨P, p, _, r, d, dec, -, ⟨a', plain, follows, admits⟩, law, room, gives⟩ := h
      cases rule dec; obtain ⟨⟨added, -⟩, k⟩ := tie.sized.1 P (List.mem_of_getElem? p); rw [added, ← plain] at law room; rw [← plain] at gives
      obtain ⟨well, guards, sup⟩ := Proof.member admits s
      have states : X.states setup.schedules setup.layout text := by simpa only [Says.Further.takes, if_neg b] using takes
      have format' : (X.meaning setup.schedules setup.layout).Format w.1 := (show setup.meaning = _ by unfold PublicFiles.meaning; rw [f, same]; rfl : _ = X.meaning setup.schedules setup.layout) ▸ w.2.2
      exact ⟨a', .worded _ _, _, _, ⟨_, _, .inr ⟨P, p, _, r, ⟨rfl, rfl⟩, by rw [f]; subst same; exact ⟨plain, rfl⟩⟩, by rw [f]; subst same; exact ⟨file, rfl, rfl⟩⟩, ⟨⟨well, room, law.2⟩, sup, law.1, follows, Dsl.fixes_bear states format' r⟩, guards, fun p o => (gives p o).1,
        fun g => ⟨spells k, fun p o v y _ _ => Proof.reveals tie.ordered said guards.1.choose_spec ((gives p o).2 g v y)⟩⟩
theorem Proof.fewBits {U : Lineup} {three B q} : ∀ P ∈ U.members three B q, ∀ w g p o v, P.ends.question ≠ 0 → P.branch.IsRight w g p o v → v < 2 ^ P.ends.flags := by
  have sum (n) (f : ℕ → Prop) : ∑ b ∈ Finset.range n, (open Classical in if f b then 2 ^ b else 0) < 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; split <;> omega
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun S _ w g p o v z r => (r z).trans_lt (sum ..), ?_⟩
  cases U <;> first | exact List.forall_mem_singleton.2 fun w g p o v z r => (r z).trans_lt (sum ..) | exact List.forall_mem_nil _
theorem Proof.shown [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Inputs} (tie : inputs.Ties setup.schedules setup.layout text)
    {weights safeguard prompt output all} (right : setup.IsFullVerdict weights safeguard prompt output all) : setup.shown all = inputs.guards.shown inputs.spec.vocab all := by
  obtain ⟨⟨told, places⟩, stock⟩ := tie.reveals
  have st := read.stated; unfold PublicFiles.shown; split_ifs at st with plain
  · rw [PublicFiles.full_eq _ (by rw [PublicFiles.classifier, st]; rfl)] at right; obtain ⟨P, m, right⟩ := right
    obtain ⟨⟨-, usual⟩, states⟩ := of_decide_eq_true plain; have p := List.mem_of_getElem? m
    have few := Proof.fewBits P p _ _ _ _ _ ((congrArg (fun Z : Terms => Z.question) ((Proof.facts setup).2.2.2.2.2 P p)).trans_ne (Proof.question setup)) right
    rw [(Says.Further.stocked (usual P p)).1] at few; rw [st]
    exact (stock usual (states.imp (fun k => (overTheStatement setup st text k).1.2.1.1) fun k => (overTheStatementOfAClass setup st text k).1.2.1.1) _ few).symm
  obtain ⟨⟨X, a⟩, f⟩ := Option.ne_none_iff_exists'.1 st.1
  obtain ⟨u, v, -⟩ := Entry.further_some (st.2.symm.trans f); cases u; dsimp only at v; subst v; rw [f]
  dsimp only at told places ⊢
  have same : let X := Says.Further.ofText setup.schedules setup.layout a tokens; let Y := Says.Further.ofText setup.schedules setup.layout a ""; X.share X.place all = Y.share Y.place all := rfl
  refine same.trans (congrArg Says.number ?_); generalize Says.Further.ofText setup.schedules setup.layout a "" = Y at told places ⊢
  refine .trans ?_ (List.map_congr_left fun p m => Says.Further.holds_congr fun x y => congrArg _ (places p m x y))
  have moved (f) (b : String → Bool) (p) : (Dsl.renamed f p).holds b = p.holds (b <| f ·) := by induction p <;> simp only [Dsl.renamed, Policy.holds, *]
  refine .trans ?_ ((List.map_map ..).trans (List.map_congr_left fun p _ => moved _ (all.testBit <| Y.place ·) p))
  rw [← told]; simp only [List.map_append, List.map_map]; rfl
/-- A verdict by the function of the line-up alone. -/
theorem Proof.verdict [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Inputs} (tie : inputs.Ties setup.schedules setup.layout text) (weights : setup.Weights) :
    ∃ own ∈ setup.layout.lineup.computing.function setup.schedules.terms.toManner.computing, ∀ s p o v, setup.IsVerdict weights s p o v ↔ (setup.further.isSome → (request p o).Valid setup.schedules.terms) ∧
      ∃ all, (Behind.sense inputs.guards.prompted own.ends own.branch).IsRight weights.tensors (s.tensors weights) p o all ∧ v = inputs.guards.shown inputs.spec.vocab all := by
  have all := Lineup.computes (U := setup.layout.lineup) (three := setup.layout.laid.length == 3) (s := setup.schedules.slots / setup.layout.lineup.cards) (r := Bridge.reach setup.schedules setup.layout)
    (q := setup.schedules.terms.toManner) (congrArg (·.marked) tie.manner.1)
  obtain ⟨⟨⟨_, n₀, -⟩, -⟩, -⟩ := weights.plain.2.2; obtain ⟨P, n, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans n₀)
  obtain ⟨own, e, k⟩ := List.mem_map.1 (all ▸ List.mem_map_of_mem (f := Player.computes) (List.mem_of_getElem? n))
  simp only [Prod.mk.injEq] at k; obtain ⟨-, -, -, z⟩ := k; have m : weights.function = some P := n
  refine ⟨own, Option.mem_toList.1 e, fun s p o v => and_congr_right fun _ => exists_congr fun all => ?_⟩
  have c : setup.classifier = inputs.guards.prompted := (Proof.classifier_eq setup).trans (congrArg (·.prompted) tie.manner.1)
  have full : setup.IsFullVerdict weights s p o all ↔ (Behind.sense inputs.guards.prompted own.ends own.branch).IsRight weights.tensors (s.tensors weights) p o all := by simp [PublicFiles.IsFullVerdict, m, c, congrFun z]
  rw [← full]
  exact and_congr_right fun r => by rw [Proof.shown setup read tie r]

theorem Proof.suitsSome [Intake] {setup : Setup} {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) : Says.suits setup.schedules setup.layout text ∨ Says.Menu.suits setup.schedules setup.layout := by
  have r := read.stated; split_ifs at r with y; · exact (of_decide_eq_true y).2.imp (fun a => (of_decide_eq_true a).2.1) fun a => (Bool.and_eq_true_iff.1 a).2
  obtain ⟨⟨X, a⟩, e⟩ := Option.ne_none_iff_exists'.1 r.1; obtain ⟨⟨⟩, -, -, b⟩ := Entry.further_some (r.2.symm.trans e)
  unfold Says.Further.takes at b; split_ifs at b; exacts [.inr (of_decide_eq_true b).2.1, .inl (of_decide_eq_true b).2.1.1]
attribute [local irreducible] Says.Menu.held in
theorem Proof.opensMember [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Inputs} (tie : inputs.Ties setup.schedules setup.layout text) {w : setup.Weights} {program machine detectors secret}
    (h : setup.Reads text w program machine detectors secret) : ∃ M ∈ inputs.read.opened w.tensors, Eval.Opens inputs.read M (machine.meaning program) inputs.rows ∧
      M.unit = (if inputs.read.families.any (·.scheme = .bf16) then 32 else 0) ∧ (M.unit ≠ 0 → ∀ l, (Eval.eval inputs.read M).saturated l = false) := by
  have d : inputs.read.derives _ _ _ = .ok () := Dsl.ok_of (Option.isSome_iff_exists.1 tie.walked.1).choose_spec
  obtain ⟨⟨b, n₀, F⟩, -⟩ := w.plain.2.2.1; obtain ⟨Q, n, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans n₀)
  obtain ⟨_, _, ⟨P, D, U, rfl, rfl, -⟩ | ⟨P, p, own, r, -, u⟩, -⟩ := h
  · obtain ⟨a, k⟩ := Dsl.Spec.framed_of d U
    have fits : @Says.Menu.fits setup.schedules setup.layout D P := by
      refine (suitsSome read).elim (fun s => ?_) fun s => by rwa [Says.Menu.suits, U] at s
      have := (of_decide_eq_true s).2.2; rw [U] at this; cases this
    have m : Q ∈ pair setup.schedules setup.layout := List.mem_of_getElem? n; rw [Says.Menu.pair_eq U] at m; cases List.mem_singleton.1 m
    exact ⟨_, Dsl.Spec.opened_framed a, Dsl.Spec.opensClass k (of_decide_eq_true fits).2.2.1 F tie.sized.2.2, Dsl.Spec.seated_unit k, Eval.calm⟩
  cases n.symm.trans p
  have s : Says.suits setup.schedules setup.layout text := (suitsSome read).resolve_right fun s => by
    unfold Says.Menu.suits at s; split at s; swap; · cases s
    rename_i e; simp [Says.programs, Says.readers, e, Lineup.whole] at r
  obtain ⟨M, a, o, z⟩ := Dsl.Spec.opens d s p r F ⟨fun _ => by rw [tie.batched.1.1, (tie.sized.1 _ (List.mem_of_getElem? n)).1.1]; rfl, tie.sized.2.2⟩
  refine ⟨M, a, ?_, z, Eval.calm⟩
  split at u <;> obtain ⟨rfl, rfl⟩ := u <;> exact o
/-- All bits, by the stock detectors. -/
theorem Proof.toldBits [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Inputs} (tie : inputs.Ties setup.schedules setup.layout text) {w : setup.Weights} {program machine detectors secret}
    (h : setup.Reads text w program machine detectors secret) {P} (n : P ∈ w.function) {d} (deep : d = (machine.meaning program).layers ∧ d ≤ P.ends.body.probes - 1) (plain : 0 < P.ends.body.probes ∧ P.ends.spare = 0)
    (s : setup.Safeguard) (o p all) (right : P.branch.IsRight w.tensors (s.tensors w) p o all) : let r := request p o; let E := P.ends; 0 < r.length → r.length + E.question ≤ inputs.rows → ∀ c, E.hearing r = E.facing c → (E.facing c).ranked →
      E.prompted.isSome ∨ c = E.clear → Says.Told (Says.guards ((Eval.shortAt E d).facing c)) (machine.meaning program) (Says.guardNumbers (Eval.shortAt E d) (Eval.joinAt (E.body.probes - 1) d (s.tensors w))) r all := by
  intro r E a b c e first which; have mem : P ∈ pair setup.schedules setup.layout := List.mem_of_getElem? n; obtain ⟨⟨added, fits⟩, -⟩ := tie.sized.1 P mem
  obtain ⟨_, _, ⟨Q, D, U, rfl, rfl, -⟩ | ⟨_, n', held, k, -, u⟩, -⟩ := h
  · have one := Says.Menu.pair_eq (T := setup.schedules) U
    have suits := (Proof.suitsSome read).resolve_left fun z => by have := (Says.reads z).length_eq; rw [one, Says.programs, U] at this; cases this
    obtain ⟨_, _, U', -, -, -, -, -, -, -, -, v⟩ := Says.Menu.reads suits w.1 w.plain.2.2; cases U.symm.trans U'
    obtain rfl : P = _ := List.mem_singleton.1 (one ▸ mem); have none := (of_decide_eq_true tie.seated.2).1.2.2 (by rw [U])
    obtain rfl := which.resolve_left (by rw [show E.prompted = _ from none]; nofun)
    have rows := Proof.classRows suits; rw [tie.batched.1.1] at rows
    obtain rfl : d = (Says.Menu.held D (Says.Menu.whole setup.schedules setup.layout D) w.tensors).1.layers.length := deep.1.trans (by generalize Says.Menu.held .. = y; obtain ⟨_, N⟩ := y; cases N <;> rfl)
    exact v s.1 p o all ⟨_, List.getElem?_map.trans (congrArg _ n), right⟩ ⟨a, b.trans_eq ((congrArg _ added.symm).trans rows)⟩
  cases n.symm.trans n'; obtain ⟨i, rfl⟩ := List.getElem?_eq_some_iff.1 n; obtain ⟨j, rfl⟩ := List.getElem?_eq_some_iff.1 k
  have suits := (Proof.suitsSome read).resolve_right fun z => by unfold Says.Menu.suits at z; split at z; exacts [by rw [Says.programs, ‹Bridge.Setup.lineup _ = _›] at j; exact absurd j (Nat.not_lt_zero _), nomatch z]
  obtain ⟨⟨⟨_, n₀, F⟩, -⟩, -⟩ := w.plain.2.2; cases (List.getElem?_map.trans (congrArg _ n)).symm.trans n₀
  obtain ⟨_, -, -, ⟨-, well, -⟩, -, -, -, v⟩ := (Says.reads suits).get i j _ F
  have meant : machine.meaning program = ((Says.programs _ _ text).get ⟨_, j⟩ w.tensors).2.meaning ((Says.programs _ _ text).get ⟨_, j⟩ w.tensors).1 := by split at u <;> obtain ⟨u, rfl⟩ := u <;> exact congrArg (Says.Numbers.meaning · _) u
  obtain rfl : d = E.body.probes - 1 := deep.2.antisymm (not_lt.1 fun z => by
    have := ((Rule.allHold_append ..).1 ((Rule.allHold_append ..).1 well).1).2 _ (.tail _ (.tail _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (List.mem_range.2 (Nat.succ_pos _)), List.mem_map_of_mem (by
      simp only [Says.detector, Model.polls, show 0 < Model.many _ from Nat.succ_pos _, true_or, if_true]; exact .head _)⟩)))
    have := List.all_eq_true.1 this _ (List.mem_map_of_mem (List.mem_range.2 (z.trans_le (Nat.sub_le ..))))
    erw [Says.tap, if_pos z] at this; refine (of_decide_eq_true this).ne (deep.1.trans (meant ▸ ?_)); generalize Prod.snd _ = N; cases N <;> rfl)
  rw [Eval.shortAt_self plain, Eval.joinAt_self, meant, ← e]; exact v _ p o all right ⟨a, b.trans fits⟩ (e ▸ first :)
/-- What the safeguard's format gives. -/
theorem Proof.seatsBlocks [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Inputs} (tie : inputs.Ties setup.schedules setup.layout text) {w : setup.Weights} {P} (n : P ∈ w.function) :
    ∃ X ex, Eval.sits P.ends X ex inputs.tokens inputs.read ∧ ∀ s : setup.Safeguard, let g := s.tensors w; let E := P.ends; E.Shaped g ∧ X.Hold E g ∧ Says.Facts.Ahead E g ∧ (E.vocabulary ≤ E.lines → ∀ y ∈ ex, ∃ table top,
      Says.spells y.2.1 table (Says.symbolsOf ((Says.bytesOf inputs.tokens E.vocabulary).getD · none) y.2.2) top E.vocabulary E.start ∧ ∀ t < E.vocabulary, ∀ q < 64, (Says.guardNumbers E g).tables y.1 q t = table q t) := by
  obtain ⟨⟨one, two, -⟩, each, stock⟩ := of_decide_eq_true tie.seated.2; have mem : P ∈ pair setup.schedules setup.layout := List.mem_of_getElem? n; have lt := (List.getElem?_eq_some_iff.1 n).1.trans_eq two
  have shaped {s} (k : guards setup.schedules setup.layout s) : P.ends.Shaped (setup.layout.at .guard w.1 s) := by
    obtain ⟨P', m, y⟩ := (each P mem).2.2; let f (S : Player) := let S := S.ends; (S.body.probes, S.spare, S.channels, S.many, S.patterns, S.sunk, S.question, S.number, S.vocabulary)
    generalize (w.1 : List ℕ → _) = u at lt ⊢; generalize setup.schedules = T, setup.layout = L at mem two k m lt ⊢
    have : (pair T L).map f = (pairAt T L oneSlot).map f := by
      cases near : L.lineup.spread; · rw [pair, show unshared T L = ⟨8, _, _, false⟩ by rw [unshared, Lineup.cards, near]; rfl]; exact Lineup.map_members _ (h'' := .inl near)
      unfold pair pairAt Setup.members; revert near; cases L.lineup <;> first | (rintro ⟨⟩ <;> rfl) | exact fun _ => rfl
    obtain ⟨_, e⟩ := List.length_eq_one_iff.1 two; rw [e] at this mem; obtain ⟨_, e', z⟩ := List.map_eq_singleton_iff.1 this.symm
    cases List.mem_singleton.1 mem; cases List.mem_singleton.1 (e' ▸ m); have := k.2 _ (lt.trans (by omega)) P'.ends (by rw [e', Nat.lt_one_iff.1 lt]; rfl)
    simp only [f, Prod.mk.injEq] at z; simpa only [Model.Shaped, Layout.at, y, z] using this
  have st := read.stated; split_ifs at st with plain
  · obtain ⟨⟨-, usual⟩, states⟩ := of_decide_eq_true plain
    have none : P.ends.prompted = none := (congrArg (fun Z : Terms => Z.prompted) ((Proof.facts setup).2.2.2.2.2 P mem)).trans ((Proof.classifier_eq setup).symm.trans (by rw [PublicFiles.classifier, st]; rfl))
    refine ⟨_, _, stock usual (states.imp (fun k => (overTheStatement setup st text k).1.2.1.1) fun k => (overTheStatementOfAClass setup st text k).1.2.1.1) P mem, fun s => ⟨shaped ?_, by simp [Says.Facts.Hold, Says.Facts.unread], fun _ k => (nomatch none.symm.trans k), fun _ => nofun⟩⟩
    exact (congrArg (·.Shaped s.1) (by unfold PublicFiles.meaning; rw [st] : setup.meaning = pairMeaning setup.schedules setup.layout)).mp s.2.2
  obtain ⟨⟨Y, a⟩, f⟩ := Option.ne_none_iff_exists'.1 st.1; obtain ⟨u, v, -⟩ := Entry.further_some (st.2.symm.trans f); cases u; dsimp only at v
  obtain ⟨sits, spelt, lines⟩ := each P mem; rw [show Says.Further.ofText _ _ _ inputs.tokens = { Y with tokens := inputs.tokens } by rw [v]; rfl] at sits spelt
  refine ⟨_, _, sits, fun s => ?_⟩; have sh : (Y.meaning setup.schedules setup.layout).Shaped s.1 := (by unfold PublicFiles.meaning; rw [f] : setup.meaning = Y.meaning _ _) ▸ s.2.2
  refine ⟨shaped sh.1, Says.Further.known sh n ⟨two.trans one.symm, by omega⟩, Says.Further.prompt_fits (two.trans one.symm).le sh.2.1 _ _ n, fun big y k => ?_⟩
  obtain ⟨-, ⟨z, -⟩, sp⟩ := of_decide_eq_true (List.all_eq_true.1 spelt y k); have := Says.Further.stepped sh n ⟨two.trans one.symm, one⟩ lines _ z
  exact ⟨_, _, sp, fun t c q e => by simp only [Says.guardNumbers, Says.Further.table, PublicFiles.Safeguard.tensors, this q e t (c.trans_le big)]⟩
theorem Proof.someBits {U : Lineup} {three B q} : ∀ P ∈ U.members three B q, ∀ w g p o, ∃ v, P.branch.IsRight w g p o v := by
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun S _ w g p o => ⟨_, fun _ => rfl⟩, ?_⟩
  cases U <;> first | exact List.forall_mem_singleton.2 fun w g p o => ⟨_, fun _ => rfl⟩ | exact List.forall_mem_nil _
/-- **The blocks in a safeguard are members.** -/
theorem blocksAreMembers [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Inputs) (tie : inputs.Ties setup.schedules setup.layout text) (weights : setup.Weights) (safeguard : setup.Safeguard) :
    List.Forall₂ (Eval.ConstraintSet.IsMember inputs.read) (inputs.read.blocksIn (safeguard.tensors weights)) inputs.read.blocks := by
  obtain ⟨⟨⟨_, n₀, -⟩, -⟩, -⟩ := weights.plain.2.2; obtain ⟨P, n, -⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans n₀)
  obtain ⟨_, _, sits, facts⟩ := Proof.seatsBlocks setup read tie (w := weights) n; exact Eval.members sits (facts _).1 (facts _).2.1 (facts _).2.2.1
/-- **For every spec that passes the tie**, all weights run as it says. -/
theorem overTheSpec [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Inputs) (tie : inputs.Ties setup.schedules setup.layout text) (weights : setup.Weights) :
    setup.RunsAs weights inputs := by
  obtain ⟨program, machine, _, _, reads, law, -, scored, -⟩ := Proof.gives setup read tie weights; obtain ⟨M, opened, ⟨member, same, ends⟩, unit, calm⟩ := Proof.opensMember setup read tie reads
  obtain ⟨⟨⟨_, n₀, -⟩, -⟩, -⟩ := weights.plain.2.2; obtain ⟨P, n, -⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans n₀); replace n : P ∈ weights.function := n
  obtain ⟨X, ex, sits, facts⟩ := Proof.seatsBlocks setup read tie n; have mem := List.mem_of_getElem? n; have terms := (Proof.facts setup).2.2.2.2.2 P mem
  obtain ⟨⟨shelf, probes, spare, wide, start, big, -⟩, ⟨-, -, added, -⟩, -⟩ := of_decide_eq_true sits; obtain ⟨⟨rows, -⟩, -⟩ := tie.sized.1 P mem
  have late l i (h : i ≥ (Eval.eval inputs.read M).depth) : (Eval.eval inputs.read M).activation l i = (Eval.eval inputs.read M).activation l (Eval.eval inputs.read M).depth := by
    cases M <;> simp only [Eval.eval, Eval.Network.run] at h ⊢ <;> rw [Eval.Network.tap_late h]
  have vocab : setup.schedules.terms.vocabulary = inputs.read.vocab := (congrArg (·.vocabulary) terms).symm.trans (congrArg (·.vocab) shelf).symm
  have first : setup.schedules.terms.start = P.ends.start := (congrArg (·.start) terms).symm
  have rule := tie.batched.1.1; have room := tie.sized.2.2
  have formed {p o} (fit : setup.WellFormed p o) := (Eval.valid_iff (Proof.question setup)).1 fit.2.2
  have meets p o D := Eval.scored_iff same (r := request p o) (D := D) (n := Says.rows setup.schedules setup.layout) (vocab.trans ends.1.symm) (rule ▸ Nat.le_add_right ..)
  have bits : (Eval.eval inputs.read M).level_bits = M.unit := by cases M <;> rfl
  erw [rule] at formed meets; generalize e : Eval.eval inputs.read M = R at *
  refine ⟨⟨M, opened, member⟩, fun p o => ⟨fun v => ⟨v.1, M, opened, e ▸ ⟨?_, fun B k _ D u => ((meets p o D (Eval.scored_usual sits B k _ D u)).1 ((scored ..).1 v).2).2⟩⟩, fun l fit ⟨_, m, _, k⟩ => (scored ..).2 ⟨fit, ?_⟩⟩, fun s p o v fit => ?_⟩
  · obtain ⟨a, b, -, c, d, f⟩ := formed v.1; unfold Request.length Inputs.rows at *
    refine ⟨by simp [Eval.Request.ofWire, ← List.length_eq_zero_iff]; omega, by simpa [Eval.Request.ofWire] using b, by simpa [ends.1, vocab] using c, fun x y => ?_, by rw [Eval.ofWire_text]; omega, Eval.seed_lt (o := o) v.1.2.1⟩
    rw [Eval.Request.ofWire, List.head?_take, if_neg a.ne', List.head?_eq_getElem?, ← d x (by rwa [first, ← start]), Request.token, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (a.trans b)]; rfl
  · cases opened.symm.trans m; rw [e] at k
    obtain ⟨B, a, _, D, b⟩ | all := (Eval.scored_in (g := 0) (R := R) sits (by rw [tie.seated.1.1]; exact l)).2
    exacts [(meets p o D (Eval.scored_usual sits B a _ D b)).2 ⟨formed fit, k B a _ D b⟩, (meets p o ⟨_, _, _, _, 0, [], []⟩ ⟨rfl, rfl, rfl, rfl⟩).2 ⟨formed fit, all _⟩]
  obtain ⟨shaped, held, ahead, spelt⟩ := facts s; obtain ⟨a, b, cool, c, d, f⟩ := formed fit; have depth : inputs.read.depth = P.ends.body.probes - 1 := congrArg (·.depth) shelf
  have asks : setup.classifier = P.ends.prompted := (Proof.classifier_eq setup).trans (congrArg (fun Z : Terms => Z.prompted) terms).symm
  have shown all (right : setup.IsFullVerdict weights s p o all) : setup.shown all = Eval.wire (inputs.read.blocksIn (s.tensors weights)) R (.ofWire (request p o)) := by
    rw [Proof.shown setup read tie right, ← tie.seated.1.2.1, ← tie.seated.1.2.2]; obtain ⟨_, n', right⟩ := right; cases n.symm.trans n'
    exact Eval.shown_eq sits ⟨unit ▸ same, law.1.2.2, late, unit ▸ calm, ⟨shelf, probes, spare⟩, ⟨ends.2.2.1, (ends.2.2.2.trans wide).trans_eq (congrArg (·.pitch) shelf).symm, ends.1, bits.trans unit⟩, held,
      shelf ▸ spelt big, a, b, fun x y => (c x y).trans_eq vocab, first ▸ d, by unfold Request.length Inputs.rows at *; omega⟩ cool (depth ▸ Proof.toldBits setup read tie reads n ⟨same.sizes.2, depth ▸ ends.2.2.1⟩ ⟨probes, spare⟩ s o) (asks ▸ right)
  refine ⟨fun ⟨_, all, right, z⟩ => ⟨M, opened, Eval.members sits shaped held ahead, e ▸ z.trans (shown all right)⟩, fun ⟨_, m, _, z⟩ => ⟨fun _ => fit.2.2.more (Proof.facts _).2.2.2.1.2.1, ?_⟩⟩
  cases opened.symm.trans m; rw [e] at z
  obtain ⟨all, right⟩ : ∃ all, setup.IsFullVerdict weights s p o all := by
    obtain ⟨x, y⟩ := Proof.someBits P mem weights.tensors (s.tensors weights) p o; unfold PublicFiles.IsFullVerdict; cases setup.classifier; · exact ⟨x, P, n, y⟩
    exact ⟨_, P, n, x, Proof.fewBits P mem _ _ _ _ _ ((congrArg (fun Z : Terms => Z.question) terms).trans_ne (Proof.question setup)) y, _, y, (Proof.someBits P mem ..).choose_spec, rfl⟩
  exact ⟨all, right, z.trans (shown all right).symm⟩
end KL.Final
