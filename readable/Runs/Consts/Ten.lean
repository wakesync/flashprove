-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Turns.Facts
import KL.KlpPair
open KL KL.Dsl KL.Ten KL.Klv KL.Bridge KL.Ends KL.Spec KL.Eval.Int
namespace Consts
/-! ## The walk -/
theorem forM_of {α} {f : α → Except String Unit} : ∀ {l : List α}, (∀ x ∈ l, f x = .ok ()) → l.forM f = .ok ()
  | [], _ => rfl
  | a :: l, h => by rw [List.forM, h a (.head _)]; exact forM_of fun x m => h x (.tail _ m)
theorem numbers_of {m : Dsl.Model} {ls n x} (e : m.layers = .list ls) (len : ls.length = n) (same : ls.zipIdx.map (fun q => q.1.inLayer q.2) = ls) (form : m.scheme = .transformer ∧ m.requires = [])
    (is : x = Numbers.mk (Read.ends fun k => (m.field k).inLayer n) (ls.map fun l => (Read.attention (l.entry [0]), Read.neurons (l.entry [1]))))
    (ends : (x.ends.fields.forM fun f => Walk.admit false f.1 ((m.field f.1).inLayer n) f.2) = .ok ())
    (each : ∀ l ∈ (ls.zip x.written).zipIdx, Walk.admit false s!"layer {l.2}" l.1.1 l.1.2 = .ok ()) (rules : x.rules.all (·.1)) : m.numbers = .ok x := by
  have ends' := ends; rw [is] at ends'; dsimp only at ends'
  unfold Dsl.Model.numbers; simp only [e, Value.items, List.mapIdx_eq_zipIdx_map, same, len, ← is, ends', forM_of each, form,
    forM_of (f := fun r : Bool × String => Walk.need r.1 "model" r.2) fun r k => if_pos (List.all_eq_true.1 rules r k)]; rfl
theorem walk_of {spec : Dsl.Spec} {m : Dsl.Model} {x D S} (one : spec.families = [m]) (form : m.scheme = .transformer ∧ spec.folded ∧ m.requires ++ spec.requires = [] ∧ m.SizedAs x)
    (a : m.numbers = .ok x) (b : x.dims = .ok D) (c : x.settings D = S) (d : x.rounded S) : spec.walk = .ok (.ten S) := by
  have : m.ten = .ok S := by unfold Dsl.Model.ten; simp only [a, b, c, d, bind, Except.bind, decide_eq_true form.2.2.2]; rfl
  unfold Dsl.Spec.walk; simp only [one, form.1, form.2.1, form.2.2.1, this]; rfl
theorem derives_of {spec : Dsl.Spec} {T : Papers} {L : Bridge.Setup} {fixes : Says.Fix.Fixes} {U : Lineup} (serves : U matches .menu .. → spec.serves (Says.rows T L)) (walk : spec.walk = .ok U) (same : L.lineup.bare = U) (idle : fixes.idle)
    (rows : T.terms.upTo (Says.rows T L) ≤ spec.context) (offered : spec.offered = .ok ()) (start : spec.folded → T.terms.start.isSome) (keyed : spec.keyed = .ok ()) :
    (spec.derives T L fixes).toOption.isSome := by
  unfold Dsl.Spec.derives; simp only [walk, same, idle, offered, keyed, bind, Except.bind, decide_eq_true rows, decide_eq_true start, and_self, decide_true, Walk.need, if_true]
  erw [if_pos (decide_eq_true serves)]; rfl

/-! ## Keys up to a chunk -/
/-- What is shown of settings in chunks, once for all keys. M is the model, with its limits written out. -/
structure Fine (S : Settings) (G : Longer) (base A : ℕ) (most : ℤ) (M : Ends.Model) : Prop extends Table base A G.chunk most S.cos S.sin where
  (ok : S.ok) (full : S.full) (sane : S.sane) (longer : S.longer = Option.some G) (model : Model.ofTen S = M)
  rest : (1024 < G.chunk ∧ base ≠ 0 ∧ S.even ∧ S.bars ∧ M.limits.ticks ≠ 0 ∧ (0 < S.layers.size ∧ ∀ i < S.layers.size, 0 < (S.block (i + 1)).v.top)) ∧ (G.warmth.all (0 < ·) ∧ G.joins.size = S.layers.size) ∧
    (Says.Joined.context G - 1 + G.offset) / G.chunk < G.warmth.size ∧ Says.warmOk G.warmth ∧
    ∀ i < S.layers.size, Says.Joined.Whole S G (i + 1) ∧ let J := G.join (i + 1); J.weights ≠ [] → J.weight 0 = 2 ^ J.live ∧ G.keys ≤ min G.chunk 2048
def lineup (S : Settings) (E : List Bridge.Entry) : Bridge.Setup := ⟨⟨[], [E]⟩, .ten S⟩
def reachOf (rows spans : ℕ) : ℕ := if spans ≤ 1 then rows / 32 else if 64 < spans then spans else 32
def flat (q : Terms) (slots spans : ℕ) : Batch := ⟨8, slots / 8, reachOf q.rows spans, false⟩
variable (S : Settings) (G : Longer) (base : ℕ) (M : Ends.Model) (B : Batch) (q : Terms)
/-- What is left of sized and of the honest sizes. -/
def Sized (verdicts : ℕ) : Prop := let X := M.at B q.toManner
  (S.early (S.used (32 * B.longest)) ∧ (32 * B.longest - 1 + G.offset) / G.chunk < G.warmth.size ∧ Lineup.holds G.chunk B) ∧ (X.toTerms = q ∧ 2 ^ X.flags = verdicts ∧ if B.packed then X.shares else X.ok) ∧
    (((X.clamps → X.ticks ≠ 0) ∧ X.start.getD 0 < X.vocabulary) ∧ (X.strict → X.heats = 0)) ∧ X.fits (Ten.honest S) S.logit
instance (v) : Decidable (Sized S G M B q v) := by unfold Sized; infer_instance
/-- What is left of Says.suits. -/
def Suits : Prop := let X := M.at B q.toManner; let a := Says.Joined.program S G base X; let m : StatementLanguage.Model := ⟨a, Says.guards X, none⟩
  (q.heats + q.members = 0 ∧ q.marked ∧ q.question ≠ 0 ∧ (Says.rule q q.rows).maximumLength + q.added = q.upTo q.rows) ∧
    (Says.rule X.toTerms (min X.rows (32 * X.toBatch.longest)) = Says.rule q q.rows ∧ X.vocabulary ≤ X.lines ∧ X.used ≤ X.vocabulary ∧ X.ranked ∧ Says.room X = q.upTo q.rows) ∧
    (q.clamps ∧ Says.room X ≤ Says.Joined.context G) ∧ (a.toTerm.admits 0 a.toTerm ∧ (Says.guarded X).admits 0 m.safeguards.toTerm) ∧ m.WellFormed ∧ Says.Joined.supports a
instance : Decidable (Suits S G base M B q) := by unfold Suits; infer_instance
/-- All that a key's numbers meet. -/
def Meets (slots spans verdicts : ℕ) : Prop := let B := flat q slots spans
  (Suits S G base M B q ∧ Sized S G M (if spans ≤ 1 then B else ⟨8, slots / spans / 8, spans, true⟩) q verdicts) ∧ (0 < slots ∧ slots % 8 = 0 ∧ (B.spans = 32 ∨ 64 ≤ B.spans ∧ B.spans ≤ 256)) ∧
    ((M.at oneSlot q.toManner).ok ∧ q.question ≠ 0) ∧ q.added + 2 ≤ q.upTo (min q.rows 1024)
instance (a b c) : Decidable (Meets S G base M q a b c) := by unfold Meets; infer_instance
namespace Fine
variable {S G base M} {A most} (h : Fine S G base A most M) (T : Papers) (E : List Bridge.Entry)
include h
theorem rows : S.rows = G.chunk := by rw [Settings.rows, h.size]; omega
theorem lengthy : (Lineup.ten S).lengthy := decide_eq_true (h.rows ▸ h.rest.1.1)
theorem says_rows : Says.rows T (lineup S E) = T.terms.rows := if_pos h.lengthy
theorem unshared_eq : unshared T (lineup S E) = flat T.terms T.slots T.spans := by simp [unshared, flat, Bridge.reach, lineup, h.lengthy, Lineup.spread, Lineup.cards, reachOf]
theorem pairAt_eq : pairAt T (lineup S E) B = [(M.at B T.terms.toManner).player] := h.model ▸ rfl
theorem pair_eq : pair T (lineup S E) = [(M.at (flat T.terms T.slots T.spans) T.terms.toManner).player] := by rw [pair, h.unshared_eq, h.pairAt_eq]
theorem served : (Lineup.ten S).served := Bool.and_eq_true_iff.2 ⟨h.ok, h.full⟩
theorem marking : Says.marking (.ten S) := have r := h.rest.1.2.2.2
  decide_eq_true ⟨⟨Bool.and_eq_true_iff.2 ⟨h.full, decide_eq_true r.2.2⟩, (h.model ▸ r.2.1 :)⟩, r.1⟩
variable {B}
theorem sized (k : Sized S G M B T.terms T.verdicts) : Bridge.sized T (lineup S E) B := by
  unfold Bridge.sized; simp only [h.pairAt_eq, List.forall_mem_singleton]
  refine ⟨?_, k.2.1, ⟨fun _ m => (by cases m), fun _ m => (by cases m)⟩, fun _ m => (by cases m), k.2.2.1⟩
  have : S.warmed B.longest := by rw [Settings.warmed, h.longer]; exact decide_eq_true ⟨⟨h.size, h.size', h.some⟩, k.1.2.1, h.rest.2.1.1, h.rest.2.1.2, h.rest.1.2.2.1⟩
  show (S.ok && (S.sane && decide _) && Lineup.holds S.rows B) = true
  rw [h.ok, h.sane, h.rows, k.1.2.2, decide_eq_true ⟨h.rest.1.2.2.1, k.1.1, fun _ => this⟩]; rfl
theorem honest (k : Sized S G M B T.terms T.verdicts) : let L := lineup S E; L.lineup.served ∧ L.lineup.roomy B ∧ ∀ q ∈ honestyAt T L B, q.1.fits q.2.toHonest q.2.most :=
  ⟨h.served, rfl, List.forall_mem_singleton.2 (h.model ▸ k.2.2.2 :)⟩
theorem suits {text} (b : Says.baseOf text = base) (k : Suits S G base M (flat T.terms T.slots T.spans) T.terms) : Says.suits T (lineup S E) text := by
  obtain ⟨a, c, d, e⟩ := k
  have r (B q) : Says.readers (.ten S) B q base = [fun w => (Says.Joined.program S G base (M.at B q), .joined (Says.Joined.numbers S G w (M.at B q)))] := by
    simp only [Says.readers, Says.chunked, h.longer, h.model, Option.elim]
  have o : Says.everyOk base S (M.at (flat T.terms T.slots T.spans) T.terms.toManner) := by
    rw [Says.everyOk, h.longer]; exact decide_eq_true ⟨⟨h.ok, h.rest.1.2.1, ⟨h.rest.1.1, h.size⟩, d.2, h.rest.2.2.1⟩, ⟨h.near, h.rest.2.2.2.1⟩, h.rest.2.2.2.2⟩
  have p := h.pair_eq T E
  refine decide_eq_true ⟨by rw [h.says_rows]; exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, fun _ => h.marking⟩, by rw [h.says_rows, p]; exact List.forall_mem_singleton.2 c, ?_⟩
  have s : (Says.stated T (lineup S E) text).architecture = (Says.Joined.program S G base (M.at (flat T.terms T.slots T.spans) T.terms.toManner)).toTerm ∧
      (Says.stated T (lineup S E) text).safeguards = Says.guarded (M.at (flat T.terms T.slots T.spans) T.terms.toManner) ∧ (Says.stated T (lineup S E) text).frame = [] := by
    unfold Says.stated Says.programs; rw [p, b, h.unshared_eq, show (lineup S E).lineup = .ten S from rfl, r]; exact ⟨rfl, rfl, rfl⟩
  rw [b, h.unshared_eq]; generalize Says.stated .. = X at s
  show Says.fits (.ten S) _ _ _ _ _ = true
  simp only [Says.fits, h.longer, Option.isSome_some, if_true, h.model, o, r, d.1, s.2.2, show ∀ t B q, (Lineup.ten S).members t B q = [(M.at B q).player] from fun _ _ _ => h.model ▸ rfl,
    List.zip_cons_cons, List.zip_nil_right, List.forall_mem_singleton, StatementLanguage.Statement.Matches, s.1, s.2.1, decide_eq_true_eq, true_and, and_true]
  exact e
variable (k : Meets S G base M T.terms T.slots T.spans T.verdicts)
include k
theorem whole (one : T.spans ≤ 1) : let L := lineup S E
    (0 < T.slots ∧ T.slots % L.lineup.cards = 0 ∧ (L.lineup.spread ∨ Bridge.reach T L = 32 ∨ 64 ≤ Bridge.reach T L ∧ Bridge.reach T L ≤ 256) ∧ Bridge.sized T L (unshared T L)) ∧
    L.lineup.served ∧ L.lineup.roomy (unshared T L) ∧ ∀ q ∈ honestyAt T L (unshared T L), q.1.fits q.2.toHonest q.2.most := by
  have z := k.1.2; rw [if_pos one, ← h.unshared_eq T E] at z; have r := k.2.1; rw [← h.unshared_eq T E] at r
  exact ⟨⟨r.1, r.2.1, .inr r.2.2, h.sized T E z⟩, h.honest T E z⟩
theorem packed (many : 1 < T.spans) : let L := lineup S E
    Bridge.sized T L (packedBatch T) ∧ L.lineup.served ∧ L.lineup.roomy (packedBatch T) ∧ ∀ q ∈ honestyAt T L (packedBatch T), q.1.fits q.2.toHonest q.2.most := by
  have z := k.1.2; rw [if_neg many.not_ge] at z; exact ⟨h.sized T E z, h.honest T E z⟩
theorem sides : (∀ X ∈ (pairAt T (lineup S E) oneSlot).map (·.ends), X.ok ∧ X.question ≠ 0) ∧ Klp.roomy T (lineup S E) :=
  ⟨by rw [h.pairAt_eq]; exact List.forall_mem_singleton.2 k.2.2.1, decide_eq_true (by erw [if_pos h.lengthy]; exact k.2.2.2)⟩
end Fine
end Consts
