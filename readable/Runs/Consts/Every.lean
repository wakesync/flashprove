-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Ten
import Consts.Ends
/- Keys of several chunks: what is left to compute once the settings are shown. -/
open KL KL.Ten KL.Klv KL.Bridge KL.Ends KL.Spec KL.Every
namespace Consts
section
variable (S : Settings) (P : Every.Plan) (B : Batch) (x : ℤ) (i : ℕ)
def lengths : ℤ := let L := S.block i; L.plain.length (S.bound L.plain) + L.router.elim 0 fun R => R.half.length (S.bound R.half)
/-- The checks on a layer, but for those that the plan doesn't change. -/
def layerOk : Bool := let L := laid S P (i + 1); let Z := sizes S P B x (i + 1); let D := device S P (i + 1); let N := last S P i
  ((L.inner.ok (L.code.bits + 3) ∧ L.outer.ok (S.code.bits + 3) ∧ L.bounded S) ∧
    Every.shift S (i + 1) ≤ 31 ∧ D.ok ∧ (P.at (i + 1)).cutting (siteAt S B (i + 1)) (run S P (i + 1)) ∧ (((longer S).join (i + 1)).weights = [] → (longer S).keys = (longer S).chunk)) ∧
  (L.inner.suits (L.code.bits + 3) (L.first N Z) ∧ (∀ R ∈ L.router, R.suits (R.most L.inner)) ∧ L.outer.closes (S.code.bits + 3) (|L.keep| * L.first N Z + lengths S (i + 1))) ∧
  keeps S (longer S) L Z D.soft.bound ∧ D.full (siteAt S B (i + 1)) ∧ ∀ g < Dims.queries, ∀ h < Dims.heads,
    D.suits (siteAt S B (i + 1)) (L.scale.getD (Dims.heads * g + h) 0) (peak S (i + 1)) ∧ D.reach (siteAt S B (i + 1)) (L.scale.getD (Dims.heads * g + h) 0) (peak S (i + 1)) ≤ Z.peak
#copy layerOk
variable {S P B x i}
theorem laid_ok (a : (S.block (i + 1)).ok S) (h : layerOk S P B x i) : (laid S P (i + 1)).ok S :=
  have a := of_decide_eq_true a; have h := (of_decide_eq_true h).1.1
  decide_eq_true ⟨a.1, ⟨h.1, h.2.1, h.2.2, a.2.1.2.2.2⟩, a.2.2⟩
theorem roomy_at {N} (a : (S.block (i + 1)).fits S N ((S.block (i + 1)).sizes x)) (h : layerOk S P B x i) : roomyAt S P B x i :=
  have a := of_decide_eq_true a; have h := (of_decide_eq_true h).2
  decide_eq_true ⟨decide_eq_true ⟨a.1, fun g k j l => (a.2.1 g k j l).imp_right (.imp_right (·.trans (le_max_left ..))), h.1.1, h.1.2.1, a.2.2.2.2.1, by rw [Block.second, add_assoc]; exact h.1.2.2⟩, h.2⟩
end
def spread (S : Chunked) (P : Every.Plan) (n : ℕ) (E : List Bridge.Entry) : Bridge.Setup := ⟨⟨[], [E]⟩, .every S P n⟩
def across (q : Terms) (slots : ℕ) : Batch := ⟨1, slots / 1, q.rows / 32, false⟩
variable (S : Chunked) (G : Longer) (base : ℕ) (P : Every.Plan) (M : Ends.Model) (q : Terms)
/-- All that a key's numbers meet, beside its layers. M is the model, with its limits written out. -/
def Spreads (slots verdicts : ℕ) : Prop := let B := across q slots; let X := M.at B q.toManner; let Z := site S.1 B
  ((Z.ok ∧ (32 * Z.spans = G.keys ∧ G.keys ∣ G.chunk) ∧ P.turning B G.chunk ∧ within G.warmth (2 ^ 14) ∧ P.layers.size = S.1.layers.size) ∧
    (32 * B.spans - 1 + G.offset) / G.chunk < G.warmth.size ∧ B.spans ≤ 8192 ∧ 48 < B.spans ∧ 0 < slots ∧ 1024 ≤ G.chunk) ∧
  ((X.toTerms = q ∧ 2 ^ X.flags = verdicts ∧ X.ok) ∧ (((X.clamps → X.ticks ≠ 0) ∧ X.start.getD 0 < X.vocabulary) ∧ (X.strict → X.heats = 0)) ∧ X.fits (Every.honest S.1 P) S.1.logit) ∧
  Suits S.1 G base M B q ∧ ((M.at oneSlot q.toManner).ok ∧ q.question ≠ 0) ∧ q.added + 2 ≤ q.upTo (min q.rows 1024)
instance (a b) : Decidable (Spreads S G base P M q a b) := by unfold Spreads; infer_instance
theorem small_keys (S P B) : ∀ q ∈ Every.small S P B, q.1.key ∉ Lineup.mapKeys := by
  have k : ∀ a ∈ ["number", "cos", "sin", "warmth", "q", "k", "o", "near/diagonal", "upper", "coarser"] ++ ["", "routed_"].flatMap (fun n => ["silu", "times", "counts"].map (n ++ ·)), a ∉ Lineup.mapKeys := by decide +kernel
  intro q m; apply k
  simp only [Every.small, Every.numbers, Site.small, Ten.Half.data, Ten.listed, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_left, List.mem_map] at m
  rcases m with ((m | ⟨i, -, (m | m) | m⟩) | ⟨x, -, m | ⟨-, _, -, _, -, rfl⟩⟩)
  · rcases m with rfl | rfl | rfl | rfl <;> simp
  · rcases m with rfl | rfl | rfl <;> simp
  · rcases m with rfl | rfl | rfl <;> simp
  · generalize (S.block (i + 1)).router = R at m; cases R; · cases m
    simp only [Option.elim, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl <;> simp
  · rcases m with rfl | rfl <;> simp
  · simp
theorem map_kinds (S P n B) : ∀ q ∈ (Lineup.every S P n).maps B 0, q.name.kind = .data := by
  simp only [Lineup.maps, Lineup.picks, Every.maps, Site.maps, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.forall_mem_cons, List.mem_ite_nil_left]
  refine ⟨by simp, fun _ _ => ⟨trivial, trivial, fun _ _ _ ⟨_, m⟩ => ?_⟩⟩
  rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> rfl
theorem sane' {S : Settings} (h : S.sane) : S.sane' := by
  have h := of_decide_eq_true h
  refine decide_eq_true ⟨h.1, ?_, h.2.2⟩
  exact ⟨by simp [Settings.rows], by simp, Array.all_eq_true'.2 (by simp)⟩
theorem every_model {S n} {P : Every.Plan} (a : (tenLimits S).ticks ≠ 0) (b : P.marking S) :
    Model.ofEvery S P n = .spreading S (Every.body S P) n (limitsOn S (byHeads S P) P.marks.1 P.taker) := by rw [Model.ofEvery, spreadLimits, if_pos ⟨a, b⟩]
namespace Fine
variable {S G base P M} {A most M₀ n} (h : Fine S.1 G base A most M₀) (model : Model.ofEvery S.1 P n = M) (T : Papers) (E : List Bridge.Entry)
theorem across_eq : unshared T (spread S P n E) = across T.terms T.slots := rfl
include model
theorem every_at (B) : pairAt T (spread S P n E) B = [(M.at B T.terms.toManner).player] := model ▸ rfl
theorem every_pair : pair T (spread S P n E) = [(M.at (across T.terms T.slots) T.terms.toManner).player] := every_at model T E _
variable (k : Spreads S G base P M T.terms T.slots T.verdicts)
include h k
/-- The premises of flatSizes, and the honest sizes. -/
theorem every_whole (each : ∀ i < S.1.layers.size, layerOk S.1 P (across T.terms T.slots) most i) : let L := spread S P n E
    (0 < T.slots ∧ T.slots % L.lineup.cards = 0 ∧ (L.lineup.spread ∨ Bridge.reach T L = 32 ∨ 64 ≤ Bridge.reach T L ∧ Bridge.reach T L ≤ 256) ∧ Bridge.sized T L (unshared T L)) ∧
    L.lineup.served ∧ L.lineup.roomy (unshared T L) ∧ ∀ q ∈ honestyAt T L (unshared T L), q.1.fits q.2.toHonest q.2.most := by
  obtain ⟨⟨a, b, c, d, e, f⟩, ⟨x, y, z⟩, -⟩ := k
  have g : Every.longer S.1 = G := by rw [Every.longer, h.longer]; rfl
  have top {n} (l : 65536 ≤ n) : (List.range n).foldl (fun m k => max m (S.1.turn k)) 0 = most := h.top n l
  have fits := h.full; simp only [Settings.full, Settings.fits, Settings.fitsBy, Bool.and_eq_true, List.all_eq_true, List.mem_range] at fits
  replace fits := fits.1.2.1; rw [top (by decide)] at fits
  have r : Every.roomy S.1 P (across T.terms T.slots) := by
    rw [Every.roomy, spin, Every.rows, top (by rw [h.size, h.size']; omega)]
    exact decide_eq_true ⟨decide_eq_true ⟨le_trans (by positivity) (h.le 0), List.all_eq_true.2 fun j _ => decide_eq_true (h.le j)⟩, fits.1.2, fun i l => roomy_at (fits.2 i l) (each i l)⟩
  have o : Every.ok S.1 P (across T.terms T.slots) := by
    refine decide_eq_true ⟨g ▸ ⟨h.ok, S.2, a⟩, fun i l => ⟨laid_ok ?_ (each i l), (of_decide_eq_true (each i l)).1.2⟩⟩
    exact Array.all_eq_true'.1 (of_decide_eq_true h.ok).2.2.2.2.2.1 _ (by simp [Settings.block, l])
  have w : S.1.warmed (across T.terms T.slots).spans := by rw [Settings.warmed, h.longer]; exact decide_eq_true ⟨⟨h.size, h.size', h.some⟩, b, h.rest.2.1.1, h.rest.2.1.2, h.rest.1.2.2.1⟩
  refine ⟨⟨e, Nat.mod_one _, .inl rfl, ?_⟩, Bool.and_eq_true_iff.2 ⟨h.ok, h.full⟩, r, List.forall_mem_singleton.2 (model ▸ z :)⟩
  rw [across_eq]; unfold Bridge.sized; simp only [every_at model, List.forall_mem_singleton]
  exact ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨o, w⟩, decide_eq_true ⟨⟨sane' h.sane, r, c⟩, ⟨rfl, rfl, d⟩, small_keys _ _ _, map_kinds _ _ _ _⟩⟩, x,
    ⟨fun _ m => (by cases m), fun _ m => (by cases m)⟩, fun _ m => (by cases m), y⟩
theorem every_suits {text} (b : Says.baseOf text = base) : Says.suits T (spread S P n E) text := by
  obtain ⟨a, c, d, e⟩ := k.2.2.1
  have r (B q) : Says.readers (.every S P n) B q base = [fun w => (Says.Joined.program S.1 G base (M.at B q), .joined (Says.Joined.numbers S.1 G w (M.at B q)))] := by
    simp only [Says.readers, Says.chunked, h.longer, model, Option.elim]
  have o : Says.everyOk base S.1 (M.at (across T.terms T.slots) T.terms.toManner) := by
    rw [Says.everyOk, h.longer]; exact decide_eq_true ⟨⟨h.ok, h.rest.1.2.1, ⟨h.rest.1.1, h.size⟩, d.2, h.rest.2.2.1⟩, ⟨h.near, h.rest.2.2.2.1⟩, h.rest.2.2.2.2⟩
  have p := every_pair model T E
  refine decide_eq_true ⟨⟨a.1, a.2.1, a.2.2.1, a.2.2.2, fun _ => h.marking⟩, by rw [p]; exact List.forall_mem_singleton.2 c, ?_⟩
  have s : (Says.stated T (spread S P n E) text).architecture = (Says.Joined.program S.1 G base (M.at (across T.terms T.slots) T.terms.toManner)).toTerm ∧
      (Says.stated T (spread S P n E) text).safeguards = Says.guarded (M.at (across T.terms T.slots) T.terms.toManner) ∧ (Says.stated T (spread S P n E) text).frame = [] := by
    unfold Says.stated Says.programs; rw [p, b, across_eq, show (spread S P n E).lineup = .every S P n from rfl, r]; exact ⟨rfl, rfl, rfl⟩
  rw [b, across_eq]; generalize Says.stated .. = X at s
  show Says.fits (.every S P n) _ _ _ _ _ = true
  simp only [Says.fits, model, o, r, d.1, s.2.2, show ∀ t B q, (Lineup.every S P n).members t B q = [(M.at B q).player] from fun _ _ _ => model ▸ rfl,
    List.zip_cons_cons, List.zip_nil_right, List.forall_mem_singleton, StatementLanguage.Statement.Matches, s.1, s.2.1, decide_eq_true_eq, true_and, and_true]
  exact e
omit h in
theorem every_sides : (∀ X ∈ (pairAt T (spread S P n E) oneSlot).map (·.ends), X.ok ∧ X.question ≠ 0) ∧ Klp.roomy T (spread S P n E) :=
  ⟨by rw [every_at model]; exact List.forall_mem_singleton.2 k.2.2.2.1, decide_eq_true k.2.2.2.2⟩
end Fine
#copy Every.Plan.marking
end Consts
