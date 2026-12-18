-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sound texts give sound schedules. -/
import Direct.Begun
import Direct.Enforces
import Direct.Accepted
import Direct.IndexListed
noncomputable section
namespace Readable
open KL Function FlashProve FlashProve.Compiler Direct
/-- Neither advice nor words. -/
abbrev Parameters.Plain (p : Parameters) : Prop := (p.advice, p.share) = (false, 0)
/-- What a setting takes from the text. -/
structure Given where
  (parameters : Parameters) (future : List ℕ → List ℕ) (shown : List ℕ) (words : List (ℕ × ℕ × ℕ))
  (files : ℕ → ByteArray) (kinds : Run.Kinds) (Fits : (Bool → Array ℕ) → Prop)
def Given.Plain (X : Given) : Prop := ∀ i ∈ X.shown, ¬isAdvised i
abbrev Given.Bound (X : Given) : Prop := X.Plain ∧ (X.parameters.share ≠ 0 → wordsNumber ∈ X.shown)
theorem Parameters.Plain.share {p : Parameters} (h : p.Plain) : p.share = 0 := congrArg Prod.snd h
namespace Program
variable (P : Program)
/-- **The setting in which a schedule starts.** -/
structure Begun [S : Setting] (X : Given) (cfg : Config) (z : KL.State) (G : Ground prime) : Prop where
  ground : S.ground = { G with gen := X.kinds.gen prime }
  given : S.parameters = X.parameters ∧ S.future = X.future ∧ S.shown = {i | i ∈ X.shown} ∧ S.words = {q | q ∈ X.words} ∧ S.files = X.files ∧ X.Fits S.layout
  standing : ∃ data ρ, cfg.book.OneSetting G data ∧ Standing G cfg z data S.start ρ
  drawn : ∀ q ∈ P.drawn, S.start q.1 = q.2.2.val S.ground.gen (S.string q.2.1)
  listed : ∀ q ∈ P.data, S.start q.1 = Direct.listed q.2.1 q.2.2
  rows : S.rows = P.indexShape.2
/-- The numbers at the start. Q has the law on data. -/
structure Starts (Q : Program) (X : Given) (cfg : Config) (z : KL.State) : Prop where
  first : cfg.p = prime ∧ Quiet z ∧ z.now = 0 ∧ dom ∈ X.shown
  own : ∀ n ≤ X.parameters.owns, ownNumber n ∈ z.ids
  fixed : ∀ i ∈ X.shown ++ X.words.map (·.1) ++ P.index.elim [] (fun _ => [indexZ, indexErrors]) ++ P.data.map (·.1) ++ P.drawn.map (·.1), i ∈ z.ids ∧ ∀ n ≤ X.parameters.owns, i ≠ ownNumber n
  law : P.data ⊆ Q.data ∧ Q.dataLaw X.files X.Fits ∈ cfg.book.laws
  fact : P.drawn = [] ∨ P.drawnFact X.kinds ∈ z.lucky
variable {P}
/-- **The join.** -/
theorem argues {Q X cfg z} {h : Hidden} {goal named luck seen} (start : P.Starts Q X cfg z) (bound : X.Bound) (free : ∀ t, charged (h.watch t) = 0) (opens : P.Opens) (bare : P.Bare)
    (form : Scoped cfg (P.moves h) z P.checks named luck seen) (plain : goal.names = [])
    (sound : ∀ [S : Setting] G clients, P.Begun X cfg z G → Holders cfg clients → ∃ result aim, P.Enforces result aim ∧
      ∀ σ ρ, (∀ i ∈ z.ids, σ i = S.start i) → Reached P.script result aim σ ρ → Gives G cfg clients h.last P.checks goal σ ρ) : Argues cfg (trusting (P.moves h) goal P.checks) z := by
  refine argues_of start.first.1 start.first.2.1 start.first.2.2.1 free opens bare form plain fun G data clients σ ρ one many t => ?_
  obtain ⟨layout, fits, a⟩ := dataLaw_iff.1 ((one σ t.based.2).2 _ start.law.2 ⟨nofun, nofun⟩)
  obtain ⟨raw, b⟩ : ∃ raw : Raw, ∀ q ∈ P.drawn, σ q.1 = q.2.2.val (X.kinds.gen prime) (raw q.2.1) :=
    start.fact.elim (fun e => ⟨0, by simp [e]⟩) fun m => drawnFact_iff.1 (t.facts _ (List.mem_append_right _ m))
  let S : Setting := ⟨{ G with gen := X.kinds.gen prime }, X.parameters, σ, {i | i ∈ X.shown}, {q | q ∈ X.words}, bound.1, bound.2, ⟨start.first.2.2.2, t.based.1⟩, raw, X.files, layout, X.future, P.indexShape.2⟩
  obtain ⟨result, aim, k, e⟩ := sound G clients ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, fits⟩, ⟨_, _, one, t⟩, b, fun q m => a q (start.law.1 m), rfl⟩ many
  have f i m : i ∈ {i | i ∈ z.ids} ∧ ¬Brought i := (start.fixed i m).imp_right fun k ⟨n, u, v⟩ => k n u v
  simp only [List.mem_append] at f
  refine ⟨_, (k _ σ ρ ⟨fun _ ⟨n, u, v⟩ => v ▸ start.own n u, fun i m => ⟨f i (.inl (.inl ?_)), rfl⟩, fun q m => ⟨f _ (.inl (.inr (List.mem_map_of_mem m.val))), a q (start.law.1 m.val)⟩,
    fun q m => ⟨f _ (.inr (List.mem_map_of_mem m.val)), b q m.val⟩⟩).carry fun σ' ρ' u _ => e σ' ρ' u⟩
  rcases m with m | m | ⟨u, m⟩
  exacts [.inl (.inl m), .inl (.inr (List.mem_map.2 m)), .inr (by unfold script at u; cases e : P.index <;> rw [e] at u; exacts [absurd rfl u, m])]
/-- A holder whose checks pass is a passing reader. -/
theorem passing [Setting] {cfg : Config} {σ mine ρ} (own : ∀ i ∈ cfg.own, Brought i) (h : ∀ c ∈ P.checks, c.check (withOwn cfg σ mine) ρ) :
    Passing P.script σ ρ fun n => withOwn cfg σ mine (ownNumber n) := ⟨_, fun i n => if_neg (mt (own i) n), fun c m => h c m.val, rfl⟩
end Program

def Committed.word (C : Committed) (f ans z n : ℕ) : Word := ⟨f, ans, z, C.rows + C.spare, C.code n⟩
/-- The copy's rows have the secret w behind their tails, and these answers at these points. -/
def Committed.Ties (C : Committed) (w z ans rows : Values) : Prop := ∀ r < C.rows + C.spare,
  (∀ c < C.columns, w [c, r] = rows [C.tails + c, r]) ∧ ∀ j < 2, ans [j, r] = pastF (rows [·, r]) C.skipped (C.columns + C.tails) (z [j])
namespace Key
variable {K : Key} {N : Labels} {H : Hiding} {A : Asides} {X : Given} {G : Ground prime} {g l : Bool}
section
variable [S : Setting]
theorem once_begun {P : Program} (b : let T := (K.thin N A).pair.side g; P.Begun X (T.cfg false) (T.start false) G) (apart : wts ∉ (K.side g).commit.shapes.map (·.1)) : let C := K.side g
    Stacked S.ground S.start (C.word KL.given givenAns givenZ C.symbols) C.tails wts ∧ ∀ x ∈ C.commit.near, x.2.johnson → Indexing S.ground S.start x := by
  obtain ⟨_, _, -, t⟩ := b.standing
  have d := S.dom.2; rw [b.ground] at d ⊢
  refine ⟨?_, fun x m j => indexing (G := G) ⟨j, by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; rfl⟩ d fun f u => t.facts f (List.mem_append_right _ (.tail _ ?_))⟩
  · cases g <;> exact Stacked.of (G := { G with gen := _ }) (now := 0) (t.facts _ (.tail _ (.head _))) (t.facts _ (.head _)) (t.clipped (wts, _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      apart nofun) (t.holds.1 _ (.head _))
  · have : ((K.thin N A).pair.side g).near false = some x := Option.filter_eq_some_iff.2 ⟨by cases g <;> exact m, (of_decide_eq_true j).1⟩
    show f ∈ Programs.granted _; rw [Programs.granted, this]; exact u
theorem batch_begun (b : let T := (K.thin N A).pair; K.batch.Begun X T.config T.begin G) (apart : (K.slim N).pair.begin.ids.Nodup) :
    let W := K.weights.word KL.given givenAns givenZ K.weights.copySymbols
    (Stacked S.ground S.start W K.weights.tails wts ∧ Stacked S.ground S.start (K.safeguard.word guardWord guardAns guardZ K.safeguard.copySymbols) K.safeguard.tails guardWts) ∧
    ((Debt.good W 0 W.rows).Holds G S.start → G.Format (S.start wts)) ∧ (∀ x ∈ K.batch.near, x.2.johnson → Indexing S.ground S.start x) ∧
    (ListsAll X.kinds (K.thin N A).index → ∀ M ∈ matrices, M.Far S.string F) := by
  obtain ⟨_, _, -, t⟩ := b.standing
  have d := S.dom.2; have e := b.drawn; rw [b.ground] at d e ⊢
  let T := (K.thin N A).pair
  replace apart : ([8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7] ++ (T.batch.data ++ T.batch.own).map Prod.fst).Nodup := apart
  have out i (m : i ∈ [5, 12]) : i ∉ T.config.book.base ∧ i ∉ T.config.own := by
    have := (List.nodup_append.1 apart).2.2 i (by revert i; decide) i; rw [List.map_append, List.mem_append] at this
    exact ⟨fun k => this (.inl k) rfl, fun k => (List.mem_cons.1 k).elim (by clear * - m; revert i; decide) fun k => this (.inr k) rfl⟩
  have lucky f (m : f ∈ T.index.sure ++ T.index.far) (u : f.forPlans = false) := t.facts f (List.mem_append_right _ (.tail _ (List.mem_append_right _ (.tail _ (List.mem_filter.2 ⟨m, by rw [u]; rfl⟩)))))
  refine ⟨⟨?_, ?_⟩, t.facts _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), fun x m j => indexing (G := G) ⟨j, by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; rfl⟩ d fun f u =>
    lucky f (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (by rw [Option.mem_def.1 m]; exact List.mem_of_mem_take u)))) (by rcases u with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ <;> rfl), fun all =>
    all.distances (G := { G with gen := X.kinds.gen prime }) (G' := G) (data := 0) rfl (fun q m => (e q m).trans (make_new ?_ m).symm) fun f m => ?_⟩
  · exact Stacked.of (G := { G with gen := _ }) (now := 0) (t.facts _ (.tail _ (.tail _ (.tail _ (.head _))))) (t.facts _ (.tail _ (.head _))) (t.clipped (wts, _) (List.mem_of_getElem? (i := 10) rfl) (out 5 (by decide)).1 (out 5 (by decide)).2)
      (t.holds.1 _ (.head _))
  · exact Stacked.of (G := { G with gen := _ }) (now := 0) (t.facts _ (.tail _ (.tail _ (.head _)))) (t.facts _ (.head _)) (t.clipped (guardWts, _) (List.mem_of_getElem? (i := 4) rfl) (out 12 (by decide)).1 (out 12 (by decide)).2)
      (t.holds.1 _ (.tail _ (.head _)))
  · have := (List.nodup_append.1 apart).2.1
    simp only [T, thin, papersBy, Klv.Papers.pair, Klv.Papers.programs, List.map_append, List.nodup_append, List.map_map] at this; exact this.1.1.2.1
  · have k := lucky f (List.mem_append_right _ m); rw [all.far] at m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact k rfl
end
/-- **One-time programs**: the result is points, answers and the copy's rows; a first proof also shows R of the secret. -/
theorem onceSound {R : Values → Prop} (bound : X.Bound) : let C := K.side g; let P := C.program l; let T := (K.thin N A).pair.side g
    P.Starts C.commit X (T.cfg false) (T.start false) → P.Opens → P.Bare → K.OnceScoped N H A g l → C.Sized → (H.once g l).last = [] →
    (A.once g).rule.names = [] → (∀ G σ, R (σ wts) → (A.once g).rule.Holds G σ 0 0) →
    (∀ [S : Setting] G, P.Begun X (T.cfg false) (T.start false) G → P.Enforces [P.result.1, P.result.2, copyRows] fun out _ =>
      C.Ties (S.start wts) out[0]! out[1]! out[2]! ∧ (l = false → R (S.start wts))) → K.OnceSound N H A g l := by
  intro C P T start opens bare form ⟨_, _, c0, r0, skip⟩ last plain rule sound
  refine Program.argues start bound (fun t => by unfold Committed.hidden; dsimp only; split <;> simp [charged, Fact.cost]) opens bare form ?_ fun G clients b _ => ⟨_, _, sound G b, fun σ ρ e k => ⟨0, fun mine _ c => ?_⟩⟩
  · cases l; exacts [plain, rfl]
  have none : withOwn (T.cfg false) σ mine = σ := rfl
  rw [show (C.hidden l (H.once g l)).last = [] from last, picked] at c ⊢
  obtain ⟨_, ⟨tie, k⟩, -⟩ := k ⟨_, Program.passing (cfg := T.cfg false) nofun c⟩
  rw [← e wts (List.mem_of_getElem? (i := 5) rfl)] at tie k
  have a : T.code = C.code C.symbols ∧ T.rows = C.rows + C.spare ∧ T.tail = C.tails := by cases g <;> exact ⟨rfl, rfl, rfl⟩
  refine Props.holds_add.2 ⟨⟨List.forall_mem_cons.2 ⟨past_iff.2 fun c u r v => ?_, List.forall_mem_singleton.2 (holds_equal.2 fun e he r _ => ?_)⟩, nofun⟩, by cases l; exacts [rule _ _ (k rfl), ⟨nofun, nofun⟩]⟩
  · erw [a.1, a.2.2] at u; erw [a.2.1] at v; erw [a.2.2]; exact (tie r (by omega)).1 c (by simp only [Committed.code, codeOf] at u; omega)
  · erw [a.1, a.2.1, none]
    have := (tie (e ⟨C.rows + C.spare - 1, 1⟩) (by have := he ⟨C.rows + C.spare - 1, 1⟩; dsimp only at this; omega)).2 (e ⟨1, 2⟩) (Nat.lt_succ_of_le (he _))
    simpa [pastF, sumT, Term.val, sumOver, leaf, Var.past, Committed.code, codeOf, Committed.tie, show C.columns + C.tails - 1 - C.skipped + 1 = C.columns + C.tails - C.skipped by omega] using this
/-- **The batch.** -/
theorem batchSound (bound : X.Bound) : let T := (K.thin N A).pair
    K.batch.Starts K.batch X T.config T.begin → K.batch.Opens → K.batch.Bare → K.BatchScoped N H A → (∀ t, H.batch.watch t = []) → A.batch.rule.names = [] →
    (∀ [S : Setting] G clients, K.batch.Begun X T.config T.begin G → Holders T.config clients → ∃ result aim, K.batch.Enforces result aim ∧ ∀ σ ρ, (∀ i ∈ T.begin.ids, σ i = S.start i) →
      Reached K.batch.script result aim σ ρ → Gives G T.config clients H.batch.last K.batch.checks (K.batchGoal N A) σ ρ) → K.BatchSound N H A :=
  fun start opens bare form none plain => Program.argues start bound (fun t => by rw [none]; rfl) opens bare form (by simpa [batchGoal, Props.names, Props.add, Debt.names] using plain)
end Key
end Readable
