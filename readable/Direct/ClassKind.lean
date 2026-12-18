-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the batch of a class needs of its layout and its function. -/
import Prover.Readers
import Direct.Twins.ClassBatch
import Direct.TilesLay
import Direct.Paging
import Direct.Sane
import Direct.Floor
noncomputable section
namespace Readable.Menu.Class
open KL KL.Spec KL.Bridge Direct Roll Model List
local notation "Values" => List ℕ → Direct.F
variable (K : Class) (Y : Shapes) (L : Bridge.Setup) (Format : Tensors → Prop)
def rows : Axes := let _ := K.ends; if K.chunks > 0 then card :: position else position
abbrev trees : List Readable.Tree := (K.once.laid Y).2.1
def stock : List (List Shape) := Y.map (·.2) ++ [@guardOracle K.ends]
variable [Setting]
def Sets : Prop := K.cards = 8 ∧ ∃ p, Setting.parameters = K.with p ∧ p.cards = 8
/-- The rows of a model of the class, whose words are the setting's. -/
def Member (u : Values) : Prop := (Format (weightsAt L u) ∧ Tidy L.tidy u) ∧ wordsV = K.wordsIn Y u
variable [Booked]
/-- **Such rows have the tensors of the rules.** -/
structure Lodges : Prop where
  sane : ∀ u, K.Member Y L Format u → Sane ∧ Paging ∧ ∀ T ∈ K.trees Y, ∀ x ∈ T.areas, x.Padded
  worded : ∀ u, K.Member Y L Format u → ∀ W : Spec.World, W.weights = weightsAt L u → Booked.worded W
  shaped : ∀ oracles r n, Filed (K.stock Y) oracles r n → Shaped r
  lodged : ∀ oracles guard r n u g θ, Filed (K.stock Y) (oracles ++ [guard]) r n → (∀ o ∈ oracles, o < guard) → K.Member Y L Format u →
    @InTrees _ K.ends (oracles.zip (K.trees Y)) guard u g θ → Lodged r (guard + 1) (weightsAt L u) (guardAt L g) θ
variable (recv : Receiving) (b : Branch) (vowed : Rules)
def Seats (Q : Seating.V) (scans : Hybrid.Bounds) (P : (Output.V → Prop) → (Output.V → Tabs Direct.F → Arrays → Prop) → Rules → Prop) : Prop :=
  let _ := K.ends; Q.Like K.names K.rows recv ∧ KeepsValue (@Hybrid.scanWays.V _ (K.outline allChannels) scans) ∧
    ∃ G T promised, Hears Q G T ∧ (∀ W, vowed.Hold W → promised.Hold W) ∧ P G T promised
def Under (channels : Axes) (B : Hybrid.Bounds) : Prop := (∀ s ∈ (K.stock Y).flatten, Fitted (s.rows ++ s.columns)) ∧
  Makes (function.V K (K.outline channels) K.reach B) fun z => K.Seats recv vowed z.2.2.1 z.2.2.2 fun G T promised =>
    ∀ oracles, ClassSchedulesBy G T b promised (@schedule.V _ (K.outline channels) B z.1 z.2.2.1 z.2.1 oracles)
/-- **The function's stages are the rules of b.** -/
def Functions : Prop := Makes (bounds.V K) fun y => y.2.2 = Y → K.Under Y recv b vowed y.1 y.2.1
/-- What the stages need of their plan. -/
structure Plans (G T promised) (x : Plan.V) (n : ℕ) (r : Relation.V) (m : ℕ) (l : Log) : Prop where
  (filed : Filed (K.stock Y) (x.oracles ++ [x.guard]) r m) (low : ∀ o ∈ x.oracles, o < x.guard) (room : x.guard < n)
  (renders : Renders b promised G T r m l x.stages) (below : ∀ y ∈ closings x.stages, y.id < n)
  (roots : ∀ t ∈ x.roots.flatten, ∃ y ∈ closings x.stages, y.toGrid.table.base = t.base) (fine : ∀ T ∈ K.trees Y, T.Fine)
  words : (K.once.laid Y).2.2.Holds 8 (2 ^ 25) K.share (8 * (K.once.laid Y).1.rows.sum)
variable {K Y L Format recv b vowed}
omit [Setting] [Booked] in
theorem share_once : K.once.share = K.share := by obtain ⟨_, _, _, _, _, _, _ | n, _⟩ := K; exacts [rfl, by rw [once, show min (n + 1) 1 = 1 by omega]; rfl]
omit [Booked] in
theorem Sets.laid (s : K.Sets) : @laidClass (K.outline allChannels) Setting.parameters Y = K.once.laid Y := by
  obtain ⟨c, p, e, d⟩ := s
  rw [e, Class.laid, Class.with, Class.with, share_once]; simp only [laidClass, frameOf, batchParameters, once, d, c]; rfl
omit [Booked] in
theorem tensor_congr {T : Readable.Tree} {u v : Values} (e : ∀ a b, u [a, b] = v [a, b]) : T.tensor u = T.tensor v := by
  unfold Tree.tensor Tree.entry Tiles.tile Tiles.cell; simp only [e]
theorem Plans.tensors {G T promised x n r m l u g} (P : K.Plans Y b G T promised x n r m l) :
    ∃ θ, @InTrees _ K.ends (x.oracles.zip (K.trees Y)) x.guard u g θ := by
  refine ⟨fun i => if i = x.guard then @guardTensors K.ends g else ((K.trees Y)[x.oracles.idxOf i]?).elim 0 (·.tensor u), fun q m => ?_, if_pos rfl⟩
  obtain ⟨i, lt, rfl⟩ := getElem_of_mem m; rw [length_zip, lt_min_iff] at lt
  simp [(P.low _ (getElem_mem lt.1)).ne, P.filed.ids.1.of_append_left.idxOf_getElem, lt]
omit [Booked] in
theorem gives_declared {Q : Axes → Hybrid.Bounds → Prop} (f : Makes (bounds.V K) fun y => y.2.2 = Y →
    (∀ s ∈ (Y.map (·.2)).flatten, Fitted (s.rows ++ s.columns)) ∧ Q y.1 y.2.1) (n) : Direct.Gives (declared.V K Y) n fun y m =>
      Filed (Y.map (·.2)) y.2.2.1 y.2.2.2 m ∧ @Direct.Lays _ (K.outline allChannels) Y ∧ Q y.1 y.2.1 := by
  refine (f n).bind fun y _ _ h => Direct.Gives.require.bind fun _ _ _ e => ?_
  replace h := h (of_decide_eq_true e)
  refine .bind (.bind (makes_layClass (M := K.outline allChannels) _) fun _ _ _ p => .pure (Q := fun _ _ => @Direct.Lays _ (K.outline allChannels) Y) p.2) fun _ k _ lays => ?_
  have := gives_filed' (width := 512) h.1 (⟨⟨rfl, rfl, rfl⟩, rfl, .nil, ⟨.nil, rfl, nofun⟩, nofun⟩ : Filed [] [] ⟨[], #[], [], [], []⟩ k)
  rw [mapM_map] at this; exact this.bind fun _ _ _ p => .pure ⟨p, lays, h.2⟩
omit [Booked] in
theorem gives_run {α β} {m : RV α} {f : α → V β} {r n Q R} (h : Direct.Gives (m r) n Q) (g : ∀ y k, n ≤ k → Q y k → Direct.Gives (f y.1) k R) :
    Direct.Gives (m.run' r >>= f) n R := (h.bind (f := fun y => f y.1) g :)
theorem gives_plan (s : K.Sets) (f : K.Functions Y recv b vowed) (shaped : ∀ oracles r n, Filed (K.stock Y) oracles r n → Shaped r) (n) :
    Direct.Gives (plan.V K Y) n fun x n' => K.Seats recv vowed x.seating x.scans fun G T promised => ∃ r m l, K.Plans Y b G T promised x n' r m l := by
  unfold plan.V; have _ := K.ends
  refine (gives_declared (f.mono fun _ h e => ⟨fun s m => (h e).1 s (by rw [stock, flatten_append]; exact mem_append_left _ m), h e⟩) n).bind ?_
  rintro y m - ⟨filed, lays, fit, h⟩; refine (h m).bind ?_
  rintro z m' le ⟨like, keeps, G, T, promised, hears, more, sched⟩
  refine (filed.declare le fun s m => fit s (by simp [stock, m])).bind fun ⟨guard, r⟩ k _ ⟨new, filed'⟩ => ?_
  have := sched (y.2.2.1.insertIdx 2 guard) r k ⟨filed'.plain.1, filed'.plain.2.1⟩ (shaped _ _ _ filed') fun a u i v => filed'.ids.2.2 i (filed'.reads a u i v)
  refine gives_run this fun w n' le' ⟨l, steps, R, _, roots⟩ => .pure ⟨like, keeps, G, T, promised, hears, more,
    r, k, l, filed', fun o u => ((filed.ids.2.2 o u).trans_le le).trans_le new, (filed'.ids.2.2 _ (by simp)).trans_le le', R, R.below steps, fun t u => ?_,
    fun T u => (lays.1 T (s.laid ▸ u)).1, ?_⟩
  · obtain ⟨_, _, E, S, -⟩ := R; obtain ⟨_, _, a, c⟩ := roots t u; exact S.taken.1 ▸ E.hashed a t c
  · have := lays.2.2; obtain ⟨-, p, e, c⟩ := id s; rwa [s.laid, e, show (K.with p).cards = 8 from c] at this
end Menu.Class
/-- **A class's batch runs the job's rules.** -/
def ClassKind (K : Menu.Class) (Y : Menu.Shapes) (recv : Receiving) (L : KL.Bridge.Setup) (J : Roll.Job) : Prop := ∀ [Direct.Setting], K.Sets →
  ∃ _ : Direct.Booked, K.Lodges Y L J.b.Format ∧ ∀ u, K.Member Y L J.b.Format u → ∀ m, Direct.Setting.layout = J.lay m →
    K.Functions Y recv { J.b with data := J.b.data ++ J.E m } J.H.promised
end Readable
