-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover in the prime's stage. -/
import Chain.PrimeStage
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Chain
open Direct Finset Model
variable [Setting] [Unclassed]
local notation "c" => cardCount
theorem noted_all {α} {L : Ledger} {l : List α} {n : α → List Number} {Q : α → Hid → Integers → Prop} (h : ∀ q ∈ l, L.Noted (n q) (Q q))
    (reads : ∀ q z v v', (∀ y ∈ n q, ∀ i, InBox i [c, 8] → v' y i = v y i) → Q q z v → Q q z v') :
    L.Noted (l.flatMap n) fun z v => ∀ q ∈ l, Q q z v := by
  choose! v leafy has right using h
  have at' q (m : q ∈ l) y (u : y ∈ n q) z D μ (p : L.Allows z D μ) i (b : InBox i [c, 8]) : numbersOf μ y i = v q z y i := by
    rw [numbersOf, Number.at, has q m y u z D μ p i b, least_word ((right q m z p.path).1 ..)]
  refine ⟨fun z y i => if y ∈ l.flatMap n ∧ InBox i [c, 8] then numbersOf (L.mind.meanings z) y i else 0,
    fun z z' p p' e => funext₂ fun y i => ite_congr rfl (fun ⟨m, b⟩ => ?_) fun _ => rfl, fun y m z D μ p i b => ?_, fun z p => ⟨fun y i => ?_, fun q m =>
    reads q z _ _ (fun y u i b => (if_pos ⟨List.mem_flatMap_of_mem m u, b⟩).trans (at' q m y u _ _ _ (L.allows p) i b)) (right q m z p).2⟩⟩
  · obtain ⟨q, m, u⟩ := List.mem_flatMap.1 m; rw [at' q m y u _ _ _ (L.allows p) i b, at' q m y u _ _ _ (L.allows p') i b, leafy q m z z' p p' e]
  · obtain ⟨q, k, u⟩ := List.mem_flatMap.1 m; beta_reduce
    rw [if_pos ⟨m, b⟩, at' q k y u _ _ _ (L.allows p.path) i b]; exact has q k y u z D μ p i b
  · beta_reduce; split; swap; · simp
    obtain ⟨m, b⟩ := ‹_ ∧ _›; obtain ⟨q, m, u⟩ := List.mem_flatMap.1 m; rw [at' q m y u _ _ _ (L.allows p) i b]; exact (right q m z p).1 ..
variable [M : Far] {T : Tiling} {y : Folds.V} {P : Tabs Direct.F → Pairs} {held : List ℕ} {lo : ℕ → Prop} {s : Floats.V} {d : Descent.V}
theorem hp_primeStage (f : Framed) (cards : c = M.cards) (tiles : T.Tiles) (on : y.On P held) {A named a g} (h : Poised A lo named s d a g)
    (bits : ∀ i ∈ held, lo i ∧ ∀ z, a.L.path z → onlyBits (a.θ z) i = a.θ z i)
    (summed : ∀ q ∈ y.all.zipIdx, a.L.Noted q.1.2.words fun z => q.1.2.Summed (P (a.θ z)) q.2 (q.1.1.val (up [] (a.θ z)))) :
    hp A (primeStage.V T y held) (s, d, a.w) a.L fun x p L => ∃ ν g' s' l v, let b : Spot' := ⟨p.2.2, L, ν⟩
      p.1 = { s' with riders := l } ∧ p.2.1.commitments = d.commitments ∧ a.Far b ∧ Poised A lo named s' p.2.1 b g' v ∧ L.Lasting l v ∧
      y.all.length = layers ∧ x.Fine b.s ∧ ∀ z D μ, L.Allows z D μ → x.Right T (P (a.θ z)) μ := by
  let _ := A.judge; let _ := A.walk
  unfold primeStage.V; hp_step; rename_i u
  obtain ⟨len, none, -⟩ := of_decide_eq_true u; rw [List.isEmpty_iff] at none
  have F : Folded y P held := { on with framed := f, cards, length := len }
  have sheer i m := (h.low i (bits i m).1).2
  have pairs {z θ} (p : a.L.path z) (e : ∀ i < a.s.count, θ i = a.θ z i) : P (onlyBits θ) = P (a.θ z) :=
    on.pairs _ _ fun i m => (onlyBits_congr (θ := θ) (e i (sheer i m).1)).trans ((bits i m).2 z p)
  let _ := nothing; rw [show s = { s with riders := [] } by rw [← h.riders]]
  refine hp_mono (Poised.wide (x := ⟨[], [], [], [], [], [], [], [], [], _⟩) (named := []) (v := 0) (r := 0) (G := fun _ _ => True) (by simpa using h.rename none)
    (bare fun i m => m.elim (bits i · |>.1) (h.weights i)) ⟨nofun, nofun, nofun, rfl, nofun, nofun, nofun, nofun, fun _ _ => nofun⟩ nofun nofun
    Ledger.lasting_nil (fun _ _ _ _ => id) (fun b _ _ k => .pure ⟨b.ν, ⟨.refl k.1.toBase, .refl, rfl⟩, k, rfl, trivial⟩) (does_priming F tiles)
    fun b far => have up z p i m := (sheer i m).up (named := []) (x := z) far rfl p; kept_priming F (fun i m => ((sheer i m).far far).2.1)
      (fun z p i m => up z p i m ▸ bitwise_up i m) (fun _ => onlyBits_exactly ..) ?_) ?_
  · have := (noted_all summed fun q z v v' e k => .trans (sum_congr rfl fun i m => ?_) k).grown far.grown fun z v p k =>
      pairs (far.grown.le.path p) (far.tables · · z) ▸ on.summed (fun i m => (up z p i m).symm) k
    · rwa [← List.flatMap_map Prod.fst fun z : _ × Fold.V => z.2.words, List.zipIdx_map_fst] at this
    have k n (u : n ∈ q.1.2.words) : Direct.numberOf (fun l => (v' n l : Dya)) i = Direct.numberOf (R := Dya) (v n ·) i :=
      sum_congr rfl fun j b => by simp only [e n u _ (.cons (mem_range.1 m) (.cons (mem_range.1 b) .nil))]
    rw [k _ (.head _), k _ (.tail _ (.head _))]
  rintro ⟨_ | _, ⟨_, _ | ⟨late, cells⟩⟩, sheet, _ | ⟨U, _ | _⟩⟩ ⟨s', d', _, _, _, _, _, _⟩ L ⟨ν, g', θ, R, -, rest, carried⟩ <;> try exact fun _ _ => trivial
  obtain _ | ⟨⟨⟨entry, even, shape⟩, has⟩, -⟩ := R.further; have post := (R.late _ rfl).1
  obtain ⟨fit, ride⟩ := fit_onU F (b := cells.head!.2) ⟨entry, shape⟩
  have same {z} (p : L.path z) := pairs (R.far.grown.le.path p) (R.old · · z)
  obtain ⟨_, _, fine⟩ := rest.stands.1.sure.shape
  rw [Option.elim]; hp_step; refine hp_of (wp_fixed fine.state.1) fun _ u ⟨gain, fix⟩ => ?_
  have step := rest.stands.gains gain (fun _ _ _ => rfl) fun _ _ _ _ _ _ => (add_zero _).symm
  hp_use step.2.hold
  rintro _ ⟨o, _⟩ L ⟨rfl, rfl, step'⟩; have both := step.trans step'
  have at' z D μ (p : L.Allows z D μ) j (lt : j < page) := has z D μ p [j] (shape ▸ .cons lt .nil)
  unfold V.define; hp_step
  refine ⟨ν, g', s', [onU cells.head!.2 U], _, by rw [rest.riders]; rfl, R.same,
    R.far.trans both.1.far, (rest.step both.1 both.2 .refl rfl).rename (List.eq_nil_iff_forall_not_mem.2 fun z m => by simpa [none] using carried z m),
    ⟨⟨[U], by simpa using ⟨_, fit⟩, List.forall_mem_singleton.2 ⟨_, Ledger.Leafy.settled fun z z' p p' e => funext fun l => ?_, has⟩⟩, fun z D μ p _ => ?_⟩,
    len, ⟨⟨entry, even, shape, fix⟩, post.small⟩, fun z D μ p j lt => (at' z D μ p j lt).trans (same p.path ▸ folded_eq F tiles post j)⟩
  · refine (folded_eq (U := U) (sheet := sheet) F tiles post l[0]!).trans (.trans ?_ (folded_eq (U := U) (sheet := sheet) F tiles post l[0]!).symm)
    rw [same p, same p', on.pairs _ _ fun i m => ((sheer i m).2.1.mono R.far.grown.le) z z' p p' e]
  · rw [ride, sum_congr rfl fun j m => by rw [at' z D μ p j (mem_range.1 m)]]; exact (pending_eq F post).symm.trans (zero_add _).symm
end Readable.Chain
