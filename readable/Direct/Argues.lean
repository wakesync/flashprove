-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From steps that enforce a goal to what KL asks of a schedule. -/
import Direct.Enforced
import Direct.Papers
import Direct.Opens
import KL.Any
import KL.IndexNamed
noncomputable section
namespace Readable
open KL Function FlashProve FlashProve.Compiler Direct
variable {G G' : Ground prime} {cfg : Config} {data : Leaves F} {clients : List (Leaves F)} {K : Leaves F → Coins F → Prop} {h : Hidden} {n rows : ℕ}
theorem copy_val {p} [Big p] (σ : Leaves (ZMod p)) (ρ a s r x y) : sumT σ (envAt [⟨s, 2⟩, ⟨r, 1⟩] [x, y]) [one (leaf a [⟨s, 2⟩, ⟨r, 1⟩])] ρ = σ a [x, y] := by
  simp [sumT, Term.val, sumOver, prodF, Head.val, leaf, var, Aff.val, envAt, KL.one]
theorem opened_index {id M s i r} : opened (i + 1) (r + 1) (.query id indexWord M s i r) = [.define indexColumns [⟨s, 2⟩, ⟨r, 1⟩] [⟨1, [⟨i, 0⟩], [leaf M [⟨s, 2⟩, ⟨i, 0⟩], leaf indexWord [⟨i, 0⟩, ⟨r, 1⟩]]⟩],
  .define id [⟨s, 2⟩, ⟨r, 1⟩] [one (leaf indexColumns [⟨s, 2⟩, ⟨r, 1⟩])]] := rfl
theorem charged_risk {w} {r : ℚ≥0} (free : charged w = 0) : charged (.charge r.num r.den :: w) = r := by
  rw [← List.singleton_append, charged_append, free, charged_one, add_zero, NNRat.num_div_den]
theorem make_flat {p} [Big p] {G : Ground p} (G') {made : List (ℕ × ℕ × Made)} (flat : ∀ q ∈ made, ¬q.2.2 matches .matrix ..) (raw σ) : make G raw made σ = make G' raw made σ := funext fun i => by
  unfold make; cases e : made.lookup i; rfl
  exact Bridge.val_congr fun _ _ _ u => absurd (by rw [u]) (flat (i, _) (mem_of_lookup e))
theorem arguedTo_steps (free : ∀ t, charged (h.watch t) = 0) : ∀ {l ts made} {z : KL.State} {D σ₀ σ ρ}, Opens n rows l ts made → (∀ t ∈ ts, ∀ q ∈ t.made.toList, ¬q.2.2 matches .matrix ..) →
    (∀ id a s c, .ghost id (.such a s c) ∈ l → c = []) → (∀ q ∈ made, q.2.2.facts q.1 ⊆ z.sure) → D ⊆ {i | i ∈ z.ids} → D.EqOn σ σ₀ →
    Enforced G' K l ts z.now D σ₀ ρ → ArguedTo G cfg data clients (fun _ => K) (movesFrom h (l.flatMap (opened n rows)) ts) z σ ρ := by
  intro l; induction l with
  | nil => exact fun _ _ _ _ _ e k => by unfold Enforced at k; unfold movesFrom; exact k _ e
  | cons x l ih =>
    intro ts made z D σ₀ σ ρ o flat none hot sub e k
    replace ih {ts made z D σ₀ σ ρ} a b := @ih ts made z D σ₀ σ ρ a b fun _ _ _ _ m => none _ _ _ _ (.tail _ m)
    have ins {id shape} {z : KL.State} : insert id {i | i ∈ z.ids} ⊆ {i | i ∈ ((id, shape) :: z.fixed).map (·.1)} := fun i m => List.mem_cons.2 m
    cases x
    case draw =>
      obtain _ | ⟨t, ts⟩ := ts; · cases o
      simp only [Opens, Enforced] at o k; simp only [List.flatMap_cons, opened, List.singleton_append, movesFrom, Toss.move, ArguedTo]
      intro z' s _; cases step_cases s with | draw _ _ apart new =>
      simp only [charged_risk (free t), make_flat (G := G) G' (flat t (.head _))]
      refine (Pr_mono fun raw => mt (ih o (fun t m => flat t (.tail _ m)) (fun q m => ?_) ?_ (Set.eqOn_refl ..))).trans (k _ sub _ e apart (List.forall_mem_map.2 fun q m => (new q m).1))
      · exact (List.mem_append.1 m).elim (fun m f a => List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨q, m, a⟩))) fun m => List.subset_append_of_subset_right _ (hot q m)
      · exact fun i m => by rw [Set.mem_setOf, KL.State.ids, List.map_append, List.map_map]; exact List.mem_append.2 m.symm
    case send | commit =>
      simp only [Opens, Enforced] at o k; simp only [List.flatMap_cons, opened, List.singleton_append, movesFrom]
      intro z' s _ x; cases step_cases s; exact ih o flat hot ins (Set.eqOn_refl ..) (k _ sub _ e ‹_› x)
    case define =>
      simp only [Opens, Enforced] at o k; simp only [List.flatMap_cons, opened, List.singleton_append, movesFrom]
      intro z' s _; cases step_cases s; exact ih o flat hot ins (Set.eqOn_refl ..) (k _ sub _ e ‹_›).choose_spec
    case ghost id g =>
      simp only [Opens] at o; simp only [List.flatMap_cons, opened, List.singleton_append]
      by_cases c : ∃ a s, g = .such a s []
      · obtain ⟨_, _, rfl⟩ := c; simp only [movesFrom, Enforced] at k ⊢
        intro z' s _; cases step_cases s with | ghost q new =>
        cases q; obtain ⟨x, k⟩ := k _ sub _ e new
        exact ⟨_, .inr ⟨_, _, x, rfl, rfl⟩, ih o flat (fun q m => List.subset_cons_of_subset _ (hot q m)) ins (Set.eqOn_refl ..) k⟩
      rw [movesFrom]; swap; · exact fun _ _ e => c ⟨_, _, e⟩
      have v x : Step.value σ ρ x (.ghost id g) = g.val σ := by cases g <;> first | rfl | (cases none _ _ _ _ (.head _); exact absurd ⟨_, _, rfl⟩ c)
      intro z' s _; cases step_cases s with | ghost q new =>
      cases q; exact ⟨_, .inl rfl, ih o flat (fun q m => List.subset_cons_of_subset _ (hot q m)) ins (Set.eqOn_refl ..) (by obtain ⟨_, k⟩ := k _ sub _ e new; rwa [v] at k)⟩
    case query id f M s i r =>
      simp only [Opens, Enforced] at o k; rw [List.flatMap_cons]
      by_cases c : f = indexWord; swap
      · simp only [opened_other c, List.singleton_append, movesFrom]
        intro z' s _; cases step_cases s; exact ih o.2 flat hot ins (Set.eqOn_refl ..) (k _ sub _ e ‹_›).choose_spec
      obtain ⟨rfl, rfl, _, m⟩ := o.1 c; subst c
      simp only [opened_index, List.cons_append, List.nil_append, movesFrom]
      intro z' u t; cases step_cases u with | define new clean =>
      intro z' u _; cases step_cases u with | define new' =>
      have one : oneHotF (σ M) (s + 1) (i + 1) := t.facts _ (List.mem_append_left _ (hot _ m (.head _)))
      have ne : M ≠ indexColumns := fun e => new (e ▸ (clean M (by simp [ids, leaf, Head.ids])).1)
      refine ih o.2 flat hot ins ?_ (k _ (sub.trans fun i m => .tail _ m) (update σ indexColumns (Step.value σ ρ 0 (.query id indexWord M s i r))) (fun j m => (update_of_ne (show j ≠ indexColumns by rintro rfl; exact new (sub m)) ..).trans (e m)) new').choose_spec
      simp only [act, Step.value, update_of_ne ne, update_of_ne (show indexWord ≠ indexColumns by decide)]
      rw [Public.picked_val (by simp) one]
      refine fun j _ => congrFun (congrArg _ (clip_congr fun l m => ?_)) j
      obtain ⟨x, hx, y, hy, rfl⟩ := In.two m
      exact (copy_val ..).trans (by rw [update_self]; exact clip_in _ m)
/-- The leaves with these picked. -/
def picked : List (ℕ × List ℕ) → (x σ : Leaves F) → Leaves F
  | [], _, σ => σ
  | q :: l, x, σ => picked l x (update σ q.1 (clip q.2 (x q.1)))
theorem arguedTo_picks {x ρ} : ∀ {l z σ}, K (picked l x σ) ρ → ArguedTo G cfg data clients (fun _ => K) (pickMoves l) z σ ρ
  | [], _, _, k => k
  | _ :: _, _, _, k => fun _ _ _ => ⟨_, .inr ⟨_, _, _, rfl, rfl⟩, arguedTo_picks k⟩
variable (G cfg clients) in
/-- **The end**: with some picks, the checks give the goal at each holder. -/
def Gives (last : List (ℕ × List ℕ)) (checks : List Claim) (goal : Props) (σ : Leaves F) (ρ : Coins F) : Prop :=
  ∃ x, ∀ mine ∈ clients, (∀ c ∈ checks, c.check (withOwn cfg (picked last x σ) mine) ρ) → goal.Holds G (withOwn cfg (picked last x σ) mine) 0 0
theorem argues_of {P : Program} {z goal named luck seen} (p : cfg.p = prime) (quiet : Quiet z) (start : z.now = 0) (free : ∀ t, charged (h.watch t) = 0) (opens : P.Opens) (bare : P.Bare)
    (form : Scoped cfg (P.moves h) z P.checks named luck seen) (plain : goal.names = [])
    (sound : ∀ (G : Ground prime) data clients σ ρ, cfg.book.OneSetting G data → Holders cfg clients → Standing G cfg z data σ ρ →
      ∃ G', Enforced G' (Gives G cfg clients h.last P.checks goal) P.whole P.tosses 0 {i | i ∈ z.ids} σ ρ) : Argues cfg (trusting (P.moves h) goal P.checks) z := by
  intro q _ G data clients σ ρ e one _ many
  obtain rfl : prime = q := p.symm.trans e
  suffices Standing G cfg z data σ ρ → Argued G cfg data clients (trusting (P.moves h) goal P.checks) z σ ρ by
    revert this; cases trusting (P.moves h) goal P.checks; exacts [fun _ => trivial, fun k z' s t => k t z' s t]
  intro t
  obtain ⟨a, y, r, b, -⟩ := form
  obtain ⟨_, k⟩ := sound G data clients σ ρ one many t
  replace k := arguedTo_steps (G := G) (cfg := cfg) (data := data) (clients := clients) free opens.lines.2 bare.1 (fun _ _ _ _ m => bare.2 _ _ _ _ ((List.mem_append.1 m).resolve_left fun m => by
    have := opens.1; cases e : P.index <;> simp [e, Program.word, Program.answers] at m this; simpa using this _ m)) nofun subset_rfl (Set.eqOn_refl ..) (start ▸ k)
  rw [trusting, argued_append]
  refine ArguedTo.mono (K := fun _ σ ρ => ∀ mine ∈ clients, (∀ c ∈ P.checks, c.check (withOwn cfg σ mine) ρ) → goal.Holds G (withOwn cfg σ mine) 0 0) ?_ fun y' r' σ ρ k => ?_
  · rw [Program.moves, arguedTo_append, opens.lines.1]; exact k.mono fun _ _ _ _ ⟨_, k⟩ => arguedTo_picks k
  · cases Option.mem_unique r r'
    exact argued_end (run_plain a quiet r).1.2 fun _ mine m c => (Props.holds_nameless plain).2 (k mine m fun x u => (Claim.check_iff (b x u).1 (b x u).2.1).2 (c.1 x u))
end Readable
