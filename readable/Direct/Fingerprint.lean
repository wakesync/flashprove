-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The fingerprint is sound. -/
import Direct.FingerprintDraw
import Direct.FingerprintWords
import Direct.BinaryClaim
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting] {μ μ' μ'' : Meanings} {Ω : Hashes} {θ : Tabs F} {b b' b'' : Binary.V} {q : QueryState.V} {i : IndexState.V} {o o' o'' : Oracles.V}
  {s s' s'' : State} {f : Fingerprint.V} {sheet : Sheet} {r : F}
local notation "c" => Setting.parameters.cards
theorem SecretV.Reads.isLinear {x : SecretV} (h : x.Reads) : x.Linear :=
  let ⟨_, e⟩ := h; ⟨fun _ _ => funext fun _ => by simp [e], fun _ _ => funext fun _ => by simp [e]⟩

/-! ## On O -/
theorem spec_addPolynomial {y x} : Spec (Sheet.addPolynomial.V sheet y x) μ o s 0 0 fun N _ o' _ => Quiet o o' ∧ N.Reads ∧ Even N.key := fun r fine => by
  delta Sheet.addPolynomial.V
  exact wp_bind (spec_addShared.use r fine fun N _ _ _ l f ⟨a, b, d, _⟩ h => wp_pure ⟨_, l, f, ⟨a, (SecretV.reads_of_id b).part _ _, d⟩, h⟩)
theorem spec_layNumbers : Spec (Fingerprint.layNumbers.V f sheet) μ o s 0 0 fun f' _ o' _ =>
    f' = { f with N := f'.N, parities := f'.parities, halves := f'.halves } ∧ f'.Placed o' := fun r fine => by
  delta Fingerprint.layNumbers.V; wp_steps
  rename_i sizes; have narrow := (of_decide_eq_true sizes).2.2
  refine spec_addPolynomial.use r fine fun N _ _ _ l₁ f₁ ⟨_, rN, eN⟩ h₁ => ?_
  wp_steps; refine spec_add_stops.use r f₁ fun π _ _ _ l₂ f₂ ⟨sπ, _, _, rπ, eπ, _⟩ h₂ => ?_
  wp_steps; refine spec_add.use r f₂ fun h _ _ _ l₃ f₃ ⟨_, _, rh, eh, named, _, shape, _⟩ h₃ => ?_
  wp_steps; refine (spec_bound (SecretV.Reads.isLinear rh) eh named).use r f₃ fun _ _ _ _ l₄ f₄ ⟨_, _, e⟩ h₄ => ?_
  have wide : f.width = reducedWidth 6 384 (128 ^ 5 * 32 * c * (f.tables.map fun t => Table.places.V t.toTable * Table.rows.V t.toTable).sum) := by
    rw [Fingerprint.V.width, Fingerprint.V.slabs, List.map_map]; rfl
  exact wp_pure ⟨_, later_trans (later_trans (later_trans l₁ l₂) l₃) l₄, f₄, ⟨rfl, ⟨⟨rN, ⟨rπ, sπ⟩, rh⟩, ⟨eN, eπ, eh⟩, shape, wide.trans_le narrow⟩,
    _, e ▸ List.mem_append_right _ (.head _), rfl, wide.symm⟩, fun z => h₁ (h₂ (h₃ (h₄ z).1).1).1⟩
/-- θ has the words in the place of the table. -/
def InWords (t : Table.V) (w : Words) (μ : Meanings) (θ : Tabs F) : Prop := ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ row < Table.rows.V t, ∀ lane < 32,
  t.slab.entry θ card j1 a 0 row lane = μ w.key [card, t.A * j1 + a, 32 * row + lane]
theorem spec_wordClaims {w : Words} {t : Table.V} (sized : f.Sized) (reads : f.Reads) (one : f.tables.map (·.toTable) = [t]) (flat : t.J2 = 1)
    (wide : w.width = Table.rows.V t * 32) (is : InWords t w μ θ) :
    Spec (Fingerprint.wordClaims.V f w) μ o s 0 0 (fun _ μ' _ _ => μ' = μ ∧ c ∣ 128) fun _ _ => f.Tested μ θ := fun r fine => by
  delta Fingerprint.wordClaims.V
  wp_use Fingerprint.V.wp_test μ θ fine.state.1 sized reads (o.worth μ + r) _
  rintro out s₁ ⟨dvd, tables, shape, δ, g, sound, -⟩
  obtain ⟨x, rfl, rfl⟩ := List.map_eq_singleton_iff.1 (tables.trans one)
  obtain ⟨f₁, l₁⟩ := fine_gains fine g
  simp only [List.forIn_cons, List.forIn_nil, shape x (.head _)]; wp_step
  refine (spec_claimWords (onCard := none) (fun _ => rfl) nofun rfl).use r f₁ fun _ _ _ _ l₂ f₂ ⟨e, _⟩ h₂ => ?_
  wp_step
  refine ⟨_, later_trans l₁ l₂, f₂, ⟨e, dvd⟩, fun z => ?_⟩
  obtain ⟨zero, owes⟩ := (holds_gains fine g).1 (h₂ z).1
  refine (sound strictly ?_).imp_left fun a => ⟨by linear_combination a, owes⟩
  rw [← zero, List.map_singleton, List.sum_singleton, Owed.value, ← x.1.slab.weigh_words flat _ _ _ _ (X := (μ w.key [·, ·, ·])) is, wide]
  simp only [Option.elim, mul_one, add_assoc, add_comm (δ μ)]; rfl

/-! ## On B -/
theorem ClaimMoves.wp_lay {R R' Ω' Q} (h : ClaimMoves μ Ω b o s r R μ' Ω' b' o' s' R') (go : ∀ f' μ'' b'' o'' s'', ClaimMoves μ Ω b o s r R μ'' Ω' b'' o'' s'' R' →
    b''.hashed = b'.hashed → f' = { f with N := f'.N, parities := f'.parities, halves := f'.halves } → f'.Placed o'' → Q f' (b'', q, i, o'', s'')) :
    wp (Fingerprint.lay.V f sheet) (b', q, i, o', s') Q := by
  delta Fingerprint.lay.V; wp_step
  exact h.spec spec_layNumbers fun f' _ _ _ g ⟨e, placed⟩ => wp_bind (g.wp_holdToEnd fun _ g quiet =>
    wp_pure (go _ _ _ _ _ g rfl e ⟨placed.1, quiet.2.2.2.1 ▸ placed.2⟩))
theorem ClaimMoves.gains {R R' Ω'} (h : ClaimMoves μ Ω b o s r R μ' Ω' b' o' s' R') (g : Gains s' s'' 0) : ClaimMoves μ Ω b o s r R μ' Ω' b' o' s'' R' :=
  h.closes ⟨g, h.ok.gains g, .refl, id, id⟩
theorem spec_layRootC {x last} : SpecB (layRootC.V x sheet last) μ Ω b q o s fun y _ Ω' b' o' _ => Ω' = Ω ∧ b'.hashed = b.hashed ∧
    Option.Rel (fun f f' => f' = { f with N := f'.N, parities := f'.parities, halves := f'.halves } ∧ f'.Placed o') x y := fun i r fine ok => by
  delta layRootC.V
  refine wp_then (P := fun y p => ∃ μ' b' o' s', p = (b', q, i, o', s') ∧ ClaimMoves μ Ω b o s r 0 μ' Ω b' o' s' 0 ∧ b'.hashed = b.hashed ∧
    Option.Rel (fun f f' => f' = { f with N := f'.N, parities := f'.parities, halves := f'.halves } ∧ f'.Placed o') x y)
    (wp_optionMapM (fun e => ⟨_, _, _, _, rfl, .refl fine ok, rfl, by rw [e]; exact .none⟩) fun f e =>
      (ClaimMoves.refl fine ok).wp_lay fun _ _ _ _ _ g a b d => ⟨_, _, _, _, rfl, g, a, by rw [e]; exact .some ⟨b, d⟩⟩) ?_
  rintro y _ ⟨μ', b', o', s', rfl, g, same, rel⟩
  wp_steps
  refine wp_ite (fun _ => wp_bind (g.wp_addMasksE fun _ _ _ _ g e => ?_)) fun _ => ?_ <;> wp_steps
  · refine ⟨_, _, _, _, _, rfl, ClaimMoves.done { g with ok := { g.ok with } } ⟨rfl, same, ?_⟩⟩
    rcases rel with ⟨a, p⟩ | _; exacts [.some ⟨a, p.1, e ▸ p.2⟩, .none]
  · exact ⟨_, _, _, _, _, rfl, g.done ⟨rfl, same, rel⟩⟩
theorem wp_claimOnRowsCoded {θ' plainly} (r) (fine : o.Fine μ s) (ok : b.Fine Ω s) (drawn : f.Drawn Ω θ' b plainly) (placed : f.Placed o)
    (pointed : f.Pointed μ Ω θ' b s) (roomy : f.Roomy) (codes : f.Codes θ θ') :
    wp (Fingerprint.claimOnRows.V f) (b, q, i, o, s) fun out p => ∃ μ' b' s', p = (b', q, i, o, s') ∧ (∃ δ, Gains s s' δ) ∧ Keeps μ s μ' s' ∧
      (∀ key, Even key → μ' key = μ key) ∧ o.Fine μ' s' ∧ b'.Fine Ω s' ∧ b.Later Ω b' Ω ∧ out.map (·.1) = f.tables.map (·.toTable) ∧
      (∀ x ∈ out, x.2.New x.1 s s' ∧ x.2.Read μ' θ) ∧ (out.map (·.2.z.key)).Nodup ∧ (o.Holds μ' s' r ∧ b'.Debts μ' Ω →
        o.Holds μ s r ∧ b.Debts μ Ω ∧ ((∀ t ∈ f.slabs, t.Bits c θ') → ∀ t ∈ f.tables, t.Agrees Ω θ')) := by
  delta Fingerprint.claimOnRows.V
  refine wp_then (wp_weighWords drawn.1) ?_
  rintro - _ ⟨b', rfl, weighed⟩
  wp_use Fingerprint.V.wp_rowClaimsCoded μ fine.state.1 drawn.1.sized roomy placed.1.reads codes (o.worth μ + r)
  rintro out s' ⟨dvd, tables, new, apart, ⟨δ, g⟩, ⟨μ', keeps, even, read, sound⟩, -⟩
  obtain ⟨f', worth, owes⟩ := stable fine g.fine g.pending (count_le fine g.keeps) fun key e _ => even key e
  obtain ⟨ok', later⟩ := weighed.fine ok placed.1 pointed.1
  obtain ⟨ok'', debts⟩ := Binary.V.stable ok' fun key _ => keeps key
  refine ⟨μ', b', s', rfl, ⟨δ, g⟩, keeps, even, f', ok'', later, tables, fun x m => ⟨new x m, read x m⟩, apart, fun ⟨a, d⟩ => ?_⟩
  obtain ⟨zero, tested⟩ := sound strictly (by rw [← a.1, worth, add_assoc])
  exact ⟨⟨by rw [← zero, add_assoc], owes.1 a.2⟩, Fingerprint.V.agrees drawn placed pointed weighed dvd (owes.1 a.2) tested (debts.1 d)⟩
theorem wp_claimOnRows (r) (fine : o.Fine μ s) (ok : b.Fine Ω s) (drawn : f.Drawn Ω θ b) (placed : f.Placed o) (pointed : f.Pointed μ Ω θ b s) :
    wp (Fingerprint.claimOnRows.V f) (b, q, i, o, s) fun out p => ∃ μ' b' s', p = (b', q, i, o, s') ∧ (∃ δ, Gains s s' δ) ∧ Keeps μ s μ' s' ∧
      (∀ key, Even key → μ' key = μ key) ∧ o.Fine μ' s' ∧ b'.Fine Ω s' ∧ b.Later Ω b' Ω ∧ out.map (·.1) = f.tables.map (·.toTable) ∧
      (∀ x ∈ out, x.2.New x.1 s s' ∧ x.2.Read μ' θ) ∧ (out.map (·.2.z.key)).Nodup ∧ (o.Holds μ' s' r ∧ b'.Debts μ' Ω →
        o.Holds μ s r ∧ b.Debts μ Ω ∧ ((∀ t ∈ f.slabs, t.Bits c θ) → ∀ t ∈ f.tables, t.Agrees Ω θ)) :=
  wp_claimOnRowsCoded r fine ok drawn placed pointed drawn.1.sized.roomy (drawn.1.sized.codes θ)
theorem spec_lastFingerprint {y : Copy.V} {z : Queries.V} {stage} {w : Words} (good : z.Ok) (of : y.Of z.toFolded.tables z.g stage)
    (at' : q.queries[stage]! = z) (fixed : s.Fixed w.key) (wide : w.width = Table.rows.V y.whole * 32) (is : InWords y.whole w μ θ) (bare : y.forms = []) :
    SpecB (lastFingerprint.V y w) μ Ω b q o s (fun _ _ Ω' b' _ _ => Ω' = Ω ∧ b'.hashed = b.hashed) (y.whole.slab.Bits c θ → Printing y z θ Ω) :=
  fun i r fine ok => by
  delta lastFingerprint.V; wp_step
  refine (ClaimMoves.refl (r := r) (R := 0) fine ok).spec spec_newSheet fun _ μ₁ _ _ p _ => ?_
  have plain : Uncoded [(y.whole, y.queried)] := List.forall_mem_singleton.2 ⟨of.whole.2.2.2.1, fun d m => (of.coded d m).1.trans bare⟩
  wp_use wp_drawPolynomials plain Ω θ
  rintro f _ ⟨⟨u, v, rfl⟩, from', formed, tells⟩
  refine wp_bind ((p.gains ((Gains.refl p.fine.state.1).to_at u v)).wp_lay fun f₃ μ₃ b₃ _ _ p hashed e₃ placed => ?_)
  wp_step; refine p.spec spec_commit fun _ μ₄ o₄ s₄ p ⟨quiet, _⟩ => ?_
  wp_use wp_printPoint p.fine.state.1 μ₄ Ω θ b₃
  rintro f₅ s₅ ⟨g₅, e₅, fixed₅, points⟩
  replace p := p.gains g₅
  have drawn : f₅.Drawn Ω θ b₃ := by
    rw [e₅, e₃, Fingerprint.V.Drawn, hashed]; exact ⟨{ formed with sized := { formed.sized with } }, tells strictly⟩
  replace placed : f₅.Placed o₄ := by rw [e₅]; exact ⟨{ placed.1 with }, quiet.2.2.2.1 ▸ placed.2⟩
  replace from' : f₅.Of q [(y.whole, y.queried)] := by rw [e₅, e₃]; exact from'
  obtain ⟨t, one, e⟩ := List.map_eq_singleton_iff.1 from'
  have e := Prod.mk.inj e; dsimp only at e
  refine wp_then (wp_weighWords drawn.1) ?_
  rintro - _ ⟨b₆, rfl, weighed⟩
  obtain ⟨ok₆, -⟩ := weighed.fine p.ok placed.1 fixed₅
  have same : b₆.hashed = b.hashed := by rw [weighed.same]; exact hashed
  wp_step
  refine (spec_wordClaims (θ := θ) drawn.1.sized placed.1.reads (by rw [one, ← e.1]; rfl) of.whole.1 wide
    (by unfold InWords; rwa [(p.later.keeps _ fixed).2])).use r p.fine fun _ _ _ _ l₇ f₇ ⟨e₇, dvd⟩ h₇ => ?_
  subst e₇
  refine ⟨_, Ω, b₆, _, _, rfl, later_trans p.later l₇, fun _ m => ⟨same ▸ m, rfl⟩, f₇, (Binary.V.stable ok₆ fun key _ => l₇.keeps key).1, ⟨rfl, same⟩,
    fun ⟨a, d⟩ => ?_⟩
  obtain ⟨a, tested⟩ := h₇ (by simpa using a)
  obtain ⟨d, agree⟩ := Fingerprint.V.agrees drawn placed ⟨fixed₅, points strictly⟩ weighed dvd a.2 tested d
  refine and_assoc.1 ⟨((p.done trivial).2.2.2.2.2 ⟨by simpa using a, d⟩).imp_right (·.1), fun bits => ?_⟩
  replace bits : t.slab.Bits c θ := by rw [← e.1] at bits; exact bits
  have m : t ∈ f₅.tables := one ▸ .head _
  exact agrees_copy drawn.1 m e good of at' bits (agree (by rw [Fingerprint.V.slabs, one]; exact List.forall_mem_singleton.2 bits) t m)
end Readable.Direct
