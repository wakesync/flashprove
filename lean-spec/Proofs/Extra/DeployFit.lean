-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeployExist
import Proofs.Extra.EqualRun
import Proofs.Goals.ExtraTogether

/-! The secrets and labels of a deployment. -/

set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Extra.Deploy
open Statements Proofs.Front Proofs.Core Reading
variable {z : Whole} (r : Reading z)

theorem options {P Q : HolographicProtocol} (e : P = Q) (φ : HolographicProtocol → Type) (a : Option (φ P)) :
    ∃ b : Option (φ Q), b.isSome = a.isSome ∧ ∀ x ∈ a, ∃ y ∈ b, y ≍ x := by subst e; exact ⟨a, rfl, fun x m => ⟨x, m, .rfl⟩⟩
theorem halves {P Q : HolographicProtocol} (e : P = Q) {a : P.Secrets} {b : Q.Secrets} (k : a ≍ b) : a.1 ≍ b.1 ∧ a.2 ≍ b.2 := by subst e; cases k; exact ⟨.rfl, .rfl⟩
theorem maps {D} {I J : KeyedIOP D} (e : I = J) : (∀ a b, a ≍ b → I.weights a = J.weights b) ∧ ∀ a b, a ≍ b → I.safeguard a = J.safeguard b := by
  subst e; exact ⟨fun _ _ k => eq_of_heq k ▸ rfl, fun _ _ k => eq_of_heq k ▸ rfl⟩

theorem rows_eq {m n s m' n' s'} {M : Matrix (Fin m) (Fin n) Scalar} {M' : Matrix (Fin m') (Fin n') Scalar} (a : m = m') (b : n = n') (c : s = s') {u u' : List ℕ → Scalar}
    (e : within [n - 1, m + s - 1] (fun l => if l.getD 1 0 < m then arrayOf M l else u l) = within [n' - 1, m' + s' - 1] fun l => if l.getD 1 0 < m' then arrayOf M' l else u' l) : arrayOf M = arrayOf M' := by
  subst a b c
  funext l
  by_cases k : List.Forall₂ (· ≤ ·) l [n - 1, m - 1] ∧ l.getD 1 0 < m
  · have w : List.Forall₂ (· ≤ ·) l [n - 1, m + s - 1] := by
      obtain ⟨_ | ⟨x, _ | ⟨y, _ | _⟩⟩, -⟩ := k
      exact .cons x (.cons (by omega) .nil)
    simpa only [Statements.within, if_pos w, if_pos k.2] using congrFun e l
  · simp only [arrayOf, Statements.within]
    split; swap; · rfl
    rw [dif_neg fun c => k ⟨‹_›, c.1⟩, dif_neg fun c => k ⟨‹_›, c.1⟩]

theorem guards_eq {i j} (e : z.commitmentOf i true = z.commitmentOf j true) {T : Tables (r.V i)} {T' : Tables (r.V j)} {x y} (k : T.matrix x true = T'.matrix y true) :
    safeguardOf (r.V i) x.2 = safeguardOf (r.V j) y.2 := by
  have f := form_of (r.sharing.forms i j true e)
  have size : (r.T i).guard.code = (r.T j).guard.code ∧ (r.T i).guard.rows = (r.T j).guard.rows ∧ (r.T i).guard.tail = (r.T j).guard.tail ∧ (r.T i).index.spare = (r.T j).index.spare :=
    ⟨congrArg (·.1.1) f, congrArg (·.1.2.1) f, congrArg (·.1.2.2.1) f, congrArg (·.2.2) (Option.some.inj (congrArg (·.2) f))⟩
  have laid : ((r.V i).contents 0).layout.laid = ((r.V j).contents 0).layout.laid := by
    obtain rfl | ne := eq_or_ne i j; · rfl
    exact congrArg (·.1.layout.laid) (r.sharing.alike i j ne e).1
  rw [safeguardOf, safeguardOf, laid]
  exact congrArg _ (rows_eq (congrArg₂ (· - ·) size.2.1 size.2.2.2) (congrArg₂ (·.len - ·) size.1 size.2.2.1) size.2.2.2 (congrFun k []))

theorem free_eq {m n m' n'} (a : m = m') (b : n = n') : {_M : Matrix (Fin m) (Fin n) Scalar // True} = {_M : Matrix (Fin m') (Fin n') Scalar // True} ∧
    ∀ (x : {_M : Matrix (Fin m) (Fin n) Scalar // True}) (y : {_M : Matrix (Fin m') (Fin n') Scalar // True}), x ≍ y → arrayOf x.1 = arrayOf y.1 := by
  subst a b; exact ⟨rfl, fun _ _ k => eq_of_heq k ▸ rfl⟩
theorem masters_eq (f : r.Fill) (e) : (r.E e).iop.Safeguard = (r.E (z.committing (z.referenceOf e))).iop.Safeguard ∧
    ∀ (x : (r.E e).iop.Safeguard) (y : (r.E (z.committing (z.referenceOf e))).iop.Safeguard), x ≍ y → arrayOf x.1 = arrayOf y.1 :=
  have k := (f.consistent.1 e _ (r.tying.1 (z.referenceOf e)).symm).1
  free_eq (congrArg (·.rows) k) (congrArg (fun h => h.code.len - h.tail) k)
theorem served_at {D} {I J : KeyedIOP D} (e : I = J) {d} {y : I.iop.Secrets} (k : ∃ S, y ∈ S ∧ (I.provers d S).Nonempty) : ∃ y' : J.iop.Secrets, y'.2 ≍ y.2 ∧ J.weights y'.1 = I.weights y.1 ∧ ∃ S, y' ∈ S ∧ (J.provers d S).Nonempty := by
  subst e; exact ⟨y, .rfl, rfl, k⟩

theorem opened {secrets Fits x} (some : (flashProveSystemTranslator.provers z secrets Fits).Nonempty) (m : x ∈ secrets) : ∃ (own : ∀ i, (r.V i).iop.Secrets) (master : ∀ j, (r.E (z.committing j)).iop.Safeguard),
    (∀ i, x.own (.inl i) ≍ own i) ∧ (∀ i j, (z.commitmentOf i false = z.commitmentOf j false → arrayOf (own i).1.1 = arrayOf (own j).1.1) ∧
      (z.commitmentOf i true = z.commitmentOf j true → safeguardOf (r.V i) (own i).2 = safeguardOf (r.V j) (own j).2)) ∧ (∀ j, x.reference j ≍ master j) ∧
    ∀ e, (r.E e).Matches (own _).1 (arrayOf (master (z.referenceOf e)).1) := by
  obtain ⟨H, V, J, E, tables, _, _, _, _, _, _, ties, services, -, -, held, -⟩ := some
  obtain rfl : V = r.V := funext fun i => Option.some.inj (Eq.trans (Eq.symm (services i)) (r.chose i))
  obtain rfl : E = r.tie := funext fun e => by
    obtain ⟨u, v, w⟩ := ties e
    generalize E e = X at u v w
    obtain ⟨_, _, _, _⟩ := X
    cases eq_of_heq (Sigma.mk.inj (Option.some.inj (Eq.trans (Eq.symm u) (r.reads e).picked))).2; cases v; cases w; rfl
  obtain ⟨own, _, _, master, a, tied, -, b, matched⟩ := held x m
  exact ⟨own, master, fun i => (a i).1, fun i j => ⟨fun e => congrFun (tied i j false e) [], fun e => guards_eq r e (tied i j true e)⟩, b, matched⟩

theorem _root_.Proved.systemProversExist : delta% Statements.Goal.systemProversExist := by
  intro z provers I U
  obtain ⟨r⟩ := reading z
  obtain ⟨f₀, -⟩ := some_fill (r := r) ⊤
  have iop i : z.translated.iop i = (partsOf f₀.more).iop i := congrArg (·.translated.iop) (congrFun f₀.server_eq i)
  refine ⟨⟨r.tying.1, fun j => (Judged.Is.stored (pp := (z.judge j).toSeparatedParameters) (r.is j)).trans (r.is j).interpret.symm, fun e pp same => ?_⟩, fun judges g single => ?_, ?_⟩
  · have k := r.reads e
    obtain ⟨a, b⟩ := Prod.mk.inj same
    have e' : U e = Equal.interp pp.description pp.sameWeights _ (r.E e) := by rw [a, b]; exact k.interpret
    dsimp only [Descriptions.verifier] at b; rw [← a, ← b] at k
    have three : pp.published.referenceSeparators = Equal.ownThree (r.E e).contents := congrArg (Option.elim · _ _) k.parsed
    have own : pp.published.separators = Honest.ownLabels _ := k.own_labels
    rw [e', Equal.Reads.comparison (pp := pp.published) k, three, own]
    exact under_self _ _ k.iop_own
  · choose u e' using fun j => (⟨cast (congrArg (·.Secrets) (iop (.inr j))) (judges j), cast_heq ..⟩ : ∃ b : (r.J j).iop.Secrets, b ≍ judges j)
    choose g' some given using fun i => options (iop (.inl i)) (·.Safeguard) (g i)
    have single' : Set.InjOn (z.commitmentOf · true) {i | (g' i).isSome} := by simpa only [some] using single
    have back (f : r.Fill) (y : f.install.Secrets) (F) (a : ∀ i, F (.inl i) ≍ f.Fits i) (b : y.judge = u) (c : ∀ j, ∀ x ∈ g' j, (y.coServices.own j).2 = x) : ∃ x : z.translated.Secrets,
        ((∀ j, x.own (.inr j) = judges j) ∧ (∀ i, ∀ own ∈ g i, (x.own (.inl i)).2 = own) ∧ (provers {x} F).Nonempty) ∧ (∀ i, (x.own (.inl i)).1 ≍ (y.coServices.own i).1) ∧ ∀ j, x.reference j ≍ (secretsOf f.more y ()).reference j := by
      obtain ⟨x, ⟨o, o'⟩, k⟩ := member f y F a
      exact ⟨x, ⟨fun j => eq_of_heq ((o _).trans (HEq.trans (heq_of_eq (congrFun b j)) (e' j))), fun i own m => let ⟨y, m, e⟩ := given i own m
        eq_of_heq ((halves (iop _) (o (.inl i))).2.trans (HEq.trans (heq_of_eq (c i y m)) e)), k⟩, fun i => (halves (iop _) (o (.inl i))).1, o'⟩
    refine ⟨fun master y w a one => ?_, fun s F m x₀ mem w one apart => ?_, fun yes group w a b one => ?_, fun yes => ?_⟩
    · choose w' some' given' using fun i => options (iop (.inl i)) (·.Weights) (w i)
      choose m same using fun j => (⟨cast (congrArg (·.Safeguard) (congrFun f₀.equality_eq (z.committing j))) (master j), cast_heq ..⟩ : ∃ b : (r.E (z.committing j)).iop.Safeguard, b ≍ master j)
      have each e : ∃ v : (r.V (z.batchProverOf e)).iop.Weights, (r.E e).Matches v (arrayOf (m (z.referenceOf e)).1) ∧ weightsOf _ v = (U e).weights (y e).1 := by
        obtain ⟨y', p, q, _, mem, _, _, _, _, weights, _, _, -, k, -⟩ := served_at (r.reads e).interpret (a e).2
        obtain ⟨-, s, t⟩ := k y' mem
        exact ⟨_, (masters_eq r f₀ e).2 _ _ (p.trans ((a e).1.trans (same _).symm)) ▸ t, (congrArg (tensorsOf _) s).trans q⟩
      choose v tied read using each
      obtain ⟨f, y, p, q, s, l, t, n⟩ := under_masters g' single' u w' (fun i a j b k => Sum.inl.inj (one (x₁ := .inl i) (by rintro _ ⟨⟩; exact some' i ▸ a) (x₂ := .inl j) (by rintro _ ⟨⟩; exact some' j ▸ b) k)) (fun j => (m j).1) v tied
        (fun e e' k => by cases one (x₁ := .inr e) nofun (x₂ := .inr e') nofun k; rfl) fun i e a k => absurd (one (x₁ := .inl i) (by rintro _ ⟨⟩; exact some' i ▸ a) (x₂ := .inr e) nofun k) nofun
      obtain ⟨x, k, o, o'⟩ := back f y ⊥ (fun i => (congr_arg_heq (fun P : HolographicProtocol => (⊥ : P.Provability)) (iop (.inl i))).trans (heq_of_eq (congrFun p i).symm)) q s
      exact ⟨x, k, funext fun j => eq_of_heq ((o' j).trans (HEq.trans (heq_of_eq (Subtype.ext (congrFun l j))) (same j))),
        fun i own m => let ⟨y, m, e⟩ := given' i own m; eq_of_heq ((o i).trans (HEq.trans (heq_of_eq (t i y m)) e)),
        fun e => ((maps ((r.chose _).tools _)).1 _ _ ((o _).trans (heq_of_eq (n e)))).trans (read e)⟩
    · choose w' some' given' using fun i => options (iop (.inl i)) (·.Weights) (w i)
      obtain ⟨own, m, a, tied, same, matched⟩ := opened r m mem
      obtain ⟨f, y, p, q, s, l, t, n⟩ := under_masters g' single' u w' (by simpa only [some'] using one) (fun j => (m j).1) (fun e => (own _).1) matched
        (fun _ _ => (tied _ _).1) (by simpa only [some'] using apart)
      obtain ⟨x, k, o, o'⟩ := back f y ⊥ (fun i => (congr_arg_heq (fun P : HolographicProtocol => (⊥ : P.Provability)) (iop (.inl i))).trans (heq_of_eq (congrFun p i).symm)) q s
      exact ⟨x, k, funext fun j => eq_of_heq ((o' j).trans (HEq.trans (heq_of_eq (Subtype.ext (congrFun l j))) (same j).symm)),
        fun i own m => let ⟨y, m, e⟩ := given' i own m; eq_of_heq ((o i).trans (HEq.trans (heq_of_eq (t i y m)) e)),
        fun e => eq_of_heq ((o _).trans (HEq.trans (heq_of_eq (n e)) (halves (iop _) (a _)).1.symm))⟩
    · choose w' some' given' using fun i => options (iop (.inl i)) (·.Weights) (w i)
      obtain ⟨f, y, p, q, s, t⟩ := yes.elim (fun yes => any_secrets (r.level yes) g' single' u group w' a b (by simpa only [some'] using one))
        (single_ties g' single' u w' fun i p j q k => one (show (w i).isSome from some' i ▸ p) (show (w j).isSome from some' j ▸ q) (a i j k))
      obtain ⟨x, k, o, -⟩ := back f y ⊥ (fun i => (congr_arg_heq (fun P : HolographicProtocol => (⊥ : P.Provability)) (iop (.inl i))).trans (heq_of_eq (congrFun p i).symm)) q s
      exact ⟨x, k, fun i own m => let ⟨y, m, e⟩ := given' i own m; eq_of_heq ((o i).trans (HEq.trans (heq_of_eq (t i y m)) e))⟩
    · obtain ⟨f, y, ⟨p, -⟩, q, s⟩ := quiet_with (r.level yes) g' single' u
      exact (back f y ⊤ (fun i => (congr_arg_heq (fun P : HolographicProtocol => (⊤ : P.Provability)) (iop (.inl i))).trans (heq_of_eq (congrFun p i).symm)) q s).imp fun _ => And.left
  intro secrets Fits some x m W G
  obtain ⟨own, master, a, tied, b, matched⟩ := opened r some m
  have w i : W i = weightsOf (r.V i) (own i).1 := (maps ((r.chose i).tools _)).1 _ _ (halves (iop _) (a i)).1
  have g i : G i = safeguardOf (r.V i) (own i).2 := (maps ((r.chose i).tools _)).2 _ _ (halves (iop _) (a i)).2
  refine ⟨fun i j => ⟨fun e => ?_, fun e => by rw [g, g]; exact (tied i j).2 e⟩, fun j => ?_⟩
  · rw [w, w]; exact congr (Picked.of_reading (r.sharing.written i j e)).2 ((tied i j).1 e)
  obtain ⟨m, same⟩ : ∃ m : (r.E j).iop.Safeguard, m ≍ master (z.referenceOf j) := ⟨cast (masters_eq r f₀ j).1.symm _, cast_heq ..⟩
  obtain ⟨m', same'⟩ : ∃ m' : (U j).iop.Safeguard, m' ≍ m := ⟨cast (congrArg (·.Safeguard) (congrFun f₀.equality_eq j)).symm _, cast_heq ..⟩
  refine ⟨m', same'.trans (same.trans (b _).symm), fun compared passes layer name listed => ?_⟩
  obtain ⟨E, k, rfl⟩ := Equal.reads_of (r.chose _) passes
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (k.picked.symm.trans (r.reads _).picked))).2
  have one := matched j
  rw [← (masters_eq r f₀ j).2 _ _ same] at one
  have agrees := (Proved.masterMatricesExist (r.tie j)).2.1 _ m.1 one
  rw [MasterComparison.Agrees, if_neg (by simp)] at agrees
  rw [w, (maps k.interpret).2 _ _ same']
  refine agrees layer name (or_iff_not_imp_left.2 fun no => ?_)
  obtain ⟨t, mem, e⟩ := List.mem_map.1 (listed _ (if_neg no))
  exact ⟨t, mem, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

end Proofs.Extra.Deploy
