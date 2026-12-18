-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The gauge of batches of long requests in bf16. -/
import Gauge.Advice.Floats
set_option linter.unusedSectionVars false
namespace Readable.Advised
open Readable.Chain
@[denA] theorem den_dense [Setting] {ω shape values} : den ω (dense shape values) (V.new ⟨shape, 0, false⟩) := den_given
/-! Values on blocks, as data. -/
abbrev BlockV := WordBlock → (Unit → Unit → Unit → Unit → ℕ) → List ℕ → V ℕ
def onBlock (x : Option (ℕ × ℕ × ℕ)) : BlockV := fun _ f r => if f () () () () = 0 ∧ r.all (· = 0) then giving id x else V.fail
def atBlock (v : BlockV) := outcome (v ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩, 0, 0, 0, 0, 0, 0, 0⟩ (fun _ _ _ _ => 0) [])
instance : Frozen BlockV (Option (ℕ × ℕ × ℕ)) := ⟨atBlock, onBlock⟩
theorem den_onBlock [Setting] {ω} {w : BlockValue} {v} (h : den ω w v) (same : ∀ b r, (∀ k ∈ r, k = 0) → outcome (v b (fun _ _ _ _ => 0) r) = atBlock v) :
    den ω w (onBlock (atBlock v)) := fun _ l b _ e _ l' _ f d _ l'' _ r g => by
  cases den_eq e; unfold onBlock; split; swap; · exact den_stops
  obtain ⟨u, z⟩ := ‹_ ∧ _›; obtain rfl : f = fun _ _ _ _ => 0 := by funext; exact u
  simpa [same b r (by simpa using z)] using! den_giving (f := id) id (h _ l _ _ e _ l' _ _ d _ l'' _ _ g) fun _ _ _ => id
theorem defineE_eq [Setting] (name a) : defineE.V name a = V.test (a.entry (a.shape.map fun _ => ()) = 0) (V.new 0) := by
  unfold defineE.V V.test; split; swap; · rfl
  funext s; simp only [bind, EStateM.bind, V.new]; split_ifs <;> rfl
theorem eqE_zero [Setting] {r : List ℕ} (h : ∀ k ∈ r, k = 0) {l} (u : l.Sublist r) : eqE.V l = eqE.V [] := by
  have : l.foldr times 0 = 0 := by
    replace h k (m : k ∈ l) := h k (u.subset m); clear u
    induction l with | nil => rfl | cons a l ih => rw [List.foldr, ih fun k m => h k (.tail _ m), h a (.head _)]; rfl
  unfold eqE.V; simp only [this, defineE_eq]; rfl
open Lean Meta Elab in
/-- The value on blocks that f gives, from its arguments and the number of cards. -/
elab "value% " f:ident : term => do
  lambdaTelescope (← getConstInfoDefn (← realizeGlobalConstNoOverload f)).value fun xs b => lambdaTelescope b.appArg! fun c b => mkLambdaFVars (xs ++ c) b.appArg!
def wordsValue := value% weighWords
twinA laterCoinsE piece weighBlocks wordsValue
theorem den_blocks [Setting] {ω t} {w : ℕ → BlockValue} {v : ℕ → BlockV} (h : ∀ c, den ω (w c) (v c)) :
    den ω (liftM cards >>= fun c => weighBlocks t (w c)) (Chain.weighBlocks.V t (v Setting.parameters.cards)) :=
  (den_bind (M := B) (g := fun c => Chain.weighBlocks.V t (v c)) (den_monadLift den_cards) (den_lam_same fun c => (den_app (den_app Chain.weighBlocks.den (den_refl _ t)) (h c) :)) :)
@[denA] theorem den_weighWords [Setting] {ω t w v} (h : den ω w v) : den ω (weighWords t w) (Chain.weighBlocks.V t (onBlock (atBlock (wordsValue.V t v Setting.parameters.cards)))) :=
  den_blocks (v := fun c => onBlock (atBlock (wordsValue.V t v c))) fun c =>
    den_onBlock (w := wordsValue t w c) (v := wordsValue.V t v c) (by twinA) fun b r z => by
      have k {l} := eqE_zero z (l := l); have a n m := (List.take_sublist n _).trans (List.drop_sublist m r)
      delta atBlock wordsValue.V; simp only [defineE_eq, k (List.take_sublist ..), k ((List.take_sublist ..).trans (a ..)), k ((List.drop_sublist ..).trans (a ..)), List.take_nil, List.drop_nil]; rfl
twin_pageA Protocol.Chain.Plan
@[denA] theorem den_overAllE [Setting] {ω ns f g} (h : den ω f g) : den ω (overAllE ns f) (g (ns.map fun _ => ())) := Graded.overAll fun _ l => den_app h (den_blank l)
twin_pageA Protocol.Chain.Switch
twin_structureA Third
section
variable [Setting] {ω : World} {α β : Type} [Sem α β]
def Chain.runG.V (v : StateT Chain.Third.V Advised.V β) (s : Chain.Third.V) : Advised.V (β × Chain.Third.V) :=
  modifyGet (fun e => (e, { e with late := some (true, []), known := s.parked.known, pushed := s.parked.pushed, terms := s.parked.terms, work := s.work })) >>= fun e =>
    v.run s >>= fun y => modifyGet fun t => ((y.1, { y.2 with parked := ⟨t.known, t.pushed, t.terms⟩ }), t.back e e.work)
@[denA] theorem den_runG {x : G α} {v s t} (g : den ω x v) (h : den ω s t) : den ω (runG x s) (Chain.runG.V v t) := acts fun ω l s e _ _ _ _ m u w => by
  obtain ⟨_, _, a, w⟩ := ok_bind.1 w; obtain ⟨_, _, ⟨⟩, a⟩ := ok_bind.1 a; split at a <;> cases a
  obtain ⟨_, _, ⟨⟩, w⟩ := ok_bind.1 w; obtain ⟨_, t, y, ⟨⟩⟩ := ok_bind.1 w
  simp only [Chain.runG.V, bind, EStateM.bind, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at u; split at u <;> cases u; rename_i z
  have p := Chain.Third.parked.den (Sem.mono l h)
  obtain ⟨ω', l', ⟨d, a, b, c, f, i, j, -⟩, k⟩ := g ω l _ _ (Sem.mono l h) _ le_rfl _ _ _ _ (by exact { m with
    parameters := congrArg₂ (fun p work => { p with work }) m.parameters (den_eq (Chain.Third.work.den h)), known := p.1, terms := p.2, late := .some ⟨rfl, rfl, .nil⟩
    modulus := ⟨rfl, by rintro _ ⟨⟩; decide⟩, clean := { m.clean with } }) z _ _ y
  exact ⟨ω', l', ⟨d, a, b, c, f, i, j, ⟨k.known, k.terms⟩, trivial⟩, (show s.work = _ from congrArg (·.work) m.parameters) ▸ m.back k l' _⟩
instance : Plain Valued := {}
instance : Plain KL.FoldCode := {}
@[denA] theorem den_xPower {i} : den ω (xPower i) 0 := Graded.view rfl fun _ => .inl (by decide)
@[denA] theorem den_powerAt {x n i j k} (h : den ω x n) : den ω (powerAt x i j k) n := Graded.view rfl h
@[denA] theorem den_arrayCountP {f : α → Bool} {g} {l : Array α} {m} (h : den ω f g) (u : den ω l m) : den ω (l.countP f) (m.toList.countP g) := Array.countP_toList ▸ den_countP h u
@[denA] theorem den_valued {α name} {a : α} : den ω (valued name a) ⟨name⟩ := rfl
end
twin_overA inG
twin_pageA Protocol.Chain.Third
def powersValue := value% Trees.weighPowers
twinA powersValue
@[denA] theorem den_weighPowers [Setting] {ω t n w v} (h : den ω w v) : den ω (Trees.weighPowers t n w) (Chain.weighBlocks.V t (onBlock (atBlock (powersValue.V t n v Setting.parameters.cards)))) :=
  den_blocks (v := fun c => onBlock (atBlock (powersValue.V t n v c))) fun c =>
    den_onBlock (w := powersValue t n w c) (v := powersValue.V t n v c) (by twinA) fun b r z => by
      delta atBlock powersValue.V; simp only [List.mapM_cons, defineE_eq, eqE_zero z (List.take_sublist ..), eqE_zero z ((List.take_sublist ..).trans (List.drop_sublist ..)), List.take_nil, List.drop_nil]
twin_pageA Protocol.Chain.Folded
twin_pageA Protocol.Chain.Net
twin_pageA Protocol.Chain.Squares
twin_pageA Protocol.Chain.Reading
/-- Tables try all arities, and this form doesn't panic. -/
@[denA] theorem den_eq' [Setting] {ω x y n i} (h : den ω x y) : den ω (Reduced.eq x n i) (y.weights[n]?.getD default [()]) := by
  rw [Reduced.eq, List.getElem!_eq_getElem?_getD]; twinA
twin_pageA Protocol.Chain.Link
twin_pageA Protocol.Chain.Carry
twin_pageA Protocol.Chain.Layer
/-! Shares of readers' checks, as data. -/
section
variable [Setting] {ω : World} {l : List Share}
structure Shares where grades : List ℕ
instance (priority := high) : Sem (List Share) Shares := ⟨fun ω l m => List.Forall₂ (fun f n => ∀ ω', ω ≤ ω' → ∀ read, (∀ o, isHeld (read o).id) → den ω' (f read) n) l m.grades,
  fun le u => u.imp fun _ _ h w l => h w (le.trans l)⟩
class Alike {α : Type} (a b : α) : Prop where eq : a = b
instance {α : Type} {a : α} : Alike a a := ⟨rfl⟩
@[denA] theorem den_noShares : den ω ([] : List Share) ⟨[]⟩ := .nil
@[denA] theorem den_sharesLength {m} (h : den ω l m) : den ω l.length m.grades.length := h.length_eq
@[denA] theorem den_share {f g m} (h : den ω f g) (u : den ω l m) [a : Alike (fun s : Own → List ℕ => g (⟨s ·, 0, false⟩)) fun _ => g fun _ => ⟨[], 0, false⟩] :
    den ω (f :: l) ⟨g (fun _ => ⟨[], 0, false⟩) :: m.grades⟩ :=
  .cons (fun _ le read k => congrFun a.eq (read · |>.shape) ▸ h _ le _ _ (den_lam_same fun o => den_held (k o))) u
@[denA] theorem den_shared {o i n k c x y m} {a b : Share} (u : den ω k c) (h : den ω a x) (g : den ω b y) (v : den ω l m) : den ω (OwnCheck.mk o i n k fun read => a read + total (l.map (· read)) - b read)
    ((x fun x => ⟨(reading o x).shape, 0, false⟩) ||| largest m.grades ||| y fun x => ⟨(reading o x).shape, 0, false⟩) :=
  ⟨u.2, fun _ l _ d => den_sub (den_add ((den_ownCheck (i := i) (n := n) u h).2 _ l _ d) (den_total (List.forall₂_map_left_iff.2 (v.imp fun _ _ w =>
    w _ l _ fun _ => held_of (den_app d rfl) rfl)))) ((den_ownCheck (i := i) (n := n) u g).2 _ l _ d)⟩
@[reducible] def slotted [M : Far] [Seating] (own : String → Own) (holder : String) (has : Leaf) (s : Ix) (read : Own → Leaf) (f : Ix → Ix → Ex) : Ex :=
  sum c < M.cards, r < requests, part < parts; has [M.slots * c + s, parts * r + part] * read (own holder) [r] * f c part
@[denA] theorem den_inSlot [Far] [Seating] {α β} [Sem α β] {own holder} {k : _ → F α} {g} (h : den ω (fun has => k (slotted own holder has)) g) :
    den ω (liftM (inSlot own holder) >>= k) (LiftSem.lift P F (V.new ⟨[seated.length, seated.length], 0, false⟩) >>= g) := by
  unfold inSlot; rw [liftM_bind, bind_assoc]; simp only [liftM_pure, pure_bind]; exact den_bind (den_monadLift den_given) h
end
twin_pageA Protocol.Chain.Ends
/-! The rounds' exponents have one grade. -/
section
structure Drawn where grade : ℕ
variable [Setting] {ω : World} {l : Array Leaf} {n : Drawn}
local instance (priority := high) drawn : Sem (Array Leaf) Drawn := ⟨fun _ l n => n.grade = 0 → ∀ x ∈ l, isHeld x.id, fun _ => id⟩
@[denA] theorem den_noneDrawn : den ω (#[] : Array Leaf) ⟨0⟩ := fun _ => by simp
@[denA] theorem den_drawnPush {x y} (h : den ω l n) (g : den ω x y) : den ω (l.push x) ⟨n.grade ||| y.grade⟩ :=
  fun e => forall_push (h (Nat.or_eq_zero_iff.1 e).1) (held_of g (Nat.or_eq_zero_iff.1 e).2)
@[denA] theorem den_drawnAt {i : ℕ} (h : den ω l n) : den ω (Ex.factor (.leaf l[i]!.id)) fun _ => if n.grade = 0 then 0 else top := fun _ _ _ _ _ => by
  dsimp only; split; swap; · exact Graded.most
  refine Graded.leaf fun _ => .inl (.inl ?_)
  by_cases lt : i < l.size; exacts [getElem!_pos l i lt ▸ h ‹_› _ (Array.getElem_mem lt), getElem!_neg l i lt ▸ rfl]
twin_pageA Protocol.Chain.Run
end
twin_pageA Protocol.Chain.Schedule
end Readable.Advised
