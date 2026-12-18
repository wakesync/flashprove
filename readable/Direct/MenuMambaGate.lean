-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The gate of a state space block. -/
import Direct.MenuMambaSteps
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Readable.Direct.Super
open KL.Super.Hybrid (head Source)
open Nemotron (tok cell)
variable [Setting] [Booked] [M : Outline] [Bd : Hybrid.Bounds] [Super.Hybrid.Shape] [S : Scene] [Classy S.B] [G : Geo] [Closed] {Z : Zone} {H H' : Known}
  {w : String → Tensor.V} {U : Sums.V} {old into s o : Menu.Stream.V} {r : Source} {i : ℕ} {ε : Spec.Ex} {T : Breed} [Kit T.K] [Zn T.Z] [Kinded T.Z T.k] {wide : Bool}
def gateTabs (i j : ℕ) (wide : Bool) : List Tab := [S.gateTab i j wide, S.lengthTab j, S.multiplierTab i j]
def gateRules (i : ℕ) (ε : Spec.Ex) (j : ℕ) (wide : Bool) : Rules := .all ((gateTabs i j wide).map (·.own) ++ { zero := [S.squareRule j] } :: S.norm i j wide ε)
def gatePromised (j : ℕ) (wide : Bool) : Rules := { within := (S.ownPromised j wide).within.tail }
section
variable {K : Masks} {D : Dict} {t : Grid.V} {c : Spec.Cell} {g : List Axes} {A : Berth K Z D t c g} {l L : Log} {names : List Nm} {R P : Rules} {tabs : List Tab} {n sp : ℕ}
/-- A step whose result doesn't depend on the run. -/
theorem fixed {α} {m : RV α} {V} (h : Tending A H m names R P V) (y) (e : m = m >>= fun _ => pure y := by rfl) :
    Does m fun z l => z = y ∧ Tends A H l names R P fun _ => True :=
  e ▸ Does.bind h fun _ _ k => .pure ⟨rfl, (List.append_nil _).symm ▸ k.mono (fun _ _ => id) (fun _ _ _ _ => trivial) .rfl .rfl .rfl⟩
theorem Pinned.one {H₁ post} (T : Tends A H₁ l names R P post) (u : t.table.hashed = false) {q : Tab} (m : K.tab q ∈ tabs) (e : q.cell = c ∧ q.width = n + sp)
    (r : Super.Same q.own (Nemotron.laid c n sp R.zero R.within)) (h : ∀ x, H x → (∀ u ∈ L, u.Given x) → H₁ x) (sub : l ⊆ L) (s : names ⊆ q.inner := by simp)
    (no : R.bits = [] := by rfl) : Pinned A H n sp tabs L :=
  .two T (Tends.nil (H := fun _ => True) (post := fun _ => True) fun _ _ _ => trivial) u m e (by simpa using r) (fun x a b _ => ⟨h x a b, fun _ => trivial⟩) ⟨sub, List.nil_subset _⟩
    ⟨s, List.nil_subset _⟩ (by simpa using no)
theorem dark_of {x a E} (o : Off x a (¬Alive (many (Grid.sized.V t)) ·)) (A : Berth K Z D t c g) (s : E ⊆ D.axes) : Dark Z x a E :=
  o.mono fun η r k j => k.2 fun v m => (A.spans.2 η r j).2 v (s m)
end
section
variable {K : Masks} [Kit K] [Zn Z] {m : Menu.View} [Kinded Z m] {t : Part.V} {j : ℕ} {tabs : List Tab} {squares gain : Tensor.V}
def factorRule (i j : ℕ) : Rules := { zero := [(S.multipliers j).number 0 95 - (S.factors j).number 0 53 * (S.own i).number 43 42] }
theorem multiplier (A : AtHeads K Z t (S.multipliers j)) (F : Fielded t [("value", 95)] 0) (tab : K.tab (S.lengthTab j) ∈ tabs)
    (least : ε.free = [] ∧ Makes (wordsOf.V "model/super/group_epsilon" [] 33) fun a => ∀ x, H x → Is x [] a ((K.sums ε).val x.W)) :
    let gains x := Zoned Z x onHeads gain (((S.own i).number 43 42).val x.W)
    (∀ x, H' x → (H x ∧ A.Has x ∧ Fitting K Z x) ∧ gains x ∧ Zoned Z x onHeads squares ((Super.stored S.B j "mamba/gate/squares" S.heads).val x.W)) →
    Does (multiplier.V m wide t squares gain) fun y l => (y = if wide then t.grid.run 45 50 else t.grid.run 47 48 + 1) ∧
      Spoken H' l (["lengths", "length", "root", "factor"].map fun k => cell j ("mamba/gate/" ++ k))
        (Told K (.all ((S.lengthTab j).own :: factorRule i j :: S.norm i j wide ε)) {}) tabs (fun _ => True) ∧
      ∃ l' H₁, l' ⊆ l ∧ Tends A H₁ l' [] (factorRule i j) {} (fun _ => True) ∧ ∀ x, (∀ u ∈ l, u.Given x) → gains x → H₁ x := by
  intro gains h
  unfold Hybrid.multiplier.V
  refine (headWords K Z (S.lengths j) j "mamba/gate/lengths" 170 2).bind fun p₁ l₁ ⟨L₁, N₁, w₁, A₁⟩ =>
    (headWords K Z (S.holder j) j "mamba/gate/length" 94 0).bind fun p₂ l₂ ⟨L₂, N₂, w₂, A₂⟩ => ?_
  refine (fixed (Tending.root (S := A₁) (H := H') (z := Super.stored S.B j "mamba/gate/squares" S.heads) N₁.fielded ⟨by vars, fun x _ k => (h x k).2.2⟩) _).bind ?_
  rintro _ r₁ ⟨rfl, T₁⟩
  rw [show Grid.field.V p₁.grid (p₁.start ++ "less") = p₁.grid.run 0 52 from N₁.fielded.field _ (by simp [rootFields])]
  refine (fixed (Tending.hold (S := A₂) (H := fun x => gains x ∧ A₁.Has x) (z := ((S.lengths j).number 0 52 + 1) * (S.own i).number 43 42 + .num (2 ^ 34)) N₂.fielded (by decide)
    ⟨by vars, fun x _ k => ?_⟩) _).bind ?_
  · have := k.1; have := k.2.2; have := w₁.1; lit_at η e u j; simp
  rintro _ r₂ ⟨rfl, T₂⟩
  rw [show Grid.field.V p₂.grid (p₂.start ++ "length") = p₂.grid.run 0 94 from N₂.fielded.field _ (by simp), from_run (first := 0) (k := 94) w₂.1.ge]
  refine (groupWords K Z (S.roots j) j "mamba/gate/root" 191 1).bind fun p₃ l₃ ⟨L₃, N₃, w₃, A₃⟩ =>
    (groupWords K Z (S.factors j) j "mamba/gate/factor" 179 1).bind fun p₄ l₄ ⟨L₄, N₄, w₄, A₄⟩ => .made least.2 fun e he => ?_
  let y := (S.holder j).number 35 59; have := least.1
  refine (fixed (Tending.root (S := A₃) (H := fun x => (H x ∧ Fitting K Z x) ∧ A₂.Has x) (z := .sum head (y * y) + ε) N₃.fielded ⟨?_, fun x _ k => ?_⟩) _).bind ?_
  · simp only [List.subset_def, Free.add, this, List.append_nil, y]; vars
  · have a : Zoned Z x ([(head, hA)] ++ atG []) _ _ := (Zoned.run (first := 35) (k := 59) k.2.2 w₂.1.ge).mono (by part_of)
    exact (Zoned.sumsK (K := K) (z := y * y) [(head, hA)] ((a.mul a).congr fun _ _ _ _ => by simp [y]) (Dict.valid _) (by simp [Dict.axes])
      (.left (dark_of ((Off.run (first := 35) (k := 59) A₂.fair (w₂.1 ▸ le_rfl)).mono fun _ _ (n : ¬Alive (many _) _) v => n (Alive.many v)) A₂ (by simp +contextual [Dict.axes, List.subset_def])) a.fair) (k.1.2.fit)).add
      ((he x k.1.1).mono (List.nil_subset _)).on
  rintro _ r₃ ⟨rfl, T₃⟩
  rw [show Grid.field.V p₃.grid (p₃.start ++ "less") = p₃.grid.run 0 63 from N₃.fielded.field _ (by simp [rootFields])]
  refine (fixed (Tending.divide (S := A₄) (H := A₃.Has) (z := .num (Super.Gate.unit wide)) (z' := (S.roots j).number 0 63 + 1) N₄.fielded (by decide) N₄.on.hashed
    ⟨nofun, fun _ _ _ => .intCast⟩ ⟨by vars, fun x _ k => ?_⟩) _).bind ?_
  · have := k.2; have := w₃.1; lit_at η e u j; simp
  rintro _ r₄ ⟨rfl, T₄⟩
  rw [show Grid.field.V p₄.grid (p₄.start ++ "quotient") = p₄.grid.run 0 53 from N₄.fielded.field _ (by simp [divideFields])]
  refine (fixed (Tending.hold (S := A) (H := fun x => gains x ∧ SitsOn Z x (atG []) p₄.grid (S.factors j)) (z := (S.factors j).number 0 53 * (S.own i).number 43 42) F (by decide)
    ⟨by vars, fun x _ k => ?_⟩) _).bind ?_
  · have := k.1; have := k.2.mono (E := onHeads) (by part_of); have := w₄.1; lit_at η e u j; simp
  rintro _ r₅ ⟨rfl, T₅⟩
  have wd := F.width
  refine .pure ⟨by rw [show Grid.field.V t.grid (t.start ++ "value") = t.grid.run 0 95 from F.field _ (by simp), from_run (first := 0) (k := 95) wd, from_run (first := 0) (k := 95) wd], ?_, r₅, _, by simp +contextual [List.subset_def], T₅, fun x u k => ⟨k, ?_⟩⟩
  swap
  · obtain ⟨_, rfl, -⟩ := L₄; exact Spread.on (u (.table _ (S.factors j).table _) (by simp)) A₄.fair A₄.spells A₄.spans.1
  rw [List.append_nil]
  refine (opened L₁ A₁ w₁ (fun x k => (h x k).1.2.2.fit) (opened L₂ A₂ w₂ (fun x k => (h x k.1).1.2.2.fit) ((Spoken.of T₁).append (fun x k => ⟨k.1.2.2, k.1.1⟩) <|
    (Spoken.of T₂).append (fun x k => ⟨k.1.2.2, (h x k.1.1.1).2.1, k.1.1.2.2⟩) <|
    opened L₃ A₃ w₃ (fun x k => (h x k.1.1.1.1).1.2.2.fit) (opened L₄ A₄ w₄ (fun x k => (h x k.1.1.1.1.1).1.2.2.fit)
      ((Spoken.of T₃).append (fun x k => have a := (h x k.1.1.1.1.1.1).1; ⟨k.1.2.2, ⟨a.1, a.2.2⟩, k.1.1.1.1.2.2⟩) <|
        (Spoken.of T₄).append (fun x k => ⟨k.1.2.2, k.1.1.2.2⟩) <|
        (Spoken.of T₅).mono (fun x k => have a := h x k.1.1.1.1.1.1.1.1; ⟨a.1.2.1, a.2.1, k.1.1.2.2.2⟩) .rfl fun _ => .rfl)
      (by simp [N₄.on.hashed])) (by simp [N₃.on.hashed])) (by simp [N₂.on.hashed]))
    fun u => .one T₁ u tab ⟨rfl, rfl⟩ ?_ (fun _ a _ => a) (by simp)).mono (fun _ => id) .rfl fun x => ?_
  · alike [Scene.lengthTab]
  · simp only [told_append]; refine told_same ?_ ?_ <;> alike [Scene.lengthTab, Scene.norm, factorRule, y]
end
def gateFields (f : ℕ) (wide : Bool) := ("rest", 30 + f) :: inField "silu" (siluFields (Super.zSilu wide)) ++ [("shifted_rest", Super.Gate.cut wide)]
omit [Setting] [Booked] M Bd [Super.Hybrid.Shape] S [Classy S.B] G [Closed] [Kit T.K] [Zn T.Z] [Kinded T.Z T.k] in
theorem gate_sizes : ∀ f ∈ [0, 4], ∀ wide, let n := (if wide then 124 else 120) + f; let k := Super.Gate.cut wide; let F := gateFields f wide; let F' := ("rest", 30 + f) :: inField "silu" (siluFields (Super.zSilu wide))
    (widthOf F = n ∧ spareOf [axis "member1" 2, axis "channel0" 2] n = 0 ∧ 0 < n ∧ "spare" ∉ F.map (·.1)) ∧
    ((∀ key ∈ (inField "silu" (siluFields (Super.zSilu wide))).map (·.1), key ∉ [("rest", 30 + f)].map (·.1)) ∧ (∀ key ∈ [("shifted_rest", k)].map (·.1), key ∉ F'.map (·.1)) ∧
      0 + (F'.map (·.2)).sum = (if wide then 87 else 78) + f) ∧
    ((0 < 30 + f ∧ (if wide then 36 else 35) ≤ min 88 (126 - (30 + f))) ∧ 0 < k ∧ (if wide then 23 else 15) ≤ min 88 (126 - k)) ∧
    min 88 (126 - (30 + f)) = 88 ∧ min 88 (126 - k) = (if wide then 88 else 84) ∧ siluBits (Super.zSilu wide) = if wide then 20 else 21 := by decide +kernel
omit [Kit T.K] [Zn T.Z] [Kinded T.Z T.k] in
theorem free_scanned {j} : (S.scan i j + S.skip i * Super.stored S.B j "mamba/x/silu" S.channels).free ⊆ tv [head, Nemotron.Axis.channel] := by
  have a : (S.pairs i).free ⊆ S.keys ++ tv [head] := by
    free_simp [Scene.pairs, Super.MambaRules.weight, Closed.past', Closed.ahead', Closed.earlier', tv]; tauto
  have b : (S.matched i).free ⊆ S.keys ++ tv [] := by
    free_simp [Scene.matched, Closed.earlier', tv]; tauto
  have c : (S.skip i).free ⊆ tv [head] := by unfold Scene.skip; split <;> vars
  simp only [Scene.scan]; frees [among a, among b, among c, Closed.earlier', tv, Super.stored, Scene.channels]
omit [Kit T.K] [Zn T.Z] [Kinded T.Z T.k] in
theorem free_gate {j} : let at' k := Super.stored S.B j k S.channels; let c := tv [head, Nemotron.Axis.channel]
    (S.w "z_scale" [head, Nemotron.Axis.channel] * S.z).free ⊆ c ∧ (∀ a b, (at' a * at' b).free ⊆ c ∧ (Spec.Ex.sum Nemotron.Axis.channel (at' a * at' b)).free ⊆ tv [head]) ∧
      ∀ a, (at' a * S.multiplier j wide).free ⊆ c := by
  refine ⟨by vars, fun a b => ⟨by vars, by vars⟩, fun a => ?_⟩; unfold Scene.multiplier; split <;> vars
/-- **The gate**, the norm and the block's end. -/
theorem gated (a : Handed Z H w U old into r i ε wide T) (but : into.But s 1) {scanned gain} (h : ∀ x, H' x → H x ∧
      Zoned T.Z x (onHeads [cD]) scanned ((T.K.sums (S.scan i T.j + S.skip i * Super.stored S.B T.j "mamba/x/silu" S.channels)).val x.W) ∧
      Zoned T.Z x onHeads gain (((S.own i).number 43 42).val x.W) ∧ Entered S.B T.Z T.k o r x) :
    Ends S.B s H' (gated.V T.k w U wide scanned gain o s) ((ownNames T.j).drop 2 ++ T.names)
      (fun x => Told T.K (gateRules i ε T.j wide) (gatePromised T.j wide) x ∧ T.R x) ((gateTabs i T.j wide).map T.K.tab ++ T.tabs) T.step T.cap := by
  have ff : finer = S.fine := by rw [finer, Scene.fine, G.far]
  obtain ⟨e₁, ⟨e₂, e₃, e₄⟩, ⟨e₅, e₆⟩, e₇, e₈, e₉⟩ := gate_sizes S.fine (by unfold Scene.fine; split <;> simp) wide
  let j := T.j; let at' k := Super.stored S.B j k S.channels; let tabs := (gateTabs i j wide).map T.K.tab ++ T.tabs
  have fr := free_gate (j := j) (wide := wide)
  unfold Super.Ends gated.V; rw [ff]
  refine (headWords T.K T.Z (S.multipliers j) j "mamba/gate/multipliers" 95 1).bind fun p l₀ ⟨L₀, N₀, w₀, A⟩ =>
    (channelTable T.K T.Z j "mamba/gate/table" _ e₁).bind fun t l₁ ⟨L₁, N₁, w₁, Q⟩ => ?_
  have F := N₁.fielded; have F' : Fielded t ([("rest", 30 + S.fine)] ++ inField "silu" (siluFields (Super.zSilu wide))) 0 := F.left
  have F₃ : Fielded t (inField "shifted" [("rest", Super.Gate.cut wide)]) _ := (F.right e₃).at e₄
  refine Does.bind (Tending.shift (S := Q) (H := H') (cell j "mamba/gate/y") F'.left e₅ (stores j _) ⟨free_scanned, fun x _ k => (h x k).2.1⟩) fun y r₁ T₁ => .made a.z fun z hz => ?_
  refine Does.bind (Tending.silu (p := Part.part.V t "silu") (S := Q) (H := fun x => H' x ∧ Q.Named x (cell j "mamba/gate/y") y) (z := S.w "z_scale" [head, Nemotron.Axis.channel] * S.z)
    (cell j "mamba/gate/silu") ((F'.right e₂).at (k := 30 + S.fine) (by simp)).part (silu_fits.2.2 wide) (stores j _) ⟨fr.1, fun x _ k => have q := (h x k.1).1
      ((a.known x q).2.1.channels _ (by simp)).mul (hz x q)⟩) fun u r₂ T₂ => .assoc ?_
  refine Does.bind (Tending.store (S := Q) (H := fun x => (H' x ∧ Q.Named x (cell j "mamba/gate/y") y ∧ Q.Named x (cell j "mamba/gate/silu") u)) rfl (cell j "mamba/gate/sums")
    (at' "mamba/gate/y" * at' "mamba/gate/silu") (stores j _) (fr.2.1 _ _).1 fun x _ k => (k.2.1.on.mul k.2.2.on).1) fun v r₃ T₃ => .pure_bind ?_
  have T₀ := (T₁.append (T₂.append (T₃.mono (fun x _ k => ⟨k.1.1, k.1.2, k.2⟩) (fun _ _ _ => id) .rfl .rfl .rfl)))
  refine .one (.storedOn (cell j "mamba/gate/squares") (groupsOf [(head, hA)]) (Zone.Marks.sized (Z := T.Z)).1.1) fun sq hs => ?_
  let H₁ x := ((H' x ∧ Laid A x) ∧ Laid Q x) ∧ Q.Named x (cell j "mamba/gate/sums") v
  let H₂ x := H₁ x ∧ NamedOn x (cell j "mamba/gate/squares") (groupsOf [(head, hA)]) (T.k.tokens ++ mixerHeads) sq
  have sp : T.Z.Spans onHeads (T.k.tokens ++ mixerHeads) := spans_kind [(S.g, gA), (head, hA)] (by simp [Dict.axes, mixerHeads, Readable.bare]) .rfl
  refine (multiplier (H := H) (H' := H₂) (tabs := tabs) A N₀.fielded (by simp [tabs, gateTabs]) a.least fun x k => have q := h x k.1.1.1.1
    ⟨⟨q.1, k.1.1.1.2.2, (a.known x q.1).1⟩, q.2.2.1, k.2.on A.spells sp.1⟩).bind fun μ r₄ ⟨eμ, T₄, r', H₃, sub, T', k'⟩ => ?_
  refine Does.bind (Tending.shift (p := Part.part.V t "shifted") (S := Q) (H := fun x => A.Has x ∧ Q.Named x (cell j "mamba/gate/sums") v) (z := at' "mamba/gate/sums" * S.multiplier j wide)
    (cell j "mamba/gate/normed") F₃.part e₆ (stores j _) ⟨fr.2.2 _, fun x _ k => k.2.on.mul ?_⟩) fun n r₅ T₅ => ?_
  · have := k.1.2.mono (E := onHeads [cD]) (by part_of); have := w₀.1; subst eμ; cases wide <;> (simp only [Bool.false_eq_true, if_false, if_true]; lit_at η e u j; simp [Scene.multiplier])
  refine (a.close o s n (fun x => H' x ∧ Q.Named x (cell j "mamba/gate/normed") n) but fun x k => ⟨(h x k.1).1, by have := k.2.named; rwa [N₁.sized] at this, (h x k.1).2.2.2⟩).mono fun s' r₆ ⟨⟨I, b⟩, T₆⟩ => ?_
  rw [e₇, e₉] at T₀; rw [e₈] at T₅
  have fit x (k : H' x) := (a.known x (h x k).1).1
  have sq' : Spoken H₁ [.kept sq (cell j "mamba/gate/squares") (groupsOf [(head, hA)])] [cell j "mamba/gate/squares"] (Told T.K { zero := [S.squareRule j] } {}) tabs
      (NamedOn · (cell j "mamba/gate/squares") (groupsOf [(head, hA)]) (T.k.tokens ++ mixerHeads) sq) := by
    refine ⟨List.forall_mem_singleton.2 trivial, (Tells.keptK A.valid (.sum Nemotron.Axis.channel (at' "mamba/gate/sums" * at' "mamba/gate/sums")) A.spells hs
      (Stores.laid T.Z (more := [gA, hA]) hs (by simp [mixerHeads, Readable.bare])) sp ⟨stores j _, A.exact, (fr.2.1 _ _).2⟩ (fun x k => ⟨(fit x k.1.1.1).fit, ?_⟩)
      (.nil fun _ k => k.2)).mono (fun _ => id) .rfl (fun _ _ => by simp [told_iff, Scene.squareRule, at', Super.stored, Scene.multipliers, Super.entry]) fun _ => id⟩
    have b : Zoned T.Z x ([cD] ++ onHeads) _ _ := k.2.on.mono (by part_of)
    exact (Zoned.sumsK (z := at' "mamba/gate/sums" * at' "mamba/gate/sums") [cD] (b.mul b) (Dict.valid _) (by simp [Dict.axes, bare_eq (Names.bare : Bare headChannels)])
      (.left (dark_of k.2.named.off Q (by simp +contextual [Dict.axes, List.subset_def])) b.fair) (fit x k.1.1.1).fit).1
  have all := (opened (tabs := tabs) L₀ A w₀ (fun x k => (fit x k).fit) (opened L₁ Q w₁ (fun x k => (fit x k.1).fit) ((Spoken.of T₀).append (fun x k => ⟨k.2.2, k.1.1⟩) <|
    sq'.append (fun _ => id) <| T₄.append (fun _ => id) <| (Spoken.of T₅).append (fun x k => ⟨k.1.1.1.2.2, k.1.1.1.1.2.2, k.1.1.2⟩)
      ⟨I, T₆.mono (fun x k => ⟨k.1.1.1.1.1.1, k.2⟩) .rfl (fun _ _ => .rfl) (List.subset_append_right ..)⟩)
    fun u => .two T₀ T₅ u (q := S.gateTab i j wide) (by simp [tabs, gateTabs]) ⟨rfl, rfl⟩ ?_ (fun x k _ _ => ⟨k.1, fun n => ⟨k.2.2, n⟩⟩) (by simp +contextual [List.subset_def, or_imp])
      (by simp [Scene.gateTab, Nemotron.prescribed]))
    fun u => .one T' u (q := S.multiplierTab i j) (by simp [tabs, gateTabs]) ⟨rfl, rfl⟩ ?_ (fun x k g => k' x (fun u m => g u (by simp [m])) (h x k).2.2.1)
      fun _ m => by simp [sub m])
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at all ⊢
    refine ⟨⟨all.1, b⟩, all.2.mono (fun _ => id) (.of_eq (by simp [ownNames, j, Scene.multipliers, Super.entry])) (fun x _ => ?_) fun _ => id⟩
    simp only [← and_assoc, told_append]; refine and_congr_left' (told_same ?_ ?_) <;>
      alike [gateRules, gateTabs, gatePromised, Scene.ownPromised, Scene.gateTab, Scene.multiplierTab, Scene.lengthTab, factorRule, Scene.norm, at', j, List.tail_cons, String.reduceAppend, Super.stored, Super.entry]
  · alike [Scene.gateTab, at', j, Super.stored, Super.entry]
  · alike [Scene.multiplierTab, factorRule]
end Readable.Direct.Mamba
