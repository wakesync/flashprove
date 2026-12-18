-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A state space block says the rules of its scene. -/
import Direct.MenuMambaGate
import Direct.MenuMambaWalk
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Readable.Direct.Super
open KL.Super.Hybrid (head Source)
open Nemotron (tok cell Pieces)
open KL.Super (upTo xSilu bcSilu Doubling)
variable [Setting] [Booked] [M : Outline] [Bd : Hybrid.Bounds] [Super.Hybrid.Shape] [S : Scene] [Classy S.B] [G : Geo] [Closed] {K : Masks} {Z : Zone} {H : Known}
  {w : String → Tensor.V} {U : Sums.V} {old into : Menu.Stream.V} {r : Source} {i : ℕ} {back : Behind.V} {m : Menu.View} {ε : Spec.Ex}
  [Kit K] [Zn Z] [Kinded Z m] {tabs : List Tab} {x : Both} {D : Dict}
theorem makes_local {k : Menu.View} {Y} [Inner Y k] {u : Atom.V} : Makes (Menu.View.own.V k u) fun y => ∀ x D A f, Bordered u A → Zoned Y x D u f → Zoned Y x D y f := by
  by_cases F : (u : Tensor.V).Fair; swap
  · exact .bind .require fun _ _ _ => gives_numbered.mono fun _ _ _ _ _ _ _ _ _ g => (F g.fair).elim
  refine fun _ => (gives_localTo (fair_atom.1 F).1.fine.masks (Inner.marks (Z := Y)).sized.1.1).mono fun _ _ _ q x D A f b g => g.1.stores ⟨q.1, q.2.2⟩ ?_
  rintro up _ c ⟨_, j, rfl, o⟩
  obtain ⟨v, n, rfl⟩ := List.mem_map.1 j
  cases e : [k.slot].find? (·.name = v.name) <;> rw [e] at o
  · exact g.2 up _ c (b.bears.2 ⟨v, b.2.1 ▸ n, rfl, o⟩)
  · cases List.mem_singleton.1 (List.mem_of_find?_eq_some e)
    exact Zone.lights (A := [k.slot]) (fun u m => .inr (KindZone.all [slot] (by decide +kernel) u (by simpa [Readable.bare, Inner.bare (Z := Y)] using m))) up _ c ⟨_, .head _, rfl, o⟩
omit [Closed] in
theorem post_of {t c g l R P post} {A : Berth K Z D t c g} (T : Tends A H l [] R P post) (u : A.Has x) (k : H x) : post x := T.post x u k fun v j => by
  have : v.name = none := List.filterMap_eq_nil_iff.1 (T.tell []).names.eq_nil v j
  cases v <;> first | trivial | cases this
theorem has_of {p : Part.V} {c g n sp l} (L : Lies p c.table g n sp l) (A : Berth K Z D p.grid c g) (f : Fit' K Z x D) (k : ∀ u ∈ l, u.Given x) : A.Has x :=
  let ⟨_, e, _⟩ := L; ⟨f, Spread.on (k (.table p.grid c.table g) (e ▸ List.mem_cons_self)) A.fair A.spells A.spans.1⟩
theorem free_pick {P : Pieces} {c f v} : (P.pick c f v).free ⊆ Spec.varsOf c.ixs := by frees [Pieces.pick]
theorem bc_free : let full := Super.stored S.B i "mamba/bc/silu" S.states; let c := S.choices i (.on [Nemotron.Axis.side])
    ((16 * .tie (var Nemotron.Axis.side) (num 0) + .tie (var Nemotron.Axis.side) (num 1)) * .sum Nemotron.Axis.state (full * full) : Spec.Ex).free ⊆ Spec.varsOf c.ixs ∧
    (full * (upTo 48).pick c 0 Super.Shorter.factor).free ⊆ Spec.varsOf (tok S.B S.states) ∧ (.tie (var Super.MambaRules.window) (num 0) * S.stride i 17 +
      .tie (var Super.MambaRules.window) (num 1) * S.stride i 25 : Spec.Ex).free ⊆ tv [head, Super.MambaRules.window] := by
  refine ⟨by vars, by vars, ?_⟩
  unfold Scene.stride Super.MambaRules.total Super.MambaRules.carried; vars
theorem at_side {e : Env} {k} : vals (Function.update e Nemotron.Axis.side k) (S.choices i (.on [Nemotron.Axis.side])).ixs = vals e (S.choices i (.num k)).ixs := by
  simp only [Scene.choices, vals_append, vals_away (away (v := Nemotron.Axis.side) (fs := []) (by decide) nofun).1]; simp
section
variable {T : Breed} [Kit T.K] [Zn T.Z] [Kinded T.Z T.k] {wide : Bool}
def xPromised (j : ℕ) (wide : Bool) : Rules := { within := (S.ownPromised j wide).within.take 1 }
def XIs (T : Breed) (y : Atom.V) (x : Both) : Prop := Bordered y (T.k.tokens ++ (mixerHeads ++ headChannels)) ∧
  Zoned T.Z x (onHeads [cD]) y ((Super.stored S.B T.j "mamba/x/silu" S.channels).val x.W)
theorem convolved (a : Handed Z H w U old into r i ε wide T) (tab : T.K.tab (S.xTab T.j wide) ∈ tabs) :
    Does (byToken.V T.k "x" (mixerHeads ++ headChannels) (siluFields (xSilu wide)) false >>= fun t => StateT.lift (U.x T.k) >>= fun y =>
      silu.V t (xSilu wide) (y + 2 ^ 12 * w "x_bias")) fun y l =>
      Spoken H l ((ownNames T.j).take 2) (Told T.K (S.xTab T.j wide).own (xPromised T.j wide)) tabs (XIs T y) := by
  refine (channelTable T.K T.Z T.j "mamba/x/table" (if wide then 60 else 57) (by cases wide <;> decide +kernel)).bind fun t l₀ ⟨L, N, wd, A⟩ => .made a.x fun y hy => ?_
  refine Does.mono (Tending.silu (S := A) (H := H) (z := S.x + .num (2 ^ 12) * S.w "x_bias" [head, Nemotron.Axis.channel]) (cell T.j "mamba/x/silu") N.fielded
    (by cases wide <;> decide +kernel) (stores _ _) ⟨by vars, fun x _ k => ?_⟩) fun u l T₁ => ?_
  · have := hy x k; have := (a.known x k).2.1.channels "x_bias" (by simp); lit_at η e u j; simp
  refine ((tended L T₁ wd (fun x k => ⟨(a.known x k).1.fit, fun _ => k⟩) (R := (S.xTab T.j wide).own) (by alike [Scene.xTab, Super.stored, Super.entry])
    fun _ => ⟨_, tab, rfl, List.Subset.refl _⟩).then' fun x _ k => ⟨N.sized ▸ k.2.named.bounded, k.2.on⟩).mono (fun _ => id) .rfl fun x => told_same .rfl ?_
  rw [show siluBits (xSilu wide) = if wide then 21 else 20 by cases wide <;> decide +kernel]; exact .rfl
/-- What the kinds read of the shared tables. -/
structure Scanning (Z : Zone) (i : ℕ) (bc wts : Atom.V) (skip gain : Tensor.V) (hots : List Tensor.V) (x : Both) : Prop where
  bc : ∃ A, Bordered bc A ∧ Zoned Z x (atG [sideD, stateD]) bc ((Super.stored S.B i "mamba/bc/shifted" S.states).val x.W)
  wts : ∃ A, Bordered wts A ∧ Zoned Z x (onHeads [windowD]) wts ((Spec.Ex.leaf (cell i "mamba/steps/weights") (tok S.B S.heads ++ [.on [Super.MambaRules.window]])).val x.W)
  skip : Zoned Z x onHeads skip ((S.skip i).val x.W) ∧ ∀ u ∈ skip.axes, u.name = "slot" → u = slot
  (gain : Zoned Z x onHeads gain (((S.own i).number 43 42).val x.W)) (hots : Hots i Z x hots)
theorem closing [T.Z.Marks channels] (a : Handed Z H w U old into r i ε wide T) {s y bc wts skip gain hots H'} (but : into.But s 1) (o : ∀ a ∈ hots, Scan.Own a)
    (h : ∀ x, H' x → H x ∧ XIs T y x ∧ Scanning Z i bc wts skip gain hots x) :
    Ends S.B s H' (StateT.lift (Menu.View.own.V T.k bc) >>= fun b => StateT.lift (Menu.View.own.V T.k wts) >>= fun u =>
      StateT.lift (scan.V y b u (Menu.View.here.V T.k skip) hots) >>= fun z => entered.V T.k old >>= fun e => gated.V T.k w U wide z gain e s)
      ((ownNames T.j).drop 2 ++ T.names) (fun x => Told T.K (gateRules i ε T.j wide) (gatePromised T.j wide) x ∧ T.R x)
      ((gateTabs i T.j wide).map T.K.tab ++ T.tabs) T.step T.cap := by
  refine .made (makes_local (Y := T.Z)) fun b hb => .made (makes_local (Y := T.Z)) fun u hu => .made (makes_scan (i := i) (j := T.j)) fun z hz =>
    (Does.entered (B := S.B) (Z := T.Z)).bind ?_
  rintro e _ ⟨rfl, -, he⟩
  refine gated a but fun x k => ?_
  obtain ⟨p, ⟨q, q'⟩, ⟨_, b₁, b₂⟩, ⟨_, w₁, w₂⟩, sk, g, ht⟩ := h x k
  obtain ⟨F, -, R, W⟩ := a.known x p
  refine ⟨p, (hz (fun q m c => Kit.lacks q m (by simp_all)) F.fit o (W _ (ht.imp fun _ _ k => k.inside (a.sub _))) ⟨q.2.1, lights_tokens fun u m => .inl ?_⟩ q'
    (hb _ _ _ _ b₁ (b₂.inside (a.sub _))) (hu _ _ _ _ w₁ (w₂.inside (a.sub _))) (.here (sk.1.inside (a.sub _)).1
      ((sk.1.inside (a.sub _)).2.mono (List.Subset.refl _) fun _ _ k => k.2.1) sk.2) fun k => ?_).congr fun _ _ _ _ => ?_, g.inside (a.sub _), he r x R⟩
  · rw [bare_channels] at m; simp only [Dict.axes, List.flatMap_append, List.flatMap_cons, List.mem_append] at m ⊢; tauto
  · have n (v : Var) (h : v.name ∉ [0, 1, 2, 3, 4, 5, 8, 9, 10, 210, 211, 212]) : v ∉ S.past.free ++ (S.ahead k).free := fun m => by
      have p := away h (fs := [head]) (by simp); have q := away h (fs := []) nofun
      have z : v ∉ S.keys := fun m => by
        obtain ⟨q, c, rfl⟩ := List.mem_map.1 (G.vars ▸ m :); have := G.listed.vars.subset (List.mem_map_of_mem c); simp_all
      simp only [List.mem_append, Closed.past', Closed.ahead', tv] at m; tauto
    exact ⟨n _ (by decide), n _ (by decide)⟩
  · unfold Scene.skip; split <;> simp [Super.stored]
end
theorem own_told {j wide} : Told K (S.xTab j wide).own (xPromised j wide) x ∧ Told K (gateRules i ε j wide) (gatePromised j wide) x ↔
    Told K (ownRules i ε j wide) (S.ownPromised j wide) x := told_append.trans (told_same (by alike [gateRules, ownRules, gateTabs, Scene.ownTabs])
  (by alike [xPromised, gatePromised, Scene.ownPromised, List.take, List.tail_cons]))
theorem grown {s₁ s₂ : Menu.Stream.V} {a b c d} (h : Grown S.B into s₁ a b x) (h' : Grown S.B s₁ s₂ c d x) : Grown S.B into s₂ (a + c) (b + d) x :=
  ⟨fun f k => by simpa only [Ex.val_add, add_assoc] using h'.1 _ (h.1 f k), fun f => ⟨fun k => by simpa only [Ex.val_add, add_assoc] using (h'.2 _).1 ((h.2 f).1 k),
    fun k => by simpa using (h'.2 _).2 ((h.2 f).2 k)⟩⟩
variable {a b : Breed} [Kit a.K] [Zn a.Z] [Kinded a.Z a.k] [a.Z.Marks channels] [Kit b.K] [Zn b.Z] [Kinded b.Z b.k] [b.Z.Marks channels]
set_option maxHeartbeats 1600000 in
/-- **A state space block.** -/
theorem stateSpace (s : Shared K Z H w U i back m) (ha : Handed Z H w U old into r i ε false a) (hb : Handed Z H w U old into r i ε true b) :
    Ends S.B into H (stateSpace.V back m w U [(a.k, false), (b.k, true)] old into) (sharedNames i ++ (ownNames a.j ++ a.names) ++ (ownNames b.j ++ b.names))
      (fun x => Told K (sharedRules i) (S.promised i) x ∧ a.told i ε false x ∧ b.told i ε true x) ((S.tabs i).map K.tab ++ a.all i false ++ b.all i true)
      (a.step + b.step) (a.cap + b.cap) := by
  unfold Hybrid.stateSpace.V Super.Ends
  generalize hT : (S.tabs i).map K.tab ++ a.all i false ++ b.all i true = tabs
  have tab q (m : q ∈ S.tabs i) : K.tab q ∈ tabs := hT ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m))
  simp only [List.mapM_cons, List.mapM_nil]
  refine .assoc ((convolved ha (tabs := tabs) (by simp [← hT, Breed.all, Scene.ownTabs])).bind fun xa la Xa => .assoc (.assoc
    ((convolved hb (tabs := tabs) (by simp [← hT, Breed.all, Scene.ownTabs])).bind fun xb lb Xb => .pure_bind (.pure_bind ?_))))
  let c := Super.entry S.B i "mamba/bc/table" S.states; let full := Super.stored S.B i "mamba/bc/silu" S.states
  refine (Super.Does.byToken Z (A := Bd.group :: side :: states) c.table (groupsOf [sideD, stateD]) 0 ⟨List.cons_ne_nil _ _, by rw [states_eq]; rfl⟩
    (by rw [states_eq]; exact spare_group.trans (by decide +kernel))).bind fun t l₀ ⟨L, N⟩ => ?_
  have A : Berth K Z (atG [sideD, stateD]) t.grid c _ := berth [sideD, stateD] (Bd.group :: side :: states) i _ N .rfl (.of_eq bare_states)
  have e₀ : widthOf (inField "silu" (siluFields bcSilu) ++ [("rest", 15)]) = 98 := by decide +kernel
  have wd := N.width; rw [e₀] at L wd
  refine .assoc (Does.bind (Tending.silu (p := Part.part.V t "silu") (S := A) (H := H) (z := S.bc + .num (2 ^ 12) * S.w "bc_bias" [Nemotron.Axis.side, Nemotron.Axis.state])
    (cell i "mamba/bc/silu") N.fielded.left.part (by decide +kernel) (stores _ _) ⟨by unfold c; vars, fun x _ k => ?_⟩) fun y l₁ T₁ => .pure_bind ?_)
  · have := (s.known x k).2.2.1; have := (s.known x k).2.1.states; lit_at η e u j; simp
  let c' := S.choices i (.on [Nemotron.Axis.side])
  refine (Super.Does.words Z (A := [Bd.group, side]) c'.table (groupsOf [sideD]) 1 (spare_group.trans (by decide +kernel))).bind fun t' l₂ ⟨L', N'⟩ =>
    .made (makes_numbers' Names.bare) fun sd ⟨hs, _⟩ => ?_
  have A' : Berth K Z (atG [sideD]) t'.grid c' _ := berth [sideD] [Bd.group, side] i _ N' wordAxes_perm
  have e₁ : widthOf shorterFields = 147 := by decide +kernel
  have wd' := N'.width; rw [e₁] at L' wd'
  refine Does.bind (Tending.shorter (S := A') (H := fun x => A.Named x (cell i "mamba/bc/silu") y) (z := (16 * .tie (var Nemotron.Axis.side) (num 0) +
    .tie (var Nemotron.Axis.side) (num 1)) * .sum Nemotron.Axis.state (full * full)) N'.fielded ⟨bc_free.1, fun x _ k => ?_⟩) fun q l₃ T₃ => ?_
  · have f := k.on.mono (E := [stateD] ++ atG [sideD]) (by part_of)
    have := Zoned.sums' (A := states) [stateD] (f.mul f) (Dict.valid _) (by rw [bare_eq Names.bare]; simp [Dict.axes]) (KindZone.all (states ++ []))
    have : Is x (atG [sideD]) sd fun e => if e Nemotron.Axis.side = 0 then 16 else 1 := .shows hs fun η e m => by
      have : e Nemotron.Axis.side ≤ 1 := m.ok _
      rw [← m.get (v := Nemotron.Axis.side) (by simp)]; obtain z | z := Nat.le_one_iff_eq_zero_or_eq_one.1 this <;> simp [z]
    lit_at η e u j
    have : e Nemotron.Axis.side ≤ 1 := u.ok _
    obtain z | z := Nat.le_one_iff_eq_zero_or_eq_one.1 this <;>
      simp [z, full, c, Super.stored, Super.entry, Dict.vars, summed, Masks.masked_none (Kit.lacks.find (v := Nemotron.Axis.state))]
  have pk x (u : A'.Has x) (v : ℕ → ℤ) : Zoned Z x (atG [sideD]) (pick.V (markers t'.grid 0 47) ((List.range 48).map v)) (((upTo 48).pick c' 0 v).val x.W) :=
    u.2.pick (f := 0) (P := upTo 48) (by rw [wd']; decide) fun j le => by simp [Nat.lt_succ_of_le (show j ≤ 47 from le)]
  let Q x := Zoned Z x (atG [sideD]) q.1 (((upTo 48).pick c' 0 Super.Shorter.factor).val x.W) ∧ Zoned Z x (atG [sideD]) q.2 (((upTo 48).pick c' 0 Super.Shorter.exponent).val x.W)
  have hQ x (u : A'.Has x) (k : A.Named x (cell i "mamba/bc/silu") y) : Q x := by unfold Q; rw [post_of T₃ u k]; exact ⟨pk x u _, pk x u _⟩
  refine Does.bind (Tending.shift (S := A) (H := fun x => A.Named x (cell i "mamba/bc/silu") y ∧ Q x) (z := full * (upTo 48).pick c' 0 Super.Shorter.factor)
    (cell i "mamba/bc/shifted") (N.fielded.pick [("rest", 15)] 83) (by decide) (stores _ _) ⟨bc_free.2.1, fun x _ k => ?_⟩) fun bc l₄ T₄ => ?_
  · have := k.1.on; have := k.2.1.mono (E := atG [sideD, stateD]) (by part_of); lit_at η e u j; simp [full, c, Super.stored, Super.entry]
  have first : Spoken H (l₀ ++ (l₁ ++ ((l₂ ++ l₃) ++ l₄))) _ _ tabs fun x => Q x ∧ A.Named x (cell i "mamba/bc/shifted") bc :=
    opened L A ⟨wd, by decide⟩ (fun x k => (s.known x k).1.fit) ((Spoken.of T₁).append (fun x k => ⟨k.2.2, k.1⟩)
      ((tended L' T₃ ⟨wd', by decide⟩ (fun x k => ⟨(s.known x k.1.1).1.fit, fun _ => k.2⟩) (R := S.choiceRules i) (by alike [Scene.choiceRules, c', full])
        fun u => absurd (N'.on.hashed ▸ u) (by simp)).append (fun _ => id) (((Spoken.of T₄).mono (fun x k => ⟨k.1.1.2.2, k.1.2, hQ x k.2.1.2 k.1.2⟩) .rfl fun _ => .rfl).then'
          fun x k u => ⟨hQ x k.2.1.2 k.1.2, u⟩))) fun u => .two T₁ T₄ u (tab _ (.head _)) ⟨rfl, rfl⟩
      (by alike [Scene.bcTab, c, c', full, Super.stored, Super.entry, Nat.reduceSub, show min 88 111 = 88 from rfl])
      (fun x k g _ => ⟨k, fun u => ⟨u, hQ x (has_of L' A' (s.known x k).1.fit fun v j => g v (by simp [j])) u⟩⟩) ⟨by simp, fun _ j => by simp [j]⟩ (by simp [Scene.bcTab, Nemotron.prescribed])
  have bits := G.bits.2
  refine (headWords K Z (S.own i) i "mamba/steps/state" ((if S.far then 214 else 213) + 5 * S.m) (if S.far then (10 - S.m) % 4 else 3 - S.m) rfl
    ⟨by rw [state_width]; cases S.far <;> (simp; try omega), ?_, by split <;> omega, by simp [stateFields, inField, pieceFields]; decide +kernel⟩).bind fun st l₅ ⟨L₅, N₅, w₅, A₅⟩ => ?_
  · revert bits; generalize S.m = k; cases S.far <;> rintro ⟨u, v⟩ <;> [replace u := v rfl; skip] <;> interval_cases k <;> decide +kernel
  have F := StateAt.of N₅.fielded
  let H₁ x := (H x ∧ Q x ∧ A.Named x (cell i "mamba/bc/shifted") bc) ∧ Laid A₅ x
  have fx x (k : Q x) {u : Tensor.V} {z : ℤ} n (le : n ≤ 1) (h : Zoned Z x (atG [sideD]) u fun e => ((upTo 48).pick c' 0 Super.Shorter.exponent).val x.W e + z) :
      Zoned Z x onHeads (Tensor.fix.V u [side] n) fun e => (S.exponent i n).val x.W e + z :=
    ((Zoned.fix (A := [side]) (D := atG []) Nemotron.Axis.side (h.mono (E := sideD :: atG []) (by part_of)) (Dict.valid (sideD :: atG [])) le
      (Gate.free (KindZone.all [side]))).mono (E := onHeads) (by part_of)).congr fun _ _ _ _ => by simp [Scene.exponent, Pieces.pick, c', at_side]; rfl
  refine (gain (H := H₁) A₅ F (tab _ (by simp [Scene.tabs])) fun x k => ⟨k.2.2, (s.known x k.1.1).1, (s.known x k.1.1).2.1,
    (fx x k.1.2.1 (z := -(2 ^ 22 * 22)) 1 le_rfl (by have := k.1.2.1.2; lit_at η e u j; ring)).congr fun _ _ _ _ => by simp [sub_eq_add_neg]⟩).bind fun g l₆ P₆ => ?_
  refine (recurrence (H := fun x => H₁ x ∧ _) A₅ F ⟨fun x k => s.last x k.1.1.1, fun x k => s.opening x k.1.1.1, s.number.mono fun _ h x k => h x k.1.1.1⟩
    ⟨tab _ (by simp [Scene.tabs]), tab _ (by simp [Scene.tabs])⟩ fun x k => ⟨k.1.2.2, (s.known x k.1.1.1).1, (s.known x k.1.1.1).2.1, ?_,
      (fx x k.1.1.2.1 (z := 2 ^ 22 * 44) 0 (by decide) (by have := k.1.1.2.1.2; lit_at η e u j; ring)).congr fun _ _ _ _ => by simp, k.2⟩).bind fun z l₇ P₇ => ?_
  · obtain ⟨-, W, -, _⟩ := s.known x k.1.1.1; have := W.heads "step_scale" (by simp); have := W.heads "step_bias" (by simp); lit_at η e u j; simp [Scene.argument]
  refine .made (makes_mapOf Names.bare rfl) fun m₀ h₀ => .made (makes_mapOf Names.bare rfl) fun m₁ h₁ =>
    .one (Does.storedOn (cell i "mamba/steps/weights") (groupsOf [(head, hA), windowD]) ((Zone.Marks.sub (Z := Z) wordAxes_perm.subset).sized.1.1)) fun wts sw => ?_
  let U₆ x := (∃ t, FormOn t g.1 ∧ t.Fair ∧ Grid.sized.V t = wordAxes m mixerHeads) ∧
    Zoned Z x onHeads g.1 (((S.gains i).number 185 45 - .num (2 ^ 44) : Spec.Ex).val x.W) ∧ Zoned Z x onHeads g.2 (((S.gains i).plane 184).val x.W)
  let U₇ x := Zoned Z x onHeads z.1 ((K.sums (S.stride i 17)).val x.W) ∧ Zoned Z x onHeads z.2.1 ((K.sums (S.stride i 25)).val x.W) ∧
    Zoned Z x (onHeads [edgeD]) z.2.2 ((K.sums (S.edges i)).val x.W)
  let H₂ x := ((H₁ x ∧ U₆ x) ∧ U₇ x) ∧ NamedOn x (cell i "mamba/steps/weights") (groupsOf [(head, hA), windowD]) (wordAxes m (mixerHeads ++ [window])) wts
  have pm : (Readable.bare (mixerHeads ++ [window])).Perm (Dict.axes [(S.g, gA), (head, hA), windowD]) := .rfl
  have sp : Z.Spans (onHeads [windowD]) (wordAxes m (mixerHeads ++ [window])) := spans_kind (m := m) [(S.g, gA), (head, hA), windowD] pm wordAxes_perm
  have sl : Spells (onHeads [windowD]) (tok S.B [S.g, head, Super.MambaRules.window]) (groupsOf [(head, hA), windowD]) :=
    spells_with [(S.g, gA), (head, hA), windowD] rfl (List.Subset.refl _)
  have P₈ : Spoken (fun x => (H₁ x ∧ U₆ x) ∧ U₇ x) [.kept wts (cell i "mamba/steps/weights") (groupsOf [(head, hA), windowD])] [cell i "mamba/steps/weights"]
      (Told K { zero := [S.weightRule i] } {}) tabs (NamedOn · (cell i "mamba/steps/weights") (groupsOf [(head, hA), windowD]) (wordAxes m (mixerHeads ++ [window])) wts) := by
    refine ⟨by simp [Event.Inside], (Tells.keptK (K := K) (Dict.valid _) (.tie (var Super.MambaRules.window) (num 0) * S.stride i 17 +
      .tie (var Super.MambaRules.window) (num 1) * S.stride i 25) sl sw (covers_tok sw.1.1.2.1 ((wordAxes_perm.map _).trans (by
        rw [← Readable.bare, Inner.bare_with Z]; exact .rfl))) sp ⟨stores i _, Exactly.tok Kit.toks [(S.g, gA), (head, hA), windowD] fun _ => .rfl, bc_free.2.2⟩
      (fun x (k : (H₁ x ∧ U₆ x) ∧ U₇ x) => ⟨(s.known x k.1.1.1.1).1.fit, ?_⟩) (.nil fun _ => And.right)).mono (fun _ => id) .rfl (fun x _ => by simp [told_iff]; rfl) fun _ => id⟩
    have (n) {u : Atom.V} (h : Shows u ([] ++ [window]) fun η => if index [window] η = ([n] : List ℕ).getD (index [] η) 0 then 1 else 0) :
        Is x (onHeads [windowD]) u ((Spec.Ex.tie (var Super.MambaRules.window) (num n)).val x.W) := .shows h fun η e m => by
      rw [← m.get (v := Super.MambaRules.window) (by simp)]; simp
    have a := this 0 h₀; have b := this 1 h₁
    have := k.2.1.mono (E := onHeads [windowD]) (by part_of); have := k.2.2.1.mono (E := onHeads [windowD]) (by part_of)
    exact And.left (show Zoned Z x _ _ _ by lit_at η e u j; simp)
  refine (s.marks z.2.2 H₂ tabs (tab _ (by simp [Scene.tabs])) fun x k => ⟨k.1.1.1.1.1, (s.known x k.1.1.1.1.1).1, k.1.2.2.2⟩).bind fun hots l₉ ⟨ow, P₉⟩ => ?_
  let V x := Scanning Z i bc wts (2 ^ finer * g.1) (Grid.field.V st.grid (st.start ++ "gain")) hots x
  have second : Spoken (fun x => H x ∧ Q x ∧ A.Named x (cell i "mamba/bc/shifted") bc) (l₅ ++ (l₆ ++ (l₇ ++ ([_] ++ l₉)))) _ _ tabs V :=
    opened L₅ A₅ w₅ (fun x k => (s.known x k.1).1.fit) (P₆.append (fun _ => id) (P₇.append (fun x k => ⟨k.1, k.2.2.2⟩) (P₈.append (fun _ => id)
      (P₉.then' fun x k u => ?_)))) fun u => absurd (N₅.on.hashed ▸ u) (by simp)
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.foldlM_cons, List.foldlM_nil]
    let H₃ x := ((H x ∧ XIs a xa x) ∧ XIs b xb x) ∧ V x
    refine Does.bind (closing ha (H' := H₃) ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩ ow fun x k => ⟨k.1.1.1, k.1.1.2, k.2⟩) fun s₁ l₁₀ ⟨⟨c₁, b₁⟩, E₁⟩ =>
      Does.bind (closing hb (H' := H₃) b₁ ow fun x k => ⟨k.1.1.1, k.1.2, k.2⟩) fun s₂ l₁₁ ⟨⟨c₂, b₂⟩, E₂⟩ => .pure ?_
    have F₁ : Spoken H₃ l₁₀ _ _ tabs _ := ⟨c₁, E₁.mono (fun _ => id) .rfl (fun _ _ => .rfl) (by simp +contextual [← hT, Breed.all, Scene.ownTabs, gateTabs, List.subset_def, or_imp])⟩
    have F₂ : Spoken H₃ l₁₁ _ _ tabs _ := ⟨c₂, E₂.mono (fun _ => id) .rfl (fun _ _ => .rfl) (by simp +contextual [← hT, Breed.all, Scene.ownTabs, gateTabs, List.subset_def, or_imp])⟩
    have all := Xa.append (fun _ => id) (Xb.append (fun _ => And.left) ((first.append (H := fun x => (H x ∧ XIs a xa x) ∧ XIs b xb x) (fun _ k => k.1.1)
      (second.mono (fun _ k => ⟨k.1.1.1, k.2⟩) .rfl fun _ => .rfl)).append (fun _ => id)
        (F₁.append (fun _ => id) ((F₂.mono (fun _ => And.left) .rfl fun _ => .rfl).then' fun x k u => grown k.2 u))))
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at all ⊢
    refine ⟨⟨all.1, b₁.1.1 ▸ b₁.1.2.1 ▸ b₁.1.2.2 ▸ b₂.1, fun j lt ne => (b₂.2 j lt ne).trans (b₁.2 j lt ne)⟩, all.2.mono (fun _ => id) ?_ (fun x _ => ?_) fun _ => id⟩
    · have p (A A' B B' C N N' : List Nm) : (A ++ (B ++ (C ++ (A' ++ N ++ (B' ++ N'))))).Perm (C ++ (A ++ A' ++ N ++ (B ++ B' ++ N'))) :=
        List.perm_iff_count.2 fun _ => by simp only [List.count_append]; omega
      have := p ((ownNames a.j).take 2) ((ownNames a.j).drop 2) ((ownNames b.j).take 2) ((ownNames b.j).drop 2) (sharedNames i) a.names b.names
      simp only [List.take_append_drop, List.append_assoc] at this; exact this
    · simp only [told_append]
      rw [Breed.told, Breed.told, ← own_told, ← own_told, told_same (K := K) (R' := sharedRules i) (P' := S.promised i)]
      · exact ⟨fun ⟨a, b, c, ⟨d, e⟩, f, g⟩ => ⟨c, ⟨⟨a, d⟩, e⟩, ⟨b, f⟩, g⟩, fun ⟨c, ⟨⟨a, d⟩, e⟩, ⟨b, f⟩, g⟩ => ⟨a, b, c, ⟨d, e⟩, f, g⟩⟩
      · alike [sharedRules, Scene.tabs, Scene.hashed, Scene.bcTab, Scene.stateRules, walkRules, c, c', full, Super.stored, Super.entry, Nat.reduceSub, show min 88 111 = 88 from rfl]
      · alike [Scene.promised, c, Super.entry, show siluBits bcSilu = 20 by decide +kernel]
  obtain ⟨⟨t₆, f₆, g₆, s₆⟩, z₆, -⟩ := k.1.1.2
  refine ⟨⟨_, k.1.1.1.1.2.2.named.bounded, k.1.1.1.1.2.2.on⟩, ⟨_, k.2.bounded, k.2.on sl sp.1⟩, ⟨?_, fun v j n => ?_⟩, ?_, u⟩
  · lit_at η e u j; rw [finer, ← G.far, Scene.skip]; cases S.far <;> simp
  · rw [(show FormOn t₆ _ by form_on).axes.1, ← bare_masked.trans g₆.axes.2.1.unmasked.bare, ← Grid.sized.V, s₆] at j
    have j := (wordAxes_perm.map _).subset j; rw [← Readable.bare, Inner.bare_with Z] at j
    by_contra ne
    have y : Names ([card] ++ position ++ Readable.bare mixerHeads) _ := (inferInstance : Names ([card] ++ position ++ (gA ++ hA)) _)
    exact absurd (n ▸ y.sub.subset (List.mem_map_of_mem (a := v) (by simpa [tokens, ne, ← List.mem_append] using j))) (by decide +kernel)
  · rw [F.field ("gain", 43, 42) (by simp)]; exact .run k.1.1.1.2.2.2 (by have := F.width; dsimp only; omega)
end Readable.Direct.Mamba
