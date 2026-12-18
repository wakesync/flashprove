-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/HitsShownL.lean: proofs_guess (LinkHits) with the widest view: all labels and salts but the unshown ones of the proofs' trees, at any hashes.
-/
import Hide.Twin2.LinkHits
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
variable {Weights Safeguard Verdict : Type}

def showL (P : Protocol Weights Safeguard Verdict) (o : List (Offline P.Name)) (ω : At → Digest) (a : At) : Digest := if shownBy trAddr (proofPub P o) (.inr a) then ω a else default
def showU (P : Protocol Weights Safeguard Verdict) (o : List (Offline P.Name)) (σ : Salts2) (κ : (ℕ × Tr) × ℕ) : Bytes := if shownBy trAddr (proofPub P o) (.inl κ) then toSalts σ κ else []

/-- The shut inputs of the trees of played one-time proofs whose log is short and listed. -/
def proofShut (P : Protocol Weights Safeguard Verdict) (ω : At → Digest) (H : List (Held P.Name)) (S : Finset At) (N : ℕ) : Set BitString :=
  {y | (∀ entry ∈ H.zipIdx, Played ω entry.2 entry.1) ∧ ∃ hashes, (labRun ω (bothHeld P H hashes)).2.length ≤ N ∧ (∀ e ∈ (labRun ω (bothHeld P H hashes)).2, e.1 ∈ S) ∧
    ∃ e ∈ (labRun ω (bothHeld P H hashes)).2, (∃ s b a, e.1 = .proof s b a) ∧ startClass (H[·]?) (fun s => tossesAt ω (At.proof s false)) e.1 = .shut ∧ e.2.1 = y}

theorem to_of (u : (ℕ × Tr) × ℕ → Bytes) (κ) : toSalts (ofSalts u) κ = if κ.1.1 ≤ 1 ∧ (trKey κ.1.2 κ.2).isSome then u κ else [] := by
  obtain ⟨⟨s, t⟩, p⟩ := κ
  cases e : trKey t p with
  | none => simp [toSalts, e]
  | some k =>
    have := trKey_iff.1 e
    rcases s with _ | _ | s <;> simp [toSalts, e, saltsFor, ofSalts, this]

theorem shown_wider {P : Protocol Weights Safeguard Verdict} {o x} (h : shownBy trAddr (startPub P o) x) : shownBy trAddr (proofPub P o) x := by
  cases x with
  | inl κ => exact fun s m => h s (proofPub_mem.1 m).2
  | inr a => exact fun ⟨t, s, m, r⟩ => h ⟨t, s, (proofPub_mem.1 m).2, r⟩

/-- What the view fixes. -/
theorem shown_fixes {P : Protocol Weights Safeguard Verdict} {o ω ω' σ σ'} (lab : showL P o ω' = showL P o ω) (salt : showU P o σ' = showU P o σ) :
    (∀ a, shownBy trAddr (proofPub P o) (.inr a) → ω' a = ω a) ∧ ∀ κ, shownBy trAddr (proofPub P o) (.inl κ) → toSalts σ' κ = toSalts σ κ :=
  ⟨fun a sh => (if_pos sh).symm.trans ((congrFun lab a).trans (if_pos sh)), fun κ sh => (if_pos sh).symm.trans ((congrFun salt κ).trans (if_pos sh))⟩

theorem shown_guess {V X : Type} (P : Protocol Weights Safeguard Verdict) (p : PMF V) (cm : V → P.Committers) (string : List Bytes) {own ownS} (ω₀ σ₀) (hown : ∀ s b a, own (.proof s b a)) (hownS : ∀ a b, ownS (.proof a b))
    {keys O} (covers : Covers keys P.model.copies O) (S : Finset At) (pre : PMF X) (N : ℕ) {δ : ℝ≥0∞}
    (fit : ∀ v, p v ≠ 0 → ∀ ω, ∀ held ∈ (cm v).held string (coinsOf (anchorShapes P) (joinL own ω₀ ω)), Fit P O held)
    (shut : ∀ ω (y : ℕ × ℕ × ℕ × ℕ) (g : List (Offline P.Name) → Bytes), let coins := coinsOf (anchorShapes P) (joinL own ω₀ ω)
      eventProbability p {v | let play := (((cm v).held string coins)[y.1]?).map (Held.play · (coins y.1).tosses)
        (∀ entry ∈ ((cm v).held string coins).zipIdx, (entry.1.play (coins entry.2).tosses).result.2) ∧ ¬ (∃ one ∈ play, Play.Opens one y.2) ∧
          play.bind (Play.part · y.2) = some (g (((cm v).held string coins).zipIdx.map fun h => h.1.offline (coins h.2).tosses))} ≤ δ)
    (guess : X × List (Offline P.Name) × (At → Digest) × ((ℕ × Tr) × ℕ → Bytes) → BitString) :
    eventProbability ((labLaw S).bind fun ω => p.bind fun v => (saltsLaw keys).bind fun σ => pre.map fun x => (ω, v, σ, x))
      {(ω, v, σ, x) | let ω := joinL own ω₀ ω; let σ := joinS ownS σ₀ σ; let coins := coinsOf (anchorShapes P) ω; let helds := (cm v).held string coins
        let o := helds.zipIdx.map fun h => h.1.offline (coins h.2).tosses
        guess (x, o, showL P o ω, showU P o σ) ∈ proofShut P ω (((helds.map Held.trim).modify 0 (saltHeld keys σ.1)).modify 1 (saltHeld keys σ.2)) S N} ≤ 2 * O / 2 ^ 256 + N / 2 ^ 512 + 6 * O * N * δ := by
  let J := joinL own ω₀
  let K (u : (ℕ × Tr) × ℕ → Bytes) (κ : (ℕ × Tr) × ℕ) : Bytes := if ∀ k ∈ trKey κ.1.2 κ.2, ownS k then u κ else toSalts σ₀ κ
  have hK : ∀ σ, ofSalts (K (toSalts σ)) = joinS ownS σ₀ σ := fun σ => Prod.ext (funext fun k => by simp [K, ofSalts, joinS, toSalts, trKey_keyTr, saltsFor]) (funext fun k => by simp [K, ofSalts, joinS, toSalts, trKey_keyTr, saltsFor])
  let held ω v := (cm v).held string (coinsOf (anchorShapes P) (J ω))
  let τ (ω : At → Digest) s := tossesAt (J ω) (At.proof s false)
  let off ω v : List (Offline P.Name) := (held ω v).zipIdx.map fun h => h.1.offline (τ ω h.2)
  let trees := Finset.range 2 ×ˢ (Finset.range O).image Tr.proof
  let pos : Finset ((ℕ × Tr) × ℕ × ℕ) := (Finset.range 2 ×ˢ Finset.range O ×ˢ spots N).image fun y => ((y.1, .proof y.2.1), y.2.2)
  let room (o : List (Offline P.Name)) : Prop := ∑ t ∈ trees, ((proofPub P o t).elim 0 fun y => (addrs y.1).length) ≤ N ∧ ∀ t, ∀ y ∈ proofPub P o t, ∀ a ∈ addrs y.1, trAddr t a ∈ S
  let F : Forest (V × X) (ℕ × Tr) At (List (Offline P.Name) × X) (X × List (Offline P.Name) × (At → Digest) × ((ℕ × Tr) × ℕ → Bytes)) :=
    ⟨trAddr, fun v ω => (off ω v.1, v.2), fun v ω => (∀ entry ∈ (held ω v.1).zipIdx, (entry.1.play (τ ω entry.2)).result.2) ∧ room (off ω v.1),
      fun v ω t p => ((held ω v.1)[t.1]?).elim [] fun h => (trLeaves h (τ ω t.1) t.2 p).2, fun o => proofPub P o.1, fun z => (z.1.2, off z.2.2 z.1.1, showL P (off z.2.2 z.1.1) (J z.2.2), showU P (off z.2.2 z.1.1) (ofSalts (K z.2.1)))⟩
  have get : ∀ ω v s, (off ω v)[s]? = ((held ω v)[s]?).map fun h : Held P.Name => h.offline (τ ω s) := fun ω r s => by
    refine (List.getElem?_map ..).trans ?_
    rw [List.getElem?_zipIdx, Option.map_map, Nat.zero_add]; rfl
  have facts : ∀ ω v, p v ≠ 0 → ∀ t, ∀ y ∈ proofPub P (off ω v) t, ∃ h ∈ (held ω v)[t.1]?, (t.1 = 0 ∨ t.1 = 1) ∧ ∃ k < O, t.2 = .proof k ∧ ∃ o ∈ (h.play (τ ω t.1)).sent[k]?,
      y = (o.2.1, FlashProve.Compiler.opened (h.play (τ ω t.1)).moves o.1) ∧ o.2.1.Carries o.2.2 := fun ω v nz ⟨s, t⟩ y hy => by
    obtain ⟨⟨k, rfl⟩, hy⟩ := proofPub_mem.1 hy
    simp only [startPub, get, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨q, hq, _, ⟨h, hh, rfl⟩, hy⟩ := hy
    have f := fit v nz ω h (List.mem_of_getElem? hh)
    obtain ⟨o, ho, rfl⟩ := pubOf_play hy
    exact ⟨h, hh, (partAt_lt hq).1, k, (List.getElem?_eq_some_iff.1 ho).1.trans_le (f.few _), rfl, o, ho, rfl, regular_sent _ _ _ _ _ [] [] f.regular nofun o (List.mem_of_getElem? ho)⟩
  have blind : ∀ v ω ω' a, (∀ b, b ≠ a → ω' b = ω b) → ¬ shownBy trAddr (proofPub P (off ω v.1)) (.inr a) →
      (F.kept v ω → F.kept v ω' ∧ F.view v ω' = F.view v ω) ∧ ∀ u, F.out (v, u, ω') = F.out (v, u, ω) := fun v ω ω' a d un => by
    obtain ⟨t, y, hy', l, hl, rfl, no⟩ := not_not.1 un
    obtain ⟨⟨k, e⟩, hy⟩ := proofPub_mem.1 hy'
    have h : ∀ a, a ≠ trAddr t l → J ω' a = J ω a := fun a ne => if_congr Iff.rfl (d a ne) rfl
    have h' := fun a (sh : shownBy trAddr (startPub P (off ω v.1)) (.inr a)) => h a fun q => sh ⟨t, y, hy, l, hl, q, no⟩
    have c := coins_blind _ h'
    have c' : τ ω' = τ ω := funext fun s => congrArg (fun x => (x s).tosses) c
    have m : showL P (off ω v.1) (J ω') = showL P (off ω v.1) (J ω) := funext fun a => if_ctx_congr Iff.rfl (fun sh => h a fun q => sh ⟨t, y, hy', l, hl, q, no⟩) fun _ => rfl
    dsimp only [F, off, held] at m ⊢
    rw [c, c', m]
    exact ⟨fun k => ⟨k, rfl⟩, fun u => rfl⟩
  have ok : F.Ok (both p pre) (treeKeysOf keys) S trees pos N δ :=
    { inj := fun _ _ _ e => (trAddr_inj e).2
      apart := fun v ω a d k un => (blind v ω _ a (fun _ ne => dif_neg ne) un).1 k
      salt := fun v u ω κ s _ un => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun κ' => if_ctx_congr Iff.rfl (fun sh => ?_) fun _ => rfl)))
        have ne : κ' ≠ κ := fun q => un (q ▸ sh)
        rw [to_of, to_of]
        exact if_congr Iff.rfl (if_congr Iff.rfl (dif_neg ne) rfl) rfl
      label := fun v u ω a d _ un => (blind v ω _ a (fun _ ne => dif_neg ne) un).2 u
      reads := fun v v' u ω _ _ e => by simp only [F, Prod.mk.injEq] at e ⊢; rw [e.1, e.2]; exact ⟨rfl, rfl, rfl, rfl⟩
      few := fun v ω _ k => k.2.1
      form := fun v ω z k t y hy => by
        obtain ⟨h, hh, st, n, lt, e, o, -, rfl, cr⟩ := facts ω v.1 (both_ne z).1 t y hy
        refine ⟨⟨cr.2.1, cr.2.2.1⟩, fun q b _ => ?_, k.2.2 t _ hy, fun q j part w => ?_⟩
        · refine List.mem_flatMap.2 ⟨_, covers.proof n lt q (b.trans_le cr.2.1), ?_⟩
          obtain ⟨s, t⟩ := t
          cases e
          rcases st with rfl | rfl <;> simp [keyTr]
        · have mem : t ∈ trees := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), by simp [e, lt]⟩
          refine Finset.mem_image.2 ⟨(t.1, n, q, j), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_product.2 ⟨Finset.mem_range.2 lt, bare_spots cr.1 ?_ w⟩⟩, by rw [← e]⟩
          refine le_trans ?_ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) mem).trans k.2.1)
          rw [show proofPub P _ t = _ from hy]; rfl
      shut := fun ω t q j g => by
        let k := match t.2 with | .proof k => k | _ => 0
        refine le_trans (event_mono fun v nz ⟨a, y, hy, w⟩ => ?_) (guess_kernel (k := fun _ => pre) (view := off ω) (E := fun r b => (∀ entry ∈ (held ω r).zipIdx, (entry.1.play (τ ω entry.2)).result.2) ∧
          ¬ (∃ one ∈ ((held ω r)[t.1]?).map (Held.play · (τ ω t.1)), Play.Opens one (k, q, j)) ∧ (((held ω r)[t.1]?).map (Held.play · (τ ω t.1))).bind (Play.part · (k, q, j)) = some b)
          (fun g => shut ω (t.1, k, q, j) g) (fun _ => pre) (fun _ _ _ _ => rfl) fun o x => g (o, x))
        obtain ⟨h, hh, -, n, -, e, o, ho, rfl, cr⟩ := facts ω v.1 (both_ne nz).1 t y hy
        obtain rfl : k = n := by simp only [k, e]
        have w' := (show F.content v ω t = contentOf (h.play (τ ω t.1)) k from funext fun p => by
          simp only [F, Option.mem_def.1 hh, Option.elim_some, e, trLeaves, contentOf, Option.mem_def.1 ho, Option.map_some, Option.getD_some]) ▸ w
        simp only [Set.mem_ofPred_eq, Option.mem_def.1 hh, Option.map_some, Option.bind_some, Option.mem_def, Option.some.injEq, exists_eq_left']
        exact ⟨a.1, (bare_part ho cr w').2, (bare_part ho cr w').1⟩ }
  have law : ((labLaw S).bind fun ω => p.bind fun r => (saltsLaw keys).bind fun σ => pre.map fun x => (ω, r, σ, x)) =
      (both (both p pre) (both (saltsLaw keys) (labLaw S))).map fun z => (z.2.2, z.1.1, z.2.1, z.1.2) := by
    simp only [both, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun r => ?_)
    rw [PMF.bind_comm, PMF.bind_comm pre]
    exact congrArg _ (funext fun σ => PMF.bind_comm ..)
  have law' : both (both p pre) (both ((saltsLaw keys).map toSalts) (labLaw S)) = (both (both p pre) (both (saltsLaw keys) (labLaw S))).map fun z => (z.1, toSalts z.2.1, z.2.2) := by
    simp only [both, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine le_trans ?_ ((ok.guess' (salts_stable keys) guess).trans ?_)
  · rw [law, law', event_map, event_map]
    refine event_mono fun z nz hE => ?_
    obtain ⟨⟨r, x⟩, σ', ω⟩ := z
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hE ⊢
    obtain ⟨played, hashes, few, inside, e, he, ⟨s₀, b₀, a₀, pf⟩, cls, y⟩ := hE
    have nz := (both_ne (both_ne nz).1).1
    set σ := joinS ownS σ₀ σ'
    obtain ⟨kept, -⟩ := both_shown P string (J ω) σ hashes (cm r) covers (fit r nz ω) played
    set H := (((held ω r).map Held.trim).modify 0 (saltHeld keys σ.1)).modify 1 (saltHeld keys σ.2)
    have at_ : ∀ s h p, (held ω r)[s]? = some h → p ∈ partAt P s → Like p.2 h → H[s]? = some (saltHeld keys (saltsFor σ s) h.trim) ∧ Like p.2 (saltHeld keys (saltsFor σ s) h.trim) ∧
        (heldPlay (J ω) s (saltHeld keys (saltsFor σ s) h.trim)).moves = (h.play (τ ω s)).moves ∧
        (labRun (J ω) (heldA s p.2 (hashAt hashes s) (saltHeld keys (saltsFor σ s) h.trim))).2.Perm (heldLog (J ω) s p.2 (hashAt hashes s) (saltHeld keys (saltsFor σ s) h.trim)) := fun s h p hh hp like => by
      have e : H[s]? = some (saltHeld keys (saltsFor σ s) h.trim) := by rcases (partAt_lt hp).1 with rfl | rfl <;> simp [H, saltsFor, hh]
      have pl := played (_, s) (List.mem_zipIdx_iff_getElem?.2 e)
      exact ⟨e, Like.salt _ like.trim, by rw [heldPlay, play_saltHeld, play_trim (fit r nz ω h (List.mem_of_getElem? hh)).regular], (held_replay (J ω) s _ (Like.salt _ like.trim) pl.finds pl.kept).2⟩
    have log := both_log (protocol := P) (J ω) H hashes
    replace few : (labRun (J ω) (bothHeld P H hashes)).2.length ≤ N := few
    replace inside : ∀ e ∈ (labRun (J ω) (bothHeld P H hashes)).2, e.1 ∈ S := inside
    replace he : e ∈ (labRun (J ω) (bothHeld P H hashes)).2 := he
    rw [log] at few inside he
    have pub : ∀ s h p, (held ω r)[s]? = some h → p ∈ partAt P s → ∀ t, startPub P (off ω r) (s, t) = trPub (infoOf p.2) (h.play (τ ω s)).moves t := fun s h p hh hp t => by
      simp only [startPub, get, hh, Option.mem_def.1 hp, Option.map_some, Option.bind_some]; rfl
    refine ⟨⟨kept, le_trans ?_ few, fun ⟨s, t⟩ z hz a ha => ?_⟩, ?_⟩
    · rw [Finset.sum_product, List.length_flatMap, show Finset.range 2 = [0, 1].toFinset from rfl, List.sum_toFinset _ (by decide)]
      refine List.sum_le_sum fun s _ => ?_
      cases hh : (held ω r)[s]? with
      | none => simp [proofPub, startPub, get, hh]
      | some h =>
        obtain ⟨p, hp, like⟩ := like_at _ _ _ hh
        obtain ⟨a, -, c, d⟩ := at_ s h p hh hp like
        rw [show partAt P s = some p from hp, a, Option.elim_some, Option.elim_some, d.length_eq]
        refine le_trans ?_ (trees_length O)
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), c]
        refine le_trans (Finset.sum_le_sum fun t m => ?_) (le_add_self.trans le_add_self)
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m
        rw [proofPub, if_pos ⟨k, rfl⟩, pub s h p hh hp]
    · obtain ⟨h, hh, -⟩ := facts ω r nz _ z hz
      obtain ⟨p, hp, like⟩ := like_at _ _ _ hh
      obtain ⟨b, -, c, d⟩ := at_ s h p hh hp like
      have hz := pub s h p hh hp t ▸ (proofPub_mem.1 hz).2
      obtain ⟨e', m, rfl⟩ := List.mem_map.1 (log_addrs (tl fun l => J ω (trAddr (s, t) l)) z.1 (trLeaves (saltHeld keys (saltsFor σ s) h.trim) (τ ω s) t) ▸ ha)
      refine inside (_, e'.2) (List.mem_flatMap.2 ⟨s, by rcases (partAt_lt hp).1 with rfl | rfl <;> simp, ?_⟩)
      simp only [Option.mem_def.1 hp, b, Option.elim_some]
      exact d.symm.subset (tree_in t (c ▸ hz) e' m)
    · obtain ⟨s, -, he⟩ := List.mem_flatMap.1 he
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun n : partAt P s = none => by simp [n] at he
      obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 fun n : (held ω r)[s]? = none => by
        have : H[s]? = none := by simpa [H] using n
        simp [hp, this] at he
      obtain ⟨p', hp', like⟩ := like_at _ _ _ hh
      cases Option.mem_unique hp' hp
      obtain ⟨a, b, c, d⟩ := at_ s h p hh hp like
      simp only [hp, a, Option.elim_some] at he
      obtain ⟨k, o, ho, e', m, q⟩ := proof_shut (helds := (H[·]?)) a (d.subset he) pf cls
      rw [heldPlay, play_saltHeld, play_trim (fit r nz ω h (List.mem_of_getElem? hh)).regular] at ho m
      rw [Option.mem_def, sentAll_get, Option.map_eq_some_iff] at ho
      obtain ⟨o, ho, rfl⟩ := ho
      have hz : (o.2.1, FlashProve.Compiler.opened (h.play (τ ω s)).moves o.1) ∈ proofPub P (off ω r) (s, .proof k) := proofPub_mem.2 ⟨⟨k, rfl⟩, by
        rw [pub s h p hh hp, trPub, pubOf, ← show (h.play (τ ω s)).sent.map _ = oraclesOf (h.play (τ ω s)).moves from play_sent _ _ _ [] [] rfl, List.getElem?_map, Option.mem_def, ho]; rfl⟩
      obtain ⟨h', hh', st, n, lt, en, o', ho', -, cr⟩ := facts ω r nz _ _ hz
      cases Option.mem_unique hh' hh
      cases en
      cases Option.mem_unique ho' ho
      refine ⟨(s, .proof k), Finset.mem_product.2 ⟨Finset.mem_range.2 (by rcases st with (e | e) <;> simp_all), by simp [lt]⟩, _, hz, e', ?_, ?_⟩
      · have lab : (tl fun l => ω (trAddr (s, .proof k) l)) = TL.of (J ω) (At.proof s false) k :=
          congrArg tl (funext fun l => show ω _ = J ω (At.proof s false (l.ad k)) from (if_pos (hown ..)).symm)
        rw [shutOf, lab, TL.shut, log_salts _ _ (leaf' := (saltsAt (proofKeys keys) (fun κ => saltsFor σ s (.proof κ.1 κ.2)) k o).2.2) fun q b => ?_]
        · exact m
        have mp : (k, q) ∈ proofKeys keys := List.mem_filterMap.2 ⟨_, covers.proof k lt q (b.trans_le cr.2.1), rfl⟩
        have b : q < o.2.1.leaves := b
        simp only [F, hh, Option.elim_some, toSalts, trKey, Option.map_some, Option.getD_some, trLeaves, show (h.play (τ ω s)).sent[k]? = some o from ho, saltsAt, mp, b, true_and, and_true]
        refine ⟨by split_ifs <;> rfl, fun w => ?_⟩
        rw [if_pos (by exact w)]
        rcases st with e | e <;> cases e <;> simp [saltsFor, σ, joinS, hownS]
      · refine (congrArg Prod.fst q).trans (y.trans (congrArg guess ?_))
        simp only [F, hK]
        rfl
  · gcongr
    · have : trees.card ≤ 2 * O := by rw [Finset.card_product, Finset.card_range]; exact Nat.mul_le_mul_left 2 (Finset.card_image_le.trans_eq (Finset.card_range _))
      exact_mod_cast this
    · have : pos.card ≤ 6 * O * N := Finset.card_image_le.trans (by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
        exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (card_spots N))).trans_eq (by ring))
      exact_mod_cast this

end FlashProve.Compiler.Twin2
