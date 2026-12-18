-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkHits.lean: the shut entries of the two proofs of a release (the setup's or a link's) against a guess from all else: the full offline view, all other labels and salts, files and public entries.
Labels and salts that aren't the release's own are fixed ones. About definitions, not programs.
-/
import Hide.Twin2.HitsStart
import Face.HidesLinks
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
variable {Weights Safeguard Verdict : Type}

/-- Own labels where "own" says so, fixed ones elsewhere; the same for salts. -/
def joinL (own : At → Prop) (ω₀ ω : At → Digest) (a : At) : Digest := if own a then ω a else ω₀ a
def joinS (own : HeldKey → Prop) (σ₀ σ : Salts2) : Salts2 := (fun k => if own k then σ.1 k else σ₀.1 k, fun k => if own k then σ.2 k else σ₀.2 k)
/-- What a link draws itself: all but anchor, seal, sample and commitment. -/
def linkOwn : At → Prop
  | .anchor _ _ | .seal _ _ | .sample _ _ | .commitment _ => False
  | _ => True
def linkOwnS : HeldKey → Prop
  | .anchor _ | .sealed => False
  | _ => True

def proofPub (P : Protocol Weights Safeguard Verdict) (o : List (Offline P.Name)) (t : ℕ × Tr) : Option (TreeShape × Finset ℕ) := if ∃ k, t.2 = .proof k then startPub P o t else none
theorem proofPub_mem {P : Protocol Weights Safeguard Verdict} {o t y} : y ∈ proofPub P o t ↔ (∃ k, t.2 = .proof k) ∧ y ∈ startPub P o t := by unfold proofPub; split_ifs with m <;> simp [m]

theorem proof_shut {Name Secret : Type} [DecidableEq Name] {ω : At → Digest} {s : ℕ} {part : Committed Name Secret} {hashes : Bytes} {H : Held Name} {helds : ℕ → Option (Held Name)} (here : helds s = some H) {e}
    (m : e ∈ heldLog ω s part hashes H) {s₀ b₀ a₀} (pf : e.1 = .proof s₀ b₀ a₀) (cls : startClass helds (fun s => tossesAt ω (At.proof s false)) e.1 = .shut) :
    ∃ k, ∃ o ∈ (heldPlay ω s H).sent[k]?, ∃ e' ∈ (TL.of ω (At.proof s false) k).shut o.2.1 o.2.2 (FlashProve.Compiler.opened (heldPlay ω s H).moves o.1), e'.2 = e.2 := by
  simp only [heldLog, List.mem_append, List.mem_flatMap, List.mem_singleton] at m
  rcases m with (((((m | ⟨j, -, m⟩) | m) | m) | m) | rfl) | m
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; cases pf
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; cases pf
  · rcases upper_in ω s e m with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] at pf <;> cases pf
  · simp only [pointA, chainA, cellA, labRun_bind, labRun_ask, labRun_pure, List.append_nil, List.mem_append, List.mem_singleton] at m
    rcases m with rfl | rfl <;> cases pf
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; cases pf
  · cases pf
  · exact (log_split (play := heldPlay ω s H) (now := fun a => startClass helds (fun s => tossesAt ω (At.proof s false)) a = .now)
      (fun a => by simp only [startClass, here, Option.elim_some]; rfl) (.refl _) (attempt_states ω _ _ _ _ _ _)).2 e (List.mem_append.2 m) (by rw [cls]; nofun)

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}

theorem coins_link (P : Protocol Weights Safeguard Verdict) (ω₀ ω : At → Digest) (i : ℕ) : (coinsOf (anchorShapes P) (joinL linkOwn ω₀ ω) i).root = (coinsOf (anchorShapes P) ω₀ i).root ∧
    (coinsOf (anchorShapes P) (joinL linkOwn ω₀ ω) i).point = (coinsOf (anchorShapes P) ω₀ i).point :=
  ⟨congrArg (fun t : TL => digestIn (t.root _) 0) (TL.of_congr fun _ => if_neg id), if_neg id⟩

/-- The premises of proofs_guess at a link: its law is later.draw at the setup's randomness, labels and salts. -/
theorem link_premises {later : LinkStrategies protocol Secrets Tape} {leak admits bounds sizes links opens} {hides : honest.Hides leak admits bounds} (more : honest.HidesLinks later hides links opens)
    (form : honest.FormLinks later links admits sizes) {n} (hn : n ∈ Set.Icc 1 links) {secrets string r} (starts : honest.Starts secrets string) (drawn : r ∈ (lawOf honest.sample).support)
    (ω₀ : At → Digest) (kept : honest.KeptOffline honest.first secrets string (coinsAt honest ω₀) r) :
    let P := later.after honest.first; let cm fresh := (honest.afterLink later n fresh).committers honest.first secrets r
    (∀ v, lawOf later.draw v ≠ 0 → ∀ ω, ∀ held ∈ (cm v).held string (coinsOf (anchorShapes P) (joinL linkOwn ω₀ ω)), Fit P sizes.oracles held) ∧
    ∀ ω (y : ℕ × ℕ × ℕ × ℕ) (g : List (Offline P.Name) → Bytes), let coins := coinsOf (anchorShapes P) (joinL linkOwn ω₀ ω)
      eventProbability (lawOf later.draw) {v | let play := (((cm v).held string coins)[y.1]?).map (Held.play · (coins y.1).tosses)
        (∀ entry ∈ ((cm v).held string coins).zipIdx, (entry.1.play (coins entry.2).tosses).result.2) ∧ ¬ (∃ one ∈ play, Play.Opens one y.2) ∧
          play.bind (Play.part · y.2) = some (g (((cm v).held string coins).zipIdx.map fun h => h.1.offline (coins h.2).tosses))} ≤ bounds.guess := by
  intro P cm
  have shapes : anchorShapes P = anchorShapes (protocol honest.first) := funext fun s => by
    simp only [anchorShapes, P, LinkStrategies.after, Protocol.via, Option.map_map]; rfl
  refine ⟨fun v nz ω held m => ?_, fun ω y g => ?_⟩
  · have mem : (r, v) ∈ (lawOf (honest.atLink later n).sample).support := by
      refine (congrArg PMF.support (Twin2.run_bind _ _ honest.sample)).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, drawn, ?_⟩
      exact (congrArg PMF.support (Twin2.run_bind _ _ later.draw)).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨v, nz, (PMF.mem_support_pure_iff ..).2 rfl⟩
    obtain ⟨a, b, -, -, c, d⟩ := ((form.after n hn).offline secrets string (coinsOf (anchorShapes P) (joinL linkOwn ω₀ ω)) starts (r, v) mem).2 held m
    exact ⟨⟨a.2.1, fun τ => (a.2.2 τ).2.2, b.2.2.2.1⟩, c, d⟩
  · have before : honest.BeforeLink secrets string (coinsAt honest ω₀) (coinsOf (anchorShapes P) (joinL linkOwn ω₀ ω)) r :=
      ⟨starts, drawn, kept, fun i => by have := coins_link P ω₀ ω i; rw [coinsAt, ← shapes]; exact this⟩
    exact (more.leaves n hn secrets string _ _ r before).shut y g

end FlashProve.Compiler.Twin2
