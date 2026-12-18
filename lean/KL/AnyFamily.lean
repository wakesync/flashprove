-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyFamily.lean: one family of first steps for any set of protocols in which equal first bytes mean equal proofs. After FaceProof/ChargedOnce/Family of the library. -/
import KL.AnySide
set_option autoImplicit false
noncomputable section
namespace KL.AnyFiles
open FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {N O V I : Type} [DecidableEq N] {h : Hash} {H L : Log}
/-- A commitment with its link, at a string. -/
structure Side (N : Type) where
  part : Committed N Unit
  link : LinkProof N
  Sep : Oracle → Bytes → Prop
  tied : Oracle → Bytes × Bytes → Oracle → Prop
  /-- Name, tree and root of a public word that the one-time proof queries, and what it takes as true of it. -/
  key : Option (N × TreeShape × Bytes) := none
  granted : Oracle → Prop := fun _ => True
abbrev Prices := (Bytes → List ℝ≥0∞) × (Bytes → List ℝ≥0∞) × (Oracle → Prop)
def Side.Sound (d : Side N) (round : ℝ≥0∞) (fine : Prop) (w : Prices) : Prop := d.part.Regular round w.1 ∧ (d.part.via d.link).Regular round w.2.1 ∧ (fine → ∀ a p, d.part.anchor.2.Holds a → p.length = 32 → d.Sep a p →
  (∀ z, (∀ k ∈ d.key, k.2.1.Holds z) → d.granted z → Establishes d.part (d.key.toList.map (·.1, z)) [] w.1 w.2.2 d.tied a p) ∧ (d.part.via d.link).TiesAt [] w.2.1 (fun a data copy => w.2.2 a → d.tied a data copy) a p)
def most (errors : Bytes → List ℝ≥0∞) : ℝ≥0∞ := ⨆ o, (errors o).sum
def Prices.cost (w : Prices) : ℝ≥0∞ := most w.1 + most w.2.1
/-- The proof of a batch, at a string. -/
structure Top (N O : Type) where
  (copy copy' : N × TreeShape)
  (slots masks : ℕ)
  rounds : Bytes → Bytes × Bytes → Bytes × Bytes → Rounds N O
  claim : Bytes × Bytes → Bytes × Bytes → Oracle → Oracle → (ℕ → Sealed) → O → Prop
  /-- Name, tree and root of a public word, and what the proof takes as true of it. -/
  key : Option (N × TreeShape × Bytes) := none
  granted : Oracle → Prop := fun _ => True
def Top.Sound (t : Top N O) (round : ℝ≥0∞) (fine : Prop) (errors : Bytes → List ℝ≥0∞) : Prop := (∀ o a b, (t.rounds o a b).Regular round (errors o) 0 0) ∧
  (fine → ∀ o a b x y slots z, t.copy.2.Holds x → t.copy'.2.Holds y → (∀ k ∈ t.key, k.2.1.Holds z) → t.granted z →
    (t.rounds o a b).Enforces (t.claim a b x y slots) ([(t.copy.1, x), (t.copy'.1, y)] ++ t.key.toList.map (·.1, z)) (errors o))
/-- A public word behind a seal (root, sample, answers) and an ID that anyone brings, with the error of the sample. -/
structure Key (N : Type) where
  name : N
  shape : TreeShape
  (frame id stamp : Bytes)
  error : ℝ≥0∞
namespace Key
variable (k : Key N)
def root : Bytes := k.stamp.take 32
def sample : Bytes := (k.stamp.drop 32).take 32
def part : Committed N Unit := ⟨k.frame, [], [], "index", (k.name, k.shape), (k.name, k.shape), 1, 0, 0, Unit, fun _ _ _ _ => ([], []), "sample3", k.frame, k.name, 0, 0, fun _ _ _ _ => ([], []), fun _ _ => .reject, fun _ _ _ => true⟩
/-- **The ID is that of frame and seal, and the sample follows root and frame.** -/
def check : Check Unit := do
  guard (64 ≤ k.stamp.length)
  let d ← Compiler.hash (tagged 9 k.stamp)
  let c ← Compiler.hash (tagged 7 (k.frame ++ d))
  let z ← k.part.point k.root
  guard (c = k.id ∧ z = k.sample)
def Under (L : Log) : Prop := 64 ≤ k.stamp.length ∧ ∃ d c : Dig, c.bytes = k.id ∧ (tagged 9 k.stamp, d) ∈ L ∧ (tagged 7 (k.frame ++ d.bytes), c) ∈ L
end Key
def rootOf (k : Option (Key N)) : Option (N × TreeShape × Bytes) := k.map fun k => (k.name, k.shape, k.root)
/-- The key as the check of a one-time file takes it. -/
def heldBy {S : Type} (part : Committed N S) (link : LinkProof N) (k : Option (Key N)) : Option (Paths.Once N) := k.map fun k => ⟨k.name, k.shape, k.root, part.configuration, part.rounds, link.rounds⟩
/-- A witness that costs hardly more than any other. -/
def cheap {α : Type} [Nonempty α] (P : α → Prop) (cost : α → ℝ≥0∞) : α := Classical.epsilon fun a => P a ∧ ∀ b, P b → cost a ≤ cost b + 1 / 2 ^ 256
theorem cheap_ok {α : Type} [Nonempty α] {P : α → Prop} (cost : α → ℝ≥0∞) {b} (k : P b) : P (cheap P cost) ∧ cost (cheap P cost) ≤ cost b + 1 / 2 ^ 256 := by
  refine (fun q => ⟨q.1, q.2 b k⟩) (Classical.epsilon_spec (p := fun a => P a ∧ ∀ b, P b → cost a ≤ cost b + 1 / 2 ^ 256) ?_)
  by_cases top : ⨅ a : Subtype P, cost a = ⊤
  · exact ⟨b, k, fun c m => by rw [iInf_eq_top.1 top ⟨c, m⟩]; exact le_top⟩
  · obtain ⟨a, lt⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right top (b := 1 / 2 ^ 256) (by simp))
    exact ⟨a, a.2, fun c m => lt.le.trans (add_le_add (iInf_le (fun a : Subtype P => cost a) ⟨c, m⟩) le_rfl)⟩
abbrev form' : PromptForm := ⟨List.tail, fun _ => [], List.tail⟩
/-- A protocol with a safeguard and links, and what its proofs are to show. -/
structure Member (N O V : Type) where
  (W G : Type)
  pieces : List Bytes
  model : Committed N W
  guard : Committed N G
  (link link' : LinkProof N)
  configuration : Bytes
  (slots masks verdictMasks : ℕ)
  rounds : List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Rounds N O
  holds : O → ℕ → Bytes → List Token → List Token → Bool
  verdict : O → ℕ → Bytes → Option V
  extract : Oracle → Option W
  extract' : Oracle → Option G
  (Sep Sep' : Oracle → Bytes → Prop)
  /-- What the one-time proofs and the batch's proof enforce, by the values of the string's pieces. -/
  tied : (Bytes → Dig) → Bool → Oracle → Bytes × Bytes → Oracle → Prop
  shown : (Bytes → Dig) → Bytes × Bytes → Bytes × Bytes → Oracle → Oracle → (ℕ → Sealed) → O → Prop
  claim : W → List Token → List Token → Prop
  IsRight : W → G → List Token → List Token → V → Prop
  /-- The rounds may query a public word. The sample parts it, once the log knows what the key's frame names. -/
  key : Option (Key N) := none
  Parts : (Bytes → Dig) → Oracle → Bytes → Prop := fun _ _ _ => True
  Knows : Log → Prop := fun _ => True
  /-- The same for the one-time proofs of model (false) and safeguard (true). -/
  onceKey : Bool → Option (Key N) := fun _ => none
  OnceParts : Bool → (Bytes → Dig) → Oracle → Bytes → Prop := fun _ _ _ _ => True
  OnceKnows : Bool → Log → Prop := fun _ _ => True
def bare {S : Type} (part : Committed N S) (s : List Bytes) : Committed N Unit :=
  { part with Randomness := Unit, leaf := fun _ _ _ _ => ([], []), answer := fun _ _ _ _ => ([], []), rounds := fun _ => part.rounds s }
namespace Member
variable (m : Member N O V) (σ : Bytes → Dig)
abbrev protocol : LinkedProtocol m.W m.G V :=
  ⟨⟨N, O, ProofFiles, id, m.pieces, m.model, some m.guard, m.configuration, "batch", m.slots, form', m.rounds, fun _ => m.masks, fun _ o s x _ => m.holds o s x, m.verdictMasks, m.verdict⟩, m.link, m.link'⟩
def Right (w : m.W) (g : m.G) (prompt output : List Token) (read : Option V) : Prop := m.claim w prompt output ∧ ∀ v ∈ read, m.IsRight w g prompt output v
def goal (w : m.W) (found : Option m.G) (o : O) (slot : ℕ) (e : Sealed) : Prop :=
  ∀ prompt : List Token, prompt.tail = e.prompt → m.holds o slot e.masks prompt e.output → ∃ g ∈ found, m.Right w g prompt e.output (m.verdict o slot e.verdictMasks)
def string : List Bytes := m.pieces.map (σ · |>.bytes)
def side : Bool → Side N
  | false => ⟨bare m.model (m.string σ), ⟨m.link.label, fun _ => m.link.rounds (m.string σ)⟩, m.Sep, m.tied σ false, rootOf (m.onceKey false), fun z => ∀ k ∈ m.onceKey false, m.OnceParts false σ z k.sample⟩
  | true => ⟨bare m.guard (m.string σ), ⟨m.link'.label, fun _ => m.link'.rounds (m.string σ)⟩, m.Sep', m.tied σ true, rootOf (m.onceKey true), fun z => ∀ k ∈ m.onceKey true, m.OnceParts true σ z k.sample⟩
def top : Top N O := ⟨m.model.copy, m.guard.copy, m.slots, m.masks, m.rounds (m.string σ), m.shown σ, m.key.map fun k => (k.name, k.shape, k.root), fun z => ∀ k ∈ m.key, m.Parts σ z k.sample⟩
/-- The keys of batch (none) and one-time proofs. -/
def keyAt : Option Bool → Option (Key N) | none => m.key | some b => m.onceKey b
def PartsAt : Option Bool → (Bytes → Dig) → Oracle → Bytes → Prop | none => m.Parts | some b => m.OnceParts b
def KnowsAt : Option Bool → Log → Prop | none => m.Knows | some b => m.OnceKnows b
def takes (s : Option Bool) : Check Unit := (m.keyAt s).elim (pure ()) Key.check
def errs (s : Option Bool) : ℝ≥0∞ := (m.keyAt s).elim 0 (·.error)
/-- The checks of all seals, and their errors. -/
def front : Check Unit := m.takes none >>= fun _ => m.takes (some false) >>= fun _ => m.takes (some true)
def sampling : ℝ≥0∞ := m.errs none + (m.errs (some false) + m.errs (some true))
def resolve (c : Commitment × Commitment) (files : ProofFiles) (links : LinkFiles) : Check (ProofFiles × KeptDigests) := Paths.resolve m.protocol.toProtocol m.protocol.links (heldBy m.model m.link (m.onceKey false), heldBy m.guard m.link' (m.onceKey true)) c files links
/-- **The check of a batch**, with links, and under the keys that there are. -/
def batch (c : Commitment × Commitment) (files : ProofFiles) (links : LinkFiles) : Check (Bytes × O) := m.front >>= fun _ => m.resolve c files links >>= fun r => match m.key with
  | none => m.protocol.checkBatch c r.1 r.2
  | some k => Paths.Key.batch (P := m.protocol.toProtocol) ⟨k.name, k.shape, k.root, m.rounds⟩ c r.1 r.2
/-- No one-time proof has a key. -/
def Direct : Prop := ∀ b, m.onceKey b = none
omit [DecidableEq N] in
theorem sampling_direct {m : Member N O V} (d : m.Direct) : m.sampling = m.key.elim 0 (·.error) := by simp only [sampling, errs, keyAt, d _, Option.elim_none, add_zero]
def Points (τ : Log) (s : Option Bool) (k : Key N) : Prop := k ∈ m.keyAt s ∧ m.KnowsAt s τ ∧ ∃ r : Bytes, r.length = 32 ∧ site τ = firstInput "sample3" (r ++ k.frame)
end Member
abbrev Step := Option (Bool × Option Bool)
def label : Step → String
  | none => "batch" | some (false, none) => "sample" | some (true, none) => "sample2" | some (false, some false) => "weights" | some (false, some true) => "link"
  | some (true, some false) => "safeguard" | some (true, some true) => "link2"
theorem label_short (k) : ShortLabel (label k) := ⟨lt_trans (by revert k; decide +kernel : _ < 10) (by norm_num), by rcases k with _ | ⟨_ | _, _ | _ | _⟩ <;> simp [label]⟩
theorem three_short : ShortLabel "sample3" := ⟨by decide +kernel, by simp⟩
theorem label_ne {k a b} (e : firstInput "sample3" a = firstInput (label k) b) : False :=
  (by decide +kernel : ∀ k, label k ≠ "sample3") k (eq_of_starts (label_short k) three_short (by rw [e]; exact starts_first ..))
theorem first_inj {k k' a b} (e : firstInput (label k) a = firstInput (label k') b) : k = k' ∧ a = b := by
  have short := label_short
  obtain rfl := (by decide +kernel : ∀ k k', label k = label k' → k = k') _ _ (eq_of_starts (short k) (short k') (e ▸ starts_first _ _))
  exact ⟨rfl, List.append_cancel_left (tagged_inj (by omega) e)⟩
def places (more : Bytes → List Dig) (x : Bytes) : List Dig := ([4, 42, 43].map (digAt x) ++ [258, 226, 194, 160, 96, 64, 32].map fun o => digAt x ((unH x).length - o)) ++ more x
theorem last_mem {more x n o} (m : o ∈ [258, 226, 194, 160, 96, 64, 32]) (e : n + o = (unH x).length) : digAt x n ∈ places more x :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨o, m, by rw [← e, Nat.add_sub_cancel]⟩))
theorem first_length (l st) : (unH (firstInput l st)).length = 36 + (labelBytes l).length + st.length := by
  rw [firstInput, unH_tagged (by omega)]; simp only [List.length_append, length_littleEndian, labelBytes]
def Framed (L : Log) (frame : Bytes) (c : Dig) : Prop := ∃ root : Bytes, root.length = 32 ∧ (tagged 7 (frame ++ root), c) ∈ L
/-- The newest input is the member's first step of this kind. -/
def Member.Starts (m : Member N O V) (σ : Bytes → Dig) (τ : Log) (k : Step) : Prop := ∃ r : Bytes, match k with
  | none => let x := site τ; r.length = 258 ∧ x = firstInput (label none) (m.configuration ++ r) ∧ Framed τ m.model.frame (digAt x ((unH x).length - 258)) ∧ Framed τ m.guard.frame (digAt x ((unH x).length - 96)) ∧ ∀ k ∈ m.key, k.Under τ
  | some (b, none) => r.length = 32 ∧ site τ = firstInput (label (some (b, none))) (r ++ (m.side σ b).part.sampleFrame)
  | some (b, some l) => r.length = 66 ∧ site τ = firstInput (label (some (b, some l))) ((m.side σ b).part.configuration ++ r) ∧ ∀ k ∈ m.onceKey b, k.Under τ
/-- **What the members owe**: each is sound round by round at good strings, and equal first bytes mean equal proofs, once the log knows the texts behind them. -/
structure Roster (M : I → Member N O V) (round total : ℝ≥0∞) (fine : (Bytes → Dig) → Prop) (more : Bytes → List Dig) (Known : I → Step → Log → Prop) : Prop where
  labels : ∀ i σ b, let d := (M i).side σ b; (∀ l, (d.part.via d.link l).label = label (some (b, some l))) ∧ d.part.sampleLabel = label (some (b, none)) ∧ d.part.publicFiles = []
  pieces : ∀ i, ∀ piece ∈ (M i).pieces, piece.length ≤ 62
  slots : ∀ i, (M i).slots ≤ 2 ^ 32
  words : ∀ i o s x prompt output, (M i).holds o s x prompt output → ∀ word ∈ prompt.tail.length :: output.length :: prompt.tail ++ output, word < 2 ^ 32
  samples : ∀ i σ b, ((M i).side σ b).part.Samples ((M i).side σ b).Sep round
  sound : ∀ i σ, ∃ (w : Bool → Prices) (e : _), (∀ b, ((M i).side σ b).Sound round (fine σ) (w b)) ∧ ((M i).top σ).Sound round (fine σ) e ∧ (w false).cost + (w true).cost + most e + (M i).sampling ≤ total
  joins : ∀ i σ a a' d d' x x' slots o, (M i).tied σ false a d x → (M i).tied σ true a' d' x' → (M i).shown σ d d' x x' slots o → ∃ w ∈ (M i).extract a, ∀ slot < (M i).slots, (M i).goal w ((M i).extract' a') o slot (slots slot)
  early : ∀ i σ k e L H, Game.Good (places more) H → e :: L <:+ H → (M i).Starts σ (e :: L) k → Known i k H → Known i k (e :: L)
  sides : ∀ i j σ b l L, Game.Good (places more) L → Known i (some (b, some l)) L → Known j (some (b, some l)) L → ((M i).side σ b).part.configuration = ((M j).side σ b).part.configuration →
    (∀ k ∈ (M i).onceKey b, k.Under L) → (∀ k ∈ (M j).onceKey b, k.Under L) → (M i).side σ b = (M j).side σ b
  points : ∀ i j σ b L, Game.Good (places more) L → Known i (some (b, none)) L → Known j (some (b, none)) L → let d := (M i).side σ b; let d' := (M j).side σ b; d.part.sampleFrame = d'.part.sampleFrame → d.part.anchor.2 = d'.part.anchor.2 ∧ d.Sep = d'.Sep
  tops : ∀ i j σ L, Game.Good (places more) L → Known i none L → Known j none L → (M i).configuration = (M j).configuration → (M i).model.frame = (M j).model.frame → (M i).guard.frame = (M j).guard.frame →
    (∀ k ∈ (M i).key, k.Under L) → (∀ k ∈ (M j).key, k.Under L) → (M i).top σ = (M j).top σ
  keys : ∀ i, ∀ k ∈ (M i).key, (k.shape.Regular ∧ k.error ≤ round ∧ ∀ σ, k.part.Samples ((M i).Parts σ) k.error) ∧ (∀ r, Dig.ofBytes k.id ∈ Game.places (places more) (firstInput "batch" ((M i).configuration ++ r))) ∧
    (∀ H, Known i none H → (M i).Knows H) ∧ ∀ r d L H, Game.Good (places more) H → r.length = 32 → (firstInput "sample3" (r ++ k.frame), d) :: L <:+ H → (M i).Knows H → (M i).Knows ((firstInput "sample3" (r ++ k.frame), d) :: L)
  parts : ∀ i j L, Game.Good (places more) L → (M i).Knows L → (M j).Knows L → ∀ k ∈ (M i).key, ∀ k' ∈ (M j).key, k.frame = k'.frame → k.shape = k'.shape ∧ k.error = k'.error ∧ (M i).Parts = (M j).Parts
  onceKeys : ∀ i b, ∀ k ∈ (M i).onceKey b, (k.shape.Regular ∧ k.error ≤ round ∧ ∀ σ, k.part.Samples ((M i).OnceParts b σ) k.error) ∧
    (∀ σ l r, r.length = 66 → Dig.ofBytes k.id ∈ Game.places (places more) (firstInput (label (some (b, some l))) (((M i).side σ b).part.configuration ++ r))) ∧ (∀ H, Known i (some (b, some false)) H → (M i).OnceKnows b H) ∧
    ∀ r d L H, Game.Good (places more) H → r.length = 32 → (firstInput "sample3" (r ++ k.frame), d) :: L <:+ H → (M i).OnceKnows b H → (M i).OnceKnows b ((firstInput "sample3" (r ++ k.frame), d) :: L) := by exact fun _ _ => nofun
  onceParts : ∀ i j b s L, Game.Good (places more) L → (M i).OnceKnows b L → (M j).KnowsAt s L → ∀ k ∈ (M i).onceKey b, ∀ k' ∈ (M j).keyAt s, k.frame = k'.frame →
    k.shape = k'.shape ∧ k.error = k'.error ∧ (M i).OnceParts b = (M j).PartsAt s := by exact fun _ _ _ _ _ _ _ _ => nofun

def Held (slots n : ℕ) (L : Log) (root : Dig) (slot : ℕ) (e : Sealed) : Prop := e.replyMask = [] ∧ ∃ r, SealedAt form' (fun _ => True) slots n L root slot { e with replyMask := r }
/-- What a slot holds, but for the mask of the reply, which no member reads. -/
def heldAt (slots n : ℕ) (L : Log) (root : Dig) (slot : ℕ) : Sealed := if e : ∃ e, Held slots n L root slot e then e.choose else ⟨[], [], [], [], []⟩
theorem held_eq {slots n root slot e} (a : SealedAt form' (fun _ => True) slots n L root slot e) : heldAt slots n L root slot = { e with replyMask := [] } := by
  have x : ∃ e, Held slots n L root slot e := ⟨{ e with replyMask := [] }, rfl, _, a⟩
  rw [heldAt, dif_pos x]
  obtain ⟨z, _, b⟩ := x.choose_spec
  rw [← b.unique a, ← z]
theorem held_stable {X slots n root} (good : Game.Good X H) (s : L <:+ H) (m : root ∈ seen X L) : heldAt slots n H root = heldAt slots n L root := by
  have : Held slots n H root = Held slots n L root := by
    funext slot e
    have k (L) : Held slots n L root slot e ↔ e.replyMask = [] ∧ ∃ prompt, (Words form' (fun _ => True) prompt e.output ∧ e.prompt = form'.sealed prompt) ∧ e.masks.length = n ∧ ∃ v y salt reply, salt.length = 40 ∧
        down L root (Nat.clog 2 slots) slots slot = some v ∧ pre v L = some y ∧ pre (name y) L = some (sealInput form' salt reply prompt e) ∧ e.verdictMasks = behind L (digAt y 64) 32 :=
      and_congr_right fun _ => ⟨fun ⟨_, p, a, b, v, y, s, r, c, d, f, g, _, i⟩ => ⟨p, a, b, v, y, s, r, c, d, f, g, i⟩, fun ⟨p, a, b, v, y, s, r, c, d, f, g, i⟩ => ⟨behind L r 40, p, a, b, v, y, s, r, c, d, f, g, rfl, i⟩⟩
    rw [k, k]
    refine propext (and_congr_right fun _ => exists_congr fun prompt => and_congr_right fun w => and_congr_right fun lm => exists₄_congr fun v y salt reply => and_congr_right fun l => ?_)
    rw [good.down_stable s m]
    refine and_congr_right fun d => ?_
    rw [good.pre_stable s (down_seen m d)]
    refine and_congr_right fun p => ?_
    rw [good.pre_stable s (seen_place (pre_some p) (name_mem y)), behind, behind, good.pre_stable s (seen_place (pre_some p) (digAt_mem y (i := 2) (by omega)))]
  funext slot
  simp only [heldAt, this]

/-! ## The family -/
variable (M : I → Member N O V) (round : ℝ≥0∞) (fine : (Bytes → Dig) → Prop) (more : Bytes → List Dig) (Known : I → Step → Log → Prop) (σ : Bytes → Dig)
def Side.price (d : Side N) : Prices := cheap (d.Sound round (fine σ)) Prices.cost
def Top.price (t : Top N O) : Bytes → List ℝ≥0∞ := cheap (t.Sound round (fine σ)) most
def named (shape : TreeShape) (L : Log) (names : Dig) : Oracle := oracleAt L shape (if use ((pre names L).getD []) = 9 then digAt ((pre names L).getD []) 4 else 0)
def Top.word (t : Top N O) (L : Log) : Oracle := t.key.elim [] fun k => oracleAt L k.2.1 (Dig.ofBytes k.2.2)
def Top.at (t : Top N O) (L : Log) (options : Bytes) (head names root head' names' : Dig) : Spot N :=
  ⟨O, fun o => t.granted (t.word L) → t.claim (dataAt L head names) (dataAt L head' names') (named t.copy.2 L names) (named t.copy'.2 L names') (heldAt t.slots t.masks L root) o, t.rounds options (dataAt L head names) (dataAt L head' names'),
    [(t.copy.1, named t.copy.2 L names), (t.copy'.1, named t.copy'.2 L names')] ++ t.key.toList.map (·.1, t.word L), t.price round fine σ options⟩
def Side.word (d : Side N) (L : Log) : Oracle := d.key.elim [] fun k => oracleAt L k.2.1 (Dig.ofBytes k.2.2)
def spot (i : I) (τ : Log) : Step → Spot N
  | none => let x := site τ; let at' o := digAt x ((unH x).length - o); ((M i).top σ).at round fine σ τ ((x.drop ((unH x).length - 162)).take 2) (at' 226) (at' 194) (at' 160) (at' 64) (at' 32)
  | some (b, none) => let d := (M i).side σ b; d.part.pointSpot d.Sep round τ (site τ)
  | some (b, some false) => let d := (M i).side σ b; let w := d.price round fine σ; further (d.part.spotOf [] w.1 (fun a cps ix => w.2.2 a ∧ d.part.tiesClaim d.tied a cps ix) τ (site τ)) (d.key.toList.map (·.1, d.word τ))
  | some (b, some true) => let d := (M i).side σ b; let w := d.price round fine σ; (d.part.via d.link).spotOf [] w.2.1 (d.part.tiesClaim fun a data copy => w.2.2 a → d.tied a data copy) τ (site τ)
abbrev pieceOf (g : Game.Fn) (piece : Bytes) : Dig := g (tagged 11 piece)
def family : Family N where
  X := places more
  bound := round
  start g τ := if e : ∃ q : I × Step, (M q.1).Starts (pieceOf g) τ q.2 ∧ Known q.1 q.2 τ then spot M round fine (pieceOf g) e.choose.1 τ e.choose.2 else
    if e : ∃ q : I × Option Bool × Key N, (M q.1).Points τ q.2.1 q.2.2 then e.choose.2.2.part.pointSpot ((M e.choose.1).PartsAt e.choose.2.1 (pieceOf g)) e.choose.2.2.error τ (site τ) else ⟨Unit, fun _ => True, .reject, [], []⟩
  string g g' e := by rw [show pieceOf g = pieceOf g' from funext fun _ => e _ (use_tagged (by omega) _)]
variable {M round fine more Known σ} {total : ℝ≥0∞} (R : Roster M round total fine more Known)
include R
theorem Roster.start {g i x k} (good : Game.Good (places more) H) (s : x :: L <:+ H) (known : Known i k H) (own : (M i).Starts (pieceOf g) (x :: L) k) : (family M round fine more Known).start g (x :: L) = spot M round fine (pieceOf g) i (x :: L) k := by
  replace known := R.early _ _ _ _ _ _ good s own known; replace good := good.mono s
  generalize x :: L = τ at *
  have e : ∃ q : I × Step, (M q.1).Starts (pieceOf g) τ q.2 ∧ Known q.1 q.2 τ := ⟨(i, k), own, known⟩
  refine (dif_pos e).trans ?_
  obtain ⟨⟨r', b⟩, known'⟩ := e.choose_spec; obtain ⟨r, a⟩ := own
  generalize e.choose.1 = j, e.choose.2 = k' at b known'
  have lab {i k} (a : (M i).Starts (pieceOf g) τ k) : ∃ st, site τ = firstInput (label k) st := by
    obtain ⟨_, a⟩ := a; rcases k with _ | ⟨_, _ | _⟩; exacts [⟨_, a.2.1⟩, ⟨_, a.2⟩, ⟨_, a.2.1⟩]
  obtain rfl : k' = k := let ⟨_, x⟩ := lab ⟨r', b⟩; let ⟨_, y⟩ := lab ⟨r, a⟩; (first_inj (x.symm.trans y)).1
  have one {f f' c} : Framed τ f c → Framed τ f' c → f = f' := fun ⟨_, l, m⟩ ⟨_, l', m'⟩ => (List.append_inj' (tagged_inj (by omega) (good.inj m m')) (l.trans l'.symm)).1
  rcases k' with _ | ⟨s, _ | l⟩
  · simp only [spot, R.tops j i _ τ good known' known (List.append_inj' (first_inj (b.2.1.symm.trans a.2.1)).2 (b.1.trans a.1.symm)).1 (one b.2.2.1 a.2.2.1) (one b.2.2.2.1 a.2.2.2.1) b.2.2.2.2 a.2.2.2.2]
  · have := R.points j i _ s τ good known' known (List.append_inj (first_inj (b.2.symm.trans a.2)).2 (b.1.trans a.1.symm)).2
    simp only [spot, Committed.pointSpot, Committed.pointAt, this.1, this.2, (R.labels _ _ s).2.1]
  · have := R.sides j i _ s l τ good known' known (List.append_inj' (first_inj (b.2.1.symm.trans a.2.1)).2 (b.1.trans a.1.symm)).1 b.2.2 a.2.2
    cases l <;> simp only [spot, this]
theorem Roster.priced (i σ) : (∀ b, let d := (M i).side σ b; d.Sound round (fine σ) (d.price round fine σ)) ∧ ((M i).top σ).Sound round (fine σ) (((M i).top σ).price round fine σ) ∧
    (((M i).side σ false).price round fine σ).cost + (((M i).side σ true).price round fine σ).cost + most (((M i).top σ).price round fine σ) + (M i).sampling ≤ total + 3 * (1 / 2 ^ 256) := by
  obtain ⟨w, e, a, b, le⟩ := R.sound i σ
  refine ⟨fun s => (cheap_ok _ (a s)).1, (cheap_ok _ b).1, (add_le_add (add_le_add (add_le_add (cheap_ok _ (a false)).2 (cheap_ok _ (a true)).2) (cheap_ok most b).2) le_rfl).trans ?_⟩
  exact le_of_eq_of_le (by ring) (add_le_add le le_rfl)
omit R [DecidableEq N] in
/-- Where the ID is seen, so are frame and seal. -/
theorem Key.Under.seen {k : Key N} (under : k.Under H) (good : Game.Good (places more) H) (s : L <:+ H) (m : Dig.ofBytes k.id ∈ seen (places more) L) : k.Under L ∧ Dig.ofBytes k.root ∈ seen (places more) L := by
  have ld := Dig.length_bytes
  obtain ⟨l, u, v, e, a, b⟩ := under
  rw [← e, Dig.ofBytes_bytes] at m
  replace b := good.mem_of_seen s b m
  have z : digAt (tagged 7 (k.frame ++ u.bytes)) k.frame.length = u := by
    rw [← List.append_nil u.bytes, tagged_digAt 7 _ _ _ rfl (ld u), Dig.ofBytes_bytes]
  have pl := last_mem (more := more) (x := tagged 7 (k.frame ++ u.bytes)) (n := k.frame.length) (o := 32) (by decide) (by simp [unH_tagged, ld])
  rw [z] at pl
  replace a := good.mem_of_seen s a (seen_place b (extra_mem pl))
  refine ⟨⟨l, u, v, e, a, b⟩, seen_place a ?_⟩
  have := tagged_digAt 9 [] k.root (k.stamp.drop 32) rfl (List.length_take_of_le (by omega))
  rw [List.nil_append, Key.root, List.take_append_drop] at this
  exact this ▸ name_mem _
omit R [DecidableEq N] in
theorem side_key (m : Member N O V) (σ b) : (m.side σ b).key = rootOf (m.onceKey b) := by cases b <;> rfl
omit R [DecidableEq N] in
theorem Side.words (d : Side N) (L) : oraclesAt L d.key.toList = d.key.toList.map (·.1, d.word L) := by unfold Side.word; cases d.key <;> rfl
theorem Roster.begun (good : Game.Good (places more) H) {i} (known : ∀ k, Known i k H) (b) (under : ∀ k ∈ (M i).onceKey b, k.Under H) : let σ := pieceOf (short (fn h)); let d := (M i).side σ b; let w := d.price round fine σ
    Begun (family M round fine more Known) h H d.part [] d.Sep w.1 (fun a cps ix => w.2.2 a ∧ d.part.tiesClaim d.tied a cps ix) d.key.toList ∧
    Begun (family M round fine more Known) h H (d.part.via d.link) [] d.Sep w.2.1 (d.part.tiesClaim fun a data copy => w.2.2 a → d.tied a data copy) := by
  intro σ d w
  obtain ⟨x, y, z⟩ := R.labels i σ b
  have point (r : Bytes) (l : r.length = 32) : let x := firstInput d.part.sampleLabel (r ++ d.part.sampleFrame)
      digAt x d.part.pointAt ∈ places more x ∧ ∀ a L, (x, a) :: L <:+ H → (family M round fine more Known).start (short (fn h)) ((x, a) :: L) = d.part.pointSpot d.Sep round ((x, a) :: L) x :=
    ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (by rw [Committed.pointAt, y]; cases b <;> decide +kernel))), fun a L s => R.start good s (known (some (b, none))) ⟨r, l, y ▸ rfl⟩⟩
  have proof (l) (r : Bytes) (e : r.length = 32 * d.part.publicFiles.length + 66) : let p := d.part.via d.link l; let u := firstInput p.label (p.configuration ++ r)
      digAt u (p.at + 2) ∈ places more u ∧ digAt u (p.at + 34) ∈ places more u ∧ ∀ a L, (u, a) :: L <:+ H → (family M round fine more Known).start (short (fn h)) ((u, a) :: L) = spot M round fine σ i ((u, a) :: L) (some (b, some l)) ∧ d.word ((u, a) :: L) = d.word H :=
    have l66 : r.length = 66 := by rw [e, show d.part.publicFiles = [] from z]; rfl
    have key a L (s : (firstInput (d.part.via d.link l).label (d.part.configuration ++ r), a) :: L <:+ H) k (m : k ∈ (M i).onceKey b) := (under k m).seen good s (seen_place List.mem_cons_self (by
      rw [x l]; exact (R.onceKeys i b k m).2.1 σ l r l66))
    have n : (d.part.via d.link l).at + 66 = (unH (firstInput (d.part.via d.link l).label ((d.part.via d.link l).configuration ++ r))).length := by
      rw [first_length, List.length_append, e, Committed.at]; show _ + (_ + 32 * d.part.publicFiles.length) + _ = _; omega
    ⟨last_mem (o := 64) (by decide) n, last_mem (o := 32) (by decide) n, fun a L s => ⟨R.start good s (known _) ⟨r, l66, x l ▸ rfl, fun k m => (key a L s k m).1⟩, by
      unfold Side.word; rw [side_key (M i) σ b]
      cases f : (M i).onceKey b with
      | none => rfl
      | some k => exact (oracleAt_stable good s (key a L s k f).2 (R.onceKeys i b k f).1.1).symm⟩⟩
  have p := (R.priced i σ).1 b
  refine ⟨⟨⟨p.1.1, p.1.2.1, p.1.2.2.1 _⟩, fun r e => let q := proof false r e; ⟨q.1, q.2.1, fun a L s => (q.2.2 a L s).1.trans ?_⟩, point, fun q m => ?_⟩,
    ⟨p.1.1, p.1.2.1, p.2.1.2.2.1 _⟩, fun r e => let q := proof true r e; ⟨q.1, q.2.1, fun a L s => (q.2.2 a L s).1⟩, point, nofun⟩
  · rw [d.words, ← (q.2.2 a L s).2]; rfl
  · rw [side_key (M i) σ b] at m
    obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m); exact (R.onceKeys i b k a).1.1
theorem Roster.keysAt (i s k) (m : k ∈ (M i).keyAt s) : (k.shape.Regular ∧ k.error ≤ round ∧ ∀ σ, k.part.Samples ((M i).PartsAt s σ) k.error) ∧ (∀ H, (∀ k, Known i k H) → (M i).KnowsAt s H) ∧
    ∀ r d L H, Game.Good (places more) H → r.length = 32 → (firstInput "sample3" (r ++ k.frame), d) :: L <:+ H → (M i).KnowsAt s H → (M i).KnowsAt s ((firstInput "sample3" (r ++ k.frame), d) :: L) := by
  cases s with
  | none => have K := R.keys i k m; exact ⟨K.1, fun H a => K.2.2.1 H (a _), K.2.2.2⟩
  | some b => have K := R.onceKeys i b k m; exact ⟨K.1, fun H a => K.2.2.1 H (a _), K.2.2.2⟩
theorem Roster.partsAt (i j s t L) (good : Game.Good (places more) L) (u : (M i).KnowsAt s L) (v : (M j).KnowsAt t L) (k) (m : k ∈ (M i).keyAt s) (k') (m' : k' ∈ (M j).keyAt t) (e : k.frame = k'.frame) :
    k.shape = k'.shape ∧ k.error = k'.error ∧ (M i).PartsAt s = (M j).PartsAt t := by
  cases s with
  | some b => exact R.onceParts i j b t L good u v k m k' m' e
  | none =>
    cases t with
    | none => exact R.parts i j L good u v k m k' m' e
    | some b => have := R.onceParts j i b none L good v u k' m' k m e.symm; exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
/-- The sample of a key starts its round. -/
theorem Roster.pointed (good : Game.Good (places more) H) {i s' k} (key : k ∈ (M i).keyAt s') (knows : (M i).KnowsAt s' H) {r : Bytes} (l : r.length = 32) (g d L) (s : (firstInput "sample3" (r ++ k.frame), d) :: L <:+ H) :
    (family M round fine more Known).start g ((firstInput "sample3" (r ++ k.frame), d) :: L) = ⟨Bytes, (M i).PartsAt s' (pieceOf g) (oracleAt H k.shape (Dig.ofBytes r)), sampling N, [], [k.error]⟩ := by
  have K := R.keysAt i s' k key
  have own : (M i).Points ((firstInput "sample3" (r ++ k.frame), d) :: L) s' k := ⟨key, K.2.2 _ _ _ _ good l s knows, r, l, rfl⟩
  have e : ∃ q : I × Option Bool × Key N, (M q.1).Points ((firstInput "sample3" (r ++ k.frame), d) :: L) q.2.1 q.2.2 := ⟨(i, s', k), own⟩
  refine (dif_neg ?_).trans ((dif_pos e).trans ?_)
  · rintro ⟨⟨j, k'⟩, ⟨_, a⟩, -⟩
    rcases k' with _ | ⟨_, _ | _⟩; exacts [label_ne a.2.1, label_ne a.2, label_ne a.2.1]
  obtain ⟨m, known, r', l', a⟩ := e.choose_spec
  generalize e.choose.1 = j, e.choose.2.1 = t, e.choose.2.2 = k' at m known a
  have f := (List.append_inj (List.append_cancel_left (tagged_inj (by omega) a)) (l.trans l'.symm)).2
  obtain ⟨x, y, z⟩ := R.partsAt i j s' t _ (good.mono s) own.2.1 known k key k' m f
  have xt : digAt (firstInput "sample3" (r ++ k.frame)) k'.part.pointAt = Dig.ofBytes r := first_digAt _ [] _ _ rfl l
  have pl : digAt (firstInput "sample3" (r ++ k.frame)) k'.part.pointAt ∈ places more (firstInput "sample3" (r ++ k.frame)) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (show _ ∈ [4, 42, 43] by rw [Committed.pointAt]; show 36 + (labelBytes "sample3").length ∈ _; decide +kernel)))
  unfold Committed.pointSpot
  rw [← y, ← z, show k'.part.anchor.2 = k.shape from x.symm, site, List.headD_cons, ← oracleAt_stable good s (seen_place List.mem_cons_self (extra_mem pl)) K.1.1, xt]
omit R [DecidableEq N] in
theorem dressed {S : Type} {Z : Family N} {part : Committed N S} {link : LinkProof N} {s Sep e e' c c' more} (k : Begun Z h H (bare part s) [] Sep e c more ∧ Begun Z h H ((bare part s).via ⟨link.label, fun _ => link.rounds s⟩) [] Sep e' c') :
    Begun Z h H part s Sep e c more ∧ Begun Z h H (part.via link) s Sep e' c' := ⟨⟨k.1.1, k.1.2, k.1.3, k.1.4⟩, k.2.1, k.2.2, k.2.3, nofun⟩
/-- The first step of a member's batch starts its proof, at what the final log holds under the digests. -/
theorem Roster.batch (good : Game.Good (places more) H) {i} (known : Known i none H) {options root free : Bytes} {c head names c' head' names' d : Dig} (lo : options.length = 2) (ls : root.length = 32) (lf : free.length = 32)
    (frames : Framed H (M i).model.frame c ∧ Framed H (M i).guard.frame c') (under : ∀ k ∈ (M i).key, k.Under H) {st}
    (hst : st = (M i).configuration ++ (c.bytes ++ head.bytes ++ names.bytes) ++ options ++ root ++ free ++ (c'.bytes ++ head'.bytes ++ names'.bytes)) (s : (firstInput "batch" st, d) :: L <:+ H) :
    (family M round fine more Known).start (short (fn h)) ((firstInput "batch" st, d) :: L) = ((M i).top (pieceOf (short (fn h)))).at round fine (pieceOf (short (fn h))) H options head names (Dig.ofBytes root) head' names' := by
  have ld := Dig.length_bytes
  generalize hcf : (M i).configuration = cf at hst
  have cut (a b z : Bytes) (e : st = a ++ (b ++ z)) {k o} (l : b.length = k) (n : k + z.length = o) : ((firstInput "batch" st).drop ((unH (firstInput "batch" st)).length - o)).take k = b := by
    rw [first_length, e]; exact first_take _ _ _ _ (by simp only [List.length_append]; omega) l
  have dig (a z : Bytes) (b : Dig) (e : st = a ++ (b.bytes ++ z)) {o} (n : 32 + z.length = o) : digAt (firstInput "batch" st) ((unH (firstInput "batch" st)).length - o) = b :=
    (congrArg Dig.ofBytes (cut a _ z e (ld b) n)).trans (Dig.ofBytes_bytes b)
  have x0 := cut (cf ++ c.bytes ++ head.bytes ++ names.bytes) options (root ++ free ++ (c'.bytes ++ head'.bytes ++ names'.bytes)) (by simp [hst]) lo (o := 162) (by simp [ld, ls, lf])
  have x1 := dig cf (head.bytes ++ names.bytes ++ options ++ root ++ free ++ (c'.bytes ++ head'.bytes ++ names'.bytes)) c (by simp [hst]) (o := 258) (by simp [ld, ls, lf, lo])
  have x2 := dig (cf ++ c.bytes) (names.bytes ++ options ++ root ++ free ++ (c'.bytes ++ head'.bytes ++ names'.bytes)) head (by simp [hst]) (o := 226) (by simp [ld, ls, lf, lo])
  have x3 := dig (cf ++ c.bytes ++ head.bytes) (options ++ root ++ free ++ (c'.bytes ++ head'.bytes ++ names'.bytes)) names (by simp [hst]) (o := 194) (by simp [ld, ls, lf, lo])
  have x4 : digAt _ _ = _ := congrArg Dig.ofBytes (cut (cf ++ c.bytes ++ head.bytes ++ names.bytes ++ options) root (free ++ (c'.bytes ++ head'.bytes ++ names'.bytes)) (by simp [hst]) ls (o := 160) (by simp [ld, lf]))
  have x5 := dig (cf ++ c.bytes ++ head.bytes ++ names.bytes ++ options ++ root ++ free) (head'.bytes ++ names'.bytes) c' (by simp [hst]) (o := 96) (by simp [ld])
  have x6 := dig (cf ++ c.bytes ++ head.bytes ++ names.bytes ++ options ++ root ++ free ++ c'.bytes) names'.bytes head' (by simp [hst]) (o := 64) (by simp [ld])
  have x7 := dig (cf ++ c.bytes ++ head.bytes ++ names.bytes ++ options ++ root ++ free ++ c'.bytes ++ head'.bytes) [] names' (by simp [hst]) (o := 32) rfl
  have m : ∀ o ∈ [258, 226, 194, 160, 96, 64, 32], digAt (firstInput "batch" st) ((unH (firstInput "batch" st)).length - o) ∈ seen (places more) ((firstInput "batch" st, d) :: L) :=
    fun o mo => seen_place List.mem_cons_self (extra_mem (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mo))))
  simp only [List.forall_mem_cons, x1, x2, x3, x4, x5, x6, x7] at m
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, -⟩ := m
  have nine (y) (_ : use y = 9) : digAt y 4 ∈ places more y := List.mem_cons_self
  have p := (R.priced i (pieceOf (short (fn h)))).1
  have n1 : named (M i).model.copy.2 H names = named (M i).model.copy.2 _ names := namedAt_stable good s m3 (p false).1.2.1 nine
  have n2 : named (M i).guard.copy.2 H names' = named (M i).guard.copy.2 _ names' := namedAt_stable good s m7 (p true).1.2.1 nine
  have key k (m : k ∈ (M i).key) : k.Under ((firstInput "batch" st, d) :: L) ∧ Dig.ofBytes k.root ∈ seen (places more) ((firstInput "batch" st, d) :: L) := by
    have := (R.keys i k m).2.1 (c.bytes ++ head.bytes ++ names.bytes ++ options ++ root ++ free ++ (c'.bytes ++ head'.bytes ++ names'.bytes))
    rw [hcf, show cf ++ _ = st by simp [hst]] at this
    exact (under k m).seen good s (seen_place List.mem_cons_self this)
  have n3 : ((M i).top (pieceOf (short (fn h)))).word H = ((M i).top (pieceOf (short (fn h)))).word ((firstInput "batch" st, d) :: L) := by
    unfold Top.word Member.top; dsimp only
    cases e : (M i).key with
    | none => rfl
    | some k => exact oracleAt_stable good s (key k e).2 (R.keys i k e).1.1
  rw [R.start good s known ⟨c.bytes ++ head.bytes ++ names.bytes ++ options ++ root ++ free ++ (c'.bytes ++ head'.bytes ++ names'.bytes), by simp [ld, lo, ls, lf], by simp [site, hst, hcf, label],
    by simp only [site, List.headD_cons, x1, x5]; exact ⟨frames.1.imp fun _ q => ⟨q.1, good.mem_of_seen s q.2 m1⟩, frames.2.imp fun _ q => ⟨q.1, good.mem_of_seen s q.2 m5⟩, fun k m => (key k m).1⟩⟩]
  simp only [spot, site, List.headD_cons, x0, x2, x3, x4, x6, x7, Top.at, n3]
  simp only [Member.top, n1, n2, dataAt_stable good s m2 m3, dataAt_stable good s m6 m7, held_stable good s m4]
end KL.AnyFiles
