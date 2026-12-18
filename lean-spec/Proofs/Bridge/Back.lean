-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The earlier form of each theorem of the page follows from the form on the page, with facts that are read off the black boxes: nonces aren't read (Blind), logging changes no value (Unlogged), the safeguard's commit step makes few queries (OnceBoxes), linked online provers read only secrets and tape (reads_box), the slot string beside a shared proof isn't read (unslotted), the Rust verifier of same weights takes an empty one and the reference commitment (Back/Rust), and the classes agree (Names).
Four exceptions: publishedClaimsAreNotEmpty has no card and is read off the tables (Back/Claims); onlyRenewalStepsChangeProverStates and the row on runs under published randomness (Back/Joint), which are on arbitrary provers or states, are proved from the earlier definitions; the six theorems on changes of provers come back for indexers that don't refuse (Back/Running, OnTotal), and publishedExactScoresMeetFirstNotion with some next-token function and layouts in place of two fields (Back/Compare). -/
import Proofs.Bridge.Back.Claims
import Proofs.Bridge.Back.Compare
import Proofs.Bridge.Back.Core
import Proofs.Bridge.Back.Enforcing
import Proofs.Bridge.Back.Joint
import Proofs.Bridge.Back.Programs
import Proofs.Bridge.Back.Records
import Proofs.Bridge.Back.Running
import Proofs.Bridge.Back.Rust
import Proofs.Bridge.Back.SlotChecks
import Proofs.Bridge.Back.Twins
import Proofs.Bridge.Boxes
