-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.FileHash
import Proofs.Surface.Digests

theorem Proofs.Surface.fileHash_eq : Statements.fileHash = KL.Hash.blake false := funext fun x => (blake_eq x).symm
