-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Prover.Fingerprint
import Protocol.BinaryEnd
noncomputable section
namespace Readable.Direct
open KL
twin Sheet.addPolynomial minusReduction drawPoint minusPolynomial Factors.onPlace
twin Factors.onChunk
twin drawPolynomials drawFingerprint Fingerprint.layNumbers Fingerprint.lay Fingerprint.drawPoint
twin Factors.onPlaceE Factors.onChunkE Printed.onWords Fingerprint.weighWords
twin Table.onPlanes Fingerprint.test layRootC Fingerprint.rowClaims Fingerprint.claimOnRows Fingerprint.wordClaims lastFingerprint
twin foldAllRoots lastWeights weighLastRow closeRoots areBits testEnd
end Readable.Direct
