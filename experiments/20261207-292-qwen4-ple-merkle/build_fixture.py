"""Build runs/fixture.bin and the verifier-held runs/root.json once (#292)."""
import hashlib
import json
import os

import ref_flat as A

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    blob, root, table, lv = A.build()
    root_rec = A.root_recursive(table)
    assert root_rec == root, "recursive and level roots differ"
    os.makedirs(os.path.join(HERE, "runs"), exist_ok=True)
    with open(os.path.join(HERE, "runs", "fixture.bin"), "wb") as f:
        f.write(blob)
    rec = {
        "root_sha256_hex": root.hex(),
        "fixture_bytes": len(blob),
        "fixture_sha256": hashlib.sha256(blob).hexdigest(),
        "populated_rows": len(table),
        "note": "Verifier-held root of the synthetic sparse Merkle tree over 2^28 slots. Not Qwen weights.",
    }
    with open(os.path.join(HERE, "runs", "root.json"), "w") as f:
        json.dump(rec, f, indent=1, sort_keys=True)
        f.write("\n")
    print(json.dumps(rec, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
