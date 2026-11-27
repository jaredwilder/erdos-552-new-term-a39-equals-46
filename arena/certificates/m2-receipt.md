# Regenerated two-edge case (m=2)

Original encoder: `oracle/evidence/deep-552/enc552b.py 46 39 7 2 m2.cnf`.
CNF SHA256 `a68cb663a23a58d9ce813546d5aa24ee1f22e20c1b742ecaf8dee6541bae1a93`, identical to archived `receipts_sha256.txt`.
CaDiCaL 2.1.2 (`--lrat --no-binary`) returned 20 (UNSAT).
Uncompressed LRAT SHA256 `7c49d06f53f96885c0a0b7f5a923de8363b80f079846a64fcb21f1b39380e270`.
Compressed LRAT SHA256 `860fac0198050d6107d8bcd0486782f76f4160a3c143cde85db570bf43612f14`.
Lean 4.33.1 executable verified checker replay job f2226446e2 exited 0:

```
clauses=1163354
actions=74692
VERIFIED LRAT UNSAT
```

Replay from repository root (paths absolute if running from a different directory):

```
python oracle/evidence/deep-552/enc552b.py 46 39 7 2 /tmp/m2.cnf
gzip -dc arena/certificates/m2.lrat.gz >/tmp/m2.lrat
lean --run arena/CheckLRAT.lean /tmp/m2.cnf /tmp/m2.lrat
```

This is execution of the formally sound LRAT checker, not kernel evaluation of the concrete LRAT data. The graph-to-concrete-CNF mapping and final end-to-end kernel proof remain outstanding.
