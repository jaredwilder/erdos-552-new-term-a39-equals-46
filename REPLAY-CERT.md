# Replay certificate - erdos552-a39-vault

This result is a proof, so its certificate is an independent proof checker's verdict rather than a numeric replay.

| check | receipt | verdict |
|---|---|---|
| upper bound: every cube of the split SAT search refuted, each refutation checked by DRAT-trim | [verify_cubes.out](oracle/evidence/deep-552/box_receipts/verify_cubes.out) | **VERIFIED 320 / 320** (320 cube lines VERIFIED, 0 failed) |
| (44, 37, 7) instance | [44_37_7.dratcheck.txt](oracle/evidence/deep-552/box_receipts/runs/44_37_7.dratcheck.txt) | s VERIFIED |
| (46, 39, 7) instance | [b_46_39_7_2.dratcheck.txt](oracle/evidence/deep-552/box_receipts/runs/b_46_39_7_2.dratcheck.txt) | s VERIFIED |

DRAT-trim is an independent checker: it re-derives every step of the solver's refutation, so trusting the result does
not require trusting the SAT solver. The hand lemmas are not yet sealed in Lean (stated as open in the README).
