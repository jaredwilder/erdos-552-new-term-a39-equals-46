# Erdős #552: a(39) = 46

Author: **Jared Wilder** (2026-10-14). This is an independent proof of a value that was posted earlier: see [Credit](#credit). Pure mathematics; no patient data of any kind.

## The result

**R(C4, K_{1,39}) = 46**, i.e. a(39) = 46 in OEIS A006672 (least N such that every graph on N vertices contains a
4-cycle or its complement contains the star K_{1,39}). OEIS A006672 and Boza (arXiv:2409.12770) determine the values
through n = 38; Boza's table (line 116 of `boza_2409.12770.txt`) leaves n = 39 at "/46". This is the next term after 38.

### Credit

[suitedaces/ramsey-c4-star39](https://github.com/suitedaces/ramsey-c4-star39) posted R(C4, K_{1,39}) = 46 with
certificates in July 2026, before this work. [zach7036/c4-star-ramsey](https://github.com/zach7036/c4-star-ramsey)
posted it in August 2026, and [arhancanli/quantavane-erdos552](https://github.com/arhancanli/quantavane-erdos552) gave
another proof in November 2026. The lower bound a(39) >= 46 was already published by Wu, Sun and Radziszowski in 2015.
Jared Wilder's proof here was found separately and confirms the value. Its own contributions are the case split into 320
cubes, the Lean proofs of the counting lemma and of the cover, and the kernel-checked 45-vertex graph.

### Lower bound: a(39) > 45 (checked twice, one of them in the Lean kernel)

An explicit graph on 45 vertices (`witness_n39_N45.edges`) is 4-cycle-free with minimum degree 6, so every vertex has at
most 38 non-neighbours and the complement has no K_{1,39}.
- Independent Python checker: `check_witness_n39_N45.txt` - "N=45 edges=145 mindeg=6 max_common_nbrs=1
  max_complement_deg=38 (need <= 38) VALID" (`check_witness.py`).
- Lean 4 + Mathlib, kernel-decided (`decide +kernel`, no native_decide): `lean/R552Lower.lean` proves symmetry,
  4-cycle-freeness and min degree >= 6 for the same graph; build log `lean/R552_lower3.log` (exit status 0).

### Upper bound: a(39) <= 46, DRAT-verified 320 / 320

No 4-cycle-free graph on 46 vertices has minimum degree >= 7 (equivalently, every 4-cycle-free graph on 46 vertices has a
vertex with >= 39 non-neighbours).
- Counting lemma in Lean: `lean/R552Blocks.lean` (`counting_lemma`: 4-cycle-free, 46 vertices, min degree >= 7 forces
  7-regularity with 2 or 3 edges inside every neighbourhood); build log `lean/R552_blocks.log` (exit status 0).
- Cover in Lean: `lean/R552Cover.lean` proves, kernel-decided, that the 320 cubes in `box_receipts/cubes/list.txt` cover
  all 320 admissible neighbourhoods of the fixed vertex (`count_admissible`, `count_cubes`, `cover`); log
  `lean/R552_cover.log` (exit status 0). Python cross-check: `check_cover.txt` - "admissible neighbourhoods 320
  covered 320 cubes 320".
- SAT: each of the 320 cubes is UNSATISFIABLE under the encoding `enc552e.py` (`box_receipts/cubes/cNNN.log`,
  rc=20) and every UNSAT proof was checked by drat-trim: `box_receipts/verify_cubes.out` ends "VERIFIED 320 / 320";
  per-cube checker output in `box_receipts/cubes/cNNN.check`.
- `lean/R552Count.lean` and `lean/R552Count.log` hold the counting step's arithmetic (exit status 0).

Limit, stated here once: the CNF encoding `enc552e.py` (C4-freeness + degree constraints + the block structure the Lean
counting lemma fixes) is trusted Python, not itself formally verified; everything downstream of it is DRAT-checked, and
the reduction to the 320 cubes is Lean-checked.

## Certificates

The DRAT proof files and CNFs are not in this vault (they stayed on the rented box); their sha256 fingerprints are in
`box_receipts/receipts_sha256.txt`, and `box_receipts/receipts.tgz` holds the box's check logs. Any reader can
regenerate a cube's CNF with `enc552e.py` + `list.txt`, re-solve it and re-check it with drat-trim
(`verify_cubes.py`, `run_box_e.sh`).

## Record of the climb

`box_receipts/runs/` keeps the earlier encodings' runs (`enc552.py` .. `enc552d.py`): the small-case witnesses
(`w_43_37_7.edges`, `w_44_38_*.edges`), DRAT checks of smaller instances (`44_37_7.dratcheck.txt`,
`b_46_39_7_2.dratcheck.txt`) and the direct 46-vertex attempt `e_46_39_7_3_6.log` (rc=143: stopped after 3,168 s,
which is why the cube split was used). `lean/R552Lower_attempt1.log` is a first Lean build that failed (exit status 1),
replaced by `R552_lower3.log`. `question_lock_552.json` fixes the question before any run.
