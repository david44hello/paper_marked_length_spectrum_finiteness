# Marked Geodesic Lengths Determine a Negatively Curved Metric up to Finitely Many Choices, Given Curvature Bounds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/VRCHH.LDBNV  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25810739  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25810738

## Abstract

We prove that only finitely many smooth closed connected Riemannian manifolds of a given dimension at least four with sectional curvature between −κ and −1 can share one marked length spectrum, up to isometries that respect the marking. Burns and Katok conjectured in 1985 that there is only one. The number is bounded in terms of the dimension, κ and the diameter of one of the manifolds. No bound on derivatives of curvature or on the injectivity radius is needed. The count follows from a uniform neighbourhood of rigidity. If two closed negatively curved manifolds of the same dimension have the same marked length spectrum, and their universal covers admit an equivariant quasi-isometric embedding whose errors are small in terms of the dimension and the curvature bounds of the target alone, then the marking comes from an isometry. When one of the two diameters is bounded as well, every marking that preserves lengths and does not come from an isometry has a uniform gap above one in the mean speed of every locally Lipschitz map into the target that realizes it. If in addition both sectional curvatures lie between −κ and −1, then the mean logarithm of the smallest angular determinant between the first and the last focal time has a uniform positive lower bound. Under common sectional curvature bounds we also prove compactness in local measure for the differentials of the conjugacies between the geodesic flows. The full Burns–Katok conjecture remains open in dimension four and higher.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_marked_length_spectrum_finiteness/tree/main/lean (checked with Lean 4 and nanoda). This is a partial formalization of version 1 (60 pages, 43 numbered theorem, corollary, and lemma environments): no unconditional proof of the manuscript's geometric main theorems is claimed; all three main theorems (Theorems A, B, and C) are proved conditionally on explicit typed hypotheses that include steps of this paper's own proof and cited literature results, with zero `sorry`, zero custom `axiom` declarations, and only Lean's three standard axioms. Across all 43 numbered environments, 42 have conditional formalizations and 1 (`pointedcovers`) is an unformalized external base result; remaining unformalized internal steps and geometric/PDE bridges are listed explicitly in [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv).

Theorem numbers as in version 1 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_marked_length_spectrum_finiteness/

## Contents

- `paper/marked_length_spectrum_finiteness_v1.pdf`: the paper (v1, 60 pages).
- `paper/marked_length_spectrum_finiteness_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization of version 1 (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved for new Lean work and documentation, except four unchanged earlier Apache-2.0 files under `lean/ContactRigidity/` (see `NOTICE`, `lean/LICENSE`, and `lean/NOTICE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_marked_length_spectrum_finiteness/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_marked_length_spectrum_finiteness/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 22:20:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982366** (`2026-12-30 22:24:01 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_marked_length_spectrum_finiteness/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_marked_length_spectrum_finiteness/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (84 files: lean/) | RFC 3161 (DigiCert): `2026-12-31 15:12:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982480** (`2026-12-31 15:56:53 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
