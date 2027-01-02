# McCullough's (2021) Conjecture on the Last Maximal Graded Shift Holds, Even Without Depth Assumptions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/RPSGS.TBJSX  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25771572  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25771571

## Abstract

We prove McCullough's (2021) conjecture on the last maximal graded shift of a finitely generated nonzero graded module with a prescribed annihilating ideal over a standard graded polynomial ring, and remove its depth comparison hypothesis as well. Let S = k[x₁, …, x_n] be a standard graded polynomial ring over a field, let M be a nonzero finitely generated graded S-module of projective dimension p, and let T_i denote the largest graded shift in homological position i of a minimal graded free resolution. For every homogeneous ideal J ⊆ Ann_S(M) and every integer 0 ≤ q ≤ ht J, we prove that T_p(M) ≤ T_{p−q}(M) + T_q(S/J). The proof compares a minimal graded free resolution of S/J with the reversed dual of a minimal graded free resolution of M and detects nonvanishing on a linear section via Hochster's canonical element theorem, yielding also a degreewise bound on the last Betti numbers β_{p,d}(M) and proving McCullough's regular-sequence shift conjecture. For a proper homogeneous ideal I of height c and quotient projective dimension p = pd_S(S/I), this establishes weak convexity T_p(S/I) ≤ T_i(S/I) + T_{p−i}(S/I) for every split with min(i, p − i) ≤ c, hence for all splits whenever p ≤ 2c + 1, and by a greatest common divisor reduction also for all splits whenever p ≤ 5 (including the case p = 4, i = 2 singled out as open in McCullough's survey).

## Contents

- `paper/mccullough_last_graded_shift_v1.pdf`: the paper (v1, 5 pages).
- `paper/mccullough_last_graded_shift_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 00:58:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982233** (`2026-12-30 01:08:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
