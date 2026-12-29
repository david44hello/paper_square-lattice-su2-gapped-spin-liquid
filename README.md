# One Spin-1/2 per Site Suffices for a Gapped SU(2)-Invariant Spin Liquid on the Square Lattice

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/PKCNP.CDVWS  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25732546  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25645682  
**Hexagon Math:** https://hexagonmath.org/2612.08241

## Abstract

Theorems of Lieb–Schultz–Mattis type rule out a unique gapped ground state on suitable tori when a translation- and spin-rotation-invariant system has an odd number of spins 1/2 in each cell. We prove that a gapped spin liquid is nevertheless possible with a single spin 1/2 at each site of the square lattice. Our Hamiltonian is a finite-range, frustration-free sum of local projections, invariant under unit translations, spin rotations and time reversal. On every torus of even area with both periods sufficiently large it has four ground states, exactly indistinguishable by local measurements, and a spectral gap of at least 49/50. On the plane the unique frustration-free state is pure, symmetric and gapped. After we adjoin product spins on the same tori, a uniformly gapped local path that may break the symmetries leads to the toric code with decoupled spins. The ground states superpose all tilings of each row by intervals of two consecutive lengths. A local decoder maps the tilings to one reference system, whose gap bound carries over to the spins. The interactions involve many spins.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_square-lattice-su2-gapped-spin-liquid/tree/v1.01/lean (checked with `lake comparator` using `nanoda` 0.4.32 and also available at `main/lean`). The main result, Theorem 1.1 with all three items (`SpinLiquid.theorem_1_1`), is formally proved directly from Lean's three standard axioms with no hypotheses, no external results assumed, no custom axioms, and no steps of this paper's own proof assumed. Lean proves this existence claim using a different construction. The printed auxiliary results (Proposition 2.1, Lemmas 3.1, 4.1 and 4.2, and Proposition 4.3) and the result on two separated spins at bounded energy (Proposition 7.1) are outside the formalization. See [`lean/README.md`](lean/README.md).

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_square-lattice-su2-gapped-spin-liquid/

## Contents

- `paper/square_lattice_su2_gapped_spin_liquid_v3.pdf`: the paper (v3, 22 pages).
- `paper/square_lattice_su2_gapped_spin_liquid_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_square-lattice-su2-gapped-spin-liquid/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_square-lattice-su2-gapped-spin-liquid/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 03:30:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981635** (`2026-12-26 03:55:38 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_square-lattice-su2-gapped-spin-liquid/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_square-lattice-su2-gapped-spin-liquid/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 07:15:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981660** (`2026-12-26 07:36:36 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_square-lattice-su2-gapped-spin-liquid/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_square-lattice-su2-gapped-spin-liquid/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 23:25:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982077** (`2026-12-28 23:47:30 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
