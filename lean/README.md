<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The main theorem of the paper, Theorem 1.1 with its three items, is proved from Lean's three standard axioms. No result of others and no step of the paper is assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all proofs against Lean's standard axioms | passed |
| nanoda | an independent proof checker verified the exported kernel environment | passed |
| Comparator | the theorem that is proved is exactly the one we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_square-lattice-su2-gapped-spin-liquid/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: One Spin-1/2 per Site Suffices for a Gapped SU(2)-Invariant Spin Liquid on the Square Lattice

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_square-lattice-su2-gapped-spin-liquid).

## What is proved

**Theorem 1.1**, as one Lean theorem, `SpinLiquid.theorem_1_1` in `SpinLiquid/Paper/Statements.lean`. It has no hypotheses. It says that there is a finite list of orthogonal projections on finite subsets of the square lattice, with one spin 1/2 at each site, each commuting with all spin rotations and with time reversal, such that the sum of all their translates, with coefficient one, has these properties:

1. **Tori.** On the periodic lattices with `M` rows of `N` sites, `N` and `M` sufficiently large and `N * M` even: the kernel has dimension four and consists of singlets. The spectrum off the kernel is at least 49/50. For the kernel projection `P` and every operator `A` in an axis-aligned periodic box with at most `N/2` sites along a row and `M/2` along a column, `P A P` is a multiple of `P`. For odd `M` the joint momenta in the kernel are (0, 0) and (π, 0), each twice. For odd `N` they are (0, 0) and (0, π), each twice.
2. **Plane.** There is exactly one frustration-free state, a state in which every translated projection has expectation zero. It is pure, invariant under lattice translations, spin rotations and time reversal, and it is the only translation-invariant state of minimal energy density. It has a cyclic representation. In each cyclic representation the operator `A Ω ↦ [H, A] Ω` on the local vectors is closable, its closure is self-adjoint with kernel spanned by `Ω`, and the rest of the spectrum is real and at least 49/50.
3. **Phase.** After three two-level systems are adjoined at each site, with one-site penalties, there is on each of these large tori a piecewise smooth path of sums of local terms on `[0, 1]` from the Hamiltonian to the toric code with one-site penalties. The kernel has dimension four and the gap has one positive lower bound along all paths. The range, the number of terms at each site, their norms, the number of pieces and the norms of the first derivatives on each piece are bounded uniformly. One periodic rule serves all large tori of even area whose periods are both divisible by a fixed number.

The file `RegistryChallenge.lean` has this statement together with every definition that it uses. Its proof is left open there on purpose, the library has it.

## What is assumed

Nothing beyond Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The theorem has no hypotheses, and the library declares no axiom.

## Where the Lean proof differs from the printed one

Theorem 1.1 says that a Hamiltonian exists. The Lean proof constructs a Hamiltonian by the plan of the paper, with other numbers, other local projections and simpler choices in some places:

- The tiles of a row have 70 or 71 sites (62 or 63 in the paper), six slots (eight in the paper) and a tag of four spins for each slot (one tag of 14 spins for all slots in the paper).
- The superposition of all tilings gives a tiling with `k` tiles the amplitude `2^(-k/2)`, up to one common factor (equal amplitudes in the paper).
- The marker at the start of a tile is another singlet on 40 spins. One exchange argument handles shifts of 1 through 37 sites by comparing a proposed marker with the current or next tile marker.
- The decoder uses three auxiliary two-level systems at each site: a start bit and the bits of two edges.
- Each local projection is onto all vectors of its box that are orthogonal to the slices of the four ground states on all large tori of even area (in the paper, onto the span of the rotated ranges of the compressed terms of the reference system, over the listed proper local colorings).
- The path of item 3 has other intermediate steps.

Lean proves what Theorem 1.1 needs, for this variant. It does not state the auxiliary results of Sections 2 to 6 themselves. For example, it has no statement about states on the infinite line, or about the plane state of the odd toric code in Lemma 3.1.

## What is not in Lean

- **Proposition 7.1** (two separated spins at bounded energy). It is a separate result about trial states and no part of Theorem 1.1.
- The printed construction with its own numbers and its own local projections, see above, and with it Proposition 2.1, Lemma 3.1, Lemmas 4.1 and 4.2 and Proposition 4.3 as printed.
- The remarks on the literature and on physics in Sections 1 and 8.

## Guide and claim map

[`WHAT_TO_READ.md`](WHAT_TO_READ.md) explains the definitions, the order of the files and the checks. [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) puts each printed clause of Theorem 1.1 beside its place in Lean.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.37.1`), then run from this directory:

```bash
./scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

To verify that `RegistrySolution` proves exactly the statement in `RegistryChallenge.lean`:

```bash
lake comparator --config comparator.json
lake comparator --paranoid --config comparator.json
```

Expected final line from each command:

```text
Your solution is okay!
```

To see the statement and its axioms:

```bash
lake env lean PrintAxioms.lean
```

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
