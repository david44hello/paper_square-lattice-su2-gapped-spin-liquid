# Proof Guide: One Spin-1/2 per Site Suffices for a Gapped SU(2)-Invariant Spin Liquid on the Square Lattice (Version 1)

Theorem numbers follow version 1 of the paper with this title by Dave Goel (`doi:10.5281/zenodo.25645683`; concept `doi:10.5281/zenodo.25645682`).

## Note on library comments

The comment above the compared theorem summarizes its content. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The definitions of the statement

All definitions that Theorem 1.1 uses stand in three files, and once more in `RegistryChallenge.lean`.

`SpinLiquid/Defs/Lattice.lean`, for finite systems and item 1:

- `Cfg W`, `Vec W`, `Op W`: configurations `W → Fin 2`, vectors, and operators as matrices, for `⨂_{w ∈ W} ℂ²`.
- `push f A`: for injective `f`, the operator that acts as `A` on the sites `f x` and as the identity on all other sites. The theorem uses it only for injective `f`.
- `spinRot u`: the product `u ⊗ ⋯ ⊗ u`. `flipY` is `iσ_y`. Time reversal is complex conjugation followed by `spinRot flipY`.
- `LocalTerm`: a finite set of sites of the plane and an operator on it. `IsSymmetricProjection`: it is self-adjoint, idempotent, and commutes with `spinRot u` for all `u ∈ SU(2)` and with time reversal.
- `torusHam terms N M`: the sum of all translates of the terms on the torus `ZMod N × ZMod M`. The first coordinate runs along a row, so there are `M` rows of `N` sites.
- `momentumSpace H p q`: the kernel vectors with eigenvalue `p` of the unit translation along the rows and `q` of the unit translation across them. The eigenvalues `1` and `-1` are the momenta `0` and `π`.
- `TorusLiquid`: item 1 for one torus. The Lean statement adds that the supports of the terms fit on the torus.

`SpinLiquid/Defs/Plane.lean`, for item 2:

- `PlaneState`: a compatible family of positive normalized linear functionals on the operators of all finite regions. Such a family is the same as a state of the norm closure of the local operators. This standard fact is not needed and not proved here.
- `FrustrationFree`: every translate of every term has expectation zero. `IsPure`: no proper convex combination of other states. `energyDensity`: the expectation of the terms anchored at the origin.
- `CyclicRep f E`: a representation of the local operators on a Hilbert space `E` with a cyclic vector that gives the state `f`. Item 2 says that one exists, and speaks about all of them. (`E` lives in Lean's lowest universe `Type`, as every separable Hilbert space does up to a unitary map.)
- `commVec`, `IsGenerator`: the operator `A Ω ↦ [H, A] Ω` on the space of local vectors. Only finitely many terms contribute for each `A`.
- `InResolventSet T z`: `T - z` has a bounded inverse that is defined everywhere. `BulkGap`: the generator is closable, its closure is self-adjoint, its kernel is spanned by `Ω`, and each complex number outside the resolvent set is zero or a real number that is at least `g`.

`SpinLiquid/Defs/Path.lean`, for item 3:

- Three two-level systems are adjoined at each site. Register `0` is the physical spin.
- `stabilized`: the Hamiltonian on the physical spins plus the penalty `|1⟩⟨1|` on each adjoined system. `toricCode`: the toric code on the registers `2` and `3`, which stand for the two edges that leave a site to the right and upwards, plus the penalty on the registers `0` and `1`.
- `GappedPath R k n C g H₀ H₁ p`: `k` terms at each site, each on a box of radius `R`, with norms at most `C`, continuous on `[0, 1]`, smooth on each of `n` equal pieces with first derivatives at most `C`, from `H₀` to `H₁`, with a four-dimensional kernel and all other spectrum at least `g`.
- `PathToToricCode`: one choice of `R, k, n, C, g` serves all large tori of even area, and one rule that depends only on the position modulo `Q` serves all those with both periods divisible by `Q`.

## The order of the proof

`SpinLiquid/Defs/Model.lean` has the construction: tiles, slots, marker, tags, the four states `psi`, the gates of the decoder, and the reference system with its four states `phi`.

1. **Tools.** `Ops` (operators on parts of a system), `LinAlg` (projections and gaps), `Coloring` (colorings of large tori), `CircuitLocal` (on sufficiently large tori, properly colored local unitary circuits enlarge supports by at most `2*r*n*K` for radius `r`, `n` stages and `K` colors).
2. **The row.** `Renewal` (weighted composition counts), `RowDefs`, `RowClass`, `RowBlocks` (words with given numbers of zeros at both ends), `BondModel` (gap of neighboring block pairs), `RowGap`, `RowLocal`, `Row`.
3. **The edge bits.** `FineChains`, `Fine`, `FineLocal` (the odd toric code: four sectors, gap, indistinguishability), `EdgeUnique`.
4. **Encoding and decoding.** `Marker`, `TileStates`, `Tilings`, `Singlets`, `Translations`, `States`, `Tiles`, `Edges`, `Lifts`, `Decoder`, `GateLocal`. For `N,M ≥ 1000`, `decoder_psi` takes `psi` with clean auxiliary bits to `phi` for any one coloring `c` of the sites. The same `c` sets the gate order in all seven stages.
5. **The Hamiltonian and item 1.** `Parent` (four projections that kill all four states on all large tori of even area and dominate the compressed reference terms for every `Proper 80` coloring with the chosen palette), `TorusCase`.
6. **Item 2.** `RefUnique` and `LocalUnique` (local uniqueness), `PlaneGround`, `PlaneSymmetry`, `Gns`, `BulkForm`, `BulkOperator`, `PlaneCase`.
7. **Item 3.** `Deform` (joining gapped paths), `Conjugate` (removing the decoder), `PathRows`, `PathFlip`, `PathCase`.
8. **The theorem.** `SpinLiquid/Paper/Statements.lean` puts the three items together.

## Where the Lean proof differs from the printed one

The construction in `Model.lean` is a variant of the printed one: tiles of 70 or 71 sites, six slots, one tag of four spins for each slot, the amplitude `2^(-k/2)`, up to one common factor, for a tiling with `k` tiles, another marker on 40 spins, and three auxiliary two-level systems at each site. Each local projection is onto all vectors of its box that are orthogonal to the slices of the four ground states on all large tori of even area. The paper uses the span of the rotated ranges of the compressed terms of the reference system. The path of item 3 has other intermediate steps. Theorem 1.1 is a statement of existence, so it is proved in full. Lean proves what Theorem 1.1 needs, for this variant. It does not state the auxiliary results of Sections 2 to 6 themselves. Proposition 7.1 on two separated spins is not in Lean.

## The checks

- `./scripts/check.sh` compares the hashes of the statement files, scans all Lean files for open proofs, axioms and unsafe constructs (only `RegistryChallenge.lean` has one open proof, on purpose), builds the library, and confirms the axioms of `theorem_1_1`.
- `lake comparator --config comparator.json` checks with Lean's kernel that `RegistrySolution` proves the statement of `RegistryChallenge.lean`, with the same definitions and only the three standard axioms. With `--paranoid` it also runs the independent checkers nanoda, con-leche and con-ron.
