# Rudolph's conjecture in smooth knot concordance

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25730769.svg)](https://doi.org/10.5281/zenodo.25730769)

**Nontrivial algebraic knots are linearly independent over the integers in the smooth knot concordance group.** This repository formalizes the question posed by Lee Rudolph in 1976 (*Notices of the AMS* 23, p. 410) in the formulation of [Conway, Kim and Politarczyk, Conjecture 1](https://doi.org/10.2140/agt.2023.23.765).

Choose finitely many distinct nontrivial algebraic knot types. Take any connected sum of copies of those knots and their concordance inverses, in any order. If the sum bounds a smooth, properly embedded disk in the standard four-ball, each knot type occurs as often as its inverse.

**Informal corollary.** Every smoothly slice signed sum of algebraic knots is ribbon. The vanishing counts let us pair each knot with its reversed mirror. [Each pair bounds a ribbon disk](https://doi.org/10.1016/j.topol.2023.108417), and boundary connected sum preserves ribbonness. This deduction is outside the Lean targets. The result concerns smooth concordance and leaves the general slice–ribbon conjecture open.

## Reading the proof

The [statement](Challenge.lean) describes a knot in the unit three-sphere in two complex coordinates. An algebraic knot is the oriented link of a plane curve singularity. A negative copy reverses the parameter and reflects one ambient real coordinate. The disk condition fixes the boundary image without choosing a collar or framing.

The proof uses the disk exterior and the return map on a page of the knot fibration. If a signed count is nonzero, the trace obstruction rules out a particular equivariant branched covering of a capped surface. [The construction](Frontier/RudolphGlobal10/Proofs.lean) supplies such a covering on that same surface, giving a [contradiction](Frontier/RudolphReject10/Proofs.lean).

The [annulus comparison](Frontier/RudolphAnnulus8M/Proofs.lean) identifies equality in the quotient with smooth concordance by an annulus in the product of the three-sphere and an interval. The [final proof](Frontier/RudolphProof10/Proofs.lean) uses this comparison to derive integer linear independence.

## What the checks cover

| File | Purpose |
| --- | --- |
| [Challenge.lean](Challenge.lean) | States the geometric vanishing theorem independently. Its single intentional `sorry` marks the statement to be proved. |
| [Solution.lean](Solution.lean) | Supplies the proof of `Frontier.RudolphSmooth.rudolph` without importing the challenge. |
| [comparator.json](comparator.json) | Selects that one declaration and permits only `propext`, `Quot.sound` and `Classical.choice`. |
| [Rudolph.lean](Rudolph.lean) | Checks the geometric and group formulations, including `Frontier.RudolphProof10.independent`, and prints their axiom dependencies. |
| [Sanity.lean](Frontier/RudolphSmooth/Sanity.lean) | Tests the unknot, flat disk, connected sums, boundary conditions, inverse signs and multiplicities. |
| [formalization.yaml](formalization.yaml) | Records sources, authorship, automation, review and scope. |

Comparator checks the single selected statement against its proof. The group formulation is checked by the root module. See [GitHub Actions](https://github.com/Thraetaona/rudolph-1976-palomar/actions) for results at a particular commit. A successful build and an independent kernel replay are separate checks.

## Reproduction

This is a Lean 4.37.1 port of the [original Lean 4.34.1 release](https://github.com/Thraetaona/rudolph-1976-lean/tree/v0.1.0), archived on [Zenodo](https://doi.org/10.5281/zenodo.25730769). Use Linux or WSL with [elan](https://github.com/leanprover/elan), Python 3 and Bubblewrap installed. Run these commands from the repository root as an unprivileged user.

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build Challenge Solution Rudolph Frontier.RudolphSmooth.Sanity
./scripts/verify-comparator.sh
```

The [verification script](scripts/verify-comparator.sh) uses the pinned toolchain and its bundled kernels. The repository follows the [Palomar format](https://palomar-registry.org/how-to-submit). The [submission form](https://submit.palomar-registry.org/) takes an immutable commit.

## Author and license

**[Fereydoun Memarzanjany](https://www.linkedin.com/in/thraetaona/)** ([@Thraetaona](https://github.com/Thraetaona)) directed the project. AI agents contributed to the mathematical arguments, Lean proofs, verification and documentation. See the [project disclosure](formalization.yaml).

Released under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for third-party credits.
