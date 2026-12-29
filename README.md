# Rudolph's Conjecture (1976) in Lean 4 (Palomar Submission)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25730769.svg)](https://doi.org/10.5281/zenodo.25730769)

Machine-checked Lean `v4.37.1` proof of **Rudolph's Conjecture (1976)**: nontrivial algebraic knots (links of isolated irreducible complex plane curve singularities) are linearly independent over `ℤ` in the smooth knot concordance group ([Rudolph 1976, *Notices AMS* 23, p. 410](https://www.ams.org/journals/notices/197606/197606FullIssue.pdf); [Conway, Kim, and Politarczyk 2023, Conjecture 1](https://doi.org/10.2140/agt.2023.23.765)).

**Corollary (Slice–Ribbon for algebraic knot combinations):** Every smoothly slice signed connected sum of algebraic knots is ribbon. Because every net multiplicity vanishes, the sum decomposes up to smooth isotopy into canceling pairs of knots with their concordance inverses (plus unknots), each bounding a classical ribbon disk in `B⁴`.

This repository packages the formalization (originally archived at [Thraetaona/rudolph-1976-lean](https://github.com/Thraetaona/rudolph-1976-lean), Zenodo DOI [`10.5281/zenodo.25730769`](https://doi.org/10.5281/zenodo.25730769)) in Lean `v4.37.1`'s `module` system with `Challenge.lean` / `Solution.lean` separation for multi-kernel verification via [Palomar](https://palomar-registry.org/) ([https://submit.palomar-registry.org/](https://submit.palomar-registry.org/)).

## Audit & Verification Surface

| Path | Role |
| :--- | :--- |
| [`Challenge.lean`](Challenge.lean) | Standalone statement surface importing only Mathlib (`Frontier.RudolphSmooth.rudolph : Rudolph`) |
| [`Solution.lean`](Solution.lean) | Connects `Frontier.RudolphSmooth.rudolph` to the completed proof `Frontier.RudolphProof10.rudolph` |
| [`comparator.json`](comparator.json) | `lake comparator` configuration permitting only `[propext, Quot.sound, Classical.choice]` |
| [`formalization.yaml`](formalization.yaml) | Public metadata, provenance, classification, and statement alignment (`v0.4`) |
| [`Rudolph.lean`](Rudolph.lean) | Root verification module checking both `rudolph` and `independent` (`LinearIndependent ℤ`) |
| [`Frontier/`](Frontier/) | Smooth 4D concordance, plane-curve singularity links, trace obstruction, and branched-cover proof |
| [`Canon/`](Canon/) | Singular homology, cap duality, Hurewicz, and manifold degree background (79 modules) |

## Local Build & Multi-Kernel Replay

Requires [`elan`](https://github.com/leanprover/elan) and `bubblewrap` (`bwrap`) on Linux or WSL. [`lean-toolchain`](lean-toolchain) pins `leanprover/lean4:v4.37.1`, which bundles `lake comparator`, `leanexport`, `nanoda_bin`, and `con-ron`.

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build Challenge Solution Rudolph
./scripts/verify-comparator.sh
```

## Author & License

**[Fereydoun Memarzanjany](https://www.linkedin.com/in/thraetaona/)** ([@Thraetaona](https://github.com/Thraetaona)). AI tools assisted in developing and formalizing the Lean proofs.

Licensed under [Apache-2.0](LICENSE); see [`NOTICE`](NOTICE) for third-party attributions.
