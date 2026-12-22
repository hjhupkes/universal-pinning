# Universal pinning for the cubic lattice Nagumo equation

[Read the paper (PDF)](paper/paper_pinning.pdf)

This Lean project verifies that the pinning interval of the homogeneous cubic lattice Nagumo equation has positive width around the balanced parameter for every positive diffusion coefficient. The proof constructs a balanced action minimizer, proves stationary isolation, and continues an isolated minimum to nearby parameters.

## Results

The [definitions guide](Definitions/README.md) links the paper's definitions and notation to the Lean sources and the checks that relate them. The two numbered definitions have individual files in [Definitions](Definitions/). The [unnumbered definitions](Definitions/implicit_definitions/) are grouped by topic.

The [result index](Results/README.md) lists the 19 original numbered theorems, propositions and lemmas in Sections 1–5. Each result file gives the paper's statement, imports its proof modules, and checks the corresponding Lean declarations and their transitive axioms. Appendix A quotes Ushiki's theorem as external input for an alternative argument. The formal proof of the main result uses the paper's own noncoincidence theorem.

## Build

Install Git and Lean's `elan` toolchain manager. From the repository root, run

```sh
lake exe cache get
lake build
```

The first command fetches Mathlib's build cache. The default build checks the definitions and all 19 result files, allowing only `propext`, `Classical.choice`, and `Quot.sound` as axioms. Run `lake build Definitions` for just the definition checks. To check the main theorem alone, run

```sh
lake build Results.Theorem_1_1_PositivePinningWidth
```

PowerShell users can also select a result by its manuscript label, for example `./scripts/verify.ps1 -Result 'thm:H'`. The toolchain file pins Lean 4.36.0-rc2, and the Lake manifest locks Mathlib and its dependencies.

## Proof sources

- All proof modules live directly in [Pinning](Pinning/) and use `Pinning.*` imports. [BalancedPinning.lean](Pinning/BalancedPinning.lean) assembles the variational, spatial dynamics and persistence results into the main theorem.
- [Results/statements.json](Results/statements.json) maps manuscript labels to Lean declarations. Some statements use several declarations, for example to combine a finite sorting estimate with its lattice energy bound. The correspondence with the paper is a mathematical reading of the formal statements.

