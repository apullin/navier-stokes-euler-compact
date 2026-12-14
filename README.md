# Compaction of 3D Navier-Stokes and Euler Finite-Time Blow-up Proofs

This repository is a compaction and refactoring of OpenAI's Lean 4 proofs of finite-time blow-up for the 3D Navier–Stokes and 3D Euler equations ([`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)), verified against the unmodified `ComparatorChallenges/` specifications.

The codebase has been compacted by 85.5% (6.9×) from 8.17M tokens across 2,657 files to 1.19M tokens across 86 files of readable, Mathlib-idiomatic Lean 4. The fluid blow-up proofs themselves take 917K tokens, with a reusable 271K-token ODE/PDE theory library split out into `PDE/`. Self-contained PDF mathematical expositions anchored directly to the Lean declarations are included for both proofs (150 pages for Navier–Stokes and 83 pages for Euler).

## Summary

| Component | Files | Lines | Tokens | Scope |
| :--- | ---: | ---: | ---: | :--- |
| `NavierStokes/` | 26 | 50,002 | 640,095 | Forced 3D Navier–Stokes blow-up on $\mathbb{R}^3$ and $(\mathbb{R}/\mathbb{Z})^3$, Clay Alternatives C and D |
| `Euler/` | 12 | 24,432 | 276,800 | Unforced 3D Euler singularity on $\mathbb{R}^3$ |
| **Fluid blow-up subtotal** | **38** | **74,434** | **916,895** | Combined fluid blow-up proofs |
| `PDE/` | 48 | 26,019 | 270,722 | Standalone ODE/PDE and analysis library |
| **Total** | **86** | **100,453** | **1,187,617** | 85.5% reduction from upstream |

Upstream baseline: 8,168,044 tokens across 2,657 files (compaction factor: 6.88×, or -85.5%).

## Mathematical Expositions

- [`papers/navier_stokes_3d_blowup_exposition.pdf`](papers/navier_stokes_3d_blowup_exposition.pdf): 150 pages, 1,494 Lean declaration anchors.
- [`papers/euler_3d_blowup_exposition.pdf`](papers/euler_3d_blowup_exposition.pdf): 83 pages, 735 Lean declaration anchors.

## Repository Structure

- `NavierStokes/`: Forced 3D Navier–Stokes blow-up on $\mathbb{R}^3$ and $(\mathbb{R}/\mathbb{Z})^3$ for all $\nu > 0$ (Clay Alternatives C and D). Entrypoint: `NavierStokes/ComparatorSolution.lean`.
- `Euler/`: Unforced 3D Euler singularity from smooth, compactly supported, divergence-free initial data on $\mathbb{R}^3$. Entrypoint: `Euler/Solution.lean`.
- `PDE/`: Standalone ODE/PDE and analysis library. Imports only Mathlib, with 0 imports from `NavierStokes` or `Euler`.
- `ComparatorChallenges/`: Unmodified upstream challenge specifications. See [`ComparatorChallenges/README.md`](ComparatorChallenges/README.md).
- `papers/`: Self-contained PDF expositions anchored to Lean declarations.

See [`ARCHITECTURE.md`](ARCHITECTURE.md) for module layout and dependency details.

## Build & Verification

Requires Lean `v4.34.0-rc2`.

```bash
lake exe cache get
lake build PDE NavierStokes.ComparatorSolution Euler.Solution ComparatorChallenges.NavierStokes ComparatorChallenges.Euler
```

- **Axioms**: Depends only on the standard three Lean axioms `[propext, Classical.choice, Quot.sound]`.
- **Independent checking**: Verified with Lean's C++ kernel, `nanoda` (via `lake exe comparator`), and `gruszka`.

## Compaction Trajectory

![Token Burndown](assets/burndown.svg)

See [`history/README.md`](history/README.md) for the full compaction log and track breakdown.

## License & Attribution

Apache License 2.0. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE) for full licensing and attribution details.

This work is derived from OpenAI's [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler) repository and accompanying release:

- [OpenAI blog announcement](https://openai.com/index/navier-stokes-solution/)
- [OpenAI Navier–Stokes paper (PDF)](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf)
- [OpenAI Euler paper (PDF)](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf)
