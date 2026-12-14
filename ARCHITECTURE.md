# Architecture

This repository is split into three Lean libraries with a strict one-way dependency rule:

```
            Mathlib
               │
               ▼
     ┌──────────────────┐
     │       PDE        │  problem-agnostic analysis: Sobolev spaces, Fourier/elliptic tools,
     │  (48 modules)     │  jet algebra, evolution equations, standard Navier–Stokes theory
     └──────────────────┘
          │          │
          ▼          ▼
 ┌──────────────┐  ┌──────────────┐
 │ NavierStokes │  │    Euler     │   the two blowup constructions and their
 │ (26 modules) │  │ (12 modules) │   Comparator-facing statements
 └──────────────┘  └──────────────┘
          │                 │
          ▼                 ▼
 NavierStokes.ComparatorSolution   Euler.Solution      (checked against ComparatorChallenges/)
```

* **`PDE/`** imports only `Mathlib.*` and `PDE.*` — never `NavierStokes.*` or `Euler.*`
  (checked mechanically: `grep -rE '^import (NavierStokes|Euler)' PDE PDE.lean` is empty).
* **`NavierStokes/`** and **`Euler/`** import `PDE.*` modules directly (never the `PDE` umbrella)
  and are independent of each other.
* The four root theorems are unchanged and live at their original paths:
  `NavierStokes.Comparator.navier_stokes_breakdown_R3`,
  `NavierStokes.Comparator.navier_stokes_breakdown_periodic` (`NavierStokes/ComparatorSolution.lean`),
  `Euler.euler_breakdown_R3`, `Euler.exists_compact_smooth_euler_singularity` (`Euler/Solution.lean`).
  Each depends only on `[propext, Classical.choice, Quot.sound]`.

## Size

| Library | Modules | Tokens | Share |
|---|---:|---:|---:|
| `PDE` | 48 | 270,722 | 22.8% |
| `NavierStokes` | 26 | 640,095 | 53.9% |
| `Euler` | 12 | 276,800 | 23.3% |
| **Total** | 86 | **1,187,617** | +5,613 vs. the pre-split 1,182,004 (+0.47%) |

Tokens are identifiers, numerals and single non-alphanumeric symbols outside comments, excluding
`import` lines (so docstrings are free); the same count was used for the pre-split baseline.

## How the split was computed

1. **Exact dependencies.** A Lean metaprogram loads the compiled environment and records, for every
   project constant, its module, source range and the project constants used in its type and value.
   Auxiliary constants (`match_N`, equation lemmas, …) are attributed to their parent declaration;
   shared `_proof_N`/`_simp_N` auxiliaries are ignored because Lean regenerates them on demand.
2. **Classification.** For Euler, every declaration that transitively depends on the packet / grade /
   correction / source construction is construction-specific; everything else is generic. For
   Navier–Stokes, eight parallel audits classified every `-- ===` section by content (similarity
   ansatz, schedules, cones, slow base, waves, gauges and the `Actual*` cycle are specific), and the
   generic set is the largest dependency-closed subset of the generic sections plus the named
   generic parts of mixed sections.
3. **Deletion-based extraction.** Each source file is split into a generic part and a specific part
   by deleting declarations while keeping every scope command (`namespace`, `section`, `open`,
   `variable`, `include`, …). Every moved proof therefore elaborates in its original context. Local
   instances moved to `PDE` are re-enabled on the construction side with `attribute [local instance]`,
   `export` aliases follow their targets, and moved private helpers became public.

Moved declarations keep their original fully qualified names (e.g. `EulerCylinderSobolev.*`,
`NavierStokes.FlatCutoff.*`) so that the extraction is purely a relocation; renaming the
namespaces to `PDE.*` is mechanical future work. `PDE` builds with `autoImplicit = false` and
`warningAsError = true`. The Navier–Stokes-derived `PDE` modules locally re-enable `autoImplicit`
(the original Navier–Stokes library used Lean's default, and its proofs rely on auto-bound
implicits) and disable the stylistic `linter.unusedSectionVars` (127 such warnings were already
reported by the original Navier–Stokes build); every other warning in moved code was fixed.

## The `PDE` library

### `PDE.Basic`

| Module | Tokens | Theorems | Definitions | Contents |
|---|---:|---:|---:|---|
| `PDE.Basic` | 1,392 | 13 | 15 | Basic operator notation and Lax–Milgram projections |

### `PDE.Sobolev` — Sobolev spaces on ℝ³ and on the cylinder ℝ³ × 𝕋

| Module | Tokens | Theorems | Definitions | Contents |
|---|---:|---:|---:|---|
| `PDE.Sobolev.CylinderClassical` | 9,532 | 85 | 54 | Classical cylinder fields and mean Gevrey estimates |
| `PDE.Sobolev.CylinderL2` | 8,542 | 87 | 63 | L² theory on the cylinder ℝ³ × 𝕋 |
| `PDE.Sobolev.CylinderSobolev` | 5,930 | 48 | 29 | Derivative-word Sobolev norms on ℝ³ × 𝕋 |
| `PDE.Sobolev.CylinderSobolevSpace` | 5,083 | 52 | 36 | Hilbert Sobolev spaces on ℝ³ × 𝕋 and heat smoothing |
| `PDE.Sobolev.IsometricAction` | 12,351 | 89 | 53 | Isometric actions, harmonic estimates and mixed boundary problems |
| `PDE.Sobolev.ParameterSobolev` | 6,397 | 63 | 17 | Parameter-dependent Sobolev blocks |
| `PDE.Sobolev.Resolvent` | 624 | 6 | 0 | Closed-interval derivatives and resolvent calculus |
| `PDE.Sobolev.SobolevPointEvaluation` | 3,103 | 24 | 19 | Sobolev point evaluation and smooth products |
| `PDE.Sobolev.SolenoidalLp` | 4,870 | 53 | 25 | Solenoidal L² spaces and Lp calculus on ℝ³ |

### `PDE.FourierElliptic` — vector calculus, Fourier and elliptic tools

| Module | Tokens | Theorems | Definitions | Contents |
|---|---:|---:|---:|---|
| `PDE.FourierElliptic.CylindricalCalculus` | 4,321 | 44 | 42 | Cylindrical charts, stream functions and radial moments |
| `PDE.FourierElliptic.CylindricalWaves` | 9,536 | 77 | 41 | Cylindrical curl, vector potentials and chart naturality |
| `PDE.FourierElliptic.GevreyComposition` | 8,540 | 54 | 31 | Gevrey composition and smooth flows |
| `PDE.FourierElliptic.GevreyOperators` | 3,059 | 25 | 6 | Gevrey operator calculus and coercive parameter families |
| `PDE.FourierElliptic.HarmonicCalculus` | 12,775 | 106 | 79 | Angular harmonic calculus |
| `PDE.FourierElliptic.PolarCharts` | 4,283 | 62 | 24 | Squared partitions of unity and polar charts |
| `PDE.FourierElliptic.PressureInverse` | 10,394 | 74 | 29 | Sobolev pressure inverse and nonlinear product estimates |
| `PDE.FourierElliptic.SmoothFamilyTorusInverse` | 2,800 | 22 | 23 | Torus inverses for smooth families |
| `PDE.FourierElliptic.TorusInverse` | 6,422 | 56 | 38 | Fourier analysis on the two-torus |
| `PDE.FourierElliptic.VectorCalculus` | 3,889 | 45 | 13 | Vector calculus and Gevrey cutoffs on ℝ³ |

### `PDE.JetAlgebra` — cutoffs, jets, weighted classes and holomorphic families

| Module | Tokens | Theorems | Definitions | Contents |
|---|---:|---:|---:|---|
| `PDE.JetAlgebra.AnalyticJets` | 7,454 | 53 | 40 | Weighted power-series jet spaces |
| `PDE.JetAlgebra.BorelExtension` | 2,518 | 22 | 18 | Borel extensions and moment repair |
| `PDE.JetAlgebra.DiagonalResidual` | 2,868 | 18 | 5 | Jet rates of residual differences |
| `PDE.JetAlgebra.EdgeWeights` | 4,292 | 19 | 17 | Flat edge weights and periodic primitives |
| `PDE.JetAlgebra.FlatCutoff` | 5,036 | 42 | 24 | Flat cutoffs and flat primitives |
| `PDE.JetAlgebra.HolomorphicExtension` | 1,338 | 16 | 12 | Parametric extensions and holomorphic regularity |
| `PDE.JetAlgebra.HolomorphicFamily` | 5,082 | 26 | 32 | Cauchy estimates and holomorphic families |
| `PDE.JetAlgebra.SmoothFamilies` | 6,304 | 51 | 33 | Smooth parameter families, cutoffs and parametric integrals |
| `PDE.JetAlgebra.WaveEdgeExtension` | 1,033 | 3 | 6 | Edge extensions with flat weights |
| `PDE.JetAlgebra.WeightedClasses` | 8,773 | 71 | 37 | Transport primitives and weighted function classes |
| `PDE.JetAlgebra.WeightedJets` | 11,386 | 85 | 24 | Weighted jet algebra |

### `PDE.Evolution` — evolution equations and standard Navier–Stokes theory

| Module | Tokens | Theorems | Definitions | Contents |
|---|---:|---:|---:|---|
| `PDE.Evolution.AxisymmetricResidual` | 8,378 | 66 | 47 | Axisymmetric fields and their Navier–Stokes residuals |
| `PDE.Evolution.BanachFlow` | 2,218 | 18 | 12 | Smooth Banach-space flows |
| `PDE.Evolution.ContinuousPath` | 2,890 | 29 | 17 | Continuous-time Bochner path calculus |
| `PDE.Evolution.HeatProfileExtension` | 2,579 | 34 | 19 | Heat-profile extensions and moment corrections |
| `PDE.Evolution.LinearDuhamel` | 8,133 | 49 | 49 | Linear evolution operators and Duhamel formulas |
| `PDE.Evolution.LpEvolution` | 9,503 | 83 | 50 | Cross products, time derivatives and Lp evolutions |
| `PDE.Evolution.NavierStokesOperators` | 1,180 | 11 | 35 | Smooth-map notation and the Navier–Stokes operators |
| `PDE.Evolution.ParametricODE` | 5,135 | 15 | 22 | Linear ODEs with parameters |
| `PDE.Evolution.PeriodicUniqueness` | 2,419 | 20 | 4 | Periodic integration, lifespan and periodic uniqueness |
| `PDE.Evolution.Periodization` | 3,220 | 29 | 35 | Lattice periodization and localization |
| `PDE.Evolution.RadialPullback` | 5,300 | 45 | 16 | Radial pullbacks and polynomial jets |
| `PDE.Evolution.SmoothTimeField` | 9,805 | 65 | 62 | Smooth time-dependent fields and Lipschitz flows |
| `PDE.Evolution.TimeH1` | 3,234 | 31 | 21 | H¹-in-time reconstruction and endpoint problems |
| `PDE.Evolution.TimeLp` | 7,173 | 78 | 43 | Bochner time-Lp spaces and weak time derivatives |
| `PDE.Evolution.Volterra` | 3,382 | 23 | 20 | Volterra convolution, interpolation and Sobolev heat flow |
| `PDE.Evolution.VolterraRegularity` | 1,827 | 9 | 4 | Regularity of Volterra primitives |
| `PDE.Evolution.WholeSpaceUniqueness` | 14,419 | 71 | 31 | Whole-space comparison and uniqueness |

## The `NavierStokes` library

The construction proceeds from the self-similar ansatz (`NavierStokes.SimilarityAnsatz`) through the
slow base, the outgoing/heat-switch cones, the wave and gauge corrections and the `Actual*` correction
cycle to the candidate assembly and the two breakdown theorems (`NavierStokes.ComparatorR3Theorem` →
`NavierStokes.ComparatorSolution`). The notation shared by all of it (`Sm`, `jDeriv`, `Rfn`, …) and the
Navier–Stokes operators are defined in `PDE.Evolution.NavierStokesOperators`.

| Module | Tokens | Theorems | Definitions | Contents |
|---|---:|---:|---:|---|
| `NavierStokes.ActualCandidateAssembly` | 21,685 | 92 | 80 | Actual candidate assembly |
| `NavierStokes.ActualCoreSupport` | 34,987 | 162 | 92 | Actual core support |
| `NavierStokes.ActualCyclePreservation` | 46,260 | 234 | 136 | Actual cycle preservation |
| `NavierStokes.ActualPrimaryCovariance` | 35,023 | 261 | 189 | Actual primary covariance |
| `NavierStokes.AssembledSlowBase` | 66,585 | 367 | 329 | The assembled slow base |
| `NavierStokes.ClosedNativeWaveIdentities` | 19,077 | 84 | 64 | Native wave identities |
| `NavierStokes.ComparatorR3Theorem` | 4,505 | 11 | 16 | Comparator definitions and the breakdown theorems |
| `NavierStokes.ComparatorSolution` | 163 | 2 | 0 | Navier–Stokes Comparator submission: options (C) and (D) |
| `NavierStokes.FuturePressureBounds` | 21,654 | 166 | 107 | Future pressure bounds |
| `NavierStokes.GaugeDefectTransport` | 59,547 | 276 | 204 | Gauge transport and defect bounds |
| `NavierStokes.GlobalSlowProfiles` | 31,678 | 192 | 233 | Global slow profiles |
| `NavierStokes.HeatSwitchCone` | 18,433 | 121 | 106 | The heat-switch cone |
| `NavierStokes.LeadingStressWeights` | 45,065 | 210 | 188 | Leading stress weights |
| `NavierStokes.NaturalEntrance` | 14,748 | 80 | 88 | The natural entrance profile |
| `NavierStokes.OutgoingCone` | 17,977 | 61 | 52 | The outgoing profile cone |
| `NavierStokes.OutgoingEntranceCone` | 10,942 | 126 | 75 | The outgoing entrance cone |
| `NavierStokes.ParticularControl` | 40,916 | 182 | 139 | Scaled control of particular waves |
| `NavierStokes.PhaseJetBounds` | 5,216 | 26 | 32 | Phase-family jet bounds |
| `NavierStokes.PhysicalWaveSum` | 9,851 | 78 | 62 | Physical wave sums |
| `NavierStokes.PrimaryODE` | 15,629 | 120 | 122 | The primary amplitude ODE |
| `NavierStokes.ProfileHistories` | 10,753 | 160 | 116 | Outgoing schedules and profile histories |
| `NavierStokes.RenormalizedHeatMoment` | 14,980 | 105 | 117 | Renormalized heat moments |
| `NavierStokes.SimilarityAnsatz` | 8,814 | 67 | 68 | The self-similar blowup ansatz |
| `NavierStokes.SlowBaseResidual` | 30,761 | 127 | 168 | Slow-base residuals and correction states |
| `NavierStokes.SlowBorelBase` | 12,956 | 71 | 80 | The slow Borel base |
| `NavierStokes.WaveInteraction` | 41,890 | 238 | 223 | Wave interaction bounds |

## The `Euler` library

The construction runs from the packet ODE dynamics through the packet jets, providers, correction
tower and rescalings to the stage induction (`Euler.SingularityAssembly`) and the final statements
(`Euler.Solution`, with the Comparator-facing definitions in `Euler.Definitions`).

| Module | Tokens | Theorems | Definitions | Contents |
|---|---:|---:|---:|---|
| `Euler.CurlTransport` | 505 | 2 | 1 | Vorticity transport |
| `Euler.Definitions` | 898 | 0 | 11 | Solution-side definitions for the Euler Comparator challenge |
| `Euler.PacketDynamics` | 12,643 | 43 | 21 | Packet ODE dynamics |
| `Euler.PacketGrades` | 1,141 | 11 | 7 | Finite packet grades |
| `Euler.PacketJets` | 9,844 | 68 | 69 | Packet jets and the profile recursion |
| `Euler.PacketMajorants` | 289 | 2 | 3 | Packet majorants |
| `Euler.PacketPiola` | 3,117 | 21 | 18 | Piola identities for packets |
| `Euler.PacketProviders` | 36,128 | 222 | 246 | Packet providers on the cylinder |
| `Euler.PacketRescaling` | 70,051 | 287 | 361 | Packet rescaling and correction sources |
| `Euler.PacketTower` | 38,490 | 156 | 114 | The all-order drift correction tower |
| `Euler.SingularityAssembly` | 89,763 | 335 | 400 | Assembly of the Euler singularity |
| `Euler.Solution` | 13,931 | 44 | 23 | Euler Comparator submission |

## Verification

```sh
lake exe cache get
lake build PDE NavierStokes.ComparatorSolution Euler.Solution \
  ComparatorChallenges.NavierStokes ComparatorChallenges.Euler
```

The build prints `#print axioms` for the four main theorems; each must read
`[propext, Classical.choice, Quot.sound]`. `PDE` and `Euler` build with `warningAsError = true`.

Independent checking with [Comparator](https://github.com/leanprover/comparator) (Lean kernel and
nanoda), with `landrun`, `lean4export` and `nanoda_bin` on `PATH`:

```sh
lake exe comparator ComparatorChallenges/NavierStokes.json
lake exe comparator ComparatorChallenges/Euler.json
```

The numbers in this file correspond to commit `d08aff0a`.
