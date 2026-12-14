import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.MeanValue

/-!
# Smooth-map notation and the Navier–Stokes operators

Shared notation for smooth maps and jets (`Sm`, `SmOn`, `jDeriv`, `Rfn`, `LinR`, `GermEq`, ...),
Euclidean point types, and the incompressible Navier–Stokes operators on `ℝ × ℝ³`: time and
space derivatives, advection, divergence, pressure gradient, Laplacian and the residual
`∂ₜu + (u·∇)u − Δu + ∇p`, with unit spatial periodicity predicates.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Function MeasureTheory Classical Fin Real
open Set hiding pi
open Filter hiding pi
abbrev R2 := ℝ × ℝ
abbrev Plane := R2
abbrev Point := R2
abbrev Space := EuclideanSpace ℝ $ Fin 3
abbrev SpaceTime := ℝ × Space
abbrev PhysicalPoint := ℝ × R2
-- === NavierStokes.ProblemStatement ===
section
namespace ProblemStatement
variable {V : Type*}
abbrev VelocityField := SpaceTime → Space
abbrev PressureField := SpaceTime → ℝ
def coordinateVector (i : Fin 3) : Space := EuclideanSpace.single i 1
def preSingularDomain : Set SpaceTime := Ico 0 1 ×ˢ univ
def futureDomain : Set SpaceTime := Ici 0 ×ˢ univ
def UnitSpatialPeriodsOn (times : Set ℝ) (g : SpaceTime → V) :=
  ∀ t ∈ times, ∀ x i,
    g (t, x + coordinateVector i) = g (t, x)
variable (u : VelocityField) (p : PressureField) (t : ℝ) (x : Space)
def temporalDerivative :=
  fderiv ℝ (fun s ↦ u (s, x)) t 1
def spatialDerivative :=
  fderiv ℝ (fun y ↦ u (t, y)) x
def advection :=
  spatialDerivative u t x $ u (t, x)
def spatialDivergence :=
  ∑ i, (spatialDerivative u t x $ coordinateVector i) i
def pressureGradient :=
  ∑ i,
    (fderiv ℝ (fun y ↦ p (t, y)) x $ coordinateVector i) • coordinateVector i
def spatialLaplacian :=
  ∑ i,
    fderiv ℝ (spatialDerivative u t · $ coordinateVector i)
      x (coordinateVector i)
def navierStokesResidual :=
  temporalDerivative u t x + advection u t x - spatialLaplacian u t x +
    pressureGradient p t x
def CompactFutureTimeSupport (f : VelocityField) :=
  ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ x, f (t, x) = 0
@[simp] theorem zero_residual :
    navierStokesResidual (fun _ ↦ 0) (fun _ ↦ 0) t x = 0 := by
  unfold navierStokesResidual temporalDerivative advection spatialLaplacian spatialDerivative pressureGradient
  simp
end ProblemStatement
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
abbrev SmOn s := ContDiffOn ℝ ∞ f s
abbrev Sm := ContDiff ℝ ∞ f
abbrev SmAt x := ContDiffAt ℝ ∞ f x
abbrev jDeriv n (f : E → F) := iteratedFDeriv ℝ n f
abbrev rDeriv := fderiv ℝ f
abbrev DfAt x := DifferentiableAt ℝ f x

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by simp
open scoped Laplacian in
open ProblemStatement InnerProductSpace in
/-- The coordinate trace of the second derivative is the Euclidean Laplacian. -/
theorem sum_partials_eq_laplacian {f : Space → F} {x : Space} (hf : ContDiffAt ℝ 2 f x) :
    (∑ i, rDeriv (rDeriv f · (coordinateVector i)) x (coordinateVector i)) = Δ f x := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis _ $ EuclideanSpace.basisFun _ ℝ,
    coordinateVector, iteratedFDeriv_two_apply, fderiv_clm_apply
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
theorem JetBounds.norm_const_smul_jet {g : E → F} {x} (hf : SmAt g x) (c : ℝ) n :
    ‖jDeriv n (c • g ·) x‖ = ‖c‖ * ‖jDeriv n g x‖ := by
  rw [jDeriv, iteratedFDeriv_const_smul_apply' (hf.of_le $ nat_le_infty n), norm_smul]

section
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {g : X → Y} {U x n}

theorem _root_.ContDiffOn.contDiffAt_open
    (h : ContDiffOn 𝕜 n g U) (hU : IsOpen U) (hx : x ∈ U) : ContDiffAt 𝕜 n g x :=
  h.contDiffAt $ hU.mem_nhds hx

theorem _root_.ContDiffWithinAt.contDiffAt_open
    (h : ContDiffWithinAt 𝕜 n g U x) (hU : IsOpen U) (hx : x ∈ U) : ContDiffAt 𝕜 n g x :=
  h.contDiffAt $ hU.mem_nhds hx

theorem _root_.DifferentiableOn.differentiableAt_open
    (h : DifferentiableOn 𝕜 g U) (hU : IsOpen U) (hx : x ∈ U) : DifferentiableAt 𝕜 g x :=
  h.differentiableAt $ hU.mem_nhds hx
end

theorem _root_.ContinuousOn.continuousAt_open {X Y} [TopologicalSpace X]
    [TopologicalSpace Y] {g : X → Y} {U x} (h : ContinuousOn g U) (hU : IsOpen U)
    (hx : x ∈ U) : ContinuousAt g x :=
  h.continuousAt $ hU.mem_nhds hx

variable {g : E → F}
theorem _root_.ContDiffAt.diffAt (h : SmAt g x) : DfAt g x :=
  h.differentiableAt nofun

theorem _root_.ContDiff.diff (h : Sm g) : Differentiable ℝ g :=
  h.differentiable nofun

abbrev uIcc1 : Set ℝ := Icc (-1) 1
abbrev uIoo1 : Set ℝ := Ioo (-1) 1
abbrev R3 := Fin 3 → ℝ
abbrev Rfn := ℝ → ℝ
abbrev Nseq := ℕ → ℝ
theorem ev2 {g : E → F} (hg : ContDiffAt ℝ 2 g x) : ∀ᶠ y in 𝓝 x, DfAt g y :=
  (hg.eventually nofun).mono fun _ h ↦ h.differentiableAt two_ne_zero
section
variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
abbrev LinR := E →L[ℝ] F
abbrev EquivR := E ≃L[ℝ] F
abbrev IsoR := E ≃ₗᵢ[ℝ] F
end
abbrev GermEq {E F : Type*} [TopologicalSpace E] x (f g : E → F) := f =ᶠ[𝓝 x] g
end
