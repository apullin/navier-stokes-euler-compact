import Euler.PacketMajorants
import PDE.Evolution.TimeH1
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Combinatorics.Matroid.Basic

/-!
# Vorticity transport

The curl of the Euler right-hand side, used for the vorticity transport of the solution fields.
-/

noncomputable section
open scoped ContDiff
open EulerGevrey MeasureTheory Set

section
open scoped RealInnerProductSpace Topology
open ENNReal EulerLpConvergence EulerMeanCutoffCurl EulerMeanSolenoidal EulerNoncompactTransport EulerSmoothLimit EulerVectorCalculus Filter Fin Finset InnerProductSpace Laplacian LinearIsometry Metric EuclideanSpace

open ContDiff EulerMeanGradientTest EulerMeanHarmonic

open EulerMeanVectorIdentities EulerMeanCurlTensor EulerMeanBoundary

variable (f : Test)
namespace EulerMeanSourceInverse
def effectiveNegativeBound Be Bc r :=
  Be + boundaryLocalizationC2 * Bc * r^3

end EulerMeanSourceInverse

namespace EulerComparatorCurlTransport
theorem fderiv_apply_coordinate_sum (f : Space → Space) (hf : ContDiff ℝ ∞ f) x v i :
    (fderiv ℝ f x v) i = ∑ j, v j * partialDerivative (f · i) j x := by
  nth_rw 1 [← (basisFun (Fin 3) ℝ).sum_repr v]
  simp [partialDerivative, fderiv_coordinate f x $ hf.differentiable nofun x]

/-- Taking curl removes pressure and gives the Euler vorticity right-hand side. -/
theorem vectorCurl_euler_rhs {u : Space → Space} {p : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) x
    (hdiv : divergence u x = 0) :
    vectorCurl (fun y ↦ -fderiv ℝ u y (u y) - gradient p y) x =
      fderiv ℝ u x (vectorCurl u x) - fderiv ℝ (vectorCurl u) x (u x) := by
  convert congrFun (vectorCurl_lin (-1) (-1) (((hu.fderiv_right le_rfl).clm_apply hu).differentiable nofun) $ (contDiff_gradient hp).differentiable nofun) x using 2
  ext
  simp [sub_eq_add_neg]
  have hc := contDiff_euclidean.1 hu
  have hq i := contDiff_partialDerivative _ $ hc i
  have hconvpart i k :
      partialDerivative (fun y ↦ (fderiv ℝ u y $ u y) i) k x =
        ∑ j, (u x j * partialDerivative (partialDerivative (u · i) k) j x +
          partialDerivative (u · i) j x * partialDerivative (u · j) k x) := by
    rw [funext (fderiv_apply_coordinate_sum u hu · _ i), partialDerivative_sum fun j ↦ (hc j).mul $ hq i j]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [partialDerivative, fderiv_fun_mul ((hc j).differentiable nofun x) $ (hq i j).differentiable nofun x, partialDerivative_comm _ $ contDiff_infty.1 (hc i) 2]
    rfl
  ext i
  linear_combination (norm := skip) vectorCurl u x i * hdiv
  simp [fderiv_apply_coordinate_sum _ $ vectorCurl_smooth u hu, fderiv_apply_coordinate_sum _ hu, divergence_coordinate_sum u hu]
  fin_cases i
  all_goals simp [vectorCurl, gradient_coordinate, hconvpart, partialDerivative_sub (hq _ _) $ hq _ _, sum_univ_three, partialDerivative_comm p $ contDiff_infty.1 hp 2]
  all_goals ring

end EulerComparatorCurlTransport

end
