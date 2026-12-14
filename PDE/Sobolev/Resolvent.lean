import PDE.Sobolev.SolenoidalLp
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Closed-interval derivatives and resolvent calculus

Derivative extension to closed intervals, closed translation graphs, and the resolvent calculus
of bounded operators used by the parabolic smoothing arguments.
-/

noncomputable section
open scoped ContDiff RealInnerProductSpace
open Finset

open EulerLiftedGradientSpace EulerPressureSpatialRegularity MeasureTheory Set Real EulerCylinderMollifier Fin ProbabilityTheory Submodule Subtype Function
open scoped Topology ENNReal NNReal
open Classical (choice)
set_option maxHeartbeats 500000

-- Merged_ClosedIntervalDerivativeExtension

/-!
An explicit extension converts one-sided derivatives on a nondegenerate
closed time interval into ordinary derivatives there.  It uses affine tails
whose slopes are the actual endpoint derivatives.
-/

-- Merged_ClosedTranslationGraph

/-! Closed graphs of the genuine strong cylinder translation derivatives. -/

/-- Strong differentiation of a translation orbit at zero determines its derivative everywhere. -/
theorem translation_hasDerivAt_all {a f g}
    (h : HasDerivAt (fun s ↦ translation (translationPath a s) f) g 0) t :
    HasDerivAt (fun s ↦ translation (translationPath a s) f)
      (translation (translationPath a t) g) t := by
  simpa using ((((translation _).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h).scomp_of_eq t
    ((hasDerivAt_id t).sub_const t) $ by simp).congr_of_eventuallyEq $ .of_forall $ by simp [translation_add, translationPath, coveringMap, sub_smul, sub_mul])

-- Merged_ResolventCalculus

namespace EulerLpConvergence

variable {X U V} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup U] [NormedAddCommGroup V] {u : Lp U 2 μ}

theorem memLp_and_bound_of_ae_le_mul {f : X → U} {g : X → V} {c b}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ) (hc : 0 ≤ c)
    (hb : (eLpNorm g 2 μ).toReal ≤ b)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    MemLp f 2 μ ∧ (eLpNorm f 2 μ).toReal ≤ c * b :=
  ⟨hg.of_le_mul hf h, le_trans (eLpNorm_toReal_le_mul μ hg hc h) $ by gcongr⟩

theorem norm_sq_eq_integral_of_ae {f} (hu : u =ᵐ[μ] f) :
    norm u^2 = ∫ x, ‖f x‖^2 ∂μ :=
  (norm_sq_eq_integral μ u).trans $ integral_congr_ae $ hu.fun_comp (‖·‖^2)

theorem mul_norm_sq_le_of_ae {v : Lp V 2 μ} {c}
    (h : ∀ᵐ x ∂μ, c * ‖u x‖^2 ≤ ‖v x‖^2) : c * norm u^2 ≤ norm v^2 := by
  simp [norm_sq_eq_integral, ← integral_const_mul]
  exact integral_mono_ae (((Lp.memLp u).integrable_norm_pow two_ne_zero).const_mul c)
    ((Lp.memLp v).integrable_norm_pow two_ne_zero) h

theorem inner_le_mul_norm_sq_of_ae [InnerProductSpace ℝ V] {u v : Lp V 2 μ} {c}
    (h : ∀ᵐ x ∂μ, ⟪u x, v x⟫ ≤ c * ‖v x‖^2) : inner ℝ u v ≤ c * norm v^2 := by
  rw [L2.inner_def, norm_sq_eq_integral, ← integral_const_mul]
  exact integral_mono_ae (L2.integrable_inner u v)
    (((Lp.memLp v).integrable_norm_pow two_ne_zero).const_mul c) h

end EulerLpConvergence

theorem EulerCompactPath.norm_compLeftContinuous_le {K E F} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : CLM E F} : ‖L.compLeftContinuous ℝ K‖ ≤ norm L :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun u ↦
    (ContinuousMap.norm_le _ $ by positivity).2 fun t ↦
      L.le_of_opNorm_le_of_le le_rfl $ u.norm_coe_le_norm t
