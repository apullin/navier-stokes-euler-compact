import PDE.Sobolev.IsometricAction
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Combinatorics.Matroid.Basic

/-!
# H¹-in-time reconstruction and endpoint problems

Coercive endpoint bounds, parameter regularity of endpoint problems, H¹-in-time reconstruction
from weak derivatives, gluing on time intervals, and terminal-layer ramps.
-/

noncomputable section
open scoped ContDiff
open EulerGevrey MeasureTheory Set

variable {E F U : Type*} [NormedAddCommGroup E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

-- Merged_CoerciveEndpointBounds
open ContinuousLinearMap EulerInitialTimePrimitive EulerTerminalTimePrimitive EulerTimeWeakDerivative EulerVolterraConvolution Real EulerTimeLp EulerTimeH1FrameTransport EulerTransverseFixedSpaceInverse EulerTimeLpCoefficientMap EulerTransverseVariationalInverse EulerTimeLpCoefficientGevrey EulerTransverseGramInverse EulerTimeH1PointwiseBounds
namespace EulerCoerciveEndpointBounds

variable {G W : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem comp_bound {A : CLM F G} {B : CLM W F} {a b}
    (ha : norm A ≤ a) (hb : norm B ≤ b) : ‖comp A B‖ ≤ a*b := by
  nlinarith [opNorm_comp_le A B, norm_nonneg A, norm_nonneg B]

theorem comp_sub_bound {A A' : CLM F G} {B B' : CLM W F} {a b da db}
    (ha : norm A' ≤ a) (hb : norm B ≤ b) (hda : ‖A-A'‖ ≤ da) (hdb : ‖B-B'‖ ≤ db) :
    ‖A.comp B-comp A' B'‖ ≤ da*b+a*db := by
  simpa using norm_add_le_of_le (comp_bound hda hb) $ comp_bound ha hdb

end EulerCoerciveEndpointBounds
open EulerCoerciveEndpointBounds

-- Merged_TransverseParameterRegularity
section
variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [CompleteSpace U]
  [InnerProductSpace ℝ E]
  (T) (hT : 0 ≤ T) (Q Q1 : P → IccPath T (CLM U E)) (A A1 : IccPath T (CLM U E))
namespace EulerTransverseParameterRegularity

/-!
# Actual all-order parameter regularity of the transverse inverse

The fixed Hilbert-space operator is assembled from the prescribed coefficient
paths and their true Bochner multipliers. Its coercive inverse is the previously
constructed transverse solution. Smoothness of every finite order follows from
coefficient smoothness; no regularity of a pre-existing inverse is assumed.
-/

variable {n : ℕ∞ω}

/-- Adjoint regularity with both operator spaces fixed before composition. -/
theorem contDiff_adjoint {A : P → CLM U E} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n fun x ↦ (A x).adjoint :=
  (@realAdjoint U E _ _ _ _ _ _).contDiff.comp hA

omit [CompleteSpace U] [CompleteSpace E] in
/-- Parameter regularity of the actual H¹ physical derivative map. -/
theorem contDiff_fixedFrameDerivative (hQ : ContDiff ℝ n Q) (hQ1 : ContDiff ℝ n Q1) :
    ContDiff ℝ n fun x ↦ fixedFrameDerivative hT (Q x) $ Q1 x :=
  (contDiff_productDerivative T hT Q Q1 hQ hQ1).clm_comp contDiff_const

end EulerTransverseParameterRegularity

-- Merged_TransverseCoefficientGevrey
/-!
# Factorial coefficient estimates for the actual transverse form

The coefficient constants below are polynomial in the frame bounds and the
interval length. They control genuine Fréchet derivatives of the concrete
fixed-space operator and forcing, without a packaged jet or recurrence input.
-/

namespace EulerTransverseCoefficientGevrey

/-- The polynomial coefficient cost of taking a physical derivative. -/
def derivativeCost (C0 C1 : ℝ) := T*C1+C0

/-- The polynomial coefficient cost of the transported variational form. -/
def formCost (C0 C1 CH : ℝ) :=
  9 * derivativeCost T C0 C1^2 * (1 + T^2*CH)

end EulerTransverseCoefficientGevrey

namespace EulerTransverseGevreyInverse

/-- Uniform polynomial bound for the inverse frame transport. -/
def transportCeiling (C0 C1 c : ℝ) :=
  1 + ((2*c⁻¹^2*C0^2*C1 + c⁻¹*C1)*T + c⁻¹*C0)

/-- Uniform polynomial bound for the inverse of the transported form. -/
def inverseCost (C0 C1 c : ℝ) := 2 * transportCeiling T C0 C1 c^2

end EulerTransverseGevreyInverse

-- Merged_TransverseEndpointParameter
namespace EulerTransverseEndpointParameter

/-!
Actual parameter regularity of the nonzero-terminal transverse inverse.
The initial-zero energy and fixed-coordinate correction depend smoothly on
the coefficient paths.  An explicit affine coordinate trial implements the
same terminal coordinate at neighboring labels.
-/

variable {T} in
/-- The exact derivative of `(t/T) Q(t) ξT`. -/
def affineTrial :=
  (initialProductDerivative hT A A1).comp
    $ (constantFieldOperator hT).comp $ T⁻¹ • ContinuousLinearMap.id ℝ U

end EulerTransverseEndpointParameter

-- Merged_TransverseEndpointBounds

namespace EulerTransverseEndpointBounds

open EulerTransverseEndpointParameter

section
omit [CompleteSpace U] [CompleteSpace E]
theorem initialPrimitive_norm_le_time : ‖initialPrimitiveTimeLp (E := E) hT‖ ≤ T :=
  opNorm_le_bound _ hT fun u ↦ by nlinarith [initialPrimitiveTimeLp_norm_sq_le T hT u, mul_nonneg hT $ norm_nonneg u]

theorem multiplier_sub_norm_le B :
    ‖timeMultiplier hT A - timeMultiplier hT B‖ ≤ ‖A-B‖ :=
  map_sub (timeMultiplierMap T hT) A B ▸ timeMultiplier_norm ..

theorem product_norm_le (J : CLM (TimeLp T U) _) (hJ : norm J ≤ T) (A A1 : IccPath T (CLM U E)) :
    ‖(timeMultiplier hT A1).comp J + timeMultiplier hT A‖ ≤ T * norm A1 + norm A :=
  mul_comm T _ ▸ norm_add_le_of_le (comp_bound (timeMultiplier_norm ..) hJ) $ timeMultiplier_norm ..

theorem fixedFrameDerivative_norm_le :
    ‖fixedFrameDerivative hT A A1‖ ≤ T * norm A1 + norm A :=
  by grw [fixedFrameDerivative, opNorm_comp_le, Submodule.norm_subtypeL_le, mul_one]
     apply product_norm_le
     apply primitive_norm_le_time

def affineCost := (1+T) * |T⁻¹|

theorem affineTrial_norm_le :
    ‖affineTrial hT A A1‖ ≤ affineCost T * (T * norm A1 + norm A) :=
  by
  apply le_of_le_of_eq (comp_bound (product_norm_le ..) $ comp_bound (opNorm_le_bound _ ?_ fun u ↦ by
    have : ‖constantFieldOperator hT u‖ ^ 2 = _ := pathLp_norm_sq ..
    simp [extendPath] at this
    nlinarith [norm_nonneg u, mul_nonneg hT $ norm_nonneg u]) $ opNorm_le_bound _ (abs_nonneg _) (by simp [norm_smul])) $ mul_comm ..
  apply initialPrimitive_norm_le_time
  linarith

end
variable {J : CLEnd (TimeLp T E)} (hJ : norm J ≤ T) (H)
include hJ
theorem dirichlet_norm_le :
    ‖dirichletOperator J (timeMultiplier hT H)‖ ≤ 1 + T ^ 2 * norm H :=
  norm_sub_le_of_le norm_id_le $ by grw [opNorm_comp_le, adjoint.norm_map, opNorm_comp_le, timeMultiplier_norm, hJ, hJ]
                                    linarith

theorem dirichlet_sub_norm_le H' :
    ‖dirichletOperator J (timeMultiplier hT H) -
      dirichletOperator J (timeMultiplier hT H')‖ ≤ T ^ 2 * ‖H-H'‖ := by
  unfold dirichletOperator
  grw [norm_sub_rev, sub_sub_sub_cancel_left, ← comp_sub, ← sub_comp, opNorm_comp_le, adjoint.norm_map, opNorm_comp_le, multiplier_sub_norm_le, hJ, hJ]
  linarith

end EulerTransverseEndpointBounds

/-!
The actual left inverse of initial-zero moving-frame differentiation.  This
gives polynomial coordinate estimates for nonzero-terminal paths, including
differences between frames, without estimating a forward evolution.
-/

namespace EulerTransverseInitialInverse

open EulerTransverseGramPath EulerTransverseInitialCoordinates EulerTransverseStrongEstimates EulerTransverseEndpointBounds

variable (Q Q1 : IccPath T (CLM U E))
  (c) (hc : 0 < c) (hQ : ∀ t v, c * norm v ^ 2 ≤ ‖Q t v‖ ^ 2)
  (hd : IccPath.HasDerivative hT Q Q1)

variable (u)

include hd hc hQ
/-- Differentiating the true initial primitive proves the left-inverse identity. -/
theorem initialCoordinateOperator_product :
    initialProductDerivative hT (frameLeftInversePath Q c hc hQ)
      (frameLeftInverseDerivativePath T Q Q1 c hc hQ)
      (initialProductDerivative hT Q Q1 u) = u := by
  ext1
  filter_upwards [ae_Ioo T,
    (initialCoordinates_h1 (hd := hd) ..).2.2,
    initialRealPrimitive_hasDerivAt_ae T u] with t ht hcoord hu
  apply hcoord.unique
  apply hu.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds_iff.2 ht] with s hs
  have := initialPrimitive_initialProductDerivative T hT Q Q1 hd u ⟨s, hs⟩
  simp_all [initialCoordinates, extendPath, projIcc_of_mem]
  apply frameLeftInverse_apply
  simp_all

theorem norm_le_initialProductDerivative :
    ‖u‖ ≤ transportCost Q Q1 c * ‖initialProductDerivative hT Q Q1 u‖ := by
  nth_rw 1 [← initialCoordinateOperator_product T hT Q Q1 c hc hQ hd u]
  apply le_of_opNorm_le
  apply le_trans
  apply product_norm_le
  apply initialPrimitive_norm_le_time
  grw [frameLeftInverseDerivativePath_norm, frameLeftInversePath_norm]
  unfold transportCost
  linarith

end EulerTransverseInitialInverse
end

-- Merged_TimeH1Reconstruction

section
variable [NormedSpace ℝ E] (T : ℝ) (hT : 0 ≤ T)
namespace EulerTimeContinuousPrimitive
open EulerContinuousTimeIntegral

theorem initialPrimitive_pathLp (f : IccPath T E) :
    initialPrimitive hT (pathLp hT f) = integral T hT f := by
  ext t
  rw [initialPrimitive_apply,initialRealPrimitive_eq_integral]
  exact intervalIntegral.integral_congr_ae_restrict $ ae_restrict_of_ae_restrict_of_subset
    (by grind)
    ((zeroExtension_ae T _).trans $ pathLp_ae ..)

theorem primitive_eq_path (p q : IccPath T E) (hd : IccPath.HasDerivative hT p q) (hzero : p ⟨0,le_rfl,hT⟩ = 0) :
    initialPrimitive hT (pathLp hT q) = p := by
  ext t
  simpa [initialPrimitive_pathLp, extendPath, hzero] using symm (eq_initial_add_integral T hT q _ hd t)

end EulerTimeContinuousPrimitive
open Lp in
theorem EulerTimeH1PointwiseBounds.eq_primitiveTimeLp_add_terminal {T} hT
    {p q : TimeLp T E} {v}
    (hv : AbsolutelyContinuousOnInterval v 0 T)
    (hp : p =ᵐ[timeMeasure T] v)
    (hd : ∀ᵐ t ∂timeMeasure T, HasDerivAt v (q t) t) :
    p = primitiveTimeLp hT q + constantField hT (v T) :=
  ext $ (hp.trans $ ae_restrict_of_forall_mem measurableSet_Icc $ eq_primitive_add_terminal hT hv hd).trans $ ((coeFn_add ..).trans $ (primitiveTimeLp_ae ..).add $ constantField_ae ..).symm

omit [CompleteSpace E] in
theorem EulerTimeH1ContinuousDerivative.h1_of_hasDerivWithinAt v
    (q : IccPath T E) (hd : ∀ t, HasDerivWithinAt v (q t) (EvolutionInterval T) t) :
    AbsolutelyContinuousOnInterval v 0 T ∧
      ∀ᵐ t ∂timeMeasure T, HasDerivAt v (extendPath hT q t) t := by
  have := (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (C := ‖q‖₊)
    (fun t ht ↦ by simpa [extendPath, projIcc_of_mem hT ht] using hd ⟨t,ht⟩)
    fun t _ ↦ extendPath_norm_le T hT q t
  constructor
  apply LipschitzOnWith.absolutelyContinuousOnInterval
  aesop
  filter_upwards [ae_Ioo T] with t ht
  simpa [extendPath, projIcc_of_mem, Ioo_subset_Icc_self ht] using
    (hd ⟨t, Ioo_subset_Icc_self ht⟩).hasDerivAt $ Icc_mem_nhds_iff.2 ht
end
namespace EulerTimeLpBoundedMap
variable [NormedSpace ℝ E] [CompleteSpace F] (T) (hT : 0 ≤ T) (A : CLM E F) (u : TimeLp T E)
def timeLift  :=
  A.compLpL 2 $ timeMeasure T

omit [CompleteSpace E] [CompleteSpace F] in
theorem timeLift_ae :
    timeLift T A u =ᵐ[timeMeasure T] fun t ↦ A $ u t := A.coeFn_compLpL u

def timeLiftIsometry (A : LIsom E F) : LIsom (TimeLp T E) (TimeLp T F) where
  toLinearMap := (timeLift T A.toContinuousLinearMap).toLinearMap
  norm_map' _ := congrArg ENNReal.toReal $ eLpNorm_congr_norm_ae $
      (timeLift_ae ..).mono fun _ ht ↦
        ht ▸ A.norm_map _

/-- Bounded spatial maps commute with the genuine Bochner terminal primitive. -/
theorem realPrimitive_timeLift t :
    realPrimitive T (timeLift T A u) t = A (realPrimitive T u t) :=
  (intervalIntegral.integral_congr_ae $ ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).1 $ timeLift_ae ..).mono
    fun _ ht _ ↦ ht.trans (map_indicator ..).symm).trans $ intervalIntegral_comp_comm A (zeroExtension_integrable T u).intervalIntegrable

theorem initialTrace_timeLift :
    initialTrace hT (timeLift T A u) = A (initialTrace hT u) :=
  realPrimitive_timeLift ..

/-- Commutation also holds as an equality of actual Bochner L² fields. -/
theorem primitiveTimeLp_timeLift :
    primitiveTimeLp hT (timeLift T A u) = timeLift T A (primitiveTimeLp hT u) :=
  (congrArg (pathLp hT) $ ContinuousMap.ext fun _ ↦ realPrimitive_timeLift ..).trans (pathLp_map ..).symm
theorem timeLift_adjoint {H K}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] T (A : CLM H K) :
    adjoint (timeLift T A) = timeLift T A.adjoint := by
  rw [eq_comm, eq_adjoint_iff]
  intro u v
  apply integral_congr_ae
  filter_upwards [timeLift_ae T A v, timeLift_ae T A.adjoint u]
  simp +contextual [adjoint_inner_left]

end EulerTimeLpBoundedMap

namespace EulerTimeH1Reconstruction

variable [InnerProductSpace ℝ E] (T : ℝ)

variable (hT : 0 ≤ T)
def mean : CLM (TimeLp T E) E :=
  (-T)⁻¹ • initialTrace hT

variable {T} in
def valuePart : TimeLp T E →L[ℝ] IccPath T E :=
  (const ℝ $ EvolutionInterval T).comp $ mean T hT

def derivativePart : TimeLp T E →L[ℝ] IccPath T E :=
  terminalPrimitive hT - (valuePart hT).comp (primitiveTimeLp hT)

variable {T} in
def reconstruction :
    CLM (TimeLp T E × TimeLp T E) (IccPath T E) :=
  (valuePart hT).coprod (derivativePart T hT)

variable (hT : 0 < T)
attribute [local simp] valuePart mean reconstruction derivativePart norm_smul mul_assoc initialTrace_constantField
theorem reconstruction_eq_path (p q : TimeLp T E) η
    (hy : AbsolutelyContinuousOnInterval η 0 T)
    (hp : p =ᵐ[timeMeasure T] η)
    (hq : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (q t) t)
    t :
    reconstruction hT.le (p,q) t = η t := by
  simp [eq_primitiveTimeLp_add_terminal hT.le hy hp hq, ne_of_gt hT, eq_primitive_add_terminal hT.le hy hq]
  abel

omit [CompleteSpace E]

theorem valuePart_norm_le :
    ‖valuePart (E := E) hT.le‖ ≤ T⁻¹ * sqrt T :=
  opNorm_le_bound _ (by positivity) fun p ↦ le_trans (BoundedContinuousFunction.norm_const_le _) $ by
    simp [abs_of_pos hT]
    gcongr
    apply le_of_opNorm_le
    apply initialTrace_norm_le

theorem derivativePart_norm_le :
    ‖@derivativePart E _ _ T hT.le‖ ≤ 2 * sqrt T :=
  le_of_le_of_eq (norm_sub_le_of_le (LinearMap.mkContinuous_norm_le _ (sqrt_nonneg _) _) $ comp_bound (valuePart_norm_le T hT) $ primitive_norm_le_time ..) $ by grind

/-- Smooth parameter dependence passes through the fixed H¹ reconstruction. -/
theorem reconstruction_contDiff {P} [NormedAddCommGroup P] [NormedSpace ℝ P] T hT
    {p q : P → TimeLp T E} {n} (hp : ContDiff ℝ n p) (hq : ContDiff ℝ n q) :
    ContDiff ℝ n (fun x ↦ reconstruction hT (p x,q x)) :=
  by fun_prop

end EulerTimeH1Reconstruction
open EulerTimeH1Reconstruction EulerTimeLpBoundedMap

namespace EulerTimeH1GeneratorBounds
variable (T : ℝ) (hT : 0 ≤ T) (hTpos : 0 < T) (B)
section
variable {T}
def generatorTrace :
    TimeLp T U →L[ℝ] IccPath T U :=
  valuePart hT + (derivativePart T hT).comp (timeMultiplier hT B)

end
def traceCost b := (1+T) * (T⁻¹ + 2*b)

include hT in
theorem sqrt_le_one_add : sqrt T ≤ 1+T := by
  nlinarith [sq_sqrt hT]

include hTpos in
theorem generatorTrace_norm_le b (hB : norm B ≤ b) :
    ‖@generatorTrace U _ _ _ hT B‖ ≤ traceCost T b :=
  le_trans (norm_add_le_of_le (valuePart_norm_le T hTpos) $ comp_bound (derivativePart_norm_le T hTpos) $ timeMultiplier_norm ..) $ by
    unfold traceCost
    grw [sqrt_le_one_add T hT, hB]
    linarith

end EulerTimeH1GeneratorBounds
theorem EulerTimeH1Reconstruction.reconstruction_timeLift {E F} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] T (hT : 0 ≤ T) (A : CLM E F) p q :
    reconstruction hT (timeLift T A p, timeLift T A q) =
      A.compLeftContinuous ℝ (EvolutionInterval T) (reconstruction hT (p,q)) := by
  ext t
  simp [reconstruction, valuePart, derivativePart, mean, initialTrace_timeLift, primitiveTimeLp_timeLift, realPrimitive_timeLift, AddMonoidHom.compLeftContinuous]

namespace EulerFixedEvolutionSobolev

/-- H¹ reconstruction cost for unit L² bounds on a path and its derivative. -/
def traceCost T := T⁻¹*sqrt T+2*sqrt T

theorem traceCost_nonneg T (hT : 0 ≤ T) : 0 ≤ traceCost T := by unfold traceCost
                                                                positivity

end EulerFixedEvolutionSobolev

-- Merged_TimeIntervalGlue
namespace EulerTimeIntervalGlue

/-! Genuine first-order evolution paths glue through a matching interior trace. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (τ : ℝ) (f g : ℝ → E)
def glue t := if t ≤ τ then f t else g t

/-- Matching the value and derivative gives the genuine derivative even at the joining time. -/
theorem glue_hasDerivWithinAt S τ (ht0 : 0 ≤ τ) (htS : τ ≤ S)
    (f g f' g' : ℝ → E) (hmatch : f τ=g τ) (hmatch' : f' τ=g' τ)
    (hf : ∀ t ∈ EvolutionInterval τ, HasDerivWithinAt f (f' t) (EvolutionInterval τ) t)
    (hg : ∀ t ∈ Icc τ S, HasDerivWithinAt g (g' t) (Icc τ S) t)
    t (ht : t ∈ EvolutionInterval S) :
    HasDerivWithinAt (glue τ f g) (glue τ f' g' t) (EvolutionInterval S) t := by
  unfold glue EvolutionInterval
  rw [← Icc_union_Icc_eq_Icc ht0 htS]
  apply HasDerivWithinAt.union
  all_goals exact (em _).elim (fun hs ↦ .congr_deriv (.congr_of_mem (by solve_by_elim) (by grind) hs) $ by grind) fun h ↦ HasFDerivWithinAt.of_notMem_closure $ by simp_all

end EulerTimeIntervalGlue

-- Merged_TerminalLayerRamp
namespace EulerTerminalLayerRamp

variable (T L t)
def ramp :=
  (exp (L * (t - T)) - exp (-L * T)) / (1 - exp (-L * T))

def rampDerivative :=
  L * exp (L * (t - T)) / (1 - exp (-L * T))

end EulerTerminalLayerRamp

-- Merged_TerminalProjectionTrial
namespace EulerTerminalProjectionTrial

/-!
An explicit terminal-layer H¹ trial obtained by multiplying a differentiable
projection path by the smooth exponential ramp.  Both energy estimates concern
the actual Bochner L² derivative and primitive.
-/

open EulerTerminalLayerRamp

variable {U : Type*}
  [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (T) (hT : 0 ≤ T) (L)
  (P P1 : IccPath T (CLM U E))

/-- Evaluation of an actual continuous operator path as a bounded map into paths. -/
def operatorEvaluation (A : IccPath T (CLM U E))
:=
  EulerContinuousPathCalculus.curryOperators A

section
variable {T}
def trialFrameDerivative : IccPath T (CLM U E) :=
  ⟨fun t ↦ rampDerivative T L t • P t + ramp T L t • P1 t,
    by unfold ramp rampDerivative
       fun_prop⟩

end
def trialDerivative :=
  (pathLpOperator hT).comp $ operatorEvaluation T $ trialFrameDerivative L P P1

end EulerTerminalProjectionTrial
