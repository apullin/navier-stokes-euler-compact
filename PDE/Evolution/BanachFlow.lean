import PDE.Evolution.SmoothTimeField
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Smooth Banach-space flows

Smooth implicit lifts, smooth flows of Banach-space ODEs with parity and volume identities,
smooth coefficient paths and their time restrictions, and bounded moving frames.
-/

open ContinuousLinearMap EulerContinuousTimeIntegral EulerLinearDuhamel EulerMeanCoefficients EulerSmoothLimit EulerVolterraConvolution Set
open scoped BoundedContinuousFunction ContDiff

variable {E U W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
noncomputable section
open ContinuousMap EulerTransverseFrameCoordinates EulerTransverseSourceFrame

-- Merged_SmoothImplicitLift

-- Merged_TransverseSourceCoefficientPath
namespace EulerTransverseSourceCoefficientPath

/-!
# Actual source coefficient paths for the transverse inverse

Evaluation of the uniformly smooth spatial coefficient path gives a genuine
smooth map from position to time paths. Restriction to the fixed orthonormal
reference plane is a linear contraction. The pointwise source derivative
bounds therefore imply exactly the time-path coefficient bounds required by
the constructed transverse inverse.
-/

variable {K V} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual spatial evaluation, performed uniformly along the time path. -/
def pathEvaluation (x : Space) : CLM C(K,BoundedContinuousFunction Space V) (ContinuousMap K V) :=
  (BoundedContinuousFunction.evalCLM ℝ x).compLeftContinuous ℝ K

variable (m0 : Space) (Rperp : LIsomEquiv U (referencePlane m0))

/-- Restrict an actual coefficient operator to the reference plane. -/
def referenceRestriction  :=
  (compL ℝ U Space Space).flip $ referenceEmbedding m0 Rperp

end EulerTransverseSourceCoefficientPath

-- Merged_SmoothFlowParity
/-! Odd prescribed velocity gives an odd actual Picard flow and inverse.
The symmetry is proved by uniqueness of the genuine ODE solution. -/

-- Merged_SmoothBanachFlow
namespace EulerSmoothBanachFlow

open EulerBoundedLipschitzFlow
/-!
# Smooth dependence of the constructed flow on its initial position

The actual Picard flow is a continuous family of paths. Its integral
equation is inverted locally on the path Banach space: the derivative is
the genuine Volterra operator, whose two-sided inverse was constructed
from the linear ODE. This proves smooth label dependence at every order.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
section
variable [CompleteSpace E] (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc 0 T) E E)

theorem _root_.EulerBoundedLipschitzFlow.Data.forward_odd (V : Data E) (ho : ∀ t, Function.Odd $ V.velocity t) t :
    Function.Odd $ V.forward t := fun x ↦ symm (congrFun (V.flow_unique 0 (-x) (-V.flow 0 · x) (fun r ↦ ho r _ ▸ (V.flow_hasDerivAt 0 r x).neg) $ by simp) t)

variable {T} in
def flowData :=
  ofTimeInterval T hT A.field ‖A.derivative.field‖₊ fun t ↦ lipschitzWith_of_nnnorm_fderiv_le ((A.smooth t).differentiable nofun) fun x ↦ A.derivativeField_eq t x ▸ ((A.derivative t).norm_coe_le_norm x).trans $ A.derivative.field.norm_coe_le_norm t

variable {T} in
def pathFamily :=
  (⟨fun p ↦ (flowData hT A).forward p.2 p.1,
    by have := (flowData hT A).forward_joint_continuous
       fun_prop⟩ :
        ContinuousMap (E × Icc 0 T) E).curry

@[simp] theorem pathFamily_apply x t :
    pathFamily hT A x t = (flowData hT A).forward t x := rfl

theorem pathFamily_integral x :
    pathFamily hT A x = (const ℝ $ EvolutionInterval T) x +
      integral T hT (A.superposition $ pathFamily hT A x) := by
  ext t
  simpa using eq_initial_add_integral T hT (A.superposition $ pathFamily hT A x)
    ((flowData hT A).forward · x) (fun t ↦ by convert ((flowData hT A).forward_hasDerivAt t x).hasDerivWithinAt
                                              simp [flowData, ofTimeInterval]
                                              rfl) t

variable {T} in
def jacobianEvolution x :=
  constructedEvolution T hT $ A.derivative.superposition $ pathFamily hT A x

/-- The actual nonlinear flow has smooth dependence on its initial point,
in the uniform path norm on the whole prescribed time interval. -/
theorem pathFamily_contDiff : ContDiff ℝ ∞ (pathFamily hT A) :=
  contDiff_iff_contDiffAt.2 fun x ↦
    let G := id - integral T hT ∘ A.superposition
    have : ContDiff ℝ ∞ G := contDiff_id.sub $ (integral T hT).contDiff.comp A.superposition_contDiff
    have hL : HasFDerivAt G (jacobianEvolution hT A x).volterraEquiv.toContinuousLinearMap _ := (hasFDerivAt_id _).sub $ (integral T hT).hasFDerivAt.comp _ $ A.superposition_hasFDerivAt _
    have heq y : G (pathFamily hT A y) = _ := sub_eq_of_eq_add $ pathFamily_integral ..
    ((heq x ▸ this.contDiffAt.to_localInverse hL nofun).comp x $ by fun_prop).congr_of_eventuallyEq $ ((pathFamily hT A).continuous.continuousAt.tendsto.eventually (this.contDiffAt.hasStrictFDerivAt' hL nofun).eventually_left_inverse).mono fun y hy ↦ (heq y ▸ hy).symm

variable (t : Icc 0 T)
theorem forward_contDiff :
    ContDiff ℝ ∞ ((flowData hT A).forward t ·) :=
  (evalCLM ℝ t).contDiff.comp $ pathFamily_contDiff ..

theorem forward_hasFDerivAt_label x :
    HasFDerivAt ((flowData hT A).forward t ·)
      ((jacobianEvolution hT A x).forward t) x := by
  set U := jacobianEvolution hT A x
  have hd := ((pathFamily_contDiff T hT A).differentiable nofun x).hasFDerivAt
  refine ((evalCLM ℝ t).hasFDerivAt.comp x hd).congr_fderiv ?_
  ext v
  have := U.solution_integral 0 v
  simp [U.solution_eq_operators] at this
  have := U.volterraOperator_injective $ (sub_eq_of_eq_add this).trans congr($(((((hasFDerivAt_id _).sub $ (integral T hT).hasFDerivAt.comp _ $ A.superposition_hasFDerivAt _).comp x hd).congr_of_eventuallyEq $ .of_forall fun x ↦ eq_sub_of_add_eq (pathFamily_integral ..).symm).unique $ ContinuousLinearMap.hasFDerivAt _) v).symm
  simp [show U.backward _ = .id ℝ E by simpa [U, jacobianEvolution, constructedEvolution_initial] using U.backward_forward ⟨0,le_rfl,hT⟩] at this
  simp [← this]

theorem forward_odd (ho : ∀ t, Function.Odd ⇑(A t)) t :
    Function.Odd $ (flowData hT A).forward t :=
  (flowData hT A).forward_odd (ho $ projIcc 0 T hT ·) t

end

-- Merged_SmoothFlowVolume
/-! The actual flow of a trace-free smooth bounded velocity preserves its
Jacobian determinant and Haar volume, in every finite dimension. -/

open LinearMap MeasureTheory

variable [FiniteDimensional ℝ E] (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc 0 T) E E) (hdiv : ∀ t x, trace ℝ E (fderiv ℝ ⇑(A t) x).toLinearMap = 0)

include hdiv
theorem forward_det_one (t : Icc 0 T) x :
    (fderiv ℝ ((flowData hT A).forward t ·) x).det = 1 :=
  (forward_hasFDerivAt_label T hT A t x).fderiv ▸ by simpa [extendPath, jacobianEvolution, constructedEvolution_initial, det] using deriv_zero_const T (g := fun r ↦ (extendPath hT (jacobianEvolution hT A x).forward r).det) (fun s hs ↦ by simpa [SmoothTimeField.superposition, SmoothTimeField.derivative, A.derivativeField_eq, hdiv] using EulerLinearEvolutionDeterminant.operatorJacobi _ (fun _ ↦ _) s $ ((jacobianEvolution hT A x).derivative ⟨s, hs⟩).congr_deriv $ congrArg _ (IccExtend_of_mem hT _ hs).symm) t

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem forward_measurePreserving (t : Icc 0 T) :
    MeasurePreserving ((flowData hT A).forward t) μ μ :=
  EulerDeformationVolume.measurePreserving_of_det_one μ _ (fun x ↦ (forward_hasFDerivAt_label T hT A t x).differentiableAt.hasFDerivAt)
    ((flowData hT A).flowHomeomorph 0 t).bijective $ forward_det_one T hT A hdiv t

end EulerSmoothBanachFlow

-- Merged_SmoothCoefficientPathMap
namespace EulerMeanCoefficients.SmoothCoefficientPath

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V] (L : CLM V W) (A : SmoothCoefficientPath K V)
abbrev map : SmoothCoefficientPath K W := SmoothTimeField.map L A

@[simp] theorem map_apply t x :
    map L A t x = L (A t x) := rfl

theorem map_derivative_bound (hL : norm L ≤ 1) {A : SmoothCoefficientPath K V}
    {n C}
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n ⇑(A t) x‖ ≤ C) t x :
    ‖iteratedFDeriv ℝ n ⇑(map L A t) x‖ ≤ C :=
  le_trans (norm_iteratedFDeriv_comp_left L (A.smooth t).contDiffAt natCastLeInftyPS)
    $ by grw [hL]
         simp_all

end EulerMeanCoefficients.SmoothCoefficientPath

-- Merged_SmoothCoefficientTimeRestriction
namespace EulerTimeIntervalRestriction

variable {V} [NormedAddCommGroup V] [NormedSpace ℝ V] {S τ : ℝ}
def initialInclusion (htS : τ ≤ S) : C(Icc 0 τ,Icc 0 S) :=
  ⟨fun t ↦ ⟨t,t.property.1,t.property.2.trans htS⟩,
    by fun_prop⟩

def tailInclusion (S) (hTau : 0 ≤ τ) : C(Icc 0 $ S-τ,Icc 0 S) :=
  ⟨fun t ↦ ⟨τ+t,add_nonneg hTau t.property.1,by grind⟩,
    by fun_prop⟩

def initialPath (htS : τ ≤ S) :=
  compCLM ℝ V $ initialInclusion htS

variable (hS : 0 ≤ S) (hTau : 0 ≤ τ) (htS : τ ≤ S) (A A1 : ContinuousMap (Icc 0 S) V) (hd : ∀ t ∈ Icc 0 S, HasDerivWithinAt (extendPath hS A) (extendPath hS A1 t) (Icc 0 S) t) (t : ℝ)
theorem initial_extend (ht : t ∈ EvolutionInterval τ) :
    extendPath hTau (initialPath htS A) t = extendPath hS A t := by
  simp [extendPath, projIcc_of_mem hTau ht, projIcc_of_mem hS $ Icc_subset_Icc_right htS ht]
  rfl

include hd
/-- A true within-time derivative restricts to the closed history interval. -/
theorem initialPath_hasDerivWithinAt (ht : t ∈ Icc 0 τ) :
    HasDerivWithinAt (extendPath hTau $ initialPath htS A)
      (extendPath hTau (initialPath htS A1) t) (Icc 0 τ) t :=
  initial_extend hS hTau htS A1 t ht ▸ ((hd t $ by grind).mono $ Icc_subset_Icc_right htS).congr_of_mem
    (initial_extend hS hTau htS A) ht

end EulerTimeIntervalRestriction

-- Merged_TransverseBoundedFrame
namespace EulerTransverseBoundedFrame
section

open EulerTransverseSourceCoefficientPath

variable (m0 : Space) (R : LIsomEquiv U (referencePlane m0)) {K : Type*} [TopologicalSpace K] [CompactSpace K] (F : SmoothCoefficientPath K $ CLEnd Space)
def coefficient  :=
  SmoothCoefficientPath.map (referenceRestriction m0 R) F

@[simp] theorem coefficient_apply
    t x v : coefficient m0 R F t x v = F t x ↑(R v) := rfl

theorem coefficient_derivative_bound
    n C
    (hF : ∀ t x, ‖iteratedFDeriv ℝ n ⇑(F t) x‖ ≤ C)
    t x :
    ‖iteratedFDeriv ℝ n ⇑(coefficient m0 R F t) x‖ ≤ C :=
  SmoothCoefficientPath.map_derivative_bound _ (opNorm_le_bound _ zero_le_one fun A ↦ (opNorm_comp_le A _).trans $ by simpa using mul_le_mul_of_nonneg_left (opNorm_le_bound _ zero_le_one fun v ↦ by rw [one_mul]
                                                                                                                                                                                                      exact le_of_eq $ norm_map R v) (norm_nonneg A)) hF t x

end

-- Merged_TransverseBoundedGeometry

/-!
# Source geometry for the bounded frame and normal

The literal fields Q=F R⊥ and m=F⁻ᵀm₀ satisfy the tangency, range, strain,
and quantitative normal lower bounds used by the actual transverse solver.
Only the original deformation and its genuine pointwise inverse are inputs.
-/

variable (m0 : Space)

/-- The fixed linear operation sending F⁻¹ to F⁻ᵀm₀. -/
def normalMap  :=
  (apply ℝ Space m0).comp
    (adjoint.toContinuousLinearEquiv.toContinuousLinearMap :
      CLEnd $ CLEnd Space)

theorem normalMap_norm (hm0 : norm m0 = 1) : ‖normalMap m0‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun A ↦ by simpa [normalMap, hm0] using A.adjoint.le_opNorm m0

variable {K} [TopologicalSpace K] [CompactSpace K] (FInv : SmoothCoefficientPath K $ CLEnd Space)
/-- The normal has the genuine spatial jets inherited from the inverse deformation. -/
def normalCoefficient :
    SmoothCoefficientPath K Space := SmoothCoefficientPath.map (normalMap m0) FInv

@[simp] theorem normalCoefficient_apply t x : normalCoefficient m0 FInv t x = (FInv t x).adjoint m0 := rfl

theorem normalCoefficient_derivative_bound (hm0 : norm m0 = 1) n C
    (hF : ∀ t x, ‖iteratedFDeriv ℝ n ⇑(FInv t) x‖ ≤ C)
    t x :
    ‖iteratedFDeriv ℝ n ⇑(normalCoefficient m0 FInv t) x‖ ≤ C :=
  SmoothCoefficientPath.map_derivative_bound _ (normalMap_norm m0 hm0) hF t x

end EulerTransverseBoundedFrame
end

set_option maxSynthPendingDepth 5
noncomputable section
open scoped NNReal RealInnerProductSpace Topology
open EuclideanSpace Filter InnerProductSpace MeasureTheory Real WithLp
