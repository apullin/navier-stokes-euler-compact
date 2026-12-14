import PDE.Sobolev.CylinderClassical
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith.NNRealPreprocessor -- shake: keep (used by nlinarith)
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Gevrey composition and smooth flows

Measure and cover descent to the cylinder, graph Gevrey bounds, Dirichlet time bounds, Gevrey
composition in Lp, Gram inverses of bounded fields, the algebra of smooth time fields, and
Gevrey estimates for smooth flows.
-/

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 2000000
open ContinuousLinearMap EuclideanSpace EulerBoundedFieldCalculus EulerContinuousPathCalculus EulerContinuousTimeIntegral EulerCylinderSobolevSpace EulerGevrey EulerGraphPullback EulerLiftedGradientSpace EulerLpConvergence EulerLpCylinderPaths EulerLpCylinderRectangular EulerLpCylinderTranslation EulerLpFiniteTensor EulerLpSupportedSubspace EulerMetricTransport EulerOperatorGevreyCalculus EulerSmoothLimit EulerSobolevL2Product EulerTerminalTimePrimitive EulerTimeContinuousPrimitive EulerTimeH1FrameTransport EulerTimeLp EulerTimeLpGramGevrey EulerTransportDerivatives EulerTransverseCoefficientGevrey EulerTransverseFixedSpaceInverse EulerTransverseGevreyInverse EulerTransverseGramInverse EulerTransverseSourceCoefficientPath EulerVolterraConvolution Fact InnerProductSpace MeasureTheory Metric EulerCompactPath
open EulerParameterWordGevrey hiding commutatorBlock coefficientBlock commutatorBlock_bound
open Finset hiding Icc
open EulerMeanCoefficients hiding multiplier
open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace Topology

variable {E F U V W ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]
noncomputable section

open EulerCylinderConstantMap EulerCylinderAnglePrimitive EulerCylinderSmoothOrbit EulerCylinderPotential EulerCylinderSpatialEmbedding EulerMeanOrdinaryLift EulerMeanSmoothRepresentative EulerCylinderAngleAverage EulerCylinderSpatialMean EulerCylinderScalarPrimitive

open EulerTimeLpGramSobolev EulerGramNaturality EulerTimeLpAccelerationForcing EulerContinuousAccelerationGevrey EulerMeanVariationalInverse EulerMeanScalarPressure

section
open Filter
section
open AddSubgroup AddCircle
-- Merged_CylinderMeasureDescent
namespace EulerCylinderMeasureDescent
/-! A volume-preserving map of the real cylinder cover which commutes
with deck translations induces a measure-preserving cylinder map. The
proof compares genuine fundamental domains; it does not integrate a
nonzero periodic function over the whole real cover. -/

local instance (priority := 2000) deckVAdd : VAdd (zmultiples period) LiftTangent where
  vadd c z := (z.1,(c : ℝ)+z.2)

local instance deckAction : AddAction (zmultiples period) LiftTangent where
  zero_vadd _ := Prod.ext rfl (zero_add _)
  add_vadd _ _ _ := Prod.ext rfl (add_assoc ..)

theorem coveringMap_deck (c : zmultiples period) z :
    coveringMap (c +ᵥ z) = coveringMap z :=
  Prod.ext rfl $ QuotientAddGroup.eq_iff_sub_mem.2 $ by simp [HVAdd.hVAdd, VAdd.vadd]

end EulerCylinderMeasureDescent

-- Merged_CylinderCoverDescent
/-! Canonical descent of periodic cover fields and deck-equivariant maps
to the cylinder, with genuine continuity, inverse and volume properties. -/

namespace EulerCylinderCoverDescent

def sectionPoint (q : LiftDomain) :=
  (q.1,(equivIoc period 0 q.2 : ℝ))

theorem coveringMap_sectionPoint q : coveringMap (sectionPoint q)=q :=
  Prod.ext rfl coe_equivIoc

theorem sectionPoint_measurable : Measurable sectionPoint :=
  measurable_fst.prodMk ((measurableEquivIoc period 0).measurable.comp measurable_snd).subtype_coe

variable {V : Type*} (f : LiftTangent → V)
def descend q := f $ sectionPoint q

theorem descend_cover (hf : ∀ a b, coveringMap a=coveringMap b → f a=f b) z :
    descend f (coveringMap z)=f z :=
  hf _ _ $ coveringMap_sectionPoint ..

theorem fiber_constant_of_deck
    (hf : ∀ (c : zmultiples period) z, f (z.1,c+z.2)=f z)
    a b (h : coveringMap a=coveringMap b) : f a=f b :=
  hf ⟨_, QuotientAddGroup.eq_iff_sub_mem.mp $ congrArg Prod.snd h⟩ b ▸ congrArg f (by
    ext1
    exact congrArg (·.1) h
    simp)

variable (f : LiftTangent → W)

def jetSeries (q : LiftDomain) : FormalMultilinearSeries ℝ LiftTangent W :=
  fun n ↦ descend (iteratedFDeriv ℝ n f) q

variable {f} in
theorem jetSeries_aestronglyMeasurable (hf : ContDiff ℝ ∞ f) n :
    AEStronglyMeasurable (jetSeries f · n) liftMeasure :=
  (hf.continuous_iteratedFDeriv natCastLeInftyPS).comp_aestronglyMeasurable
    sectionPoint_measurable.aestronglyMeasurable

theorem jetSeries_cover (hperiod : ∀ (c : zmultiples period) z, f (z.1,c+z.2)=f z) n z :
    jetSeries f (coveringMap z) n=iteratedFDeriv ℝ n f z :=
  descend_cover _ (fiber_constant_of_deck _ fun c z ↦ by
    rw [← zero_add z.1, ← Prod.mk_add_mk, ← iteratedFDeriv_comp_add_left]
    congr with ⟨x, y⟩
    simpa using hperiod c (x, y)) z

end EulerCylinderCoverDescent

-- Merged_CylinderJetLp
open EulerCylinderCoverDescent

def EulerCylinderJetLp.tensor (f : LiftDomain → V) n q :=
  jetSeries (f $ coveringMap ·) q n
end

-- Merged_GevreyFixedShift
namespace EulerGevrey
open Nat
/-!
# Absorbing a fixed factorial shift into a coefficient radius

The factor `(n+1)²` costs only `4^n`. Thus the one-shift estimate for an actual
bounded inverse becomes a shift-zero coefficient estimate at a larger fixed
radius. The enlargement is independent of the derivative order.
-/

/-- One fixed factorial shift is a fixed radius enlargement for coefficients. -/
theorem majorant_one_le_radius_four R (hR : 0 ≤ R) n :
    majorant R 1 n ≤ R*majorant (4*R) 0 n := by
  simpa [majorant, factorial_succ, pow_succ, mul_pow, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left (cast_le.2 $ le_of_le_of_eq (Nat.pow_le_pow_left n.lt_two_pow_self 2) $ pow_right_comm ..) $ mul_nonneg hR $ majorant_nonneg R hR 0 n

end EulerGevrey
-- Merged_CylinderGraphGevrey
/-! Periodic cover Gevrey bounds give actual physical graph bounds.
The L² trace uses one extra angular derivative but no extra factor of
the graph frequency. Only the n physical derivatives cost its n-th power. -/

namespace EulerCylinderGraphGevrey

open EulerCylinderCoverDescent EulerLpParameterIntegral EulerCylinderGraphTrace EulerCylinderPhysicalTensor Real
variable (k : ℝ) (m : Vector3)
def graphFactor  := 1+abs k * norm m

theorem graphFactor_nonneg : 0 ≤ graphFactor k m := by
  unfold graphFactor
  positivity

variable [CompleteSpace W] (f : LiftTangent → W) (hperiod : ∀ (c : AddSubgroup.zmultiples period) z, f (z.1,(c : ℝ)+z.2)=f z) (hf : ContDiff ℝ ∞ f)

/-- Cylinder tensors of every order belong to L² with a common Gevrey envelope. -/
def JetLpBound C R :=
  ∀ n, MemLp (jetSeries f · n) 2 liftMeasure ∧
    (eLpNorm (jetSeries f · n) 2 liftMeasure).toReal ≤ C*R^n*(n.factorial : ℝ)^2

include hperiod hf
theorem graph_Lp_bound k m C R
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hb : JetLpBound f C R) n :
    MemLp (iteratedFDeriv ℝ n $ f ∘ graphMap k m) 2 volume ∧
      (eLpNorm (iteratedFDeriv ℝ n $ f ∘ graphMap k m) 2 volume).toReal ≤
        sqrt (2/period+2*period)*C*(1+R)*(4*R*graphFactor k m)^n*(n.factorial : ℝ)^2 := by
  have hL q : localFieldLift (jetSeries f · n) q = (iteratedFDeriv ℝ n f $ sectionPoint q + ·) := by
    ext
    simp [localFieldLift, ← jetSeries_cover f hperiod, coveringMap, sectionPoint]
  have hs q : ContDiff ℝ ∞ $ localFieldLift (jetSeries f · n) q := hL q ▸ (hf.iteratedFDeriv_right le_rfl).comp (by fun_prop)
  have hb' q : ‖fieldDerivative (0,1) (jetSeries f · n) q‖ ≤ 1 * ‖iteratedFDeriv ℝ (n+1) f $ sectionPoint q‖ := by
    simpa [fieldDerivative, hL, fderiv_comp_add_left, norm_fderiv_iteratedFDeriv] using (fderiv ℝ (iteratedFDeriv ℝ n f) _).le_opNorm (0,1)
  rcases memLp_and_bound_of_ae_le_mul (smoothField_continuous _ $
    fieldDerivative_smooth _ _ hs).aestronglyMeasurable (hb _).1 zero_le_one le_rfl $ .of_forall hb' with ⟨hDLp,hD⟩
  rcases hb n with h
  rcases graph_memLp_and_energy_bound _ hs h.1 hDLp (graphMap k m · |>.2) $ by fun_prop with ⟨hg,he⟩
  simp [integral_norm_sq_eq, *] at he
  have := period_pos.out
  have := graphFactor_nonneg k m
  refine .imp_right (·.trans ?_) $ memLp_and_bound_of_ae_le_mul
    ((hf.comp_continuousLinearMap.continuous_iteratedFDeriv natCastLeInftyPS).aestronglyMeasurable)
    hg ?_ (c := graphFactor k m^n) (b := sqrt (2/period+2*period)*(_ + _))
    (le_of_sq_le_sq (he.trans $ by
      rw [mul_pow, sq_sqrt, add_mul]
      gcongr
      apply le_add_of_le_of_nonneg h.2
      rotate_left 2
      apply le_add_of_nonneg_left
      all_goals positivity) ?_)
    $ .of_forall fun x ↦ jetSeries_cover f hperiod n (graphMap k m x) ▸ by
      grw [iteratedFDeriv_comp_right _ hf, ContinuousMultilinearMap.norm_compContinuousLinearMap_le, Fin.prod_const, mul_comm, graphMap_norm_le]
      rfl
      simp
  any_goals positivity
  grw [hD, pow_le_pow_left₀ hR (by linarith : R ≤ 4*R) n, le_trans ((hb _).2.trans_eq $ mul_assoc ..) $ mul_le_mul_of_nonneg_left (majorant_one_le_radius_four R hR n) hC]
  unfold majorant
  ring_nf
  rfl

end EulerCylinderGraphGevrey
-- Merged_GramNaturality
-- Merged_CylinderDirichletTimeBounds
section
namespace EulerTransverseFixedSobolev
variable (ι) (q : ℕ)
def forcingBlockAmplitude T Rc C₀ C₁ Cf :=
  3*sobolevCoefficientAmplitude ι q Rc (T*derivativeCost T C₀ C₁)*Cf

def blockCost T Rc C₀ C₁ CH c Cf :=
  inverseBlockCost ι q (inverseCost T C₀ C₁ c) Rc (formCost T C₀ C₁ CH)
    $ forcingBlockAmplitude ι q T Rc C₀ C₁ Cf

end EulerTransverseFixedSobolev

namespace EulerFixedEvolutionSobolev
open EulerTransverseFixedSobolev
variable (ι) in
theorem weak_radius_bounds {q T Rc C0 C1 CH c Cf R}
    (hT : 0 ≤ T) (hRc : 0 ≤ Rc) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf)
    (hR : 2*blockCost ι q T Rc C0 C1 CH c Cf*(sobolevCoefficientRadius ι Rc+1) ≤ R) :
    1 ≤ R ∧ sobolevCoefficientRadius ι Rc ≤ R := by
  have := sobolevCoefficientRadius_nonneg (ι := ι) Rc hRc
  suffices 1 ≤ blockCost ι q T Rc C0 C1 CH c Cf by
    constructor
    all_goals nlinarith
  apply le_add_of_nonneg_right
  apply mul_nonneg $ sobolevInverseCost_nonneg ..
  all_goals
    delta inverseCost forcingBlockAmplitude sobolevCoefficientAmplitude formCost derivativeCost
    positivity

end EulerFixedEvolutionSobolev

end

-- Merged_FixedEndpointStrong
section
open Set EulerTimeH1ContinuousDerivative EulerInitialTimePrimitive EulerTransverseEndpointEnergy EulerTransverseFixedEvolution
section
variable {T} {hT : 0 ≤ T} {Q Q₁ : IccPath T (CLM U E)} {H : IccPath T (CLEnd E)} {c} (hc : 0 < c) (hQ : ∀ t v, c * norm v ^ 2 ≤ ‖Q t v‖ ^ 2) (hd : IccPath.HasDerivative hT Q Q₁) {K} (hK : 0 ≤ K) (hH : ∀ t v, ⟪H t v, v⟫ ≤ K * norm v ^ 2) (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2) {Q2 : IccPath T (CLM U E)} (hTpos : 0 < T) (hd1 : IccPath.HasDerivative hT Q₁ Q2) (hframe : ∀ t, Q2 t = -(H t).comp (Q t))
def EulerTransverseEndpointDifference.endpointDifferenceCost (d i a deltad deltaa : ℝ)  :=
  (1 + 3 * d ^ 2 * i * a + 2 * d ^ 4 * i ^ 2 * a ^ 2) * deltad +
    (d ^ 3 * i + d ^ 5 * i ^ 2 * a) * deltaa

namespace EulerTransverseFixedEvolution
open EulerTransverseFixedStrong
def velocityLp  :=
  (zeroTraceDerivatives hT).subtypeL.comp
    $ fixedFrameSolver hT Q _ H c hc hQ hd K hK hH hsmall

theorem velocityLp_weak g : Weak T hT Q Q₁ H (velocityLp hc hQ hd hK hH hsmall g) g :=
  (fixedFrameSolver_weak T hT Q _ H c hc hQ hd K hK hH hsmall g ⟨·, ·⟩)

end EulerTransverseFixedEvolution
namespace EulerTransverseEndpointCoordinates
open EulerTimeWeakDerivative EulerTimeH1PointwiseBounds
include hd hd1 hframe
omit [CompleteSpace U] in
/-- The Jacobi equation cancels the undifferentiated coordinate in the energy pairing. -/
theorem energy_pair_of_jacobi (a : IccPath T U) {z v : IccPath T U} (hz0 : z ⟨0,le_rfl,hT⟩ = 0)
    (hz : IccPath.HasDerivative hT z v)
    (hv : IccPath.HasDerivative hT v a)
    {w} (hw : initialTrace hT w = 0) :
    ⟪energyOperator hT H (pathLp hT (multiplier Q₁ z + multiplier Q v)),w⟫ =
      -⟪pathLp hT ((2 : ℝ) • multiplier Q₁ v + multiplier Q a),primitiveTimeLp hT w⟫ := by
  rcases h1_of_hasDerivWithinAt T hT (extendPath hT $ multiplier Q₁ z + multiplier Q v) (_ + _) fun t ↦
    (multiplier_hasDerivWithinAt hT t (hd1 t) $ hz t).add $ multiplier_hasDerivWithinAt hT t (hd t) $ hv t with ⟨ha, hq⟩
  erw [energyOperator_inner, congrArg (pathLpOperator hT)
      $ primitive_eq_path T hT _ _ (multiplier_hasDerivWithinAt hT · (hd _) $ hz _) $ by simp [hz0]]
  rw [pathLpOperator_apply, initialPrimitiveTimeLp_eq_primitive_of_trace_zero T hT w hw, eq_primitiveTimeLp_add_terminal hT ha (pathLp_ae ..)
      $ hq.mp $ (pathLp_ae ..).mono fun _ he hd ↦ he ▸ hd, inner_add_left, primitive_inner_zero_trace T hT _ w hw]
  simp [constantField_inner, hw]
  rw [← pathLp_timePathApply, ← neg_add', ← inner_add_left, ← pathLp_add]
  congr 3
  ext
  simp [timePathApply, hframe]
  module

end EulerTransverseEndpointCoordinates

end
namespace EulerCylinderDirichlet
structure Coefficients (T : ℝ) (U E : Type*)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  time_pos : 0 < T
  (Q Q₁ : IccPath T (Space →ᵇ CLM U E))
  H : IccPath T (Space →ᵇ CLEnd E)
  lower : ℝ
  lower_pos : 0 < lower
  lower_bound : ∀ t x v, lower*norm v^2 ≤ ‖Q t x v‖^2
  derivative : IccPath.HasPointwiseDerivative time_pos.le Q Q₁
  second_derivative : ∀ t ∈ EvolutionInterval T, ∀ x,
    HasDerivWithinAt (extendPath (Y := Space →ᵇ CLM U E) time_pos.le Q₁ · x)
      (-((extendPath time_pos.le H t x).comp $
        extendPath (Y := Space →ᵇ CLM U E) time_pos.le Q t x)) (EvolutionInterval T) t
  potential : ℝ
  potential_nonneg : 0 ≤ potential
  potential_bound : ∀ t x v, ⟪H t x v,v⟫ ≤ potential*norm v^2
  small : potential*(T^2/2) ≤ 1/2

namespace Coefficients

variable {T : ℝ} (D : Coefficients T U E)

section
omit [CompleteSpace U]
omit [CompleteSpace E]
include D in
theorem time_nn : 0 ≤ T := D.time_pos.le

end

open EulerTransverseFixedSobolev EulerFixedEvolutionSobolev EulerTimeLpAccelerationSobolev EulerContinuousAccelerationSobolev EulerTimeLpBoundedMap EulerHilbertCoerciveTransport EulerTransverseVariationalInverse

variable {hT : 0 ≤ T} {M : CLEnd U} {N : CLEnd E} {Q R : IccPath T (CLM U E)} (A : CLEnd (CylinderL2 U)) (B : CLEnd (CylinderL2 E))
omit [CompleteSpace U] [CompleteSpace E] in
theorem tm (h : ∀ t u, R t (M u) = N (Q t u)) u :
    timeMultiplier hT R (timeLift T M u) = timeLift T N (timeMultiplier hT Q u) := by
  ext1
  filter_upwards [timeMultiplier_ae T hT R _, timeLift_ae T M u, timeLift_ae T N _, timeMultiplier_ae T hT Q u] with _ hr ha hb hq
  rw [hr, ha, hb, hq]
  apply h

theorem fullOperatorMap_adjoint (Q : Space →ᵇ CLM U E) :
    (fullOperatorMap Q).adjoint = fullOperatorMap (adjointMap Q) := by
  symm
  refine (eq_adjoint_iff ..).2 fun u v ↦ integral_congr_ae ?_
  filter_upwards [fullOperatorMap_ae Q v, fullOperatorMap_ae (adjointMap Q) u]
  simp_all [adjoint_inner_left]

section

omit [CompleteSpace U] [CompleteSpace E] in
theorem op_cd {M : IccPath T $ Space →ᵇ CLM U E} (hM : CoefficientOrbitSmooth M) :
    ContDiff ℝ ∞ fun a : LiftTangent ↦ fullPathMap $ translateCoefficientPath M a.1 := by
  fun_prop

end

variable (S : Set Space) (hS : MeasurableSet S) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def spatialCutoff : CLEnd (CylinderL2 V) :=
  cutoffOperator liftMeasure (spatialSet S) $ spatialSet_measurable hS

variable {S}
theorem cutoff_fix {u} :
    u ∈ Supported V hS ↔ spatialCutoff S hS u = u :=
  (mem_supportedSpace_iff ..).trans eq_comm

end EulerCylinderDirichlet.Coefficients
end
-- Merged_CylinderEndpointEquation
section

open EulerTransverseNormalResidual
theorem EulerLpCylinderTranslation.constantPath_orbit_contDiff {K : Type*} [TopologicalSpace K] [CompactSpace K] {Y : CylinderL2 V}
    (hY : ContDiff ℝ ∞ (translate · Y)) :
    ContDiff ℝ ∞ (pathTranslate · $ ContinuousMap.const K Y) := by
  exact (const ℝ K).contDiff.comp hY

namespace EulerCylinderDirichlet.Coefficients
variable {T : ℝ}
section
variable (D : Coefficients T U E)

variable (x : Space)
def labelFrame  := pathEvaluation x D.Q
def labelFrameDerivative  := pathEvaluation x D.Q₁
def labelHessian  := pathEvaluation x D.H

section
variable (t : EvolutionInterval T)
omit [CompleteSpace U] [CompleteSpace E]
theorem labelFrame_lower v :
    lower D*norm v^2 ≤ ‖labelFrame D x t v‖^2 := lower_bound D ..

theorem labelFrame_derivative :
    HasDerivWithinAt (extendPath D.time_nn $ labelFrame D x)
      (labelFrameDerivative D x t) (EvolutionInterval T) t :=
  (derivative D t t.2 x).congr_deriv $ by
    simp [extendPath]
    rfl

theorem labelHessian_upper v :
    ⟪labelHessian D x t v,v⟫ ≤ potential D*norm v^2 := potential_bound D ..
end

/-- A projected coordinate equation gives the physical balance for any solver. -/
theorem _root_.EulerLpCylinderRectangular.physical_balance_of_projected_ae
    {Q Q1 : Space →ᵇ CLM U E} {M : Space → CLEnd E} {m : Space → E}
    (hm : ∀ x, m x ≠ 0) (hTangent : ∀ x v, ⟪m x,Q x v⟫ = 0)
    (hRange : ∀ x η, ⟪m x,η⟫ = 0 → ∃ v, Q x v = η)
    (hFlow : ∀ x, Q1 x = (M x).comp (Q x))
    (u a : CylinderL2 U) (f : LiftDomain → E)
    (he : ∀ᵐ x ∂liftMeasure, gram (Q x.1) (a x) =
      (Q x.1).adjoint (f x-(2 : ℝ) • Q1 x.1 (u x))) :
    ∀ᵐ x ∂liftMeasure,
      let v := fullOperatorMap Q u x
      (fullOperatorMap Q1 u + fullOperatorMap Q a) x + M x.1 v +
        ((⟪m x.1,f x⟫-2*⟪m x.1,M x.1 v⟫)/‖m x.1‖^2) • m x.1 = f x := by
  filter_upwards [fullOperatorMap_ae Q u, fullOperatorMap_add_ae Q1 Q u a, he] with x hv ha
  simp_all only
  apply physical_velocity_balance
  all_goals simp_all

theorem gram_equation_ae (Q : Space →ᵇ CLM U E) a r
    (h : (fullOperatorMap Q).adjoint (fullOperatorMap Q a) = (fullOperatorMap Q).adjoint r) :
    ∀ᵐ x ∂liftMeasure, gram (Q x.1) (a x) = (Q x.1).adjoint (r x) := by
  filter_upwards [(fullOperatorMap_adjoint Q ▸ h) ▸ fullOperatorMap_ae (adjointMap Q) (fullOperatorMap Q a),
    fullOperatorMap_ae Q a, fullOperatorMap_ae (adjointMap Q) r]
  aesop

variable (hQ : CoefficientOrbitSmooth D.Q) (hQ1 : CoefficientOrbitSmooth D.Q₁) (hH : CoefficientOrbitSmooth D.H) (Y : CylinderL2 U) (hY : ContDiff ℝ ∞ (translate · Y))
section
omit [CompleteSpace U] [CompleteSpace E]
include hY
theorem endpointConstant_orbit_contDiff :
    ContDiff ℝ ∞ (pathTranslate · $ ContinuousMap.const (EvolutionInterval T) $ T⁻¹ • Y) := by
  apply constantPath_orbit_contDiff
  simpa using hY.const_smul T⁻¹

end

end
end EulerCylinderDirichlet.Coefficients
end

-- Merged_TransverseForwardCoefficientGevrey

/-!
# Actual coefficient bounds for the transverse forward equation

The Gram inverse is genuinely constructed and differentiated. Its one fixed
factorial shift is absorbed into a coefficient radius enlargement. The source
generator and projected forcing coefficients then have shift-zero bounds by
actual composition, with explicit polynomial amplitudes.
-/

theorem EulerTransverseForwardCoefficientGevrey.inverseRadius_bounds {c C Rc R} (hc : 0 < c) (hRc : 0 ≤ Rc)
    (hR : 2*gramCost c C 1*(Rc+1) ≤ R) : 0 ≤ R ∧ Rc ≤ 4*R := by
  have : 1 ≤ gramCost c C 1 := le_add_of_nonneg_right $ by positivity
  constructor
  all_goals nlinarith

namespace EulerGevreyComposition
open Finset Polynomial Nat Function
theorem norm_taylorComp_le_sum {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {n}
    {P : FormalMultilinearSeries ℝ E F} {Q : FormalMultilinearSeries ℝ F G}
    {a b : ℕ → ℝ} (hQ : ∀ j, ‖Q j‖ ≤ a j)
    (hP : ∀ j, 0 < j → j ≤ n → ‖P j‖ ≤ b j) :
    ‖Q.taylorComp P n‖ ≤ ∑ c : OrderedFinpartition n, a c.length * ∏ i, b (c.partSize i) :=
  le_trans (norm_sum_le _ _) $ sum_le_sum fun c _ ↦ le_trans (c.norm_compAlongOrderedFinpartition_le _ _) $ by
    have := hQ c.length
    gcongr
    exact le_trans (norm_nonneg _) this
    exact hP _ (c.partSize_pos _) $ c.partSize_le _

theorem sum_partSize {n} (c : OrderedFinpartition n) : ∑ i, c.partSize i = n := by
  simpa using
    card_congr c.equivSigma

def jetPolynomial N (a : ℕ → ℝ) := ∑ j ∈ Icc 1 N, monomial j (a j)

theorem coeff_jet N a j : (jetPolynomial N a).coeff j = if 0 < j ∧ j ≤ N then a j else 0 := by
  simp [jetPolynomial, coeff_monomial]
  rfl

theorem partition_sum_le {n N} (hn : 0 < n) (hN : n ≤ N) {a b} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    ∑ c : OrderedFinpartition n, a c.length*(c.length ! : ℝ)^2 * ∏ i, ((c.partSize i)! : ℝ)^2*b (c.partSize i) ≤
      n !^2*((jetPolynomial N a).comp $ jetPolynomial N b).coeff n := by
  have hz (p : ℝ[X]) n : iteratedDeriv n p.eval 0 = n ! * coeff p n := by
    induction n generalizing p
    all_goals simp [iteratedDeriv_succ', deriv_eq p.hasDerivAt, *, coeff_derivative, factorial_succ, coeff_zero_eq_eval_zero]
    ring
  rcases iteratedDeriv_comp_eq_sum_orderedFinpartition
    ((jetPolynomial N a).contDiff_aeval n).contDiffAt
    (((jetPolynomial N b).contDiff_aeval n).contDiffAt (x := (0:ℝ))) le_rfl with he
  simp [comp_def, ← eval_comp, ← coeff_zero_eq_eval_zero, coeff_jet, hz] at he
  rw [pow_two, mul_assoc, he, mul_sum]
  apply sum_le_sum
  intro c _
  simp [c.length_pos hn, c.partSize_pos, hN.trans', c.length_le, c.partSize_le]
  have h s : s.card ! * ∏ i ∈ s, (c.partSize i)! ≤ (∑ i ∈ s, c.partSize i)! := by
    induction s using cons_induction
    simp
    rename_i i s _ ih
    rw [card_cons, prod_cons, sum_cons, factorial_succ, ← add_choose_mul_factorial_mul_factorial]
    nlinarith [mul_le_mul' ((succ_le_succ $ (card_eq_sum_ones s).trans_le $ sum_le_sum fun j _ ↦ c.partSize_pos j).trans $
          choose_succ_self_right _ ▸ choose_le_choose _ (Nat.lt_add_of_pos_left $ c.partSize_pos i))
        ih]
  exact le_of_eq_of_le (by
    simp [prod_mul_distrib, prod_pow]
    ring) $ mul_le_mul_of_nonneg_right (cast_le.2 $ sum_partSize c ▸ h univ) $ mul_nonneg (by bound) $ prod_nonneg fun i _ ↦ by bound

variable {A B R S : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hBS : 0 ≤ B*S)
include hA hR hBS
/-- Use the same coefficient bound for uniform and measure-preserving L² composition. -/
theorem scaled_partition_bound {n} (hn : 0 < n) (w H : ℕ → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hH : ∀ m, 0 ≤ H m)
    (step : ∀ m ∈ Icc 1 n, B*S*(∑ j ∈ Ico 1 m, w j*H (m-j) + w m) ≤ H m) :
    ∑ c : OrderedFinpartition n, A*S^c.length*c.length !^2 *
      ∏ i, B*R^(c.partSize i)*((c.partSize i)!^2*w (c.partSize i)) ≤ A*R^n*(n !^2*H n) := by
  have hs x k : jetPolynomial (k+1) (x^·) = x • (X * jetPolynomial k (x^·) + X) := by
    ext (_ | _ | j)
    all_goals simp [coeff_jet, coeff_X]
    grind
  have key k : ∀ m ∈ Icc 1 n, ((jetPolynomial k ((B*S)^·)).comp $ jetPolynomial n w).coeff m ≤ H m := by
    induction k
    simp [jetPolynomial, hH]
    intros
    grw [← step ..]
    have h0 N a : (jetPolynomial N a).eval 0 = 0 := by simp [← coeff_zero_eq_eval_zero, coeff_jet]
    simp (disch := grind) [hs, coeff_mul, sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_eq_add_Ico, coeff_zero_eq_eval_zero, h0, coeff_jet, ite_eq_left, mul_add]
    gcongr
    all_goals grind
  grw [← key n n $ by simpa, ← partition_sum_le hn le_rfl (pow_nonneg hBS) hw, mul_sum]
  apply sum_le_sum
  intros
  simp [prod_mul_distrib, prod_pow_eq_pow_sum, sum_partSize]
  ring_nf
  rfl

theorem weighted_partition_bound n :
    ∑ c : OrderedFinpartition n, A*S^c.length*c.length !^2 *
      ∏ i, B*R^(c.partSize i)*(c.partSize i)!^2 ≤
      A*(R*(B*S+2))^n*n !^2 := by
  cases n
  simp
  rename_i n
  convert scaled_partition_bound hA hR hBS n.add_one_pos 1 ((B*S+2)^·) ?_ ?_ ?_ using 1
  simp
  rw [mul_pow]
  ring
  simp
  intro
  positivity
  intro m hm
  simp [sum_Ico_reflect ((B*S+2)^·) 1 m.le_succ]
  nlinarith [geom_sum_Ico_mul (B*S+2) (mem_Icc.mp hm).1, pow_nonneg (add_nonneg hBS zero_le_two) m]

end EulerGevreyComposition
-- Merged_GevreyCompositionLp
/-! Gevrey-two composition with the outer derivatives in actual L².
Only the inner positive derivatives are bounded in sup norm.  The outer
L² norm is transported by a measure-preserving map, so it is not replaced
by a pointwise bound or by a volume of the ambient domain. -/

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
variable {μ} in
open EulerGevreyComposition in
/-- Outer tensors are transported in L² by the actual measure-preserving
map; only the positive inner tensors use uniform bounds. -/
theorem EulerGevreyJetCompositionLp.composition_memLp_and_bound
    {φ} (hf : MeasurePreserving φ μ μ)
    {P : X → FormalMultilinearSeries ℝ V V} {Q : X → FormalMultilinearSeries ℝ V F}
    n
    (hcomp : AEStronglyMeasurable (fun x ↦ (Q $ φ x).taylorComp (P x) n) μ)
    A B R S (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hQLp : ∀ j ≤ n, MemLp (Q · j) 2 μ)
    (hQ : ∀ j ≤ n, (eLpNorm (Q · j) 2 μ).toReal ≤ A*S^j*j.factorial^2)
    (hP : ∀ j, 0 < j → j ≤ n → ∀ x, ‖P x j‖ ≤ B*R^j*j.factorial^2) :
    MemLp (fun x ↦ (Q $ φ x).taylorComp (P x) n) 2 μ ∧
      (eLpNorm (fun x ↦ (Q $ φ x).taylorComp (P x) n) 2 μ).toReal ≤
        A*(R*(B*S+2))^n*n.factorial^2 := by
  refine (finite_weighted_domination μ univ _ hcomp
    _ (fun c _ ↦ (hQLp _ c.length_le).comp_measurePreserving hf)
    _ (by intros; positivity) fun x ↦ le_of_le_of_eq (norm_taylorComp_le_sum (fun _ ↦ le_rfl) (hP · · · x)) $ sum_congr rfl fun _ _ ↦ mul_comm ..).imp_right
    (le_trans · $ le_trans (sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
      (eLpNorm_comp_measurePreserving (hQLp _ c.length_le).1 hf ▸ hQ _ c.length_le) $ by positivity) ?_)
  simpa [mul_comm] using weighted_partition_bound hA hR (by positivity) n

theorem EulerGevreyProductLp.clm_apply_memLp_and_bound
    (σ : X → F) {f : F → CLM V W} g
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) n
    (hm : AEStronglyMeasurable (fun x ↦ iteratedFDeriv ℝ n (fun y ↦ f y $ g y) $ σ x) μ)
    R B C (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C) d e
    (hb : ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j f (σ x)‖ ≤ B*majorant R d j)
    (hLp : ∀ j ≤ n, MemLp (fun x ↦ iteratedFDeriv ℝ j g $ σ x) 2 μ)
    (hNorm : ∀ j ≤ n,
      (eLpNorm (fun x ↦ iteratedFDeriv ℝ j g $ σ x) 2 μ).toReal ≤ C*majorant R e j) :
    MemLp (fun x ↦ iteratedFDeriv ℝ n (fun y ↦ f y $ g y) $ σ x) 2 μ ∧
      (eLpNorm (fun x ↦ iteratedFDeriv ℝ n (fun y ↦ f y $ g y) $ σ x) 2 μ).toReal ≤
        3*B*C*majorant R (d+e) n := by
  refine (finite_weighted_domination _ _ _ hm _
      (fun j _ ↦ hLp _ tsub_le_self) _
      (by
        intros
        unfold majorant
        positivity) fun x ↦
        (norm_iteratedFDeriv_clm_apply hf hg _ natCastLeInftyPS).trans $ sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _ (by grind) x) $ by positivity) $ norm_nonneg _).imp_right (le_trans · $ le_trans (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hNorm _ tsub_le_self) $ by
          unfold majorant
          positivity) ?_)
  simpa [mul_sum, mul_assoc, mul_left_comm] using
    mul_le_mul_of_nonneg_left (majorant_convolution R hR n d e) $ mul_nonneg hB hC

-- Merged_GevreyFlowBootstrap
-- Merged_GevreyInverseMap

-- Merged_GevreyGeneratingDerivatives
theorem EulerGevreyGeneratingDerivatives.norm_iteratedFDeriv_id_le n (hn : 0 < n) x :
    ‖iteratedFDeriv ℝ n id (x : F)‖ ≤ if n = 1 then 1 else 0 := by
  cases n
  omega
  cases ‹ℕ›
  all_goals simp [← norm_iteratedFDeriv_fderiv, fderiv_eq hasFDerivAt_id, norm_id_le]

-- Merged_BoundedFieldGramInverse

-- Merged_BoundedFieldGramGevrey

namespace EulerGevreyGrowthCoefficient
def growthBudgetBase (c D L : ℝ)  := (D+4*L^2/c^2)/(2*c^2)
def growthBudgetSlope (c L : ℝ)  := 2*L/(2*c^2)
end EulerGevreyGrowthCoefficient
-- Merged_GevreyPressureEnergy
section
open Nat EulerH6Pressure EulerPacketWeights EulerFiniteMetricEnergy EulerBaseTransportL2 EulerPressureCommutatorWeights Real Fin

theorem card_baseWord_six : Fintype.card (SobolevWord 6) = 5461 := by
  simp
  decide

end

end
section
open Set Nat EulerContinuousTimeWeight

section
-- Merged_SmoothTimeFieldAlgebra
-- Merged_SmoothTimeFieldBilinear
-- Merged_SmoothTimeFieldComposition
-- Merged_SmoothTimeFieldChain
namespace SmoothTimeField
universe u
open Function ContinuousMap BoundedContinuousFunction
variable {K E V : Type u} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] (A B : SmoothTimeField K E V) (D : SmoothTimeField K E E)
def add : SmoothTimeField K E V where
  field := field A + field B
  smooth t := (smooth A t).add $ smooth B t
  jet n := jet A n + jet B n
  jet_eq n t x := by simp [jet_eq, iteratedFDeriv_add ((smooth A t).of_le natCastLeInftyPS) $ (smooth B t).of_le natCastLeInftyPS]

@[simp] theorem add_apply t x :
    add A B t x = A t x + B t x := rfl
variable {V W Z : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : CLM V $ CLM W Z) (A : SmoothTimeField K E V) (C : SmoothTimeField K E W)
def constant (v : V) : SmoothTimeField K E V where
  field := const K $ const E v
  smooth _ := contDiff_const
  jet n := const K $ const E
    $ iteratedFDeriv ℝ n (fun _ : E ↦ v) 0
  jet_eq n _ x := by
    cases n
    rfl
    simp [iteratedFDeriv_succ_const]
variable {K E V W Z : Type} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T : ℝ} {hT : 0 ≤ T}
variable (A : SmoothTimeField K E $ CLM V W) (B : SmoothTimeField K E V)
variable {A A1 B B1 : SmoothTimeField (EvolutionInterval T) E V}
theorem TimeDerivative.add
    (hA : TimeDerivative T hT A A1) (hB : TimeDerivative T hT B B1) :
    TimeDerivative T hT (add A B) $ add A1 B1 :=
  fun t x ↦ (hA t x).add $ hB t x

end SmoothTimeField

section
open SmoothTimeField
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (T) (hT : 0 ≤ T) (A : SmoothTimeField (EvolutionInterval T) E E) (B R) (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8) (hb : ∀ n, ‖jet A n‖ ≤ B*R^n*n !^2) (A1 : type_of% A)
-- Merged_SmoothFlowGevrey
namespace EulerSmoothFlowGevrey
open Finset EulerSmoothBanachFlow EulerGevreyGeneratingDerivatives EulerGevreyComposition intervalIntegral Polynomial
variable (t : EvolutionInterval T)
-- Merged_SmoothFlowTimeGevrey
/-! Polynomial-radius bounds for the velocity and material acceleration
of the constructed flow.  The second expression is literally
`(A1 + D A · A) ∘ Φ`; identifying A1 as the time derivative is a separate
qualitative chain rule, not an assumption about its size. -/

def accelerationField x :=
  A1 t x + fderiv ℝ (A t) x (A t x)

omit [FiniteDimensional ℝ E] in
theorem accelerationField_contDiff : ContDiff ℝ ∞ $ accelerationField T A A1 t :=
  (smooth A1 t).add $ ((smooth A t).fderiv_right le_rfl).clm_apply $ smooth A t

def materialAcceleration x :=
  accelerationField T A A1 t $ (flowData hT A).forward t x

variable {T A B R} in
omit [FiniteDimensional ℝ E] in
include hb in
theorem field_jet_bound n t x :
    ‖iteratedFDeriv ℝ n (A t) x‖ ≤ B*R^n*n !^2 := by
  grw [← jet_eq A, BoundedContinuousFunction.norm_coe_le_norm, ContinuousMap.norm_coe_le_norm, hb]

def flowRadius (B R T S : ℝ) := (4*R+1)*((1+B*T)*S+2)
def materialVelocity t x :=
  A t $ (flowData hT A).forward t x

include hB hR hsmall hb

/-- Apply the barrier to the generating sum of the actual displacement jets. -/
theorem displacement_positive_bound n x :
    ‖iteratedFDeriv ℝ n (displacement T hT A t) x‖ ≤
      B*t*(4*R)^n*n !^2 := by
  have hjet m {s} (hs : s ∈ EvolutionInterval T) :
      ‖iteratedFDeriv ℝ m (displacement T hT A s) x‖ ≤ ∫ r in 0..s, ‖extendPath hT (velocityJetPath hT A m x) r‖ := by
    rw [← displacementJetPath_apply, displacementJetPath_integral, extendPath, projIcc_of_mem hT hs, EulerContinuousTimeIntegral.integral_apply, realIntegral]
    exact norm_integral_le_integral_norm hs.1
  rcases n.eq_zero_or_pos with rfl | hn
  simpa [abs_of_nonneg t.2.1, mul_comm] using le_trans (hjet 0 t.2) $ le_trans (Real.le_norm_self _) $
      norm_integral_le_of_norm_le_const fun r _ ↦ by simpa [extendPath, velocityJetPath_apply] using field_jet_bound hb 0 _ _
  let z := (4*R)⁻¹
  let Y r := ∑ j ∈ Icc 1 n, ‖iteratedFDeriv ℝ j (displacement T hT A r) x‖/j !^2*z^j
  have hY : Continuous Y := by
    unfold Y
    simp_rw [← displacementJetPath_apply, extendPath]
    fun_prop
  have := mul_inv_cancel₀ $ mul_ne_zero four_ne_zero hR.ne'
  have hstep s (hs : s ∈ EvolutionInterval T) (hbefore : ∀ r ∈ Icc 0 s, Y r ≤ z) : Y s ≤ B*s := by
    refine le_trans (sum_le_sum fun j _ ↦ by grw [hjet j hs]) ?_
    simp_rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_mul_const, extendPath]
    rw [← integral_finsetSum fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 s]
    apply le_of_le_of_eq $ integral_mono_on hs.1 (Continuous.intervalIntegrable (by fun_prop) 0 s) intervalIntegrable_const _
    rotate_right
    intro r hr
    let w m := ((if m = 1 then 1 else 0) + ‖iteratedFDeriv ℝ m (displacement T hT A r) x‖)/m !^2
    have hpp i j : 0 ≤ coeff (jetPolynomial n w^i) j := by
      induction i generalizing j
      simp [coeff_one]; positivity
      rw [pow_succ, coeff_mul]; exact sum_nonneg fun _ _ ↦ mul_nonneg (by simp_all) $ by simp [coeff_jet]; positivity
    trans eval z $ comp (jetPolynomial n (B*R^·)) $ jetPolynomial n w
    rw [eval_eq_sum_range' $ Nat.lt_add_left n $ lt_add_one _]
    refine le_trans (sum_le_sum fun k hk ↦ ?_) $ sum_le_sum_of_subset_of_nonneg (by grind) fun j _ _ ↦ mul_nonneg (by simp [comp_eq_sum_left, sum_def]; exact sum_nonneg fun i _ ↦ mul_nonneg (by simp [coeff_jet]; positivity) $ hpp i j) $ by positivity
    gcongr
    rw [div_le_iff₀' $ by positivity]
    simp [projIcc_of_mem hT $ Icc_subset_Icc_right hs.2 hr, velocityJetPath_displacement]
    erw [iteratedFDeriv_comp (smooth A _).contDiffAt (contDiffAt_id.add (displacement_contDiff ..).contDiffAt) natCastLeInftyPS]
    refine (partition_sum_le ?_ ?_ ?_ ?_).trans' $ norm_taylorComp_le_sum (b := fun j ↦ j !^2*w j) (field_jet_bound hb · _ _) fun j hj hjn ↦ ?_
    grind
    grind
    intro
    positivity
    intro
    positivity
    unfold ftaylorSeries w
    grw [mul_div_cancel₀ _ $ by positivity, fun_iteratedFDeriv_add_apply contDiffAt_id $ (displacement_contDiff ..).contDiffAt.of_le natCastLeInftyPS, norm_add_le, norm_iteratedFDeriv_id_le j hj x]
    simp [w, jetPolynomial, eval_finsetSum, mul_assoc, ← mul_pow, ← mul_sum, add_div, sum_add_distrib, ite_div, hn.nat_succ_le]
    refine mul_le_of_le_one_right hB $ le_trans (geom_sum_Ico_le_of_lt_one (by positivity) ?_) $ div_le_one_of_le₀ ?_ ?_
    any_goals nlinarith [hbefore r hr]
    simp [mul_comm]
  rcases le_trans (single_le_sum (by intros; positivity) $ right_mem_Icc.2 hn) $ hstep t t.2 $ le_trans (Icc_subset_Icc_right t.2.2) $
    ((isClosed_le hY continuous_const).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (by simp [Y, ← displacementJetPath_apply, displacementJetPath_integral, extendPath, realIntegral]; positivity) fun s hs hS ↦ hY.continuousWithinAt.eventually_le_const $
      by nlinarith [hstep s (Ico_subset_Icc_self hs) hS, mul_le_mul_of_nonneg_left hs.2.le hB] with hterm
  rwa [inv_pow, mul_inv_le_iff₀, div_le_iff₀] at hterm
  all_goals positivity

theorem forward_positive_bound n (hn : 0 < n) (t : EvolutionInterval T) x :
    ‖iteratedFDeriv ℝ n ((flowData hT A).forward t ·) x‖ ≤
      (1+B*T)*(4*R+1)^n*n !^2 := by
  grw [show (flowData hT A).forward t = id+displacement T hT A t by
      ext
      simp [displacement_eq], iteratedFDeriv_add_apply contDiffAt_id
    $ (displacement_contDiff ..).contDiffAt.of_le natCastLeInftyPS, norm_add_le, norm_iteratedFDeriv_id_le _ hn, displacement_positive_bound (hb := hb) .., add_mul, add_mul]
  all_goals bound [t.2.2]

variable {T hT A B R} in
theorem materialVelocity_bound n t x :
    ‖iteratedFDeriv ℝ n (materialVelocity T hT A t) x‖ ≤
      B*(flowRadius B R T R)^n*n !^2 := by
  erw [iteratedFDeriv_comp (smooth A t).contDiffAt (forward_contDiff ..).contDiffAt natCastLeInftyPS]
  refine (norm_taylorComp_le_sum (field_jet_bound hb · _ _) fun j hj _ ↦ by apply forward_positive_bound <;> assumption).trans ?_
  apply weighted_partition_bound
  all_goals positivity

variable {T hT A B R} in
theorem _root_.EulerSmoothBanachFlow.displacementFamily_jet_bound n t x :
    ‖iteratedFDeriv ℝ n (displacementFamily hT A · t) x‖ ≤
      B*T*(4*R)^n*n !^2 := by
  grw [show (displacementFamily hT A · t) = displacement T hT A t by ext; simp [displacement, extendPath], displacement_positive_bound (hb := hb) ..]
  all_goals bound [t.2.2]

end EulerSmoothFlowGevrey

end
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
-- Merged_SourcePotentialCoefficient
namespace EulerMeanCoefficients

variable (L : CLM V W)

theorem mapCoefficientPath_norm_le :
    ‖mapCoefficientPath (K := K) L‖ ≤ norm L :=
  le_trans norm_compLeftContinuous_le $ by
    apply LinearMap.mkContinuous_norm_le
    positivity

variable {L} in
theorem mapCoefficientPath_bound (hL : norm L ≤ 1)
    {A : ContinuousMap K $ BoundedContinuousFunction Space V} (hA : CoefficientOrbitSmooth A)
    n a :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath $ mapCoefficientPath L A) a‖ ≤
      ‖iteratedFDeriv ℝ n (translateCoefficientPath A) a‖ :=
  ((mapCoefficientPath (K := K) L).norm_iteratedFDeriv_comp_left hA.contDiffAt natCastLeInftyPS).trans $ by
    grw [mapCoefficientPath_norm_le, hL, one_mul]

end EulerMeanCoefficients
-- Merged_SourceCylinderWeight
abbrev supportedOrbit {K E} [TopologicalSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] 
    S (hS : MeasurableSet S) (f : ContinuousMap K $ Supported E hS) :=
  fun a : LiftTangent ↦ pathTranslate a $ includePath f
end
open EulerLinearDuhamel

-- Merged_TransversePacketHistory
section
namespace EulerLpCylinderTranslation
variable {K U : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup U] [NormedSpace ℝ U] {directions : ι → LiftTangent} (q : ℕ)

theorem block_le_of {f} (hf : ContDiff ℝ ∞ f) {q} (L : CLM U V) (hL : ∀ u, ‖L u‖ ≤ norm u) {n a} :
    block directions q (L ∘ f) n a ≤ block directions q f n a :=
  by simpa using block_comp_le hf $ opNorm_le_bound L zero_le_one $ by simpa
theorem tb {A : SmoothCoefficientPath K U} {C Rc} (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hb : HasUniformSpatialMajorant (fun t x ↦ A t x) Rc C) n a : ‖iteratedFDeriv ℝ n (translateCoefficientPath A.field) a‖ ≤ C*majorant Rc 0 n :=
  A.norm_iteratedFDeriv_translation_le n _ (by unfold majorant; positivity) (hb n) a
/-- Embedding terminal data as a constant time path has block norm at most one. -/
theorem constantPath_block_le
    {Y : CylinderL2 U} (hY : ContDiff ℝ ∞ (translate · Y))
     n  a :
    block directions q (pathTranslate · $ ContinuousMap.const K Y) n a ≤
      block directions q (translate · Y) n a :=
  block_le_of hY (const ℝ K) (BoundedContinuousFunction.norm_const_le ·)
theorem trace_block_le {p : CylinderPath K V}
    (hp : CylinderOrbitSmooth p) t n a :
    block directions q (translate · (p t)) n a ≤
      block directions q (pathTranslate · p) n a :=
  block_le_of hp (ContinuousMap.evalCLM ℝ t) (·.norm_coe_le_norm t)
end EulerLpCylinderTranslation
end
section
open EulerMeanSolenoidal

namespace EulerLpCylinderTranslation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem normalize_orbit_contDiff {K} [TopologicalSpace K] [CompactSpace K]
    {g} hg {p : CylinderPath K V}
    (hp : CylinderOrbitSmooth p) :
    ContDiff ℝ ∞ (pathTranslate · $ normalize g hg p) := by
  simp_rw [EulerContinuousTimeWeight.normalize, translate_weight]
  fun_prop

end EulerLpCylinderTranslation

-- Merged_PacketCylinderFieldAlgebra
namespace EulerCylinderPathProduct
variable (i : Fin 3)
def component : CLM Space ℝ := proj i

def basisVector : Space := single i 1

theorem sum_components  u : (∑ i, component i u • basisVector i) = u := by
  ext
  simp [component, basisVector, Pi.single_apply]

def productBlockConstant  :=
  Fintype.card (SobolevWord 6)*sobolevProductConstant 6

theorem productBlockConstant_nonneg : 0 ≤ productBlockConstant :=
  mul_nonneg (cast_nonneg _) $ sobolevProductConstant_nonneg 6

end EulerCylinderPathProduct
-- Merged_PacketTerminalDatum
namespace EulerCylinderCompact
variable (f : LiftDomain → V) {K} (hK : IsCompact K) (hs : tsupport f ⊆ K) (hf : LiftSmooth f)

include hK hs hf
theorem compactMemLp :
    MemLp f 2 liftMeasure :=
  (smoothField_continuous f hf).memLp_of_hasCompactSupport $ hK.of_isClosed_subset (isClosed_tsupport _) hs

abbrev compactValue :=
  (compactMemLp f hK hs hf).toLp f

end EulerCylinderCompact
end
end
end
