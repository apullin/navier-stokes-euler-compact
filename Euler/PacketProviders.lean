import Euler.PacketJets
import PDE.FourierElliptic.GevreyComposition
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
# Packet providers on the cylinder

Mean and transverse packet providers, cylinder fields of packets, Dirichlet coefficient data,
mean-source time-Sobolev bounds, correction energy budgets, terminal data, and elapsed-time path
gluing.
-/

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 2000000
open ContinuousLinearMap EuclideanSpace EulerBoundedFieldCalculus EulerCanonicalGraphPotential EulerCoerciveProjection EulerContinuousGramAcceleration EulerContinuousPathCalculus EulerContinuousTimeIntegral EulerCorrectionOperators EulerCylinderCoordinates EulerCylinderFieldReflection EulerCylinderSobolev EulerCylinderSobolevSpace EulerGevrey EulerGraphPullback EulerH6Nonlinear EulerHilbertCoerciveParameter EulerHilbertCoerciveTransport EulerJetProductBounds EulerLiftedGradientSpace EulerLiftedWeakDerivative EulerLpConvergence EulerLpCylinderCoefficients EulerLpCylinderPaths EulerLpCylinderRectangular EulerLpCylinderRegularForward EulerLpCylinderTranslation EulerLpDerivative EulerLpFiniteTensor EulerLpOperatorField EulerLpSupportedSubspace EulerLpTranslation EulerMeanCoordinatePath EulerMeanFixedSpaceInverse EulerMeanFixedSymmetry EulerMeanFixedTranslation EulerMeanGramTranslation EulerMeanOperatorTranslation EulerMeanTimeContinuousTranslation EulerMeanTimeTranslation EulerMeanVariationalOperator EulerMetricTransport EulerOperatorGevreyCalculus EulerPacketCrossProduct EulerPacketPointJets EulerSmoothLimit EulerSobolevCoefficientPressure EulerSobolevDriftNorm EulerSobolevGevreyOperators EulerSobolevL2Product EulerSobolevTransport EulerSpatialSobolevInverse EulerTerminalTimePrimitive EulerTimeContinuousPrimitive EulerTimeH1FrameTransport EulerTimeH1Reconstruction EulerTimeLp EulerTimeLpCoefficientGevrey EulerTimeLpCoefficientMap EulerTimeLpGramGevrey EulerTimeLpGramInverse EulerTransportDerivatives EulerTransverseCoefficientGevrey EulerTransverseFixedSpaceInverse EulerTransverseGevreyInverse EulerTransverseGramInverse EulerTransverseParameterRegularity EulerTransverseSourceCoefficientPath EulerVolterraConvolution Fact InnerProductSpace MeasureTheory Metric EulerPacketProfileRecursion EulerCompactPath EulerPacketPiola EulerSobolevPointEvaluation EulerHilbertProductSubspace EulerInjectivePathDerivative EulerTimeH1OperatorProduct
open EulerParameterWordGevrey hiding commutatorBlock coefficientBlock commutatorBlock_bound
open Finset hiding Icc
open EulerMeanCoefficients hiding multiplier
open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace Topology

variable {E F U V W ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]
noncomputable section

section
open Set
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

section
open Function ContinuousMap EulerCylinderSmoothOrbit EulerContinuousTimeWeight Lp
open EulerCylinderAnglePrimitive

namespace EulerCylinderSmoothOrbit

variable (q : ℕ) (p : VectorCylinderPath K) (hp : CylinderOrbitSmooth p)

include hp
section
variable {p} (t : K)
def pointField (x : LiftDomain) : Space :=
  pointEvaluation x $ sobolevPath 3 p hp t

variable {hp t} in
theorem pf_eq {f} (hf : Continuous f) (h : p t =ᵐ[liftMeasure] f) : pointField hp t = f :=
  funext (pointEvaluation_eq · _ _ hf $ by simpa)

theorem pointField_smooth x :
    ContDiff ℝ ∞ $ localFieldLift (pointField hp t) x :=
  let ⟨f,hf,hae⟩ := exists_smooth_representative _ $ path_evaluation_smooth hp t
  pf_eq (smoothField_continuous f hf) hae ▸ hf x

theorem pointField_ae :
    p t =ᵐ[liftMeasure] pointField hp t :=
  sobolevPath_value 3 p hp t ▸ representative_ae _

theorem pointField_continuous : Continuous $ pointField hp t :=
  smoothField_continuous _ $ pointField_smooth hp t
end

section
omit hp

variable (T) (hT : 0 ≤ T) (p f : VectorCylinderTimePath T)
  (hp : CylinderOrbitSmooth p)
  (hf : CylinderOrbitSmooth f)
  (hd : IccPath.HasDerivative hT p f)

include hd
variable {T hT p f} in
theorem sobolevPath_hasDerivWithinAt q t :
    HasDerivWithinAt (extendPath hT $ sobolevPath q p hp)
      (sobolevPath q f hf t) (EvolutionInterval T) t := by
  refine hasDerivWithinAt_of_injective_map (valueOperator q) value_injective T hT _ _ (fun r hr ↦ ?_) t
  convert (hd ⟨r, Ioo_subset_Icc_self hr⟩).hasDerivAt $ Icc_mem_nhds hr.1 hr.2 using 2
  exact sobolevPath_value q p hp _
  exact (sobolevPath_value q f hf _).trans $ congrArg f $ projIcc_of_mem hT $ Ioo_subset_Icc_self hr

variable {T hT p f} in
theorem pointField_hasDerivWithinAt t x :
    HasDerivWithinAt (fun s ↦ pointField hp (projIcc 0 T hT s) x)
      (pointField hf t x) (EvolutionInterval T) t :=
  (pointEvaluation x).hasFDerivAt.comp_hasDerivWithinAt _ $ sobolevPath_hasDerivWithinAt hp hf hd 3 t
end

variable (a : LiftTangent)
variable (i : Fin 4)
theorem pointField_derivativePath t x :
    pointField (derivativePath_orbit p hp i) t x =
      fieldFDeriv (pointField hp t) x (standardDirection i) :=
  congrFun (pf_eq (smoothField_continuous _ $ fieldDerivative_smooth _ _ $ pointField_smooth hp t) $ path_word_evaluation hp _ t ▸ word_ae (sobolevPath 1 p hp t) le_rfl _ _ (sobolevPath_value 1 p hp t ▸ pointField_ae ..) (pointField_smooth hp t)) x

theorem sobolevOrbit_contDiff :
    ContDiff ℝ ∞ $ sobolevOrbit q p hp := by
  convert ContDiff.sum (s := univ) fun w _ ↦ (wordDerivative_contDiff standardDirection hp w.2).continuousLinearMap_comp $ .compLeftContinuous ℝ K $ retraction (sobolevSubspace q) ∘L .single ℝ _ w
  ext
  simp [← sobolevOrbit_coordinate q p hp, ← map_sum, univ_sum_single]

end EulerCylinderSmoothOrbit

section
variable (G : ContinuousMap K (Space →ᵇ CLEnd Space)) (hG : CoefficientOrbitSmooth G) (p : VectorCylinderPath K) (hp : CylinderOrbitSmooth p)
-- Merged_CylinderSlowCurl

namespace EulerCylinderSlowCurl
def term i :=
  fullMultiplierMap (curlCoefficientPath i G) $ derivativePath p i.succ

def path : VectorCylinderPath K := ∑ i, term G p i

include hG hp in
theorem path_orbit :
    ContDiff ℝ ∞ (pathTranslate · (path G p)) := by
  simp [path, map_sum]
  exact .sum fun i _ ↦ product_orbit_contDiff _ (curlCoefficientPath_orbit i G hG) $ derivativePath_orbit p hp i.succ

end EulerCylinderSlowCurl
end
namespace EulerCylinderSlowCurl
variable (T) (G G1 : IccPath T (Space →ᵇ CLEnd Space)) (hG : CoefficientOrbitSmooth G) (hG1 : CoefficientOrbitSmooth G1) (p f : VectorCylinderTimePath T) (hp : CylinderOrbitSmooth p) (hf : CylinderOrbitSmooth f)
def derivative : VectorCylinderTimePath T := path G1 p + path G f

include hG hG1 hp hf in
theorem derivative_orbit :
    ContDiff ℝ ∞ (pathTranslate · (derivative T G G1 p f)) :=
  (path_orbit G1 hG1 p hp).add $ path_orbit G hG f hf

end EulerCylinderSlowCurl
theorem EulerCylinderLocalSupport.pointField_zero_outside {S} {hS : MeasurableSet S}
  {p : VectorCylinderPath K} {hp : CylinderOrbitSmooth p} (hSc : IsClosed S) (hs : ∀ t, p t ∈ Supported Space hS) t x (hx : x.1 ∉ S) :
    pointField hp t x = 0 :=
  Measure.eqOn_open_of_ae_eq ((pointField_ae ..).symm.restrict.trans $ (ae_restrict_iff' $ measurable_fst hS.compl).2 $ (mem_supportedSpace_ae ..).1 $ hs t) (hSc.isOpen_compl.preimage continuous_fst) (pointField_continuous ..).continuousOn continuousOn_const hx
end

-- Merged_MeanOrbitSobolev
section
open Module EulerMeanSolenoidal
open EulerCylinderSpatialEmbedding

namespace EulerMeanSmoothRepresentative
open EulerMeanOrdinaryLift EulerCylinderSpatialMean EulerCylinderSmoothOrbit EulerMetricHeatEnergy
variable (q : ℕ) (u) (hu : SmoothOrbit u) (x : Space)
include hu
theorem pointEvaluation_ordinary :
    pointEvaluation (x, 0) (ordinarySobolev 3 u hu) = representative u hu x :=
  pointEvaluation_eq _ _ _ (representative_smooth u hu).continuous.fst' $ by simpa using (lift_ae u).trans $ Measure.quasiMeasurePreserving_fst.ae $ representative_ae u hu
end EulerMeanSmoothRepresentative
open EulerMeanSmoothRepresentative EulerMeanOrdinaryLift
namespace EulerSmoothFieldSobolevTime
omit [CompactSpace K]
variable (A : K → SmoothL2Field Space) (hA : ∀ n, Continuous fun t ↦ (A t).jetLp n) (q : ℕ)
variable (hq : 3 ≤ q)
def observation (x : LiftDomain) : CLM (SobolevSpace q) Space :=
  (pointEvaluation x).comp $ restrictOperator hq

theorem observation_apply x (A : SmoothL2Field Space) :
    observation q hq x (ordinarySobolev q A.toLp A.translation_contDiff) = A x.1 :=
  pointEvaluation_eq x _ _ A.smooth.continuous.fst' $ by simpa using (lift_ae _).trans $ Measure.quasiMeasurePreserving_fst.ae A.toLp_ae
end EulerSmoothFieldSobolevTime
namespace EulerMeanSobolevBoundedField
open SmoothL2Field EulerSmoothFieldSobolevTime
variable [FiniteDimensional ℝ V]
@[simp] theorem spaceField_apply A x :
    spaceField A x = A x :=
  (pointEvaluation_ordinary _ _ x).trans $ congrFun (representative_unique A.smooth.continuous A.toLp_ae) x

variable (A : SmoothL2Field V)
@[simp] theorem finiteField_apply x :
    finiteField A x = A x := by
  simp [finiteField, scalarField, scalarEmbedding]

variable (A : K → SmoothL2Field V) (hA : ∀ n, Continuous fun t ↦ (A t).jetLp n)
attribute [local instance] EulerMeanSobolevBoundedField.instFiniteDimensionalRealCMLMSpace
def coefficientPath : SmoothCoefficientPath K V where
  field := ⟨(finiteField $ A ·), continuous_finiteField hA⟩
  smooth t := by
    convert (A t).smooth
    ext
    simp
  jet n := ⟨(finiteField $ jetField n $ A ·),
    continuous_finiteField $ by induction n <;> apply_rules [continuous_jetLp_mapField, continuous_jetLp_derivative]⟩
  jet_eq n t := by
    induction n <;> simp_all [jetField, derivative, iteratedFDeriv_zero_eq_comp, fderiv_iteratedFDeriv, ← funext_iff, funext $ finiteField_apply _]
end EulerMeanSobolevBoundedField
open EulerCylinderAnglePrimitive Function
open EulerCylinderSpatialMean EulerCylinderSmoothOrbit EulerCylinderConstantMap

namespace EulerCylinderAngleAverage
variable [CompleteSpace V]

variable (u : CylinderL2 V) (f) (hf : Continuous f) (hrep : u =ᵐ[liftMeasure] f)
include hf hrep
omit hf hrep
variable {p : VectorCylinderPath K} (hp : ContDiff ℝ ∞ (pathTranslate · p))
theorem pointField_mean_zero_iff t :
    average (p t) = 0 ↔
      ∀ y, ∫ s in 0..period, pointField hp t (y,s) = 0 :=
  average_eq_zero_iff _ _ (pointField_continuous ..)
    $ pointField_ae ..
end EulerCylinderAngleAverage

namespace EulerCylinderRetractRepresentative
variable (J : CLM W Space) (L : CLM Space W) (p : CylinderPath K W) (hp : CylinderOrbitSmooth p) (hL : ∀ v, L (J v) = v) (t : K) (x : LiftDomain)
def pointField :=
  L $ EulerCylinderSmoothOrbit.pointField (pathMap_orbit_contDiff J p hp) t x

theorem pointField_continuous : Continuous $ pointField J L p hp t :=
  L.continuous.comp $ EulerCylinderSmoothOrbit.pointField_continuous ..

include hL
theorem pointField_ae :
    p t =ᵐ[liftMeasure] pointField J L p hp t := by
  filter_upwards [map_ae J $ p t,EulerCylinderSmoothOrbit.pointField_ae
    (pathMap_orbit_contDiff J p hp) t] with x hm he
  exact (hL _).symm.trans $ congrArg L $ hm.symm.trans he

theorem pointField_eq f (hf : Continuous f) (hrep : p t =ᵐ[liftMeasure] f) :
    pointField J L p hp t = f :=
  Measure.eq_of_ae_eq ((pointField_ae J L p hp hL t).symm.trans hrep)
    (pointField_continuous ..) hf

end EulerCylinderRetractRepresentative

namespace EulerCylinderScalarPrimitive
open EulerCylinderRetractRepresentative
variable (p : ContinuousMap K (CylinderL2 ℝ)) (hp : ContDiff ℝ ∞ (pathTranslate · p)) (t : K) (x : LiftDomain)
def scalarPointField :=
  pointField scalarEmbed scalarProject p hp t x

theorem scalarPointField_smooth :
    ContDiff ℝ ∞ (localFieldLift (scalarPointField p hp t) x) :=
  scalarProject.contDiff.comp $ pointField_smooth ..

end EulerCylinderScalarPrimitive

end

end

open EulerCylinderConstantMap EulerCylinderAnglePrimitive EulerCylinderSmoothOrbit EulerCylinderPotential EulerCylinderSpatialEmbedding EulerMeanOrdinaryLift EulerMeanSmoothRepresentative EulerCylinderAngleAverage EulerCylinderSpatialMean EulerCylinderScalarPrimitive

section
open scoped NNReal
open Set EulerMeanSolenoidal

-- Merged_ContinuousAccelerationForcing

-- Merged_LpSmoothCoefficientProduct
namespace EulerLpSmoothCoefficientProduct
open SmoothL2Field

universe u
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (A : SmoothCoefficientPath K $ CLM V W) (t : K) (f : SmoothL2Field V)
def product : SmoothL2Field W where
  field x := A t x $ f x
  smooth := (A.smooth t).clm_apply f.smooth
  integrable n := (finite_weighted_domination _ _ _
    (((A.smooth t).clm_apply f.smooth).continuous_iteratedFDeriv (m := n) natCastLeInftyPS).aestronglyMeasurable
    _ (fun j _ ↦ f.integrable $ n-j)
    (fun j ↦ n.choose j * ‖A.jet j t‖) (by intros; positivity) fun x ↦
      (norm_iteratedFDeriv_clm_apply (A.smooth t) f.smooth _ natCastLeInftyPS).trans $ sum_le_sum fun j _ ↦ by
        grw [← A.jet_eq, BoundedContinuousFunction.norm_coe_le_norm]).1

@[simp] theorem product_field x : product A t f x = A t x (f x) := rfl

-- Merged_LpSmoothCoefficientContinuity

/-!
# Continuity of actual L² product jets

The ordinary derivative product rule reduces each spatial order to lower
orders with differentiated bounded coefficients. This proves continuity of
the genuine L² jets, including for operator-valued derivatives.
-/

theorem continuous_product_jet_aux n :
    ∀ (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (A : SmoothCoefficientPath K $ CLM V W) (f : K → SmoothL2Field V),
      (∀ k, Continuous fun t ↦ (f t).jetLp k) →
      Continuous (fun t ↦ (product A t $ f t).jetLp n) := by
  induction n
  all_goals introv hf
  · refine (((fullMap volume).continuous.comp (A.map $ compContinuousMultilinearMapL ..).field.continuous).clm_apply $ hf 0).congr fun t ↦ Lp.ext $ (full_ae ..).trans ?_
    filter_upwards [(f t).jetLp_ae 0, (product A t $ f t).jetLp_ae 0]
    intros
    ext
    simp_all
  · rename_i k ih _ _ _ _
    let L := (continuousMultilinearCurryRightEquiv' ℝ k Space W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hs (g : SmoothL2Field W) : g.jetLp (k+1) = L.compLpL 2 volume (g.derivative.jetLp k) := by
      ext1
      filter_upwards [g.jetLp_ae $ k+1, coeFn_compLpL L $ g.derivative.jetLp k, g.derivative.jetLp_ae k]
      intros
      simp_all [iteratedFDeriv_succ_eq_comp_right]
      rfl
    simp_rw [hs]
    refine (map_continuous _).comp $ ((ih _ _ (.map (compL ..) A) _ $ continuous_jetLp_derivative f hf).add $ ih _ _ (.map (flipₗᵢ ℝ Space V W) A.derivative) f hf).congr fun t ↦ ((jetLp_congr ?_ _).trans $ jetLp_addField ..).symm
    ext
    simp [product, derivative, SmoothTimeField.derivative, SmoothTimeField.derivativeField_eq, fderiv_clm_apply, (A.smooth t).differentiable nofun _, (f t).smooth.differentiable nofun _]

end EulerLpSmoothCoefficientProduct

open EulerMeanCoefficients
def EulerMeanSourceFixedInverse.sourceFixedCoercivity {T} (F F1 : SmoothCoefficientPath (EvolutionInterval T) $ CLEnd Space)
    FInv :=
  fixedMeanCoercivity T (operatorPath T F.field) (operatorPath T F1.field) FInv

namespace EulerMeanPacketProvider
open EulerMeanVariationalInverse EulerMeanBoundary EulerMeanHarmonic EulerMeanSourceInverse EulerMeanScalarPressure EulerMeanSourceFixedInverse EulerMeanFixedSobolevGevrey EulerTimeLpGramSobolev EulerFixedEvolutionSobolev EulerMeanClassical EulerMeanFixedCoefficientRegularity EulerContinuousAccelerationGevrey EulerTimeLpAccelerationForcing EulerMeanTranslatedGevrey
structure Data where
  T : ℝ
  T_pos : 0 < T
  ℓ : ℝ
  ℓ_pos : 0 < ℓ
  ℓ_le_one : ℓ ≤ 1
  (F F₁ F₂ M H : SmoothCoefficientPath (EvolutionInterval T) $ CLEnd Space)
  FInv : IccPath T Field
  M0 : BoundedSmoothField $ CLEnd Space
  (Be Bc L r K : ℝ)
  Be_nonneg : 0 ≤ Be
  Bc_nonneg : 0 ≤ Bc
  L_lower : boundaryLocalizationC1*Bc ≤ L
  r_nonneg : 0 ≤ r
  r_le_quarter : r ≤ 1/4
  K_nonneg : 0 ≤ K
  exterior_lower : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v, -Be*norm v^2 ≤ ⟪M0 x v,v⟫
  core_lower : ∀ x, ‖ℓ • x‖ < r → ∀ v, -Bc*norm v^2 ≤ ⟪M0 x v,v⟫
  inverse_left : ∀ t x v, FInv t x (F t x v) = v
  inverse_right : ∀ t x v, F t x (FInv t x v) = v
  inverse_initial : ∀ x v, FInv ⟨0, le_rfl, T_pos.le⟩ x v = v
  derivative_initial : ∀ x, F₁ ⟨0, le_rfl, T_pos.le⟩ x = M0 x
  frame_time : IccPath.HasPointwiseDerivative T_pos.le F.field F₁.field
  derivative_time : IccPath.HasPointwiseDerivative T_pos.le F₁.field F₂.field
  second_equation : ∀ t x v, F₂ t x v = -(H t x $ F t x v)
  strain_equation : ∀ t x v, F₁ t x v = M t x (F t x v)
  curvature_upper : ∀ t x v, ⟪H t x v,v⟫ ≤ K*norm v^2
  small : K*(T^2/2)+Be*T+boundaryLocalizationC2*Bc*r^3*T ≤ 1/2

namespace Data
variable (D : Data)
theorem T_nn : 0 ≤ T D := D.T_pos.le

abbrev opF := operatorPath _ D.F.field
abbrev opF1 := operatorPath _ D.F₁.field
abbrev opH := operatorPath _ D.H.field
abbrev opInv := operatorPath _ D.FInv

theorem opInv_left t v : opInv D t (opF D t v) = v := by
  ext1
  filter_upwards [multiplier_ae .., multiplier_ae ..] with x h1 h2
  erw [h1, h2, inverse_left D]
theorem opInv_initial : opInv D ⟨0, le_rfl, T_nn D⟩ = .id ℝ L2 := by
  ext u : 2
  exact (multiplier_ae _ u).trans $ .of_forall (inverse_initial D · _)
theorem opF_time : IccPath.HasDerivative D.T_nn D.opF D.opF1 :=
  operatorPath_hasDerivWithinAt _ _ D.frame_time

theorem opCurvature_upper t v : ⟪D.opH t v,v⟫ ≤ K D*norm v^2 :=
  inner_le_mul_norm_sq_of_ae $ (multiplier_ae _ v).mono fun _ hx ↦ hx ▸ curvature_upper D ..

abbrev boundary := boundaryOperator $ scaledCutoff _ D.ℓ_pos
abbrev negativeBound := effectiveNegativeBound D.Be D.Bc D.r
theorem negativeBound_nonneg : 0 ≤ negativeBound D :=
  add_nonneg D.Be_nonneg $ mul_nonneg (mul_nonneg boundaryLocalizationC2_nonneg D.Bc_nonneg) $ pow_nonneg D.r_nonneg 3

open EulerMeanCurlTensor EulerMeanVectorIdentities EulerMeanCurlIntegration EulerMeanCutoffCurl EulerMeanGradientTest EulerSpatialCutoffs in
theorem boundary_lower z (hz : z ∈ solenoidalSpace) :
    -D.negativeBound*norm z^2 ≤ ⟪multiplier D.M0.field z,z⟫ + D.L*⟪D.boundary z,z⟫ := by
  have hell := D.ℓ_pos
  set s : Set Space := ball 0 (D.ℓ⁻¹*r D)
  erw [← adjoint_inner_right _ (weakPotential _ z), real_inner_self_eq_norm_sq]
  set χ := scaledCutoff D.ℓ hell
  have hi := integrable_norm_sq_L2 z
  have his := hi.indicator (s := s) measurableSet_ball
  have hloc : localL2Energy s z ≤ boundaryLocalizationC1 * ‖weakPotential χ z‖^2 + boundaryLocalizationC2 * r D^3 * norm z^2 := by
    let w := curlTensor $ weakPotential χ z
    unfold boundaryLocalizationC1 boundaryLocalizationC2
    nlinarith [weakHarmonic_scaled_smallBall_energy (z-w) _ (inv_pos.mpr hell) (fun φ hc hs hsupport ↦ by
      erw [← l2_test_pairing _ $ laplacianTest ⟨φ, hs, hc⟩, inner_sub_left, sub_eq_zero, ← neg_inj, ← solenoidal_curlcurl_pairing z hz, ← homogeneous_curl_pairing, weakPotential, adjoint_inner_left, cutoffCurl_on_test]
      simp [testValue, testCurl, curlTest]
      congr 3 with y
      by_cases hy : y ∈ tsupport (vectorCurl φ)
      · simp [show χ y = 1 from outerCutoff_one _ $ by
          have := hsupport $ vectorCurl_support φ hy
          simp [norm_smul, abs_of_pos hell] at this ⊢
          field_simp at this
          linarith]
      · simp [image_eq_zero_of_notMem_tsupport hy]) _ D.r_nonneg D.r_le_quarter, localL2Energy_le_of_decomposition s z w, parallelogram_law_with_norm ℝ z w, mul_nonneg weakHarmonicSmallBallConstant_nonneg $ pow_nonneg D.r_nonneg 3, mul_le_of_le_one_right weakHarmonicSmallBallConstant_nonneg (pow_le_one₀ (n := 3) D.r_nonneg (by linarith [r_le_quarter D])), mul_self_le_mul_self (norm_nonneg w) (show norm w ≤ 6 * ‖weakPotential χ z‖ by
      have h (G : GradientTensor) i j k := le_trans (le_trans ((coordinateInsertion i j).norm_compLp_le _) $ mul_le_of_le_one_left (norm_nonneg _) $ (coordinateInsertion i j).opNorm_le_bound zero_le_one fun v ↦ by simpa [coordinateInsertion, norm_smul] using PiLp.norm_apply_le v j) $ PiLp.norm_apply_le G k
      simp [w, curlTensor, -sum_sub_distrib]
      refine le_of_le_of_eq (norm_sum_le_of_le _ fun i _ ↦ norm_sub_le_of_le (h ..) $ h ..) ?_
      simp
      ring)]
  unfold negativeBound effectiveNegativeBound
  rw [L2.inner_def]
  refine (add_le_add_left (integral_mono_ae ((hi.const_mul (-Be D)).sub $ his.const_mul D.Bc) (L2.integrable_inner _ z) ?_) _).trans' ?_
  · filter_upwards [multiplier_ae D.M0.field z] with x hx
    simp [hx, indicator, s, lt_inv_mul_iff₀ hell, ← norm_smul_of_nonneg hell.le]
    split_ifs with h
    · nlinarith [core_lower D x h $ z x, D.Be_nonneg]
    · linarith [exterior_lower D x (le_of_not_gt h) $ z x]
  simp only [integral_sub' (hi.const_mul _) $ his.const_mul _, integral_const_mul, integral_norm_sq_L2]
  rw [integral_indicator measurableSet_ball, ← localL2Energy]
  nlinarith [D.Bc_nonneg, D.L_lower]

def coordinateSolver  :=
  fixedMeanSolver _ _ _ _ _ _ _ _ _ D.opInv_left D.opF_time _ _ D.K_nonneg D.negativeBound_nonneg
    D.opInv_initial D.opCurvature_upper D.boundary_lower $ by
      unfold negativeBound effectiveNegativeBound
      linear_combination D.small

theorem fixedCoercivity_pos : 0 < sourceFixedCoercivity D.F D.F₁ D.opInv := by
  apply EulerTransverseFixedSpaceInverse.fixedCoercivity_pos _ D.T_nn
  apply meanFrameCoercivity_pos

theorem fixed_coercive v :
    sourceFixedCoercivity D.F D.F₁ D.opInv * norm v^2 ≤
      ⟪fixedMeanOperator D.T_nn D.opF D.opF1 D.opH (multiplier D.M0.field) D.boundary D.L v, v⟫ :=
  fixedOperator_coercive _ _ _ _ (fixedMean_lower _ _ _ _ _ D.opInv_left D.opF_time) (robin_form _ _ _ _ D.K_nonneg D.opCurvature_upper _ _ D.negativeBound_nonneg (by unfold negativeBound effectiveNegativeBound; linear_combination D.small) $ fixedMean_boundary D.opInv_left D.opF_time D.opInv_initial D.boundary_lower ·) v

abbrev frameLower := meanFrameCoercivity _ D.opInv
theorem frameLower_pos : 0 < frameLower D := meanFrameCoercivity_pos _ _
theorem frame_lower : ∀ t v, frameLower D*norm v^2 ≤ ‖solenoidalFrame D.opF t v‖^2 :=
  solenoidalFrame_lower _ _ _ D.opInv_left

theorem opF_orbit : ContDiff ℝ ∞ (translatePath · D.opF) := by
  simp [translatePath_operatorPath, operatorPathTranslation_contDiff]

theorem opF1_orbit : ContDiff ℝ ∞ (translatePath · D.opF1) := by
  simp [translatePath_operatorPath, operatorPathTranslation_contDiff]

theorem orbits : ContDiff ℝ ∞ (translatePath · D.opH) ∧ ContDiff ℝ ∞ (translateOperator · $ multiplier D.M0.field) ∧ ContDiff ℝ ∞ (translateOperator · D.boundary) := by
  simp [translatePath_operatorPath, translateOperator_multiplier, translateOperator_boundary, operatorPathTranslation_contDiff]
  exact ⟨(multiplier.comp $ ContinuousMap.evalCLM ℝ ()).contDiff.comp D.M0.path.translation_contDiff, .clm_comp (cutoffCurl_contDiff _) $ weakPotential_contDiff _⟩

open EulerTransverseFixedStrong in
theorem coordinate_weak g : Weak _ D.T_nn (solenoidalFrame D.opF) (solenoidalFrame D.opF1) D.opH (coordinateSolver D g) g := by
  intro v hv
  simp [zeroTraceDerivatives] at hv
  simpa [coordinateSolver, transportedOperator_inner, meanOperator_inner, initialTrace_productDerivative, solenoidalFrame_hasDerivWithinAt _ D.opF_time, hv] using fixedMeanSolver_full (hF := D.opF_time) (v := v) ..

theorem opF2_eq t : operatorPath _ D.F₂.field t = -(opH D t).comp (opF D t) := by
  ext u : 2
  filter_upwards [multiplier_ae .., multiplier_ae .., multiplier_ae .., Lp.coeFn_neg (_ : L2)] with x hc ha hb hn
  erw [hc, hn, Pi.neg_apply, ha, hb, second_equation D]

def clamp (t : ℝ) : EvolutionInterval D.T := projIcc _ _ D.T_nn t
@[simp] theorem clamp_coe (t : EvolutionInterval D.T) : clamp D t = t := projIcc_val ..
variable (z : Domain)
def inverseFrame := D.FInv (D.clamp z.1) z.2.1
def strain := D.M (D.clamp z.1) z.2.1

end Data
open Data
structure EvenData (D : Data) : Prop where
  frame : ∀ t x, D.F t (-x) = D.F t x
  frameDerivative : ∀ t x, F₁ D t (-x) = F₁ D t x
  curvature : ∀ t x, H D t (-x) = H D t x
  initialStrain : ∀ x, M0 D (-x) = M0 D x

theorem pressureJet_spatial_derivative {p : ScalarField} {t x θ}
    (hp : DifferentiableAt ℝ (fun y ↦ p (t,y)) (x,θ)) :
    (pressureJet p (t,x,θ)).2.comp spatialInjection =
      fderiv ℝ (fun y ↦ p (t,y,θ)) x := by
  erw [(hp.hasFDerivAt.comp x $ hasFDerivAt_prodMk_left (𝕜 := ℝ) x θ).fderiv]
  ext
  apply pressureJet_space

structure Forcing (D : Data) (raw : VectorField) where
  path : IccPath D.T L2
  path_orbit : ContDiff ℝ ∞ (pathTranslation _ · path)
  raw_rep : ∀ (t : EvolutionInterval D.T) x θ, raw (t,x,θ) = pathRepresentative path path_orbit t x

namespace Forcing
variable {D raw} (G : Forcing D raw)

theorem raw_ae t θ :
    path G t =ᵐ[volume] fun x ↦ raw (t,x,θ) :=
  (pathRepresentative_ae ..).trans $ .of_forall fun _ ↦ (raw_rep G ..).symm

include G in
theorem raw_continuous (t : EvolutionInterval D.T) θ :
    Continuous fun x ↦ raw (t,x,θ) :=
  funext (raw_rep G t · θ) ▸ (pathRepresentative_smooth ..).continuous

def lp := pathLp D.T_nn G.path
theorem lp_orbit : ContDiff ℝ ∞ (timeTranslation _ · G.lp) := by
  convert (pathLpOperator D.T_nn).contDiff.comp G.path_orbit using 2
  apply pathLp_map

abbrev coordinateVelocityPath := EulerTransverseFixedEvolution.velocityPath _ D.T_nn _ (solenoidalFrame D.opF1) _ D.frameLower_pos D.frame_lower D.coordinateSolver G.lp
abbrev label  := realPrimitive _ (coordinateSolver D G.lp) 0
abbrev classicalAcceleration := accelerationPath _ _ (solenoidalFrame D.opF1) _ D.frameLower_pos D.frame_lower G.coordinateVelocityPath G.path
abbrev acceleration := meanAcceleration _ D.T_nn _ D.opF1 _ D.frameLower_pos D.frame_lower (coordinateSolver D G.lp) G.lp

theorem coord_eq : (timeSolenoidalTranslation _ · (coordinateSolver D G.lp)) = fun b ↦ coerciveInverse _ D.fixedCoercivity_pos (translatedMeanOperator_coercive _ _ b _ _ D.fixed_coercive) (-(translatedMeanPrimitive _ D.T_nn b D.opF D.opF1).adjoint $ timeTranslation _ b G.lp) := by
  funext b
  refine' symm $ coerciveInverse_intertwine _ _ _ _ _ _ _ _ _ D.fixed_coercive _ (fun _ ↦ fixedMeanOperator_cov _ _ (translation b) ..) (fun _ ↦ fixedMeanPrimitive_cov _ (translation b) ..) ..
  all_goals first | exact fun v ↦ ⟨_, timeSolenoidalTranslation_neg_cancel ..⟩ | intro; rfl | simp [translatePath, EulerMeanSolenoidal.translation_add]

open EulerHilbertCoerciveTransport EulerMeanVariationalOperator EulerTransverseVariationalInverse in
theorem coord_orbit : ContDiff ℝ ∞ (timeSolenoidalTranslation _ · (coordinateSolver D G.lp)) :=
  D.orbits.elim fun h1 ⟨h2, h3⟩ ↦ (congrArg _ G.coord_eq).mpr $ contDiff_coerciveSolution_variable (fun _ ↦ fixedCoercivity_pos D) _ (by
    have := contDiff_productDerivative _ D.T_nn _ _ (contDiff_solenoidalFrame D.opF_orbit) $ contDiff_solenoidalFrame D.opF1_orbit
    have := contDiff_adjoint this
    have := contDiff_timeMultiplier _ D.T_nn _ h1
    unfold fixedMeanOperator transportedOperator fixedMeanDerivative meanOperator dirichletOperator
    fun_prop) ((contDiff_adjoint $ contDiff_fixedMeanPrimitive _ D.opF_orbit D.opF1_orbit).neg.clm_apply G.lp_orbit)

theorem acc_orbit : ContDiff ℝ ∞ (timeSolenoidalTranslation _ · G.acceleration) := by
  simp [meanAcceleration_orbit_eq]
  apply_rules [gramSolution_contDiff, contDiff_solenoidalFrame, forcing_contDiff, opF_orbit, opF1_orbit, lp_orbit, coord_orbit]

theorem coordinatePath_orbit_eq : (coordinatePathTranslation _ · G.coordinateVelocityPath) =
    fun a ↦ reconstruction D.T_nn (timeSolenoidalTranslation _ a (coordinateSolver D G.lp), timeSolenoidalTranslation _ a G.acceleration) := by
  ext1
  exact symm (reconstruction_timeLift ..)

theorem coordinatePath_orbit : ContDiff ℝ ∞ (coordinatePathTranslation _ · G.coordinateVelocityPath) := by
  rw [coordinatePath_orbit_eq]
  apply reconstruction_contDiff
  exact coord_orbit G
  exact acc_orbit G

theorem acc_path_orbit : ContDiff ℝ ∞ (coordinatePathTranslation _ · G.classicalAcceleration) := by
  rw [meanAccelerationPath_orbit_eq]
  apply_rules [acceleration_contDiff, contDiff_solenoidalFrame, opF_orbit, opF1_orbit, coordinatePath_orbit, path_orbit]

abbrev velocityPath := multiplier (solenoidalFrame D.opF) G.coordinateVelocityPath
abbrev derivativePath := multiplier (solenoidalFrame D.opF1) G.coordinateVelocityPath + multiplier (solenoidalFrame D.opF) G.classicalAcceleration
abbrev pressureForcePath := pressurePath D.opF1 _ D.frameLower_pos D.frame_lower G.path G.coordinateVelocityPath

theorem velocityPath_orbit : ContDiff ℝ ∞ (pathTranslation _ · G.velocityPath) :=
  framePathApply_translation_contDiff D.opF_orbit G.coordinatePath_orbit

theorem derivativePath_orbit : ContDiff ℝ ∞ (pathTranslation _ · G.derivativePath) := by
  simpa using (framePathApply_translation_contDiff D.opF1_orbit G.coordinatePath_orbit).add $ framePathApply_translation_contDiff D.opF_orbit G.acc_path_orbit

theorem pressureForcePath_orbit : ContDiff ℝ ∞ (pathTranslation _ · G.pressureForcePath) := by
  simpa using (G.path_orbit.sub $ framePathApply_translation_contDiff D.opF_orbit G.acc_path_orbit).sub
      $ .const_smul 2 $ framePathApply_translation_contDiff D.opF1_orbit G.coordinatePath_orbit

theorem velocityPath_time t :
    HasDerivWithinAt (extendPath D.T_nn G.velocityPath) (derivativePath G t) (Icc 0 D.T) t := by
  apply_rules [multiplier_hasDerivWithinAt, solenoidalFrame_hasDerivWithinAt, opF_time, EulerTransverseFixedEvolution.velocityPath_hasDerivWithinAt (hS := coordinate_weak D), operatorPath_hasDerivWithinAt, derivative_time, T_pos]
  simp [solenoidalFrame, opF2_eq D, comp_assoc]

theorem pressureForcePath_gradient t : (opF D t).adjoint (pressureForcePath G t) ∈ EulerMeanSolenoidal.gradientSpace := by
  let p := pressureForcePath G t
  suffices (solenoidalFrame D.opF t).adjoint p = 0 by
    simp [solenoidalFrame, Submodule.adjoint_subtypeL] at this
    exact Submodule.orthogonal_orthogonal gradientSpace ▸ this
  rw [show p = _ from sub_right_comm .., map_sub]
  exact sub_eq_zero_of_eq $ symm $ gram_inverse_apply _ (frame_lower D t) _

def vector : VectorField := fun z ↦ pathRepresentative _ G.velocityPath_orbit (clamp D z.1) z.2.1
def vectorDerivative : VectorField := fun z ↦ pathRepresentative _ G.derivativePath_orbit (clamp D z.1) z.2.1
def scalar : ScalarField := fun z ↦
  pressureScalar _ D.F _ G.pressureForcePath_orbit (clamp D z.1) z.2.1

theorem vector_spatial_smooth t : ContDiff ℝ ∞ (fun y ↦ vector G (t,y)) :=
  (pathRepresentative_smooth _ _ _ $ clamp D t).comp contDiff_fst

theorem scalar_spatial_smooth t : ContDiff ℝ ∞ (fun y ↦ scalar G (t,y)) :=
  (pressureScalar_spec _ G.pressureForcePath_gradient $ clamp D t).1.comp contDiff_fst

def smul (c : ℝ) : Forcing D $ c • raw :=
  ⟨c • path G, by simpa using G.path_orbit.const_smul c, fun t x θ ↦
    congrFun (representative_unique ((raw_continuous G t θ).const_smul c) $
      (Lp.coeFn_smul _ _).trans $ (raw_ae G t θ).const_smul c).symm x⟩

theorem inverse_vector_divergence (t : EvolutionInterval D.T) x θ :
    divergence (fun y ↦ inverseFrame D (t,y,θ) $ vector G (t,y,θ)) x = 0 := by
  choose f hf hu using exists_smooth_representative _ $ G.coordinatePath_orbit.continuousLinearMap_comp $ solenoidalSpace.subtypeL.comp $ ContinuousMap.evalCLM ℝ t
  have := pathRepresentative_smooth
  simp [inverseFrame, vector]
  convert solenoidal_representative_divergence ?_ hf hu x using 2
  apply Measure.eq_of_ae_eq (.trans ?_ hu) _ hf.continuous
  filter_upwards [pathRepresentative_ae .., multiplier_ae ..] with y hB hM
  exact hB ▸ hM ▸ congrArg (· y) (opInv_left D t _)
  fun_prop
  simp

theorem initial_vector_ae θ :
    (fun x ↦ vector G (0,x,θ)) =ᵐ[volume]
      (L D • boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos) (label G : L2) : L2) := by
  let t0 : EvolutionInterval D.T := ⟨0, le_rfl, T_nn D⟩
  have hF0 v : opF D t0 v = v := by simpa [opInv_initial D, t0] using opInv_left D t0 v
  have := solenoidalFrame_hasDerivWithinAt _ D.opF_time
  simpa [vector, clamp, t0, solenoidalFrame, hF0,
    (EulerTransverseFixedEvolution.velocityPath_initial _ _ _ _ _ _ _ D.coordinateSolver _ this _ (solenoidalFrame_hasDerivWithinAt _ $ operatorPath_hasDerivWithinAt _ _ $ derivative_time D) (by simp [solenoidalFrame, opF2_eq D, comp_assoc]) D.T_pos _ (fun _ _ ↦ fixedMeanSolver_full ..) _).trans $ EulerTransverseStrongAlgebra.inverse_momentum_identity _ _ _ _ (L D • ⟨boundary D G.label, boundaryOperator_solenoidal _ _⟩) _ $ (congrArg _ $ initialTrace_productDerivative _ _ _ _ this _).trans $ by
      simp [solenoidalFrame, hF0, show opF1 D _ = _ from congrArg multiplier $ BoundedContinuousFunction.ext D.derivative_initial]
      rfl] using (pathRepresentative_ae _ G.velocityPath_orbit t0).symm

theorem initial_vector_support θ :
    tsupport (fun x ↦ vector G (0,x,θ)) ⊆ {x | ‖D.ℓ • x‖ ≤ 2} :=
  .trans (closure_minimal (Function.support_subset_iff'.2 $ Measure.eqOn_open_of_ae_eq ((initial_vector_ae G θ).restrict.trans $ (mem_supportedSpace_iff _ _).1 $ Submodule.smul_mem _ _ $ cutoffCurl_supported _ _) (isClosed_tsupport _).isOpen_compl ((vector_spatial_smooth G 0).continuous.comp_continuousOn $ by fun_prop) continuousOn_const) $ isClosed_tsupport _) $ scaledCutoff_support ..
-- Expose the forcing through its representative rather than through a
-- definitional equality of its underlying path with the mean multiplier.
@[irreducible] def multiply (A : SmoothCoefficientPath (EvolutionInterval D.T) $ CLEnd Space) :
    Forcing D fun z ↦ A (clamp D z.1) z.2.1 $ raw z :=
  let p := multiplier (operatorPath _ A.field) G.path
  ⟨p, by
    convert contDiff_apply _ (operatorPathTranslation_contDiff _ A) G.path_orbit using 2
    ext1
    exact multiplier_translation .., fun t x θ ↦ congrFun (representative_unique
    ((A _).continuous.clm_apply $ raw_continuous G t θ) $
    (multiplier_ae _ _).trans $ (raw_ae G t θ).mono fun _ ↦ by simp +contextual).symm x⟩

theorem jet_equation (t : EvolutionInterval D.T) x θ :
    linearPart (strain D (t,x,θ)) (slicedJet (EvolutionInterval D.T) G.vector (t,x,θ))+
      slowPressure (inverseFrame D (t,x,θ)) (pressureJet G.scalar (t,x,θ)) =
        raw (t,x,θ) := by
  dsimp [linearPart, slowPressure]
  rw [slicedJet_time_eq _ _ _ (vectorDerivative G (t,x,θ)) (uniqueDiffOn_Icc D.T_pos _ t.2) ?_,
    pressureJet_spatial_derivative $ (scalar_spatial_smooth G t).differentiable nofun _]
  simp [slicedJet, vector, vectorDerivative, scalar, strain, inverseFrame, raw_rep G]
  rw [← gradient, (pressureScalar_spec _ G.pressureForcePath_gradient t).2,
    ← comp_apply, ← adjoint_comp, show _ ∘L FInv D t x = 1 from ext (inverse_right D t x), adjoint_one, one_apply_eq_self]
  have heq : path G t = derivativePath G t + multiplier (M D t) (velocityPath G t) + pressureForcePath G t := by
    have hMF v : opF1 D t v = multiplier (M D t) (opF D t v) := Lp.ext $ by
      filter_upwards [multiplier_ae .., multiplier_ae .., multiplier_ae ..] with x hc ha hb
      erw [hc, ha, hb, strain_equation D]
    simp [classicalAcceleration, solenoidalFrame, ← hMF]
    module
  have := pathRepresentative_smooth
  revert x
  refine' congrFun (representative_unique ..).symm
  fun_prop
  filter_upwards [pathRepresentative_ae .., pathRepresentative_ae .., pathRepresentative_ae .., multiplier_ae .., Lp.coeFn_add (E := Space) .., Lp.coeFn_add (E := Space) ..] with y h1 h2 h3 hm hs hs2
  rw [heq, hs2, Pi.add_apply, hs, Pi.add_apply, hm, h1, h2, h3]
  simp [vector, vectorDerivative]
  have hsm f (hf : ContDiff ℝ ∞ (pathTranslation D.T · f)) : CylinderOrbitSmooth (iccMap _ ordinaryLift f) := by
    convert (hf.comp contDiff_fst).continuousLinearMap_comp (iccMap _ ordinaryLift) using 2
    ext1
    apply embedding_translate
  convert pointField_hasDerivWithinAt
      (hsm _ G.velocityPath_orbit) (hsm _ G.derivativePath_orbit)
      (ordinaryLift.hasFDerivAt.comp_hasDerivWithinAt _ $ velocityPath_time G ·) t (x, 0) using 2
  all_goals try rfl
  all_goals
    exact (pointEvaluation_ordinary ..).symm.trans $ congrArg _ $ value_injective $ by
      simp
      rfl

theorem scalar_angle_jet t x θ :
    (pressureJet G.scalar (t,x,θ)).2 angleDirection = 0 := by
  erw [pressureJet_angle, ((scalar_spatial_smooth G t).differentiable nofun _).hasFDerivAt.comp (x,θ) (hasFDerivAt_fst.prodMk $ hasFDerivAt_const 0 _) |>.fderiv]
  simp
  exact map_zero _

def ofOrbitPath (p : IccPath D.T L2)
    hp
    (heq : ∀ (t : EvolutionInterval D.T) x θ,
      raw (t,x,θ) = representative _ (pathTranslation_evaluation_contDiff _ p hp t) x) :
    Forcing D raw :=
  .mk p hp heq

def vectorForcing : Forcing D G.vector :=
  ofOrbitPath _ G.velocityPath_orbit $ by simp [vector, pathRepresentative]

def vectorDerivativeForcing : Forcing D G.vectorDerivative :=
  ofOrbitPath _ G.derivativePath_orbit $ by simp [vectorDerivative, pathRepresentative]

def pressureForce : VectorField := fun z ↦
  pathRepresentative _ G.pressureForcePath_orbit (clamp D z.1) z.2.1

def pressureForceForcing : Forcing D G.pressureForce :=
  ofOrbitPath _ G.pressureForcePath_orbit $ by simp [pressureForce, pathRepresentative]

end Forcing

def meanSolve (D : Data) (raw : VectorField) : VectorField × ScalarField := by
  classical exact if h : Nonempty $ Forcing D raw then ((Classical.choice h).vector, (Classical.choice h).scalar) else (0,0)

theorem meanSolve_of_admissible D {raw} (h : Nonempty $ Forcing D raw) :
    meanSolve D raw = ((Classical.choice h).vector, (Classical.choice h).scalar) :=
  dite_eq_left h

structure SobolevData (D : Data) (ι : Type*) [Fintype ι] (q R) where
  (Rc M CF CF₁ CH CM Cf : ℝ)
  radius_lower : 1024 ≤ Rc
  inverse_cost_lower : 1 ≤ M
  CF_nonneg : 0 ≤ CF
  CF₁_nonneg : 0 ≤ CF₁
  CH_nonneg : 0 ≤ CH
  CM_nonneg : 0 ≤ CM
  Cf_nonneg : 0 ≤ Cf
  operator_budget :
    sobolevInverseCost (sourceFixedCoercivity D.F D.F₁ D.opInv)⁻¹
      (operatorBlockAmplitude ι q D.T Rc CF CF₁ CH CM scaledBoundaryOperatorAmplitude D.L) q *
      operatorBlockAmplitude ι q D.T Rc CF CF₁ CH CM scaledBoundaryOperatorAmplitude D.L ≤ M
  forcing_budget :
    sobolevInverseCost (sourceFixedCoercivity D.F D.F₁ D.opInv)⁻¹
      (operatorBlockAmplitude ι q D.T Rc CF CF₁ CH CM scaledBoundaryOperatorAmplitude D.L) q *
      forcingBlockAmplitude ι q D.T Rc CF CF₁ Cf ≤ M
  radius_budget : 2*M*(sobolevCoefficientRadius ι Rc+1) ≤ R
  acceleration_budget :
    2*gramBlockCost ι q D.frameLower Rc CF
      (accelerationBlockAmplitude ι q Rc CF CF₁ Cf 1)*(sobolevCoefficientRadius ι Rc+1) ≤ R
  continuous_acceleration_budget :
    2*gramBlockCost ι q D.frameLower Rc CF
      (accelerationBlockAmplitude ι q Rc CF CF₁ Cf $ traceCost D.T)*
      (sobolevCoefficientRadius ι Rc+1) ≤ R
  frame_bound : HasUniformSpatialMajorant (fun t ↦ (D.F t : Space → CLEnd Space)) Rc CF
  frame_derivative_bound : HasUniformSpatialMajorant (fun t ↦ (F₁ D t : Space → CLEnd Space)) Rc CF₁
  curvature_bound : HasUniformSpatialMajorant (fun t ↦ (D.H t : Space → CLEnd Space)) Rc CH
  initial_strain_bound : HasDerivativeMajorant (D.M0.field : Space → CLEnd Space) Rc CM 0

namespace SobolevData

variable {D q R} (E : SobolevData D ι q R)

def velocityAmplitude :=
  3*sobolevCoefficientAmplitude ι q E.Rc E.CF*traceCost D.T

def derivativeAmplitude :=
  3*(sobolevCoefficientAmplitude ι q E.Rc E.CF₁*traceCost D.T+
    sobolevCoefficientAmplitude ι q E.Rc E.CF)

def pressureAmplitude :=
  E.Cf+3*sobolevCoefficientAmplitude ι q E.Rc E.CF+
    6*sobolevCoefficientAmplitude ι q E.Rc E.CF₁*traceCost D.T

end SobolevData

omit [CompleteSpace E] in
/-- Block bound of the H¹ reconstruction of a pair of time paths with unit block envelopes. -/
theorem reconstruction_block_le (directions : ι → F) q {T} (hT : 0 < T) {p v : F → TimeLp T E} (hp : ContDiff ℝ ∞ p) (hv : ContDiff ℝ ∞ v) {R} d
    (hbp : ∀ n x, block directions q p n x ≤ 1*majorant R d n) (hbv : ∀ n x, block directions q v n x ≤ majorant R d n) n x :
    block directions q (fun y ↦ reconstruction hT.le (p y,v y)) n x ≤ traceCost T*majorant R d n := by
  grw [block_linear_pair_le directions q (reconstruction ..) _ _ (fun p r ↦ norm_add_le_of_le (le_of_opNorm_le _ (valuePart_norm_le T hT) p) $ le_of_opNorm_le _ (derivativePart_norm_le T hT) r) p v hp hv, hbp, hbv]
  unfold traceCost
  linarith

open EulerHilbertCoerciveTransport EulerMeanVariationalOperator EulerTransverseVariationalInverse EulerTimeLpAccelerationSobolev EulerContinuousAccelerationSobolev SobolevData in
theorem _root_.EulerMeanSourceTimeSobolev.source_time_block_bounds (directions : ι → Space)
    (hd : ∀ i, ‖directions i‖ ≤ 1) {q R D raw}
    (G : Forcing D raw) (E : SobolevData D ι q R) d
    (hfb : ∀ n a, block directions q (timeTranslation _ · G.lp) n a ≤ Cf E*majorant R d n)
    (hfCb : ∀ n a, block directions q (pathTranslation _ · G.path) n a ≤ Cf E*majorant R d n) :
    (∀ n a, block directions q (pathTranslation _ · G.velocityPath) n a ≤ velocityAmplitude E*majorant R (d+2) n) ∧
    (∀ n a, block directions q (pathTranslation _ · G.derivativePath) n a ≤ derivativeAmplitude E*majorant R (d+3) n) ∧
    (∀ n a, block directions q (pathTranslation _ · G.pressureForcePath) n a ≤ pressureAmplitude E*majorant R (d+3) n) := by
  cases E
  rename_i Rc M CF CF1 CH CM Cf hRc hM hCF hCF1 hCH hCM hCf hMC hMD hR hstrong hstrongC hFb hF1b hHb hMb
  refine (fun ⟨hH, hM0, hA⟩ hT hFr hF1r hCA hvc hRc0 hfl hlp hpo ↦ ?_) D.orbits D.T_nn D.opF_orbit D.opF1_orbit scaledBoundaryOperatorAmplitude_nonneg G.coordinatePath_orbit (by linarith : 0 ≤ Rc) (translatedFrame_lower _ D.frame_lower) G.lp_orbit G.path_orbit
  have sfb {f} (hf : ContDiff ℝ ∞ f) {R A d} (hb : HasDerivativeMajorant (P := Space) f R A d) := contraction_bound (L := ((compL ℝ solenoidalSpace L2 L2).flip solenoidalSpace.subtypeL).compLeftContinuous ℝ $ EvolutionInterval D.T) (opNorm_le_bound _ zero_le_one fun F ↦ (one_mul _).trans_ge $ solenoidalFrame_norm_le D.T F) hf hb
  have hrc := sobolevCoefficientRadius_nonneg (ι := ι) Rc hRc0
  have hRcR : sobolevCoefficientRadius ι Rc ≤ R := by nlinarith
  have sh {X : _ → Space → _} {C e e'} (h : ∀ k b, X k b ≤ C*majorant R e k) (hC : 0 ≤ C := by positivity) (he : e ≤ e' := by omega) k b :=
    le_trans (h k b) $ mul_le_mul_of_nonneg_left (majorant_mono_shift R (by nlinarith) e e' k he) hC
  have hQ := contDiff_solenoidalFrame hFr
  have hQ1 := contDiff_solenoidalFrame hF1r
  have hQb := sfb hFr fun n ↦ by simpa [translatePath_operatorPath] using norm_iteratedFDeriv_operatorPathTranslation_le _ _ (by
                                      unfold majorant
                                      positivity) $ hFb n
  have hQ1b := sfb hF1r fun n ↦ by simpa [translatePath_operatorPath] using norm_iteratedFDeriv_operatorPathTranslation_le _ _ (by
                                      unfold majorant
                                      positivity) $ hF1b n
  have fpb {F} (hQ : ContDiff ℝ ∞ (solenoidalFrame $ translatePath · F)) {C v Cv} (hC : 0 ≤ C) (hb : HasDerivativeMajorant _ Rc C 0) (hv : ContDiff ℝ ∞ (coordinatePathTranslation D.T · v)) d (hCv : 0 ≤ Cv) (hvb : ∀ n a, _ ≤ Cv*majorant R d n) :=
    (framePathApply_translation v).symm ▸ block_clm_apply_gevrey (contDiff_multiplier hQ) hv hrc hRcR (sobolevCoefficientAmplitude_nonneg q Rc C hRc0 hC) hCv (coefficientBlock_of_tensor_bound hd (contDiff_multiplier hQ) hRc0 hC $ multiplier_bound hQ hb) hvb
  have hD := contDiff_productDerivative _ hT _ _ hQ hQ1
  have hHC := contDiff_timeMultiplier _ hT _ hH
  have hDb := productDerivative_bound hT hQ hQ1 hQb hQ1b
  have := contDiff_adjoint hD
  have hJ0 := contDiff_fixedMeanPrimitive hT hFr hF1r
  have hOb n x := le_trans (by
      refine' clm_comp_bound this _ hRc0 _ _ (adjoint_bound hD hDb) (clm_comp_bound _ hD hRc0 _ _ (add_bound _ _ (sub_bound contDiff_const _ (const_bound hRc0 norm_id_le)
        $ linear_bound_of_le (norm_compL_apply_le (primitiveTimeLp hT).adjoint) _ $ linear_bound_of_le (norm_compL_flip_apply_le (primitiveTimeLp hT)) hHC $ timeMultiplier_bound hT hH fun n ↦ by simpa [translatePath_operatorPath] using norm_iteratedFDeriv_operatorPathTranslation_le _ _ (by unfold majorant; positivity) $ hHb n)
        $ linear_bound_of_le (norm_compL_apply_le (initialTrace hT).adjoint) _
          $ linear_bound_of_le (norm_compL_flip_apply_le (initialTrace hT)) _
            $ add_bound hM0 (hA.const_smul D.L) (fun n ↦ by simp only [translateOperator_multiplier]; exact fun a ↦ ((multiplier.comp $ ContinuousMap.evalCLM ℝ ()).norm_iteratedFDeriv_comp_left D.M0.path.translation_contDiff.contDiffAt
                $ by simp).trans $ (mul_le_of_le_one_left (norm_nonneg _) $ opNorm_le_bound _ zero_le_one fun f ↦
                  (EulerLiftedPressure.coefficientOperator_norm_le ..).trans $ by simpa using f.norm_coe_le_norm ()).trans $
                  D.M0.path.norm_iteratedFDeriv_translation_le n _ (by unfold majorant; positivity) (fun _ ↦ hMb n) a)
              $ linear_bound_of_le (opNorm_lsmul_apply_le D.L) hA fun n a ↦ le_trans (by simpa [translateOperator_boundary] using scaledBoundaryOperator_gevrey _ D.ℓ_pos D.ℓ_le_one n a) $ by unfold majorant; gcongr) hDb) n x
      all_goals first | fun_prop | positivity) $ show _ ≤ operatorAmplitude D.T CF CF1 CH CM scaledBoundaryOperatorAmplitude D.L * majorant Rc 0 n by
      simp [operatorAmplitude, ← mul_assoc, ← sq]
      have := majorant_nonneg Rc hRc0 0 n
      grw [primitiveTimeLp_norm_le, initialTrace_norm_le]
      simp (disch := positivity) only [Real.sq_sqrt]
      linarith
  have hJ := (contDiff_adjoint hJ0).neg
  have hvb := by
    refine' G.coord_eq.symm ▸ fun n a ↦ le_of_le_of_eq (block_inverse_gevrey_at _ _ _ _ _ _ (G.coord_eq ▸ G.coord_orbit) (hJ.clm_apply hlp) (fun a ↦ operator_inverse_apply ..) _ (inverse_operator_apply _ _ D.fixedCoercivity_pos $ translatedMeanOperator_coercive _ hT a _ _ D.fixed_coercive) _ _ _ hM hMC hMD hrc hR (coerciveInverse_norm_le ..) (baseSize_of_tensor_bound ..) (fun j ↦ coefficientBlock_of_tensor_bound ..) _ (block_clm_apply_gevrey hJ hlp hrc hRcR _ hCf (coefficientBlock_of_tensor_bound hd hJ hRc0 _ $ neg_bound $ adjoint_bound hJ0 $ linear_bound_of_le (le_trans (norm_compL_apply_le _) $ primitive_norm_le_time _ hT) hD hDb) hfb · a) n) (one_mul _).symm
    all_goals intros
              first | assumption | apply hd | positivity | delta operatorAmplitude sobolevCoefficientAmplitude
                                                           positivity
                    | unfold fixedMeanOperator transportedOperator fixedMeanDerivative meanOperator dirichletOperator
                      fun_prop
  have htrace := traceCost_nonneg _ hT
  have hvcb := G.coordinatePath_orbit_eq.symm ▸ reconstruction_block_le directions q D.T_pos G.coord_orbit G.acc_orbit (d+2)
      (sh hvb) (by
        simpa [meanAcceleration_orbit_eq] using solution_block_bound directions hd q _ _ _ _ D.frameLower_pos hfl hQ hQ1
          _ _ _ _ _ _ hRc0 hRcR hCF hCF1 hCf zero_le_one hstrong hQb hQ1b _ hT hlp G.coord_orbit
          (sh hfb) hvb)
  have hA := framePathApply_translation_contDiff hFr G.acc_path_orbit
  have hV := framePathApply_translation_contDiff hF1r hvc
  have h1 := fpb hQ1 hCF1 hQ1b hvc (d+3) htrace $ sh hvcb
  have h2 := fpb hQ hCF hQb G.acc_path_orbit (d+3) zero_le_one $ by
    simpa [meanAccelerationPath_orbit_eq] using acceleration_block_bound directions hd q _ _ _ _ D.frameLower_pos hfl hQ hQ1
      _ _ _ _ _ _ hRc0 hRcR hCF hCF1 hCf htrace hstrongC hQb hQ1b _ _ _ hvc hpo
      (sh hfCb) hvcb
  simp only [map_add, map_sub, map_smul, derivativeAmplitude, pressureAmplitude]
  exact ⟨fpb hQ hCF hQb hvc _ htrace hvcb, fun n a ↦ le_trans (block_add_le hV hA n a) $ by linarith [h1 n a, h2 n a], fun n a ↦ le_of_le_of_eq (block_sub_gevrey (hpo.sub hA) (hV.const_smul 2)
    (block_sub_gevrey hpo hA (sh hfCb) h2)
    (block_smul_gevrey hV h1) n a) $ by
      rw [abs_two]
      ring⟩
end EulerMeanPacketProvider
end

open EulerTimeLpGramSobolev EulerGramNaturality EulerTimeLpAccelerationForcing EulerContinuousAccelerationGevrey EulerMeanVariationalInverse EulerMeanScalarPressure

section
open Filter
-- Merged_FixedEndpointStrong
section
open Set EulerTimeH1ContinuousDerivative EulerInitialTimePrimitive EulerTransverseEndpointEnergy EulerTransverseFixedEndpoint EulerTransverseEndpointParameter EulerTransverseForwardInverse EulerTransverseFixedEvolution
section
variable {T} {hT : 0 ≤ T} {Q Q₁ : IccPath T (CLM U E)} {H : IccPath T (CLEnd E)} {c} (hc : 0 < c) (hQ : ∀ t v, c * norm v ^ 2 ≤ ‖Q t v‖ ^ 2) (hd : IccPath.HasDerivative hT Q Q₁) {K} (hK : 0 ≤ K) (hH : ∀ t v, ⟪H t v, v⟫ ≤ K * norm v ^ 2) (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2) {Q2 : IccPath T (CLM U E)} (hTpos : 0 < T) (hd1 : IccPath.HasDerivative hT Q₁ Q2) (hframe : ∀ t, Q2 t = -(H t).comp (Q t))
variable (T Q₁) in
omit [CompleteSpace U] [CompleteSpace E] in
def EulerFixedEndpointForcing.affineForcing  :=
  (2 : ℝ) • (multiplier Q₁).comp
    ((const ℝ $ EvolutionInterval T).comp $ T⁻¹ • ContinuousLinearMap.id ℝ U)

open EulerFixedEndpointForcing
namespace EulerTransverseEndpointCoordinates
def coordinateSlope  :=
  (constantFieldOperator hT).comp (T⁻¹ • ContinuousLinearMap.id ℝ U) -
    (zeroTraceDerivatives hT).subtypeL.comp
      (fixedEndpointCorrection hc hQ hd hK hH hsmall $ affineTrial hT Q Q₁)

theorem coordinateSlope_product ξ :
    initialProductDerivative hT Q Q₁
      (coordinateSlope hc hQ hd hK hH hsmall ξ) =
        fixedEndpointDerivative hc hQ hd hK hH hsmall
          (affineTrial hT Q Q₁) ξ := by
  simp [coordinateSlope, fixedEndpointDerivative, affineTrial]
  simp [initialProductDerivative, initialPrimitiveTimeLp_eq_primitive_of_trace_zero, zeroTraceDerivatives]
  rfl

def continuousCoordinateVelocity  :=
  (valuePart hT).comp (coordinateSlope hc hQ hd hK hH hsmall) +
    (derivativePart T hT).comp ((timeMultiplier hT $ generator T Q Q₁ c hc hQ).comp
      $ coordinateSlope hc hQ hd hK hH hsmall)
def historyVelocity  :=
  (multiplier Q).comp $ continuousCoordinateVelocity hc hQ hd hK hH hsmall

open EulerTimeWeakDerivative EulerTimeH1PointwiseBounds
include hd hd1 hframe
include hTpos
/-- The weak endpoint slope is the affine slope minus the zero-trace forced correction.
Its reconstruction uses the same continuous velocity and acceleration as that correction. -/
theorem forced_reconstruction Y :
    let f := affineForcing T Q₁ Y
    let S := velocityLp hc hQ hd hK hH hsmall
    let s := coordinateSlope hc hQ hd hK hH hsmall Y
    let u := continuousCoordinateVelocity hc hQ hd hK hH hsmall Y
    (s : ℝ → U) =ᵐ[timeMeasure T] extendPath hT u ∧
    u = ContinuousMap.const (EvolutionInterval T) (T⁻¹ • Y) - velocityPath T hT Q Q₁ c hc hQ S (pathLp hT f) ∧
    multiplier (generator T Q Q₁ c hc hQ) u = -classicalAcceleration T hT Q Q₁ c hc hQ S f := by
  intro f S s u
  let y := T⁻¹ • Y
  let g := ContinuousMap.const (EvolutionInterval T) y
  let pf := pathLp hT f
  let B := generator T Q Q₁ c hc hQ
  let w := g - velocityPath T hT Q Q₁ c hc hQ S pf
  have hs : s = constantFieldOperator hT y - S pf := by
    refine congrArg (constantFieldOperator hT y - ·) $ congrArg Subtype.val ?_
    apply fixedFrameSolver_unique
    intro e
    erw [← fixedFrameOperator_inner, ← fixedFrame_energy .., fixedEndpointCorrection_equation,
      show affineTrial hT Q Q₁ Y = pathLp hT (multiplier Q₁ (integral T hT g) + multiplier Q g) by
        erw [pathLp_add, pathLp_timePathApply, pathLp_timePathApply, ← initialPrimitive_pathLp]
        rfl,
      energy_pair_of_jacobi hd hd1 hframe 0
      (integral_initial ..) (integral_hasDerivWithinAt T hT g) (fun _ ↦ hasDerivWithinAt_const ..)
      $ fixedFrameDerivative_trace_zero .., map_zero, add_zero]
    rfl
    all_goals assumption
  rcases velocityLp_h1 T hT Q _ c hc hQ S H hd _ hd1 hframe hTpos (by apply velocityLp_weak) pf with ⟨v', hv, hrep', hder'⟩
  have hrep : s =ᵐ[timeMeasure T] extendPath hT w := by
    refine hs ▸ (Lp.coeFn_sub ..).trans $ ((constantFieldOperator_ae ..).sub hrep').trans $ ae_restrict_of_forall_mem measurableSet_Icc fun t hm ↦ ?_
    simp [extendPath, projIcc_of_mem hT hm, ← reconstruction_eq_path T hTpos _ _ v' hv hrep' hder' ⟨t, hm⟩]
    rfl
  have hg : multiplier B w = -classicalAcceleration T hT Q Q₁ c hc hQ S f := by
    ext
    simp +zetaDelta [generator, classicalAcceleration, affineForcing, adjointPath, pathLpOperator_apply, pathLp_smul]
    module
  rcases h1_of_hasDerivWithinAt T hT _ (multiplier B w) fun t ↦
    ((velocityPath_hasDerivWithinAt T hT Q _ c hc hQ S H hd _ hd1 hframe hTpos (by apply velocityLp_weak) f t).const_sub y).congr_deriv $ hg ▸ rfl with ⟨hac, hder⟩
  refine (?_ : u = w) ▸ ⟨hrep, rfl, hg⟩
  ext t
  refine (reconstruction_eq_path T hTpos s _ _ hac hrep ?_ t).trans $ congrArg w $ projIcc_val hT t
  filter_upwards [timeMultiplier_ae T hT B s, hrep, hder] with r hr hv hd
  erw [hr, hv]
  exact hd
end EulerTransverseEndpointCoordinates

namespace EulerFixedEndpointClassical
open EulerTransverseEndpointCoordinates
def displacement  :=
  (initialPrimitive hT).comp $ coordinateSlope hc hQ hd hK hH hsmall

def acceleration  :=
  (multiplier $ generator T Q Q₁ c hc hQ).comp
    $ continuousCoordinateVelocity hc hQ hd hK hH hsmall

theorem displacement_initial Y :
    displacement hc hQ hd hK hH hsmall Y ⟨0,le_rfl,hT⟩ = 0 :=
  initialPrimitive_initial T hT _

theorem projected_equation Y t :
    gram (Q t) (acceleration hc hQ hd hK hH hsmall Y t) =
      (Q t).adjoint ((-2 : ℝ) • Q₁ t
        (continuousCoordinateVelocity hc hQ hd hK hH hsmall Y t)) := by
  simp [acceleration, generator]
  exact gram_inverse_apply _ (hQ t) _

include hTpos
theorem displacement_terminal Y :
    displacement hc hQ hd hK hH hsmall Y ⟨T,hT,le_rfl⟩ = Y := by
  simp [displacement, coordinateSlope, initialPrimitive_constantFieldOperator, ne_of_gt hTpos, -initialPrimitive_apply]
  rw [initialPrimitive_eq_terminal_sub]
  simp [zeroTraceDerivatives]

variable {hc hQ hd hK hH hsmall}
include hd1 hframe
theorem displacement_hasDerivWithinAt Y t :
    HasDerivWithinAt (extendPath hT $ displacement hc hQ hd hK hH hsmall Y)
      (continuousCoordinateVelocity hc hQ hd hK hH hsmall Y t)
      (EvolutionInterval T) t := by
  rw [displacement, comp_apply, Lp.ext $ (forced_reconstruction ..).1.trans (pathLp_ae ..).symm, initialPrimitive_pathLp]
  apply integral_hasDerivWithinAt
  all_goals assumption

theorem velocity_hasDerivWithinAt Y t :
    HasDerivWithinAt
      (extendPath hT $ continuousCoordinateVelocity hc hQ hd hK hH hsmall Y)
      (acceleration hc hQ hd hK hH hsmall Y t) (EvolutionInterval T) t := by
  erw [(forced_reconstruction ..).2.2, (forced_reconstruction ..).2.1]
  apply HasDerivWithinAt.const_sub
  apply velocityPath_hasDerivWithinAt
  all_goals first | assumption | apply velocityLp_weak

theorem unique Y {z v a : IccPath T U}
    (hz : IccPath.HasDerivative hT z v) (hv : IccPath.HasDerivative hT v a)
    (hz0 : z ⟨0,le_rfl,hT⟩ = 0) (hzT : z ⟨T,hT,le_rfl⟩ = Y)
    (heq : ∀ t, gram (Q t) (a t) = (Q t).adjoint ((-2 : ℝ) • Q₁ t (v t))) :
    v = continuousCoordinateVelocity hc hQ hd hK hH hsmall Y := by
  let z0 := z - displacement hc hQ hd hK hH hsmall Y
  let v0 := v - continuousCoordinateVelocity hc hQ hd hK hH hsmall Y
  have hz' : IccPath.HasDerivative hT z0 v0 := (hz · |>.sub $ displacement_hasDerivWithinAt hTpos hd1 hframe ..)
  let u := pathLp hT $ multiplier Q₁ z0 + multiplier Q v0
  have hinit : initialPrimitive hT u = _ := primitive_eq_path T hT _ _ (multiplier_hasDerivWithinAt hT · (hd _) $ hz' _) $ by simp [z0, hz0, displacement_initial]
  have htrace : initialTrace hT u = 0 := by
    simpa [hinit, z0, hzT, displacement_terminal, hTpos] using initialPrimitive_eq_terminal_sub T hT u ⟨T,hT,le_rfl⟩
  have hpu : multiplier Q z0 = 0 := by
    have := energyOperator_coercive T hT H K hK hH hsmall u
    rw [energy_pair_of_jacobi hd hd1 hframe (a - _) (by simp [z0, hz0, displacement_initial]) hz' (hv · |>.sub $ velocity_hasDerivWithinAt hTpos hd1 hframe ..) htrace,
      ← initialPrimitiveTimeLp_eq_primitive_of_trace_zero T hT u htrace, L2.inner_def, integral_eq_zero_of_ae] at this
    · exact hinit ▸ norm_eq_zero.mp (by nlinarith [norm_nonneg u]) ▸ map_zero _
    filter_upwards [pathLp_ae (E := E) .., pathLp_ae (E := E) ..] with r hq hpt
    rcases projected_equation hc hQ hd hK hH hsmall Y with hp
    simp only [gram, comp_apply] at *
    erw [hq, hpt, hinit]
    simp [extendPath, ← adjoint_inner_left, v0, heq, hp, smul_sub]
  exact eq_of_sub_eq_zero $ ContinuousMap.ext fun t ↦ (uniqueDiffOn_Icc hTpos _ t.2).eq_deriv _ ((ContinuousMap.ext fun t ↦ by
    simpa [frameLeftInverse_apply] using congrArg (frameLeftInverse hc $ hQ t) $ DFunLike.congr_fun hpu t : z0 = 0) ▸ hz' t) $ hasDerivWithinAt_const ..
end EulerFixedEndpointClassical

end
namespace EulerCylinderDirichlet
namespace Coefficients

variable {T : ℝ} (D : Coefficients T U E)

def secondCoefficient  :=
  -pathCompositionMap D.H D.Q

def frame  := fullPathMap D.Q
def frameDerivative  := fullPathMap D.Q₁
def hessian  := fullPathMap D.H

section
omit [CompleteSpace U]
theorem frame_derivative t :
    HasDerivWithinAt (extendPath D.time_pos.le D.frame)
      (frameDerivative D t) (EvolutionInterval T) t :=
  fullPath_hasDerivWithinAt T _ _ _ D.derivative t

omit [CompleteSpace E]
theorem frame_lower t u :
    lower D*norm u^2 ≤ ‖frame D t u‖^2 :=
  mul_norm_sq_le_of_ae $ (fullOperatorMap_ae ..).mono fun _ hx ↦ hx ▸ lower_bound D ..

theorem frame_equation t :
    fullPathMap D.secondCoefficient t = -(hessian D t).comp (frame D t) := by
  ext u : 2
  filter_upwards [fullOperatorMap_ae (secondCoefficient D t) u, Lp.coeFn_neg $ hessian D t _, fullOperatorMap_ae (H D t) _, fullOperatorMap_ae (Q D t) u] with x h1 h2 h3 h4
  erw [h1, h2, Pi.neg_apply, h3, h4]
  rfl

theorem hessian_upper t u :
    ⟪hessian D t u,u⟫ ≤ potential D*norm u^2 :=
  inner_le_mul_norm_sq_of_ae $ (fullOperatorMap_ae ..).mono fun _ hx ↦ hx ▸ potential_bound D ..
end

/-- Apply an operator built from the same lifted frame, potential and coercivity data. -/
abbrev withFixedFrame {F : Type*}
    (build : ∀ (Q _ : C(Icc 0 T, CylinderL2 U →L[ℝ] CylinderL2 E)) c,
      0 < c → (∀ t v, c * norm v^2 ≤ ‖Q t v‖^2) → (TimeLp T (CylinderL2 E) →L[ℝ] TimeLp T (CylinderL2 U)) → F) : F :=
  build _ D.frameDerivative _ D.lower_pos D.frame_lower $ velocityLp D.lower_pos D.frame_lower D.frame_derivative
    D.potential_nonneg D.hessian_upper D.small

def velocityPath  :=
  withFixedFrame D (EulerTransverseFixedEvolution.velocityPath T D.time_nn)

def accelerationPath (f : CylinderTimePath T E) : CylinderTimePath T U :=
  withFixedFrame D (classicalAcceleration T D.time_nn) f

section
variable (f : CylinderTimePath T E)
def physicalVelocity  :=
  multiplier D.frame (velocityPath D $ pathLp D.time_nn f)

def physicalDerivative  :=
  multiplier D.frameDerivative (velocityPath D $ pathLp D.time_nn f) +
    multiplier D.frame (accelerationPath D f)

theorem velocity_hasDerivWithinAt t :
    HasDerivWithinAt (extendPath D.time_nn $ velocityPath D $ pathLp D.time_nn f)
      (accelerationPath D f t) (Icc 0 T) t := by
  apply velocityPath_hasDerivWithinAt
  exact frame_derivative D
  exact fullPath_hasDerivWithinAt T _ _ D.secondCoefficient D.second_derivative
  exact frame_equation D
  exact time_pos D
  apply velocityLp_weak

theorem projected_equation t :
    gram (frame D t) (accelerationPath D f t) =
      (frame D t).adjoint (f t-(2 : ℝ) • frameDerivative D t
        (velocityPath D (pathLp D.time_nn f) t)) :=
  gram_inverse_apply _ (frame_lower D t) _
end
open EulerFixedEndpointForcing
def endpointForcing  :=
  affineForcing T D.frameDerivative

/-- Correct the affine path by the same zero-trace forced solution used for a source. -/
def endpointCoordinate  :=
  T⁻¹ • const ℝ (EvolutionInterval T) -
    D.velocityPath.comp ((pathLpOperator D.time_nn).comp D.endpointForcing)

variable (Y : CylinderL2 U)
theorem endpointCoordinate_eq_forced :
    endpointCoordinate D Y = ContinuousMap.const (EvolutionInterval T) (T⁻¹ • Y)-
      velocityPath D (pathLp D.time_nn $ endpointForcing D Y) := rfl

def endpointAcceleration  :=
  -((withFixedFrame D $ classicalAcceleration T D.time_nn).comp
    D.endpointForcing)

theorem endpointAcceleration_eq_forced :
    endpointAcceleration D Y = -accelerationPath D (endpointForcing D Y) := rfl

def endpointVelocity  :=
  (multiplier D.frame).comp D.endpointCoordinate

def endpointDerivative :=
  (multiplier D.frameDerivative).comp D.endpointCoordinate +
    (multiplier D.frame).comp D.endpointAcceleration

theorem endpointCoordinate_hasDerivWithinAt t :
    HasDerivWithinAt (extendPath D.time_nn $ endpointCoordinate D Y)
      (endpointAcceleration D Y t) (EvolutionInterval T) t :=
  (velocity_hasDerivWithinAt D (endpointForcing D Y) t).const_sub $ T⁻¹ • Y

open EulerTransverseFixedSobolev EulerFixedEvolutionSobolev EulerTimeLpAccelerationSobolev EulerContinuousAccelerationSobolev EulerTimeLpBoundedMap EulerHilbertCoerciveTransport EulerTransverseVariationalInverse

def shifted a := { D with
  Q := translateCoefficientPath D.Q a
  Q₁ := translateCoefficientPath D.Q₁ a
  H := translateCoefficientPath D.H a
  lower_bound t _ := lower_bound D t _
  derivative t ht _ := derivative D t ht _
  second_derivative t ht _ := second_derivative D t ht _
  potential_bound t _ := potential_bound D t _ }

variable {hT : 0 ≤ T} {M : CLEnd U} {N : CLEnd E} {Q R : IccPath T (CLM U E)} (A : CLEnd (CylinderL2 U)) (B : CLEnd (CylinderL2 E))
abbrev HistoryEigenspaces
    (k : ℝ) :=
    (∀ f : CylinderTimePath T E, (∀ t, B (f t) = k • f t) → ∀ t,
      A (velocityPath D (pathLp D.time_nn f) t) = k • velocityPath D (pathLp D.time_nn f) t ∧
      B (physicalVelocity D f t) = k • physicalVelocity D f t) ∧
    (∀ Y, A Y = k • Y → ∀ t, A (endpointCoordinate D Y t) = k • endpointCoordinate D Y t ∧
      B (endpointVelocity D Y t) = k • endpointVelocity D Y t)

theorem intertwine_all (G : Coefficients T U E)
    (hQ : ∀ t u, frame G t (A u) = B (frame D t u))
    (hQ1 : ∀ t u, frameDerivative G t (A u) = B (frameDerivative D t u))
    (hb : ∀ t u, fullOperatorMap (adjointMap (G.Q t)) (B u) = A (fullOperatorMap (adjointMap (D.Q t)) u))
    (hb1 : ∀ t u, fullOperatorMap (adjointMap (Q₁ G t)) (B u) = A (fullOperatorMap (adjointMap (Q₁ D t)) u))
    (hH : ∀ t u, hessian G t (B u) = B (hessian D t u)) :
    (∀ f t, let g := B.compLeftContinuous ℝ _ f
      velocityPath G (pathLp G.time_nn g) t = A (velocityPath D (pathLp D.time_nn f) t) ∧
      accelerationPath G g t = A (accelerationPath D f t)) ∧ (D = G → ∀ k, HistoryEigenspaces D A B k) := by
  rcases D.time_nn with hT
  have hv f s : velocityPath G (pathLp hT $ B.compLeftContinuous ℝ _ f) s = A (velocityPath D (pathLp hT f) s) := by
    have hRQ : (∀ t v, frame D t (adjoint A v) = adjoint B (frame G t v)) ∧ ∀ t v, frameDerivative D t (adjoint A v) = adjoint B (frameDerivative G t v) := by
      constructor
      all_goals exact fun _ _ ↦ ext_inner_right ℝ fun _ ↦ by
                  simp [← adjoint_inner_right]
                  erw [fullOperatorMap_adjoint, fullOperatorMap_adjoint]
                  simp only [← hb, ← hb1]
    have z (M : CLEnd (CylinderL2 U)) (w : zeroTraceDerivatives hT) : timeLift T M w ∈ zeroTraceDerivatives hT := (initialTrace_timeLift ..).trans $ map_zero M ▸ congrArg M w.2
    have hvlp : timeLift T A (withFixedFrame D (fun _ _ _ _ _ S ↦ S) (pathLp hT f)) = withFixedFrame G (fun _ _ _ _ _ S ↦ S) (timeLift T B (pathLp hT f)) :=
      congrArg Subtype.val $ fixedFrameSolver_unique _ _ _ _ _ _ G.lower_pos G.frame_lower G.frame_derivative _ G.potential_nonneg G.hessian_upper G.small _ ⟨_, z A _⟩ fun v ↦ by
        rcases fixedFrameSolver_weak _ _ _ _ _ _ D.lower_pos D.frame_lower D.frame_derivative _ D.potential_nonneg D.hessian_upper D.small (pathLp hT f) ⟨_, z A.adjoint v⟩ with hw
        simp [fixedFramePrimitive, fixedFrameDerivative, productDerivative, primitiveTimeLp_timeLift, tm hRQ.1, tm hRQ.2, tm hQ, tm hQ1, tm hH, ← map_add] at hw ⊢
        simpa only [← timeLift_adjoint, adjoint_inner_right] using hw
    rw [← pathLp_map]
    exact (congrArg₂ (fun a b ↦ reconstruction hT (a, b) s) hvlp.symm $ by
      show accelerationLp _ G.frame G.frameDerivative _ G.lower_pos G.frame_lower _ (timeLift T B _) = _
      simp only [accelerationLp, comp_apply, sub_apply, smul_apply, id_apply, ← hvlp]
      exact acceleration_intertwines _ _ D.lower_pos (by simpa [gramOperator, adjoint_inner_left] using gramOperator_coercive T hT _ _ D.frame_lower) G.lower_pos (by simpa [gramOperator, adjoint_inner_left] using gramOperator_coercive T hT _ _ G.frame_lower) (tm hQ) (tm hQ1)
        (fun _ ↦ ext_inner_right ℝ fun _ ↦ by simp [← adjoint_inner_right, timeLift_adjoint, tm hRQ.1])).trans $ DFunLike.congr_fun (reconstruction_timeLift ..) s
  refine ⟨fun f t ↦ ⟨hv f t, (uniqueDiffOn_Icc G.time_pos t t.2).eq_deriv _ (velocity_hasDerivWithinAt G _ t) $ (A.hasFDerivAt.comp_hasDerivWithinAt _ $ velocity_hasDerivWithinAt D f t).congr_of_mem (fun _ _ ↦ hv f _) t.2⟩, ?_⟩
  rintro rfl k
  have solve f (hf : B.compLeftContinuous ℝ _ f = k • f) t := by
    simpa [hf, pathLp_smul] using symm $ hv f t
  refine ⟨fun f hf ↦ by simp [physicalVelocity, ← hQ, solve f $ ContinuousMap.ext hf], fun Y hY t ↦ ?_⟩
  simp [endpointVelocity, ← hQ, endpointCoordinate_eq_forced, hY, solve (endpointForcing D Y) $ ContinuousMap.ext fun t ↦ show B _ = _ by
    simp [endpointForcing, affineForcing, ← hQ1, hY]
    module]
  constructor
  all_goals module

theorem translate_intertwine f :
    (fun a : LiftTangent ↦ velocityPath (shifted D a.1) (pathLp D.time_nn $ pathTranslate a f)) =
      (pathTranslate · $ velocityPath D $ pathLp D.time_nn f) ∧
    (fun a : LiftTangent ↦ accelerationPath (shifted D a.1) (pathTranslate a f)) =
      (pathTranslate · $ accelerationPath D f) := by
  simp only [funext_iff, ContinuousMap.ext_iff, ← forall_and, pathTranslate_apply, ← LinearIsometry.coe_toContinuousLinearMap]
  intro
  refine' (intertwine_all ..).1 f
  all_goals intro
  rotate_left 2
  iterate 2 apply fullOperator_translation _ $ adjointMap _
  all_goals apply fullOperator_translation

theorem history_average : HistoryEigenspaces D average average 0 := by
  apply (intertwine_all ..).2 rfl
  all_goals
    intros
    exact symm (average_fullOperator ..)

section

section
variable (hQ : CoefficientOrbitSmooth D.Q) (hQ1 : CoefficientOrbitSmooth D.Q₁) (hH : CoefficientOrbitSmooth D.H) (f : CylinderTimePath T E) (hf : CylinderOrbitSmooth f)
include hQ hQ1 hH hf
theorem translatedPaths_contDiff :
    ContDiff ℝ ∞ (pathTranslate · $ velocityPath D $ pathLp D.time_nn f) ∧
      ContDiff ℝ ∞ (pathTranslate · $ accelerationPath D f) ∧
      ContDiff ℝ ∞ (pathTranslate · $ physicalVelocity D f) := by
  rcases op_cd hQ with hq
  rcases op_cd hQ1 with hq1
  let S (a : LiftTangent) := shifted D a.1
  have hL a := frame_lower (S a)
  rcases D.time_nn with hT
  rcases D.lower_pos with hc
  rcases hf.continuousLinearMap_comp $ pathLpOperator hT with hp
  rcases contDiff_fixedFrameDerivative T hT _ _ hq hq1 with hD
  have := contDiff_adjoint hD
  have := contDiff_timeMultiplier T hT _ $ op_cd hH
  rcases ContDiff.continuousLinearMap_comp (Submodule.subtypeL _) $ contDiff_coerciveSolution_variable (fun _ ↦ by
      unfold fixedCoercivity transportCost
      positivity) (fun a ↦ fixedFrameOperator_coercive T hT _ _ _ _ hc (hL a) (S a).frame_derivative _ D.potential_nonneg (S a).hessian_upper D.small) (by
      unfold fixedFrameOperator transportedOperator dirichletOperator
      fun_prop) $ (contDiff_adjoint $ hD.continuousLinearMap_comp (compL ℝ _ _ _ $ primitiveTimeLp hT)).neg.clm_apply hp with hs
  rcases reconstruction_contDiff T hT hs $ gramSolution_contDiff T hT _ _ hc hL hq $ forcing_contDiff hT (Q1 := (S · |>.frameDerivative)) hq hq1 hp hs with hv
  rcases translate_intertwine D f with ⟨h1, h2⟩
  exact ⟨h1 ▸ hv, h2 ▸ acceleration_contDiff T _ _ _ hc hL _ _ hq hq1 hv hf, product_orbit_contDiff _ hQ $ h1 ▸ hv⟩

theorem velocityPath_orbit_contDiff :
    ContDiff ℝ ∞ (pathTranslate · $ velocityPath D $ pathLp D.time_nn f) :=
  (translatedPaths_contDiff D hQ hQ1 hH f hf).1

theorem accelerationPath_orbit_contDiff :
    ContDiff ℝ ∞ (pathTranslate · $ accelerationPath D f) :=
  (translatedPaths_contDiff D hQ hQ1 hH f hf).2.1

end

variable (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ) (hQ : CoefficientOrbitSmooth D.Q) (hQ₁ : CoefficientOrbitSmooth D.Q₁) (hH : CoefficientOrbitSmooth D.H) {Rc C₀ C₁ CH Cf R : ℝ} (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf) (hbQ : HasDerivativeMajorant (translateCoefficientPath D.Q) Rc C₀ 0) (hbQ₁ : HasDerivativeMajorant (translateCoefficientPath D.Q₁) Rc C₁ 0) (hbH : HasDerivativeMajorant (translateCoefficientPath D.H) Rc CH 0) (hRweak : 2*blockCost ι q T Rc C₀ C₁ CH D.lower Cf*(sobolevCoefficientRadius ι Rc+1) ≤ R) (hRstrong : 2*gramBlockCost ι q D.lower Rc C₀ (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf 1)*(sobolevCoefficientRadius ι Rc+1) ≤ R) (hT1 : T ≤ 1)

include hdir hQ hQ₁ hH hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hRweak hRstrong hT1
theorem continuousVelocity_block_bound (f : CylinderTimePath T E) (hf : CylinderOrbitSmooth f)
    d (hfb : ∀ n, block directions q (pathTranslate · f) n 0 ≤ Cf*majorant R d n)
    n a :
    block directions q (pathTranslate · (velocityPath D $ pathLp D.time_nn f)) n a ≤
      traceCost T*majorant R (d+2) n := by
  rcases D.time_nn with hT
  rcases weak_radius_bounds _ hT hRc hC₀ hC₁ hCH hCf hRweak with ⟨hR1, hRcR⟩
  let S (b : LiftTangent) := shifted D b.1
  let Q b := frame $ S b
  let Q1 b := frameDerivative $ S b
  rcases D.lower_pos with hc
  have hLower b := frame_lower $ S b
  have hbQ : HasDerivativeMajorant Q _ _ 0 := fun k _ ↦ clm_fst_jet_bound hQ _ fullPathMap_norm $ hbQ k
  have hb1 : HasDerivativeMajorant Q1 _ _ 0 := fun k _ ↦ clm_fst_jet_bound hQ₁ _ fullPathMap_norm $ hbQ₁ k
  rcases op_cd hQ with hQ
  rcases op_cd hQ₁ with hq1
  rcases (pathLpOperator hT).contDiff.comp hf with hflp
  have hflpb k y :=
    le_trans (le_of_le_of_eq (block_comp_le hf $ le_trans (pathLpOperator_norm_sqrt T hT) $
      Real.sqrt_le_one.2 hT1) $ one_mul _) $ le_of_eq_of_le (path_block_constant directions q f hf k y) $ hfb k
  have hco z := fixedFrameOperator_coercive _ _ _ _ _ _ hc (hLower z) (S z).frame_derivative _ D.potential_nonneg (S z).hessian_upper D.small
  rcases contDiff_fixedFrameDerivative T hT Q Q1 hQ hq1 with hFD
  let I := primitiveTimeLp (E := CylinderL2 E) hT
  rcases (contDiff_adjoint $ (contDiff_const (c := I)).clm_comp hFD).neg with hJ_cd
  rcases contDiff_timeMultiplier T hT (hessian ∘ S) $ op_cd hH with hM
  rcases (contDiff_const (c := adjoint I)).clm_comp $ hM.clm_comp $ contDiff_const (c := I) with hP
  rcases (contDiff_const (c := 1)).sub hP with hA
  rcases (contDiff_adjoint hFD).clm_comp $ hA.clm_comp hFD with hAcd
  rcases hJ_cd.clm_apply hflp with hJf
  rcases contDiff_coerciveSolution_variable (fun _ ↦ by
      unfold fixedCoercivity transportCost
      positivity) hco hAcd hJf with hsol_cd
  rcases (Submodule.subtypeL _).contDiff.comp hsol_cd with hv_cd
  have hbD : HasDerivativeMajorant (fun y ↦ fixedFrameDerivative hT (Q y) $ Q1 y) _ _ 0 :=
    contraction_bound (le_trans (norm_compL_flip_apply_le _) $ Submodule.norm_subtypeL_le _) (contDiff_productDerivative T hT Q Q1 hQ hq1)
      $ productDerivative_bound hT hQ hq1 hbQ hb1
  have hvb k y := by
    refine' le_trans (block_comp_le hsol_cd $ Submodule.norm_subtypeL_le _)
      $ mul_le_mul_of_nonneg_left (
      inverse_block_gevrey_of_tensor directions hdir q hAcd hsol_cd hJf
        (fun z ↦ operator_inverse_apply ..)
        _ (inverse_operator_apply _ _ _ $ hco ·)
        Rc R hRc _ _
        (fun z ↦ le_trans (coerciveInverse_norm_le ..) $ inv_fixedCoercivity_le T hT _ _ _ hc $ by
          have := hbQ 0 z
          rcases hb1 0 z with h2
          simp [majorant] at this h2
          unfold transportCost transportCeiling
          gcongr)
        (fun n x ↦ le_trans (clm_comp_bound (contDiff_adjoint hFD) (hA.clm_comp hFD) hRc _ _ (adjoint_bound hFD hbD) (clm_comp_bound hA hFD hRc _ _ (sub_bound contDiff_const hP (const_bound hRc norm_id_le)
            $ linear_bound_of_le (norm_compL_apply_le I.adjoint) (hM.clm_comp contDiff_const) $ linear_bound_of_le (norm_compL_flip_apply_le I) hM $ timeMultiplier_bound hT (op_cd hH) fun k _ ↦ clm_fst_jet_bound hH _ fullPathMap_norm $ hbH k) hbD) n x) $ by
              unfold formCost derivativeCost
              grw [adjoint.norm_map, primitive_norm_le_time T hT, primitive_norm_le_time T hT]
              ring_nf
              rfl
              all_goals apply majorant_nonneg _ hRc) hRweak d
        (block_clm_apply_gevrey hJ_cd hflp (sobolevCoefficientRadius_nonneg Rc hRc) hRcR _ hCf
          (coefficientBlock_of_tensor_bound hdir hJ_cd hRc _
            $ neg_bound $ adjoint_bound (contDiff_const.clm_comp hFD)
              $ linear_bound_of_le (le_trans (norm_compL_apply_le _) $ primitive_norm_le_time T hT) hFD hbD) hflpb) k y) zero_le_one
    all_goals first | positivity | assumption | intros
                                                delta formCost forcingBlockAmplitude sobolevCoefficientAmplitude sobolevCoefficientRadius derivativeCost fixedCoercivity transportCost
                                                positivity
  exact (translate_intertwine D f).1 ▸ EulerMeanPacketProvider.reconstruction_block_le directions q D.time_pos hv_cd (gramSolution_contDiff T hT _ _ hc hLower hQ $ forcing_contDiff hT hQ hq1 hflp hv_cd) _
    (fun k y ↦ by grw [hvb, majorant_mono_shift R hR1 _ _ k le_self_add])
      (solution_block_bound directions hdir q T Q Q1 _ hc hLower hQ hq1
        _ _ _ _ _ _ hRc hRcR hC₀ hC₁ hCf zero_le_one hRstrong hbQ hb1 _ hT hflp hv_cd
        (fun m z ↦ by grw [hflpb, majorant_mono_shift R hR1 d _ m le_self_add])
        hvb) n a

theorem accelerationPath_block_bound (hRuniform : 2*gramBlockCost ι q D.lower Rc C₀ (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf $ traceCost T)*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    {f} (hf : CylinderOrbitSmooth f)
    d (hfb : ∀ n, block directions q (pathTranslate · f) n 0 ≤ Cf*majorant R d n)
    n a :
    block directions q (pathTranslate · $ accelerationPath D f) n a ≤ majorant R (d+3) n := by
  rcases weak_radius_bounds _ D.time_nn hRc hC₀ hC₁ hCH hCf hRweak with ⟨hR1, hRcR⟩
  rcases translate_intertwine D f with ⟨h1, h2⟩
  exact h2 ▸ acceleration_block_bound directions hdir q T _ _
    _ D.lower_pos _ (op_cd hQ) (op_cd hQ₁)
    _ _ _ _ _ _ hRc hRcR hC₀ hC₁ hCf (traceCost_nonneg T D.time_nn) hRuniform
    (fun k _ ↦ clm_fst_jet_bound hQ _ fullPathMap_norm $ hbQ k)
    (fun k _ ↦ clm_fst_jet_bound hQ₁ _ fullPathMap_norm $ hbQ₁ k) _
    _ _ (h1 ▸ by solve_by_elim [velocityPath_orbit_contDiff]) hf
    (fun k b ↦ by grw [path_block_constant directions q f hf, hfb, majorant_mono_shift R hR1 d _ k le_self_add])
    (h1 ▸ by
      apply continuousVelocity_block_bound
      rotate_left 9
      all_goals assumption) n a

end

variable (S : Set Space) (hS : MeasurableSet S) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem history_cutoff : HistoryEigenspaces D (spatialCutoff S hS) (spatialCutoff S hS) 1 := by
  apply (intertwine_all ..).2 rfl
  all_goals
    intro _ u
    ext1
    refine (fullOperatorMap_ae ..).trans $ .trans ?_ ((fullOperatorMap_ae ..).symm.indicator.trans (cutoff_ae ..).symm)
    filter_upwards [cutoff_ae _ u] with x hi
    erw [hi]
    unfold indicator
    aesop

end EulerCylinderDirichlet.Coefficients
end
-- Merged_CylinderEndpointEquation
section

open EulerCylinderRetractRepresentative EulerTransverseEndpointCoordinates EulerTransverseNormalResidual EulerFixedEndpointForcing
namespace EulerCylinderDirichlet.Coefficients
variable {T : ℝ}
section
variable (D : Coefficients T U E)

variable (x : Space)
section
variable (t : EvolutionInterval T)
omit [CompleteSpace U] [CompleteSpace E]
theorem labelFrame_second_derivative :
    HasDerivWithinAt (extendPath D.time_nn $ labelFrameDerivative D x)
      (pathEvaluation x D.secondCoefficient t) (EvolutionInterval T) t :=
  (second_derivative D t t.2 x).congr_deriv $ by
    simp [extendPath]
    rfl

theorem labelFrame_equation :
    pathEvaluation x D.secondCoefficient t = -((labelHessian D x t).comp $ labelFrame D x t) := rfl

end

def labelCoordinate  :=
  continuousCoordinateVelocity D.lower_pos (labelFrame_lower D x) (labelFrame_derivative D x) D.potential_nonneg (labelHessian_upper D x) D.small

def labelVelocity  :=
  historyVelocity D.lower_pos (labelFrame_lower D x) (labelFrame_derivative D x) D.potential_nonneg (labelHessian_upper D x) D.small

theorem endpoint_coordinate_equation_ae Y t :
    ∀ᵐ x ∂liftMeasure,
      gram (Q D t x.1) (endpointAcceleration D Y t x) =
        (Q D t x.1).adjoint ((-2 : ℝ) • Q₁ D t x.1 (endpointCoordinate D Y t x)) := by
  let v := frameDerivative D t $ endpointCoordinate D Y t
  filter_upwards [gram_equation_ae _ (endpointAcceleration D Y t) ((-2 : ℝ) • v) $ by
      show gram (frame D t) _ = (frame D t).adjoint _
      simp [v, endpointCoordinate_eq_forced, endpointAcceleration_eq_forced, projected_equation, endpointForcing, affineForcing]
      module, (Lp.coeFn_smul (-2 : ℝ) v).trans $ (fullOperatorMap_ae _ _).const_smul _]
  simp_all

variable (hQ : CoefficientOrbitSmooth D.Q) (hQ1 : CoefficientOrbitSmooth D.Q₁) (hH : CoefficientOrbitSmooth D.H) (Y : CylinderL2 U) (hY : ContDiff ℝ ∞ (translate · Y))
section
omit [CompleteSpace U] [CompleteSpace E]
include hY
include hQ1
theorem endpointForcing_orbit_contDiff :
    ContDiff ℝ ∞ (pathTranslate · $ endpointForcing D Y) := by
  simp [endpointForcing, affineForcing]
  apply_rules [ContDiff.const_smul, product_orbit_contDiff, constantPath_orbit_contDiff]
end

include hQ hQ1 hH hY

theorem endpointCoordinate_orbit_contDiff :
    ContDiff ℝ ∞ (pathTranslate · $ endpointCoordinate D Y) := by
  simpa [endpointCoordinate_eq_forced] using (endpointConstant_orbit_contDiff Y hY).sub
    $ velocityPath_orbit_contDiff D hQ hQ1 hH _
      $ endpointForcing_orbit_contDiff D hQ1 Y hY

theorem endpointAcceleration_orbit_contDiff :
    ContDiff ℝ ∞ (pathTranslate · $ endpointAcceleration D Y) := by
  simpa [endpointAcceleration_eq_forced] using (accelerationPath_orbit_contDiff D hQ hQ1 hH _
    $ endpointForcing_orbit_contDiff D hQ1 Y hY).neg

end
end EulerCylinderDirichlet.Coefficients
end

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
-- Merged_GevreyPressureEnergy
section
open Nat EulerH6Pressure EulerPacketWeights EulerFiniteMetricEnergy EulerBaseTransportL2 EulerPressureCommutatorWeights Real Fin

variable {N q : ℕ} (I : SobolevWord N) (a : SobolevWord q)
def energyLength := a.1.val+I.1.val
def energyWord : Fin (energyLength I a) → Fin 4 := append a.2 I.2

/-- Read the energy family by taking the appended coordinates of one array. -/
def energyValues {s} q N (hN : N+q ≤ s) :
    CLM (SobolevSpace s) $ SobolevWord N → SobolevWord q → LiftL2 :=
  .pi fun I ↦ .pi fun a ↦ wordOperator ⟨⟨energyLength I a, by
    unfold energyLength
    omega⟩, energyWord I a⟩

variable {s} (N : ℕ) (hN : N+6 ≤ s)
theorem weighted_block_metric_lower (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (K : CLEnd LiftL2) u c (hc : 0 < c)
    (hK : ∀ v, c^2*norm v^2 ≤ ⟪K v,v⟫) :
    (∑ n ∈ range (N+1), a n * blockNorm (toJet u) 6 n) ≤
      (1+√5461/c) * ∑ I : SobolevWord N, a I.1.val * familyMetricNorm K (energyValues 6 N hN u I) := by
  simp (disch := omega) [sum_range, Fintype.sum_sigma, mul_sum, mul_left_comm _ $ a _, blockNorm_wordSum]
  gcongr
  apply ha
  grw [sumNorm, sum_norm_le_card_sqrt_familyNorm, ← le_add_of_nonneg_left zero_le_one, ← familyMetricNorm_lower K _ c hK, card_baseWord_six]
  field_simp
  rfl
  exact sqrt_nonneg _

theorem weightedNorm_truncate r N (hN : N+r ≤ s) ρ u :
    weightedNorm r N ρ (truncateOperator s u) = weightedNorm r N ρ u :=
  sum_congr rfl fun n hn ↦ congrArg _ $ blockNorm_unique _ rfl (by grind) $ by grind

theorem weightedNorm_le q {N M} (hNM : N ≤ M) {r R}
    (hr : 0 ≤ r) (hR : r ≤ R) {u : SobolevSpace s} :
    weightedNorm q N r u ≤ weightedNorm q M R u := by
  unfold weightedNorm weight
  grw [← hR]
  gcongr
  all_goals intros
  exact mul_nonneg (by positivity) $ blockNorm_nonneg ..
  apply blockNorm_nonneg

theorem derivative_block_sum q n (hn : n+q ≤ s)
    u :
    ∑ i : Fin 4, blockNorm (toJet $ derivativeOperator s i u) q n =
      blockNorm (toJet u) q (n+1) := by
  rw [blockNorm_unique (.succ _ (toJet $ derivativeOperator s · u) (derivativeOperator_hasDerivAt · u)) rfl .., blockNorm_succ]
  rfl
  all_goals omega

theorem weightedCoefficient_uniform {A}
    (K : CoefficientJet standardDirection s A)
    N ρ Rc L (hr' : 0 < ρ) (hRc : 0 ≤ Rc) (hsmall : ρ*Rc ≤ 1/2)
    (hL : ∀ r ≤ 6, boundLevel K r ≤ L)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock K 6 l ≤ Rc^l*l !^2) :
    weightedCoefficient K 6 N ρ ≤ 448*L+1 := by
  have := positiveCoefficientSum_bound ρ Rc hr' hRc hsmall N _ hcoeff
  have := sum_le_card_nsmul (range 7) _ _ fun r hr ↦ hL r $ by grind
  norm_num [weightedCoefficient, sum_range_succ', coefficientBlock, weight] at *
  linarith

namespace EulerGevreyCorrectionBound
def sourceConstant (B M : ℝ)  := 1+2*M*(3136*B+1)
def transportConstant B M :=
  5461*baseTransportConstant + 2688*B*(8*M*(5460*lowerProductConstant 3))
def lossConstant M := (4+32*M)*productConstant 3

variable {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
include hB hM
theorem sourceConstant_nonneg : 0 ≤ sourceConstant B M := by
  unfold sourceConstant
  positivity

theorem transportConstant_nonneg : 0 ≤ transportConstant B M := by
  unfold transportConstant
  positivity [baseTransportConstant_nonneg, lowerProductConstant_nonneg 3]

end EulerGevreyCorrectionBound

namespace EulerGevreyMetricEstimate
def energyNorm ρ
    K u :=
  weightedMetricSum ρ (·.1.val) K $ energyValues 6 N hN u

def metricAmplification c := 1+√5461/c

theorem metricAmplification_one_le {c} (hc : 0 < c) : 1 ≤ metricAmplification c :=
  le_add_of_nonneg_right $ by positivity

end EulerGevreyMetricEstimate

-- Merged_PDEMajorantLimit

-- Merged_NonlinearEnergyConstants
namespace EulerNonlinearEnergyConstants

open EulerGevreyCorrectionBound EulerGevreyMetricEstimate
variable (g0 g1 k B M B0 B1 A0 A2 c : ℝ)

def linearCoefficient :=
  (sourceConstant B M*(productConstant 3*B1+A0+2*A2*productConstant 3*B0)+
    transportConstant B M*B0)*metricAmplification c

def quadraticCoefficient :=
  (sourceConstant B M*A2*productConstant 3+transportConstant B M)*(metricAmplification c)^2

def lossCoefficient := lossConstant M*(metricAmplification c)^2

def energyConstant :=
  1+g0+g1+k*sourceConstant B M+k*linearCoefficient B M B0 B1 A0 A2 c+
    k*quadraticCoefficient B M A2 c+k*lossCoefficient M c

variable {g0 g1 k B M B0 B1 A0 A2 c} in
/-- The actual combined energy constant is strictly positive. -/
theorem energyConstant_pos (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hk : 0 ≤ k) (hB : 0 ≤ B) (hM : 0 ≤ M) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hA0 : 0 ≤ A0) (hA2 : 0 ≤ A2) (hc : 0 < c) :
    0 < energyConstant g0 g1 k B M B0 B1 A0 A2 c := by
  unfold energyConstant linearCoefficient quadraticCoefficient lossCoefficient metricAmplification sourceConstant lossConstant
  positivity [transportConstant_nonneg hB hM, productConstant_nonneg 3]

end EulerNonlinearEnergyConstants
end

-- Merged_GevreyStabilityBudget
open Nat Set EulerNonlinearEnergyConstants
namespace EulerCorrectionEnergyData
open EulerH6Pressure EulerGevreyMetricEstimate EulerGevreyGrowthCoefficient EulerLiftedPressure
structure SpatialBudget {q T} (hq : 6 ≤ q+1)
    (D : EulerAllOrderCorrectionData.Data T) (N : ℕ) (R : IccPath T ℝ) where

  (Rc M B B0 B1 A0 A2 residual : ℝ)

  Rc_nonneg : 0 ≤ Rc

  M_one_le : 1 ≤ M

  B_nonneg : 0 ≤ B

  B0_nonneg : 0 ≤ B0

  B1_nonneg : 0 ≤ B1

  A0_nonneg : 0 ≤ A0

  A2_nonneg : 0 ≤ A2

  residual_pos : 0 < residual

  radius_pos : ∀ t, 0 < R t

  inverse_five : ∀ t, (CoefficientJet.restrict (D.metric.jet (q+1) t) 5 $ by omega).pressureConstant D.coercivity ≤ M

  inverse_six : ∀ t, (CoefficientJet.restrict (D.metric.jet (q+1) t) 6 hq).pressureConstant D.coercivity ≤ M

  radius_small : ∀ t, 4*M*(R t*Rc) ≤ 1

  metric_derivatives : ∀ t l, 1 ≤ l → l ≤ N → coefficientBlock (D.metric.jet (q+1) t) 6 l ≤ Rc^l*l !^2

  metric_base : ∀ t r, r ≤ 6 → boundLevel (D.metric.jet (q+1) t) r ≤ B

  background : ∀ t, weightedNorm 6 N (R t) (D.approximation.realization (q+2) t) ≤ B0

  background_derivative : ∀ t, ∑ i : Fin 4, weightedNorm 6 N (R t) (derivativeOperator (q+1) i $ D.approximation.realization (q+2) t) ≤ B1

  linear : ∀ t, weightedCoefficient (D.linear.jet (q+1) t) 6 N (R t) ≤ A0

  quadratic : ∀ t, ∑ i : Fin 3, weightedCoefficient ((D.quadratic i).jet (q+1) t) 6 N (R t) ≤ A2

  residual_bound : ∀ t, weightedNorm 6 N (R t) (D.residual.realization (q+1) t) ≤ residual
  drift : ℝ
  drift_nonneg : 0 ≤ drift
  drift_bound : ∀ t, weightedDriftNorm 6 N (R t)
    (velocityMap $ velocityComponents D.κ D.direction) (D.approximation.realization (q+2) t) ≤ drift

def metricOperatorPath T (K : EvolutionInterval T → SmoothCoefficient)
    (hK : Continuous fun t ↦ (K t).operator) : IccPath T $ CLEnd LiftL2 :=
  ⟨_, hK⟩

/-- The inverse metric and derivative bounds shared by the stability and Gevrey energies. -/
structure MetricBudget T (hT : 0 ≤ T)
    (G : EvolutionInterval T → SmoothCoefficient) where
  metric : EvolutionInterval T → SmoothCoefficient
  continuous : Continuous fun t ↦ (metric t).operator
  derivative : IccPath T $ CLEnd LiftL2
  hasDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt (extendPath hT $ metricOperatorPath T metric continuous)
    (extendPath hT derivative t) t
  c : ℝ
  c_pos : 0 < c
  symmetric : ∀ t x v w, ⟪metric t x v,w⟫ = ⟪v,metric t x w⟫
  coercive : ∀ t x v, c^2*norm v^2 ≤ ⟪metric t x v,v⟫
  inverse : ∀ t x v, metric t x (G t x v) = v
  (bound first time : ℝ)
  first_le : ∀ t, (metric t).firstBound ≤ first
  time_le : ∀ t, ‖derivative t‖ ≤ time
  bound_nonneg : 0 ≤ bound
  first_nonneg : 0 ≤ first
  time_nonneg : 0 ≤ time
  bound_le : ∀ t, (metric t).bound ≤ bound

variable {T hT G} (K : MetricBudget T hT G)
def MetricBudget.operatorPath := metricOperatorPath T K.metric K.continuous

theorem MetricBudget.operator_coercive t v : c K^2*norm v^2 ≤ ⟪operatorPath K t v,v⟫ :=
  coefficientOperator_coercive _ _ (coercive K t) v

def MetricBudget.growth0 B0 :=
  growthBudgetBase K.c K.time K.first + growthBudgetSlope K.c K.first*sobolevEmbeddingConstant 6*B0

def MetricBudget.growth1  :=
  growthBudgetSlope K.c K.first*sobolevEmbeddingConstant 6*metricAmplification K.c

def MetricBudget.multiplier := bound K/c K

theorem MetricBudget.constants_nonneg B0 (hB0 : 0 ≤ B0) :
    0 ≤ growth0 K B0 ∧ 0 ≤ growth1 K ∧ 0 ≤ multiplier K := by
  cases K
  unfold growth0 growth1 multiplier growthBudgetBase growthBudgetSlope metricAmplification
  and_intros
  all_goals positivity [sobolevEmbeddingConstant_nonneg 6]

def combinedConstant {q T} {hq : 6 ≤ q+1} {D N R} (S : SpatialBudget hq D N R) {hT} (K : MetricBudget T hT D.metric.coefficient) :=
  energyConstant (K.growth0 S.B0) K.growth1 K.multiplier
    S.B S.M S.B0 S.B1 S.A0 S.A2 K.c
end EulerCorrectionEnergyData

def EulerGevreyCorrectionSourceBounds.sourceBound B0 B1 A0 A2 residual E DE :=
  productConstant 3*(B0+E)*DE + residual +
    (productConstant 3*B1+A0+2*A2*productConstant 3*B0)*E +
    A2*productConstant 3*E^2

-- Merged_AllOrderCorrectionData
namespace EulerAllOrderCorrectionData

variable {T} (A : FieldTower T)
instance : CoeFun (FieldTower T) fun _ ↦ EvolutionInterval T → CylinderL2 Space := ⟨(·.field)⟩
/-- A compatible family at higher orders determines the value and all restrictions. -/
def FieldTower.ofOrders (order : ℕ → ℕ) (h : ∀ q, q ≤ order q)
    (u : ∀ q, SobPath T $ order q)
    (hu : ∀ q t, value (u q t) = value (u 0 t)) : FieldTower T :=
  ⟨iccMap T (valueOperator $ order 0) $ u 0, fun q ↦ iccMap T (restrictOperator $ h q) $ u q, hu⟩

theorem FieldTower.restrict_realization {p q}
    (h : q ≤ p) t :
    restrictOperator h (realization A p t) = realization A q t :=
  value_injective $ by simp [value_eq A]

variable {S} (A : Data S) {p q} (hq : 6 ≤ q) (hqp : q ≤ p) (t : EvolutionInterval S) (u : SobolevSpace $ p+1)

open EulerQuadraticSource
theorem Data.rawSource_restrict :
    restrictOperator hqp (rawSource A (hq.trans hqp) t u) =
      rawSource A hq t (restrictOperator (succ_le_succ hqp) u) := by
  have hd v i :
      restrictOperator hqp (derivativeOperator p i v) =
        derivativeOperator q i (restrictOperator (succ_le_succ hqp) v) := rfl
  have hC (B : CoefficientTower S) v :
      restrictOperator hqp (coefficientSobolevOperator (B.jet p t) v) =
        coefficientSobolevOperator (B.jet q t) (restrictOperator hqp v) :=
    value_injective $ by simp
  have hP h L hL a b :
      restrictOperator hqp (productHq h L hL a b) =
        productHq hq L hL (restrictOperator hqp a) (restrictOperator hqp b) :=
    value_injective $ by simp; apply scalarProduct_of_value_eq; rfl
  simp [*, rawSource, coefficients, CoefficientTower.operatorPath, transportBilinear_apply, algebraicBilinear_apply,
    FieldTower.restrict_realization, truncateOperator]

theorem Data.source_restrict :
    restrictOperator hqp ((coefficients A $ hq.trans hqp).apply t u) =
      (coefficients A hq).apply t (restrictOperator (succ_le_succ hqp) u) := by
  simp [Coefficients.apply, source, ← rawSource.eq_1, ← rawSource_restrict A hq hqp]
  apply value_injective
  simp [coefficients]

end EulerAllOrderCorrectionData

namespace EulerSourceForwardCoefficient
open EulerHilbertCoerciveGevrey EulerTransverseForwardCoefficientGevrey BoundedContinuousFunction NormedRing EulerInverseRegularity
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {Q : SmoothCoefficientPath K $ CLM U E} (Q₁ : SmoothCoefficientPath K $ CLM U E)
  {c} (hc : 0 < c) (hQ : ∀ t x v, c*norm v^2 ≤ ‖Q t x v‖^2)
  (P : ContinuousMap K $ Space →ᵇ CLM U E) (hP : ∀ t x v, c*norm v^2 ≤ ‖P t x v‖^2)

def gramPath  :=
  pathCompositionMap (pathAdjointMap P) P

def gramPathUnit :=
  ContinuousMap.unitsLift ⟨fun t ↦
    ⟨gramPath P t, ofNormedAddCommGroup (gramInverse hc $ hP t ·) (continuous_iff_continuousAt.2 fun x ↦ by
        simp_rw [gramInverse, coerciveInverse_eq_ringInverse]
        exact (inverse_continuousAt (ContinuousLinearEquiv.equivOfInverse _ _ (inverse_gram_apply hc _) $ gram_inverse_apply hc $ hP t x).toUnit).comp_of_eq (by fun_prop [gram]) rfl) c⁻¹ fun _ ↦ gramInverse_norm ..,
      by
        ext x
        apply gram_inverse_apply hc $ hP t x,
      by
        ext x
        apply inverse_gram_apply hc $ hP t x⟩, Units.isOpenEmbedding_val.continuous_iff.2 (gramPath P).continuous⟩

/-- The left inverse of the frame, used to project the source onto its coordinates. -/
def sourceForcing : ContinuousMap K $ Space →ᵇ CLM E U :=
  pathCompositionMap (gramPathUnit hc Q.field hQ).inv $ pathAdjointMap Q.field

theorem sourceForcing_apply t x :
    sourceForcing hc hQ t x = (gramInverse hc $ hQ t x).comp (Q t x).adjoint := rfl

def sourceGenerator : ContinuousMap K $ Space →ᵇ CLEnd U :=
  (-2 : ℝ) • pathCompositionMap (sourceForcing hc hQ) Q₁.field

theorem sourceGenerator_apply t x :
    sourceGenerator Q₁ hc hQ t x =
      (-2 : ℝ) • (gramInverse hc $ hQ t x).comp
        ((Q t x).adjoint.comp $ Q₁ t x) := rfl

theorem inverseTranslation_contDiff : ContDiff ℝ ∞ fun a ↦ (gramPathUnit hc (translateCoefficientPath Q.field a) (hQ · $ · + a)).inv := by
  simp only [Units.inv_eq_val_inv, ← Ring.inverse_unit]
  have := Q.translation_contDiff
  exact contDiff_iff_contDiffAt.2 fun a ↦ (contDiffAt_ringInverse ℝ $ gramPathUnit hc (translateCoefficientPath Q.field a) (hQ · $ · + a)).comp (f := gramPath ∘ translateCoefficientPath Q.field) a $ by
    unfold gramPath
    fun_prop

theorem sourceForcing_translation_contDiff :
    ContDiff ℝ ∞ $ translateCoefficientPath $ sourceForcing hc hQ :=
  (pathComposition_contDiff (inverseTranslation_contDiff hc hQ) $ pathAdjointMap.contDiff.comp Q.translation_contDiff :)

theorem sourceForcing_translation_bound {Rc C₀ Ri} (hRc : 0 ≤ Rc) (hC0 : 0 ≤ C₀)
  (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
  (hbQ : HasUniformSpatialMajorant (Q.field · ·) Rc C₀) n a :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath $ sourceForcing hc hQ) a‖ ≤
      3*Ri*C₀*majorant (4*Ri) 0 n := by
  obtain ⟨hi,hbase⟩ := inverseRadius_bounds hc hRc hRi
  unfold gramCost at hRi
  have := inv_pos_of_pos hc
  rcases Q.translation_contDiff with hA
  rcases (Q.norm_iteratedFDeriv_translation_le · _ (by
    unfold majorant
    positivity) (hbQ _) ·) with hAb
  let J : CLM C(K,Space →ᵇ CLM U E) _ := pathAdjointMap
  rcases J.contDiff.comp hA with hJ
  rcases contraction_bound (L := J) pathAdjointMap_norm hA hAb with hJb
  have := inverseTranslation_contDiff hc hQ
  apply pathComposition_bound this hJ _ hi hC0 (c := 0) (d := 0)
    (fun k x ↦ le_trans (inverse_sequence_majorant (‖iteratedFDeriv ℝ · _ x‖) _ _ c⁻¹ _ 1 _ _ _ (by positivity) (by nlinarith) (by nlinarith) (by nlinarith) hRc hRi 0 (by simp)
        (fun j ↦ pathComposition_bound hJ hA hRc hC0 hC0 hJb hAb _ x)
        (const_bound (v := 1) hi (by simp [ContinuousMap.norm_le, norm_le, one_def, norm_id_le]) · x)
        (inverse_derivative_recurrence (pathComposition_contDiff hJ hA) this
        (fun _ ↦ (gramPathUnit ..).val_inv) x (gramPathUnit ..).inv_val · |>.trans $ mul_le_mul_of_nonneg_right ((ContinuousMap.norm_le _ $ by positivity).2 fun _ ↦
        norm_ofNormedAddCommGroup_le _ (by positivity) fun _ ↦ gramInverse_norm ..) $ by positivity) k) $ majorant_one_le_radius_four Ri hi k)
    (hJb · · |>.trans $ by
      unfold majorant
      gcongr)
  positivity

theorem sourceGenerator_translation_contDiff :
    ContDiff ℝ ∞ $ translateCoefficientPath $ sourceGenerator Q₁ hc hQ :=
  (pathComposition_contDiff (sourceForcing_translation_contDiff hc hQ)
    Q₁.translation_contDiff).const_smul (-2 : ℝ)

end EulerSourceForwardCoefficient
end
open EulerSourceForwardCoefficient

section
open Set Nat EulerContinuousTimeWeight

section
-- Merged_SmoothTimeFieldSecondJoint

-- Merged_SmoothPhysicalGraphFlow
namespace EulerGraphInvariantFlow

open SmoothTimeField EulerSmoothBanachFlow
variable (k m T) (hT : 0 ≤ T)
  (A : SmoothTimeField (EvolutionInterval T) LiftTangent LiftTangent)
  (hgraph : ∀ t z, graphConstraint k m (A t z)=0)
  (hdiv : ∀ t z, LinearMap.trace ℝ LiftTangent (fderiv ℝ (A t) z)=0)
  (ell : ℝ) (hell : ell ≠ 0)

def physicalCoefficient :=
  (precompLinear A $ (graphLinear k m).comp $ ell⁻¹ • ContinuousLinearMap.id ℝ Vector3).map
    $ ell • fst ℝ Vector3 ℝ

@[simp] theorem physicalCoefficient_apply t x :
    physicalCoefficient k m T A ell t x = ell • (A t $ graphLinear k m $ ell⁻¹ • x).1 := rfl

include hell hgraph
theorem physical_flow_cover s t x :
    (flowData hT $ physicalCoefficient k m T A ell).flow s t x =
      ell • ((flowData hT A).flow s t $ graphLinear k m $ ell⁻¹ • x).1 ∧
    (flowData hT A).flow s t (graphLinear k m $ ell⁻¹ • x) =
      graphLinear k m (ell⁻¹ • (flowData hT $ physicalCoefficient k m T A ell).flow s t x) :=
  have h := congrFun ((flowData hT A).flow_unique s _ _ (fun r ↦ ((ContinuousLinearMap.hasFDerivAt _).comp_hasDerivAt r $ ((flowData hT _).flow_hasDerivAt s r x).const_smul ell⁻¹).congr_deriv $ by
    erw [inv_smul_smul₀ hell]
    exact Prod.ext rfl (eq_of_sub_eq_zero $ hgraph _ _).symm) $ by simp) t
  ⟨h ▸ by simp [hell], symm h⟩

include hdiv
theorem physicalCoefficient_trace_zero t x :
    LinearMap.trace ℝ Vector3
      (fderiv ℝ (physicalCoefficient k m T A ell t) x)=0 := by
  have hg y := ((smooth A t).differentiable nofun y).hasFDerivAt.fst
  erw [(((hg _).comp x $ ContinuousLinearMap.hasFDerivAt _).const_smul ell).fderiv, comp_smul, comp_smul,
    smul_inv_smul₀ hell, LinearMap.trace_comp_comm', ← toLinearMap_comp,
    ← ((ContinuousLinearMap.hasFDerivAt _).comp _ $ hg _).fderiv,
    ← show A t = graphLinear k m ∘ Prod.fst ∘ A t from funext (Prod.ext rfl $ eq_of_sub_eq_zero $ hgraph t ·), hdiv]

end EulerGraphInvariantFlow

-- Merged_SmoothTimeFieldAlgebra
-- Merged_SmoothTimeFieldBilinear
-- Merged_SmoothTimeFieldComposition
-- Merged_SmoothTimeFieldChain
namespace SmoothTimeField
universe u
open Function ContinuousMap BoundedContinuousFunction EulerBoundedFieldPullback
variable {K E V : Type u} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] (A B : SmoothTimeField K E V) (D : SmoothTimeField K E E)
def compDisplacement :
    SmoothTimeField K E V :=
  let dJet n :=
    ContinuousMap.const K (BoundedContinuousFunction.const E $ iteratedFDeriv ℝ n (id : E → E) 0) + jet D n
  { field := pathPullback A.field D.field ‖jet A 1‖₊ fun t ↦ lipschitzWith_of_nnnorm_fderiv_le ((smooth A t).differentiable nofun) fun x ↦ show norm _ ≤ norm _ by
      grw [← norm_iteratedFDeriv_one, ← jet_eq A, BoundedContinuousFunction.norm_coe_le_norm, ContinuousMap.norm_coe_le_norm]
    smooth t := (smooth A t).comp $ contDiff_id.add $ smooth D t
    jet n := ∑ c : OrderedFinpartition n, by
      let L := (c.compAlongOrderedFinpartitionL ℝ E E V).flipMultilinear
      let M := (multilinearAlgebra (α := E) L).mkContinuous ‖L‖ fun f ↦ show ‖multilinearValue L f‖ ≤ _ from norm_ofNormedAddCommGroup_le _ (by positivity) _
      let J : ContinuousMap K $ BoundedContinuousFunction E $ CLM (CMLM c.length E V) $ CMLM n E V :=
        ⟨fun t ↦ M fun i ↦ dJet (c.partSize i) t, by fun_prop⟩
      let O :=
        pathPullback (jet A c.length) D.field ‖jet A (c.length+1)‖₊ fun t ↦
          funext (jet_eq A _ t) ▸ lipschitzWith_of_nnnorm_fderiv_le ((smooth A t).differentiable_iteratedFDeriv $ mod_cast ENat.natCast_lt_top _) fun x ↦
            norm_fderiv_iteratedFDeriv.trans_le $ jet_eq A _ t x ▸ le_trans (norm_coe_le_norm ..) (norm_coe_le_norm ..)
      let B := bilinearMap (α := E) $ ContinuousLinearMap.id ℝ
        $ CLM (CMLM c.length E V) $ CMLM n E V
      exact ⟨fun t ↦ B (J t) $ O t, by fun_prop⟩
    jet_eq n t x := by
      have := smooth D t
      erw [iteratedFDeriv_comp (smooth A t).contDiffAt, ContinuousMap.sum_apply, BoundedContinuousFunction.sum_apply]
      swap
      fun_prop
      congr 1
      funext c
      apply congr_arg₂ c.compAlongOrderedFinpartition $ jet_eq A ..
      funext i
      beta_reduce
      erw [ftaylorSeries, iteratedFDeriv_add contDiff_id $ this.of_le natCastLeInftyPS]
      have := c.partSize_pos i
      revert this
      rcases c.partSize i with _ | _ | k
      all_goals simp_all [dJet, jet_eq D, iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_zero_eq_comp] }

@[simp] theorem compDisplacement_apply
    t x :
    compDisplacement A D t x = A t (x+D t x) := rfl
variable {V W Z : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : CLM V $ CLM W Z) (A : SmoothTimeField K E V) (C : SmoothTimeField K E W)
def bilinear : SmoothTimeField K E Z :=
  have hj n : ∃ J : ContinuousMap K $ BoundedContinuousFunction E $ CMLM n E Z, ∀ t x,
      J t x = iteratedFDeriv ℝ n (fun y ↦ B (A t y) $ C t y) x := by
    induction n generalizing V W Z with
    | zero => exact ⟨mapPath ↑(continuousMultilinearCurryFin0 ℝ E Z).symm $ multiplier ((bilinearMap B).compLeftContinuous ℝ K A.field) C.field, fun _ _ ↦ rfl⟩
    | succ n ih =>
      obtain ⟨J1, hJ1⟩ := ih (B.precompR E) A C.derivative
      obtain ⟨J2, hJ2⟩ := ih (B.precompL E) A.derivative C
      exact ⟨mapPath ↑(continuousMultilinearCurryRightEquiv' ℝ n E Z).symm $ J1+J2, fun t x ↦ by
          simp only [iteratedFDeriv_succ_eq_comp_right, comp_apply, B.fderiv_of_bilinear ((smooth A t).differentiable nofun _) $ (smooth C t).differentiable nofun _, ← derivativeField_eq]
          erw [fun_iteratedFDeriv_add_apply ((((B.precompR E).contDiff.comp $ smooth A t).clm_apply $ smooth C.derivative t).contDiffAt.of_le natCastLeInftyPS)
            $ (((B.precompL E).contDiff.comp $ smooth A.derivative t).clm_apply $ smooth C t).contDiffAt.of_le natCastLeInftyPS, ← hJ1, ← hJ2]
          rfl⟩
  ⟨⟨fun t ↦ bilinearMap B (A t) $ C t, by fun_prop⟩, fun t ↦ (B.contDiff.comp $ smooth A t).clm_apply $ smooth C t,
    fun n ↦ (hj n).choose, fun n ↦ (hj n).choose_spec⟩
variable {K E V W Z : Type} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T : ℝ} {hT : 0 ≤ T}
variable (A : SmoothTimeField K E $ CLM V W) (B : SmoothTimeField K E V)
def applyField :=
  bilinear (.id ℝ _) A B

@[simp] theorem applyField_apply t x :
    applyField A B t x = A t x (B t x) := rfl
variable {A A1 B B1 : SmoothTimeField (EvolutionInterval T) E V}
theorem TimeDerivative.bilinear (L : CLM V $ CLM W Z)
    {B B1}
    (hA : TimeDerivative T hT A A1) (hB : TimeDerivative T hT B B1) :
    TimeDerivative T hT (bilinear L A B) $ (bilinear L A1 B).add $ bilinear L A B1 :=
  fun t x ↦ (L.flip.hasDerivWithinAt_of_bilinear (hB t x) $ hA t x).congr_deriv $ by
    simp
    rfl
theorem TimeDerivative.compDisplacement [CompleteSpace V]
    {D D1}
    (hA : TimeDerivative T hT A A1) (hD : TimeDerivative T hT D D1) :
    TimeDerivative T hT (compDisplacement A D)
      $ (compDisplacement A1 D).add $ applyField (A.derivative.compDisplacement D) D1 :=
  fun t x ↦ EulerSeparatingTimeDerivative.hasDerivWithinAt T hT
    (sliceFamily T (A.compDisplacement D) x) (sliceFamily T (.add _ _) x)
    (fun _ : Unit ↦ .id ℝ V) const_injective
    (fun _ s hs ↦ by
      let s' : EvolutionInterval T := ⟨s, Ioo_subset_Icc_self hs⟩
      exact ((realField_hasFDerivAt _ _ _ _ hA s' hs $ x + realField hT D s' x).comp_hasDerivAt s $ (hasDerivAt_id s).prodMk $ ((hD s' x).hasDerivAt $ Icc_mem_nhds_iff.2 hs).const_add x).congr_deriv $ by
        simp [jointDerivative]
        rfl) t
end SmoothTimeField

section
open SmoothTimeField
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (T) (hT : 0 ≤ T) (A : SmoothTimeField (EvolutionInterval T) E E) (B R) (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8) (hb : ∀ n, ‖jet A n‖ ≤ B*R^n*n !^2) (A1 : type_of% A)
-- Merged_SmoothFlowCoefficientPaths
-- Merged_SmoothFlowDeformation
namespace EulerSmoothBanachFlow
open EulerSmoothFlowGevrey
variable {T A B R}

def displacementCoefficient :=
  ofPathFamily T hT
    (displacementFamily hT A) (velocityFamily hT A)
    (displacementFamily_contDiff ..) (velocityFamily_contDiff ..)
    (fun x _ ↦ displacementFamily_integral T hT A x ▸ integral_hasDerivWithinAt ..) _ _
    (displacementFamily_jet_bound hB hR hsmall hb)
    $ materialVelocity_bound hB hR hsmall hb
def velocityCoefficient :=
  compDisplacement A $ displacementCoefficient hT hB hR hsmall hb

@[simp] theorem velocityCoefficient_apply t x :
    velocityCoefficient hT hB hR hsmall hb t x =
      velocityFamily hT A x t :=
  congrArg (field A t) $ add_sub_cancel x _

theorem displacementCoefficient_time :
    TimeDerivative T hT (displacementCoefficient hT hB hR hsmall hb)
      $ velocityCoefficient hT hB hR hsmall hb := fun t x ↦ by
  rw [velocityCoefficient_apply]
  exact (displacementFamily_integral T hT A x ▸ integral_hasDerivWithinAt ..:)

def accelerationCoefficient :=
  compDisplacement (add A1 $ bilinear (ContinuousLinearMap.id ℝ $ CLEnd E) A.derivative A)
    $ displacementCoefficient hT hB hR hsmall hb

variable {hT hB hR hsmall hb A1} in
theorem velocityCoefficient_time (hA : TimeDerivative T hT A A1) :
    TimeDerivative T hT (velocityCoefficient hT hB hR hsmall hb)
      $ accelerationCoefficient hT hB hR hsmall hb A1 :=
  (hA.compDisplacement (displacementCoefficient_time hT hB hR hsmall hb) ·)

end EulerSmoothBanachFlow
end
open EulerLinearDuhamel
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
-- Merged_SourceNormalCoefficient
namespace EulerSourceNormalCoefficient

/-!
# The actual scalar normal coefficient as a one-column Gram inverse

The column r↦r m has Gram matrix ‖m‖². Its genuinely constructed bounded-field
left inverse is therefore exactly v↦⟪m,v⟫/‖m‖². This derives uniform time-space
regularity and factorial multiplier bounds from the normal field and its
positive lower bound, without assuming regularity of a reciprocal field.
-/

variable (m : SmoothCoefficientPath K E) (c) (hc : 0 < c) (hm : ∀ t x, c ≤ ‖m t x‖^2)

/-- The normal vector as a genuine scalar-to-vector coefficient path. -/
def normalColumn  :=
  m.map
    (toSpanSingletonLIE ℝ E).toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace E] in
include hm in
theorem normalColumn_lower t x r :
    c*norm r^2 ≤ ‖normalColumn m t x r‖^2 :=
  by
  erw [norm_smul, mul_pow, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hm t x) $ sq_nonneg _

/-- The actual scalar coefficient used by the pressure in equation (11). -/
def normalFunctional :=
  sourceForcing hc $ normalColumn_lower m c hm

/-- The constructed Gram left inverse is precisely the literal normal quotient. -/
theorem normalFunctional_apply t x v :
    normalFunctional m c hc hm t x v = ⟪m t x,v⟫ / ‖m t x‖^2 := by
  let Q := toSpanSingleton ℝ $ m t x
  have he : adjoint Q (normalFunctional m c hc hm t x v • _) = adjoint Q v :=
    gram_inverse_apply hc (normalColumn_lower m c hm t x) _
  simp_all [Q, adjoint_toSpanSingleton, eq_div_iff (lt_of_lt_of_le hc $ hm t x).ne']

/-- The pressure coefficient has genuine translated uniform-path regularity. -/
theorem normalFunctional_translation_contDiff :
    ContDiff ℝ ∞ $ translateCoefficientPath $ normalFunctional m c hc hm :=
  sourceForcing_translation_contDiff ..

end EulerSourceNormalCoefficient

open EulerSourceNormalCoefficient

namespace EulerSourcePotentialCoefficient
/-! The literal vector-potential multiplier inherits the source normal coefficient bounds. -/

abbrev NormalField := Space →ᵇ CLM Space ℝ
abbrev PotentialField := Space →ᵇ CLEnd Space

variable (m : SmoothCoefficientPath K Space) (c) (hc : 0 < c) (hm : ∀ t x, c ≤ ‖m t x‖^2)
def potentialPathMap : CLM (ContinuousMap K NormalField) (ContinuousMap K PotentialField) :=
  mapCoefficientPath normalPotentialMap

def potentialCoefficient :=
  potentialPathMap $ normalFunctional m c hc hm

theorem potentialCoefficient_apply t x :
    potentialCoefficient m c hc hm t x = potentialMultiplier (m t x) := by
  change normalPotentialMap _ = _
  simp [normalVector_eq _ _ $ normalFunctional_apply m c hc hm t x, potentialMultiplier, ← crossOperator_apply]

-- Merged_SourcePotentialTimeCoefficient
def timeNormalPath (N : ContinuousMap K NormalField) (Q1 : ContinuousMap K $ Space →ᵇ CLM ℝ Space) : ContinuousMap K NormalField :=
  pathCompositionMap (pathCompositionMap N $ pathAdjointMap N) (pathAdjointMap Q1) -
    (2 : ℝ) • pathCompositionMap (pathCompositionMap N Q1) N

def columnPath : CLM C(K,BoundedContinuousFunction Space Space) C(K,Space →ᵇ CLM ℝ Space) :=
  mapCoefficientPath (toSpanSingletonLIE ℝ Space).toLinearIsometry.toContinuousLinearMap
end EulerSourcePotentialCoefficient
variable (ι) (q : ℕ) (Ri C0 C1 Df Da : ℝ)
def EulerSourceCylinderForwardSobolev.forcingCost :=
  3*sobolevCoefficientAmplitude ι q (4*Ri) (3*Ri*C0)
open EulerSourceCylinderForwardSobolev
namespace EulerSourceCylinderTimeBounds
def coordinateCost :=
  3*sobolevCoefficientAmplitude ι q (4*Ri) (18*Ri*C0*C1)*Da+
    forcingCost ι q Ri C0*Df

def physicalCost :=
  3*sobolevCoefficientAmplitude ι q (4*Ri) C1*Da+
    3*sobolevCoefficientAmplitude ι q (4*Ri) C0*coordinateCost ι q Ri C0 C1 Df Da
end EulerSourceCylinderTimeBounds
namespace EulerSourceNormalResidualBounds
def residualValue (M : Space → CLEnd Space) (m : Space → Space)
    (f v : LiftDomain → Space) (x : LiftDomain)  :=
  (⟪m x.1, f x⟫ - 2*⟪m x.1, M x.1 (v x)⟫) / ‖m x.1‖^2
variable (M : SmoothCoefficientPath K $ CLEnd Space) (m : SmoothCoefficientPath K Space) (cm) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m t x‖^2) (g : ContinuousMap K ℝ)
section
variable (f v : CylinderPath K Space) (hf : CylinderOrbitSmooth f) (hv : CylinderOrbitSmooth v)
def sourceResidual  :=
  normalResidualPath (normalFunctional m cm hcm hm) M.field f v

def sourcePressure :=
  pathPrimitive $ sourceResidual M m cm hcm hm f v

def pressureCost Cm CM Df Dv :=
  3*sobolevCoefficientAmplitude ι q (4*Ri) (3*Ri*Cm)*
    (Df+6*sobolevCoefficientAmplitude ι q (4*Ri) CM*Dv)

theorem sourcePressure_weight :
    sourcePressure M m cm hcm hm (weight g f) (weight g v) =
      weight g (sourcePressure M m cm hcm hm f v) := by
  ext1 t
  show primitive (V := ℝ) _ = g t • primitive _
  simp [sourceResidual, normalResidualPath, fullMultiplierMap, smul_sub, smul_smul, mul_comm]

include hf hv
variable {M m cm hcm hm f v} in
theorem sourceResidual_contDiff :
    ContDiff ℝ ∞ (pathTranslate · $ sourceResidual M m cm hcm hm f v) := by
  apply_rules [product_orbit_contDiff, normalFunctional_translation_contDiff]
  simpa using hf.sub $ (product_orbit_contDiff _ M.translation_contDiff hv).const_smul 2

variable {M m cm hcm hm f v} in
theorem sourcePressure_contDiff :
    ContDiff ℝ ∞ (pathTranslate · $ sourcePressure M m cm hcm hm f v) := by
  apply_rules [pathPrimitive_orbit_contDiff, sourceResidual_contDiff]
end
variable (f v w : VectorCylinderPath K) (hf : CylinderOrbitSmooth f) (hv : CylinderOrbitSmooth v) (hw : CylinderOrbitSmooth w) (t : K) (hf0 : ∀ t, average (f t) = 0) (hv0 : ∀ t, average (v t) = 0)
variable {v hv t} in
theorem pointField_tangent {m : BoundedContinuousFunction Space Space}
    (ht : ∀ᵐ x ∂liftMeasure, ⟪m x.1, v t x⟫ = 0) x :
    ⟪m x.1, pointField hv t x⟫ = 0 :=
  congrFun (Measure.eq_of_ae_eq (ht.mp $ (pointField_ae hv t).mono fun _ ↦ by simp_all)
    (m.continuous.fst'.inner $ pointField_continuous ..) continuous_const) x
abbrev pointResidual :=
  residualValue (M t) (m t) (pointField hf t) $ pointField hv t

attribute [local fun_prop] pointField_continuous
include hcm hm in
theorem pointResidual_continuous :
    Continuous $ pointResidual M m f v hf hv t := by
  refine .div ?_ ?_ fun x ↦ ne_of_gt $ lt_of_lt_of_le hcm $ hm ..
  all_goals fun_prop

variable {m cm f v}
theorem pointResidual_ae :
    sourceResidual M m cm hcm hm f v t =ᵐ[liftMeasure]
      pointResidual M m f v hf hv t := by
  filter_upwards [fullOperatorMap_ae (normalFunctional m cm hcm hm t) _, fullOperatorMap_ae (M t) _,
    Lp.coeFn_sub (f t) _, Lp.coeFn_smul (2 : ℝ) $ fullOperatorMap (M t) _,
    pointField_ae hf t, pointField_ae hv t] with x hn hM hr hs
  erw [hn, normalFunctional_apply, hr, Pi.sub_apply, hs, Pi.smul_apply, hM]
  simp_all [inner_sub_right, inner_smul_right, residualValue]

variable {M} in
include hcm hm hf0 hv0 in
theorem pointResidual_mean :
    ∀ y, (∫ θ in 0..period, pointResidual M m f v hf hv t (y,θ)) = 0 :=
  (average_eq_zero_iff _ _ (pointResidual_continuous M m cm hcm hm ..)
    $ pointResidual_ae M hcm hm ..).1 $ by
      repeat (erw [average_fullOperator]; simp_all)

/-- Both transverse solvers read pressure from the same cylinder primitive. -/
abbrev pointPressure := scalarPointField _ (sourcePressure_contDiff (M := M) (hcm := hcm) (hm := hm) hf hv) t

theorem pointPressure_integral :
    pointPressure M hcm hm hf hv t =
      integralField id (pointResidual M m f v hf hv t) :=
  have := pointResidual_continuous M m cm hcm hm ..
  EulerCylinderRetractRepresentative.pointField_eq scalarEmbed scalarProject _
    (sourcePressure_contDiff hf hv) project_embed t _
    (by unfold integralField coveringMap; fun_prop)
    $ integralField_ae id continuous_id _ _ this $ pointResidual_ae ..

include hf0 hv0 in
theorem pointPressure_angle y (θ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ pointPressure M hcm hm hf hv t (y,r))
      (pointResidual M m f v hf hv t (y,θ)) θ :=
  have := pointResidual_continuous M m cm hcm hm ..
  by rw [pointPressure_integral, funext $ primitiveField_cover _ this ?_ y]
     apply EulerAngleMeanZeroPrimitive.primitive_hasDerivAt
     fun_prop
     apply_rules [pointResidual_mean]

variable {M w t} in
theorem pointPressure_balance {cm} hc (hm : ∀ t x, cm ≤ ‖m t x‖^2)
    (hf0 : ∀ r, average (f r) = 0) (hv0 : ∀ r, average (v r) = 0)
    (h : ∀ᵐ x ∂liftMeasure, w t x + M t x.1 (v t x) +
      residualValue (M t) (m t) (f t) (v t) x • m t x.1 = f t x)
    (y : Space) (θ : ℝ) :
    pointField hw t (y,θ) + M t y (pointField hv t (y,θ)) +
      deriv (fun r : ℝ ↦ pointPressure M hc hm hf hv t (y,r)) θ • m t y =
      pointField hf t (y,θ) := by
  rw [(pointPressure_angle ..).deriv]
  symm
  apply congrFun $ pf_eq (((pointField_continuous ..).add $ (map_continuous _).fst'.clm_apply $ pointField_continuous ..).add $
    (pointResidual_continuous M m cm hc hm ..).smul $ (map_continuous _).fst') _
  filter_upwards [h, pointField_ae hf t, pointField_ae hv t,
    pointField_ae hw t]
  intros
  simp_all [residualValue]
  assumption'
end EulerSourceNormalResidualBounds
namespace EulerSourceCylinderForcing

variable {S} {hS : MeasurableSet S} {Q : SmoothCoefficientPath K $ CLM U E} {c} (hc : 0 < c) (hQ : ∀ t x v, c*norm v^2 ≤ ‖Q t x v‖^2) (Q1 : SmoothCoefficientPath K $ CLM U E) (f : ContinuousMap K $ Supported E hS) (a : ContinuousMap K $ Supported U hS)
def projectedForcing f :=
  supportedMultiplierMap S hS (sourceForcing hc hQ) f

variable (Q) in
def physicalVelocity u :=
  supportedMultiplierMap S hS Q.field u

def coordinateRhs :=
  supportedMultiplierMap S hS (sourceGenerator Q1 hc hQ) a+
    projectedForcing hc hQ f

theorem coordinateRhs_contDiff {f a}
    (hf : ContDiff ℝ ∞ $ supportedOrbit S hS f)
    (ha : ContDiff ℝ ∞ $ supportedOrbit S hS a) :
    ContDiff ℝ ∞ $ supportedOrbit S hS $ coordinateRhs hc hQ Q1 f a :=
  (supported_product_orbit_contDiff (sourceGenerator_translation_contDiff ..) ha).add
      $ supported_product_orbit_contDiff (sourceForcing_translation_contDiff ..) hf
def physicalRhs :=
  supportedMultiplierMap S hS Q1.field a+
    supportedMultiplierMap S hS Q.field (coordinateRhs hc hQ Q1 f a)
end EulerSourceCylinderForcing
variable {S} {hS : MeasurableSet S} (hSc : IsCompact S) {T} (hT : 0 ≤ T) {Q : SmoothCoefficientPath (EvolutionInterval T) $ CLM U E} (Q1 : SmoothCoefficientPath (EvolutionInterval T) $ CLM U E) {c} (hc : 0 < c) (hQ : ∀ t x v, c*norm v^2 ≤ ‖Q t x v‖^2) (g : IccPath T ℝ) (hg : ∀ t, 0 < g t) (f : IccPath T $ Supported E hS) (a0 : Supported U hS)
def EulerSourceCylinderForward.evolution {S} hS :=
  constructedEvolution S hS T hT $ sourceGenerator Q1 hc hQ
open EulerSourceCylinderForcing EulerSourceCylinderForward
def EulerSourceCylinderForwardSobolev.normalizedCoordinates :=
  (evolution hT Q1 hc hQ hS).weightedSolution g hg
    (projectedForcing hc hQ f) a0
namespace EulerSourceCylinderEquation
def coordinates :=
  (evolution hT Q1 hc hQ hS).solution (projectedForcing hc hQ f) a0

def velocity : IccPath T $ Supported E hS :=
  physicalVelocity Q $ coordinates hT Q1 hc hQ f a0

def velocityDerivative : IccPath T $ Supported E hS :=
  physicalRhs hc hQ Q1 f $ coordinates hT Q1 hc hQ f a0

variable (hf : ContDiff ℝ ∞ $ supportedOrbit S hS f) (ha0 : ContDiff ℝ ∞ (translate · a0.1))
include hSc hf ha0
variable {f a0}
theorem coordinates_contDiff' :
    ContDiff ℝ ∞ $ supportedOrbit S hS $ normalizedCoordinates hT Q1 hc hQ g hg f a0 :=
  contDiff_iff_contDiffAt.2 fun a ↦ ((pathTranslate a).contDiff.contDiffAt.comp a $ (((solutionFamily_contDiff T hT _ _ _ (sourceGenerator_translation_contDiff ..) g hg _ _ (supported_product_orbit_contDiff (sourceForcing_translation_contDiff ..) hf) ha0).continuousLinearMap_comp $ includePath (hS := .univ)).contDiffAt.congr_of_eventuallyEq (solutionFamily_translation_eventually T hT _ _ _ S hS hSc isOpen_univ (subset_univ S) ..).symm).comp_contDiffWithinAt_of_eq a (contDiffAt_id.sub contDiffAt_const) $ sub_self a).congr_of_eventuallyEq $ .of_forall $ by
    intro
    simp [pathTranslate_add]
    rfl

theorem coordinates_contDiff :
    ContDiff ℝ ∞ $ supportedOrbit S hS $ coordinates hT Q1 hc hQ f a0 := by
  convert coordinates_contDiff' hSc hT Q1 hc hQ 1 (by simp) hf ha0
  ext1
  simp [normalizedCoordinates, Evolution.weightedSolution, coordinates, EulerContinuousTimeWeight.normalize, reciprocal]
  congr
  measurability
end EulerSourceCylinderEquation

end
open EulerSourceNormalCoefficient EulerSourceCylinderForcing EulerSourceCylinderForward EulerLinearDuhamel

-- Merged_ElapsedTimePathGluing
namespace EulerElapsedTimePathGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S τ : ℝ) (ht0 : 0 ≤ τ) (htS : τ ≤ S) (u : IccPath τ E) (v : IccPath (S-τ) E)

/-- Extend each path constantly across the join, then remove the extra endpoint value. -/
def repairJoin  :=
  let l : IccPath S $ EvolutionInterval τ := ⟨fun t ↦ projIcc 0 τ ht0 t, by fun_prop⟩
  let r : IccPath S $ Icc 0 $ S-τ := ⟨fun t ↦ projIcc 0 (S-τ) (by linarith) $ t-τ, by fun_prop⟩
  (ContinuousMap.compCLM ℝ E l).coprod
    $ ContinuousMap.compCLM ℝ E r - (const ℝ $ EvolutionInterval S).comp
      (ContinuousMap.evalCLM ℝ (⟨0,le_rfl,by linarith⟩ : Icc 0 $ S-τ))

variable {S τ}
@[irreducible] def join : IccPath S E :=
  repairJoin S τ ht0 htS (u,v)

variable {ht0 htS u v} in
theorem join_left (t : EvolutionInterval τ) :
    join ht0 htS u v ⟨t,t.property.1,t.property.2.trans htS⟩ = u t := by
  simp [join, repairJoin, projIcc_of_le_left, t.2.2]

-- Merged_ElapsedTimePathWeight
/-!
# Profile normalization across the history/forward junction

The profile is exactly one on the history interval and the specified positive
continuous profile on the elapsed forward interval. Normalization commutes
with the actual join, without estimating either extremum of the profile.
-/

variable (g : IccPath (S-τ) ℝ)

/-- The literal piecewise profile; no differentiability of it is required. -/
def profile :=
  join ht0 htS 1 g

theorem profile_pos (hg0 : g ⟨0,le_rfl,sub_nonneg.mpr htS⟩ = 1) (hg : ∀ t, 0 < g t) t :
    0 < profile ht0 htS g t := by
  unfold profile join
  simp [repairJoin, *]

end EulerElapsedTimePathGluing

-- Merged_TransversePacketHistory
section
open EulerSourceCylinderEquation EulerTransverseFrameCoordinates EulerTransverseBoundedFrame EulerTimeIntervalRestriction EulerSourcePotentialCoefficient EulerCylinderLocalSupport
open EulerSourceNormalResidualBounds
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
namespace EulerTransversePacketProvider
variable (U) in
structure Data where
  T : ℝ
  T_pos : 0 < T
  support : Set Space
  support_compact : IsCompact support
  m₀ : Space
  m₀_unit : norm m₀ = 1
  R : LIsomEquiv U $ referencePlane m₀
  (F F₁ FInv M : SmoothCoefficientPath (EvolutionInterval T) $ CLEnd Space)
  inverse_left : ∀ t x v, FInv t x (F t x v) = v
  inverse_right : ∀ t x v, F t x (FInv t x v) = v
  frame_time : IccPath.HasPointwiseDerivative T_pos.le F.field F₁.field
  strain_equation : ∀ t x v, F₁ t x v = M t x (F t x v)
namespace Data

variable (D : Data U)

theorem support_measurable : MeasurableSet D.support :=
  D.support_compact.isClosed.measurableSet

theorem T_nn : 0 ≤ T D := D.T_pos.le

abbrev frame := coefficient D.m₀ D.R D.F
abbrev frameDerivative := coefficient D.m₀ D.R D.F₁
abbrev normal := normalCoefficient D.m₀ D.FInv

def inverseBound  := 1+norm D.FInv.field
def frameBound  := 1+norm D.F.field
def frameLower  := D.inverseBound⁻¹^2
def normalLower := D.frameBound⁻¹^2

theorem inverseBound_pos : 0 < inverseBound D := by
  unfold inverseBound
  positivity

theorem frameBound_pos : 0 < frameBound D := by
  unfold frameBound
  positivity

theorem frameLower_pos : 0 < frameLower D := by
  unfold frameLower inverseBound
  positivity

theorem normalLower_pos : 0 < normalLower D := by
  unfold normalLower frameBound
  positivity

def inverseDerivative  :=
  -pathCompositionMap D.FInv.field D.M.field

def normalDerivative : IccPath D.T $ BoundedContinuousFunction Space Space :=
  mapCoefficientPath (normalMap D.m₀) D.inverseDerivative

section
variable (t : EvolutionInterval D.T) (x : Space)
theorem inverse_norm :
    ‖D.FInv t x‖ ≤ inverseBound D :=
  by
  unfold inverseBound
  linarith [(FInv D t).norm_coe_le_norm x, D.FInv.field.norm_coe_le_norm t]

theorem frame_norm :
    ‖D.F t x‖ ≤ frameBound D :=
  by
  unfold frameBound
  linarith [(F D t).norm_coe_le_norm x, D.F.field.norm_coe_le_norm t]

theorem frame_lower  v :
    frameLower D*norm v^2 ≤ ‖D.frame t x v‖^2 := by
  rw [frameLower, inv_pow, inv_mul_le_iff₀ $ pow_pos D.inverseBound_pos 2, ← mul_pow]
  gcongr
  grw [← inverse_norm D .., ← le_opNorm, coefficient_apply, inverse_left]
  exact D.R.norm_map v ▸ le_rfl

theorem normal_lower :
    normalLower D ≤ ‖D.normal t x‖^2 := by
  rw [normalLower, inv_pow, inv_le_iff_one_le_mul₀' $ pow_pos D.frameBound_pos 2, ← mul_pow]
  apply one_le_pow₀
  grw [← frame_norm D t x, ← adjoint.norm_map, ← le_opNorm]
  exact m₀_unit D ▸ (congrArg _ $ ext_inner_right ℝ fun v ↦ by simp [adjoint_inner_left, inverse_left]).ge

theorem frame_tangent  v :
    ⟪D.normal t x,frame D t x v⟫ = 0 := by
  simp [adjoint_inner_left, inverse_left, ← Submodule.mem_orthogonal_singleton_iff_inner_right]

@[simp] theorem normalDerivative_apply :
    normalDerivative D t x = -((M D t x).adjoint $ normal D t x) := by
  show normalMap _ (-_ ∘L _) = _
  simp [normalMap]

theorem frame_range η
    (hy' : ⟪D.normal t x,η⟫ = 0) : ∃ v, frame D t x v = η :=
  ⟨D.R.symm ⟨FInv D t x η, by
    simp_all [Submodule.mem_orthogonal_singleton_iff_inner_right, adjoint_inner_left]⟩, by simp [inverse_right]⟩

theorem frame_strain :
    frameDerivative D t x = (M D t x).comp (frame D t x) := by
  ext
  simp [strain_equation]

def clamp (t : ℝ) : EvolutionInterval D.T := projIcc 0 _ D.T_nn t

@[simp] theorem clamp_coe : clamp D t = t :=
  projIcc_val _ t
end

def potentialDerivative : IccPath D.T PotentialField :=
  potentialPathMap $ timeNormalPath (normalFunctional _ _ D.normalLower_pos D.normal_lower) $ columnPath D.normalDerivative

abbrev potentialCoefficientPath :=
  potentialCoefficient _ _ D.normalLower_pos D.normal_lower

section
variable (t : ℝ) (ht : t ∈ EvolutionInterval D.T) (x : Space)
include ht
theorem frame_derivative :
    HasDerivWithinAt (extendPath D.T_nn D.frame.field · x)
      (extendPath D.T_nn D.frameDerivative.field t x) (EvolutionInterval D.T) t :=
  (referenceRestriction _ _).hasFDerivAt.comp_hasDerivWithinAt t $ frame_time D t ht x

theorem inverse_hasDerivWithinAt :
    HasDerivWithinAt (extendPath D.T_nn D.FInv.field · x)
      (extendPath D.T_nn D.inverseDerivative t x) (EvolutionInterval D.T) t :=
  let u r : EulerPacketCofactor.EndSpaceˣ := ⟨_, _, ext $ inverse_right D r x, ext $ inverse_left D r x⟩
  (((hasFDerivAt_ringInverse $ u _).comp_hasDerivWithinAt t $ frame_time D t ht x).congr_of_mem (fun r _ ↦ (Ring.inverse_unit $ u _).symm) ht).congr_deriv $ by
    ext
    simp [extendPath, strain_equation, inverse_right]
    rfl

theorem normal_hasDerivWithinAt :
    HasDerivWithinAt (extendPath D.T_nn D.normal.field · x)
      (extendPath D.T_nn D.normalDerivative t x) (EvolutionInterval D.T) t := (normalMap _).hasFDerivAt.comp_hasDerivWithinAt t $
    inverse_hasDerivWithinAt D t ht x

end
def reparam {S} (hS : 0 < S) ι
    (hd : IccPath.HasPointwiseDerivative hS.le (D.F.comp ι).field (D.F₁.comp ι).field) : Data U :=
  ⟨S, hS, support D, support_compact D, m₀ D, m₀_unit D, R D,
    D.F.comp ι, D.F₁.comp ι, D.FInv.comp ι, D.M.comp ι,
    by intro; apply inverse_left, by intro; apply inverse_right, hd, by intro; apply strain_equation⟩

def initial {τ} (hTau : 0 < τ) (hTauT : τ ≤ D.T) :=
  D.reparam hTau (initialInclusion hTauT) fun t ht x ↦
    initialPath_hasDerivWithinAt _ _ _
      (pathEvaluation x _) (pathEvaluation x _) (D.frame_time · · x) t ht

def tail {τ} (hTau : 0 ≤ τ) (hTauT : τ < D.T) :=
  D.reparam (by linarith) (tailInclusion _ hTau) fun t ht x ↦ by
    refine (((D.frame_time _ (by grind) x).scomp t ((hasDerivWithinAt_id t _).const_add τ) fun _ ↦ by grind).congr_of_mem ?_ ht).congr_deriv ?_ <;> intros <;> simp (disch := grind) [extendPath, projIcc_of_mem, tailInclusion]

theorem inverseDerivative_orbit : CoefficientOrbitSmooth D.inverseDerivative :=
  (pathComposition_contDiff D.FInv.translation_contDiff D.M.translation_contDiff).neg

theorem normalDerivative_orbit : CoefficientOrbitSmooth D.normalDerivative :=
  D.inverseDerivative_orbit.continuousLinearMap_comp $ mapCoefficientPath $ normalMap _

theorem potentialDerivative_orbit : CoefficientOrbitSmooth D.potentialDerivative :=
  have h {N Q1} (hN : CoefficientOrbitSmooth N) (hD : CoefficientOrbitSmooth Q1) :
      CoefficientOrbitSmooth $ potentialPathMap $ timeNormalPath N Q1 := by
    change ContDiff ℝ ∞ fun a ↦ potentialPathMap $ timeNormalPath (translateCoefficientPath N a) $ translateCoefficientPath Q1 a
    unfold timeNormalPath
    fun_prop
  h (normalFunctional_translation_contDiff ..) $
    D.normalDerivative_orbit.continuousLinearMap_comp columnPath

theorem potentialCoefficientPath_orbit :
    ContDiff ℝ ∞ $ translateCoefficientPath D.potentialCoefficientPath :=
  (normalFunctional_translation_contDiff _ _ D.normalLower_pos D.normal_lower).continuousLinearMap_comp potentialPathMap

theorem frame_spatial_bound n {C} (hb : ∀ t x, ‖iteratedFDeriv ℝ n (D.F t) x‖ ≤ C)  t  x :
    ‖iteratedFDeriv ℝ n (frame D t) x‖ ≤ C :=
  coefficient_derivative_bound (hF := hb) ..

theorem frameDerivative_spatial_bound n {C} (hb : ∀ t x, ‖iteratedFDeriv ℝ n (F₁ D t) x‖ ≤ C)  t  x :
    ‖iteratedFDeriv ℝ n (frameDerivative D t) x‖ ≤ C :=
  coefficient_derivative_bound (hF := hb) ..

variable (z : Domain)
def strain :=
  D.M (D.clamp z.1) z.2.1

def normalField :=
  normal D (clamp D z.1) z.2.1

variable (A : VectorField)

def rawPotential : VectorField := fun z ↦
  EulerPacketAngularPotential.potential (normal D (clamp D z.1) z.2.1)
    (fun θ ↦ A (z.1,z.2.1,θ)) z.2.2

def curlCorrector : VectorField := fun z ↦
  EulerMeanBoundary.curlMatrix
    $ (fderiv ℝ (fun y ↦ rawPotential D A (z.1,y)) z.2).comp
      $ (inl ℝ Space ℝ).comp $ FInv D (clamp D z.1) z.2.1

def deformationEquiv t x :=
  ContinuousLinearEquiv.equivOfInverse (D.F t x) (D.FInv t x)
    (inverse_left D t x) $ inverse_right D t x

end Data
variable (D : Data U)
structure HistoryData where
  H : SmoothCoefficientPath (EvolutionInterval D.T) $ CLEnd Space
  jacobi : ∀ t ∈ EvolutionInterval D.T, ∀ x,
    HasDerivWithinAt (extendPath D.T_nn D.F₁.field · x)
      (-((extendPath D.T_nn H.field t x).comp
        $ extendPath D.T_nn D.F.field t x)) (EvolutionInterval D.T) t
  potential : ℝ
  potential_nonneg : 0 ≤ potential
  potential_bound : ∀ t x v, ⟪H t x v,v⟫ ≤ potential*norm v^2
  small : potential*(D.T^2/2) ≤ 1/2

namespace HistoryData

variable {D : Data U} (B : HistoryData D)

def coefficients : EulerCylinderDirichlet.Coefficients D.T U Space :=
  ⟨D.T_pos, D.frame.field, D.frameDerivative.field, B.H.field, D.frameLower, D.frameLower_pos, D.frame_lower, D.frame_derivative,
    fun t ht x ↦ (referenceRestriction _ _).hasFDerivAt.comp_hasDerivWithinAt t $ B.jacobi t ht x,
    B.potential, B.potential_nonneg, B.potential_bound, B.small⟩

def initial {τ} (hTau : 0 < τ) hTauT : HistoryData $ D.initial hTau hTauT := { B with
  H := B.H.comp $ initialInclusion hTauT
  jacobi t ht x :=
    initialPath_hasDerivWithinAt _ _ _
      (pathEvaluation x _)
      (pathEvaluation x $ -pathCompositionMap B.H.field D.F.field)
      (B.jacobi · · x) t ht
  potential_bound _ := B.potential_bound _
  small := B.small.trans' $ by
    gcongr
    exacts [B.potential_nonneg, hTauT] }

theorem normal_ne_zero  t  x : D.normal t x ≠ 0 := ne_zero_of_norm_ne_zero $ sq_pos_iff.1 $ lt_of_lt_of_le D.normalLower_pos $ D.normal_lower t x

end HistoryData
structure Forcing (raw : VectorField) where
  path : IccPath D.T $ Supported Space D.support_measurable
  path_orbit : ContDiff ℝ ∞ (pathTranslate · $ includePath path)
  raw_eq : ∀ (t : EvolutionInterval D.T) x θ, raw (t,x,θ) =
    pointField path_orbit t (x,θ)
  mean_zero : ∀ t, average (path t : CylinderL2 Space) = 0

structure InitialData where
  value : Supported U D.support_measurable
  orbit : ContDiff ℝ ∞ (translate · (value : CylinderL2 U))
  mean_zero : average (value : CylinderL2 U) = 0

def InitialData.zero : InitialData D :=
  ⟨0, by simp [contDiff_const], map_zero _⟩

end EulerTransversePacketProvider
open EulerTransversePacketProvider
variable [CompleteSpace U] {D : Data U} (B : HistoryData D) {raw} (G : Forcing D raw) (I Y : InitialData D)
namespace EulerTransversePacketProvider
namespace Forcing

abbrev velocityPath := velocity D.T_nn D.frameDerivative D.frameLower_pos D.frame_lower G.path I.value

abbrev derivativePath := velocityDerivative D.T_nn D.frameDerivative D.frameLower_pos D.frame_lower G.path I.value

abbrev pressurePath := sourcePressure D.M _ _ D.normalLower_pos D.normal_lower
  (includePath G.path) $ includePath $ G.velocityPath I

theorem velocityPath_orbit :
    ContDiff ℝ ∞ (pathTranslate · (includePath $ velocityPath G I)) :=
  supported_product_orbit_contDiff D.frame.translation_contDiff $
    coordinates_contDiff D.support_compact _ _ _ _ G.path_orbit I.orbit

theorem derivativePath_orbit :
    ContDiff ℝ ∞ (pathTranslate · (includePath $ derivativePath G I)) := by
  have hu := coordinates_contDiff D.support_compact D.T_nn D.frameDerivative D.frameLower_pos D.frame_lower G.path_orbit I.orbit
  simpa [derivativePath, velocityDerivative, physicalRhs] using
    (supported_product_orbit_contDiff D.frameDerivative.translation_contDiff hu).add $
      supported_product_orbit_contDiff D.frame.translation_contDiff $
        coordinateRhs_contDiff _ D.frame_lower _ G.path_orbit hu

theorem pressurePath_orbit :
    ContDiff ℝ ∞ (pathTranslate · $ G.pressurePath I) :=
  sourcePressure_contDiff G.path_orbit $ velocityPath_orbit G I

def vector : VectorField := fun z ↦
  pointField (G.velocityPath_orbit I) (D.clamp z.1) (z.2.1,z.2.2)

def vectorDerivative : VectorField := fun z ↦
  pointField (G.derivativePath_orbit I) (D.clamp z.1) (z.2.1,z.2.2)

def scalar : ScalarField := fun z ↦
  pointPressure D.M D.normalLower_pos D.normal_lower
    G.path_orbit (velocityPath_orbit G I) (D.clamp z.1) (z.2.1,z.2.2)

theorem vam t : average (G.velocityPath I t : CylinderL2 Space) = 0 := by
  let L := average ∘L (Supported U D.support_measurable).subtypeL
  erw [average_fullOperator, ← DFunLike.congr_fun ((evolution ..).solution_map (constructedEvolution _ _ $ fullPathMap $ sourceGenerator _ _ _) L (fun _ _ ↦ symm $ average_fullOperator ..) _ _) t, show L.compLeftContinuous ℝ _ _ = 0 from ContinuousMap.ext ?_, I.mean_zero, Evolution.solution_eq_operators]
  simp
  intro
  erw [average_fullOperator, mean_zero G, map_zero]
  rfl

variable (t : ℝ)
theorem vector_tangent  x  θ :
    ⟪D.normalField (t,x,θ),G.vector I (t,x,θ)⟫ = 0 :=
  pointField_tangent ((fullOperatorMap_ae ..).mono fun _ hy ↦ hy ▸ D.frame_tangent ..) _

theorem vector_mean_zero x :
    (∫ θ in 0..period, vector G I (t,x,θ)) = 0 :=
  (pointField_mean_zero_iff (velocityPath_orbit G I) $ D.clamp t).1 (vam ..) x

theorem scalar_spatial_smooth :
    ContDiff ℝ ∞ fun y ↦ G.scalar I (t,y) :=
  coverField_contDiff $ scalarPointField_smooth _ _ $ D.clamp t

theorem scalar_zero_outside  x (hx : x ∉ D.support)  θ :
    G.scalar I (t,x,θ) = 0 :=
  by
  simp_all [scalar, pointPressure_integral, integralField, coveringMap, residualValue, pointField_zero_outside (hS := D.support_measurable) D.support_compact.isClosed, includePath]

def initial {τ} (hTau : 0 < τ) hTauT : Forcing (D.initial hTau hTauT) raw :=
  ⟨G.path.comp $ initialInclusion hTauT, G.path_orbit.continuousLinearMap_comp $ initialPath hTauT,
    (raw_eq G $ initialInclusion hTauT ·),
    fun _ ↦ mean_zero G _⟩

def tail {τ} (hTau : 0 ≤ τ) hTauT :
    Forcing (D.tail hTau hTauT) fun z ↦ raw (τ+z.1,z.2) :=
  ⟨G.path.comp $ tailInclusion _ hTau, G.path_orbit.continuousLinearMap_comp $ (tailInclusion _ hTau).compCLM ℝ _,
    (raw_eq G $ tailInclusion _ hTau ·),
    fun _ ↦ mean_zero G _⟩

abbrev fullVelocityPath := includePath $ velocityPath G I
abbrev fullDerivativePath := includePath $ derivativePath G I

variable (t : EvolutionInterval D.T)
theorem balance_ae :
    ∀ᵐ y ∂liftMeasure,
      (G.derivativePath I t).1 y + D.M t y.1 ((G.velocityPath I t).1 y) +
        ((⟪D.normal t y.1, (G.path t).1 y⟫ -
          2 * ⟪D.normal t y.1, D.M t y.1 ((G.velocityPath I t).1 y)⟫) /
            ‖D.normal t y.1‖ ^ 2) • D.normal t y.1 = (G.path t).1 y := by
  apply physical_balance_of_projected_ae (HistoryData.normal_ne_zero t)
    (D.frame_tangent t) (D.frame_range t) $ D.frame_strain t
  filter_upwards [fullOperatorMap_add_ae (sourceGenerator _ D.frameLower_pos D.frame_lower t)
    (sourceForcing D.frameLower_pos D.frame_lower t) _ _] with y hs
  erw [hs]
  simp [sourceGenerator_apply, sourceForcing_apply, gram_inverse_apply]
  module

theorem equation x θ :
    vectorDerivative G I (t,x,θ)+D.strain (t,x,θ) (G.vector I (t,x,θ))+
      deriv (fun s ↦ scalar G I (t,x,s)) θ • D.normalField (t,x,θ) = raw (t,x,θ) :=
  (pointPressure_balance G.path_orbit _ _ _ _ G.mean_zero (by apply vam) (by apply balance_ae) x θ).trans $ by simp [raw_eq G]

end Forcing

def highSolve (D : Data U) (I : InitialData D)
    (raw : VectorField) : VectorField × ScalarField := by
  classical
  exact if h : Nonempty $ Forcing D raw then
    let G := Classical.choice h
    (G.vector I,G.scalar I)
  else (0,0)

namespace HistoryData
abbrev forcingPath := includePath G.path

def coordinatePath  :=
  B.coefficients.velocityPath $ pathLp D.T_nn $ forcingPath G

def velocityPath  :=
  B.coefficients.physicalVelocity $ forcingPath G

def derivativePath : CylinderTimePath D.T Space :=
  B.coefficients.physicalDerivative $ forcingPath G

theorem coordinatePath_orbit : CylinderOrbitSmooth $ B.coordinatePath G :=
  B.coefficients.velocityPath_orbit_contDiff D.frame.translation_contDiff D.frameDerivative.translation_contDiff B.H.translation_contDiff _ G.path_orbit

end HistoryData
end EulerTransversePacketProvider
namespace EulerTransversePacketEndpoint
def velocityPath : CylinderTimePath D.T Space :=
  B.coefficients.endpointVelocity Y.value

def derivativePath : CylinderTimePath D.T Space :=
  B.coefficients.endpointDerivative Y.value
end EulerTransversePacketEndpoint
end
section
open EulerMeanSolenoidal

namespace EulerLpCylinderTranslation

open EulerElapsedTimePathGluing

theorem join_orbit_contDiff {S τ} ht0 htS (u : CylinderTimePath τ V) (v : IccPath (S-τ) $ CylinderL2 V) (hu : CylinderOrbitSmooth u) (hv : CylinderOrbitSmooth v) :
    ContDiff ℝ ∞ (pathTranslate · $ join ht0 htS u v) := by
  convert (hu.prodMk hv).continuousLinearMap_comp (repairJoin S τ ht0 htS) using 1
  ext
  simp [join, repairJoin]

end EulerLpCylinderTranslation

-- Merged_PacketCylinderFieldAlgebra
namespace EulerCylinderPathProduct
variable {K} [TopologicalSpace K] [CompactSpace K] {L : CLM Space ℝ} (hL : norm L ≤ 1) {p q : VectorCylinderPath K} (hp : CylinderOrbitSmooth p) (hq : CylinderOrbitSmooth q)
variable {hp} in
theorem pfCont t : Continuous $ pointField hp t :=
  pointField_continuous ..
def pathBilinear {E} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : CLM E $ CLEnd E) :=
  coefficientMap.comp $ B.compLeftContinuous ℝ K

def scalarProductPath  :=
  (valueOperator 6).compLeftContinuous ℝ K
    $ pathBilinear (productHqBilinear le_rfl L hL)
      (sobolevPath 6 p hp) $ sobolevPath 6 q hq

theorem scalarProductPath_orbit_formula  a :
    pathTranslate a (scalarProductPath hL hp hq) =
      (valueOperator 6).compLeftContinuous ℝ K
        (pathBilinear (productHqBilinear le_rfl L hL)
          (sobolevOrbit 6 p hp a) $ sobolevOrbit 6 q hq a) := by
  ext1
  change translate a (value $ productHq ..) = value (productHq ..)
  simp
  exact symm $ scalarProduct_translation ..

theorem scalarProductPath_orbit :
    ContDiff ℝ ∞ (pathTranslate · $ scalarProductPath hL hp hq) := by
  simp_rw [scalarProductPath_orbit_formula]
  have := @sobolevOrbit_contDiff
  fun_prop

theorem pointField_scalarProductPath t :
    pointField (scalarProductPath_orbit hL hp hq) t = (L ∘ pointField hp t) • pointField hq t := by
  refine pf_eq ((L.continuous.comp $ pfCont t).smul $ pfCont t) $ (productHq_ae ..).trans ?_
  filter_upwards [pointField_ae hp t, pointField_ae hq t]
  simp +contextual

variable (i : Fin 3)
def advectionPath : VectorCylinderPath K :=
  ∑ i : Fin 3, scalarProductPath
    (opNorm_le_bound (component i) zero_le_one fun u ↦ by simpa [component] using PiLp.norm_apply_le u i)
    hp (derivativePath_orbit q hq i.succ)

theorem advectionPath_ae t :
    ⇑(advectionPath hp hq t) =ᵐ[liftMeasure]
      fun x ↦ fieldFDeriv (pointField hq t) x (pointField hp t x,0) := by
  grw [advectionPath, ContinuousMap.sum_apply, Lp.coeFn_finsetSum, eventuallyEq_sum fun i _ ↦ pointField_ae (scalarProductPath_orbit ..) t]
  filter_upwards with x
  simpa [pointField_scalarProductPath, pointField_derivativePath q hq, basisVector] using congrArg (fieldFDeriv (pointField hq t) x ∘L inl ..) $ sum_components _

end EulerCylinderPathProduct
open EulerCylinderPathProduct
namespace EulerPacketCylinderField
structure Field (T : ℝ) (raw : VectorField) where
  path : VectorCylinderTimePath T
  orbit : ContDiff ℝ ∞ (pathTranslate · path)
  raw_eq : ∀ (t : EvolutionInterval T) x θ,
    raw (t,x,θ) = pointField orbit t (x,θ)
instance {T raw} : CoeFun (Field T raw) fun _ ↦ EvolutionInterval T → CylinderL2 Space := ⟨(·.path)⟩

variable {T : ℝ} {raw raw_t raw' : VectorField} (G : Field T raw) (H : Field T raw') (t : EvolutionInterval T)

def TimeDerivative (hT : 0 ≤ T) (G : Field T raw) (H : Field T raw_t) :=
  IccPath.HasDerivative hT G.path H.path

namespace Field

def clamped {hT : 0 ≤ T} (p : VectorCylinderTimePath T)
    (hp : CylinderOrbitSmooth p) :
    Field T fun z ↦ pointField hp (projIcc 0 T hT z.1) (z.2.1,z.2.2) :=
  ⟨p, hp, by simp⟩

include G in
theorem raw_smooth :
    ContDiff ℝ ∞ fun y ↦ raw (t,y) := by
  convert coverField_contDiff $ pointField_smooth G.orbit t
  apply raw_eq G

theorem raw_fderiv x θ :
    fderiv ℝ (fun y ↦ raw (t,y)) (x,θ) =
      fieldFDeriv (pointField G.orbit t) (x,θ) := by
  simp [raw_eq G, coverField_fderiv]

variable {G} in
theorem raw_hasDerivWithinAt {hT : 0 ≤ T} {H : Field T raw_t}
    (h : TimeDerivative hT G H) (t : EvolutionInterval T)  x  θ :
    HasDerivWithinAt (fun r ↦ raw (r,x,θ)) (raw_t (t,x,θ)) (EvolutionInterval T) t :=
  raw_eq H .. ▸ (pointField_hasDerivWithinAt G.orbit _ h ..).congr_of_mem (by
    simp_all [projIcc_of_mem, ← raw_eq G]) t.2

theorem slicedJet_temporal (hT : 0 < T) (H : Field T raw_t)
    (h : TimeDerivative hT.le G H) (t : EvolutionInterval T)  x  θ :
    (slicedJet (EvolutionInterval T) raw (t,x,θ)).2 timeDirection = raw_t (t,x,θ) :=
  slicedJet_time_eq _ _ _ _ (uniqueDiffOn_Icc hT _ t.2) $ raw_hasDerivWithinAt h ..

def ofLifted (p : VectorCylinderTimePath T)
    (hp : CylinderOrbitSmooth p)
    (f : EvolutionInterval T → LiftDomain → Space) (hc : ∀ t, Continuous $ f t)
    (hrep : ∀ t, ⇑(p t) =ᵐ[liftMeasure] f t)
    (he : ∀ (t : EvolutionInterval T) x θ, raw (t,x,θ) = f t (x,θ)) :
    Field T raw :=
  ⟨p, hp, by simp_all [pf_eq _ $ hrep _]⟩

def congr (he : ∀ (t : EvolutionInterval T) x θ, raw' (t,x,θ) = raw (t,x,θ)) :
    Field T raw' :=
  { G with raw_eq := by simp [he, raw_eq G] }

def zero T : Field T 0 :=
  ofLifted 0 (by simp [CylinderOrbitSmooth, contDiff_const]) 0
    (fun _ ↦ continuous_const) (fun _ ↦ Lp.coeFn_zero ..) $ by simp

def add : Field T $ raw+raw' :=
  ofLifted (path G+path H) (by simpa [CylinderOrbitSmooth] using G.orbit.add H.orbit)
    (pointField G.orbit+pointField H.orbit)
    (pfCont · |>.add $ pfCont _)
    ((Lp.coeFn_add ..).trans $ pointField_ae _ · |>.add $ pointField_ae ..)
    $ by simp [raw_eq G,raw_eq H]

def neg : Field T $ -raw :=
  ofLifted (-path G) (by simpa [CylinderOrbitSmooth] using G.orbit.neg)
    (-pointField G.orbit)
    (pfCont · |>.neg)
    ((Lp.coeFn_neg _).trans $ pointField_ae _ · |>.neg)
    $ by simp [raw_eq G]

def sub : Field T $ raw-raw' :=
  congr (add G $ neg H) $ by simp [sub_eq_add_neg]

def smul (c : ℝ) : Field T $ c • raw :=
  ofLifted (c • path G) (by simpa [CylinderOrbitSmooth] using G.orbit.const_smul c)
    (c • pointField G.orbit)
    (pfCont · |>.const_smul c)
    ((Lp.coeFn_smul ..).trans $ pointField_ae _ · |>.const_smul c)
    $ by simp [raw_eq G]

def finsetSum {ι} s (f : ι → VectorField)
    (G : ∀ i, Field T $ f i) : Field T (∑ i ∈ s, f i) :=
  ofLifted (∑ i ∈ s, path (G i))
    (by simp [CylinderOrbitSmooth, ContDiff.sum, orbit])
    (∑ i ∈ s, pointField (G i).orbit)
    (by simp [continuous_finsetSum, pfCont, sum_fn])
    (by
      intro
      grw [ContinuousMap.sum_apply, Lp.coeFn_finsetSum, Finset.sum_apply]
      exact eventuallyEq_sum fun i _ ↦ pointField_ae ..)
    $ by simp [raw_eq $ G _]

def map (L : CLEnd Space) :
    Field T fun z ↦ L $ raw z :=
  ofLifted (pathMap L G.path) (pathMap_orbit_contDiff L _ G.orbit)
    (fun t ↦ L ∘ pointField G.orbit t)
    (L.continuous.comp $ pfCont ·)
    ((map_ae L _).trans $ pointField_ae _ · |>.fun_comp L)
    $ by simp [raw_eq G]

def derivative i :
    Field T fun z ↦ fderiv ℝ (fun y ↦ raw (z.1,y)) z.2 $ standardDirection i :=
  ⟨derivativePath G.path i, derivativePath_orbit _ G.orbit i, by simp [raw_fderiv G, pointField_derivativePath _ G.orbit]⟩

def scalarProduct (L : CLM Space ℝ) (hL : ‖L‖ ≤ 1) : Field T fun z ↦ L (raw z) • raw' z :=
  ⟨scalarProductPath hL G.orbit H.orbit, scalarProductPath_orbit .., by simp [raw_eq G,raw_eq H,pointField_scalarProductPath]⟩

theorem path_eq_of_same_raw (H : Field T raw) : path G = path H := by
  ext t
  filter_upwards [pointField_ae G.orbit t,pointField_ae H.orbit t]
  simp_all [← raw_eq G, raw_eq H, QuotientAddGroup.forall_mk]

theorem reflection_neg_of_raw_odd
    (h : ∀ x θ, raw (t,-x,-θ) = -raw (t,x,θ)) :
    reflection (G t) = -G t := by
  simpa using reflection_of_representative _ _ (pointField_ae G.orbit t) (-1) $ by simp_all [raw_eq G, QuotientAddGroup.forall_mk]

theorem raw_odd_of_reflection_neg
    (h : reflection (G t) = -G t) x θ :
    raw (t,-x,-θ) = -raw (t,x,θ) := by
  have := pointField_ae G.orbit t
  simpa [raw_eq G] using congrFun (Measure.eq_of_ae_eq ((EulerCylinderReflection.measurePreserving_reflection.quasiMeasurePreserving.ae_eq_comp this).symm.trans $ (EulerCylinderFieldReflection.reflection_ae _).symm.trans $ h ▸ (Lp.coeFn_neg _).trans this.neg) ((pfCont t).comp continuous_neg) (pfCont t).neg) (x,θ)

def angleMean : Field T $ angleMean period raw :=
  ofLifted (average.compLeftContinuous ℝ _ G.path) (by
      simp only [CylinderOrbitSmooth, ← pathAverage_translation]
      apply G.orbit.continuousLinearMap_comp)
    (fun t x ↦ rawMean (pointField G.orbit t) x.1)
    (.fst' $ rawMean_continuous _ $ pfCont ·)
    (average_ae_rawMean _ _ (pfCont _) $ pointField_ae _ ·)
    $ by simp [EulerPacketProfileRecursion.angleMean, rawMean, raw_eq G]

def highPart :=
  sub G $ angleMean G

def convolution M n (f : ℕ → ℕ → VectorField) (G : ∀ i j, Field T $ f i j) :
    Field T fun z ↦ ∑ i ∈ range $ M+1, ∑ j ∈ range $ M+1,
      if i+j=n then f i j z else 0 :=
  congr (finsetSum (range $ M+1) (fun i ↦ ∑ j ∈ range (M+1), if i+j=n then f i j else 0) fun i ↦ finsetSum _ _ fun j ↦ if h : i+j=n then congr (G i j) $ by simp_all else congr (zero T) $ by simp_all) $ by simp [ite_apply]

end EulerPacketCylinderField.Field
open EulerPacketCylinderField
namespace EulerMeanPacketProvider
variable (T : ℝ) (p : IccPath T L2)

def spatialEmbeddingPath : IccPath T L2 →L[ℝ] VectorCylinderTimePath T :=
  embedding.compLeftContinuous ℝ _

theorem spatialEmbeddingPath_translation  a :
    pathTranslate a (spatialEmbeddingPath T p) =
      spatialEmbeddingPath T (pathTranslation T a.1 p) := by
  ext1
  apply embedding_translate

variable {T p} in
theorem spatialEmbeddingPath_orbit (hp : ContDiff ℝ ∞ (pathTranslation T · p)) :
    ContDiff ℝ ∞ (pathTranslate · $ spatialEmbeddingPath T p) := by
  simp [spatialEmbeddingPath_translation]
  fun_prop

namespace Forcing

variable {D raw} (G : Forcing D raw)

def toCylinderField : Field D.T raw :=
  .ofLifted (spatialEmbeddingPath D.T G.path)
    (spatialEmbeddingPath_orbit G.path_orbit)
    (fun t z ↦ pathRepresentative _ G.path_orbit t z.1)
    (pathRepresentative_smooth _ _ _ · |>.continuous.fst')
    (lift_ae _ |>.trans $ Measure.quasiMeasurePreserving_fst.ae $ pathRepresentative_ae _ _ ·)
    G.raw_rep

def vectorCylinderField := G.vectorForcing.toCylinderField

def vectorDerivativeCylinderField :=
  G.vectorDerivativeForcing.toCylinderField

theorem vectorCylinderField_time :
    TimeDerivative D.T_nn G.vectorCylinderField G.vectorDerivativeCylinderField :=
  ((embedding (V := Space)).hasFDerivAt.comp_hasDerivWithinAt _ $ velocityPath_time G ·)

end Forcing

end EulerMeanPacketProvider

namespace EulerTransversePacketProvider
namespace Forcing

variable {D : Data U} {raw} (G : Forcing D raw) (I : InitialData D)

def vectorField : Field D.T $ vector G I :=
  .clamped (fullVelocityPath G I) _

def vectorDerivativeField : Field D.T $ vectorDerivative G I :=
  .clamped (fullDerivativePath G I) _

theorem vectorField_time : TimeDerivative D.T_nn (vectorField G I) $ vectorDerivativeField G I := fun t ↦
  (Supported Space _).subtypeL.hasFDerivAt.comp_hasDerivWithinAt _ $ multiplier_hasDerivWithinAt _ t
    (EulerBoundedFieldTimeDerivative.map_hasDerivWithinAt _ _ _ _ (supportedOperatorMap ..) D.frame_derivative t) $
    ((evolution ..).solution_derivative _ _ t).congr_of_mem (fun r hr ↦ by
      simp [extendPath, projIcc_of_mem _ hr]
      rfl) t.2

end Forcing
end EulerTransversePacketProvider

-- Merged_PacketCylinderScalarGradient
namespace EulerPacketCylinderField
variable {T : ℝ}

-- Merged_PacketTimeAlgebra
namespace TimeDerivative

/-! Genuine within-interval time derivatives commute with the finite packet algebra. -/

variable {hT : 0 ≤ T} {raw raw' next next'} {G : Field T raw} {G' : Field T raw'} {H : Field T next} {H' : Field T next'} (hG : TimeDerivative hT G G')
include hG
theorem add (hH : TimeDerivative hT H H') :
    TimeDerivative hT (G.add H) $ G'.add H' := fun t ↦ (hG t).add $ hH t

theorem smul  c :
    TimeDerivative hT (G.smul c) $ G'.smul c := fun t ↦ (hG t).const_smul c

end TimeDerivative

variable (V) in
structure SpatialCoefficient (T : ℝ) (raw : Domain → V) where
  path : IccPath T $ BoundedContinuousFunction Space V
  orbit : ContDiff ℝ ∞ (translateCoefficientPath path)
  raw_eq : ∀ (t : EvolutionInterval T) x θ, raw (t,x,θ) = path t x
instance {T raw} : CoeFun (SpatialCoefficient V T raw) fun _ ↦ EvolutionInterval T → BoundedContinuousFunction Space V := ⟨(·.path)⟩

abbrev MatrixCoefficient T raw :=
  SpatialCoefficient (CLEnd Space) T raw

abbrev VectorCoefficient T (raw : VectorField) := SpatialCoefficient Space T raw

namespace MatrixCoefficient

variable {coef} {raw : VectorField} (A : MatrixCoefficient T coef)
def multiply (G : Field T raw) : Field T fun z ↦ coef z $ raw z :=
  .ofLifted (fullMultiplierMap A.path G.path) (product_orbit_contDiff _ A.orbit G.orbit)
    (fun t x ↦ A t x.1 $ pointField G.orbit t x)
    (.clm_apply (A _).continuous.fst' $ pfCont ·)
    ((full_ae _ (fieldLift $ A _) $ G _).trans $ pointField_ae G.orbit · |>.mono fun _ ↦ congrArg _)
    $ by simp [A.raw_eq, G.raw_eq]

def adjoint :
    MatrixCoefficient T fun z ↦ (coef z).adjoint :=
  ⟨pathAdjointMap A.path, by
    convert A.orbit.continuousLinearMap_comp pathAdjointMap using 1
    ext
    rfl, by
    intros
    simp [A.raw_eq]
    rfl⟩

end MatrixCoefficient

structure CoefficientData (P T : ℝ) (O : Operators) where
  period_eq : O.period = P
  interval_eq : O.interval = EvolutionInterval T
  inverse : MatrixCoefficient T O.inverseFrame
  strain : MatrixCoefficient T O.strain
  normal : VectorCoefficient T O.normal
def SpatialCoefficient.ofClamped (hT : 0 ≤ T) (A : SmoothCoefficientPath (EvolutionInterval T) V) :
    SpatialCoefficient V T fun z ↦ A (projIcc 0 T hT z.1) z.2.1 :=
  ⟨A.field, A.translation_contDiff, by simp⟩
section
open EulerMeanPacketProvider EulerTransversePacketProvider
variable (M : Data) {D : Data U} (I : InitialData D)

def sourceOperators : Operators :=
  ⟨EvolutionInterval M.T, period, fun z ↦ D.FInv (D.clamp z.1) z.2.1, D.strain, D.normalField, meanSolve M, highSolve D I, D.curlCorrector⟩

def sourceCoefficientData (hT : M.T = D.T) : CoefficientData period M.T $ sourceOperators M I :=
  ⟨rfl, rfl, hT ▸ .ofClamped _ D.FInv, hT ▸ .ofClamped _ D.M, hT ▸ .ofClamped _ D.normal⟩
end
def normalComponentMap : CLM Space $ CLEnd Space :=
  (compL ℝ Space ℝ Space scalarEmbed).comp
    (toDual ℝ Space).toContinuousLinearMap

@[simp] theorem normalComponentMap_apply m v :
    normalComponentMap m v = scalarEmbed (inner ℝ m v) := rfl

def VectorCoefficient.normalMatrix {raw} (N : VectorCoefficient T raw) :
    MatrixCoefficient T fun z ↦ normalComponentMap $ raw z :=
  ⟨mapCoefficientPath normalComponentMap N.path, N.orbit.continuousLinearMap_comp $ mapCoefficientPath normalComponentMap,
    fun _ _ _ ↦ congrArg _ $ N.raw_eq ..⟩
def pressureGradient (p : ScalarField) : VectorField := fun z ↦
  (toDual ℝ Space).symm $ (pressureJet p z).2.comp spatialInjection
theorem pressureGradient_eq_spatialDual  p  z :
    pressureGradient p z = (toDual ℝ Space).symm
      ((fderiv ℝ (fun y ↦ p (z.1,y)) z.2).comp $ inl ℝ Space ℝ) :=
  by
  simp [pressureGradient]
  ext
  simp [pressureJet_space]
abbrev JointOdd T (raw : VectorField) :=
  ∀ (t : EvolutionInterval T) x θ, raw (t,-x,-θ) = -raw (t,x,θ)

namespace JointOdd

variable {f g : VectorField} (hf : JointOdd T f)

theorem zero  T : JointOdd T 0 := by simp

include hf
theorem add (hg : JointOdd T g) : JointOdd T $ f+g := by simp [JointOdd, *, add_comm]

theorem neg : JointOdd T $ -f := by simp_all

end JointOdd
namespace Field
variable {raw raw'} (G : Field T raw) (H : Field T raw')
def spatialTransport :
    Field T fun z ↦ fderiv ℝ (fun y ↦ raw' (z.1,y)) z.2 (raw z,0) :=
  ⟨advectionPath G.orbit H.orbit, by
    simp [advectionPath]
    have := @scalarProductPath_orbit
    fun_prop, by
      simp [raw_fderiv H,raw_eq G,pf_eq ((smoothField_continuous _ $ fieldFDeriv_smooth _ $ pointField_smooth _ _).clm_apply $ (pfCont _).prodMk continuous_const) $ advectionPath_ae ..]⟩

def slowPressure {inverse}
    (A : MatrixCoefficient T inverse) p (G : Field T $ pressureGradient p) :
    Field T fun z ↦ slowPressure (inverse z) $ pressureJet p z :=
  congr (A.adjoint.multiply G) $ by
    intros
    rfl

def linearPart {strain}
    (A : MatrixCoefficient T strain) {raw raw_t}
    (G : Field T raw) (H : Field T raw_t) (hT : 0 < T)
    (hd : TimeDerivative hT.le G H) s (hs : s = EvolutionInterval T) :
    Field T fun z ↦ linearPart (strain z) $ slicedJet s raw z :=
  congr (add H $ A.multiply G) $ by
    intros
    simp_all [← slicedJet_temporal G hT H hd]
    rfl

variable (t : EvolutionInterval T) (x : Space)
include G
theorem raw_periodic :
    Function.Periodic (fun θ ↦ raw (t,x,θ)) period := by
  intro
  simp [raw_eq G]

theorem raw_angle_continuous :
    Continuous fun θ ↦ raw (t,x,θ) :=
  (raw_smooth G t).continuous.along_snd

theorem raw_fderiv_even_of_odd (hodd : JointOdd T raw) (t : EvolutionInterval T)  x  θ :
    fderiv ℝ (fun y ↦ raw (t,y)) (-x,-θ) =
      fderiv ℝ (fun y ↦ raw (t,y)) (x,θ) := by
  cases G
  simpa [hodd t] using fderiv_comp_smul (f := fun y ↦ raw (t,y.1,y.2)) (-1 : ℝ) (x := -(x,θ))

end Field
structure SpatialJetField (T : ℝ) (J : Domain → VectorJet) where
  field : Field T fun z ↦ (J z).1
  spatial_eq : ∀ (t : EvolutionInterval T) x θ v,
    (J (t,x,θ)).2 (0,v) = fderiv ℝ (fun y ↦ (J (t,y)).1) (x,θ) v

namespace SpatialJetField

variable {J K : Domain → VectorJet}

def ofField {raw} s (G : Field T raw) :
    SpatialJetField T $ slicedJet s raw :=
  ⟨G, by simp [slicedJet, joinDerivative_apply]⟩

def slowAdvection {inverse}
    (A : MatrixCoefficient T inverse) (G : SpatialJetField T J) (H : SpatialJetField T K) :
    Field T fun z ↦ slowAdvection (inverse z) (J z) $ K z :=
  ((A.multiply G.field).spatialTransport H.field).congr $
    by simp [EulerPacketPointJets.slowAdvection, spatialInjection, spatial_eq H]

def fastAdvection {normal} (N : VectorCoefficient T normal)
    (G : SpatialJetField T J) (H : SpatialJetField T K) :
    Field T fun z ↦ fastAdvection (normal z) (J z) $ K z :=
  ((N.normalMatrix.multiply G.field).scalarProduct (H.field.derivative 0) scalarProject scalarProject_norm.le).congr $
    by simp [EulerPacketPointJets.fastAdvection, angleDirection, spatial_eq H]

end SpatialJetField
structure PrefixFields (T : ℝ) (p : ℕ) (a : ℕ → Profile) where
  high : ∀ i < p, Field T (a i).high
  mean : ∀ i < p, Field T (a i).mean
  corrector : ∀ i < p, Field T (a i).corrector

variable {O : Operators} {p : ℕ} {a : ℕ → Profile} (F : PrefixFields T p a)

def PrefixFields.knownJet O (hp : 1 ≤ p) i :
    SpatialJetField T (knownJets O p a · i) := by
  refine if hi : i < p then
      if hz : i = 0 then ⟨(Field.zero T).congr ?_, ?_⟩
      else ⟨(((high F i hi).add $ mean F i hi).add $ corrector F (i-1) $ by omega).congr ?_, ?_⟩
    else if he : i = p then ⟨(corrector F (p-1) $ by omega).congr ?_, ?_⟩
    else ⟨(Field.zero T).congr ?_, ?_⟩
  all_goals
    intros
    simp_all [not_lt_of_ge, knownJets, history, velocityJet, slicedJet, joinDerivative_apply]
  simp [fderiv_fun_add, ((high F i hi).raw_smooth _).differentiable nofun _, ((mean F i hi).raw_smooth _).differentiable nofun _, ((corrector F (i-1) $ by omega).raw_smooth _).differentiable nofun _]

section
def gradientComponent (i : Fin 3) : CLM ℝ Space :=
  toSpanSingleton ℝ $ basisVector i

variable (raw : ScalarField) (p : IccPath T $ CylinderL2 ℝ) (hp : ContDiff ℝ ∞ fun a ↦ pathTranslate a p) (he : ∀ (t : EvolutionInterval T) x θ, raw (t,x,θ) = scalarPointField p hp t (x,θ))

include he
theorem scalarRaw_smooth (t : EvolutionInterval T) :
    ContDiff ℝ ∞ fun y ↦ raw (t,y) := by
  convert coverField_contDiff $ scalarPointField_smooth p hp t
  apply he

open EulerCylinderRetractRepresentative in
/-- Differentiate after the map to the requested output direction. -/
def scalarDerivativeField i (L : CLM ℝ Space) :
    Field T fun z ↦ L $ fderiv ℝ (fun y ↦ raw (z.1,y)) z.2 $ standardDirection i :=
  ((Field.ofLifted (raw := fun z ↦ L $ raw z) (pathMap L p) (pathMap_orbit_contDiff L p hp)
    (fun t ↦ L ∘ scalarPointField p hp t)
    (L.continuous.comp $ pointField_continuous _ _ p hp ·)
    ((map_ae L _).trans $ pointField_ae _ _ p hp project_embed · |>.fun_comp L)
    $ by simp [he]).derivative i).congr $ by
    simp [fderiv_fun_comp, (scalarRaw_smooth raw p hp he _).differentiable nofun _]

def scalarGradientField : Field T $ pressureGradient raw :=
  (Field.finsetSum univ _ fun i ↦ scalarDerivativeField raw p hp he i.succ $ gradientComponent i).congr $ by
      intros
      ext i
      simpa [pressureGradient_eq_spatialDual, gradientComponent, basisVector, Pi.single_apply, -toDual_symm_apply, inner_single_right]
        using toDual_symm_apply (x := basisVector i) (y := _ ∘L inl ℝ Space ℝ)

end

theorem mean_primary_integral_zero {rawB rawA normal : VectorField} (N : VectorCoefficient T normal)
    (A : Field T rawA)  s
    (hB : ∀ (t : EvolutionInterval T) x θ, rawB (t,x,θ) = rawB (t,x,0))
    (t : EvolutionInterval T)  x :
    (∫ θ in 0..period, fastAdvection (normal (t,x,θ))
      (slicedJet s rawB (t,x,θ)) (slicedJet s rawA (t,x,θ))) = 0 := by
  simp [fastAdvection, N.raw_eq, slicedJet, joinDerivative, angleDirection, hB, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ by simpa using ((A.raw_smooth t).differentiable nofun _).hasFDerivAt.comp_hasDerivAt θ (hasFDerivAt_prodMk_right x θ).hasDerivAt) $ Continuous.intervalIntegrable (by simpa using (A.derivative 0).raw_angle_continuous t x) .., (A.raw_periodic t x).eq]
variable (C : CoefficientData period T O)

section
variable (hp : 1 ≤ p) (hT : 0 < T) {corrector_t} (Ct : Field T corrector_t) (hCt : TimeDerivative hT.le (F.corrector (p-1) $ by omega) Ct) (pressure : Field T $ pressureGradient (a $ p-1).highPressure)
def PrefixFields.knownForce :
    Field T $ knownForce O p a :=
  let J := knownJet F O hp
  ((((Field.linearPart C.strain _ Ct hT hCt _ C.interval_eq).add $ .slowPressure C.inverse _ pressure).add $ (Field.convolution (p+1) p _ fun i j ↦ (J i).slowAdvection C.inverse $ J j).add $ .convolution (p+1) (p+1) _ fun i j ↦ (J i).fastAdvection C.normal $ J j).neg).congr $ by
    intros
    rfl
end
def PrefixFields.highForce
    (hp : 2 ≤ p) (hT : 0 < T) {corrector_t}
    (Ct : Field T corrector_t)
    (hCt : TimeDerivative hT.le (corrector F (p-1) $ by omega) Ct)
    (pressure : Field T $ pressureGradient (a $ p-1).highPressure)
    (newMean : Field T (meanResult O p a).1) :
    Field T $ highForce O p a :=
  let G := knownForce F C (by omega) hT Ct hCt pressure
  (G.highPart.sub $ SpatialJetField.fastAdvection C.normal (.ofField O.interval newMean) $ .ofField O.interval $ high F 1 hp).congr $ by
    simp [EulerPacketProfileRecursion.highForce, meanForce, C.period_eq]
open EulerMeanPacketProvider
variable (D : Data) (F : PrefixFields D.T p a) (C : CoefficientData period D.T O)
section
variable (hp : 1 ≤ p) {corrector_t} (Ct : Field D.T corrector_t) (hCt : TimeDerivative D.T_nn (F.corrector (p-1) $ by omega) Ct) (pressure : Field D.T $ pressureGradient (a $ p-1).highPressure)
def PrefixFields.meanForcing :
    Forcing D $ meanForce O p a :=
  let G := knownForce F C hp D.T_pos Ct hCt pressure
  have mtr a (u : LiftL2) : EulerCylinderSpatialMean.mean (translate a u) = translation a.1 (EulerCylinderSpatialMean.mean u) :=
    ext_inner_right ℝ fun v ↦ by
      rw [← translation_zero v, ← add_neg_cancel a.1, ← EulerMeanSolenoidal.translation_add]
      simp [EulerCylinderSpatialMean.mean, real_inner_smul_left, adjoint_inner_left, ← embedding_translate]
  .ofOrbitPath (pathMean G.path)
      (by
        convert (G.orbit.comp $ contDiff_prodMk_left 0).continuousLinearMap_comp $ pathMean using 1
        ext a t : 2
        exact (mtr (a,0) _).symm)
      $ by
        intro t
        rcases pointField_continuous G.orbit t with hf
        rcases average_ae_rawMean _ _ hf $ pointField_ae .. with ha
        rcases rawMean_continuous _ hf with hc
        rcases ENNReal.ofReal_ne_zero_iff.2 period_pos.out with hP
        rcases (fst_measurePreserving.map_eq ▸ (memLp_map_measure_iff hc.aestronglyMeasurable measurable_fst.aemeasurable).2 $ (Lp.memLp _).ae_eq ha).smul_measure $ ENNReal.inv_ne_top.mpr hP with hv
        simp [smul_smul, ENNReal.inv_mul_cancel hP] at hv
        have hmeq : hv.toLp = pathMean G.path t := by
          rw [← mean_embedding hv.toLp, Lp.ext $ ((lift_ae _).trans $ Measure.quasiMeasurePreserving_fst.ae hv.coeFn_toLp).trans ha.symm]
          apply (map_angleIntegral period _ (angleOrbit_continuous _) fun _ ↦ mtr ..).trans
          simp [period_pos.out.ne']
          rfl
        simp [representative_unique hc $ hmeq ▸ hv.coeFn_toLp, meanForce, C.period_eq, angleMean, rawMean, G.raw_eq]

def PrefixFields.meanResultField (hmean : O.meanSolve = meanSolve D) :
    Field D.T (meanResult O p a).1 :=
  (Classical.choice ⟨meanForcing D F C hp Ct hCt pressure⟩).vectorCylinderField.congr $ by
    simp [meanResult,hmean,meanSolve_of_admissible D ⟨meanForcing D F C hp Ct hCt pressure⟩]

end

end EulerPacketCylinderField

-- Merged_PacketTerminalDatum
open EulerIsometricAction EulerSpatialCutoffs EulerPeriodicProfile EulerGevreyCutoff EulerGevreyFunctions
namespace EulerCylinderCompact
variable (f : LiftDomain → V) {K} (hK : IsCompact K) (hs : tsupport f ⊆ K) (hf : LiftSmooth f)

def supportMass  :=
  ‖(indicatorConstLp 2 hK.isClosed.measurableSet hK.measure_ne_top 1 : Lp ℝ 2 liftMeasure)‖

include hK hs hf
theorem translation_jet (n : ℕ) :
    ContDiff ℝ n (translate · $ compactValue f hK hs hf) ∧
    ∀ C, (∀ x, ‖iteratedFDeriv ℝ n (localFieldLift f x) 0‖ ≤ C) → ∀ a,
      ‖iteratedFDeriv ℝ n (translate · $ compactValue f hK hs hf) a‖ ≤ C*supportMass hK := by
  induction n generalizing V
  use contDiff_zero.2 $ translate_continuous _
  intro C hb a
  rw [norm_iteratedFDeriv_zero, norm_map]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(compactMemLp f hK hs hf).coeFn_toLp, indicatorConstLp_coeFn (E := ℝ)] with x ha hk
  rw [ha, hk, indicator]
  split_ifs with hx
  simpa [localFieldLift] using hb x
  simpa using image_eq_zero_of_notMem_tsupport (hx $ hs ·)
  rename_i ih _ _
  rcases le_trans (closure_minimal (Function.support_subset_iff'.2 $ fieldFDeriv_zero_outside f) $ isClosed_tsupport _) hs with hds
  rcases fieldFDeriv_smooth f hf with h'
  rcases ih _ hds h' with ⟨hsmooth, hbnd⟩
  have hd a : HasFDerivAt (translate · $ compactValue f hK hs hf) (derivativeBundling liftMeasure $ translate a $ compactValue _ hK hds h') a :=
    have ⟨C, hC⟩ := (smoothField_continuous _ h').bounded_above_of_compact_support
      $ hK.of_isClosed_subset (isClosed_tsupport _) hds
    have hS := hK.add $ (isCompact_closedBall 0 1).image coveringMap_isOpenQuotient.continuous.neg
    (hasFDerivAt_all _ translate_add _ _ (hasFDerivAt_of_dominated _ _
      (MemLp.coeFn_toLp $ (compactMemLp f hK hs hf).comp_measurePreserving $ measurePreserving_translation $ coveringMap ·)
      _ ((MemLp.coeFn_toLp _).mono
        fun x hx ↦ hx ▸ ((hf x).differentiable nofun 0).hasFDerivAt) _
      (memLp_indicator_const 2 hS.measurableSet C $ .inr hS.measure_ne_top)
      (.of_forall $ indicator_nonneg fun _ _ ↦ le_trans (norm_nonneg _) $ hC 0) $ by
        filter_upwards [closedBall_mem_nhds _ one_pos] with a ha
        nth_rw 2 [← sub_zero a]
        filter_upwards with x
        apply (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (fun b _ ↦ (hf x).differentiable nofun b) _ (mem_closedBall_self zero_le_one) ha
        intro b hb
        rw [← fderiv_localFieldLift_shift]
        exact le_indicator_apply (fun _ ↦ hC _) fun hx ↦ norm_le_zero_iff.2 $ fieldFDeriv_zero_outside f _ (hx ⟨_, hs ·, _, mem_image_of_mem _ hb, add_neg_eq_of_eq_add rfl⟩)) a).congr_fderiv $ ext fun v ↦ symm (map_translation ..)
  use contDiff_succ_iff_hasFDerivAt.2 ⟨_, by fun_prop, hd⟩
  intro C hb a
  rw [← norm_iteratedFDeriv_fderiv, fderiv_eq hd]
  apply (norm_iteratedFDeriv_comp_left _ hsmooth.contDiffAt le_rfl).trans
  grw [derivativeBundling_norm_le_one, one_mul]
  apply hbnd
  simpa [localFieldLift_fieldFDeriv, norm_iteratedFDeriv_fderiv] using hb

end EulerCylinderCompact
namespace EulerPacketTerminalDatum
open EulerCylinderCompact
section
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (δ : ℝ) (hd' : 0 < δ) (ξ : U)

def scalarField (x : LiftDomain) :=
  innerCutoff x.1 * (profile_periodic δ).lift x.2

def field x := scalarField δ x • ξ

@[simp] theorem field_coe y (θ : ℝ) :
    field δ ξ (y,θ) = (innerCutoff y * profile δ θ) • ξ := rfl

include hd' in
theorem field_smooth x :
    ContDiff ℝ ∞ $ localFieldLift (field δ ξ) x := by
  rcases x with ⟨_, ⟨⟩⟩
  exact ((innerCutoff_contDiff.comp $ by fun_prop).mul $ (profile_contDiff δ hd').comp $ by fun_prop).smul contDiff_const

def supportSet : Set LiftDomain := tsupport innerCutoff ×ˢ univ

theorem supportSet_compact : IsCompact supportSet :=
  innerCutoff_compactSupport.prod isCompact_univ

theorem field_support : tsupport (field δ ξ) ⊆ supportSet :=
  fun _ hx ↦ ⟨tsupport_comp_subset_preimage _ continuous_fst $ tsupport_mul_subset_left $ tsupport_smul_subset_left _ _ hx, trivial⟩

def terminal : CylinderL2 U :=
  compactValue _ supportSet_compact (field_support δ ξ) $ field_smooth δ hd' ξ

theorem terminal_ae (δ : ℝ) (hd' : 0 < δ := by assumption) (ξ : U) :
    terminal δ hd' ξ =ᵐ[liftMeasure] field δ ξ :=
  (compactMemLp _ supportSet_compact (field_support δ ξ) $ field_smooth δ hd' ξ).coeFn_toLp

def jetRadius := 64 + 40 * (δ^2)⁻¹

def scalarJetCost := 3 * (9 / rawBump 0)^3 * (100 * (δ^2)⁻¹)

theorem jetRadius_nonneg : 0 ≤ jetRadius δ := by
  unfold jetRadius
  positivity

theorem scalarJetCost_nonneg : 0 ≤ scalarJetCost δ := by
  unfold scalarJetCost
  positivity [rawBump_pos_zero]

def terminalMass := supportMass supportSet_compact

theorem terminalMass_nonneg : 0 ≤ terminalMass := norm_nonneg _

variable (ι)
def wordRadius δ :=
  sobolevCoefficientRadius ι $ jetRadius δ

def wordCost q δ :=
  sobolevCoefficientAmplitude ι q (jetRadius δ) $ scalarJetCost δ * terminalMass

theorem terminal_reflection :
    reflection (terminal δ hd' ξ) = -terminal δ hd' ξ := by
  simpa using reflection_of_representative _ _ (terminal_ae δ hd' ξ) (-1) $ by
    rintro ⟨y, ⟨s⟩⟩
    erw [field_coe, field_coe, innerCutoff_even, profile_odd]
    simp
end
open EulerTransversePacketProvider
variable (D : Data U) (δ : ℝ) (hd' : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support)
variable {δ} in
def initialData : InitialData D :=
  ⟨⟨terminal δ hd' ξ,(mem_supportedSpace_ae ..).2 $ (terminal_ae ..).mono fun _ hx hn ↦ hx.trans $ image_eq_zero_of_notMem_tsupport fun h ↦ hn $ hs (field_support δ ξ h).1⟩,
  contDiff_infty.2 (translation_jet _ supportSet_compact (field_support δ ξ) (field_smooth δ hd' ξ) · |>.1),
  (average_eq_zero_iff _ _ (smoothField_continuous _ $ field_smooth δ hd' ξ) $ terminal_ae ..).2 $ by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := period) (profile δ) period
    simp_all [period, (profile_periodic δ).sub_eq', profile_odd, CharZero.neg_eq_self_iff, field, scalarField]⟩

theorem wordCost_nonneg  q  δ : 0 ≤ wordCost ι q δ :=
  sobolevCoefficientAmplitude_nonneg _ _ _ (jetRadius_nonneg δ) $ mul_nonneg (scalarJetCost_nonneg δ) terminalMass_nonneg

theorem initialData_common_radius (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) q (hd1 : δ ≤ 1) {R} (hR : wordRadius ι δ ≤ R) n :
    block directions q (translate ·
      ((initialData D hd' ξ hs).value : CylinderL2 U)) n 0 ≤
      wordCost ι q δ*norm ξ*majorant R 0 n := by
  rcases jetRadius_nonneg δ with hJ
  refine le_trans (le_mul_of_one_le_left (block_nonneg ..) $ one_le_pow₀ one_le_two) $ le_trans (coefficientBlock_of_tensor_bound hd (initialData ..).orbit (C := norm ξ * scalarJetCost δ * terminalMass) hJ (by positivity [scalarJetCost_nonneg δ, terminalMass_nonneg]) (fun k a ↦ le_of_le_of_eq ((translation_jet _ supportSet_compact (field_support δ ξ) (field_smooth δ hd' ξ) k).2 _ ?_ a) $ mul_right_comm ..) n 0) ?_
  rintro ⟨y, ⟨s⟩⟩
  apply le_trans $ (toSpanSingleton ℝ ξ).norm_iteratedFDeriv_comp_left ((innerCutoff_contDiff.comp $ by fun_prop).mul $ (profile_contDiff δ hd').comp $ by fun_prop).contDiffAt natCastLeInftyPS
  rw [norm_toSpanSingleton, mul_assoc]
  gcongr
  have := rawBump_pos_zero
  have := innerCutoff_contDiff
  apply product_bound _ _ (by fun_prop) ((profile_contDiff δ hd').comp $ contDiff_const.add contDiff_snd) hJ ?_ ?_
  intro k b
  apply clm_fst_jet_bound (innerCutoff_contDiff.comp $ contDiff_const.add contDiff_id) (.id ℝ ℝ) norm_id_le
  intro c
  erw [iteratedFDeriv_comp_add_left]
  grw [innerCutoff_gevrey]
  unfold majorant jetRadius
  bound
  intro k b
  have := affine_composition_bound _ (profile_contDiff δ hd') _ s _ _ 1 ?_ ?_ (norm_snd_le ℝ Space ℝ) (profile_gevrey δ hd' hd1) k b
  simp [add_comm _ s, majorant, jetRadius] at *
  exact le_trans this $ by bound
  iterate 4 positivity
  grw [← majorant_radius_mono _ R (sobolevCoefficientRadius_nonneg _ hJ) hR]
  unfold wordCost sobolevCoefficientAmplitude
  linarith
  exact mul_nonneg (wordCost_nonneg q δ) $ norm_nonneg ξ
end EulerPacketTerminalDatum
end
end
end
