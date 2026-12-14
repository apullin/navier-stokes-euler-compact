import Euler.PacketRescaling
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Cases

/-!
# Assembly of the Euler singularity

Initial packet fields and supports, regularized flows, frame renewal and physical geometry,
activation, parent–child packet data, stage states and costs, source-scale choices, and the
packet induction producing the compactly supported singular solution.
-/

open ContinuousLinearMap EulerAllOrderCorrectionData EulerAllOrderCorrectionData.FieldTower EulerAllOrderDriftCorrection EulerContinuousTimeIntegral EulerCorrectionAssembly EulerCylinderCoordinates EulerCylinderGraphGevrey EulerCylinderPathProduct EulerCylinderSobolevSpace EulerCylinderSpatialEmbedding EulerCylinderSpatialMean EulerElapsedTimePathGluing EulerFiniteGrades EulerGevrey EulerGevreyComposition EulerGevreyGrowthCoefficient EulerGevreyMetricEstimate EulerGraphInvariantFlow EulerGraphPressurePotential EulerGraphPullback EulerInitialTimePrimitive EulerLagrangian EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpTranslation EulerMeanCoefficients EulerMeanCutoffCurl EulerMeanHarmonic EulerMeanSolenoidal EulerMeanTimeTranslation EulerMetricTransport EulerNonlinearEnergyConstants EulerOperatorGevreyCalculus EulerPacketCoarseMajorant EulerPacketCofactor EulerPacketCoordinates EulerPacketCorrectionCoefficients EulerPacketCorrectionPrimitive EulerPacketCrossProduct EulerPacketCylinderField EulerPacketExistence EulerPacketFiniteFrequency EulerPacketFirstPressureSign EulerPacketFiveCost EulerPacketForwardCommonRadius EulerPacketFrameQuantitative EulerPacketFrameRenewal EulerPacketFrameStability EulerPacketGeometryLowBounds EulerPacketGraphHessian EulerPacketInverseFlowGevrey EulerPacketMovingFrame EulerPacketNormalizedPrimary EulerPacketParentLabelBounds EulerPacketParentMeanBudget EulerPacketParentMeanCoercivity EulerPacketParentPhysicalBudgets EulerPacketPhysicalGevrey EulerPacketPhysicalTransform EulerPacketPiola EulerPacketPointJets EulerPacketPressure EulerPacketProfileRecursion EulerPacketRadiusPolynomial EulerPacketRay EulerPacketShiftArithmetic EulerPacketSourcePropagator EulerPacketSourceRadius EulerPacketSourceScales EulerPacketSourceTime EulerPacketTailBound EulerPacketTerminalDatum EulerPacketTimeProfile EulerParameterWordGevrey EulerParentCoefficientPolynomial EulerPeriodicProfile EulerPolynomialCost EulerRescaling EulerScale EulerSmoothBanachFlow EulerSmoothFlowGevrey EulerSmoothLimit EulerSobolevCoefficientPressure EulerSobolevGevreyOperators EulerSobolevPointEvaluation EulerSpatialCutoffs EulerTerminalTimePrimitive EulerTimeH1GeneratorBounds EulerTimeIntervalRestriction EulerTimeLp EulerTransverseBoundedFrame EulerTransverseEndpointBounds EulerTransverseEndpointDifference EulerTransverseEndpointEnergy EulerTransverseEndpointMomentum EulerTransverseEndpointVelocity EulerTransverseFixedEndpoint EulerTransverseFixedSpaceInverse EulerTransverseFrameCoordinates EulerTransverseGeneratorDifference EulerTransverseGramInverse EulerTransverseHistoryBounds EulerTransverseInitialCoordinates EulerTransverseMomentumRegularity EulerTransversePacketJoin EulerTransversePacketPrimary EulerTransversePacketProvider EulerTransverseSourceCoefficientPath EulerVectorCalculus EulerVolterraConvolution Filter InnerProductSpace MeasureTheory Metric Real
open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace Topology
open Set hiding unit
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
section
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
section
open EulerLpFiniteTensor EulerMeanClassical EulerMeanOrdinaryLift EulerMeanSmoothRepresentative EulerMeanSobolevBoundedField EulerSmoothFieldSobolevTime Finset Function


-- Merged_PacketFieldPhysicalSobolev

/-! Fixed physical Sobolev bounds from the genuine all-order cylinder
word bounds. The constants are finite polynomials at each fixed order;
the oscillating phase costs only the indicated power of its frequency. -/

namespace EulerPhysicalL2Scaling

variable {R : Type*} [CommSemiring R]
def jetCostModel (C : ℝ →+* R) r m :=
  ∑ n ∈ range (m+1), r^n*C ((n.factorial : ℝ)^2)

def physicalDerivativeCostModel (C : ℝ →+* R) P r c m :=
  ∑ n ∈ range (m+1), (4*c)^n*C (sqrt (2/P+2*P))*jetCostModel C r (n+1)

def physicalDerivativeCost := physicalDerivativeCostModel $ RingHom.id ℝ

end EulerPhysicalL2Scaling

-- Merged_PacketInitialFields
namespace EulerPacketInitial


def timeSlice (t : ℝ) (f : VectorField) : VectorField := fun z ↦ f (t,z.2)
attribute [local simp] fieldSum timeSlice

section
variable (N κ t) (a : ℕ → Profile)
def highGrade :=
  assemble N (fun i ↦ timeSlice t (a i).high) fun i ↦ timeSlice t (a i).corrector

def meanGrade :=
  truncate N fun i ↦ timeSlice t (a i).mean

def high : VectorField :=
  fieldSum (N+1) κ $ highGrade N t a

def mean : VectorField :=
  fieldSum (N+1) κ $ meanGrade N t a

theorem fieldSum_eq (u : ℕ → VectorField) : fieldSum N κ u = evaluate N κ u := by
  funext
  simp [evaluate]

theorem mean_eq :
    mean N κ t a = fieldSum N κ fun i ↦ timeSlice t (a i).mean := by
  unfold mean meanGrade
  simp [fieldSum_eq, evaluate_truncate_extend]
end

variable {T hT N} {a : ℕ → Profile} {support}

open EulerPhysicalL2Scaling
theorem scale_support {ell R} (hell : 0 < ell) {f : Space → Space} (hz : ∀ y, R < ‖ell • y‖ → f y = 0) :
    tsupport (scale ell f) ⊆ closedBall 0 R :=
  closure_minimal (support_subset_iff'.2 $ by simp_all [scale, ne_of_gt hell]) isClosed_closedBall

section
variable (G : ∀ i ≤ N, ProfileRegularity T hT support $ a i) (t : Icc 0 T) (n)
include G
open Field
def meanGradeField : Field T $ meanGrade N t a n :=
  truncateFamily N _ (G · · |>.mean.freeze t) n

def highField κ : Field T $ high N κ t a :=
  evaluateFamily (N+1) κ _ $ assembleFamily N _ _ (G · · |>.high.freeze t)
    (G · · |>.corrector.freeze t)

def meanField κ : Field T $ mean N κ t a :=
  evaluateFamily (N+1) κ _ $ meanGradeField G t

theorem high_scaled_support κ k m ell (hell : 0 < ell) R (hs : support ⊆ closedBall 0 R) :
    tsupport (scale ell fun x ↦ high N κ t a (t,(x,k*inner ℝ m x))) ⊆
      closedBall 0 (ell*R) :=
  scale_support hell fun y hy ↦ by
    have := mt (@hs y) $ by simp_all [norm_smul, abs_of_pos]
    unfold high highGrade
    rw [fieldSum_eq, evaluate_assemble]
    simp (disch := grind) [evaluate, (G _ _).high_zero, (G _ _).corrector_zero]
end

-- Merged_PacketInitialBounds

/-! Initial high and mean estimates retain their distinct small factors.
The only truncation-dependent quantity is the already controlled tail base. -/

-- Merged_PacketInitialPhysical

/-! The high initial increment retains its small amplitude, while the
mean initial increment is O(k⁻²) without any oscillatory-graph loss. -/

variable (R H : ℝ)
def highCost := fixedVelocityGradeCost R H 1+fixedVelocityGradeCost R H 2+1
def meanCost  := fixedVelocityGradeCost R H 2+2

-- Merged_PacketInitialSupport
end EulerPacketInitial

open EulerLpTranslation.SmoothL2Field EulerNoncompactTransport
namespace EulerOrdinarySobolev
section
attribute [local ext] field_ext
section
variable (A B : SmoothL2Field Space)
theorem jetLp_eq_word_reassembly n :
    jetLp A n=tensorLpReassembly volume n (toLp $ wordField A ·) :=
  Lp.ext $ (jetLp_ae _ _).trans (tensorLpReassembly_eq_ae volume n (wordField_field A · ▸ toLp_ae _ :)).symm

def ordinaryTensorOperator q :=
  (tensorLpReassembly (V := Space) (volume : Measure Space) q).comp $ pi ordinaryWordOperator

theorem ordinaryTensorOperator_apply q :
    ordinaryTensorOperator q (ordinarySobolev q A.toLp A.translation_contDiff)=jetLp A q := by
  simp [jetLp_eq_word_reassembly, ordinaryTensorOperator, ordinaryWordOperator_apply]

def solenoidalField  :=
  smoothL2Field (solenoidalProjection A.toLp) $ solenoidal_orbit A

theorem solenoidalField_word {n} (w : Fin n → _) :
    toLp (wordField (solenoidalField A) w)=solenoidalProjection (wordField A w).toLp := by
  rw [word_toLp_eq_orbit,projection_word]
  simp [solenoidalField]

theorem projection_eq_self {u} (h : u ∈ solenoidalSpace) : solenoidalProjection u = u :=
  solenoidalSpace.starProjection_eq_self_iff.mpr h

def pressureField :=
  fieldSub (solenoidalField $ advectionField A A) $ advectionField A A

def projectedRhs :=
  fieldNeg $ solenoidalField $ advectionField A A

@[simp] theorem projectedRhs_toLp :
    toLp (projectedRhs A) = -solenoidalProjection (advectionField A A).toLp := by
  simp [projectedRhs,toLp_fieldNeg,solenoidalField]

theorem pressureField_mem_gradient : toLp (pressureField A) ∈ EulerMeanSolenoidal.gradientSpace := by
  simp [pressureField, toLp_fieldSub, sub_mem_comm_iff, sub_solenoidalProjection_mem_gradient, solenoidalField]

theorem projectedRhs_field x :
    projectedRhs A x = -fderiv ℝ A x (A x)-pressureField A x := by
  unfold projectedRhs pressureField
  simp
  abel

theorem jetLp_fieldSub n :
    jetLp (fieldSub A B) n=jetLp A n-jetLp B n :=
  jetLp_subField A B n

theorem advection_difference :
    fieldSub (advectionField A A) (advectionField B B)=
      addField (advectionField (fieldSub A B) A) (advectionField B $ fieldSub A B) := by
  ext
  simp [funext $ fieldSub_field A B, fderiv_fun_sub, (smooth _).differentiable nofun _]

end
section
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] (A : K → SmoothL2Field Space) (hA : ∀ n, Continuous fun t ↦ jetLp (A t) n) (n)
include hA
theorem solenoidalField_continuous :
    ContinuousL2Jets fun t ↦ solenoidalField $ advectionField (A t) $ A t := by
  intro
  simp_rw [jetLp_eq_word_reassembly,solenoidalField_word, ← ordinaryWordPath_apply _ $ advection_jet_continuous A hA]
  fun_prop

theorem pressureField_continuous :
    Continuous fun t ↦ jetLp (pressureField $ A t) n :=
  continuous_jetLp_addField (solenoidalField_continuous A hA) (continuous_jetLp_mapField _ _ $ advection_jet_continuous A hA) n

theorem projectedRhs_continuous :
    Continuous fun t ↦ jetLp (projectedRhs $ A t) n :=
  continuous_jetLp_mapField _ _ (solenoidalField_continuous A hA) n
end
section
open EulerSobolevCauchyInterpolation
variable {T : ℝ}
section
variable {A : Icc 0 T → SmoothL2Field Space} (hA : ∀ n, Continuous fun t ↦ jetLp (A t) n)
def fieldPath : ContinuousMap (Icc 0 T) L2 :=
  ⟨_, continuous_toLp A $ hA 0⟩

def jetPath n :
    C(Icc 0 T,Lp (CMLM n Space Space) 2 (volume : Measure Space)) :=
  ⟨_, hA n⟩

def projectedRhsPath :=
  fieldPath $ projectedRhs_continuous A hA
end
variable (hT : 0 ≤ T) (A : ℕ → Icc 0 T → SmoothL2Field Space) (hA : ∀ k n, Continuous fun t ↦ jetLp (A k t) n)
structure SmoothLimitData where
  field : Icc 0 T → SmoothL2Field Space
  field_continuous : ContinuousL2Jets field
  fieldPath_convergence : Tendsto (fieldPath $ hA ·) atTop $
    𝓝 $ fieldPath field_continuous
  jetPath_convergence : ∀ n, Tendsto (fun k ↦ jetPath (hA k) n) atTop $
    𝓝 $ jetPath field_continuous n

open ContinuousMap in
def smoothLimitData (hb : ∀ n, ∃ M, ∀ k t, ‖jetLp (A k t) n‖ ≤ M)
  (h0 : CauchySeq (fieldPath $ hA ·)) : SmoothLimitData A hA := Classical.choice $ by
  choose u hu using cauchySeq_tendsto_of_complete h0
  let lift := iccMap T ordinaryLift
  have hEq q X hX : iccMap T (valueOperator q) (sobolevPath X hX q) = lift (fieldPath hX) := by
    ext : 1
    apply ordinarySobolev_value
  have := nonempty_Icc_subtype hT
  choose v hv using fun q ↦ cauchySeq_tendsto_of_complete $ show CauchySeq fun k ↦ sobolevPath _ (hA k) q by
    convert ← cauchy_restrict_of_value q.lt_succ_self T _ (fun k ↦ sobolevPath _ (hA k) $ q+1) (fun k ↦ (norm_le_of_nonempty _).mpr fun t ↦ le_trans (ordinarySobolev_norm_le ..) $ mul_le_mul_of_nonneg_left (sum_le_sum fun n _ ↦ le_trans (norm_iteratedFDeriv_translation_le ..) $ (hb n).choose_spec k t) $ sqrt_nonneg _) (by simpa [hEq, comp_def] using lift.uniformContinuous.comp_cauchySeq h0)
    ext : 1
    apply value_injective
    erw [value_restrictOperator]
    simp [sobolevPath]
  let B := FieldTower.mk _ v fun q ↦ DFunLike.congr_fun $ tendsto_nhds_unique ((iccMap T (valueOperator q)).continuous.seqContinuous $ hv q) $ by simpa [comp_def,hEq] using lift.continuous.seqContinuous hu
  have hLp t : toLp (zeroGraphField B t) = u t := by
    choose f hf hfa using exists_smooth_of_lift _ _ (pointField_smooth B t) $ pointField_ae B t
    exact Lp.ext $ (toLp_ae _).trans $ by simpa [EventuallyEq, pointField_unique B t (by fun_prop) $ (lift_ae _).trans $ Measure.quasiMeasurePreserving_fst.ae hfa, coveringMap] using hfa.symm
  exact ⟨.mk _ B.zeroGraphField_jetLp_continuous ((ext hLp : fieldPath _ = u) ▸ hu) fun n ↦ by
    let C := iccMap T (ordinaryTensorOperator n)
    have ha X hX : C (sobolevPath X hX n) = jetPath hX n := by
      ext : 1
      apply ordinaryTensorOperator_apply
    simpa [comp_def, ha, show v n = sobolevPath _ B.zeroGraphField_jetLp_continuous n by
      ext : 1
      apply value_injective
      erw [ordinarySobolev_value,hLp,value_eq B]
      rfl] using C.continuous.seqContinuous $ hv n⟩

variable {A hA} in
theorem SmoothLimitData.toLp_convergence (L : SmoothLimitData A hA) t :
    Tendsto (toLp $ A · t) atTop $ 𝓝 $ toLp $ field L t :=
  L.fieldPath_convergence.eval_const t

theorem advection_norm_velocity (U W : SmoothL2Field Space) K
    (hK : ∀ x, ‖U x‖ ≤ K) :
    ‖toLp $ advectionField U W‖ ≤ K*norm W.derivative.toLp := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [toLp_ae $ advectionField U W, toLp_ae W.derivative] with x ha hw
  grw [ha,hw,advectionField_field,le_opNorm,hK,mul_comm]
  rfl

theorem variable_linear_stability
    {X X' : ℝ → ℝ} C (K : ContinuousMap (Icc 0 T) ℝ)
    (hcont : ContinuousOn X $ Icc 0 T)
    (hder : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (X' t) (Icc 0 T) t)
    (hineq : ∀ t ∈ Ico 0 T, X' t ≤ C*extendPath hT K t*X t)
    (t : Icc 0 T) :
    X t ≤ X 0*exp (C*realIntegral hT K t) := by
  have hE r := ((realIntegral_hasDerivAt T hT K r).const_mul $ -C).exp
  simpa [exp_neg, mul_inv_le_iff₀, exp_pos] using image_le_of_deriv_right_le_deriv_boundary
    (hcont.mul $ HasDerivAt.continuousOn fun r _ ↦ hE r)
    (fun r hr ↦ ((hder r hr).mul (hE r).hasDerivWithinAt).mono_of_mem_nhdsWithin $ Icc_mem_nhdsGE_of_mem hr)
    (by
      unfold realIntegral
      simp) continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const ..)
    (fun r hr ↦ by nlinarith [hineq r hr, exp_pos $ -C*realIntegral hT K r]) t.2

def _root_.EulerSmoothL2Series.limitOfSummableSteps (A : ℕ → SmoothL2Field Space)
    (hA : ∀ q, Summable fun n ↦ tensorNorm q (subField (A (n+1)) (A n))) :
    SmoothLimitData (fun n (_ : Icc (0 : ℝ) 0) ↦ A n) (fun _ _ ↦ continuous_const) :=
  smoothLimitData le_rfl _ _ (fun j ↦ ⟨_, fun n _ ↦ le_csSup (cauchySeq_of_dist_le_of_summable _
    (by
      intro
      simp [dist_eq_norm', jetLp_subField, tensorNorm, sum_range_succ]
      positivity) $ hA j).norm_bddAbove $ mem_range_self n⟩) $ cauchySeq_of_dist_le_of_summable _ (by
    intro
    unfold tensorNorm fieldPath
    simp [ContinuousMap.norm_le, dist_eq_norm', norm_jetLp_zero]
    rfl) $ hA 0

theorem pointwise_derivative_of_l2
    {A B : Icc 0 T → SmoothL2Field Space}
    (hA : ∀ n, Continuous fun t ↦ jetLp (A t) n)
    (hB : ∀ n, Continuous fun t ↦ jetLp (B t) n)
    (hd : ∀ t (ht : t ∈ Ioo 0 T), HasDerivAt (toLp $ A $ projIcc 0 T hT ·) (B ⟨t,ht.1.le,ht.2.le⟩).toLp t)
    t x :
    HasDerivWithinAt (fun r ↦ (A $ projIcc 0 T hT r) x) (B t x) (Icc 0 T) t := by
  simpa [comp_def, extendPath, sobolevPath, observation_apply] using (observation 3 le_rfl (x,0)).hasFDerivAt.comp_hasDerivWithinAt _ $ EulerInjectivePathDerivative.hasDerivWithinAt_of_injective_map (valueOperator 3) value_injective T hT (sobolevPath _ hA 3) (sobolevPath _ hB 3) (fun r hr ↦ by simpa [comp_def, extendPath, sobolevPath, show ⇑(valueOperator 3) = value from rfl, projIcc_of_mem, Ioo_subset_Icc_self hr] using ordinaryLift.hasFDerivAt.comp_hasDerivAt r $ hd r hr) t
end

theorem production_le {A Q s C}
    : (∀ n ≤ s, ∀ w : Fin n → _, ∃ c, ⟪toLp $ wordField Q w,toLp $ wordField A w⟫ = -⟪c,toLp $ wordField A w⟫ ∧ norm c ≤ 3*2^n*(C*√(wordEnergy s A))) →
    integerEnergyProduction s A Q ≤ 6*C*(∑ n ∈ range (s+1), 6^n)*wordEnergy s A :=
  fun h ↦ le_of_le_of_eq (mul_le_mul_of_nonneg_left (sum_le_sum fun n hn ↦ have hn := mem_range_succ_iff.1 hn
    sum_le_sum fun w _ ↦ let ⟨c, he, hc⟩ := h n hn w
    (real_inner_comm _ _).trans_le $ he ▸ le_trans (neg_le_abs _) $ le_trans (abs_real_inner_le_norm _ _) $ mul_le_mul_of_nonneg hc (wordBound_sqrt_energy s A n hn w) (norm_nonneg _) $ sqrt_nonneg _) zero_le_two) $ by
    simp [mul_pow, mul_sum, sum_mul, show (6:ℝ) = 3*2 by norm_num]
    ring_nf
    simp [wordEnergy_nonneg]

namespace Evolution
open Fin
variable {T hT} (U : Evolution T hT) (t : Icc 0 T)

def restrictTime S (hS : 0 ≤ S) (hST : S ≤ T) : Evolution S hS where
  velocity t := velocity U $ initialInclusion hST t
  pressureForce t := pressureForce U $ initialInclusion hST t
  velocity_continuous n := (velocity_continuous U n).comp $ map_continuous _
  pressure_continuous n := (pressure_continuous U n).comp $ map_continuous _
  solenoidal _ := solenoidal U _
  gradient _ := gradient U _
  time_law t ht x := by
    apply (time_law U t _ x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht]
    intros
    rw [projIcc_of_mem, projIcc_of_mem]
    rfl
    grind
    grind

def velocityPath :=
  ordinaryWordPath U.velocity U.velocity_continuous elim0

theorem proj_p : solenoidalProjection (toLp $ pressureForce U t) = 0 :=
  by simp [solenoidalProjection_eq_zero_iff, gradient U]

attribute [local simp] wordField_neg wordField_add toLp_fieldNeg toLp_addField inner_add_left toLp_fieldSub inner_sub_left derivative_field extendPath transportCommutator eulerRhs advection_inner_zero wordDerivative pressure_pairing_zero projection_word proj_p
theorem velocityPath_extend :
    extendPath hT U.velocityPath = (toLp $ velocity U $ projIcc 0 T hT ·) := by
  funext
  unfold velocityPath
  simp

theorem velocityPath_hasDerivWithinAt t :
    HasDerivWithinAt (extendPath hT U.velocityPath) (derivative U t).toLp (Icc 0 T) t :=
  velocityPath_extend U ▸ ordinaryWord_hasDerivWithinAt hT U.velocity_continuous
    U.derivative_continuous (by simpa using time_law U) elim0 t

theorem derivative_toLp_projected (hpos : 0 < T) t :
    toLp (derivative U t) = toLp (projectedRhs $ velocity U t) := by
  rcases velocityPath_hasDerivWithinAt U t with hu
  have := solenoidalProjection.hasFDerivAt.comp_hasDerivWithinAt _ hu
  simp [comp_def, velocityPath_extend, projection_eq_self, solenoidal U, derivative] at *
  exact (uniqueDiffOn_Icc hpos t t.2).eq_deriv _ hu this

def gradientNormPath : ContinuousMap (Icc 0 T) ℝ :=
  ⟨fun t ↦ ‖finiteField (velocity U t).derivative‖,
    (continuous_finiteField
      $ continuous_jetLp_derivative _ U.velocity_continuous).norm⟩


theorem pointwise_gradient_le x :
    ‖fderiv ℝ (velocity U t) x‖ ≤ gradientNormPath U t :=
  (finiteField_apply (velocity U t).derivative x ▸ (finiteField _).norm_coe_le_norm x :)

def gradientIntegral :=
  realIntegral hT U.gradientNormPath t

open PiLp in
theorem h3_energy_gradientIntegral :
    wordEnergy 3 (velocity U t) ≤ wordEnergy 3 (velocity U ⟨0,le_rfl,hT⟩)*
      exp (gradientEnergyConstant*gradientIntegral U t) := by
  have hb s : integerEnergyProduction 3 (velocity U s) (derivative U s) ≤ gradientEnergyConstant*gradientNormPath U s*wordEnergy 3 (velocity U s) := by
    rcases pointwise_gradient_le U s with hK
    rcases solenoidal U s with hA
    unfold derivative
    generalize gradientNormPath U s = K, velocity U s = A at *
    rcases le_trans (norm_nonneg _) $ hK 0 with hK0
    have h1 (w : Fin 1 → _) x : ‖wordField A w x‖ ≤ K := le_of_le_of_eq (le_of_opNorm_le _ (hK x) _) $ by simp
    have L N : WordBound 3 N A → LeafBound A A 1 4 (9*K*N) := by
      intro hN k l w v i
      intros
      unfold coordinateProduct
      have := wordBound_nonneg hN
      obtain rfl | rfl | ⟨rfl, rfl⟩ : k = 1 ∨ l = 1 ∨ k = 2 ∧ l = 2 := by omega
      grw [scalarProduct_norm_left (le_trans (norm_apply_le _ i) $ h1 w ·), hN l (by omega) v]
      nlinarith
      grw [scalarProduct_norm_right $ h1 v, ← wordField_map, wordBound_coordinate hN i k (by omega) w]
      nlinarith
      let X j (u : Fin 2 → _) := toLp $ let W := wordField (mapField (EuclideanSpace.proj j) A) u; scalarProduct W W
      have h2 w i : ‖X i w‖ ≤ 3*K*N := by
        set u := axis $ w 0
        set C := wordField (mapField (EuclideanSpace.proj i) A) _
        set B := directionalField C u
        set S := scalarProduct B B
        set D := directionalField B u
        have : ‖toLp S‖^2 = -3*⟪toLp $ scalarProduct C S,toLp D⟫ := by
          rw [← real_inner_self_eq_norm_sq]
          convert field_directional_inner C (scalarProduct B S) u using 1
          simp_rw [field_inner]
          simp [S, B]
          ring_nf
          simp [field_inner, ← integral_neg, ← integral_const_mul, S, D, funext $ scalarProduct_field B S, fderiv_fun_mul, B.smooth.differentiable nofun _]
          congr
          ext
          ring
        change norm S.toLp ≤ _
        grw [← show norm D.toLp ≤ N from wordBound_coordinate hN i 3 le_rfl $ cons (w 0) w]
        nlinarith [neg_le_of_abs_le $ abs_real_inner_le_norm (toLp $ scalarProduct C S) $ toLp D, scalarProduct_norm_left (A := C) (B := S) fun x ↦ by
          simpa [C, wordField_map] using le_trans (norm_apply_le _ i) $ h1 _ x, norm_nonneg D.toLp, mul_nonneg hK0 $ norm_nonneg D.toLp]
      apply le_of_sq_le_sq
      rw [← real_inner_self_eq_norm_sq, field_inner, show ∫ x, inner ℝ _ _ = ⟪X i w, ∑ j, X j v⟫ by simp [X, ← toLp_sumField, field_inner, wordField_map, norm_smul, mul_pow, norm_sq_eq_of_L2, ← sq, mul_comm]]
      grw [real_inner_le_norm, norm_sum_le_of_le univ fun j _ ↦ h2 v j, h2 w i]
      simp
      nlinarith
      positivity
    grw [production_le fun n hn w ↦ ⟨_, by simp [solenoidal_representative_divergence hA A.smooth A.toLp_ae, word_solenoidal A hA, ← solenoidalProjection_eq_zero_iff], commutator_gen (L _ $ wordBound_sqrt_energy 3 A) (by positivity) (by omega) w elim0⟩]
    unfold gradientEnergyConstant
    linarith
  rcases wordEnergy_hasDerivWithinAt hT U.velocity_continuous U.derivative_continuous (by simpa using time_law U) 3 with hd
  simpa [gradientIntegral] using variable_linear_stability hT _ _ (hd ⟨·, ·⟩ |>.continuousWithinAt) (fun r hr ↦ by exact projIcc_of_mem hT (Ico_subset_Icc_self hr) ▸ hd _) (fun _ _ ↦ hb _) t

theorem velocity_norm_conserved :
    ‖toLp $ velocity U t‖=‖toLp $ velocity U ⟨0,le_rfl,hT⟩‖ := by
  have := deriv_zero_const T (by simpa [velocityPath, derivative, real_inner_comm _ $ toLp $ velocity U _, solenoidal_representative_divergence (solenoidal U _) (smooth _) $ toLp_ae _, solenoidal U, gradient U] using (velocityPath_hasDerivWithinAt U · |>.norm_sq)) t
  simpa using this

theorem sampled_h3_tendsto_of_initial_h3 (V : ℕ → Evolution T hT) (hinit : Tendsto (fun n ↦ tensorNorm 3 $ difference U (V n) ⟨0, le_rfl, hT⟩) atTop $ 𝓝 0) (times : ℕ → Icc 0 T) :
    Tendsto (fun n ↦ tensorNorm 3 $ difference U (V n) $ times n) atTop $ 𝓝 0 := by
  rcases (isCompact_range $ continuous_finsetSum (range 5) fun n _ ↦ (velocity_continuous U n).norm).bddAbove with ⟨M, hM⟩
  replace hM t n hn w := le_trans (wordBound_tensorNorm 4 _ n hn w) $ hM $ mem_range_self t
  let c := 1+1554*h3ProductConstant*(2*M+1)
  rcases (((hinit.add tendsto_one_div_add_atTop_nhds_zero_nat).pow 2).const_mul 40).mul_const $ exp $ T*c with hc
  simp at hc
  refine squeeze_zero' (by simp [tensorNorm_nonneg]) ?_ $ by simpa using hc.sqrt.const_mul 40
  filter_upwards [hc.eventually $ eventually_le_nhds one_pos] with k hs
  generalize times k = t, V k = W at *
  generalize hx : tensorNorm 3 _ + _ = e at *
  have hinit : _ < e := hx ▸ lt_add_of_pos_right _ $ by positivity
  rcases (tensorNorm_nonneg 3 _).trans_lt hinit with he'
  have := wordBound_nonneg $ hM t
  have := h3ProductConstant_nonneg
  have hD t D : D = difference U W t → wordEnergy 3 D ≤ 1 → integerEnergyProduction 3 D (fieldSub (derivative W t) $ derivative U t) ≤ wordEnergy 3 D*(c-1) := by
    intro hDd h1
    unfold difference at hDd
    rcases wordBound_sqrt_energy 3 D with hX
    rw [show fieldSub _ _ = fieldNeg (addField (fieldSub (pressureForce W t) $ pressureForce U t) $ addField (advectionField D $ velocity U t) $ advectionField (velocity W t) D) by
      ext
      simp [hDd, funext $ fieldSub_field _ _, fderiv_fun_sub, (smooth _).differentiable nofun _]
      abel]
    refine (production_le (C := (c-1)/1554) fun n hn w ↦ ⟨_, by
      simp [word_solenoidal D $ by simpa [hDd] using sub_mem (solenoidal W t) $ solenoidal U t, ← solenoidalProjection_eq_zero_iff, solenoidal_representative_divergence (solenoidal W t) (smooth _) $ toLp_ae _], le_of_le_of_eq (norm_add_le_of_le (advection_gen (fun _ _ w v i _ _ _ ↦ coordinateProduct_mixed hX (hM t) w v i $ by omega) le_rfl (Nat.lt_succ_of_le hn) w elim0 elim0) $ commutator_gen (A := velocity W t) (fun _ _ w v i _ _ _ ↦ coordinateProduct_mixed (by
        intro n hn w
        simpa [hDd, fieldSub] using norm_add_le_of_le (hM t n (by omega) w) $ (hX n hn w).trans $ sqrt_le_one.2 h1) hX w v i $ by omega) (by positivity) (Nat.lt_succ_of_le hn) w elim0) $ by ring⟩).trans_eq ?_
    ring
  rcases wordEnergy_hasDerivWithinAt hT (A := difference U W) (continuous_jetLp_addField W.velocity_continuous $ continuous_jetLp_mapField _ _ U.velocity_continuous) (continuous_jetLp_addField W.derivative_continuous $ continuous_jetLp_mapField (-1) _ U.derivative_continuous) (by
        intro t ht x
        convert! (time_law W t ht x).sub $ time_law U t ht x using 1
        simp
        abel) 3 with hd
  unfold tensorNorm
  grw [sum_le_sum fun n hn ↦ wordBound_jet_norm (wordBound_sqrt_energy 3 _) $ mem_range_succ_iff.1 hn]
  norm_num [sum_range_succ]
  grw [← projIcc_val hT t, image_le_of_deriv_right_lt_deriv_boundary (hd ⟨·, ·⟩ |>.continuousWithinAt) (by
      intro r hr
      simp [projIcc_of_mem, Ico_subset_Icc_self hr]
      exact (hd _).mono_of_mem_nhdsWithin $ Icc_mem_nhdsGE_of_mem hr) (by
      simp
      grw [wordEnergy, sum_le_sum fun n hn ↦ sum_le_sum fun w _ ↦ pow_le_pow_left₀ (norm_nonneg _) (le_trans (wordBound_tensorNorm 3 _ n (by grind) w) hinit.le) 2]
      norm_num [sum_range_succ]
      linarith) (fun r ↦ (hasDerivAt_mul_const c).exp.const_mul $ 40*e^2) (fun r hr h ↦ lt_of_le_of_lt (hD _ _ rfl $ h.trans_le $ by grw [hr.2, hs]) $ h ▸ by nlinarith [mul_pos he' $ exp_pos $ r*c]) t.2, t.2.2]
  linarith

end Evolution
end
-- Merged_OrdinaryRegularizedFlow

/-! ### Pointwise derivative from L² derivative & smooth limit evolutions -/

theorem smoothField_eq_of_toLp_eq {A B : SmoothL2Field Space} : toLp A = toLp B → A = B := by
  unfold toLp
  simpa using field_ext ∘ (Measure.eq_of_ae_eq · A.smooth.continuous B.smooth.continuous)

variable {T : ℝ} {hT : 0 ≤ T}
theorem Evolution.velocity_eq_of_initial (U V : Evolution T hT)
    (hinit : toLp (velocity V ⟨0,le_rfl,hT⟩)=toLp (velocity U ⟨0,le_rfl,hT⟩)) (t : Icc 0 T) :
    velocity V t = velocity U t :=
  smoothField_eq_of_toLp_eq $ by simpa [difference, toLp_fieldSub, sub_eq_zero] using ge_of_tendsto' (sampled_h3_tendsto_of_initial_h3 U (fun _ ↦ V) (by
    unfold difference tensorNorm
    simp [smoothField_eq_of_toLp_eq hinit, jetLp_fieldSub]) _) fun _ ↦ wordBound_toLp $ wordBound_tensorNorm 3 _

/-! ### Finite lifespan -/

variable (A : SmoothL2Field Space)
def HasEulerEvolution T :=
  ∃ hT : 0 < T, ∃ U : Evolution T hT.le, U.velocity ⟨0,le_rfl,le_of_lt hT⟩=A

structure FiniteLifespan where
  duration : ℝ
  duration_pos : 0 < duration
  shorter : ∀ S, 0 < S → S < duration → HasEulerEvolution A S
  maximal : ∀ S, duration < S → ¬ HasEulerEvolution A S

namespace FiniteLifespan

variable {A} (L : FiniteLifespan A) (S) (hS : 0 < S) (hST : S < duration L)

def evolution  :=
  (shorter L S hS hST).choose_spec.choose

theorem evolution_initial :
    (evolution L S hS hST).velocity ⟨0,le_rfl,hS.le⟩ = A :=
  (shorter L S hS hST).choose_spec.choose_spec

end FiniteLifespan

/-! ### Mollified regularized Euler ODE & local existence -/

def regularizedTime :=
  (2*(1+tameEnergyConstant 3)*(1+wordEnergy 3 A))⁻¹

theorem regularizedTime_pos : 0 < regularizedTime A := by
  unfold regularizedTime
  positivity [tameEnergyConstant_nonneg 3, wordEnergy_nonneg 3 A]

structure SmoothingOperator where
  op : CLEnd L2
  smooth : ∀ u, SmoothOrbit $ op u
  translation : ∀ a u, translation a (op u) = op (translation a u)
  symmetric : ∀ u v, ⟪op u,v⟫ = ⟪u,op v⟫
  contraction : ∀ u, ‖op u‖ ≤ norm u
  solenoidal : ∀ u, op u ∈ solenoidalSpace
open EulerLpOperatorField

namespace SmoothingOperator

variable (S : SmoothingOperator)

abbrev field u := smoothL2Field (op S u) $ smooth S u


def lift q : CLM L2 (SobolevSpace q) :=
  ofSeqClosedGraph (g := {
    toFun u := ordinarySobolev q (op S u) $ smooth S u
    map_add' u v := value_injective $ by
      change _ = value _ + value _
      simp
    map_smul' c u := value_injective $ by
      change _ = c • value _
      simp }) fun u x y hu hy ↦ value_injective $ tendsto_nhds_unique ((valueOperator q).continuous.seqContinuous hy) $ ((ordinaryLift.comp S.op).continuous.congr fun _ ↦ .symm $ ordinarySobolev_value ..).seqContinuous hu

def jetMap n :=
  (ordinaryTensorOperator n).comp $ lift S n

theorem field_word A {n} (w : Fin n → _) :
    toLp (wordField (field S A.toLp) w) = op S (wordField A w).toLp := by
  simp [word_toLp_eq_orbit, ← wordDerivative_comp_clm, translation, translation_contDiff]
  rfl




def advectionEval :=
  (continuousMultilinearCurryFin1 ℝ Space Space).toLinearIsometry.toContinuousLinearMap.flip

def advection :=
  (((((fullMap volume).comp (advectionEval.compLeftContinuousBounded Space)).comp sobolevMap).comp (lift S 3)).flip.comp $ jetMap S 1).flip

def rhs u := fieldNeg $ field S $ toLp $ advectionField (field S u) $ field S u

end SmoothingOperator
def regularizer (n : ℕ) : SmoothingOperator :=
  let b : ContDiffBump (0 : Space) := ⟨cutoffScale n, 2*cutoffScale n, cutoffScale_pos n, lt_two_mul_self $ cutoffScale_pos n⟩
  let K := b.normed volume
  have hK_int u : Integrable fun y ↦ K y • translation (-y) u :=
    (b.continuous_normed.smul $ (translation_continuous u).comp continuous_neg).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.smul_right
  let mol u := ∫ y, K y • translation (-y) u
  have hmol_norm u : ‖mol u‖ ≤ ‖u‖ := (norm_integral_le_integral_norm _).trans_eq $ by simp [K, norm_smul_of_nonneg, b.nonneg_normed, integral_mul_const, b.integral_normed]
  let molCLM := LinearMap.mkContinuous {
    toFun := mol
    map_add' u v := by simp_all [mol, integral_add]
    map_smul' c u := by simp [mol, ← integral_smul, smul_comm c] }
    1 $ by simpa using hmol_norm
  have hproj u : solenoidalProjection (mol u) = mol (solenoidalProjection u) := by simp_all [mol, ← integral_comp_comm, solenoidalProjection_translation]
  have hmol_sym u v : ⟪u,mol v⟫ = ⟪mol u,v⟫ := by
    simp_all [mol, real_inner_comm v, ← integral_inner]
    rw [← integral_neg_eq_self]
    congr
    ext y
    simp [K, b.normed_neg, real_inner_smul_right, ← (translation y).inner_map_map v, EulerMeanSolenoidal.translation_add, real_inner_comm u]
  ⟨molCLM.comp solenoidalProjection,
    by
      intro
      convert (b.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) b.contDiff_normed
        (translation_continuous _).locallyIntegrable : ContDiff ℝ ∞ (convolution K _ _ volume))
      simp +zetaDelta [← LinearIsometry.integral_comp_comm, EulerMeanSolenoidal.translation_add]
      rfl,
    by simp +zetaDelta [← LinearIsometry.integral_comp_comm, EulerMeanSolenoidal.translation_add, add_comm, ← solenoidalProjection_translation],
    fun u v ↦ (hproj v ▸ hmol_sym _ v ▸ solenoidalSpace.inner_starProjection_left_eq_right u _ :),
    (le_trans (hmol_norm _) $ solenoidalProjection_apply_norm_le ·),
    (hproj · ▸ solenoidalProjection_mem _ :)⟩

open SmoothingOperator OnePoint ContinuousMap SmoothLimitData in
theorem exists_localEvolution (hA : toLp A ∈ solenoidalSpace) :
    ∃ E : Evolution (regularizedTime A) (regularizedTime_pos A).le,
      E.velocity ⟨0,le_rfl,(regularizedTime_pos A).le⟩ = A := open Fin HasDerivWithinAt ContDiffBump Differentiable in by
  rcases (regularizedTime_pos A).le with hT
  let P := projIcc 0 _ hT
  have hz X h Y := advection_inner_zero X Y $ solenoidal_representative_divergence h X.smooth X.toLp_ae
  have key S : ∃ v, v ⟨0,le_rfl,hT⟩ = A ∧ ContinuousL2Jets v ∧ ContinuousL2Jets (rhs S ∘ toLp ∘ v) ∧ ∀ t, toLp (v t) ∈ solenoidalSpace ∧ HasDerivWithinAt (toLp $ v $ projIcc 0 _ hT ·) (toLp $ rhs S $ toLp $ v t) (Icc 0 $ regularizedTime A) t := by
    have hj u n : jetLp (field S u) n = jetMap S n u := by
      simp [jetMap, lift, ← ordinaryTensorOperator_apply]
    have hS u v : advection S u v = toLp (advectionField (field S u) $ field S v) := by
      ext1
      filter_upwards [full_ae volume (advectionEval.compLeftContinuousBounded Space $ sobolevMap $ lift S 3 u) $ jetMap S 1 v,
        jetLp_ae (field S v) 1,
        toLp_ae $ advectionField (field S u) $ field S v] with x ha hb hc
      erw [ha, ← hj, hb, hc]
      simp [advectionEval, ← spaceField_apply (field S u), spaceField, lift]
    let quad := (1+‖toLp A‖)^2 • -advection S
    have hB u : ⟪u,op S $ advection S u u⟫ = 0 := by
      rw [hS,← symmetric,← smoothL2Field_toLp _ (smooth S u),real_inner_comm,hz]
      simp [solenoidal]
    let R (x : L2) := (1+‖x‖)⁻¹ • x
    have hR x : ‖R x‖ ≤ 1 := by simp [R, norm_smul, abs_of_pos, inv_mul_le_one₀, add_pos_of_pos_of_nonneg]
    rcases (lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ by
      have h2 : ‖R x-R y‖ ≤ 2*‖x-y‖ := by
        grw [show R x-R y = (1+‖x‖)⁻¹ • (x-y-(‖x‖-‖y‖) • R y) by
          simp [R]
          match_scalars
          all_goals field_simp
          ring, norm_smul, norm_sub_le, norm_smul, hR, norm_of_nonneg, norm_eq_abs, abs_norm_sub_norm_le, inv_le_one_of_one_le₀]
        linarith
        simp
        positivity
      exact le_of_le_of_eq (le_of_eq_of_le (by simp) $ norm_add_le_of_le (le_of_opNorm₂_le_of_le quad le_rfl h2 $ hR x) $ le_of_opNorm₂_le_of_le quad le_rfl (hR y) h2) $ by
        simp
        ring : LipschitzWith (4*‖quad‖₊) fun x ↦ quad (R x) $ R x).comp $ (LipschitzWith.const $ toLp A).add (op S).lipschitzWith with h
    rcases exists_global_solution (hLip := fun _ ↦ h) h.continuous.snd' 0 with ⟨z,hz0,hw⟩
    let u t := toLp (addField A $ field S $ z t)
    have hu' t : HasDerivAt u (op S $ quad (R $ u t) $ R $ u t) t := by simpa [u, toLp_addField] using ((op S).hasFDerivAt.comp_hasDerivAt t $ hw t).const_add (toLp A)
    simp [R,quad] at hu'
    have hn t : ‖u t‖=‖toLp A‖ := by
      simpa [u,hz0,toLp_addField] using is_const_of_deriv_eq_zero (hu' · |>.norm_sq |>.differentiableAt) (fun t ↦ by simpa [real_inner_smul_right,hB] using (hu' t).norm_sq.deriv) t 0
    have := continuous (hw · |>.differentiableAt)
    refine ⟨(addField A $ field S $ z ·), smoothField_eq_of_toLp_eq ?_, fun m ↦ ?_, continuous_jetLp_mapField _ _ fun j ↦ ?_,
      fun t ↦ ⟨?_, ((hu' t).congr_deriv $ by
          simp [hn,rhs,toLp_fieldNeg,← hS]
          match_scalars
          field_simp).hasDerivWithinAt.congr_of_mem
          (fun r hr ↦ projIcc_of_mem hT hr ▸ rfl) t.2⟩⟩
    all_goals simp [jetLp_addField, hj, ← hS, toLp_addField, hz0, add_mem hA, solenoidal]
    all_goals fun_prop
  choose U hU0 hUc hUd hUs hUt using (key $ regularizer ·)
  have := h3ProductConstant_nonneg
  have hfb S {q M A} (h : WordBound q M A) := (field_word .. ▸ le_trans (contraction S _) $ h · · ·)
  have hEt j m r hr : HasDerivWithinAt _ _ _ r := (wordEnergy_hasDerivWithinAt hT (hUc j) (hUd j)
      (fun r hr x ↦ (pointwise_derivative_of_l2 hT (hUc j) (hUd j) (fun r hr ↦ (hUt j _).hasDerivAt $ Icc_mem_nhds_iff.2 hr) _ x).hasDerivAt $ Icc_mem_nhds_iff.2 hr) m ⟨r,hr⟩).congr_deriv $ by rw [← projIcc_of_mem hT hr]
  have hEtame {S m q M X} (hM : WordBound (q+3) M X) (hm : m ≤ q+4) :
      integerEnergyProduction m X (rhs S X.toLp) ≤ tameEnergyConstant m*M*wordEnergy m X := by
    rcases hfb S $ wordBound_sqrt_energy m X with hE
    grw [production_le fun n hn w ↦ ⟨_, by simp [rhs, wordField_neg, toLp_fieldNeg, field_word S (advectionField _ _), ← field_word S X, symmetric, transportCommutator, toLp_fieldSub, inner_sub_left, hz (field S X.toLp) (by simp [solenoidal])], (contraction S _).trans $ commutator_gen (fun k l w v i _ _ _ ↦ if h : l ≤ q+3 then (coordinateProduct_mixed hE (hfb S hM) w v i $ by omega).trans_eq $ by ring else coordinateProduct_mixed (hfb S hM) hE w v i $ by omega) (by positivity [wordBound_nonneg hM]) n.lt_succ_self w elim0⟩]
    unfold tameEnergyConstant
    linarith
  have hbounds q : ∃ M, ∀ n t, WordBound (q+3) M $ U n t := by
    refine Nat.rec ⟨√(2*wordEnergy 3 A+1), fun j s k hk w ↦ le_trans (wordBound_sqrt_energy 3 _ k hk w) $ sqrt_le_sqrt ?_⟩ (fun q ⟨M', hM'⟩ ↦ ?_) q
    rcases tameEnergyConstant_nonneg 3 with hc
    have hfd r hr := (hasDerivAt_mul_const $ -tameEnergyConstant 3).hasDerivWithinAt.sub $ ((hEt j 3 r hr).const_add 1).inv (by unfold wordEnergy; positivity)
    rcases variable_linear_stability hT 0 1 (continuousOn hfd) (hfd · $ Ico_subset_Icc_self ·) (by
      intro r _
      simp [neg_div]
      exact div_le_of_le_mul₀ (sq_nonneg _) hc $ le_trans (hEtame (wordBound_sqrt_energy 3 _) $ by omega) $ by
        rw [mul_assoc]
        gcongr
        nlinarith [sq_sqrt $ wordEnergy_nonneg 3 $ U j $ P r, sqrt_nonneg $ wordEnergy 3 $ U j $ P r]) s with h
    have := wordEnergy_nonneg 3 A
    have := wordEnergy_nonneg 3 $ U j s
    rcases s.2.2 with hs
    unfold regularizedTime at hs
    simp [hU0] at h
    field_simp at h hs
    nlinarith [mul_le_mul_of_nonneg_left hs hc]
    constructor
    intro j t
    rcases variable_linear_stability hT _ 1 (continuousOn $ hEt j _) (hEt j _ · $ Ico_subset_Icc_self ·) (by intros; simpa [extendPath, integerEnergyProduction] using hEtame (hM' j _) le_rfl) t with hu
    simp [hU0, realIntegral, extendPath] at hu
    exact fun n hn w ↦ le_trans (wordBound_sqrt_energy _ _ n hn w) $ sqrt_le_sqrt $ hu.trans $ mul_le_mul_of_nonneg_left (exp_monotone $ mul_le_mul_of_nonneg_left t.2.2 $ mul_nonneg (tameEnergyConstant_nonneg _) $ wordBound_nonneg $ hM' j t) $ wordEnergy_nonneg _ A
  rcases hbounds 1 with ⟨M,hM⟩
  rcases wordBound_nonneg $ hM 0 $ P 0 with hM0
  let rCost := 72*h3ProductConstant*M^2
  have hadv {X Y s t K N n} (hX : WordBound s K X) (hY : WordBound t N Y) (a : Fin n → _) (h : n+3 ≤ s+t ∧ n ≤ s ∧ n < t := by omega) := advection_gen (fun _ _ w v i _ _ _ ↦ coordinateProduct_mixed hX hY w v i $ by omega) le_rfl n.lt_succ_self a elim0 elim0
  have hrhs_err n s : ‖toLp (rhs (regularizer n) $ toLp $ U n s) - toLp (projectedRhs $ U n s)‖ ≤ cutoffScale n*rCost := by
    have hreg Y M (hM : WordBound 1 M Y) : ‖solenoidalProjection Y.toLp - op (regularizer n) Y.toLp‖ ≤ 3*M*(2*cutoffScale n) := by
      let F := solenoidalField Y
      simpa [dist_eq_norm', convolution_def, F, regularizer, solenoidalField] using
          dist_normed_convolution_le (x₀ := 0) (translation_continuous F.toLp).aestronglyMeasurable fun y hy ↦ (dist_eq_norm ..).trans_le $ (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun b _ ↦ (translation_hasFDerivAt F b).differentiableAt) (by
                intro b _
                simpa using le_trans (norm_iteratedFDeriv_translation_le F 1 b) $ wordBound_jet_norm (fun k hk w ↦ solenoidalField_word Y w ▸ le_trans (solenoidalProjection_apply_norm_le _) $ hM k hk w) le_rfl) trivial trivial).trans $ mul_le_mul_of_nonneg_left (by simpa using le_of_lt hy.out) $ mul_nonneg zero_le_three $ wordBound_nonneg hM
    rcases hM n s with hMs
    rcases hfb (regularizer n) hMs with hB
    have he : WordBound 1 _ $ fieldSub (U n s) (field (regularizer n) $ toLp $ U n s) := fun k hk w ↦ by
      simpa [fieldSub,wordField_add,wordField_neg,toLp_addField,toLp_fieldNeg,sub_eq_add_neg,field_word,projection_eq_self,word_solenoidal,hUs] using hreg _ M $ wordBound_wordField (wordBound_mono hMs $ by omega) w
    simp [rhs, toLp_fieldNeg, neg_add_eq_sub]
    exact le_of_le_of_eq (le_trans (norm_sub_le_norm_sub_add_norm_sub ..) $ add_le_add (by
        rewrite [← map_sub, ← toLp_fieldSub, advection_difference, toLp_addField]
        exact le_trans (solenoidalProjection_apply_norm_le _) $ norm_add_le_of_le (hadv he hMs elim0) $ hadv hB he elim0) $ hreg _ (3*2^1*(h3ProductConstant*M*M)) fun k hk w ↦ le_trans (hadv hB hB w) $ by
          gcongr
          norm_num) $ by
      dsimp [rCost]
      ring
  have := nonempty_Icc_subtype hT
  have L := smoothLimitData hT U hUc (hbounds · |>.imp' _ fun _ h k t ↦ wordBound_jet_norm (h k t) $ by grind) $ by
    let C := 6*h3ProductConstant*M+1
    refine cauchySeq_of_le_tendsto_0' _ (fun k j hjk ↦ dist_le_iff_of_nonempty.mpr fun t ↦ ?_) $ by simpa using ((((cutoffScale_tendsto.const_mul 2).mul_const rCost).pow 2).mul_const $ exp $ C*regularizedTime A).sqrt
    let E := 2*cutoffScale k*rCost
    have hd r hr := (((hUt k ⟨r,hr⟩).sub $ hUt j ⟨r,hr⟩).norm_sq.add_const $ E^2).congr_deriv $ by rw [← projIcc_of_mem hT hr]
    rcases variable_linear_stability hT C 1 (continuousOn hd) (hd · $ Ico_subset_Icc_self ·)
        (by
          intro r _
          let p := P r
          let Xj := U j p
          let Xk := U k p
          have hP y := pressure_pairing_zero (sub_solenoidalProjection_mem_gradient y) $ sub_mem (hUs k p) $ hUs j p
          set D := toLp Xk-toLp Xj
          have := congrArg (⟪·.toLp, D⟫) $ advection_difference Xk Xj
          have := hz Xj (hUs j _) $ fieldSub Xk Xj
          have := hadv (wordBound_tensorNorm 0 $ fieldSub Xk Xj) (hM k p) elim0
          rcases (real_inner_le_norm _ D).trans $ mul_le_mul_of_nonneg_right (le_trans (norm_sub_le_of_le (hrhs_err k p) $ hrhs_err j p) $ by
            dsimp [E, cutoffScale]
            grw [← hjk]
            linarith : _ ≤ E) $ norm_nonneg D with he
          rw [real_inner_comm]
          simp only [toLp_fieldSub, toLp_addField, inner_sub_left, inner_add_left, sub_eq_zero, wordField_zero, tensorNorm, zero_add, sum_range_one, norm_jetLp_zero] at *
          simp [extendPath, C, ← hP] at he ⊢
          linarith [two_mul_le_add_sq ‖D‖ E, mul_nonneg (mul_nonneg h3ProductConstant_nonneg hM0) $ sq_nonneg E, neg_le_of_abs_le $ (abs_real_inner_le_norm _ D).trans $ mul_le_mul_of_nonneg_right this $ norm_nonneg D]) t with hlin
    simp [hU0,realIntegral,extendPath,← dist_eq_norm] at hlin
    grw [t.2.2] at hlin
    exact le_sqrt_of_sq_le $ hlin.trans' $ le_add_of_nonneg_right $ sq_nonneg E
  rcases tendsto_iff_tendstoUniformly.1 (((continuous_iff_from_nat _).1 (curry ⟨_, continuous_toLp _ $ projectedRhs_continuous (uncurry (·.elim L.field U)) (fun n ↦ (continuous_uncurry_of_continuous $ continuousMapMkNat _ _ $ jetPath_convergence L n).congr fun ⟨a, _⟩ ↦ by cases a <;> rfl) 0⟩).continuous).congr_dist $ squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_le_iff_of_nonempty.mpr fun s ↦ (dist_eq_norm' _ $ fieldPath (hUd n) s).trans_le $ hrhs_err n s) $ by simpa using cutoffScale_tendsto.mul_const rCost) with hu
  exact ⟨⟨_, _, field_continuous L, pressureField_continuous _ L.field_continuous, fun t ↦ gradientSpace.isClosed_orthogonal.isSeqClosed (hUs · t) $ toLp_convergence L t, fun _ ↦ pressureField_mem_gradient _, fun _ ht x ↦ projectedRhs_field .. ▸ (pointwise_derivative_of_l2 hT L.field_continuous
    (projectedRhs_continuous _ L.field_continuous) (fun r hr ↦ projIcc_of_mem hT (Ioo_subset_Icc_self hr) ▸ hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hu.comp P).tendstoUniformlyOn (.of_forall fun n r hr ↦ by simpa [P, fieldPath, projIcc_of_mem, Ioo_subset_Icc_self hr] using (hUt n ⟨r, Ioo_subset_Icc_self hr⟩).hasDerivAt (Icc_mem_nhds_iff.2 hr)) (fun r _ ↦ toLp_convergence L _) hr) _ x).hasDerivAt $ Icc_mem_nhds_iff.2 ht⟩, smoothField_eq_of_toLp_eq $
    tendsto_nhds_unique (toLp_convergence L _) $ by simp [hU0]⟩

end EulerOrdinarySobolev

end

section

section
open EulerPacketPrimaryFactorization

section
variable {D : Data U} {τ}
-- Merged_PacketFrameRenewalAlgebra
namespace EulerPacketMovingFrame

-- Merged_PacketIdealSize

/-!
Uniform comparison of ideal primary sizes before target.  This follows
from the actual scalar equation's prefix and weighted monotonicity.
-/

def neighborStabilityConstant := 1000000000*exp 6

theorem neighborStabilityConstant_ge : 1000000000 ≤ neighborStabilityConstant := by
  unfold neighborStabilityConstant
  norm_num
-- Merged_PacketPhysicalSize

variable (M : CLEnd Space) (r w) (F : CLEquiv Space Space) (n)
def normalizedCoupling  :=
  ⟪unit r,M (unit w)⟫

def normalizedTilt  :=
  ⟪cross (unit r) (unit w),M (unit w)⟫/normalizedCoupling M r w

theorem normalizedCoupling_eq :
    normalizedCoupling M r w = inner ℝ r (M w)/(norm r*norm w) := by
  unfold normalizedCoupling unit
  simp [real_inner_smul_left, real_inner_smul_right]
  ring
-- Merged_PacketPhysicalCompression
-- Merged_PacketPhysicalFrameRenewal
attribute [local simp] scaledRay scaledVelocity normalizedFrame rayScale velocityScale Fin.sum_univ_three scaledAction scaledVelocityEntry movingRay movingVelocity rayDenominator velocityDirectionNormSq velocityNumerator frameCrossNumerator rowAction normalizedTilt normalizedCoupling_eq real_inner_smul_right in
theorem physical_frame_formulas M m v r w
    {s0 t0 a ε τ} (ha : a ≠ 0) (hs0 : 0 < s0) (he : ε ≠ 0) :
    let z := physicalTime t0 a ε τ
    let R := scaledRay m v r s0 t0 a ε τ
    let V := scaledVelocity m v w t0 a ε τ
    let A := scaledAction M m v a ε z
    let p := V 0/V 1
    let q := V 2/V 1
    let D := rayDenominator ε (R 0) (R 1) $ R 2
    let E := velocityDirectionNormSq ε p q
    let J := velocityNumerator A (R 0) (R 1) (R 2) p 1 q
    let C := frameCrossNumerator ε (R 0) (R 1) (R 2) p q (rowAction A 0 p q) (rowAction A 1 p q) $ rowAction A 2 p q
    m z ≠ 0 → v z ≠ 0 → ⟪m z,v z⟫ = 0 → 0 < V 1 →
    ‖r z‖ = s0*sqrt D ∧ ‖w z‖ = V 1*sqrt E ∧ ⟪r z, M $ w z⟫ = s0*a*V 1*J ∧
    normalizedCoupling M (r z) (w z)/a = J/(sqrt D*sqrt E) ∧ normalizedTilt M (r z) (w z) = C/(J*sqrt E) := by
  intro z R V A p q D E J C hm hv hmv hV
  rcases unit_inner_self hm with hp
  rcases unit_inner_self hv with hq
  rcases unit_inner_zero hmv with hpq
  set P := unit $ m z
  set Q := unit $ v z
  rcases show cross Q (cross P Q) = P ∧ cross (cross P Q) P = Q by simp_all [cross, cross_cross_eq_smul_sub_smul', cross_cross_eq_smul_sub_smul, dot_eq_inner, real_inner_comm, -inner_self_eq_norm_sq_to_K] with hc
  suffices h1 : _ ∧ _ from and_assoc.1 ⟨h1, by
    simp [unit]
    generalize √D = d at *
    by_cases d = 0
    all_goals simp_all +zetaDelta [← frame_flux M hp hq hpq, frame, inner_cross_cross, hc.1 ▸ inner_cross_cross Q _, hc.2 ▸ inner_cross_cross _ P]
    field_simp
    ring_nf
    trivial⟩
  simp only [norm_eq_sqrt_real_inner, ← fun x ↦ frame_inner_expand x hp hq hpq x]
  rw [← sqrt_sq hs0.le, ← sqrt_sq hV.le]
  simp_all +zetaDelta [← sqrt_mul, sq_nonneg]
  field_simp
  ring_nf
  trivial

-- Merged_PacketPhysicalSign

/-!
The pressure numerator of the actual primary is positive.  The scale
condition `1 ≤ σ * Θ` is the source horizon condition; the smallness of the
matrix and ray errors is converted to smallness relative to `σ^2`.
-/

-- Merged_PacketPhysicalFamily
def activationDirection :=
  unit $ F.toContinuousLinearMap.adjoint n

def activationRayScale :=
  ‖F.toContinuousLinearMap.adjoint n‖⁻¹

variable {n}
theorem forward_adjoint_ne_zero (hn : n ≠ 0) :
    F.toContinuousLinearMap.adjoint n ≠ 0 := fun hz ↦
  hn $ by simpa [hz, sq] using adjoint_inner_left F.toContinuousLinearMap (F.symm n) n

variable (D) in
open Data in
theorem actual_normal_of_activation_choice {t : Icc 0 D.T} {x n}
    (hchoice : m₀ D=activationDirection (deformationEquiv D t x) n) :
    normal D t x=activationRayScale (deformationEquiv D t x) n • n :=
  ext_inner_right ℝ $ by simp [hchoice, activationDirection, activationRayScale, unit, adjoint_inner_left, real_inner_smul_left, deformationEquiv, inverse_right D]

/-- A bounded physical history size, or the numerator used to choose a
packet amplitude, gains the actual target's exponential factor. -/
theorem ratio_bound_from_target_growth {s0 Θ x target value bound}
    (hs0' : 0 < s0) (hQ' : 0 < Θ) (hbound : 0 ≤ bound) (hvalue : value ≤ bound)
    (hgrowth : s0*exp x ≤ 4*Θ*target) :
    0 < target ∧ value/target ≤ 4*Θ*bound/s0*exp (-x) := by
  have := mul_pos hs0' $ exp_pos x
  rw [exp_neg, div_le_iff₀]
  field_simp
  constructor
  all_goals nlinarith

end EulerPacketMovingFrame

namespace EulerPacketSourceGeometry
open Data

theorem lmem (h : τ < D.T) : τ ∈ Icc τ D.T := by grind

def sourceMatrix (D : Data U) x t :=
  M D (clamp D t) x

/-- The moving basis needs only the center strain on its time interval. -/
structure ParentFrame T τ (M : ℝ → CLEnd Space) where
  (B B₁ : ℝ → CLEnd Space)
  (m v : ℝ → Space)
  (c G error : ℝ)
  G_lower : 1 ≤ G
  error_nonneg : 0 ≤ error
  B_derivative : ∀ t ∈ Icc τ T, HasDerivWithinAt B (B₁ t) (Icc τ T) t
  ray_equation : ∀ t ∈ Icc τ T,
    HasDerivWithinAt m (-adjoint (B t) (m t)) (Icc τ T) t
  velocity_equation : ∀ t ∈ Icc τ T, HasDerivWithinAt v
    (-B t (v t)+(2*⟪m t,B t (v t)⟫/‖m t‖^2) • m t) (Icc τ T) t
  ray_nonzero : ∀ t ∈ Icc τ T, m t ≠ 0
  velocity_nonzero : ∀ t ∈ Icc τ T, v t ≠ 0
  tangent : ∀ t ∈ Icc τ T, ⟪m t,v t⟫=0
  B_bound : ∀ t ∈ Icc τ T, ‖B t‖ ≤ G
  B₁_bound : ∀ t ∈ Icc τ T, ‖B₁ t‖ ≤ G^2
  remainder_bound : ∀ t ∈ Icc τ T,
    ‖M t-B t-
      primaryShear c m v t • rankOne ℝ (unit $ v t) (unit $ m t)‖ ≤ error

abbrev SourceFrame (D : Data U) τ :=
  ParentFrame D.T τ $ sourceMatrix D 0

namespace ParentFrame

variable {T T' M M'}

/-- Reuse the frame when the center strain agrees on the shorter interval. -/
def transport (P : ParentFrame T τ M) (hT : T' ≤ T)
    (hM : ∀ t ∈ Icc τ T', M' t = M t) : ParentFrame T' τ M' :=
  let h := Icc_subset_Icc_right hT
  { P with
    B_derivative t ht := (B_derivative P t $ h ht).mono h
    ray_equation t ht := (ray_equation P t $ h ht).mono h
    velocity_equation t ht := (velocity_equation P t $ h ht).mono h
    ray_nonzero := subset_trans h P.ray_nonzero
    velocity_nonzero := subset_trans h P.velocity_nonzero
    tangent := subset_trans h P.tangent
    B_bound := subset_trans h P.B_bound
    B₁_bound := subset_trans h P.B₁_bound
    remainder_bound t ht := hM t ht ▸ remainder_bound P t $ h ht }

variable (P : ParentFrame T τ M)

theorem orthonormal {t} (h : t ∈ Icc τ T) : Orthonormal ℝ $ normalizedFrame P.m P.v t :=
  frame_orthonormal (unit_inner_self $ ray_nonzero P _ h) (unit_inner_self $ velocity_nonzero P _ h) $ unit_inner_zero $ tangent P _ h

def a := normalizedCoupling (B P τ) (m P τ) $ v P τ
def sigma := sqrt $ normalizedTilt (B P τ) (m P τ) $ v P τ
def shear := primaryShear P.c P.m P.v τ
def epsilon := sqrt $ a P/shear P
def horizon := a P*(T-τ)/epsilon P
def rayScale (P : SourceFrame D τ) (htau : 0 < τ) (htT : τ < D.T) :=
  activationRayScale (deformationEquiv D ⟨τ,by grind⟩ 0)
    $ cross (unit $ m P τ) $ unit $ v P τ
end ParentFrame
open ParentFrame

structure GeometryParameters (P : SourceFrame D τ) where
  y : ℝ
  coupling_lower : 1/2 ≤ a P
  shear_pos : 0 < shear P
  sigma_pos : 0 < sigma P
  sigma_small : sigma P ≤ 1/4
  epsilon_small : epsilon P ≤ 1
  y_pos : 0 < y
  y_small : y ≤ 1/2
  target_le_horizon : y⁻¹/sigma P ≤ horizon P
  short_extension : horizon P-y⁻¹/sigma P ≤ 1

namespace GeometryParameters

variable {P : SourceFrame D τ} (G : GeometryParameters P)
include G

theorem a_pos : 0 < a P := lt_of_lt_of_le one_half_pos G.coupling_lower

theorem epsilon_pos : 0 < epsilon P := sqrt_pos.2 $ div_pos G.a_pos G.shear_pos

theorem target_from_sigma : 1 ≤ G.y⁻¹ := (one_le_inv₀ G.y_pos).2 $ by linarith [y_small G]

theorem target_one : 1 ≤ G.y⁻¹/sigma P :=
  (one_le_div G.sigma_pos).2 $ by linarith [G.sigma_small, G.target_from_sigma]

theorem horizon_lower : 1 ≤ horizon P := le_trans G.target_one G.target_le_horizon

theorem growth_constant_pos : 0 < 560*horizon P^10/epsilon P :=
  by positivity [horizon_lower G, epsilon_pos G]

end GeometryParameters
def sourceRay (D : Data U) x t := normal D (clamp D t) x

def ParentFrame.sourceError {P : SourceFrame D τ} x t :=
  sourceMatrix D x t-B P t-primaryShear P.c P.m P.v t • rankOne ℝ (unit $ v P t) (unit $ m P t)

end EulerPacketSourceGeometry
end

open EulerPacketSourceGeometry
namespace EulerPacketMovingFrame
section
open EulerPacketForwardFactorization ParentFrame
variable [CompleteSpace U]
  {D : Data U} {τ} {P : SourceFrame D τ}
  {A : GeometryParameters P}

structure PhysicalGeometryData (_A : GeometryParameters P) where
  time_nonneg : 0 ≤ τ
  coordinates : Space → U
  (s₀ d lam : ℝ)
  ray_scale_pos : 0 < s₀
  slope_nonneg : 0 ≤ lam
  small : 1000000*neighborStabilityConstant*
    (16*(epsilon P*horizon P*(4*G P)^2+d))*horizon P^40 ≤ 1
  error_bound : ∀ x ∈ halfBall, ∀ t ∈ Icc τ D.T, ‖P.sourceError x t‖ ≤ d
  ray_error : ∀ x ∈ halfBall,
    let f := scaledRay P.m P.v (sourceRay D x) s₀ τ P.a P.epsilon 0
    norm3 (f 0) (f 1) (f 2-1) ≤ d
  velocity_error : ∀ x ∈ halfBall,
    let f := scaledVelocity P.m P.v
      (uncutVelocity D (coordinates x) · x) τ P.a P.epsilon 0
    |f 1-1|+|f 0+lam| ≤ d

namespace PhysicalGeometryData

variable (F : PhysicalGeometryData A)

abbrev center (_ : PhysicalGeometryData A) : {x // x ∈ halfBall} := ⟨0, by simp [halfBall]⟩
abbrev a (_ : PhysicalGeometryData A) := P.a
abbrev ε (_ : PhysicalGeometryData A) := epsilon P
abbrev σ (_ : PhysicalGeometryData A) := sigma P
abbrev Θ (_ : PhysicalGeometryData A) := horizon P
abbrev y (_ : PhysicalGeometryData A) := A.y
abbrev M (_ : PhysicalGeometryData A) (x : {x // x ∈ halfBall}) := sourceMatrix D x
abbrev r (_ : PhysicalGeometryData A) (x : {x // x ∈ halfBall}) := sourceRay D x
abbrev velocity x t :=
  uncutVelocity D (F.coordinates x) t x

abbrev w (x : {x // x ∈ halfBall}) := velocity F x

theorem time_maps (_ : PhysicalGeometryData A) :
    MapsTo (physicalTime τ P.a P.epsilon) (Icc 0 P.horizon) (Icc τ D.T) := by
  rintro s ⟨⟩
  have := A.a_pos
  have := A.epsilon_pos
  unfold horizon physicalTime at *
  constructor
  all_goals
    field_simp at *
    nlinarith

theorem d_nonneg : 0 ≤ d F :=
  le_trans (by positivity) $ velocity_error F 0 F.center.2

theorem parent_decomposition x t :
    M F x t = B P t + primaryShear P.c P.m P.v t • rankOne ℝ (unit $ v P t) (unit $ m P t) + P.sourceError x t :=
  eq_add_of_sub_eq' $ sub_add_eq_sub_sub ..

theorem initial_tilt (_ : PhysicalGeometryData A) :
    rescaledFrame P.B P.m P.v τ P.a P.epsilon 0 2 1 = P.a*sigma P^2 := by
  erw [sq_sqrt $ le_of_lt $ sqrt_pos.mp A.sigma_pos, mul_div_cancel₀ _ A.a_pos.ne']
  unfold rescaledFrame physicalTime
  simp
  rfl

theorem initial_shear (_ : PhysicalGeometryData A) :
    rescaledShear P.c P.m P.v τ P.a P.epsilon 0 = P.a/epsilon P^2 := by
  erw [sq_sqrt $ le_of_lt $ sqrt_pos.1 A.epsilon_pos, div_div_cancel₀ A.a_pos.ne']
  unfold rescaledShear physicalTime
  simp
  rfl

def error := 16*(ε F*Θ F*(4*G P)^2+d F)

def target := F.y⁻¹/σ F

def time s := physicalTime τ F.a F.ε s

def targetTime := time F F.target

def size ξ τ :=
  ‖r F ξ (time F τ)‖*‖w F ξ (time F τ)‖

def targetSize := size F F.center F.target

def amplitude δ child := δ*child/targetSize F

def nextCoupling :=
  normalizedCoupling (M F F.center F.targetTime)
    (r F F.center F.targetTime) $ w F F.center F.targetTime

def nextTilt :=
  normalizedTilt (M F F.center F.targetTime)
    (r F F.center F.targetTime) $ w F F.center F.targetTime

def nextCompression :=
  normalizedCoupling (M F F.center F.targetTime)
    (r F F.center F.targetTime) $ r F F.center F.targetTime

def targetShear :=
  primaryShear P.c P.m P.v F.targetTime

end PhysicalGeometryData
end

-- Merged_PacketGeometryGuards
variable [CompleteSpace U]
  {V : Data U} {τ : ℝ} {P : SourceFrame V τ}
  {A : GeometryParameters P} (D : PhysicalGeometryData A)

namespace PhysicalGeometryData

/-! Consequences of the literal numerical guards for a physical geometry stage. -/
open GeometryParameters

theorem Theta_pos : 0 < Θ D := lt_of_lt_of_le one_pos A.horizon_lower
theorem error_nonneg : 0 ≤ error D := by
  unfold error
  positivity [epsilon_pos A, Theta_pos D, d_nonneg D]

theorem target_pos : 0 < target D := lt_of_lt_of_le zero_lt_one A.target_one
theorem target_le_Theta : target D ≤ Θ D := target_le_horizon A

theorem small_pow n (hn : n ≤ 40) : 1000000*neighborStabilityConstant*error D*Θ D^n ≤ 1 := by
  grw [pow_le_pow_right₀ A.horizon_lower hn]
  exact small D
  positivity [neighborStabilityConstant_ge, error_nonneg D]

theorem error_le_one : error D ≤ 1 := by nlinarith [small_pow D 0 bot_le, neighborStabilityConstant_ge]

theorem target_shear_lower : a D/(2*ε D^2) ≤ targetShear D := by
  have := neg_le_of_abs_le ((physical_motion_errors A.coupling_lower A.epsilon_pos A.horizon_lower P.G_lower D.d_nonneg
    D.error_le_one D.time_maps P.B_derivative P.ray_equation P.velocity_equation
    P.ray_nonzero P.velocity_nonzero P.tangent P.B_bound P.B₁_bound
    (error_bound D _ D.center.2) (by
      unfold rescaledFrame physicalTime
      simp
      rfl) D.initial_tilt D.initial_shear).2 _ ⟨le_of_lt D.target_pos, target_le_Theta D⟩).1
  have := a_pos A
  have := epsilon_pos A
  have := small_pow D 0 bot_le
  unfold targetShear targetTime time rescaledShear error at *
  field_simp at *
  nlinarith [neighborStabilityConstant_ge]

end PhysicalGeometryData

-- Merged_PacketPropagationTime

/-! Exact transfer of relative propagation to physical time and its actual profile. -/

def scaledTime (t₀ a ε t : ℝ) := a/ε*(t-t₀)

-- Merged_PacketGeometryAssembly

/-!
One geometric stage: actual neighboring physical fields, the constructed
common scalar reference, and the source amplitude choice.  All hypotheses
are the literal physical data and explicit scale guards in the data record.
-/



abbrev scalarSpec a b :=
  (equation30_exists_global (sq_nonneg D.σ) (by nlinarith [A.sigma_small,A.sigma_pos]) a b).choose_spec

/-- Use the same normalized curve in the bounds and in the packet's growth profile. -/
def PhysicalGeometryData.curve : ContinuousMap ℝ ℝ :=
  ⟨_, continuous_iff_continuousAt.mpr ((scalarSpec D 1 D.lam).choose_spec.2.2.1 · |>.continuousAt)⟩
open PhysicalGeometryData
structure GeometryBounds : Prop where
  profile_initial : curve D 0 = 1
  positive_pressure : ∀ ξ s, s ∈ Icc 1 D.Θ →
    0 < ⟪r D ξ $ time D s,M D ξ (time D s) (w D ξ $ time D s)⟫
  target_growth : s₀ D*exp (1/(4*σ D)) ≤ 4*Θ D*targetSize D
  horizon_size : ∀ ξ τ, τ ∈ Icc 1 D.Θ → size D ξ τ ≤ 64*exp 6*targetSize D
  early_size : ∀ ξ τ, τ ∈ Icc 0 1 →
    size D ξ τ/targetSize D ≤ 8232*exp 9*Θ D^5*exp (-(1/(4*σ D)))
  next_frame :
    |nextCoupling D/a D-1| ≤ y D^4+σ D^2*y D^2+8*σ D*y D^3+30000000*neighborStabilityConstant*error D*Θ D^40 ∧
    |D.y⁻¹^2*nextTilt D-1| ≤ 1500*σ D+30000000*neighborStabilityConstant*error D*Θ D^40
  compression_bound : nextCompression D ≤ -(targetShear D*ε D)/(10*target D)+3*(P.G+d D)
  profile_size : ∀ s ∈ Icc 0 D.Θ, curve D s/targetSize D ≤ 8*exp 6/s₀ D
  profile_positive : ∀ t, 0 ≤ t → 0 < curve D t
  tangent_propagator : ∀ ξ u,
    (∀ t ∈ Icc τ V.T, HasDerivWithinAt u
      (-M D ξ t (u t)+(2*⟪r D ξ t,M D ξ t (u t)⟫/‖r D ξ t‖^2) • r D ξ t) (Icc τ V.T) t) →
    ⟪r D ξ τ,u τ⟫ = 0 →
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ Θ D →
      ‖u (time D t)‖ ≤ 560*Θ D^10/ε D*(curve D t/curve D s)*‖u (time D s)‖
open EulerPacketGrowth HasDerivWithinAt Fin EulerPacketPerturbation intervalIntegral in

theorem PhysicalGeometryData.geometryConclusion :
    GeometryBounds D := by
  have n3 {a b c k d} (h : norm3 a (b+c) k ≤ d) : abs a ≤ d ∧ |b - -c| ≤ d ∧ abs k ≤ d := by grind [norm3]
  rcases show 1 ≤ neighborStabilityConstant by linarith [neighborStabilityConstant_ge] with hK
  rcases A.sigma_pos with hs
  rcases A.sigma_small with hss
  rcases target_le_Theta D with hTT
  rcases target_pos D with tp
  rcases ray_scale_pos D with hs0
  rcases A.epsilon_pos with he
  rcases A.epsilon_small with hes
  rcases ne_of_gt he with heN
  rcases ne_of_gt hs0 with h0
  rcases ne_of_gt A.a_pos with ha
  rcases time_maps D with hmap
  rcases A.horizon_lower with hQ
  rcases P.ray_nonzero with o1
  rcases P.velocity_nonzero with o2
  rcases P.tangent with o3
  have hME ξ := physical_matrix_errors A.coupling_lower he hQ P.G_lower D.d_nonneg
    D.error_le_one hmap P.B_derivative P.ray_equation P.velocity_equation
    o1 o2 o3 P.B_bound P.B₁_bound
    (error_bound D _ ξ.2) (fun t _ ↦ parent_decomposition D ξ t) (by unfold rescaledFrame physicalTime; simp; rfl) D.initial_tilt D.initial_shear
  rw [← error] at hME
  let e := error D
  let σ := σ D
  let Θ := Θ D
  let s0 := s₀ D
  let U := Icc 0 Θ
  let S := Icc τ V.T
  let ε := ε D
  rcases (hME D.center).1 with hee
  rcases error_nonneg D with hE
  rcases Theta_pos D with hT0
  rcases le_of_lt hT0 with hT1
  rcases show D.d ≤ error D by unfold error; nlinarith [d_nonneg D, mul_pos he hT0] with hdl
  rcases small_pow D 40 le_rfl with hsm
  have hPow n (hn : n ≤ 40 := by norm_num) := scaled_power_le hQ hK hE hn
  rcases show 800*e*Θ^5 ≤ 1/2 by linarith [hPow 5] with hres
  rcases show neighborStabilityConstant*e*Θ^29 ≤ 1/2 by linarith [small_pow D 29 $ by norm_num] with hr29
  rcases show σ^2 ≤ 1 by nlinarith with hsq
  rcases abs_sq σ ▸ hsq with hb1
  have h3 : ε^2 ≤ e := le_trans (sq_le he.le hes) hee
  rcases show 0 ≤ e*Θ^29 by positivity with hcoef
  rcases equation30_exists_global (sq_nonneg σ) hsq 1 0 with ⟨F,F1,hF0,hF10,hF,hfluxF⟩
  have fD t (_ : 0 ≤ t) := hF t
  have fF t (_ : 0 ≤ t) := hfluxF t
  let Z := curve D
  rcases scalarSpec D 1 D.lam with ⟨Z1,(zI : Z 0 = 1),hZ10,hZ,hfluxZ⟩
  have zD t (_ : 0 ≤ t) : HasDerivAt Z _ t := hZ t
  have zF t (_ : 0 ≤ t) : HasDerivAt _ (_ * Z t) t := hfluxZ t
  rcases hZ10.trans_ge D.slope_nonneg with zS
  rcases equation30_primary_logderivative_bound hs hss zD zF zI zS with hL
  rcases equation30_global_positive hs hss zD zF zI zS with Zp
  have hSL t ht := by
    have := equation30_slope_uniform_lower hs hss zS fD zD fF zF hF0 hF10 zI rfl t ht
    field_simp at this
    exact this
  let R ξ := scaledRay P.m P.v (r D ξ) D.s₀ τ D.a D.ε
  have ib t (h : t ∈ U) : |σ^2*t^2| ≤ Θ^2 ∧ |-(2*σ^2*t)| ≤ 2*Θ^2 := by
    clear * - h hsq hQ
    simp only [abs_le]
    split_ands
    all_goals nlinarith [h.1, h.2]
  have hrd x t (ht : t ∈ S) : HasDerivWithinAt (r D x) (-adjoint (M D x t) (r D x t)) S t := by
    simp only [sourceMatrix, sourceRay, V.clamp_coe ⟨t, Icc_subset_Icc_left D.time_nonneg ht⟩]
    exact (canonicalNormal_equation _ x).mono $ Icc_subset_Icc_left D.time_nonneg
  have hRode x i τ (h : τ ∈ U) := have ht := hmap h
    scaledRay_hasDerivWithinAt _ _ ha heN h0 hmap (P.ray_equation _ ht) (P.velocity_equation _ ht) (hrd x _ ht)
      (o1 _ ht) (o2 _ ht) (o3 _ ht) i
  simp only [sum_univ_three] at hRode
  have hnear x t (ht : t ∈ U) := n3 $ show norm3 (R x t 0-σ^2*t^2) (R x t 1+2*σ^2*t) (R x t 2-1) ≤ 800*e*Θ^5 by
    specialize hRode x
    have hclose t ht := ((hME x).2 t ht).1
    unfold rescaledFrame at hclose
    rcases le_trans (ray_error D x x.2) hdl with hinitial
    rcases sq_nonneg σ with hb
    clear * - hRode hclose hinitial hb hsq hQ hT0 hE hres ht
    dsimp only [R]
    generalize scaledRay _ _ _ _ _ _ _ = R at *
    generalize σ^2 = β at *
    rcases isCompact_Icc.exists_isMaxOn (by simp; linarith) $ ((continuousOn $ hRode 0).abs.fun_add (continuousOn $ hRode 1).abs).fun_add
        (continuousOn $ hRode 2).abs with ⟨c', hc', hmax⟩
    let K := |R c' 0| + |R c' 1| + |R c' 2|
    have tfb c :
        ∀ t ∈ U, norm3 (R t 0 - β * c * t ^ 2) (R t 1 + 2 * β * c * t) (R t 2 - c) ≤
          4 * Θ ^ 2 * norm3 (R 0 0) (R 0 1) (R 0 2 - c) + ∫ s in 0..t, 4 * Θ ^ 2 * (4*e * K + 4*e * K + 4*e * K) := by
      rintro t ⟨ht, hT'⟩
      rcases sgn_choice $ R t 0 - β * c * t ^ 2 with ⟨u, h1, e1⟩
      rcases sgn_choice $ R t 1 + 2 * β * c * t with ⟨v, h2, e2⟩
      rcases sgn_choice $ R t 2 - c with ⟨w, h3, e3⟩
      rw [norm3]
      have hk {d p q n} (hd : 0 ≤ d) (hd' : d ≤ Θ) : u * p + (v - u * d) * q + (w - β * d * (2 * v - u * d)) * n ≤ 4 * Θ ^ 2 * norm3 p q n := by
        unfold norm3
        have : d + 1 ≤ 4 * Θ ^ 2 := by nlinarith
        have : β * d ^ 2 + 2 * β * d + 1 ≤ 4 * Θ ^ 2 := by nlinarith
        nlinarith [h1 p, abs_neg q ▸ h1 _, h2 q, h3 n, h1 n, mul_nonneg hb $ sq_nonneg d, abs_neg n ▸ h2 _, mul_nonneg hb hd, abs_nonneg q, abs_nonneg n, abs_nonneg p]
      have hX x hx :=
        have hd := (hasDerivAt_id' x).hasDerivWithinAt.const_sub t
        have hb := (hd.const_mul u).const_sub v
        (((hRode 0 x hx).const_mul u).fun_add $ hb.fun_mul $ hRode 1 x hx).fun_add
          $ (((hd.const_mul β).fun_mul $ hb.const_add v).const_sub w).fun_mul $ hRode 2 x hx
      linear_combination (sub_le_integral_of_hasDeriv_right_of_le ht
        ((continuousOn hX).mono $ Icc_subset_Icc_right hT')
        (fun x hx ↦ ((hX x $ Icc_subset_Icc_right hT' $ Ioo_subset_Icc_self hx).hasDerivAt $ Icc_mem_nhds hx.1 $ lt_of_lt_of_le hx.2 hT').hasDerivWithinAt)
        continuousOn_const.integrableOn_Icc
        fun x hx ↦ have hx' := Icc_subset_Icc_right hT' $ Ioo_subset_Icc_self hx
          have h i := le_trans (three_term_bound (hclose x hx' i 0) (hclose x hx' i 1) $ hclose x hx' i 2) $ mul_le_mul_of_nonneg_left (hmax hx') (by positivity)
          (le_trans (hk (sub_nonneg_of_le hx.2.le) $ by linarith [hx.1])
          $ mul_le_mul_of_nonneg_left (add_le_add_three (h 0) (h 1) $ h 2) $ by positivity).trans_eq' $ by
            simp [idealRayEntry]
            ring) + hk ht hT' - e1 - e2 - e3
    have hM : K ≤ 16 * Θ ^ 2 := by
      have := tfb 0 c' hc'
      have := abs_sub_abs_le_abs_sub (R 0 2) 1
      cases hc'
      simp_all [norm3]
      nlinarith [le_self_pow₀ hQ three_ne_zero, (by positivity : 0 ≤ e * Θ ^ 2 * K), le_mul_of_one_le_right hE $ one_le_pow₀ (n := 5) hQ]
    have := tfb 1 t ht
    cases ht
    simp_all
    grw [hM] at this
    nlinarith [mul_nonneg hE $ sq_nonneg $ Θ^2, pow_le_pow_right₀ hQ $ show 2 ≤ 5 by norm_num]
  rcases equation30_global_positive hs hss fD fF hF0 hF10.ge with hFp
  have hFZ s t (hs' : 0 ≤ s) (hst : s ≤ t) : F t/F s ≤ Z t/Z s := by
    rcases quotient_derivative_of_flux (b := t) (fD · ·.1) (zD · ·.1)
      (fF · ·.1) (zF · ·.1) (by
        intros
        positivity) (ne_of_gt $ hFp · ·.1) with hq
    rcases monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) (HasDerivAt.continuousOn hq)
      (fun x hx ↦ (hq x $ interior_subset hx).hasDerivWithinAt) fun x _ ↦
        div_nonneg (by simp [hF0, hF10, zS]) (by positivity) with hm
    rw [div_le_div_iff₀ (hFp s hs') $ Zp s hs', mul_comm, ← div_le_div_iff₀ (hFp s hs') $ hFp t $ le_trans hs' hst]
    exact hm ⟨hs', hst⟩ ⟨le_trans hs' hst, le_rfl⟩ hst
  rcases Icc_subset_Icc_left (b := Θ) zero_le_one with hsub
  have control x w
      (hwd : ∀ t ∈ S, TransverseODE (M D x t) (r D x) w S t) (hrw0 : ⟪r D x τ,w τ⟫ = 0) :
      let W := scaledVelocity P.m P.v w τ D.a D.ε
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ Θ → ‖w $ time D t‖ ≤ 560*Θ^10/ε*(Z t/Z s)*‖w $ time D s‖) ∧
      (∀ τ ∈ U, (W τ 1 ≠ 0 → W τ 2/W τ 1 = velocityThird (R x τ 0) (R x τ 1) (R x τ 2) (W τ 0/W τ 1) 1) ∧ ‖r D x $ time D τ‖ ≤ 7*s0*Θ^2 ∧
        ‖w $ time D τ‖ ≤ 7*Θ^2*(|W τ 1|+|W τ 0|) ∧ |W τ 1|+|W τ 0| ≤ 2*‖w $ time D τ‖/ε) ∧
      (|W 0 1-1|+|W 0 0+Z1 0| ≤ e →
        (∀ τ ∈ U, |W τ 1-Z τ|+|W τ 0+Z1 τ| ≤ 400000000*e*Θ^29*(1+Z1 0)*F τ) ∧
        ∀ τ ∈ Icc 1 Θ, 0 < W τ 1 ∧ |W τ 1-Z τ| ≤ Z τ/2 ∧
          |W τ 0/W τ 1+Z1 τ/Z τ| ≤ 10*(neighborStabilityConstant*e*Θ^29)) := by
    intro W
    rcases show 8000000*e*Θ^21 ≤ 1 by nlinarith [small_pow D 21 $ by norm_num, neighborStabilityConstant_ge, mul_nonneg hE $ pow_nonneg hT1 21] with hsmall
    have hpair t (h : t ∈ S) : ⟪r D x t, w t⟫ = 0 := by
      simpa [hrw0] using norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
        (fun t h ↦ (hrd x t h).inner ℝ $ hwd t h) (fun t _ ↦ by
            simp [inner_add_right, real_inner_smul_right, adjoint_inner_left, (show r D x t ≠ 0 from HistoryData.normal_ne_zero _ _)]
            ring_nf) t h
    rcases forall₂_and.1 fun τ (h : τ ∈ U) ↦ have ht := hmap h
      scaledVelocity_firstTwo_hasDerivWithinAt _ _ ha heN h0 hmap (P.ray_equation _ ht) (P.velocity_equation _ ht)
        (hwd _ ht) (o1 _ ht) (o2 _ ht) (o3 _ ht) (hpair _ ht)
        $ by linarith [neg_le_of_abs_le (hnear x τ h).2.2] with ⟨hU, hV⟩
    rcases scalarSpec D 0 1 with ⟨G1,-,hG10,hG,hfluxG⟩
    have ext {f g : ℝ → ℝ} (hf : ∀ t ∈ U, HasDerivWithinAt f (g t) U t) : ∃ F, EqOn F f U ∧ ∀ t ∈ U, HasDerivAt F (g t) t := by
      have hl c := (hasDerivAt_mul_const (x := c) $ g c).const_add $ f c - c * g c
      have he : EqOn (fun t ↦ f (projIcc 0 Θ hT1 t) + (t - projIcc 0 Θ hT1 t) * g (projIcc 0 Θ hT1 t)) f U := fun t ht ↦ by simp [projIcc_of_mem _ ht]
      refine ⟨_, he, fun t ht ↦ ?_⟩
      rcases (hf t ht).congr_of_mem he ht with hw
      rcases ht.1.eq_or_lt with rfl | h0
      simpa using ((hl 0).hasDerivWithinAt.congr_of_mem (fun s hs ↦ by simp [projIcc_of_le_left _ hs.out]) self_mem_Iic).union $ hw.mono_of_mem_nhdsWithin $ Icc_mem_nhdsGE hT0
      rcases ht.2.eq_or_lt with rfl | h1
      simpa using (hw.mono_of_mem_nhdsWithin $ Icc_mem_nhdsLE hT0).union $ (hl _).hasDerivWithinAt.congr_of_mem (fun s hs ↦ by simp [projIcc_of_right_le _ hs.out]; ring) self_mem_Ici
      exact hw.hasDerivAt $ Icc_mem_nhds h0 h1
    rcases ext hU, ext hV with ⟨⟨U', hUeq, hU'⟩, V', hVeq, hV'⟩
    have hY x hx := (hV' x hx).congr_deriv (neg_add_cancel_comm_assoc (U' x) _).symm
    have hFl x hx : let q := σ^2*x^2; HasDerivAt _ (2*(1-σ^2*q)*V' x+(1+q^2)*-(deriv U' x-(-2*V' x+2*q*((q+σ^2)*V' x+-(2*σ^2*x)*U' x)/(1+q^2)))) x :=
      ((flux_D_deriv (β := σ^2)).mul (hU' x hx).fun_neg).congr_deriv $ by
        simp [(hU' x hx).deriv]
        field_simp
        ring
    rcases show 0 ≤ 200000*e*Θ^12 by positivity with hdel
    have ⟨h, hpb⟩ := (fun hf ↦ And.intro (equation30_perturbed_difference_bound hs hss hQ le_rfl hT1 le_rfl
      hdel (by nlinarith) fD (fun t _ ↦ hG t) fF (fun t _ ↦ hfluxG t) hF0 hF10 hG10
      hY hFl (zD · ·.1) (zF · ·.1) hf) fun s (hs' : 0 ≤ s) hsT ↦ equation30_perturbed_bound hs hss hQ hs' hsT le_rfl
        hdel (by nlinarith) fD (fun t _ ↦ hG t) fF (fun t _ ↦ hfluxG t) hF0 hF10 hG10
        (hY · $ Icc_subset_Icc_left hs' ·) (hFl · $ Icc_subset_Icc_left hs' ·) (hf · $ Icc_subset_Icc_left hs' ·)) fun t ht ↦ by
        simp only [(hU' t ht).deriv, ← hUeq ht, ← hVeq ht, abs_neg]
        rcases show 10000*e*Θ^5 ≤ 1 by linarith [hPow 5] with hsmall
        rcases hnear x t ht with ⟨hP, hQ1, hN⟩
        rcases (hME x).2 t ht with ⟨-, hA, hC⟩
        rcases ib t ht with ⟨hP0, hQ0⟩
        clear * - hQ hE hsmall hb1 h3 hA hC hP0 hQ0 hP hQ1 hN
        unfold scaledAction scaledTransport rescaledFrame at *
        rcases one_le_mul_of_one_le_of_one_le hQ hQ with h2
        let L := |U' t| + |V' t|
        rcases show 0 ≤ L by positivity with hL
        have hk k (x := e) (m := 12) (hxe : x ≤ e := by linarith) (hk : k ≤ m := by norm_num) :
            x * L * Θ ^ k ≤ e * L * Θ ^ m :=
          by gcongr
        rcases ray_geometric_bounds (ε := ε) hQ
          (by positivity) (by linarith) hP0 hQ0 hP hQ1 hN with ⟨hn, hp, hq, hN', hw, hD, hDD⟩
        unfold velocityFirstRhs velocitySecondRhs
        dsimp only
        generalize velocityThird _ _ _ _ _ = W at *
        rcases velocity_numerator_error hQ (by positivity) (by positivity) hb1 hA hp hq hN' hP hQ1 hN hw with hJ
        choose c0 c1 using hC
        rcases @three_term_bound _ _ _ (U' t) (V' t) W _ (c0 0) (c0 1) $ c0 2 with h0
        rcases @three_term_bound _ _ _ (U' t) (V' t) W _ (c1 0) (c1 1) $ c1 2 with h1
        have := mul_le_mul_of_nonneg_left hw hE
        simp [idealUnprojectedEntry, norm3] at h0 h1
        generalize velocityNumerator _ _ _ _ _ _ _ = J at *
        have hJabs : abs J ≤ 3 * Θ ^ 2 * L := by
          grw [← sub_add_cancel J $ (σ^2*t^2 + σ^2) * V' t + -(2*σ^2*t) * U' t, abs_add_le, hJ, abs_add_le, abs_mul, abs_mul, abs_add_le, hP0, hb1, hQ0]
          linarith [mul_le_mul_of_nonneg_right hsmall hL, hk 4 e 5, mul_le_mul_of_nonneg_right h2 hL, mul_le_mul_of_nonneg_right h2 $ abs_nonneg $ V' t]
        have hG : |2 * ε ^ 2 * R x t 1 * J / rayDenominator ε (R x t 0) (R x t 1) (R x t 2)| ≤ 72 * e * Θ ^ 4 * L := by
          grw [abs_div, ← le_trans hD $ le_abs_self _]
          simp
          grw [hq, hJabs, h3]
          linarith
        have := abs_product_difference (quotient_difference_bound hD (by nlinarith) hP hP0 hDD) hJ (abs_div (σ^2*t^2) _ ▸ div_le_self (abs_nonneg _) (by simp [le_abs, sq_nonneg]) |>.trans hP0) hJabs
        rw [abs_eq_max_neg, abs_eq_max_neg]
        simp only [← max_add_add_right, ← max_add_add_left, max_le_iff, div_eq_mul_inv, abs_le] at *
        and_intros
        all_goals linarith [hk 0, hk 2, hk 6, hk 7, hk 11, hk 4, hk 8 $ ε ^ 2]
    refine (fun H ↦ ⟨fun s t hs' hst ht ↦ ?_, H, fun hvel ↦ ?_⟩) fun s hm ↦ ?_
    · rcases ib s hm with ⟨hP,hQ'⟩
      rcases hmap hm with ht
      let B := frameBasis (unit_inner_self $ o1 _ ht) (unit_inner_self $ o2 _ ht) $ unit_inner_zero $ o3 _ ht
      rcases hnear x s hm with ⟨h1, h2, h3⟩
      rcases thirdVelocity_of_pairing (by linarith [neg_le_of_abs_le h3]) $ scaled_pairing_zero h0 heN (o1 _ ht) (o2 _ ht) (o3 _ ht) $ hpair _ ht with h3rd
      rcases ray_geometric_bounds (ε := 0) hQ (by positivity)
        hres hP hQ' h1 h2 h3
        with ⟨hn, hp', hq', hnabs, hw, -⟩
      rw [← h3rd] at hw
      have nf x (c : Fin 3 → ℝ) (hc : ∀ i, ⟪B i, x⟫ = c i) : norm x ≤ ∑ i, |c i| ∧ ∀ i, |c i| ≤ norm x := by
        refine ⟨?_, fun i ↦ by simpa [hc] using abs_real_inner_le_norm (B i) x⟩
        nth_rw 1 [← B.sum_repr' x]
        grw [norm_sum_le]
        simp [norm_smul, hc]
      rcases (nf (r D x $ time D s) (fun i ↦ D.s₀*rayScale D.ε i*R x s i) fun i ↦ by
        simp [B, frameBasis_apply, R, scaledRay, movingRay, normalizedFrame, rayScale, time]
        split_ifs
        all_goals field_simp).1 with hrn
      rcases nf (w $ time D s) (movingVelocity _ _ w _) fun i ↦ by simp only [B, frameBasis_apply]; rfl with ⟨hh, hh'⟩
      rcases hh' 0 with k0
      rcases hh' 1 with k1
      norm_num [← scaledVelocity_restore _ _ w heN, rayScale, velocityScale, Fin.ext_iff, sum_univ_three, abs_mul, abs_of_pos he, abs_of_pos hs0] at hrn hh k0 k1
      have := one_le_pow₀ (n := 2) hQ
      refine ⟨fun h ↦ by simp only [W, R, h3rd, velocityThird] at h ⊢; field_simp, by nlinarith [mul_nonneg hs0.le $ abs_nonneg $ R x s 1], by nlinarith [abs_nonneg $ W s 0, abs_nonneg $ W s 1, abs_nonneg $ W s 2], ?_⟩
      rw [le_div_iff₀ he]
      linarith [mul_le_mul_of_nonneg_right hes $ abs_nonneg $ W s 1]
    · rcases Icc_subset_Icc hs' ht with hsub
      rcases hsub ⟨hst, le_rfl⟩ with htT
      rcases hsub ⟨le_rfl, hst⟩ with hsT
      have := Zp t htT.1
      have := Zp s hs'
      rcases hpb s hs' (le_trans hst ht) t ⟨hst, ht⟩ with h
      simp only [hUeq htT, hVeq htT, hUeq hsT, hVeq hsT, abs_neg] at h
      grw [(H t htT).2.2.1, h, hFZ s t hs' hst, (H s hsT).2.2.2]
      apply le_of_eq
      ring
    refine (fun herror ↦ ⟨herror, fun τ h ↦ ?_⟩) fun t ht ↦ ?_
    · have := le_of_lt $ hFp t ht.1
      specialize h t ht
      rcases abs_sub_abs_le_abs_sub (W 0 1) 1 with hv
      rcases abs_sub_abs_le_abs_add (W 0 0) $ Z1 0 with hu
      simp only [hUeq ht, hVeq ht, hUeq ⟨le_rfl, hT1⟩, hVeq ⟨le_rfl, hT1⟩,
        hF0, zI, ← neg_add', abs_neg, abs_one, abs_of_nonneg zS] at h hv hu
      nlinarith [mul_nonneg (pow_nonneg hT1 8) this, mul_nonneg hcoef this, mul_le_mul_of_nonneg_right (scaled_power_le hQ le_rfl hE (by norm_num : 8 ≤ 29)) this, mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hcoef D.error_le_one) this, mul_nonneg (mul_nonneg hcoef zS) this]
    have := Zp τ $ le_trans zero_le_one h.1
    have := abs_nonneg $ W τ 0 + Z1 τ
    have := herror τ $ hsub h
    have := mul_le_mul_of_nonneg_left (hSL τ h.1) hcoef
    have := mul_nonneg (exp_nonneg 6) hcoef
    unfold neighborStabilityConstant at hr29 ⊢
    have : |W τ 1 - Z τ| ≤ Z τ/2 := by nlinarith
    cases abs_le.1 this
    refine (fun hV0 ↦ ⟨hV0, this, ?_⟩) $ by linarith
    rw [show W τ 0/W τ 1 + Z1 τ/Z τ = (W τ 0 + Z1 τ + Z1 τ/Z τ*(W τ 1 - Z τ))/W τ 1 by field_simp; ring, abs_div, abs_of_pos hV0, div_le_iff₀ hV0]
    nlinarith [abs_add_le (W τ 0 + Z1 τ) $ Z1 τ/Z τ*(W τ 1 - Z τ), abs_mul (Z1 τ/Z τ) $ W τ 1 - Z τ, hL τ h.1, abs_nonneg $ W τ 1 - Z τ]
  have cx ξ := control ξ (w D ξ) (fun t ht ↦ (have hs := Icc_subset_Icc_left D.time_nonneg; V.clamp_coe ⟨t,hs ht⟩ ▸ (physical_hasDerivWithinAt V ..).mono hs : HasDerivWithinAt _ (physicalRhs V (V.clamp t) ξ _) S t)) $ V.frame_tangent ..
  have rel ξ := (cx ξ).2.2
    (by simpa [hZ10] using le_trans (velocity_error D ξ ξ.2) hdl)


  have htarget1 : target D ∈ Icc 1 Θ := ⟨A.target_one, hTT⟩
  rcases hsub htarget1 with htarget
  let T := target D
  have hy : σ*T = D.y⁻¹ := mul_div_cancel₀ _ $ ne_of_gt hs
  rcases hy ▸ A.target_from_sigma with tfs
  rcases Zp T tp.le with hZT
  let I t := (1+σ^2*t^2)*Z t
  have hcmp t : t ∈ U → Z t ≤ I t ∧
      I t ≤ 2*exp 6*I T := fun ⟨hx0, htH⟩ ↦
    have hT := htarget1.1
    have hsh : Θ - T ≤ 1 := A.short_extension
    have hI : 0 < I T := mul_pos (by positivity) hZT
    ⟨le_mul_of_one_le_left (Zp t hx0).le $ le_add_of_nonneg_right $ by positivity, by
    rcases show 0 ≤ 1/σ by positivity with hc
    have hm : MonotoneOn I $ Ici 0 := Icc_union_Ici_eq_Ici hc ▸ MonotoneOn.union_right (fun s hs' t ht hst ↦ mul_le_mul (by gcongr; exact hs'.1) (equation30_prefix_monotone hs hss zD zF zI zS hs' ht hst) (Zp s hs'.1).le $ by positivity) (fun s hs' t ht hst ↦ by
      rcases (div_le_iff₀ hs).1 hs' with h1
      rcases (div_le_iff₀ hs).1 ht with h2
      nlinarith [mul_le_mul_of_nonneg_left (equation30_weighted_monotone hs hss zD zF zI zS hs' ht hst) (by positivity : 0 ≤ 1+σ^2*s^2), mul_nonneg (mul_nonneg (Zp t $ le_trans hc ht).le $ sub_nonneg.2 hst) (by nlinarith : 0 ≤ σ^2*s*t-1)]) (isGreatest_Icc hc) isLeast_Ici
    grw [hm hx0 hT1 htH]
    unfold I at *
    grw [(by rw [← exp_log hZT, ← exp_add, ← log_le_iff_le_exp $ Zp Θ hT1]; linarith [le_of_abs_le $ norm_image_sub_le_of_norm_deriv_le_segment' (fun x ⟨h, _⟩ ↦ ((zD x $ by linarith).log $ ne_of_gt $ Zp x $ by linarith).hasDerivWithinAt) (fun x ⟨h, _⟩ ↦ hL x $ by linarith) Θ ⟨hTT, le_rfl⟩] : Z Θ ≤ Z T * exp 4), (by linarith : D.Θ ≤ 2*T)]
    have := exp_add 4 2
    norm_num at this
    nlinarith [add_one_le_exp 2, mul_nonneg (exp_nonneg 4) hI.le, mul_nonneg (exp_nonneg 4) hZT.le]⟩
  have htframes : targetTime D ∈ _ := hmap htarget
  rcases unit_inner_self (o1 _ htframes) with hp
  rcases unit_inner_self (o2 _ htframes) with hq
  rcases unit_inner_zero (o3 _ htframes) with hpq
  let Y ξ := scaledVelocity P.m P.v (w D ξ) τ D.a D.ε
  have pf ξ t h := have ht := hmap $ hsub h
    have hv := ((rel ξ).2 t h).1
    ((cx ξ).2.1 t $ hsub h).1 hv.ne' ▸ physical_frame_formulas (M D ξ $ time D t) _ _ (r D ξ) _ ha hs0 heN (o1 _ ht) (o2 _ ht) (o3 _ ht) hv
  have key ξ t (h : t ∈ Icc 1 Θ) :
      0 < ⟪r D ξ (time D t),(M D ξ $ time D t) (w D ξ $ time D t)⟫ ∧
      size D ξ t ∈ Icc (s0*I t/4) (8*s0*I t) := by
    rcases hsub h with hi
    rcases (rel ξ).2 t h with ⟨hv, h1, hr⟩
    rcases hnear ξ t hi with ⟨hp, hq, hn⟩
    rcases Zp t hi.1 with hz
    rcases ib t hi with ⟨hP,hQ'⟩
    rcases pf ξ t h with ⟨hrn, hwn, hfl, -⟩
    rcases (abs_neg _).trans_le $ hL t h.1 with hl
    rcases ray_geometric_bounds (ε := ε)
      hQ (by positivity) hres hP hQ' hp hq hn with ⟨-, hp', hq', hn', hw, -, hD⟩
    constructor
    · unfold time at hfl ⊢
      rw [hfl]
      apply mul_pos $ mul_pos (mul_pos hs0 A.a_pos) hv
      nlinarith only [(abs_le.1 $ pressure_ratio_error hr29 (by positivity) one_pos hQ'
        hl (by simpa using hr) $
        velocity_numerator_error hQ (by positivity) (by positivity) hb1
          (A := scaledAction _ _ _ _ _ _) (e := 3*e) ((hME ξ).2 t hi).2.1 hp' hq' hn' hp hq hn hw).1, sq_nonneg Θ, hPow 6,
        hPow 7, small_pow D 33 (by norm_num), le_trans tfs $ mul_le_mul_of_nonneg_left hTT hs.le, hsm, show 0 ≤ σ^2*t^2+2*σ^2*t*(Z1 t/Z t) by
          rcases le_total t (1/σ) with h' | h'
          · have := (pos_c05 hs hss zD zF zI zS t ⟨hi.1, h'⟩).2
            have := hi.1
            positivity
          field_simp
          nlinarith only [mul_nonneg (show 0 ≤ σ^2*t^2 - 2*σ^2 by nlinarith only [(div_le_iff₀ hs).1 h', hs, hss]) hz.le, mul_pos (pow_pos hs 2) $ equation30_post_inversion_positive_derivative hs hss zD zF zI zS t h']]
    cases abs_le.mp h1
    rcases third_ratio_error hQ (by positivity) hres
      hr29 hP hQ' hp hq hn
      hl (by simpa using hr) with ⟨hc, -, hw, -⟩
    cases velocity_direction_norm_bound (ε := ε) hQ hc hw
    cases abs_le.mp hD
    have := le_trans (mul_le_mul_of_nonneg_right h3 $ by positivity) $ hPow 4
    unfold size time
    rw [hrn, hwn]
    unfold I velocityDirectionNormSq at *
    refine ⟨le_of_eq_of_le (by ring : _ = s0*((1+σ^2*t^2)/2)*(Z t/2*1)) ?_, le_of_le_of_eq (?_ : _ ≤ s0*(2*(1+σ^2*t^2))*(2*Z t*2)) (by ring)⟩
    all_goals gcongr
    any_goals apply le_sqrt_of_sq_le
    any_goals refine (sqrt_le_left $ by positivity).2 ?_
    all_goals linarith [hPow 7, sq_nonneg (σ^2*t^2-1/3), sq_nonneg (σ*t)]
  have hsizeT : _ ≤ targetSize D :=
    (key _ _ htarget1).2.1
  let xg := 1/(4*σ)
  have hFexp : exp xg ≤ F T * Θ := by
    rcases equation30_post_inversion_lower hs hss fD fF hF0 hF10.ge (σ*T) tfs with ⟨hp⟩
    rcases equation30_endpoint_exponential (sq_pos_of_pos hs) (by nlinarith only [hs, hss]) (fD · ·.1) (fF · ·.1) hF0 hF10.ge with hg
    rw [sqrt_sq hs.le] at hg
    rw [mul_div_cancel_left₀ _ $ ne_of_gt hs, div_le_iff₀ $ by positivity] at hp
    grw [hg, hp]
    gcongr
    exact le_of_lt $ hFp T tp.le
    nlinarith only [hss, hTT, tp]
  have hgrowth : s0*exp xg ≤ 4*Θ*targetSize D := by
    grw [hFexp, (by simpa [hF0, zI] using hFZ 0 T le_rfl tp.le : F T ≤ Z T), (hcmp _ htarget).1, ← hsizeT]
    linarith
  rcases (ratio_bound_from_target_growth hs0 hT0 le_rfl le_rfl hgrowth).1 with htargetPos
  rcases hnear D.center _ htarget with ⟨hP3, hQ3, hN3⟩
  rw [sub_neg_eq_add] at hQ3
  refine ⟨zI, (key · · · |>.1), hgrowth, fun ξ s h ↦ by grw [(key ξ s h).2.2, (hcmp s $ hsub h).2, ← hsizeT]; linarith, ?_, ?_,
?_,
    fun s hs' ↦ by
      rcases hcmp s hs' with ⟨hZ, hc⟩
      field_simp
      grw [hZ, hc, ← hsizeT]
      linarith,
    Zp,
    (control · · · · |>.1)⟩
  · intro ξ s hi
    rcases equation30_relative_propagator hs hss le_rfl le_rfl hi.1 hi.2 fD fF hF0 hF10 (zD · ·.1) (zF · ·.1) with hz
    rcases Icc_subset_Icc_right hQ hi with hi'
    rcases (cx ξ).2.1 s hi' with ⟨-, hr, hw, -⟩
    simp [hF0, zI, abs_of_nonneg zS] at hz
    have hW : |Y ξ s 1|+|Y ξ s 0| ≤ 21*exp 3*(2*exp 6*Θ*Z T*exp (-xg)) := by
      refine le_trans (?_ : _ ≤ 21*exp 3*(1+Z1 0)) $ by gcongr; rw [exp_neg, le_mul_inv_iff₀ (exp_pos _)]; grw [hFexp]; linarith [mul_le_mul_of_nonneg_left (hSL _ htarget1.1) hT1]
      nlinarith only [abs_sub_abs_le_abs_add (Y ξ s 0) $ Z1 s, abs_sub_abs_le_abs_sub (Y ξ s 1) $ Z s, (rel ξ).1 s hi', hz, equation30_zero_slope_prefix_upper hs hss fD fF hF0 hF10 s hi, zS, hr29, mul_le_mul_of_nonneg_right neighborStabilityConstant_ge hcoef, abs_nonneg $ Z s, abs_nonneg $ Z1 s]
    rw [div_le_iff₀ htargetPos, show (9:ℝ) = 3+6 by norm_num, exp_add]
    unfold size
    grw [hr, hw, hW, (hcmp _ htarget).1, ← hsizeT]
    linarith
  rcases pf D.center _ htarget1 with ⟨-, -, -, hC, hT⟩
  unfold time at hC hT
  unfold nextCoupling nextTilt targetTime time
  simp only [hC,hT,← mul_div_assoc]
  exact frame_renewal_order40 hs hss A.y_pos A.y_small hQ hK hE he.le hee hTT hsm
    zD zF zI zS (hy ▸ mul_pow σ T 2 ▸ hP3) (by rwa [← hy, ← mul_assoc, mul_assoc 2, ← sq]) hN3
    ((rel _).2 _ htarget1).2.2 ((hME _).2 _ htarget).2.1
  have tc {H P Q N B E G} (hH : 0 ≤ H) (hP : |P - σ^2*target D^2| ≤ 800*e*Θ^5) (hq : |Q + 2*σ^2*target D| ≤ 800*e*Θ^5) (hN : |N - 1| ≤ 800*e*Θ^5) (hB : ∀ i j, |B i j + E i j| ≤ G) :
      quadraticForm3 (parentEntry B E H) P (D.ε*Q) N / rayDenominator (D.ε) P Q N ≤ -(H*D.ε)/(10*target D) + 3*G := by
    have hscale : 1 ≤ σ^2*target D^2 := le_of_le_of_eq (one_le_pow₀ tfs) $ mul_pow ..
    clear * - hH hP hq hN hB hsq tp hTT hQ hK hE he hee hsm hscale hPow
    rcases hPow 5 with h5
    rw [abs_le] at *
    rcases show 0 < P by linarith with h0
    have : target D * Q ≤ -P := by
      nlinarith [hPow 6]
    have : D.ε * Q ≤ 0 := by nlinarith
    have : -P ≤ D.ε * Q := by nlinarith [hPow 1, mul_le_of_le_one_left tp.le hsq]
    have : rayDenominator (D.ε) P Q N ≤ -10 * target D * Q * P := by
      unfold rayDenominator
      nlinarith
    have T3 {a b c} := @three_term_bound a b c P (D.ε * Q) N
    have h i := T3 (hB i 0) (hB i 1) $ hB i 2
    have := le_of_abs_le $ T3 (h 0) (h 1) $ h 2
    rcases Finset.sum_mul_sq_le_sq_mul_sq .univ |![P, D.ε * Q, N]| 1 with k
    simp [quadraticForm3, parentEntry, rayDenominator, sum_univ_three, norm3] at *
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left k $ le_trans (abs_nonneg _) $ hB 0 0, mul_nonneg hH he.le]
  refine le_of_eq_of_le ?_ $ le_trans (tc (le_trans (by positivity [A.a_pos]) D.target_shear_lower) hP3 hQ3 hN3 fun i j ↦ le_trans (abs_add_le _ _) $ add_le_add (frameMatrix_abs_le _ hp hq hpq i j) $ frameMatrix_abs_le _ hp hq hpq i j) $ by
    gcongr
    exact P.B_bound _ htframes
    exact error_bound D _ D.center.2 _ htframes
  rw [nextCompression, normalizedCoupling_eq, ← frame_flux _ hp hq hpq, ← sq, parent_decomposition D, frameMatrix_parent _ _ hp hq hpq, ← frame_norm_sq _ hp hq hpq, targetShear, targetTime, time]
  simp [R, scaledRay, movingRay, normalizedFrame, rayScale, rayDenominator, sum_univ_three, quadraticForm3]
  field_simp
theorem PhysicalGeometryData.target_positive (G : PhysicalGeometryData A) : 0 < targetSize G :=
  (ratio_bound_from_target_growth G.ray_scale_pos G.Theta_pos le_rfl le_rfl G.geometryConclusion.target_growth).1

end EulerPacketMovingFrame
def EulerTransverseActivationSelection.activationConstant (CM CH : ℝ)  := 4 + 64 * CM ^ 2 + 2 * CH
open EulerTransverseActivationSelection
-- Merged_TransverseActivationTrial
namespace EulerTransverseActivationTrial

/-!
The explicit activation trial and its endpoint-energy bound.  The trial uses
the actual moving normal, not a deformation-frame condition number.  A layer
of width `1/h` gives `‖Λ‖ ≤ (4 + 64 CM² + 2 CH) h` under the source's low
history bounds.
-/

open EulerTerminalProjectionTrial EulerTerminalLayerRamp EulerMovingNormalProjection

variable {T : ℝ} (hT : 0 ≤ T) {m : IccPath T Space} (m1 : IccPath T Space) (hne : ∀ t, m t ≠ 0) (R : CLM U Space)

def projectionPath : IccPath T (CLM U Space) :=
  ⟨fun t ↦ (normalProjection $ m t).comp R,
    by
      have := (rankOne ℝ (E := Space) (F := Space)).continuous₂
      simp_rw [normalProjection_formula]
      fun_prop (disch := simp_all)⟩

def projectionDerivativePath : IccPath T (CLM U Space) :=
  ⟨fun t ↦ (normalProjectionDerivative (m t) $ m1 t).comp R,
    by have := (rankOne ℝ (E := Space) (F := Space)).continuous₂; unfold normalProjectionDerivative; fun_prop (disch := simp_all)⟩

variable (hd : ∀ t, HasDerivWithinAt (extendPath hT m) (m1 t) (Icc 0 T) t)

/-- The actual derivative of the explicit terminal-layer displacement. -/
def activationTrial h :=
  trialDerivative T hT h (projectionPath hne R) $ projectionDerivativePath m1 hne R

include hd in
theorem activationTrial_primitive h Y t :
    initialPrimitive hT (activationTrial hT m1 hne R h Y) t =
      ramp T h t • projectionPath hne R t Y := by
  erw [EulerTimeContinuousPrimitive.primitive_eq_path T hT (operatorEvaluation T (trialFrameDerivative h 0 $ projectionPath hne R) Y) _ $ fun s ↦ have := hd s
      (((((hasDerivWithinAt_id ..).sub_const T).const_mul h).exp.sub_const $ exp (-h * T)).div_const $ 1 - exp (-h * T)).smul (((this.norm_sq.inv _).smul $ (this.inner ℝ $ hasDerivWithinAt_const _ _ $ R Y).smul this).const_sub $ R Y) |>.congr_of_mem _ _ |>.congr_deriv ?_]
  all_goals simp_all [extendPath, projIcc_of_mem, operatorEvaluation, EulerContinuousPathCalculus.curryOperators, trialFrameDerivative, ramp, rampDerivative, projectionPath, projectionDerivativePath, normalProjection_formula, normalProjectionDerivative]
  module

-- Merged_TransverseActivationSelection

/-!
Source (26) for the actual stationary transverse solution.  The endpoint
matrix is the constructed Dirichlet-to-Neumann operator and its norm is
derived from the explicit moving-projection trial.  The selected velocity is
the genuine derivative η_t minus Mη, not a separately prescribed matrix output.
-/

variable [CompleteSpace U] (R : LIsom U Space) (M : IccPath T (CLEnd Space)) (p q : U) (h : ℝ)

/-- The actual terminal matrix after subtracting the prescribed shear. -/
def terminalPerturbation :=
  adjoint R.toContinuousLinearMap ∘L (M ⟨T, hT, le_rfl⟩ - h • rankOne ℝ (R q) (R p)) ∘L R.toContinuousLinearMap
/-- The activation choice is attached to the actual weak inverse, its continuous
physical derivative, and the derived endpoint energy bound. -/
theorem select_actual_activation_sel {C ε a b d cpp cpq cqp cqq : ℝ} {J} :
    16 * (C + 1) * ε ≤ 1 ∧ 0 ≤ a ∧ b ^ 2 ≤ a * d ∧ cpp < 0 ∧
      (abs a ≤ C ∧ abs b ≤ C ∧ abs d ≤ C ∧ J) ∧ abs cpp ≤ ε ∧ abs cqp ≤ ε ∧ abs cqq ≤ ε ∧ abs cpq ≤ ε →
    ∃ yp yq,
      (b - 1 - cqp) * yp + (d - cqq) * yq = 1 ∧
      (a - cpp) * yp + (b - cpq) * yq ∈ Icc (-8 * (C + 1)) 0 ∧
      abs yp + abs yq ≤ 8 * (C + 1) := by
  intro
  simp_all [abs_le]
  have : ε ≤ 1 / 16 := by nlinarith
  by_cases 1 / 2 < 1 + cqp - b
  use -(1 + cqp - b)⁻¹, 0
  swap
  generalize hE : (a - cpp) * (d - cqq) - (b - 1 - cqp) * (b - cpq) = Δ
  have : 1 / 4 ≤ Δ := by nlinarith
  use (cpq - b) / Δ, (a - cpp) / Δ
  all_goals rw [abs_of_neg, abs_of_nonneg]
  and_intros
  all_goals field_simp
  all_goals nlinarith

open EulerTimeWeakDerivative L2 EulerContinuousPathCalculus LinearMap.BilinForm in
include hd hne in
/-- The activation choice is attached to the actual weak inverse, its continuous
physical derivative, and the derived endpoint energy bound. -/
theorem select_actual_activation {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {Q Q1 : IccPath T (CLM W Space)} {H : IccPath T (CLEnd Space)} {c hc hQ K hK hH hsmall CM CH ε} hdQ
    (hRange : ∀ t η, ⟪m t, η⟫ = 0 → ∃ x, Q t x = η)
    (hR : ∀ Y, R Y ∈ (ℝ ∙ m ⟨T, hT, le_rfl⟩)ᗮ)
    (hHnorm : norm H ≤ CH * h ^ 2) (hHs : ∀ t, (H t).IsSymmetric)
    (hRay : ∀ t, m1 t = -adjoint (M t) (m t))
    (hh : 0 < h) (hLayer : 1 ≤ h * T)
    (hCH : 0 ≤ CH)
    (hM : ∀ t, ‖M t‖ ≤ CM * h)
    (hp : norm p = 1) (hq : norm q = 1) (hpq : inner ℝ p q = 0)
    (hesmall : 16 * (activationConstant CM CH + 1) * ε ≤ 1)
    (hB : ‖terminalPerturbation hT R M p q h‖ ≤ ε * h)
    (hBpp : ⟪terminalPerturbation hT R M p q h p, p⟫ < 0) :
    ∃ Y L,
      let u := fixedEndpointDerivative (hT := hT) (Q1 := Q1) (H := H) (K := K) hc hQ hdQ hK hH hsmall L Y
      let w := physicalVelocityPath T hT Q Q1 c hc hQ H u T - extendPath hT M T (initialRealPrimitive T u T)
      (∀ t, ∃ x, Q t x = initialRealPrimitive T u t) ∧ initialRealPrimitive T u T = R Y ∧ ⟪w, R q⟫ = 1 ∧ ⟪w, R p⟫ ∈ Icc (-8 * (activationConstant CM CH + 1)) 0 ∧
      norm Y ≤ 8 * (activationConstant CM CH + 1) / h := by
  have hbound {A : CLEnd U} {r} : norm A ≤ r * h →
      |⟪A p, p⟫ / h| ≤ r ∧ |⟪A p, q⟫ / h| ≤ r ∧ |⟪A q, q⟫ / h| ≤ r ∧ |⟪A q, p⟫ / h| ≤ r := by
    intro
    and_intros
    all_goals
      grw [abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_real_inner_le_norm, le_opNorm]
      simp_all
  have h12 : 1/2 ≤ 1 - exp (-h * T) := by
    rw [neg_mul, exp_neg]
    linarith [inv_anti₀ two_pos $ le_trans (by linarith) $ add_one_le_exp $ h * T]
  let L := activationTrial hT m1 hne R.toContinuousLinearMap h
  let S := fixedEndpointDerivative hc hQ hdQ hK hH hsmall L
  let G := energyOperator hT H
  let Λ := adjoint S ∘L G ∘L S
  have hG : IsPositive G := ⟨((IsSelfAdjoint.one _).sub $ IsSelfAdjoint.adjoint_conj ((timeMultiplier_adjoint ..).trans $ congrArg _ $ ContinuousMap.ext (isSelfAdjoint_iff_isSymmetric.2 $ hHs ·)) _).isSymmetric, fun x ↦ le_trans (by positivity) $ energyOperator_coercive T hT H K hK hH hsmall x⟩
  have hL : Λ.IsPositive := hG.adjoint_conj _
  have hLnorm : norm Λ ≤ activationConstant CM CH * h := by
    unfold activationConstant
    rw [norm_eq_iSup_rayleighQuotient _ hL.isSymmetric]
    refine ciSup_le fun Y ↦ ?_
    simp [reApplyInnerSelf_apply, abs_div, abs_of_nonneg, hL.inner_nonneg_left]
    have PL (p : IccPath T Space) b (hp : ∀ t, ‖p t‖ ≤ b * exp (h * (t - T))) : ‖pathLp hT p‖ ^ 2 * (2 * h) ≤ b ^ 2 := by
      rw [← le_div_iff₀ $ by positivity]
      refine le_trans (pathLp_sq_le_half T hT (by fun_prop : Continuous fun t ↦ (b * exp (h * (t - T))) ^ 2) fun t ↦ by grw [hp]) ?_
      simp [div_eq_mul_inv, ← mul_assoc, ne_of_gt hh, ← exp_nat_mul, mul_sub, mul_pow]
      positivity
    have hr {N K} : norm N ≤ K → ‖N / (1 - exp (-h * T))‖ ≤ 2 * K := by
      intro
      rw [norm_div, norm_of_nonneg (lt_of_lt_of_le one_half_pos h12).le, div_le_iff₀ $ by positivity]
      nlinarith [norm_nonneg N]
    have hr' (t : Icc 0 T) : ‖ramp T h t‖ ≤ 2 * exp (h * (t - T)) := hr $ abs_sub_le_of_nonneg_of_le (by positivity) le_rfl (by positivity) $ exp_monotone $ by nlinarith [t.2.1]
    have hproj t : ‖projectionPath hne R.toContinuousLinearMap t Y‖ ≤ norm Y :=
      norm_map R Y ▸ Submodule.norm_starProjection_apply_le ..
    let u := L Y
    let η := initialPrimitiveTimeLp hT u
    have h1 : norm u ^ 2 * _ ≤ _ := PL _ (2 * h * (1 + 4 * CM) * norm Y) fun t ↦ by
      simp [operatorEvaluation, curryOperators, trialFrameDerivative]
      grw [norm_add_le, norm_smul, norm_smul, rampDerivative, hr (abs_of_pos $ by positivity).le, hr', hproj, le_opNorm, show ‖projectionDerivativePath m1 hne R.toContinuousLinearMap t‖ ≤ 4 * (CM * h) by
        simp [projectionDerivativePath]
        grw [opNorm_comp_le, R.norm_toContinuousLinearMap_le, mul_one, normalProjectionDerivative, norm_neg, norm_add_le, norm_smul, norm_smul, norm_add_le]
        simp
        grw [abs_real_inner_le_norm, hRay, norm_neg, le_opNorm, adjoint.norm_map, hM]
        field_simp [*]
        linarith]
      linarith
    have hp : -⟪timeMultiplier hT H η, η⟫ * (2 * h) ≤ CH * h ^ 2 * (2 * norm Y) ^ 2 := by
      grw [neg_le_abs, abs_real_inner_le_norm, timeMultiplier_apply_le, hHnorm, ← show norm η ^ 2 * _ ≤ _ from PL (initialPrimitive hT u) (2 * norm Y) fun t ↦ by
        grw [activationTrial_primitive (hd := hd), norm_smul, hr', hproj]
        linarith]
      linarith
    refine div_le_of_le_mul₀ (sq_nonneg _) (by positivity) $ le_trans ?_ (by rw [energyOperator_inner, real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg $ h * norm Y * (1 - 4 * CM)] : ⟪G u, u⟫ ≤ _)
    obtain ⟨k, hk, hk0⟩ : ∃ k, u = S Y + k ∧ ⟪G (S Y), k⟫ = 0 := ⟨_, (sub_add_cancel _ _).symm, fixedEndpointDerivative_orthogonal ..⟩
    simp [*, Λ, adjoint_inner_left, inner_add_left, inner_add_right, hG.inner_left_eq_inner_right k, real_inner_comm $ G $ S Y, hG.inner_nonneg_right k]
  rcases (hL.inner_left_eq_inner_right q p).trans $ real_inner_comm _ _ with hs
  obtain ⟨yp, yq, hy⟩ := select_actual_activation_sel ⟨hesmall, by positivity [hL.inner_nonneg_left p],
    by
      field_simp
      simpa [sq, hs] using apply_mul_apply_le_of_forall_zero_le (innerₗ U ∘ₗ Λ) hL.inner_nonneg_left p q, div_neg_of_neg_of_pos hBpp hh,
    hbound hLnorm, hbound hB⟩
  let Y := (yp / h) • p + (yq / h) • q
  use Y, L
  intro u
  have hvRange Z := fixedEndpoint_range hc hQ hdQ hK hH hsmall L Z (hRange · _ $ by simp [L, ← initialPrimitive_apply _ hT, activationTrial_primitive (hd := hd), inner_smul_right, projectionPath, normalProjection, ← Submodule.mem_orthogonal_singleton_iff_inner_right])
  refine ⟨hvRange Y, ?_⟩
  have hLT Y : initialPrimitive hT (S Y) ⟨T, hT, le_rfl⟩ = R Y := by
    simp [*, S, L, fixedEndpointDerivative, initialPrimitive_eq_terminal_sub _ _ $ fixedFrameDerivative _ _ _ _, fixedFrameDerivative_trace_zero, -initialPrimitive_apply, activationTrial_primitive (hd := hd), ramp, projectionPath, ne_of_gt (lt_of_lt_of_le one_half_pos h12), -neg_mul, normalProjection, Submodule.starProjection_apply_eq_zero_iff]
  have hDN Z : ⟪physicalVelocityPath T hT Q Q1 c hc hQ H u T, R Z⟫ = ⟪Λ Y, Z⟫ := by
    symm
    let v := S Z
    let φ t := ⟪momentumPath hT Q Q1 H u t, initialCoordinates hT Q c hc hQ v t⟫
    rcases initialCoordinates_h1 T hT Q Q1 c hc hQ hdQ v with hx'
    calc _ = ⟪G u, v⟫ := adjoint_inner_left ..
      _ = ∫ t, deriv φ t ∂timeMeasure T := by
        rw [energyOperator_inner, inner_def, inner_def, ← integral_sub (integrable_inner ..) $ integrable_inner ..]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          momentumPath_ae hc hQ hdQ hK hH hsmall L Y $ by nlinarith,
          momentum_ae T hT Q u, realPrimitive_hasDerivAt_ae T $ initialMomentumForcing T hT Q Q1 H u, hx'.2.2,
          initialCoordinateDerivative_reconstruct_ae T hT Q Q1 c hc hQ hdQ $ hvRange Z,
          (Lp.coeFn_sub _ _).trans $ (momentum_ae T hT Q1 u).sub $ momentum_ae T hT Q _,
          initialPrimitiveTimeLp_ae T hT u, initialPrimitiveTimeLp_ae T hT v,
          timeMultiplier_ae T hT H $ initialPrimitiveTimeLp hT u]
          with t ht hp hpu hpd hxd hv hf hyu hyv hHu
        erw [((hpd.add_const _).inner ℝ hxd).deriv, hf, ← momentumPath, ← hp, hpu, hyv, hv, ← initialCoordinates_reconstruct T hT Q c hc hQ v (hvRange Z) ⟨t, ht⟩]
        simp [*, extendPath, projIcc_of_mem, inner_add_right, inner_sub_left, adjoint_inner_left]
        ring
      _ = _ := by
        erw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT, (absolutelyContinuous_inner ((realPrimitive_absolutelyContinuous T _).add contDiffOn_const.absolutelyContinuousOnInterval) hx'.1).integral_deriv_eq_sub]
        change φ T - φ 0 = _
        simp [φ, initialCoordinates.eq_1 (t := 0), ← show adjoint (extendPath hT Q T) (physicalVelocityPath T hT Q Q1 c hc hQ H u T) = momentumPath hT Q Q1 H u T by rw [physicalVelocityPath, map_add]; exact congrArg (_ + ·) (gram_inverse_apply hc (hQ _) _) |>.trans (add_sub_cancel _ _), adjoint_inner_left, ← hLT Z, extendPath]
        congr 1
        exact initialCoordinates_reconstruct (huRange := hvRange Z) ..
  grw [norm_add_le]
  simp [*, show initialRealPrimitive T u T = _ from hLT Y, terminalPerturbation, adjoint_inner_left, extendPath, Y, inner_sub_left, inner_add_left, real_inner_smul_left,
    inner_eq_zero_symm.1, norm_smul, abs_of_pos] at *
  field_simp at *
  and_intros
  all_goals linarith

end EulerTransverseActivationTrial
-- Merged_PacketActivationData
namespace EulerPacketActivationHistory

open Submodule EulerTransverseEndpointParameter EulerTransverseEndpointCoordinates EulerTimeH1OperatorProduct EulerTransverseGramPath EulerTransverseInitialInverse EulerTransverseStrongAlgebra EulerTransverseActivationTrial EulerTimeH1FrameTransport EulerCoerciveEndpointBounds
variable {V : Type*} [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : Data U} (B : HistoryData D) (L : CLM V (TimeLp D.T Space))
def stationaryDerivative :=
  fixedEndpointDerivative B.coefficients.lower_pos (B.coefficients.labelFrame_lower 0) (B.coefficients.labelFrame_derivative 0) B.potential_nonneg
    (B.coefficients.labelHessian_upper 0) B.small L

theorem exists_activated_primary τ (htau : 0 < τ) (htT : τ < D.T) (B : InitialHistory D htau htT)
    m v (hm : m τ ≠ 0) (hv : v τ ≠ 0) (hmv : ⟪m τ,v τ⟫=0)
    (hchoice : D.m₀=activationDirection (D.deformationEquiv ⟨τ,htau.le,htT.le⟩ 0)
      (cross (unit $ m τ) $ unit $ v τ))
    (hHs : ∀ t, (B.H t 0).IsSymmetric)
    h CM CH ζ a ε (hh : 0 < h) (hLayer : 1 ≤ h*τ)
    (hCH : 0 ≤ CH) (hz' : 0 ≤ ζ) (he' : 0 < ε)
    (hM : ∀ t : Icc 0 τ, ‖(D.initial htau htT.le).M.field t 0‖ ≤ CM*h)
    (hHnorm : ‖B.coefficients.labelHessian 0‖ ≤ CH*h^2)
    (hzsmall : 16*(activationConstant CM CH+1)*ζ ≤ 1)
    (hB : ‖D.M ⟨τ,htau.le,htT.le⟩ 0-
      h • rankOne ℝ (unit $ v τ) (unit $ m τ)‖ ≤ ζ*h)
    (hBpp : ⟪D.M ⟨τ,htau.le,htT.le⟩ 0 (unit $ m τ),unit $ m τ⟫ < 0) :
    ∃ ξ lam, ξ ≠ 0 ∧ 0 ≤ lam ∧
        lam ≤ 8*(activationConstant CM CH+1)/ε ∧
        norm ξ ≤ 8*(activationConstant CM CH+1)*D.inverseBound/h ∧
        scaledVelocity m v (uncutVelocity B ξ · 0) τ a ε 0 0 = -lam ∧
      scaledVelocity m v (uncutVelocity B ξ · 0) τ a ε 0 1 = 1 := by
  let z0 := D.initial htau htT.le
  let n := pathEvaluation 0 z0.normal.field
  let T' : Icc 0 z0.T := ⟨τ,by positivity,le_rfl⟩
  have hn : n T' = _ := actual_normal_of_activation_choice D hchoice
  have hdm := fun t : Icc 0 _ ↦ (z0.normal_hasDerivWithinAt t t.2 0).congr_deriv $ show _ = pathEvaluation 0 z0.normalDerivative t by
    rw [extendPath,projIcc_val]
    rfl
  let C := B.coefficients
  rcases z0.T_pos with t1
  rcases le_of_lt t1 with t0
  rcases C.lower_pos with q1
  rcases C.labelFrame_lower 0 with q2
  rcases C.labelFrame_derivative 0 with q3
  rcases C.labelHessian_upper 0 with q4
  rcases C.potential_nonneg with q5
  rcases C.small with q6
  obtain ⟨Y,L,hR,hE,hwq,hwp,hsize⟩ := select_actual_activation _ _ (HistoryData.normal_ne_zero · 0) hdm (referencePlane $ n T').subtypeₗᵢ (pathEvaluation 0 _) ⟨unit $ m τ,by simp [hn,inner_smul_right,inner_cross_first,mem_orthogonal_singleton_iff_inner_left]⟩ ⟨unit $ v τ,by simp [hn,inner_smul_right,inner_cross_second,mem_orthogonal_singleton_iff_inner_left]⟩ h q3 (z0.frame_range · 0) coe_mem hHnorm hHs (z0.normalDerivative_apply · 0) hh hLayer hCH hM (by simpa using unit_norm hm) (by simpa using unit_norm hv) (by simpa using unit_inner_zero hmv) hzsmall (by
    grw [terminalPerturbation, opNorm_comp_le, opNorm_comp_le, adjoint.norm_map, LinearIsometry.norm_toContinuousLinearMap_le, LinearIsometry.norm_toContinuousLinearMap_le, one_mul, mul_one]
    exact hB) $ by
    erw [comp_apply, adjoint_inner_left]
    simpa [inner_sub_left,real_inner_smul_left,inner_eq_zero_symm.1 $ unit_inner_zero hmv]
  rcases z0.frame_range T' 0 _ $ mem_orthogonal_singleton_iff_inner_right.1 Y.2 with ⟨ξ,hx'⟩
  let u := stationaryDerivative B L Y
  have hw : C.labelVelocity 0 ξ T' = physicalVelocityPath _ t0 _ (C.labelFrameDerivative 0) _ q1 q2 (C.labelHessian 0) u T' - extendPath t0 (pathEvaluation 0 z0.M.field) T' (initialRealPrimitive _ u T') := by
    let a := affineTrial t0 (C.labelFrame 0) $ C.labelFrameDerivative 0
    have hA t : initialPrimitive t0 (a ξ) t = C.labelFrame 0 t (z0.T⁻¹ • t.1 • ξ) := by
      simp [z0, a, affineTrial, initialPrimitive_initialProductDerivative, q3, initialPrimitive_constantFieldOperator, -initialPrimitive_apply]
    rcases hA ⟨_, t0, le_rfl⟩ with hT
    simp [ne_of_gt t1] at hT
    let x := u - stationaryDerivative B a ξ
    have h0 : initialTrace t0 x = 0 := by
      have := (hE.trans hx'.symm).trans hT.symm
      simp [initialRealPrimitive] at this
      rw [map_sub, sub_eq_zero]
      refine this.trans ?_
      simp [C, stationaryDerivative, fixedEndpointDerivative, fixedFrameDerivative_trace_zero t0 q3]
      rfl
    rcases frameLeftInversePath_hasDerivWithinAt _ _ _ _ q1 q2 t0 q3 with q7
    rcases energyOperator_coercive _ t0 _ _ q5 q4 q6 x with h
    nth_rw 3 [← show fixedFrameDerivative t0 _ _ ⟨_, (initialTrace_productDerivative _ t0 _ _ q7 x).trans $ by simp [h0]⟩ = x from terminalPrimitive_injective _ t0 $ by
      ext s
      rcases hR s with ⟨z, hz⟩
      obtain ⟨z', hz'⟩ := fixedEndpoint_range q1 q2 q3 q5 q4 q6 a ξ (fun s ↦ ⟨_, (hA s).symm⟩) s
      erw [terminalPrimitive_productDerivative _ t0 _ _ q3, terminalPrimitive_productDerivative _ t0 _ _ q7, ← show C.labelFrame 0 s (z - z') = terminalPrimitive t0 x s by
        rw [map_sub, hz, hz']
        exact (DFunLike.congr_fun (map_sub (initialPrimitive t0) _ _) s).symm.trans $ sub_eq_self.2 h0, frameLeftInverse_apply]
      exact q2 s] at h
    simp [x, u, C, inner_sub_left, stationaryDerivative, fixedEndpointDerivative_orthogonal (hK := B.potential_nonneg) (hH := q4), mul_nonpos_iff_pos_imp_nonpos, sub_eq_zero] at h
    have := @extendPath_continuous
    have := @realPrimitive_continuous
    have := @initialRealPrimitive_continuous
    have := volume.eqOn_Icc_of_ae_eq t1.ne (show _ =ᵐ[_] coordinateVelocityPath _ t0 _ _ _ q1 q2 _ u from (forced_reconstruction q1 q2 q3 q5 q4 q6 t1 (C.labelFrame_second_derivative 0) (C.labelFrame_equation 0) ξ).1.symm.trans $ by
      rw [← initialCoordinateOperator_product _ t0 _ _ _ q1 q2 q3 $ (coordinateSlope ..) ξ, coordinateSlope_product]
      erw [← h]
      filter_upwards [momentumPath_ae q1 q2 q3 q5 q4 q6 L Y t1,
        momentum_ae _ t0 (C.labelFrame 0) _, initialCoordinateDerivative_reconstruct_ae _ t0 _ _ _ q1 q2 q3 hR] with s hp hpm hu
      erw [coordinateVelocityPath, ← hp, hpm]
      exact (inverse_momentum_identity _ q1 (q2 _) _ _ _ hu).symm) (by fun_prop) (by fun_prop [coordinateVelocityPath, momentumPath, initialCoordinates]) T'.2
    simp [extendPath] at this
    simp [z0, EulerCylinderDirichlet.Coefficients.labelVelocity, historyVelocity, this, physicalVelocityPath,extendPath,eq_sub_iff_add_eq',← initialCoordinates_reconstruct _ t0 _ _ q1 q2 u hR]
    exact (z0.strain_equation ..).symm
  rcases hw ▸ hwq with hqv
  rcases uncutVelocity_history B ξ T' 0 with hU
  obtain ⟨γ,hp,_,_⟩ : ∃ γ, ⟪unit $ m τ,uncutVelocity B ξ τ 0⟫ = γ ∧ _ ≤ γ ∧ γ ≤ 0 := ⟨_,hU.trans hw ▸ real_inner_comm _ _,hwp.1,hwp.2⟩
  refine ⟨ξ,-γ/ε,by rintro rfl; simp at hqv,by bound,by bound [hz'],by
    erw [← z0.R.norm_map,coe_norm,← z0.inverse_left T' 0 $ z0.R ξ,hx']
    exact le_of_le_of_eq (le_of_opNorm_le_of_le _ (D.inverse_norm _ 0) hsize) $ by ring,?_,?_⟩
  all_goals simp [scaledVelocity, movingVelocity, physicalTime, normalizedFrame, frame, velocityScale, neg_div, hp]
  exact hU ▸ (real_inner_comm _ _).trans hqv


variable {T : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothCoefficientPath (Icc 0 T) V)
theorem coefficient_label_norm  x :
    ‖pathEvaluation x A.field‖ ≤ norm A.field :=
  (ContinuousMap.norm_le _ $ norm_nonneg _).2 fun t ↦ le_trans ((A t).norm_coe_le_norm x) $ A.field.norm_coe_le_norm t

theorem coefficient_difference
     t x :
    ‖A t x-A t 0‖ ≤ norm A.derivative.field*‖x-0‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ (A.smooth t).differentiable nofun z)
    (fun z _ ↦ A.derivativeField_eq t z ▸ (BoundedContinuousFunction.norm_coe_le_norm ..).trans $ ContinuousMap.norm_coe_le_norm ..) trivial trivial

theorem coefficient_label_difference
    x :
    ‖pathEvaluation x A.field-pathEvaluation 0 A.field‖ ≤ norm A.derivative.field*‖x-0‖ :=
  (ContinuousMap.norm_le _ $ by positivity).2 (coefficient_difference A · x)


def historyTransportCost :=
  1+((2*D.frameLower⁻¹^2*norm D.frame.field^2*norm D.frameDerivative.field+
    D.frameLower⁻¹*norm D.frameDerivative.field)*D.T+D.frameLower⁻¹*norm D.frame.field)

def historyLabelSizeCost :=
  historyCost D.T D.frameLower ‖D.frame.field‖ ‖D.frameDerivative.field‖
    (D.T*norm D.frameDerivative.field+norm D.frame.field) (1+D.T^2*norm B.H.field)
    $ historyTransportCost (D := D)

def historyLabelDifferenceCost :=
  historyDifferenceCost D.T D.frameLower ‖D.frame.field‖ ‖D.frameDerivative.field‖
    (D.T*norm D.frameDerivative.field+norm D.frame.field) (1+D.T^2*norm B.H.field)
    (historyTransportCost (D := D)) ‖D.frame.derivative.field‖
    ‖D.frameDerivative.derivative.field‖ ‖B.H.derivative.field‖

omit [CompleteSpace U] in
theorem historyLabelDifferenceCost_nonneg : 0 ≤ historyLabelDifferenceCost B := by
  unfold historyLabelDifferenceCost historyDifferenceCost slopeDifferenceCost slopeCost endpointDifferenceCost generatorDifferenceCost traceCost affineCost historyTransportCost
  positivity [D.T_pos, D.frameLower_pos]

theorem label_core x : ‖B.coefficients.labelVelocity x‖ ≤ historyLabelSizeCost B ∧ ‖B.coefficients.labelVelocity x-B.coefficients.labelVelocity 0‖ ≤ historyLabelDifferenceCost B*‖x-0‖ := by
  constructor
  refine le_of_le_of_eq (comp_bound (le_trans (multiplier_norm _) ?_) $ comp_bound (generatorTrace_norm_le _ _ ?_ _ _ $ generator_norm_le _ _ ?_ ?_) (coordinateSlope_norm_le _ _ _ _ _ _ _ ?_ ?_ ?_).1) (mul_assoc ..).symm
  case' right => apply historyVelocity_sub_norm_le_of_coefficient_bounds
  case h0 | h1 | hHdiff => apply coefficient_label_difference
  all_goals
    try unfold transportCost historyTransportCost
    try gcongr
  all_goals first | positivity [D.frameLower_pos, D.T_pos] | apply coefficient_label_norm | rfl

theorem historyLabelSizeCost_nonneg : 0 ≤ historyLabelSizeCost B :=
  le_trans (by positivity) (label_core B 0).1

end EulerPacketActivationHistory
-- Merged_ParentPacketSourceData
section





namespace EulerPacketGeometrySourceGrowth
open EulerPacketMovingFrame.PhysicalGeometryData
variable [CompleteSpace U]
  {V : Data U} {τ} {P : SourceFrame V τ}
  {A : GeometryParameters P} (D : Data U) (G : PhysicalGeometryData A)

def _root_.EulerPacketMovingFrame.PhysicalGeometryData.growthCurve (T : ℝ) : ContinuousMap (Icc 0 T) ℝ :=
  ⟨fun t ↦ curve G $ a G/ε G*t, by fun_prop⟩

abbrev GrowthBounds cost amplitude cap (g : ContinuousMap (Icc 0 D.T) ℝ) :=
  (∀ t, 0 < g t) ∧ g ⟨0,le_rfl,D.T_nn⟩=1 ∧
    PhysicalGrowth D halfBall g cost ∧ ∀ t, amplitude*g t ≤ cap

theorem controlledGrowth
    (horizon : V.T=τ+D.T)
    (hstrain : ∀ x (t : Icc 0 D.T), M G x (τ+t)=D.M t x)
    (hnormal : ∀ x (t : Icc 0 D.T), r G x (τ+t)=D.normal t x)
    {δ child} (hd : 0 ≤ δ) (hh : 0 ≤ child) :
    GrowthBounds D (560*Θ G^10/ε G) (amplitude G δ child) (8*exp 6*δ*child/s₀ G)
      $ growthCurve G D.T :=
  let H := geometryConclusion G
  have ha := A.a_pos
  have he := A.epsilon_pos
  have hscaled (t : Icc 0 D.T) : a G/ε G*t ∈ Icc 0 G.Θ :=
    ⟨by positivity [t.2.1], by
      grw [t.2.2]
      simp [ParentFrame.horizon, horizon, div_mul_eq_mul_div]⟩
  ⟨fun t ↦ H.profile_positive _ (hscaled t).1, by simp [growthCurve, H.profile_initial],
    fun x hx w hw hw0 t s hst ↦ by
      simp only [physicalRhs, ← hstrain ⟨x,hx⟩, ← hnormal ⟨x,hx⟩] at *
      simpa [time, physicalTime, growthCurve, mul_div_assoc, ← mul_assoc, ne_of_gt ha, ne_of_gt he] using
        H.tangent_propagator _ (w ∘ (· -τ)) (fun r hr ↦ by
          simpa using (hw ⟨r-τ,by grind⟩).scomp r ((hasDerivWithinAt_id r _).sub_const _) fun _ _ ↦ by grind)
        (by simpa using hw0) _ _
        (hscaled s).1 (by gcongr) (hscaled t).2, fun t ↦ le_of_eq_of_le (mul_comm_div ..) $
      le_of_le_of_eq (mul_le_mul_of_nonneg_left (H.profile_size _ $ hscaled t) $ by positivity) $ by ring⟩

end EulerPacketGeometrySourceGrowth
open EulerPacketActivationHistory
namespace EulerPacketSourceGeometry
variable {D : Data U} {τ : ℝ}

namespace ParentFrame

variable (P : SourceFrame D τ)

def terminalBound CM CH :=
  8*(activationConstant CM CH+1)*D.inverseBound/shear P

def neighborCost {htau htT} (H : InitialHistory D htau htT) CM CH :=
  norm D.M.derivative.field+
    3*norm D.normal.derivative.field/(rayScale P htau htT*epsilon P)+
    2*historyLabelDifferenceCost H*terminalBound P CM CH/epsilon P

/-- The activated solution supplies the physical geometry on the joined interval. -/
def joinedPhysical [CompleteSpace U] P (A : GeometryParameters P)
    (htau : 0 < τ) (htT : τ < D.T) (H : InitialHistory D htau htT)
    ξ lam {CM CH} (hxi : norm ξ ≤ terminalBound P CM CH) (hlam : 0 ≤ lam)
    (hfirst : scaledVelocity P.m P.v (uncutVelocity H ξ · 0)
      τ P.a P.epsilon 0 0 = -lam)
    (hsecond : scaledVelocity P.m P.v (uncutVelocity H ξ · 0)
      τ P.a P.epsilon 0 1 = 1)
    (hsmall : 1000000*neighborStabilityConstant*
      (16*(epsilon P*horizon P*(4*G P)^2+(error P+neighborCost P H CM CH)))*horizon P^40 ≤ 1)
    (hnormal : D.m₀=activationDirection (D.deformationEquiv ⟨τ,htau.le,htT.le⟩ 0)
      (cross (unit $ m P τ) $ unit $ v P τ)) : PhysicalGeometryData A := by
  have h := lmem htT
  have hs : 0 < rayScale P htau htT := inv_pos.2 $ norm_pos_iff.2 $ forward_adjoint_ne_zero _ $ (orthonormal P h).ne_zero 2
  have he := A.epsilon_pos
  have := historyLabelDifferenceCost_nonneg H
  have := hxi.trans' $ norm_nonneg _
  have bound x (hx : x ∈ halfBall) {c} (hle : c ≤ neighborCost P H CM CH) :=
    (mul_le_mul_of_nonneg_right hle $ norm_nonneg x).trans $
      mul_le_of_le_one_right (by unfold neighborCost; positivity) $ hx.trans $ by norm_num
  have hcb := mul_le_of_le_one_right hs.le A.epsilon_small
  have hc := mul_pos hs he
  have ho := (orthonormal P h).norm_eq_one
  have hn := ho 2
  have hU := uncutVelocity_history H ξ ⟨τ,by grind⟩
  refine ⟨by positivity, fun x ↦ H.coefficients.labelCoordinate x ξ ⟨0,le_rfl,by positivity⟩, rayScale P htau htT,
    error P+neighborCost P H CM CH, lam, hs, hlam, hsmall, fun x hx t ht ↦ le_trans (norm_le_insert' ..) $ add_le_add (remainder_bound P t ht) $ le_trans (by simpa [sourceError, sourceMatrix] using coefficient_difference _ _ x) $
      bound x hx $ by simp [neighborCost, add_assoc]; positivity, ?_, ?_⟩
  all_goals
    intro x hx
    have hd := coefficient_difference D.normal ⟨τ,by grind⟩ x
    have hxy := le_trans (ContinuousMap.norm_coe_le_norm _ (⟨τ,by grind⟩ : EvolutionInterval τ)) $ le_of_opNorm_le_of_le _ (label_core H x).2 hxi
    have := scaled_inner_difference_le (ho 0) hc hcb hd
    have := scaled_inner_difference_le (ho 1) hc le_rfl hd
    have := scaled_inner_difference_le hn hc hcb hd
    have := scaled_inner_difference_le (ho 0) he le_rfl hxy
    have := scaled_inner_difference_le (ho 1) he A.epsilon_small hxy
    have := bound x hx $ le_add_of_le_of_nonneg (le_add_of_nonneg_left $ norm_nonneg _) $ by positivity
    have := bound x hx $ le_add_of_nonneg_left $ by positivity
    simp_all [norm3, scaledRay, movingRay, scaledVelocity, movingVelocity, physicalTime, normalizedFrame, frame, EulerPacketRay.rayScale, velocityScale, actual_normal_of_activation_choice D hnormal, ParentFrame.rayScale,
      inner_smul_right, inner_cross_first, inner_cross_second, div_eq_mul_inv, sourceRay, D.clamp_coe ⟨τ,by grind⟩, uncutVelocity, ne_of_gt]
    linarith [error_nonneg P]

def forwardError (P : SourceFrame D 0) :=
  error P+norm D.M.derivative.field

variable {P : SourceFrame D 0}
  (hm : D.m₀=cross (unit $ m P 0) (unit $ v P 0))

theorem forwardError_nonneg : 0 ≤ forwardError P := add_nonneg P.error_nonneg $ norm_nonneg _

def forwardCoordinate := D.R.symm
  ⟨unit $ v P 0,Submodule.mem_orthogonal_singleton_iff_inner_left.mpr $ hm ▸ inner_cross_second _ _⟩

/-- At time zero the ray and the velocity have the exact initial coordinates. -/
def forwardPhysical [CompleteSpace U] (A : GeometryParameters P)
    (hF : ∀ x, D.F ⟨0,le_rfl,D.T_nn⟩ x=ContinuousLinearMap.id ℝ Space)
    (hsmall : 1000000*neighborStabilityConstant*
      (16*(epsilon P*horizon P*(4*G P)^2+forwardError P))*horizon P^40 ≤ 1) :
    PhysicalGeometryData A := by
  refine ⟨le_rfl, fun _ ↦ forwardCoordinate hm, 1, forwardError P, 0,
    zero_lt_one, le_rfl, hsmall, fun x hx t ht ↦ le_trans (norm_le_insert' ..) $ add_le_add (remainder_bound P t ht) $ le_trans (by simpa [sourceError, sourceMatrix] using coefficient_difference _ _ x) $ mul_le_of_le_one_right (norm_nonneg _) $ le_trans hx $ by norm_num, ?_, ?_⟩
  all_goals
    intro x
    simp_all [norm3, scaledRay, movingRay, scaledVelocity, movingVelocity, physicalTime, normalizedFrame, frame, EulerPacketRay.rayScale, velocityScale, sourceRay, Data.clamp, show D.FInv _ x = 1 from ext (by simpa [hF] using D.inverse_left ⟨0,lmem D.T_pos⟩ x), adjoint_one, inner_cross_first, inner_cross_second, inner_cross_cross, EulerPacketForwardFactorization.uncutVelocity_initial, forwardCoordinate, unit_inner_self, unit_inner_zero, ray_nonzero P, velocity_nonzero P, tangent P, lmem D.T_pos, -inner_self_eq_norm_sq_to_K, forwardError_nonneg]

end ParentFrame
end EulerPacketSourceGeometry

open EulerMeanPacketProvider EulerPacketForwardFactorization
namespace EulerParentPacketFrames
open SmoothTimeField EulerFixedEndpointClassical
structure Parent where
  T : ℝ
  T_pos : 0 < T
  ell : ℝ
  ell_pos : 0 < ell
  ell_le_one : ell ≤ 1
  (displacement velocity acceleration : SmoothTimeField (Icc 0 T) Space Space)
  displacement_time : TimeDerivative T T_pos.le displacement velocity
  velocity_time : TimeDerivative T T_pos.le velocity acceleration
  initial : ∀ x, displacement ⟨0,le_rfl,le_of_lt T_pos⟩ x=0
  determinant : ∀ (t : Icc 0 T) x,
    (operatorMatrix $ ContinuousLinearMap.id ℝ Space+
      fderiv ℝ (displacement t) (ell • x)).det=1

namespace Parent

variable (G : Parent)
theorem T_nn : 0 ≤ T G := G.T_pos.le

def zeroTime : Icc 0 G.T := ⟨0,le_rfl,T_nn G⟩

def frame : SmoothTimeField (Icc 0 G.T) Space EndSpace :=
  (constant $ ContinuousLinearMap.id ℝ Space).add
    $ G.displacement.derivative.precompLinear $ ell G • ContinuousLinearMap.id ℝ Space

def first : SmoothTimeField (Icc 0 G.T) Space EndSpace :=
  G.velocity.derivative.precompLinear $ ell G • ContinuousLinearMap.id ℝ Space

def second : SmoothTimeField (Icc 0 G.T) Space EndSpace :=
  G.acceleration.derivative.precompLinear $ ell G • ContinuousLinearMap.id ℝ Space

def inverse :=
  bilinear cofactorBilinear G.frame G.frame

def strain : SmoothTimeField (Icc 0 G.T) Space EndSpace :=
  bilinear (compL ℝ Space Space Space) G.first G.inverse

def curvature :=
  (bilinear (compL ℝ Space Space Space) G.second G.inverse).map
    $ -ContinuousLinearMap.id ℝ EndSpace

variable (t x)
@[simp] theorem frame_apply :
    frame G t x = ContinuousLinearMap.id ℝ Space+
      fderiv ℝ (displacement G t) (ell G • x) :=
  congrArg (_ + ·) $ derivativeField_eq (displacement G) t _

@[simp] theorem first_apply :
    first G t x = fderiv ℝ (velocity G t) (ell G • x) :=
  derivativeField_eq ..

@[simp] theorem second_apply :
    second G t x = fderiv ℝ (acceleration G t) (ell G • x) :=
  derivativeField_eq ..

@[simp] theorem inverse_apply :
    inverse G t x = adjugate (frame G t x) := rfl

@[simp] theorem strain_apply :
    strain G t x = (first G t x).comp (inverse G t x) := rfl

@[simp] theorem curvature_apply :
    curvature G t x = -((second G t x).comp $ inverse G t x) := rfl

theorem frame_det : (operatorMatrix $ frame G t x).det=1 := by simpa using determinant G t x

variable (v)
theorem inverse_left :
    inverse G t x (frame G t x v)=v :=
  congrArg (· v) $ adjugate_comp _ $ frame_det G t x

theorem inverse_right :
    frame G t x (inverse G t x v)=v :=
  congrArg (· v) $ comp_adjugate _ $ frame_det ..

theorem frame_time : TimeDerivative _ G.T_nn G.frame G.first :=
  fun t x ↦ (G.displacement_time.derivative.precompLinear _ t x).const_add _

theorem first_time : TimeDerivative _ G.T_nn G.first G.second :=
  G.velocity_time.derivative.precompLinear _

theorem frame_initial : frame G G.zeroTime x = ContinuousLinearMap.id ℝ Space := by
  simp [zeroTime, funext G.initial]

theorem inverse_initial : inverse G G.zeroTime x v=v := (frame_initial G x ▸ inverse_left G _ x v :)

theorem strain_equation :
    first G t x v = strain G t x (frame G t x v) := by
  rw [strain_apply,comp_apply,inverse_left]

theorem second_equation :
    second G t x v = -curvature G t x (frame G t x v) := by
  simp [-inverse_apply, -frame_apply, inverse_left]

def initialStrain :=
  BoundedSmoothField.ofTime G.first G.zeroTime

end Parent
structure LowBounds (G : Parent) where
  Be : ℝ
  Bc : ℝ
  r : ℝ
  K : ℝ
  Be_nonneg : 0 ≤ Be
  Bc_nonneg : 0 ≤ Bc
  r_nonneg : 0 ≤ r
  r_le_quarter : r ≤ 1/4
  K_nonneg : 0 ≤ K
  exterior_lower : ∀ x, r ≤ ‖G.ell • x‖ → ∀ v : Space,
    -Be*norm v^2 ≤ ⟪G.initialStrain x v,v⟫
  core_lower : ∀ x, ‖G.ell • x‖ < r → ∀ v : Space,
    -Bc*norm v^2 ≤ ⟪G.initialStrain x v,v⟫
  curvature_upper : ∀ t x v, ⟪G.curvature t x v,v⟫ ≤ K*norm v^2
  small : K*(G.T^2/2)+Be*G.T+boundaryLocalizationC2*Bc*r^3*G.T ≤ 1/2

namespace LowBounds

variable {G} (H : LowBounds G)

/-- The unlocalized seed has no boundary padding. -/
def L := boundaryLocalizationC1*Bc H + if r H = 0 then 0 else 1

theorem L_nonneg : 0 ≤ L H := by
  unfold L
  positivity [boundaryLocalizationC1_nonneg, Bc_nonneg H]

end LowBounds

namespace Parent

variable (G : Parent) (t : ℝ) [CompleteSpace U] {m : Space} (hm : norm m=1) (R : LIsomEquiv U (referencePlane m)) {S : Set Space} (hS : IsCompact S)

theorem timeDerivative_pointwise {T hT} {f g : SmoothTimeField _ Space EndSpace}
    (h : TimeDerivative T hT f g) : IccPath.HasPointwiseDerivative hT f.field g.field :=
  fun t ht ↦ by
  unfold extendPath
  exact projIcc_of_mem _ ht ▸ h _

def meanData (H : LowBounds G) : Data where
  __ := G
  __ := H
  ℓ := ell G
  ℓ_pos := ell_pos G
  ℓ_le_one := ell_le_one G
  F := G.frame.toSmoothCoefficientPath
  F₁ := G.first.toSmoothCoefficientPath
  F₂ := G.second.toSmoothCoefficientPath
  M := G.strain.toSmoothCoefficientPath
  H := G.curvature.toSmoothCoefficientPath
  FInv := G.inverse.field
  M0 := initialStrain G
  L := H.L
  L_lower := le_add_of_nonneg_right $ by positivity
  inverse_left := inverse_left G
  inverse_right := inverse_right G
  inverse_initial := inverse_initial G
  derivative_initial _ := rfl
  frame_time := timeDerivative_pointwise G.frame_time
  derivative_time := timeDerivative_pointwise G.first_time
  second_equation := second_equation G
  strain_equation := strain_equation G

def position t x :=
  x+displacement G t x

@[simp] theorem position_initial x : position G G.zeroTime x=x := by
  simp [position, zeroTime, initial]

theorem position_frame t x :
    HasFDerivAt (position G t) (frame G t x) $ ell G • x :=
  frame_apply .. ▸ EulerChildParticleTime.displaced_hasFDerivAt t _

def strainDerivative :=
  ((SmoothTimeField.bilinear (compL ℝ Space Space Space) G.strain G.strain).add G.curvature).map
    $ -ContinuousLinearMap.id ℝ EndSpace

@[simp] theorem strainDerivative_apply t x :
    strainDerivative G t x =
      -(strain G t x).comp (strain G t x)-curvature G t x :=
  neg_add' ..

theorem strain_time : TimeDerivative _ G.T_nn G.strain G.strainDerivative := fun t x ↦
  let u r : EndSpaceˣ := ⟨frame G r x, _, ext $ inverse_right G r x, ext $ inverse_left G r x⟩
  ((first_time G t x).clm_comp $ ((hasFDerivAt_ringInverse $ u _).comp_hasDerivWithinAt t.1 $ frame_time G t x).congr_of_mem (fun _ _ ↦ (Ring.inverse_unit $ u _).symm) t.2).congr_deriv $ by
    simp
    abel

def centerStrain :=
  extendPath G.T_nn G.strain.field t 0

def centerCurvature :=
  extendPath G.T_nn G.curvature.field t 0

def centerStrainDerivative :=
  extendPath G.T_nn G.strainDerivative.field t 0

def sourceNormal m t :=
  (G.inverse.realField G.T_nn t 0).adjoint m

def transverseData : Data U where
  __ := G
  support := S
  support_compact := hS
  m₀ := m
  m₀_unit := hm
  R := R
  F := G.frame.toSmoothCoefficientPath
  F₁ := G.first.toSmoothCoefficientPath
  FInv := G.inverse.toSmoothCoefficientPath
  M := G.strain.toSmoothCoefficientPath
  inverse_left := inverse_left G
  inverse_right := inverse_right G
  frame_time := timeDerivative_pointwise G.frame_time
  strain_equation := strain_equation G

def historyData (H : LowBounds G) : HistoryData (transverseData G hm R hS) where
  H := G.curvature.toSmoothCoefficientPath
  jacobi t ht x := (timeDerivative_pointwise G.first_time t ht x).congr_deriv $ ext $ second_equation G _ x
  potential := H.K
  potential_nonneg := H.K_nonneg
  potential_bound := H.curvature_upper
  small := H.small.trans' $ by
    cases G
    cases H
    simp [add_assoc, transverseData]
    positivity [boundaryLocalizationC2_nonneg]

omit [CompleteSpace U] in
theorem source_normal_eq (t : Icc 0 G.T) :
    (transverseData G hm R hS).normal.field t 0 = sourceNormal G m t := by
  rw [sourceNormal, realField_apply]
  rfl

def sourceVelocity η t :=
  uncutVelocity (transverseData G hm R hS) η t 0

theorem joined_initialCoordinate_ne_zero {s} {hs : 0 < s} {hsT : s < T G} (B : InitialHistory (transverseData G hm R hS) hs hsT) ξ (hx' : ξ ≠ 0) :
    B.coefficients.labelCoordinate 0 ξ ⟨0,le_rfl,hs.le⟩ ≠ 0 := by
  intro
  let K := B.coefficients
  have := deriv_zero_const _ (Subtype.forall.1 fun r ↦ (displacement_hasDerivWithinAt K.time_pos (K.labelFrame_second_derivative 0) (K.labelFrame_equation 0) ξ r).congr_deriv $ by
    have := congrArg norm ((uncutVelocity_history ..).symm.trans $ physical_homogeneous_unique (fun _ ↦ 0) (uncutVelocity_equation B ξ · 0) G.zeroTime (initialInclusion hsT.le r) $ by simp_all [EulerPacketPrimaryFactorization.uncutVelocity, EulerPacketForwardFactorization.uncutVelocity, physical]) ▸ K.labelFrame_lower 0 r _
    simp at this
    simpa using nonpos_of_mul_nonpos_right this K.lower_pos) ⟨_, le_of_lt K.time_pos, le_rfl⟩
  simp_all [extendPath, displacement_initial, displacement_terminal, K.time_pos]

end Parent
end EulerParentPacketFrames
-- Merged_PacketGeometryLowBounds
open EulerPacketInitial Polynomial EulerPacketCorrectionConstants EulerPacketCorrectionScalar EulerPacketCorrectionOutput EulerGevreyCorrectionBound EulerH6Nonlinear EulerBaseTransportL2

namespace EulerPacketGeometryLowBounds

def goodRatio := cutoffBound*(64*exp 6)

theorem goodRatio_pos : 0 < goodRatio := mul_pos cutoffBound_pos $ by positivity

end EulerPacketGeometryLowBounds

namespace EulerPacketMovingFrame.PhysicalGeometryData

variable [CompleteSpace U]
  {D : Data U} {τ} {P : SourceFrame D τ} {A : GeometryParameters P}
  (F : PhysicalGeometryData A) (t : Icc 0 D.T) (G : PhysicalGeometryData A)

/-- The physical source multiplied by the packet cutoff. -/
def cutoffVelocity x := innerCutoff x • velocity F x t

theorem ray x :
    r F x t = D.normal t x := by simp [sourceRay]

theorem strain x :
    M F x t = D.M t x := by simp [sourceMatrix]

theorem time_eq : time F (scaledTime τ P.a P.epsilon t) = t := by
  unfold time physicalTime scaledTime
  grind [A.a_pos, A.epsilon_pos]

theorem scaledTime_upper : scaledTime τ P.a P.epsilon t ≤ Θ F :=
  le_of_le_of_eq (mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 _) (div_pos A.a_pos A.epsilon_pos).le) $ div_mul_eq_mul_div ..
theorem cut_size x {R Q} (hQ : 0 ≤ Q)
    (hRQ : cutoffBound*R ≤ Q)
    (h : ∀ y, size F y (scaledTime τ P.a P.epsilon t)/targetSize F ≤ R) :
    ‖D.normal t x‖*‖cutoffVelocity F t x‖/targetSize F ≤ Q := by
  by_cases hx : innerCutoff x = 0
  simp_all [cutoffVelocity]
  have := target_positive F
  have := cutoffBound_pos
  grw [cutoffVelocity, norm_smul_of_nonneg $ innerCutoff_nonneg x, mul_left_comm, mul_div_assoc, cutoff_le, ← hRQ]
  gcongr
  simpa [size,time_eq,ray] using h ⟨x,le_of_lt $ mem_ball_zero_iff.1 $ innerCutoff_support $ subset_tsupport _ hx⟩

def couplingError := y G^4+σ G^2*y G^2+8*σ G*y G^3+
  30000000*neighborStabilityConstant*error G*Θ G^40

def compressionScale := a G/(20*ε G*target G)

end EulerPacketMovingFrame.PhysicalGeometryData

namespace EulerPacketSourceGeometry.ParentFrame


variable [CompleteSpace U]
  {D D' : Data U} {τ} (P : SourceFrame D τ) (H : HistoryData D') (s b)

def earlyRatio := cutoffBound*(8232*exp 9*horizon P^5*exp (-(1/(4*sigma P))))

def badRatio := cutoffBound*
  (8232*exp 9*horizon P^5+4*horizon P*(D.inverseBound*historyLabelSizeCost H*b)/s)*
    exp (-(1/(4*sigma P)))

theorem badRatio_nonneg (hs : 0 < s) (hQ : 1 ≤ horizon P) (hb : 0 ≤ b) :
    0 ≤ badRatio P H s b := by
  unfold badRatio
  positivity [cutoffBound_pos, D.inverseBound_pos, historyLabelSizeCost_nonneg H]

end EulerPacketSourceGeometry.ParentFrame

-- Merged_PacketForwardInitializedBounds

namespace EulerPacketInitializedCost
def envelopePolynomial  :=
  1+X+radiusPolynomial+EulerPacketCorrectionPrimitive.primitivePolynomial

def envelope W := envelopePolynomial.eval W

theorem envelope_bounds {W} (hW : 1 ≤ W) :
    W ≤ envelope W ∧ EulerPacketRadiusPolynomial.radiusEnvelope W ≤ envelope W ∧
      primitiveEnvelope W ≤ envelope W := by
  rcases le_trans zero_le_one hW with hW
  unfold envelope envelopePolynomial
  simp [radiusPolynomial_eval, primitivePolynomial_eval, EulerPacketRadiusPolynomial.radiusEnvelope]
  and_intros
  all_goals nlinarith [requiredEnvelope_nonneg W hW, meanEnvelope_nonneg W hW, gradeEnvelope_nonneg W hW, terminalEnvelope_nonneg W hW, primitive_components W hW]

def weightSize W := outputEnvelope $ envelope W

variable {D : Data U}

abbrev EnvelopeBounds K W R H C :=
  1 ≤ envelope W ∧ R ≤ envelope W ∧ H ≤ envelope W ∧ C ≤ envelope W ∧
    CorrectionBounds D K (envelope W)

theorem envelope_of_primitive {K W R H C CT}
    (hW : 1 ≤ W) (hR : R ≤ EulerPacketRadiusPolynomial.radiusEnvelope W) (hH : H ≤ W)
    (hCT : CT ≤ W) (hC2 : 2*C ≤ CT)
    (hK : CorrectionBounds D K $ primitiveEnvelope W) :
    EnvelopeBounds K W R H C := by
  have := envelope_bounds hW
  cases hK
  repeat' constructor
  all_goals linarith

theorem actual_parameters [CompleteSpace U] {τ htau htauT B M Rm Tc O} {C : CoefficientData period Tc O}
    {LM : Budget M 6 Rm} {L : Budget D τ htau htauT B (Fin 4) 6} {NB} {BC : CoefficientBudget C} {δ ξ W} H0 (hdelta : 0 < δ)
    (H : RadiusPrimitives LM L NB BC δ ξ W) (hH0 : H0 ≤ W) :
    EnvelopeBounds (L.correctionCoefficients NB) W
      (initializedRadius LM L NB BC δ ξ) H0 BC.multiplierCost := by
  apply envelope_of_primitive H.one (initializedRadius_le_envelope ..) hH0
    H.coefficient_cost BC.twice_multiplierCost_le
  cases H.1
  unfold Budget.correctionCoefficients
  apply correctionBudget_bounds
  all_goals bound

abbrev StageCosts (Kc : CorrectionCoefficientBudget D) R H C CT Z :=
    tailPolynomialConstant R H CT ≤ Z ∧ C ≤ Z ∧
    12*growth Kc R H C*D.T ≤ Z ∧
    8*growth Kc R H C*D.T*drift R H C/
      initialRadius R Kc.M Kc.Rc ≤ Z ∧
    8*growth Kc R H C*D.T/initialRadius R Kc.M Kc.Rc ≤ Z

theorem stage_costs {Kc : CorrectionCoefficientBudget D}
    {R H C CT W} (hW : 1 ≤ W) (hR : 1 ≤ R) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hCT : CT ≤ W) (hT : D.T ≤ 1)
    (h : EnvelopeBounds Kc W R H C) {Z}
    (hZ : costConstant*envelope W^costPower ≤ Z) : StageCosts Kc R H C CT Z := by
  rcases h with ⟨hX,hRX,hHX,hCX,⟨⟩⟩
  have := le_trans hCT (envelope_bounds hW).1
  have := le_trans hT hX
  generalize envelope W = X at *
  rcases le_trans zero_le_one hX with hX0
  have := D.T_pos
  have := productConstant_nonneg 3
  have := sobolevEmbeddingConstant_nonneg 6
  obtain ⟨hG, hgX, _, hI, hbig⟩ : growth Kc R H C ≤ growthEnvelope X ∧ 0 ≤ growthEnvelope X ∧ 0 ≤ tailPolynomialConstant X X X ∧ 0 ≤ inverseRadiusModel X ∧ 1+tailPolynomialConstant X X X+X+growthEnvelope X*X*(12+8*(drift X X X+1)*inverseRadiusModel X) ≤ Z := by
    cases Kc
    have := baseTransportConstant_nonneg
    have := lowerProductConstant_nonneg 3
    unfold growth growthCoefficient growthEnvelope energyConstant EulerNonlinearEnergyConstants.linearCoefficient EulerNonlinearEnergyConstants.quadraticCoefficient lossCoefficient growthBudgetBase growthBudgetSlope metricAmplification sourceConstant transportConstant lossConstant tailPolynomialConstant velocity fixedVelocityGradeCost inverseMetricFirstBound Data.inverseBound at *
    dsimp only
    refine ⟨by gcongr, by positivity, by positivity, by positivity, le_of_eq_of_le ?_ $ le_trans (le_of_abs_le $ eval_bound _ X hX) hZ⟩
    unfold fivePolynomial growthPolynomial drift normal velocityPolynomial gradePolynomial velocity fixedVelocityGradeCost
    simp
    field_simp
    ring
  rcases drift_nonneg X hX0 hX0 with hdX
  cases Kc
  simp [initialRadius, StageCosts]
  and_intros
  trans tailPolynomialConstant X X X
  unfold tailPolynomialConstant
  gcongr
  rotate_left 3
  trans 8*growthEnvelope X*X*drift X X X*inverseRadiusModel X
  unfold drift normal velocity fixedVelocityGradeCost
  gcongr
  rotate_left 2
  trans 8*growthEnvelope X*X*inverseRadiusModel X
  gcongr
  all_goals nlinarith [mul_nonneg hgX hX0, mul_nonneg hdX hI]

end EulerPacketInitializedCost

namespace EulerPacketTerminalDatum
section
variable (D : Data U)
  {A} (Q : Budget D.T_pos A) (E : ApproximationResidual D.T_pos A)

def packetPhysicalVelocity k (t : Icc 0 D.T) (Y : Space → Space) x :=
  k⁻¹ • D.F t (Y x)
    ((exactPacketOfResidual Q E).velocity.pointField t $ cylinderGraph k D.m₀ $ Y x)

theorem packetPhysicalVelocity_eq {k} (hk : k ≠ 0) {v} {F : Field D.T v}
    (hF : A.approximation=(coordinateField D F k).toFieldTower) t Y x :
    packetPhysicalVelocity D Q E k t Y x =
      v (t,(Y x,k*inner ℝ D.m₀ (Y x))) +
      k⁻¹ • D.F t (Y x) (Q.pointField t $ cylinderGraph k D.m₀ $ Y x) := by
  unfold packetPhysicalVelocity exactPacketOfResidual Budget.correctedFieldTower cylinderGraph
  simp_all [FieldTower.add_pointField,Field.toFieldTower_pointField_raw,coordinate,rawInverse,D.inverse_right]
  rfl
def initialGraphField {T v} (F : Field T v)
    (t : Icc 0 T) k m ell hell :=
  SmoothL2Field.scaleField ell hell
    ⟨fun x ↦ v (t,(x,k*inner ℝ m x)),F.raw_graph_contDiff ..,fun _ ↦ F.raw_graph_eq_pointField .. ▸ F.toFieldTower.physicalTensor_memLp ..⟩

/-- The physical initial increment of any packet, built from its certified profiles. -/
def packetInitialField {T hT N} {a : ℕ → Profile} {S}
    (G : ∀ i ≤ N, ProfileRegularity T hT S (a i)) k m ell hell :=
  let t : Icc 0 T := ⟨0,le_rfl,hT⟩
  SmoothL2Field.addField (initialGraphField (highField G t k⁻¹) t k m ell hell)
    $ initialGraphField (meanField G t k⁻¹) t k m ell hell

end

def initializedRemainderDerivativeCost R H0 :=
  8*norm coordinateEquiv.symm.toContinuousLinearMap*sobolevEmbeddingConstant 3*
    R*(fixedVelocityGradeCost R H0 2+2)

variable (M : Data) [CompleteSpace U] (D : Data U)
  (hTime : M.T=D.T) {δ : ℝ} (hdelta : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
def forwardInitializedProfiles :=
  sourceProfiles M (InitialData.zero D) $ initialData D hdelta (α • ξ) hs

def forwardInitializedProfileWitness p :
    ProfileRegularity M.T M.T_nn D.support $ forwardInitializedProfiles M D hdelta ξ hs α p :=
  sourceProfileWitness M hTime (InitialData.zero D) (initialData D hdelta (α • ξ) hs) p

abbrev forwardProfileField N κ :=
  (ProfileRegularity.velocityField M.T_pos
    (fun i (_ : i ≤ N) ↦ forwardInitializedProfileWitness M D hTime hdelta ξ hs α i) κ).changeTime hTime

abbrev forwardPressure N κ :=
  fieldSum (N+1) κ $ assembledPressure N $ forwardInitializedProfiles M D hdelta ξ hs α

def forwardInitializedCoordinatePressureField N k (hk : k ≠ 0) :
    Field D.T $ coordinatePressure D k $ forwardPressure M D hdelta ξ hs α N k⁻¹ :=
  pressureField D k hk $ (sourcePressureWitness M D hTime (InitialData.zero D)
    (initialData D hdelta (α • ξ) hs) k⁻¹ D.m₀ N k⁻¹).changeTime hTime

def forwardInitializedNormalizedField N k :=
  coordinateField D (forwardProfileField M D hTime hdelta ξ hs α N k⁻¹) k

variable (Cagree : SourceCoefficientAgreement M D) (N) (hN : 1 ≤ N)
  (k : ℝ) (hk : 4 ≤ k) {M D}
def forwardInitializedNormalizedResidualField :=
  let R := fieldSum (N+1) k⁻¹ $ assembledVelocity N $ forwardInitializedProfiles M D hdelta ξ hs α
  ((((sourceCoefficientData M (InitialData.zero D) hTime).inverse.multiply
    $ sourceResidualField M D hTime (InitialData.zero D) (initialData D hdelta (α • ξ) hs) Cagree N hN k⁻¹
      $ by positivity).smul k).changeTime hTime).congr
    (raw' := normalizedResidual D k R $ forwardPressure M D hdelta ξ hs α N k⁻¹)
    $ by
      intros
      rw [hTime]
      rfl

def initializedPressureHessianCost {D : Data U} {q R0}
    (NB : NormalBudget D q R0) R H0 Rc C :=
  fastHessianCost NB (4*R) (fixedVelocityGradeCost R H0 1)+
    9*C*physicalFixedCost D Rc C (4*R) 1*sobolevEmbeddingConstant 3*
      (fixedVelocityGradeCost R H0 2+2)

def initializedGlobalShearCost R H0 C :=
  ‖coordinateEquiv.symm.toContinuousLinearMap‖*
      (sobolevEmbeddingConstant 3*fixedVelocityGradeCost R H0 1*(4*R))*C +
    |initializedRemainderDerivativeCost R H0| *C

end EulerPacketTerminalDatum

-- Merged_PacketPhysicalCostPolynomial
namespace EulerPacketPhysicalCost

def coordinateCost := norm coordinateEquiv.symm.toContinuousLinearMap

/-- The same eight costs give both the real estimates and their polynomial bound. -/
abbrev parts {R} [CommSemiring R] [Algebra ℝ R] (X c e l : R) :=
  let o := outputEnvelope X
  let i := inverseRadiusModel X
  let a1 := fixedVelocityGradeCost X X 1
  let a2 := fixedVelocityGradeCost X X 2
  let m S := 3*X*((1+18*X^2*X)*(9*X^2*(X+c*2*S)+2))
  [0, 1+c*(4*X+4*i), l*(velocity X X X+X*(a2+2)), 2*l*o,
    2*l*(6*normalEnvelope X*(a1+a2+1)+o), (1+9*X)*m (4*i)*e*o,
    c*(e*a1*(4*X))*X+8*c*e*X*(a2+2)*X,
    e*a1*X^2*(X+c*(4*X))+9*X*m (4*X)*e*(a2+2)]

abbrev total := @List.sum

abbrev realParts X :=
  parts X coordinateCost (sobolevEmbeddingConstant 3) liftedInputConstant

def extraEnvelope X := total $ realParts X

def extraPolynomial :=
  total $ parts X (C coordinateCost) (C $ sobolevEmbeddingConstant 3)
    (C liftedInputConstant)

theorem extraPolynomial_eval x : extraPolynomial.eval x=extraEnvelope x := by
  norm_num [extraPolynomial, extraEnvelope, outputEnvelope, sourceEnvelope, baseModel, velocity, fixedVelocityGradeCost,
    coeffAt, eval_finsetSum, normalEnvelope]
  ring

theorem extra_components {X} (hX : 0 ≤ X) : (realParts X).Forall (· ≤ extraEnvelope X) := by
  and_intros
  all_goals
    dsimp [extraEnvelope, coordinateCost, fixedVelocityGradeCost, normalEnvelope, coeffAt, velocity]
    apply le_of_sub_nonneg
    abel_nf
    positivity [(output_components X hX).1, liftedInputConstant_one_le, sobolevEmbeddingConstant_nonneg 3]

end EulerPacketPhysicalCost
-- Merged_PacketInitializedOutputCosts
namespace EulerPacketInitializedOutputCost
/-! One fixed polynomial controls both correction admissibility and every
source multiplier in the same-Q shear/Hessian and graph-flow estimates. -/

open EulerPacketPhysicalCost

def polynomial :=
  (C costConstant*X^costPower+extraPolynomial).comp
    EulerPacketInitializedCost.envelopePolynomial

def envelope W := polynomial.eval W
theorem envelope_components {W Z} (hW : 1 ≤ W) (hZ : envelope W ≤ Z) :
    let X := EulerPacketInitializedCost.envelope W
    costConstant*X^costPower ≤ Z ∧ extraEnvelope X ≤ Z := by
  rcases le_trans (le_trans zero_le_one hW) (EulerPacketInitializedCost.envelope_bounds hW).1 with hE
  simp_all [envelope, polynomial, extraPolynomial_eval]
  exact ⟨le_of_add_le_of_nonneg_left hZ (extra_components hE).1, le_of_add_le_of_nonneg_right hZ $ mul_nonneg coefficientCost_pos.le $ pow_nonneg hE _⟩


open EulerPacketInitializedCost
theorem costs_core [CompleteSpace U] {D : Data U} {R0 Tc O} {C : CoefficientData period Tc O}
    {NB : NormalBudget D 6 R0} {BC : CoefficientBudget C}
    {Kc : CorrectionCoefficientBudget D} {W H0 R Rc C0} (hW : 1 ≤ W)
    (hH0 : 0 ≤ H0) (hR0 : 0 ≤ R) (hRc : 0 ≤ Rc) (hC0 : 0 ≤ C0)
    (hp : EnvelopeBounds Kc W R H0 BC.multiplierCost)
    (hLR : Rc ≤ W) (hLC : C0 ≤ W) (hNR : NB.Rc ≤ W) (hNC : NB.C ≤ W) (hNI : NB.Ri ≤ W) :
    let ρ := initialRadius R Kc.M Kc.Rc/4
    let Z := EulerPacketInitializedCost.envelope W
    physicalInputRadius (4*R) (4*R) ρ ≤ extraEnvelope Z ∧
    liftedInputConstant*(velocity R H0 BC.multiplierCost+normal R H0 BC.multiplierCost) ≤ extraEnvelope Z ∧
    2*liftedInputConstant*weightSize W ≤ extraEnvelope Z ∧
    2*liftedInputConstant*(6*NB.blockAmplitude*
      (fixedVelocityGradeCost R H0 1+fixedVelocityGradeCost R H0 2+1)+
      weightSize W) ≤ extraEnvelope Z ∧
    weightedPhysicalGradientCost D Rc C0 ρ (weightSize W) ≤ extraEnvelope Z ∧
    initializedGlobalShearCost R H0 NB.C ≤ extraEnvelope Z ∧
    initializedPressureHessianCost NB R H0 Rc C0 ≤ extraEnvelope Z := by
  rcases hp with ⟨hZ1,hRZ,hHZ,hCZ,⟨⟩⟩
  rcases le_trans zero_le_one hZ1 with hZ
  grw [(envelope_bounds hW).1] at *
  cases Kc
  rcases normal_block_le NB _ hZ hNR hNC hNI with hB
  have := le_trans NB.blockAmplitude_nonneg hB
  have := sobolevEmbeddingConstant_nonneg 3
  have := (output_components _ hZ).1
  cases NB
  refine And.imp ?_ (.imp ?_ $ .imp id $ .imp ?_ $ .imp ?_ $ .imp ?_ ?_) (extra_components hZ).2
  all_goals
    simp (disch := positivity) [initialRadius, liftedInputConstant, physicalInputRadius, liftedInputRadius, coordinateCost, velocity, normal,
    fixedVelocityGradeCost, weightSize, weightedPhysicalGradientCost, physicalFixedCost, physicalRadiusCost, sourceInverseRadius, D.m₀_unit, mul_assoc, initializedGlobalShearCost, initializedRemainderDerivativeCost, initializedPressureHessianCost, fastHessianCost, abs_of_nonneg] at *
    gcongr
  all_goals nlinarith

end EulerPacketInitializedOutputCost
end
end

-- Merged_PhysicalChildParent

theorem EulerPacketPiola.operatorMatrix_det A :
    (operatorMatrix A).det = det A :=
  LinearMap.det_toMatrix (EuclideanSpace.basisFun _ ℝ).toBasis _

namespace EulerParentPacketFrames.Parent



variable (A : Parent) {G : EulerPhysicalGraphFlowBounds.Data A.T}
  {k : ℝ} {m : Vector3} (hgraph : ∀ t z, graphConstraint k m (G.A t z)=0)
  {nextEll : ℝ} (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

theorem ell_ne : ell A ≠ 0 := ne_of_gt A.ell_pos

open SmoothTimeField
open EulerChildParticleTime in
def child : Parent where
  __ := A
  ell := nextEll
  ell_pos := hnext
  ell_le_one := hnext1
  displacement := EulerChildParticleTime.displacement A.displacement
    $ G.physicalDisplacementCoefficient k m A.ell
  velocity := EulerChildParticleTime.velocity A.displacement A.velocity
    (G.physicalDisplacementCoefficient k m A.ell) $ G.physicalVelocityCoefficient k m A.ell
  acceleration := EulerChildParticleTime.acceleration A.displacement A.velocity A.acceleration
    (G.physicalDisplacementCoefficient k m A.ell) (G.physicalVelocityCoefficient k m A.ell)
    $ G.physicalAccelerationCoefficient k m A.ell
  displacement_time t x := ((A.displacement_time.compDisplacement G.physicalDisplacementCoefficient_time).add G.physicalDisplacementCoefficient_time t x).congr_deriv $ add_right_comm ..
  velocity_time t x := ((((A.velocity_time.compDisplacement G.physicalDisplacementCoefficient_time).add $ G.physicalVelocityCoefficient_time _ _ _).add $ ((A.displacement_time.derivative _ _ _ _).compDisplacement G.physicalDisplacementCoefficient_time).bilinear _ $ G.physicalVelocityCoefficient_time _ _ _) t x).congr_deriv $ by
    simp [EulerChildParticleTime.acceleration, ← applyField.eq_1]
    abel
  initial := by simp [EulerPhysicalGraphFlowBounds.Data.physicalDisplacementCoefficient, initial A]
  determinant t x := by
    rw [operatorMatrix_det, (displaced_hasFDerivAt (D := EulerChildParticleTime.displacement _ _) t _).unique
      $ ((displaced_hasFDerivAt t _).comp _ $ displaced_hasFDerivAt t _).congr_of_eventuallyEq
      $ .of_forall fun _ ↦ by simp; abel]
    refine (LinearMap.det_comp _ _).trans ?_
    convert one_mul (1:ℝ)
    simpa [ell_ne A, operatorMatrix_det, det] using determinant A t $ A.ell⁻¹ • _
    rw [← (displaced_hasFDerivAt t _).fderiv]
    convert forward_det_one _ G.time_nonneg _ (physicalCoefficient_trace_zero k m _ _ hgraph G.divergence _ A.ell_ne) t _ using 5
    rfl
    rfl
    simp [G.physicalDisplacementCoefficient_eq, G.displacementField_eq, hgraph, ell_pos A, displacement_eq]
variable (t : Icc 0 A.T) (x)

theorem child_position :
    (child A hgraph hnext hnext1).position t x =
      position A t ((flowData G.time_nonneg $ physicalCoefficient k m A.T G.A A.ell).forward t x) := by
  unfold position child
  simp [G.physicalDisplacementCoefficient_eq, ell_pos A, G.displacementField_eq k m hgraph, displacement_eq]
  abel

theorem child_velocity_formula :
    (child A hgraph hnext hnext1).velocity.field t x =
      let y := (flowData G.time_nonneg $ physicalCoefficient k m A.T G.A A.ell).forward t x
      A.velocity.field t y +
        (ContinuousLinearMap.id ℝ Space + fderiv ℝ (displacement A t) y)
          (physicalCoefficient k m A.T G.A A.ell t y) := by
  unfold child
  have := (physical_flow_cover _ _ _ G.time_nonneg _ hgraph _ A.ell_ne 0 t · |>.2)
  open EulerPhysicalGraphFlowBounds.Data EulerBoundedLipschitzFlow.Data in simp_all [EulerChildParticleTime.velocity, physicalVelocityCoefficient, velocityFamily, superposition, forward, physicalDisplacementCoefficient, smul_sub, ell_ne A,
    derivative, derivativeField_eq, add_assoc]



def correctedPacketVelocity {C} (B : Budget A.T_pos C) k (Y u : Icc 0 A.T → Space → Space) t x :=
  u t x + ell A • (C.κ • frame A t (A.ell⁻¹ • Y t x)
    (B.correctedFieldTower.pointField t $ cylinderGraph k C.direction $ A.ell⁻¹ • Y t x))

def realPosition t x :=
  x+A.displacement.realField A.T_nn t x

@[simp] theorem realPosition_apply :
    realPosition A t x=position A t x := by
  simp [realPosition]
  rfl

def packetPosition (q : ℝ × Space) :=
  A.ell⁻¹ • realPosition A q.1 (ell A • q.2)

@[simp] theorem packetPosition_apply :
    packetPosition A (t,x)=A.ell⁻¹ • position A t (ell A • x) := by
  simp [packetPosition]

theorem packetPosition_hasFDerivAt (ht : ↑t ∈ Ioo 0 A.T) :
    HasFDerivAt A.packetPosition ((frame A t x).comp (snd ..) + (toSpanSingleton ℝ $ A.ell⁻¹ • velocity A t (ell A • x)).comp (fst ..)) (t,x) :=
  (((hasFDerivAt_snd.add $ realField_hasFDerivAt _ _ _ _ A.displacement_time _ ht _).comp (↑t,x) ((fst ℝ ℝ Space).prod $ ell A • snd ℝ ℝ Space).hasFDerivAt).const_smul A.ell⁻¹).congr_fderiv $ by
  unfold jointDerivative derivative
  ext
  all_goals simp [derivativeField_eq, ell_ne A]

theorem packetPosition_spatial :
    HasFDerivAt (fun y ↦ packetPosition A (t,y)) (frame A t x) x := by
  simp
  exact (((position_frame A t x).comp x $ (hasFDerivAt_id x).const_smul A.ell).const_smul A.ell⁻¹).congr_fderiv $ by
    simp [ell_ne A]

theorem packetPosition_contDiff :
    ContDiff ℝ ∞ (fun x ↦ packetPosition A (t,x)) := by
  simp [position]
  have := A.displacement.smooth t
  fun_prop

def frameEquiv :=
  ContinuousLinearEquiv.equivOfInverse (frame A t x) (inverse A t x)
    (inverse_left A t x) $ inverse_right A t x

end EulerParentPacketFrames.Parent
open EulerTransversePacketForward EulerPacketParentNormalBudget
section
open SmoothTimeField Function
/-! Share coefficient budgets and growth profiles across the seed,
forward and joined packet constructions. -/

namespace EulerAllOrderDriftCorrection.ExactLiftedPacket

open EulerLiftedWeakDerivative EulerSobolevJointEvaluation EulerCylinderSmoothOrbit EulerCanonicalGraphPotential

variable {T} {hT : 0 < T} {A : Data T}
  (S : ExactLiftedPacket hT A) (k) (hk : k*A.κ=1) (t) (ht : t ∈ Ioo 0 T) (z)

def _root_.EulerAllOrderCorrectionData.FieldTower.rawField (A : FieldTower T) (hT : 0 ≤ T) (q : ℝ × LiftTangent) :=
  pointField A (projIcc 0 T hT q.1) $ coveringMap q.2

def rawVelocity := S.velocity.rawField hT.le
def rawPressure := S.pressure.rawField hT.le

section
variable (t : Icc 0 T) (x : Vector3)
def graphPressure :=
  A.κ • S.pressure.pointField t (cylinderGraph k A.direction x)

theorem graphPressure_joint_continuous :
    Continuous (graphPressure S k).uncurry := by
  have := S.pressure.pointField_joint_continuous
  unfold graphPressure cylinderGraph
  fun_prop

def graphPotential :=
  radialPotential $ graphPressure S k t
def rawGraphPotential (q : ℝ × Vector3) :=
  graphPotential S k (projIcc 0 T hT.le q.1) q.2

include hk
theorem graphPotential_smooth :
    ContDiff ℝ ∞ (graphPotential S k t) :=
  (gradientSpace_has_graph_potential k hk (gradient S t) (pointField_ae S.pressure t) $ pointField_smooth S.pressure t).elim (And.elim $ radialPotential_smooth _ ((graphPressure_joint_continuous S k).uncurry_left t) ·)

theorem graphPotential_gradient :
    _root_.gradient (graphPotential S k t) x =
      A.κ • S.pressure.pointField t (cylinderGraph k A.direction x) :=
  (gradientSpace_has_graph_potential k hk (gradient S t) (pointField_ae S.pressure t) $ pointField_smooth S.pressure t).elim (And.elim $ radialPotential_gradient _ ((graphPressure_joint_continuous S k).uncurry_left t) ·) x

end
theorem rawVelocity_hasFDerivAt :
    HasFDerivAt S.rawVelocity
      (((toSpanSingleton ℝ $ pointTimeDerivative S ⟨t,Ioo_subset_Icc_self ht⟩ $ coveringMap z).comp
          $ fst ℝ ℝ LiftTangent) +
        (fieldFDeriv (S.velocity.pointField ⟨t,Ioo_subset_Icc_self ht⟩) $ coveringMap z).comp
          (snd ℝ ℝ LiftTangent)) (t,z) :=
  have c (Z : FieldTower T) s := Z.pointField_joint_continuous.uncurry_left s
  have c (K : CoefficientTower T) s := smoothField_continuous _ (K s).smooth
  have c s := smoothField_continuous _ $ fieldFDeriv_smooth _ $ S.velocity.pointField_smooth s
  .congr_fderiv (EulerBoundedEvaluation.hasFDerivAt _ _ (pointEvaluation_norm_le $ coveringMap ·) _ _ t z (((restrictOperator $ by omega).hasFDerivAt.comp_hasDerivAt t $ S.equation 6 le_rfl t ht).congr_of_eventuallyEq $ .of_forall fun r ↦ symm (restrict_realization ..)) _ ((coverField_contDiff $ S.velocity.pointField_smooth _).differentiable nofun z).hasFDerivAt ((representative_continuous _).comp coveringMap_isOpenQuotient.continuous).continuousAt) $ by
    congr! 3
    exact pointEvaluation_eq _ _ _ (by
      unfold pointTimeDerivative pointNonlinearity transportDirection
      fun_prop) $ (Lp.coeFn_sub _ _).trans $ ((Lp.coeFn_neg _).trans (nonlinearity_value_ae ..).neg).sub $ coefficientSobolevOperator_value .. ▸ (EulerSpatialSobolevInverse.SmoothCoefficient.operator_ae ..).trans $ (S.pressure.value_eq 6 _ ▸ S.pressure.pointField_ae _).mono fun y ↦ congrArg _
    simp [coverField_fderiv, projIcc_of_mem, Ioo_subset_Icc_self ht]
    rfl

theorem raw_normalized_equation :
    fderiv ℝ S.rawVelocity (t,z) (1,0) +
      A.linear ⟨t,Ioo_subset_Icc_self ht⟩ (coveringMap z) (rawVelocity S (t,z)) +
      fderiv ℝ S.rawVelocity (t,z) (0,transportDirection A.κ A.direction $ rawVelocity S (t,z)) +
      (∑ i, rawVelocity S (t,z) i •
        (A.quadratic i ⟨t,Ioo_subset_Icc_self ht⟩) (coveringMap z)
          (rawVelocity S (t,z))) +
      A.metric ⟨t,Ioo_subset_Icc_self ht⟩ (coveringMap z)
        (rawPressure S (t,z)) = 0 := by
  rw [(rawVelocity_hasFDerivAt ..).fderiv]
  unfold rawVelocity rawPressure rawField pointTimeDerivative pointNonlinearity
  simp [projIcc_of_mem, Ioo_subset_Icc_self ht]
  abel_nf
  assumption

end EulerAllOrderDriftCorrection.ExactLiftedPacket

namespace EulerParentPacketFrames



structure ParticleInverse (A : Parent) where
  field : Icc 0 A.T → Space → Space
  left_inverse : ∀ t x, field t (A.position t x)=x
  right_inverse : ∀ t x, A.position t (field t x)=x
  continuous : Continuous $ uncurry field

namespace ParticleInverse
open Parent



variable {A} (I : ParticleInverse A) (t : Icc 0 A.T) (x)
instance : CoeFun (ParticleInverse A) fun _ ↦ Icc 0 A.T → Space → Space := ⟨field⟩

theorem field_initial : I A.zeroTime x=x := by
  simpa using left_inverse I A.zeroTime x

def normalized := A.ell⁻¹ • I t (ell A • x)

theorem normalized_right :
    packetPosition A (t,normalized I t x)=x := by
  simp [normalized, ell_ne A, right_inverse]

theorem normalized_scaled :
    normalized I t (A.ell⁻¹ • x)=A.ell⁻¹ • I t x := by
  simp [normalized,ell_ne A]

theorem normalized_continuous : Continuous $ uncurry I.normalized := by
  have := continuous I
  unfold normalized
  fun_prop

def realNormalized (q : ℝ × Space) :=
  normalized I (projIcc 0 A.T A.T_nn q.1) q.2

/-- Invert a particle map given by a flow followed by a family of bijections. -/
def ofFlow {F : EulerBoundedLipschitzFlow.Data Space}
    (X Y : Icc 0 A.T → Space → Space)
    (hX : ∀ t, position A t=X t ∘ F.forward t)
    (hl : ∀ t, LeftInverse (Y t) (X t)) (hr : ∀ t, RightInverse (Y t) (X t))
    (hY : Continuous $ uncurry Y) : ParticleInverse A where
  field t := F.backward t ∘ Y t
  left_inverse t := hX t ▸ (hl t).comp $ F.flow_inverse 0 t
  right_inverse t := hX t ▸ (hr t).comp $ F.flow_inverse t 0
  continuous := F.flow_joint_continuous.comp₃ continuous_subtype_val.fst' continuous_const hY

def child {G : EulerPhysicalGraphFlowBounds.Data A.T}
    {k} {m : Space} (hgraph : ∀ t z, graphConstraint k m (G.A t z)=0) {nextEll} (hnext : 0 < nextEll) hnext1 :
    ParticleInverse (A.child hgraph hnext hnext1) :=
  ofFlow A.position I.field
    (fun _ ↦ funext fun _ ↦ child_position A ..)
    I.left_inverse I.right_inverse I.continuous

theorem normalized_hasFDerivAt :
    HasFDerivAt (normalized I t) (inverse A t (normalized I t x)) x :=
  .of_local_left_inverse (f' := frameEquiv A _ _) (I.normalized_continuous.uncurry_left t).continuousAt (packetPosition_spatial A t _) $ .of_forall $ normalized_right I t

theorem normalized_smooth :
    ContDiff ℝ ∞ (normalized I t) :=
  contDiff_infty.2 (·.rec (contDiff_zero.2 $ I.normalized_continuous.uncurry_left t) fun _ ih ↦ contDiff_succ_iff_hasFDerivAt.2 ⟨_, ((smooth A.inverse t).of_le natCastLeInftyPS).fun_comp ih, normalized_hasFDerivAt I t⟩)

end ParticleInverse

namespace Parent

open EulerSpatialRescaling ParticleInverse


variable (A : Parent) {C}
  (B : Budget A.T_pos C) (residual)
  (k) (I : ParticleInverse A) (u : ℝ × Space → Space) (p : ℝ × Space → ℝ) (t : Icc 0 A.T) (x)

def normalizedVelocity :=
  EulerSpatialRescaling.velocity A.ell⁻¹ u

def normalizedPressure :=
  pressure A.ell⁻¹ p

def packetFrame (q : ℝ × Space)  :=
  A.frame.realField A.T_nn q.1 q.2

@[simp] theorem normalizedPressure_apply q :
    normalizedPressure A p q=A.ell⁻¹^2*p (q.1,ell A • q.2) := by
  unfold normalizedPressure pressure
  simp

def packetCorrectionVelocity  :=
  physicalVelocity C.κ k C.direction A.packetFrame (exactPacketOfResidual B residual).rawVelocity I.realNormalized

def packetCorrectionPressure  :=
  physicalPressure ((exactPacketOfResidual B residual).rawGraphPotential k) I.realNormalized

theorem packetCorrectionVelocity_apply :
    packetCorrectionVelocity A B residual k I (t,x) = C.κ • frame A t (normalized I t x)
      ((exactPacketOfResidual B residual).velocity.pointField t $
        cylinderGraph k C.direction $ normalized I t x) := by
  unfold packetCorrectionVelocity physicalVelocity inverseCoordinates graphVelocity packetFrame ExactLiftedPacket.rawVelocity rawField realNormalized spaceTimeGraph
  aesop

theorem packetCorrectionPressure_apply :
    packetCorrectionPressure A B residual k I (t,x) =
      (exactPacketOfResidual B residual).graphPotential k t (normalized I t x) := by
  unfold packetCorrectionPressure physicalPressure inverseCoordinates ExactLiftedPacket.rawGraphPotential realNormalized
  simp

def exactPacketVelocity :=
  EulerSpatialRescaling.velocity A.ell fun q ↦ normalizedVelocity A u q + packetCorrectionVelocity A B residual k I q

def exactPacketPressure :=
  pressure A.ell fun q ↦ normalizedPressure A p q + packetCorrectionPressure A B residual k I q

theorem exactPacketVelocity_eq_corrected :
    exactPacketVelocity A B residual k I u (t,x) =
      correctedPacketVelocity A B k I.field (fun s y ↦ u (s,y)) t x := by
  unfold exactPacketVelocity normalizedVelocity EulerSpatialRescaling.velocity
  simp [ell_ne, packetCorrectionVelocity_apply, normalized_scaled I, -frame_apply]
  rfl

theorem correctionVelocity_differentiableAt (ht : ↑t ∈ Ioo 0 A.T) x :
    DifferentiableAt ℝ (packetCorrectionVelocity A B residual k I) (t,x) :=
  .comp (f := inverseCoordinates I.realNormalized) _ (((realField_hasFDerivAt _ _ _ _ (frame_time A) t ht _).clm_apply $ (ExactLiftedPacket.rawVelocity_hasFDerivAt _ t ht _).comp (f := spaceTimeGraph k _) _ $ ContinuousLinearMap.hasFDerivAt _).const_smul C.κ).differentiableAt $ HasFDerivAt.differentiableAt $ .of_local_left_inverse (f' := .skewProd (.refl ..) (frameEquiv A _ _) _)
    (by
      have := normalized_continuous I
      unfold inverseCoordinates realNormalized
      fun_prop)
    (hasFDerivAt_fst.prodMk $ packetPosition_hasFDerivAt A t _ ht)
    $ .of_forall fun q ↦ Prod.ext rfl $ (packetPosition_apply A ..).symm.trans $ normalized_right I _ q.2

end Parent

open EulerLpTranslation.SmoothL2Field
structure LabelData (G : Parent) where
  K : ℝ
  K_one : 1 ≤ K
  (displacement velocity acceleration : Icc 0 G.T → SmoothL2Field Space)
  displacement_match : ∀ t x, displacement t x=G.displacement t x
  velocity_match : ∀ t x, velocity t x=G.velocity t x
  acceleration_match : ∀ t x, acceleration t x=G.acceleration t x
  displacement_bound : ∀ t, HasLabelBound K $ displacement t
  velocity_bound : ∀ t, HasLabelBound K $ velocity t
  acceleration_bound : ∀ t, HasLabelBound K $ acceleration t

section
open EulerChildParticleFieldBounds

variable (G) (L : LabelData G) (H : LowBounds G) {S} (hS) (hST : S ≤ G.T)

def Parent.restrictTime :=
  { G with
    T := S
    T_pos := hS
    displacement := G.displacement.compTime $ initialInclusion hST
    velocity := G.velocity.compTime $ initialInclusion hST
    acceleration := G.acceleration.compTime $ initialInclusion hST
    displacement_time := G.displacement_time.restrictInitial _ hST
    velocity_time := G.velocity_time.restrictInitial _ hST
    determinant _ := determinant G _
  }

variable {G}

def LabelData.restrictTime : LabelData (G.restrictTime hS hST) :=
  { L with
    displacement t := displacement L $ initialInclusion hST t
    velocity t := velocity L $ initialInclusion hST t
    acceleration t := acceleration L $ initialInclusion hST t
    displacement_match _ := displacement_match L _
    velocity_match _ := velocity_match L _
    acceleration_match _ := acceleration_match L _
    displacement_bound _ := displacement_bound L _
    velocity_bound _ := velocity_bound L _
    acceleration_bound _ := acceleration_bound L _
  }

def LowBounds.restrictTime : LowBounds (G.restrictTime hS hST) :=
  { H with
    curvature_upper _ := curvature_upper H _
    small := H.small.trans' $ by
      cases H
      bound [boundaryLocalizationC2_nonneg]
  }

namespace LabelData

def child {B : EulerPhysicalGraphFlowBounds.Data G.T}
    {k} {m : Space} (hgraph : ∀ t z, graphConstraint k m (B.A t z)=0) {nextEll} (hnext : 0 < nextEll) hnext1
    {E : Icc 0 G.T → Data}
    (hmatch : EulerPhysicalChildFields.FieldsMatch B k m G.ell G.ell_pos
      L.displacement L.velocity L.acceleration E) {K} (hK : 1 ≤ K)
    (hb : ∀ t, EulerPhysicalChildFields.CombinedLabelBound (E t) 6 K) :
    LabelData (G.child hgraph hnext hnext1) := by
  refine' {
    K_one := hK
    displacement t := (E t).childDisplacement
    velocity t := (E t).childVelocity
    acceleration t := (E t).childAcceleration
    .. }
  all_goals
    rintro (s : Icc 0 G.T) x
    first
    | have h (F : SmoothL2Field Space) := block_nonneg direction 6 (EulerMeanSolenoidal.translation · F.toLp) x 0
      linarith [hb s x, h (E s).childDisplacement, h (E s).childVelocity, h (E s).childAcceleration]
    | show _ = (_ : SmoothTimeField ..) s x
      simp [Parent.child, EulerChildParticleTime.velocity, EulerChildParticleTime.acceleration, SmoothTimeField.derivative, derivativeField_eq, funext (G.displacement.derivativeField_eq s), Data.h1, Data.h2, Data.h3, hmatch s, funext (L.displacement_match s), funext (L.velocity_match s), L.acceleration_match s, ← B.physicalDisplacementCoefficient_eq .., ← B.physicalVelocityCoefficient_eq .., ← B.physicalAccelerationCoefficient_eq ..]

def scaledRadius := G.ell*coefficientRadius L.K

theorem scaledRadius_nonneg : 0 ≤ scaledRadius L :=
  mul_nonneg G.ell_pos.le $ coefficientRadius_nonneg _

theorem grad_scaled {z} (hz : HasLabelBound L.K z) :
    HasDerivativeMajorant (fderiv ℝ z.field $ G.ell • ·) L.scaledRadius (gradientAmplitude L.K) 0 := by
  intro n x
  have := G.ell_pos
  have := le_trans zero_le_one L.K_one
  rw [iteratedFDeriv_comp_const_smul _ $ z.smooth.fderiv_right $ by simp, norm_smul_of_nonneg $ by positivity]
  grw [field_gradient_gevrey _ z.translation_contDiff _ z.smooth z.toLp_ae _ this hz n, le_max_right 1024 (4*K L)]
  unfold majorant scaledRadius gradientAmplitude coefficientRadius
  ring_nf
  all_goals bound [embeddingCost_nonneg]

theorem frame_scaled_bound : JetBound G.frame.field L.scaledRadius (frameAmplitude L.K) := fun n t ↦
  funext (G.frame_apply t) ▸ funext (displacement_match L t) ▸ add_bound contDiff_const (by
    have := smooth (displacement L t)
    fun_prop) (const_bound L.scaledRadius_nonneg norm_id_le) (grad_scaled L $ displacement_bound L t) n

theorem first_scaled_bound : JetBound G.first.field L.scaledRadius (gradientAmplitude L.K) := fun n t ↦
  funext (G.first_apply t) ▸ funext (velocity_match L t) ▸ grad_scaled L (velocity_bound L t) n

theorem second_scaled_bound : JetBound G.second.field L.scaledRadius (gradientAmplitude L.K) := fun n t ↦
  funext (G.second_apply t) ▸ funext (acceleration_match L t) ▸ grad_scaled L (acceleration_bound L t) n

def grad :=
  have h {F : C(Icc 0 G.T, _)} {C} (b : JetBound F L.scaledRadius C) : JetBound F (coefficientRadius L.K) C := fun n t x ↦
    (b n t x).trans $ mul_le_mul_of_nonneg_left (majorant_radius_mono _ _ L.scaledRadius_nonneg (mul_le_of_le_one_left (coefficientRadius_nonneg _) G.ell_le_one) 0 n) $ (norm_nonneg _).trans $ zb b t x
  PProd.mk (fun n t ↦ h L.frame_scaled_bound n t) $ PProd.mk (h L.first_scaled_bound) $ h L.second_scaled_bound

theorem curvature_scaled_bound :
    JetBound G.curvature.field L.scaledRadius (27*frameAmplitude L.K^2*gradientAmplitude L.K) :=
  coefficientCurvature_bound G.frame_det G.second_equation L.scaledRadius_nonneg
    (frameAmplitude_nonneg _) (gradientAmplitude_nonneg _) L.frame_scaled_bound L.second_scaled_bound

theorem strain_bound : JetBound G.strain.field L.scaledRadius (27*frameAmplitude L.K^2*gradientAmplitude L.K) :=
  coefficientStrain_bound G.frame_det G.strain_equation L.scaledRadius_nonneg (frameAmplitude_nonneg _) (gradientAmplitude_nonneg _) L.frame_scaled_bound L.first_scaled_bound

theorem _root_.EulerMeanCoefficients.SmoothCoefficientPath.derivative_norm_le_of_bound {J V : Type} [TopologicalSpace J] [CompactSpace J]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {A : SmoothCoefficientPath J V} {C} (hC : 0 ≤ C)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ 1 (A t) x‖ ≤ C) :
    norm A.derivative.field ≤ C := by
  simp_all [ContinuousMap.norm_le, BoundedContinuousFunction.norm_le, ← derivativeField_eq]
  assumption

def strainDifferenceCost := 27*frameAmplitude L.K^2*gradientAmplitude L.K*coefficientRadius L.K

theorem scaled_first_majorant  {A} :
    A*majorant L.scaledRadius 0 1=A*coefficientRadius L.K*G.ell := by
  unfold majorant scaledRadius
  ring


end LabelData
end
namespace LabelData

variable {A} (L : LabelData A) (I : ParticleInverse A)
  (m : Space) (k)
open EulerDeformationVolume EulerLiftedPressure Finset EulerLpConvergence Nat Lp OrderedFinpartition ParticleInverse in
def packetTensorPath W n :
    {f : C(Icc 0 A.T,Lp (CMLM n Space Space) 2) // ∀ t,
      f t =ᵐ[volume] iteratedFDeriv ℝ n (physicalPointField W k m t ∘ normalized I t)} := by
  let Y := (ContinuousMap.mk _ I.normalized_continuous).curry
  have hmp t :=
    measurePreserving_of_det_one volume _ (normalized_hasFDerivAt I t)
      (bijective_iff_has_inverse.2 ⟨(A.packetPosition ⟨t, ·⟩), normalized_right I t, fun x ↦ by simp [normalized, A.ell_ne, left_inverse I]⟩)
      $ by simp [← operatorMatrix_det, operatorMatrix_adjugate, Matrix.det_adjugate, A.determinant]
  let B (i : ℕ) := 9*frameAmplitude L.K^2*sourceInverseRadius (frameAmplitude L.K) L.scaledRadius^(i-1)*
      ↑(i-1)!^2
  let pulled i t := compMeasurePreserving (Y t) (hmp t) $ physicalTensorPath W k m i t
  let jet (c : OrderedFinpartition n) t x i :=
    iteratedFDeriv ℝ (c.partSize i) (normalized I t) x
  let mulJet c t x :=
    (compAlongOrderedFinpartitionL ℝ Space Space Space c).flipMultilinear $ jet c t x
  have hj n : Continuous $ uncurry fun t ↦ iteratedFDeriv ℝ n $ normalized I t := by
    refine n.caseStrongRecOn ((continuousMultilinearCurryFin0 ..).symm.continuous.comp I.normalized_continuous) fun n ih ↦ ((continuousMultilinearCurryRightEquiv' ..).symm.continuous.comp $ continuous_finsetSum univ fun c _ ↦ (compAlongOrderedFinpartitionL ℝ _ _ _ c).continuous_uncurry_of_multilinear.comp $ ((A.inverse.jet _).continuous.fst'.eval I.normalized_continuous).prodMk $ continuous_pi (ih _ $ c.partSize_le ·)).congr fun p ↦ ?_
    simp only [uncurry, iteratedFDeriv_succ_eq_comp_right, comp_apply, A.inverse.jet_eq, (normalized_hasFDerivAt I _ _).fderiv]
    erw [iteratedFDeriv_comp (A.inverse.smooth _).contDiffAt (normalized_smooth I _).contDiffAt natCastLeInftyPS]
    rfl
  have hcont c : Continuous $ uncurry $ mulJet c := by
    fun_prop
  have hbound c t x : ‖mulJet c t x‖ ≤ ∏ i, B (c.partSize i) := by
    have hj i : ‖jet c t x i‖ ≤ B (c.partSize i) := by
      have := scaledRadius_nonneg L
      have hA j y : ‖iteratedFDeriv ℝ j (A.inverse t) y‖ ≤ 9*frameAmplitude L.K^2*L.scaledRadius^j*j !^2 := by
        simpa [majorant, mul_assoc] using coefficientInverse_bound A.frame_det A.inverse_left this (frameAmplitude_nonneg _) L.frame_scaled_bound j t y
      unfold jet
      rw [← succ_pred_eq_of_pos $ c.partSize_pos i]
      refine (c.partSize i).pred.strong_induction_on ?_
      intro n ih
      cases n
      simpa [B, (normalized_hasFDerivAt I t x).fderiv] using hA 0 _
      erw [← norm_iteratedFDeriv_fderiv, funext (normalized_hasFDerivAt I t · |>.fderiv), iteratedFDeriv_comp (A.inverse.smooth t).contDiffAt (normalized_smooth I t).contDiffAt natCastLeInftyPS]
      refine le_trans (norm_taylorComp_le_sum (b := fun j ↦ 9*frameAmplitude L.K^2/sourceInverseRadius (frameAmplitude L.K) L.scaledRadius*sourceInverseRadius (frameAmplitude L.K) L.scaledRadius^j*(j !^2*(j^2 : ℝ)⁻¹)) (hA · _) fun j h0 hjn ↦ by
          cases j
          omega
          refine le_of_le_of_eq (ih _ hjn) ?_
          simp [B, factorial_succ, sourceInverseRadius]
          field_simp
          ring) ?_
      simp only [B, sourceInverseRadius]
      grw [scaled_partition_bound ?_ ?_ ?_ ?_ (fun j ↦ (j^2 : ℝ)⁻¹) 1 ?_ ?_ ?_]
      any_goals positivity
      iterate 3 simp
      intro m hm
      simp [← sum_Ico_succ_top (mem_Icc.mp hm).1]
      refine le_trans (mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le ..) $ by positivity) ?_
      field_simp
      push_cast
      linarith
    exact opNorm_le_bound _ (prod_nonneg fun i _ ↦ le_trans (norm_nonneg _) $ hj i) fun v ↦ le_trans (c.norm_compAlongOrderedFinpartition_le v _) $ by
      rw [mul_comm]
      gcongr
      apply hj
  have hm c t : AEStronglyMeasurable _ volume := ((hcont c).uncurry_left t).stronglyMeasurable (h := secondCountableTopologyEither_of_left ..) |>.aestronglyMeasurable
  let F c := ContinuousMap.mk (fun t ↦ coefficientOperator (hm c t) (hbound c t) $ pulled c.length t) $
      by
        clear_value mulJet
        exact (continuous_prod_of_continuous_lipschitzWith' (uncurry fun t ↦ coefficientOperator _ $ hbound c t) _
          (fun t ↦ AddMonoidHomClass.lipschitz_of_bound _ _ $ coefficientApply_norm_le (hm c t) $ hbound c t)
          fun v ↦ continuous_iff_continuousAt.2 fun _ ↦ tendsto_of_dominated _ _ _
            (fun _ ↦ coefficientOperator_ae ..) (coefficientOperator_ae ..)
            (let h := (Lp.memLp v).norm.const_mul _
             h.add h) (.of_forall fun t ↦ .of_forall fun x ↦
              norm_sub_le_of_le (le_of_opNorm_le _ (hbound ..) _) $ le_of_opNorm_le _ (hbound ..) _)
            $ .of_forall fun x ↦ (((hcont c).uncurry_right x).clm_apply continuous_const).continuousAt).comp₂ continuous_id $ (physicalTensorPath W ..).continuous.compMeasurePreservingLp Y.continuous hmp $ by norm_num
  use ∑ c, F c
  intro t
  filter_upwards [ae_all_iff.mpr fun c ↦ (coefficientOperator_ae (hm c t) (hbound c t) $ pulled _ t).trans $ ((coeFn_compMeasurePreserving _ $ hmp t).trans $ (hmp t).quasiMeasurePreserving.ae_eq_comp $ physicalTensorValue_ae W ..).mono fun _ ↦ congrArg _, coeFn_finsetSum _ (F · t)] with x hx hs
  rw [ContinuousMap.sum_apply, hs, Finset.sum_apply, iteratedFDeriv_comp (physicalPointField_smooth W ..).contDiffAt
    (normalized_smooth I t).contDiffAt natCastLeInftyPS]
  exact Fintype.sum_congr _ _ hx

variable (κ Z C) (t : Icc 0 A.T)

def packetField : SmoothL2Field Space :=
  let W := (multiply Z C).smul κ
  scaleField A.ell A.ell_pos
    ⟨physicalPointField W k m t ∘ I.normalized t,
      (physicalPointField_smooth ..).comp $ I.normalized_smooth t,
      fun _ ↦ (Lp.memLp _).ae_eq $ (packetTensorPath L I m ..).2 t⟩


theorem packetField_apply x :
    packetField L I m k κ Z C t x =
      let q := cylinderGraph k m $ A.ell⁻¹ • I t x
      A.ell • (κ • C t q (pointField Z t q)) := by
  change _ • pointField .. = _
  rw [I.normalized_scaled, pointField_unique _ t (((smoothField_continuous _ (C t).smooth).clm_apply $ representative_continuous _).const_smul κ) $ (Lp.coeFn_smul _ _).trans $ .const_smul (coefficientSobolevOperator_value .. ▸ (EulerSpatialSobolevInverse.SmoothCoefficient.operator_ae ..).trans $ (Z.value_eq 0 _ ▸ Z.pointField_ae _).mono fun _ ↦ congrArg _) κ]
  rfl











end LabelData
end EulerParentPacketFrames
end
-- Merged_PacketForwardExactFields


/-! The angular derivative of the actual recursive high pressure retains
the unit grade budget. This is derived from the same source solve used by
the velocity recursion. -/


namespace EulerPacketTerminalDatum
open EulerMeanPacketProvider EulerTransversePacketForward.Budget



section
variable [CompleteSpace U] {D : Data U} {M Rm Tc O} {C : CoefficientData period Tc O} (LM : Budget M 6 Rm) (L : Budget D (Fin 4) 6) (NB : NormalBudget D 6 L.R) (BC : CoefficientBudget C) (δ ξ)
abbrev forwardInitializedRadius := EulerPacketForwardRadius.canonicalRadius L LM NB BC δ ξ

def forwardInitializedLinearBudget :=
  enlargeRadius L (forwardInitializedRadius LM L NB BC δ ξ)
    (commonRadius_bounds ..).2.1

def forwardInitializedNormalBudget :=
  NB.enlargeRadius (forwardInitializedRadius LM L NB BC δ ξ)
    (commonRadius_bounds ..).2.1

def forwardInitializedMeanBudget :=
  LM.enlargeRadius (forwardInitializedRadius LM L NB BC δ ξ)
    (commonRadius_bounds ..).1
theorem forwardInitializedRadius_guards :
    let J := forwardInitializedLinearBudget LM L NB BC δ ξ
    let N := forwardInitializedNormalBudget LM L NB BC δ ξ
    let R := forwardInitializedRadius LM L NB BC δ ξ
    GradeGuards J
      N 1 ∧
    (forwardInitializedMeanBudget LM L NB BC δ ξ).GradeGuards ∧
    GradeGuards J
      N (wordCost (Fin 4) 6 δ*norm ξ) ∧
    wordRadius (Fin 4) δ ≤ R ∧
    BC.termCost ≤ R ∧
    sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R := by
  have := commonRadius_bounds LM L NB BC (terminalWordCost δ ξ) $ wordRadius LiftAxis δ
  casesm* _ ∧ _
  repeat' constructor
  all_goals solve_by_elim [wordCost_nonneg, mul_nonneg, norm_nonneg, zero_le_one, le_of_max_le_left, le_of_max_le_right]
end

def forwardInitializedApproximationResidual {M : Data} [CompleteSpace U] {D : Data U} hTime {δ} (hd' : 0 < δ)
    ξ hs α Cagree
    N hN k hk :
    ApproximationResidual D.T_pos
      (coordinateData D k (by rw [abs_of_pos] <;> bound) (forwardProfileField M D hTime hd' ξ hs α N k⁻¹) _
        (forwardInitializedNormalizedResidualField hTime hd' ξ hs α Cagree N hN k hk)) :=
  let Pa := forwardInitializedCoordinatePressureField M D hTime hd' ξ hs α N k $ by linarith
  ⟨Pa.toFieldTower, pressureField_mem D k (by linarith) _,
    approximation_hasDerivAt k (by linarith) (Field.changeTime_derivative hTime
        ProfileRegularity.velocityField_time)⟩

end EulerPacketTerminalDatum
-- Merged_PacketStageState
namespace EulerPacketSupport


def support  := tsupport innerCutoff

theorem compact : IsCompact support := innerCutoff_compactSupport

theorem subset_halfBall : support ⊆ ball 0 (1/2) := innerCutoff_support

theorem symmetric x : -x ∈ support ↔ x ∈ support :=
  Set.ext_iff.1 ((tsupport_comp_eq_preimage _ $ .neg Space).symm.trans $ congrArg tsupport $ funext innerCutoff_even) x

end EulerPacketSupport

namespace EulerParentPacketFrames



structure Evolution A where
  inverse : ParticleInverse A
  velocity : ℝ × Space → Space
  pressure : ℝ × Space → ℝ
  force : Icc 0 A.T → Space → Space
  force_continuous : Continuous $ Function.uncurry force
  velocity_match : ∀ t x, A.velocity t x=velocity (t,A.position t x)
  velocity_differentiable : ∀ t ∈ Ioo 0 A.T, ∀ x, DifferentiableAt ℝ velocity (t,x)
  pressure_differentiable : ∀ (t : Icc 0 A.T) x,
    DifferentiableAt ℝ (fun y ↦ pressure (t,y)) x
  pressure_gradient : ∀ (t : Icc 0 A.T) x,
    gradient (fun y ↦ pressure (t,y)) x=force t x
  momentum_zero : ∀ t ∈ Ioo 0 A.T, ∀ x, momentumResidual velocity pressure (t,x)=0

namespace Evolution

variable {A} (E : Evolution A) (t : Icc 0 A.T) (x)
open Parent ParticleInverse

theorem acceleration_match :
    acceleration A t x= -force E t (position A t x) :=
  EqOn.closure (fun s hs ↦ ((uniqueDiffOn_Icc A.T_pos _ s.2).eq_deriv _ (velocity_time A s x) $ ((velocity_differentiable E s hs _).hasFDerivAt.comp_hasDerivWithinAt _ $ (hasDerivWithinAt_id _ _).prodMk $ (displacement_time A s x).const_add x).congr_of_mem (by simp [↓SetCoe.forall', position, velocity_match E]) s.2).trans $ by
    simpa [velocity_match E, position, pressure_gradient] using eq_neg_of_add_eq_zero_left $ momentum_zero E s hs _) (by fun_prop)
      (by have := force_continuous E
          fun_prop) $ closure_subtype.2 $ closure_mono (Subtype.coe_image_of_subset Ioo_subset_Icc_self).ge $ ge_of_eq (closure_Ioo A.T_pos.ne) t.2
/-- The particle inverse is smooth in space. -/
theorem inverse_smooth : ContDiff ℝ ∞ (inverse E t) := by
  simpa [normalized, ell_ne] using ((normalized_smooth E.inverse t).comp $ contDiff_const_smul A.ell⁻¹).const_smul A.ell

theorem velocity_smooth :
    ContDiff ℝ ∞ fun x ↦ velocity E (t,x) := by
  simpa [velocity_match E, right_inverse] using (A.velocity.smooth t).fun_comp $ inverse_smooth E t

theorem force_smooth : ContDiff ℝ ∞ (force E t) := by
  simpa [acceleration_match E, right_inverse] using (A.acceleration.smooth t).neg.fun_comp $ inverse_smooth E t


theorem strain_eq :
    strain A t x =
      fderiv ℝ (fun y ↦ velocity E (t,y)) (position A t $ ell A • x) := by
  erw [strain_apply, first_apply, funext $ velocity_match E t, (((velocity_smooth E t).hasStrictFDerivAt nofun).hasFDerivAt.comp _
    $ position_frame A t x).fderiv]
  ext
  simp only [comp_apply,inverse_right]

theorem curvature_eq :
    curvature A t x=fderiv ℝ (force E t) (position A t $ ell A • x) := by
  erw [curvature_apply, second_apply, funext $ acceleration_match E t, (((force_smooth E t).hasStrictFDerivAt nofun).hasFDerivAt.comp _
    $ position_frame A t x).neg.fderiv]
  ext
  simp [inverse_right, -frame_apply, -inverse_apply]

def restrictTime {S} hS (hST : S ≤ T A) :
    Evolution (A.restrictTime hS hST) := { E with
  inverse := ⟨(inverse E $ initialInclusion hST ·), fun _ ↦ left_inverse E.inverse _, fun _ ↦ right_inverse E.inverse _, by
    have := E.inverse.continuous
    fun_prop⟩
  force t := force E $ initialInclusion hST t
  force_continuous := by
    have := force_continuous E
    fun_prop
  velocity_match _ := velocity_match E _
  velocity_differentiable t ht := velocity_differentiable E t $ Ioo_subset_Ioo_right hST ht
  pressure_differentiable t := pressure_differentiable E $ initialInclusion hST t
  pressure_gradient t := pressure_gradient E $ initialInclusion hST t
  momentum_zero t ht := momentum_zero E t $ Ioo_subset_Ioo_right hST ht }

end Evolution

structure SobolevData {A} (E : Evolution A) where
  (velocity force : Icc 0 A.T → SmoothL2Field Space)
  velocity_match : ∀ (t : Icc 0 A.T) x, E.velocity (t,x)=velocity t x
  force_match : ∀ t x, E.force t x=force t x
  velocity_continuous : ∀ n, Continuous fun t ↦ (velocity t).jetLp n
  force_continuous : ∀ n, Continuous fun t ↦ (force t).jetLp n

namespace SobolevData

variable {A : Parent} {E} (S : SobolevData E)

def restrictTime {T} hT (hTA : T ≤ A.T) :
    SobolevData (E.restrictTime hT hTA) where
  velocity t := velocity S $ initialInclusion hTA t
  force t := force S $ initialInclusion hTA t
  velocity_match t := velocity_match S $ initialInclusion hTA t
  force_match _ := force_match S _
  velocity_continuous n := (velocity_continuous S n).comp $ map_continuous _
  force_continuous n := (force_continuous S n).comp $ map_continuous _

end SobolevData

open EulerPacketSupport

def OddData (A : Parent) := ∀ t, Function.Odd $ A.displacement t

structure SmoothState A where
  evolution : Evolution A
  regularity : SobolevData evolution
  labels : LabelData A
  odd : OddData A

/-- The source chart used by the seed and both induction branches. -/
structure PacketStageInput where
  parent : Parent
  state : SmoothState parent
  low : LowBounds parent
  total_le_one : parent.T ≤ 1
  normal : Space
  normal_unit : norm normal=1

namespace PacketStageInput

variable (I : PacketStageInput)

abbrev label := I.state.labels
abbrev inverse := I.state.evolution.inverse

abbrev Coordinate := referencePlane I.normal
abbrev coordinates : LIsomEquiv I.Coordinate I.Coordinate := .refl ℝ _

abbrev data : Data I.Coordinate :=
  I.parent.transverseData I.normal_unit I.coordinates compact
abbrev meanData := I.parent.meanData I.low
abbrev agreement : SourceCoefficientAgreement I.meanData I.data := by
  constructor
  all_goals
    intros
    erw [Data.clamp_coe]
    rfl

abbrev history {τ} (htau : 0 < τ) (htT : τ < I.parent.T) : InitialHistory I.data htau htT :=
  (I.parent.historyData I.normal_unit I.coordinates compact I.low).initial htau htT.le

open EulerParentInitializedRadius

abbrev normalRadius :=
  radius (coefficientRadius I.label.K)
    (frameAmplitude I.label.K) $ gradientAmplitude I.label.K

abbrev meanRadius :=
  radius 6 I.parent.T I.parent.T⁻¹ (coefficientRadius I.label.K)
    (frameAmplitude I.label.K) (gradientAmplitude I.label.K) (gradientAmplitude I.label.K) I.low.L

/-- The mean and normal channels share the transverse radius in either time regime. -/
abbrev sharedRadius r := max r $ max I.normalRadius I.meanRadius

def sharedNormal r : NormalBudget I.data 6 (sharedRadius I r) :=
  let L := label I
  let K := L.K
  let R := coefficientRadius K
  let C := frameAmplitude K
  let C1 := gradientAmplitude K
  have hR := coefficientRadius_nonneg K
  have hC := frameAmplitude_nonneg K
  have hC1 := gradientAmplitude_nonneg K
  have := L.grad
  .enlargeRadius ⟨R, amplitude C C1, inverseRadius R C C1, hR, by unfold amplitude; positivity,
    by unfold EulerTimeLpGramGevrey.gramCost inverseRadius; grw [I.data.normalLower_inv_le_of_frame hC $ zb L.frame_scaled_bound]; linarith,
    fun n t x ↦ le_trans (coefficientInverse_bound I.parent.frame_det I.data.inverse_left hR hC this.1 ..) $ by unfold amplitude majorant; bound,
    fun n t x ↦ le_trans (coefficientStrain_bound I.parent.frame_det I.data.strain_equation hR hC hC1 this.1 this.2.1 ..) $ by unfold amplitude majorant; bound,
    le_of_eq $ coefficientRadius_eq _⟩ _ $ le_max_of_le_right le_sup_left

def sharedMean r : EulerMeanPacketProvider.Budget I.meanData 6 (sharedRadius I r) :=
  (EulerPacketParentLabelBudgets.meanBudget I.meanData 6 I.parent.T⁻¹ _ I.total_le_one le_rfl I.label.grad
    I.parent.frame_det).enlargeRadius _ $ le_max_of_le_right le_sup_right

open CoefficientBudget in
theorem commonPrimitives {r T O} {C : CoefficientData period T O}
    (B : CoefficientBudget C) {δ ξ X ri}
    (hKX : I.label.K ≤ X) (hTiX : I.parent.T⁻¹ ≤ X) (hLX : I.low.L ≤ X) (hr : r ≤ sourceEnvelope X)
    (hri : ri ≤ leafEnvelope I.label.K) (hd : δ⁻¹ ≤ X) (hxi : norm ξ ≤ X)
    (hRc : Rc B = coefficientRadius I.label.K)
    (hBa : amplitude B = amplitude (frameAmplitude I.label.K) (gradientAmplitude I.label.K)) :
    CommonPrimitives (sharedMean I r) (sharedNormal I r) B δ ξ
      (coefficientRadius I.label.K) (frameAmplitude I.label.K) (gradientAmplitude I.label.K)
      ri (sourceEnvelope X) := by
  rcases I.label.K_one with h1
  have := inputEnvelope_bounds h1 hKX
  have := leaf_bounds _ $ le_trans zero_le_one h1
  have := I.parent.T_pos
  casesm* _ ∧ _
  have hr : sharedRadius I r ≤ sourceEnvelope X := by
    apply max_le hr $ max_le (le_trans ?_ $ le_sourceRadiusEnvelope _ _) $ mean_radius_le ..
    all_goals first | linarith | apply_rules [coefficientRadius_nonneg, frameAmplitude_nonneg, gradientAmplitude_nonneg, I.low.L_nonneg, total_le_one I] | positivity
  have : _ ≤ sourceEnvelope X := le_sourceRadiusEnvelope _ $ by linarith
  cases B
  subst_vars
  constructor
  any_goals solve_by_elim [le_trans, total_le_one I]
  have := leafEnvelope_mono (by linarith) hKX
  have := primitive_components (leafEnvelope X) $ by linarith
  trans termEnvelope $ leafEnvelope X
  unfold termCost slowCost termEnvelope multiplierCost multiplierEnvelope sobolevCoefficientAmplitude sobolevCoefficientRadius coeffAt
  simp
  gcongr
  all_goals linarith [productBlockConstant_nonneg]

def parameterSize Ti Cp δ (ξ : I.Coordinate) child :=
  EulerParentInitializedRadius.parameterSize I.label.K Ti I.parent.T⁻¹ Cp I.low.L δ ‖ξ‖+child

theorem size_bounds {Ti Cp δ child} ξ
    (hTi : 0 ≤ Ti) (hCp : 0 ≤ Cp) (hd : 0 < δ) (hh : 0 ≤ child) :
    let X := parameterSize I Ti Cp δ ξ child
    1 ≤ X ∧ I.label.K ≤ X ∧ Ti ≤ X ∧ I.parent.T⁻¹ ≤ X ∧ Cp ≤ X ∧ I.low.L ≤ X ∧
      δ⁻¹ ≤ X ∧ norm ξ ≤ X ∧ child ≤ X := by
  unfold parameterSize EulerParentInitializedRadius.parameterSize
  and_intros
  all_goals linarith [inv_pos_of_pos hd, I.label.K_one, inv_pos_of_pos I.parent.T_pos, I.low.L_nonneg, norm_nonneg ξ]

end PacketStageInput
end EulerParentPacketFrames

/-! Source costs for the packet induction. -/
open EulerPacketActivationHistory EulerParentInitializedRadius

-- Merged_PacketGeometryProfileEnvelope

/-! The chosen geometric growth profile carries a polynomial amplitude
bound. This controls the actual grade scale, including its history part. -/


theorem EulerPacketSourceGeometry.ParentFrame.rayScale_inv_le_frameBound {D : Data U} {τ} (P : SourceFrame D τ) htau htT : (rayScale P htau htT)⁻¹ ≤ D.frameBound :=
  le_of_eq_of_le (inv_inv _) $ le_trans (unit_le_opNorm _ _ $ le_trans (cross_norm_le _ _) $ by simp [unit_norm, ray_nonzero P, velocity_nonzero P, lmem htT]) $ by
    rw [norm_map]
    exact D.frame_norm _ 0

-- Merged_PacketSourceScaleBounds
def EulerPacketSourceScaleBounds.monomialCost J d B (a : ℝ) b c C p q (x : ℕ → ℝ) n :=
  C * ↑(J+n)^p * x n^q *
    exp (-b * (x n / ↑(J+n)^a) +
      c * (x n / ↑(J-d+n)^B))

open EulerPacketSourceScaleBounds

-- Merged_PacketSourceUniformEnvelope

/-! The chosen geometric profile contributes only another fixed
polynomial in the source primitives, including the target shear. -/

namespace EulerPacketUniformSource
open EulerPacketInitializedOutputCost Polynomial


def profilePolynomial :=
  1+sourcePolynomial+C (8*exp 6)*X*(1+sourcePolynomial)

def profileEnvelope X := profilePolynomial.eval X

variable (X : ℝ)
section
variable (hX : 1 ≤ X)
include hX
theorem sourceEnvelope_one : 1 ≤ sourceEnvelope X :=
  have h := (inputEnvelope_bounds hX le_rfl).1
  le_trans h $ le_sourceRadiusEnvelope _ $ by linarith
theorem profileEnvelope_bounds :
    sourceEnvelope X ≤ profileEnvelope X ∧
    8*exp 6*X*(1+sourceEnvelope X) ≤ profileEnvelope X := by
  simp [profileEnvelope, profilePolynomial, sourcePolynomial_eval]
  and_intros
  all_goals nlinarith [sourceEnvelope_one X hX, mul_pos (exp_pos 6) $ lt_of_lt_of_le one_pos hX]

end
theorem profile_amplitude_le {X δ h C} (hX : 1 ≤ X) (hd1 : δ ≤ 1) (hh : 0 ≤ h) (hhX : h ≤ X)
    (hC : 0 ≤ C) (hCS : C ≤ sourceEnvelope X) :
    8*exp 6*δ*h*(1+C) ≤ profileEnvelope X :=
  (profileEnvelope_bounds X hX).2.trans' $ by bound

def frequencyPolynomial := polynomial.comp profilePolynomial

def frequencyConstant := coefficientCost frequencyPolynomial
def frequencyPower := frequencyPolynomial.natDegree

theorem frequencyConstant_pos : 0 < frequencyConstant := coefficientCost_pos

theorem frequency_bound (hX : 1 ≤ X) :
    envelope (profileEnvelope X) ≤ frequencyConstant*X^frequencyPower :=
  le_trans eval_comp.ge $ le_of_abs_le $ eval_bound frequencyPolynomial X hX

end EulerPacketUniformSource

-- Merged_PacketStageCosts
/-! Common polynomial bounds for the packet's spatial variation and its
early time size, with the parent label scale kept outside the costs. -/

namespace EulerPacketStageCost

open Polynomial

def model {R} [CommSemiring R] (t ti ci q v h x y z : R) :=
  let d := t*v+q
  let a := 1+t^2*h
  let r := 1+((2*ci^2*q^2*v+ci*v)*t+ci*q)
  let i := 2*r^2
  let b := (1+t)*ti
  let tr := (1+t)*(ti+2*(2*ci*q*v))
  let s := r*(1+d^2*i*a)*(b*d)
  let e := (1+3*d^2*i*a+2*d^4*i^2*a^2)*(t*y+x)+(d^3*i+d^5*i^2*a)*(t^2*z)
  let g := (4*ci^2*q^2*v+2*ci*v)*x+2*ci*q*y
  x*tr*s+q*(2*(1+t)*g*s+tr*(r*(b*e+(t*y+x)*s)))

def labelHistoryPolynomial :=
  let v := C embeddingCost*X^2
  let f := 1+v
  let h := 27*f^2*v
  let R := 1024+4*X
  model 1 X ((3*f^2+1)^2) f v h (f*R) (v*R) $ h*R

def labelHistoryConstant := coefficientCost labelHistoryPolynomial
def labelHistoryPower := labelHistoryPolynomial.natDegree

theorem labelHistoryConstant_pos : 0 < labelHistoryConstant := coefficientCost_pos

def neighbor {R} [CommSemiring R] (F V r H E I CM CH : R) :=
  27*F^2*V*r+27*F^2*r*(1+F)*E+16*H*(5+64*CM^2+2*CH)*(1+3*F^2)*I*E

def historySize {R} [CommSemiring R] (F H I CM CH : R) :=
  8*(5+64*CM^2+2*CH)*(1+3*F^2)^2*(1+F)*H*I

def polynomial :=
  let X := X
  let V := C embeddingCost*X^2
  let F := 1+V
  let H := C labelHistoryConstant*X^labelHistoryPower
  neighbor F V (1024+4*X) H X X X X + historySize F H X X X

theorem polynomial_eval X :
    polynomial.eval X =
      let F := frameAmplitude X
      let H := labelHistoryConstant*X^labelHistoryPower
      neighbor F (gradientAmplitude X) (1024+4*X) H X X X X + historySize F H X X X := by
  unfold polynomial neighbor historySize frameAmplitude gradientAmplitude
  simp

def constant := coefficientCost polynomial
def degree := polynomial.natDegree

theorem constant_pos : 0 < constant := coefficientCost_pos

def envelope K Ti Ei Hi CM CH :=
  neighbor (frameAmplitude K) (gradientAmplitude K) (coefficientRadius K)
    (labelHistoryConstant*(1+K+Ti)^labelHistoryPower) Ei Hi CM CH

def badConstant := cutoffBound*(8232*exp 9+4*constant)

theorem badConstant_pos : 0 < badConstant :=
  mul_pos cutoffBound_pos $ by positivity [constant_pos]

end EulerPacketStageCost

namespace EulerParentPacketFrames.PacketStageInput

open LabelData EulerPacketStageCost

open Polynomial BoundedContinuousFunction in
theorem initialHistoryCosts (I : PacketStageInput) {τ} (htau : 0 < τ) htT
    {Ti} (ht1 : τ ≤ 1) (hTi : τ⁻¹ ≤ Ti) :
    historyLabelSizeCost (history I htau htT) ≤
      labelHistoryConstant*(1+I.label.K+Ti)^labelHistoryPower ∧
    historyLabelDifferenceCost (history I htau htT) ≤
      labelHistoryConstant*(1+I.label.K+Ti)^labelHistoryPower*I.parent.ell := by
  let L := label I
  let D := I.data.initial htau htT.le
  set Y := 1+K L+Ti
  refine (fun _ _ hC hV _ _ _ hT hl ↦ ?_) (inv_pos_of_pos htau) L.K_one (frameAmplitude_nonneg L.K) (gradientAmplitude_nonneg L.K) (coefficientRadius_nonneg L.K) embeddingCost_nonneg D.frameLower_pos D.T_pos I.parent.ell_pos
  have hX : 1 ≤ Y := by linarith
  have hV' : gradientAmplitude L.K ≤ embeddingCost*Y^2 := by
    unfold gradientAmplitude
    gcongr
    linarith
  have hC' : frameAmplitude L.K ≤ 1+embeddingCost*Y^2 := add_le_add_right hV' 1
  have hq : norm D.frame.field ≤ frameAmplitude L.K := by simpa [majorant, ContinuousMap.norm_le _ hC, norm_le_of_nonempty] using D.frame_spatial_bound 0 fun t ↦ frame_scaled_bound L 0 _
  have : norm D.frameDerivative.field ≤ _ := le_trans (by simpa [majorant, ContinuousMap.norm_le _ hV, norm_le_of_nonempty] using D.frameDerivative_spatial_bound 0 fun t ↦ first_scaled_bound L 0 _) hV'
  refine' ⟨le_trans _ ?Z, le_trans _ $ mul_le_mul_of_nonneg_right ?Z hl.le⟩
  pick_goal 3
  apply historyDifferenceCost_le_scale (T := D.T) (frameAmplitude L.K*_) (gradientAmplitude L.K*_) L.strainDifferenceCost
  any_goals refine SmoothCoefficientPath.derivative_norm_le_of_bound ?_ fun t x ↦ le_of_le_of_eq ?_ $ scaled_first_majorant L
  any_goals delta historyLabelSizeCost historyCost historyDifferenceCost slopeDifferenceCost endpointDifferenceCost traceCost slopeCost affineCost generatorDifferenceCost strainDifferenceCost historyTransportCost
  any_goals positivity
  apply coefficient_derivative_bound (hF := frame_scaled_bound L 1)
  apply coefficient_derivative_bound (hF := first_scaled_bound L 1)
  apply curvature_scaled_bound L
  apply le_add_of_le_of_nonneg _ $ by positivity
  gcongr
  apply le_trans hq $ le_mul_of_one_le_right hC $ le_max_of_le_left _
  norm_num
  apply le_trans _ $ le_of_abs_le $ eval_bound labelHistoryPolynomial Y hX
  have := le_trans hq hC'
  delta labelHistoryPolynomial model
  simp only [abs_inv, abs_of_pos hT, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat]
  gcongr
  all_goals first
    | assumption
    | grw [D.frameLower_inv_le_of_frame (fun _ ↦ I.parent.frame_det _) fun _ ↦ zb L.frame_scaled_bound _, add_comm 1]
      gcongr
    | apply le_trans hTi
      linarith
    | apply max_le
      linarith
      linarith
    | refine coefficientPath_norm_le ?_ fun t x ↦ le_trans (zb L.curvature_scaled_bound _ x) $ by gcongr
      positivity

end EulerParentPacketFrames.PacketStageInput
-- Merged_PacketSourceScaleChoice
variable (J)
namespace EulerPacketSourceScaleChoice

/-!
A common choice of the starting stage and base scale for the concrete
coefficient, time-width, and pressure costs in the outer construction.
-/


structure CostSpec where
  (d B N : ℕ)
  (a b c C : ℝ)
  (p q : ℕ)
  a_lt_B : a < B
  a_le_N : a ≤ N
  b_pos : 0 < b
  C_pos : 0 < C

/-- The numerical order constraints are shared by the source and stage cost tables. -/
abbrev CostSpec.of (d B N : ℕ) (a b c C : ℝ) (p q : ℕ) (hC : 0 < C := by positivity)
    (hB : a < B := by norm_num) (hN : a ≤ N := by norm_num)
    (hb : 0 < b := by positivity) : CostSpec :=
  ⟨d,B,N,a,b,c,C,p,q,hB,hN,hb,hC⟩

def CostSpec.cost (s : CostSpec) J x :=
  monomialCost J s.d s.B s.a s.b s.c s.C s.p s.q x

inductive SourceCost
  | shear | prior | neighbor | extra | parent | good
  deriving DecidableEq

instance : Fintype SourceCost where
  elems := {.shear, .prior, .neighbor, .extra, .parent, .good}
  complete c := by cases c <;> simp

def sourceCostSpec (C c : ℝ) (hC : 1 ≤ C) (A : ℕ) : SourceCost → CostSpec
  | .shear => .of 2 9 7 7 (1/2) 2 (128*(2*C)^(A+1)) (2*(A+1)) $ 2*(A+1)
  | .prior => .of 0 5 4 4 (1/4) 0 (16*(2*C)^A) (2*A) $ 2*A
  | .neighbor => .of 1 4 4 (7/2) 1 (2*c) (16*(2*C)^A) (2*A) $ 2*A
  | .extra => .of 1 7 5 5 (1/2) (1/2) 48 6 2
  | .parent => .of 1 7 5 5 1 2 1 0 0
  | .good => .of 1 5 3 3 1 2 1 0 0

structure SmallSeries (f : ℕ → ℝ) δ : Prop where
  nonneg : ∀ n, 0 ≤ f n
  summable : Summable f
  total_le : (∑' n, f n) ≤ δ

theorem SmallSeries.term_le {f δ} (h : SmallSeries f δ)  n : f n ≤ δ :=
  le_trans (h.2.le_tsum n fun m _ ↦ h.1 m) h.3

theorem SmallSeries.mono {f g δ} (h : SmallSeries f δ)
    (hg : ∀ n, 0 ≤ g n) (hle : ∀ n, g n ≤ f n) : SmallSeries g δ :=
  let hs := h.2.of_nonneg_of_le hg hle
  ⟨hg, hs, le_trans (hs.tsum_le_tsum hle h.2) h.3⟩

theorem SmallSeries.add {f g a b} (hf : SmallSeries f a) (hg : SmallSeries g b) :
    SmallSeries (fun n ↦ f n+g n) (a+b) :=
  ⟨fun n ↦ add_nonneg (hf.1 n) $ hg.1 n, hf.2.add hg.2,
    hf.2.tsum_add hg.2 ▸ add_le_add hf.3 hg.3⟩

theorem SmallSeries.mul_left {f δ} (hf : SmallSeries f δ) C (hC : 0 ≤ C) :
    SmallSeries (C*f ·) (C*δ) :=
  ⟨(mul_nonneg hC $ hf.1 ·), hf.2.mul_left C,
    le_of_eq_of_le tsum_mul_left $ mul_le_mul_of_nonneg_left hf.3 hC⟩

variable (x : ℕ → ℝ) (n) (X)
def extraTimeCost :=
  2*sqrt (2*exp (x n/↑(J-1+n)^7))*sourceNextTimeWidth J x n

def parentSquareRatio :=
  exp (2*x n/↑(J-1+n)^7)/exp (x n/↑(J+n)^5)

def goodCost :=
  exp (-x n/↑(J+n)^3)*exp (x n/↑(J+n)^5)*
    exp (x n/↑(J-1+n)^7)

/-- The sequence in (37), now constructed rather than supplied. -/
def scaleSequence : ℕ → ℝ
  | 0 => X
  | n+1 => ((J+n : ℕ) : ℝ)^2*scaleSequence n

@[simp] theorem scaleSequence_zero : scaleSequence J X 0 = X := rfl

theorem scaleSequence_succ X n :
    scaleSequence J X (n+1) = ↑(J+n)^2*scaleSequence J X n := rfl

end EulerPacketSourceScaleChoice
open EulerPacketSourceScaleChoice
-- Merged_PacketSourceScaleSequence
namespace EulerPacketSourceScaleSequence



def shear X n :=
  exp $ scaleSequence J X n/↑(J+n)^5
def frequency X n :=
  exp $ scaleSequence J X n/↑(J+n)^2

def spike X n :=
  exp $ -scaleSequence J X n/↑(J+n)^3

def supportScale X n :=
  exp $ -scaleSequence J X n/↑(J+n)^(7/2 : ℝ)

def previousShear (X : ℝ) : ℕ → ℝ
  | 0 => X^1000
  | n+1 => shear J X n

def previousFrequency (D : ℕ) (X : ℝ) : ℕ → ℝ
  | 0 => X^D
  | n+1 => frequency J X n

def olderShear (X : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => previousShear J X n

def timeWidth X n :=
  3*scaleSequence J X (n+1)*scaleSequence J X n/sqrt (previousShear J X n)

theorem previousShear_pos {X} (hX : 0 < X)  n :
    0 < previousShear J X n := by
  cases n
  exact pow_pos hX _
  exact exp_pos _

theorem previousFrequency_pos  D {X} (hX : 0 < X)  n :
    0 < previousFrequency J D X n := by
  cases n
  exact pow_pos hX _
  exact exp_pos _

variable {J} in
theorem succ_exp (hJ : 1 ≤ J) {X} n k :
    exp (scaleSequence J X n/↑(J+n)^k) = exp (scaleSequence J X (n+1)/↑(J-1+(n+1))^(2+k)) := by
  rw [tsub_add_eq_add_tsub hJ, Nat.add_succ_sub_one, scaleSequence_succ, pow_add, mul_div_mul_left]
  positivity

theorem previousShear_le_normal {J} (hJ : 1 ≤ J) {X}
    (hbase : X^1000 ≤ exp (X/(J-1 : ℕ)^7))  n :
    previousShear J X n ≤ exp (scaleSequence J X n/↑(J-1+n)^7) := by
  cases n
  exact hbase
  exact le_of_eq $ succ_exp hJ ..

theorem timeWidth_pos (hJ : 1 ≤ J) {X} (hX : 0 < X)  n :
    0 < timeWidth J X n := by
  rw [timeWidth, scaleSequence_succ]
  positivity [quadratic_growth_pos J hJ _ hX (scaleSequence_succ J X) n, previousShear_pos J hX n]

end EulerPacketSourceScaleSequence
open EulerPacketSourceScaleSequence
-- Merged_PacketBaseGuardScales
namespace EulerPacketBaseGuardScales

/-! The literal base horizon and core radius satisfy the local-existence
and localized coercivity guards after the final choice of the base scale. -/



def baseHorizon (J : ℕ) X := 6*(J : ℝ)^2*X^(-498 : ℝ)

def baseRadius (X : ℝ) := X^(-1000 : ℝ)

def baseGuardCost J K Be CM Cboundary X :=
  K*(baseHorizon J X^2/2)+Be*baseHorizon J X+
    Cboundary*(CM*X^1000+2)*baseRadius X^3*baseHorizon J X

theorem baseRadius_pos {X} (hX : 0 < X) : 0 < baseRadius X := rpow_pos_of_pos hX _

theorem baseHorizon_eq_timeWidth J {X} (hX : 0 < X) :
    baseHorizon J X=2*timeWidth J X 0 := by
  unfold baseHorizon timeWidth previousShear
  simp [scaleSequence_succ, show X^1000 = (X^500)^2 by ring, le_of_lt hX]
  field_simp
  ring

end EulerPacketBaseGuardScales

-- Merged_PacketLowBoundPropagation

-- Merged_PacketSourceScaleActual
namespace EulerPacketSourceScaleActual



def epsilon J X a n := sqrt $ a/previousShear J X n

variable (D)
def priorError X n := previousFrequency J D X n ^ (-(1/4 : ℝ))

def neighborError X (c : ℝ) n :=
  supportScale J X n * previousFrequency J D X n^c * previousShear J X n^c

def geometryError C c X n :=
  16*(epsilon J X 2 n*sourceTheta J C (scaleSequence J X) n*(4*(1+olderShear J X n))^2+
    priorError J D X n+neighborError J D X c n)





def maximumError C c X n :=
  geometryError J D C c X n * sourceTheta J C (scaleSequence J X) n^60

structure ActualBounds J D C c X δ : Prop where
  extraTime : ∀ n, extraTimeCost J (scaleSequence J X) n ≤ δ
  parent : ∀ n, parentSquareRatio J (scaleSequence J X) n ≤ δ
  initial_shear : X^1000 ≤ exp (X/↑(J-1)^7)
  initial_frequency : X^D ≤ exp (X/↑(J-1)^4)
  coefficient : SmallSeries (maximumError J D C c X) δ

theorem ActualBounds.extra_time_le {J D C c X δ a n}
    (S : ActualBounds J D C c X δ) (hJ : 1 ≤ J) (hX : 0 < X) (ha : a ≤ 2) :
    2*sqrt (a*previousShear J X n)*timeWidth J X (n+1) ≤ δ := by
  grw [← extraTime S n]
  have := previousShear_pos J hX n
  unfold extraTimeCost
  gcongr
  exact le_of_lt $ timeWidth_pos J hJ hX _
  exact previousShear_le_normal hJ S.initial_shear n
  unfold timeWidth previousShear shear sourceNextTimeWidth
  simp [scaleSequence_succ, ← exp_half, div_eq_mul_inv, ← exp_neg]
  ring_nf
  rfl

end EulerPacketSourceScaleActual


-- Merged_PacketPressureScaleCosts
namespace EulerPacketPressureScale

/-! Literal good- and bad-interval upper-Hessian costs fit the existing
summable scale family. The good contribution retains its factor delta. -/

open EulerPacketStageCost

theorem finite_sum_le {f a} (hf : SmallSeries f a)  N :
    ∑ n ∈ Finset.range N, f n ≤ a :=
  le_trans (hf.2.sum_le_tsum _ fun n _ ↦ hf.1 n) hf.3

def badCoefficient Cq CM CMn CHn :=
  1+2*CM*badConstant*(4+CMn+CHn)^degree*(2*Cq)^5

def badCost J Cq CM CMn CHn c x n :=
  monomialCost J 1 4 0 (1/8) ((degree : ℝ)*c+2)
    (badCoefficient Cq CM CMn CHn) 10 10 x n

end EulerPacketPressureScale

-- Merged_PacketGeometryInitialAmplitude
/-! The actual chosen primary amplitude has exponential initial decay.
Its prefactor is a fixed polynomial in the same source parameters. -/

namespace EulerPacketInitialAmplitude

open Polynomial

def polynomial := 4*X^2*(1+sourcePolynomial)
def constant := coefficientCost polynomial
def degree := polynomial.natDegree

theorem constant_pos : 0 < constant := coefficientCost_pos

end EulerPacketInitialAmplitude

-- Merged_PacketUniformFrequencyScales
namespace EulerPacketUniformFrequencyScales


def parameterEnvelope J C c p q X n :=
  C*↑(J+n)^p*scaleSequence J X n^q*
    exp (c*(scaleSequence J X n/↑(J-1+n)^3))

def frequencyCostSpec (A C c : ℝ) (hA : 0 < A) (hC : 0 < C)
    (p q N : ℕ) (θ : ℝ) (htheta : 0 < θ) : CostSpec :=
  .of 1 3 2 2 θ (↑N*c) (A*C^N) (p*N) $ q*N

theorem guard_of_cost_le {J A C c hA hC p q N θ htheta X n}
    (hcost : (frequencyCostSpec A C c hA hC p q N θ htheta).cost J (scaleSequence J X) n ≤ 1) :
    A*parameterEnvelope J C c p q X n^N ≤ frequency J X n^θ :=
  (div_le_one $ rpow_pos_of_pos (exp_pos _) θ).mp $ hcost.trans_eq' $ by
    unfold frequencyCostSpec CostSpec.cost monomialCost parameterEnvelope
    simp [mul_pow, ← exp_mul, ← exp_nat_mul, exp_add, exp_neg]
    ring_nf

end EulerPacketUniformFrequencyScales

-- Merged_PacketSourceParameterScales
namespace EulerPacketSourceParameterScales

open EulerPacketBaseGuardScales

def predecessorExponent X n :=
  scaleSequence J X n/↑(J-1+n)^3

def polynomialFactor X n :=
  ↑(J+n)^20*scaleSequence J X n^1000

variable {J} (hJ : 1 ≤ J) {X : ℝ} (hX : 1 ≤ X)
include hJ hX
theorem sequence_one_le n :
    1 ≤ scaleSequence J X n :=
  n.rec hX fun n ih ↦ one_le_mul_of_one_le_of_one_le (by bound) ih

theorem base_inverse_time_le :
    12/baseHorizon J X ≤ 2*X^1000 := by
  have : (1:ℝ) ≤ J := by assumption_mod_cast
  rw [baseHorizon, rpow_neg $ by linarith, rpow_ofNat]
  field_simp
  nlinarith [one_le_pow₀ (n := 502) hX]










end EulerPacketSourceParameterScales

-- Merged_ParentRenewalScaleCosts
namespace EulerParentRenewalScale

open EulerPacketSourceScaleActual

def errorConstant CF := 30000000*neighborStabilityConstant*CF^2

def renewalCost J D C c CF X n :=
  3000/scaleSequence J X n+errorConstant CF*maximumError J D C c X n





theorem scaleSequence_double J (hJ : 2 ≤ J) X (hX : 0 < X) n :
    2*scaleSequence J X n ≤ scaleSequence J X (n+1) := by
  have := quadratic_growth_pos J (by omega) _ hX (scaleSequence_succ J X) n
  rw [scaleSequence_succ]
  gcongr
  norm_cast
  nlinarith [n.zero_le]

end EulerParentRenewalScale

end

section
open EulerOrdinarySobolev EulerPacketActivationHistory EulerPacketBaseGuardScales EulerPacketGeometrySourceGrowth EulerPacketPhysicalCost EulerPacketPressureScale EulerPacketSourceGeometry EulerPacketSourceParameterScales EulerPacketSourceScaleActual EulerPacketSourceScaleBounds EulerPacketSourceScaleChoice EulerPacketSourceScaleSequence EulerPacketSupport EulerPacketUniformFrequencyScales EulerPacketUniformSource EulerParentPacketFrames EulerParentRenewalScale EulerPhysicalL2Scaling EulerTransverseActivationSelection EulerPacketInitial
-- Merged_CompactSolenoidalDensity
namespace Euler.ComparatorBridge

/-!
# Compact smooth solenoidal tests determine ordinary L² solenoidal fields

The curl-curl identity reduces the orthogonal complement of compact smooth
curls inside the solenoidal space to globally weakly harmonic L² fields.
-/

open Submodule EulerMeanGradientTest EulerMeanVectorIdentities EulerMeanCurlIntegration EulerMeanCurlTensor

/-- Compact curls as a linear family inside the solenoidal Hilbert space. -/
def compactCurlMap : LinMap Test solenoidalSpace :=
  (curlTensor.toLinearMap.comp testGradient).codRestrict solenoidalSpace
    fun f ↦ curlTensor_test_eq f ▸ curl_mem_solenoidal (contDiff_euclidean.1 f.smooth) _

theorem coe_compactCurlMap f :
    (compactCurlMap f : L2) = testValue (curlTest f) :=
  curlTensor_test_eq f

theorem compactCurlMap_dense : DenseRange compactCurlMap := by
  rw [DenseRange, ← LinearMap.coe_range, dense_iff_topologicalClosure_eq_top, topologicalClosure_eq_top_iff, eq_bot_iff]
  intro u hu
  ext
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ weakHarmonic_pointwise_scaled u _ n.cast_add_one_pos fun φ hc hs _ ↦ by simpa [solenoidal_curlcurl_pairing _ u.2, coe_compactCurlMap, l2_test_pairing, laplacianTest, real_inner_comm u] using hu _ ⟨curlTest ⟨φ, hs, hc⟩, rfl⟩] with x hx
  simpa using ge_of_tendsto ((((tendsto_pow_atTop three_ne_zero).comp $ tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul _).mul_const _) $ (tendsto_natCast_atTop_atTop.eventually_ge_atTop $ 4 * norm x).mono fun n hn ↦ hx n $ by
    simp
    linarith

end Euler.ComparatorBridge

-- Merged_PacketInitialCostPolynomial
namespace EulerPacketInitialCost
open Polynomial

variable (s)
def polynomial :=
  1+(gradePolynomial 1+2*gradePolynomial 2+3)*
    physicalDerivativeCostModel C period (4*X) (C $ coordinateCost*2) s

theorem costs_le_envelope {R H X} (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hRX : R ≤ X) (hHX : H ≤ X) :
    highCost R H*physicalDerivativeCost period (4*R) (coordinateCost*2) s ≤ (polynomial s).eval X ∧
    meanCost R H*physicalDerivativeCost period (4*R) coordinateCost s ≤ (polynomial s).eval X := by
  rcases le_trans hR hRX with hX
  have : 0 ≤ coordinateCost := norm_nonneg _
  have h n : fixedVelocityGradeCost R H n ≤ (gradePolynomial n).eval X := by
    simp [gradePolynomial, fixedVelocityGradeCost]
    gcongr
  unfold polynomial highCost meanCost physicalDerivativeCost physicalDerivativeCostModel jetCostModel
  simp [eval_finsetSum]
  constructor
  all_goals apply le_add_of_nonneg_of_le zero_le_one
  all_goals gcongr
  all_goals linarith [h 1, h 2, fixedVelocityGradeCost_nonneg R H hR 1, fixedVelocityGradeCost_nonneg R H hR 2]

def sourcePolynomial :=
  (polynomial s).comp $ EulerPacketInitializedCost.envelopePolynomial.comp profilePolynomial

def sourceConstant := coefficientCost $ sourcePolynomial s
def sourcePower := (sourcePolynomial s).natDegree

end EulerPacketInitialCost

-- Merged_PacketPhysicalLowBounds
namespace EulerPacketPhysicalLowBounds

abbrev Matrix := CLM Space Space

def shearTerm (amp slope : ℝ) (r w : Space) : Matrix :=
  (amp*slope) • rankOne ℝ w r

def pressureTerm (amp slope : ℝ) (M : Matrix) (r w : Space) : Matrix :=
  (-(2*amp*inner ℝ r (M w))/norm r^2*slope) • rankOne ℝ r r

theorem quadratic_le_norm (M : Matrix) z :
    ⟪M z,z⟫ ≤ norm M*norm z^2 :=
  by grw [real_inner_le_norm, le_opNorm M]
     linarith

theorem quadratic_lower_of_norm {M : Matrix} {e} (he : norm M ≤ e) z :
    -e*norm z^2 ≤ ⟪M z,z⟫ := by
  have := quadratic_le_norm (-M) z
  simp at this
  nlinarith

end EulerPacketPhysicalLowBounds
open EulerPacketPhysicalLowBounds
-- Merged_PacketUniformFrequencyMargin
namespace EulerPacketSourceFrequency

open EulerPacketCorrectionScalar

-- Merged_PacketGraphFlowExplicitBounds

-- Merged_PacketUniversalFrequency
/-! The only eventual frequency conditions left after the uniform source
cost comparison form one fixed, parent-independent numerical record. -/

open EulerSobolevSourceExponent

structure UniversalFrequency (k : ℝ) : Prop where
  four : 4 ≤ k
  expansion_bound : 64 ≤ expansion k
  log_bound : 1 ≤ log k
  delta_bound : delta (expansion k) ≤ k^(-3 : ℝ)
  root_bound : 16 ≤ k^(1/4 : ℝ)
  trace_bound : max 71 (sqrt $ 2/period+2*period) ≤ k^(1/24 : ℝ)
  child_bound : 69 ≤ k
  embedding_bound : 2+45*embeddingCost ≤ k
  derivative_bound : fixedCost 6 ≤ k

theorem universal_frequency_eventually : ∀ᶠ k in atTop, UniversalFrequency k := by
  have ht := tendsto_rpow_atTop $ show 0 < 1/1000000 by norm_num
  filter_upwards [eventually_ge_atTop 0, ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 6000000).comp $ tendsto_sqrt_atTop.comp ht).eventually_lt_const one_pos,
    (tendsto_rpow_atTop $ show 0 < 1/24 by norm_num).eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _,
    eventually_ge_atTop 69, ht.eventually_ge_atTop 64,
    tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop $ one_div_pos.2 four_pos).eventually_ge_atTop 16] with k hk0 he
  intros
  constructor
  rotate_left
  any_goals assumption
  dsimp at he
  exact le_of_le_of_eq ((lt_div_iff₀' $ by positivity).2 he).le $ by norm_num [sqrt_eq_rpow, ← rpow_mul hk0, ← rpow_mul_natCast hk0]
  linarith

namespace UniversalFrequency

variable {k} (h : UniversalFrequency k)

include h

theorem one_le : 1 ≤ k := by linarith [h.four]
theorem pos : 0 < k := lt_of_lt_of_le zero_lt_one h.one_le

end UniversalFrequency
end EulerPacketSourceFrequency
open EulerPacketSourceFrequency
-- Merged_PacketChildFieldMatch
namespace EulerParentPacketFrames.Parent

open ExactLiftedPacket ParticleInverse
variable (A : Parent)
  {C} (B) (residual : ApproximationResidual A.T_pos C)
  (k) (I : ParticleInverse A)

theorem normalizedPacketPressure_smooth (hk : k*C.κ=1) (t : Icc 0 A.T) :
    ContDiff ℝ ∞ fun y ↦ packetCorrectionPressure A B residual k I (t,y) :=
  by simp only [packetCorrectionPressure_apply]
     exact (graphPotential_smooth _ k hk t).comp $ normalized_smooth I t

def exactPacketForce (force : Icc 0 A.T → Space → Space) t x :=
  force t x + ell A • (inverse A t $ A.ell⁻¹ • I t x).adjoint
    ((exactPacketOfResidual B residual).graphPressure k t $ A.ell⁻¹ • I t x)

theorem exactPacketForce_eq_add_scale (hk : k*C.κ=1) force t :
    exactPacketForce A B residual k I force t =
      force t + scale A.ell (gradient fun y ↦ packetCorrectionPressure A B residual k I (t,y)) := by
  funext x
  simp [exactPacketForce,packetCorrectionPressure_apply,scale,graphPressure]
  erw [gradient_pullback _ _ _ (normalized_hasFDerivAt I t _) $ (graphPotential_smooth _ k hk t).differentiable nofun _,
    graphPotential_gradient _ k hk, normalized_scaled I]
  simp

end Parent

-- Merged_PacketChildLowBounds

namespace Evolution

open ParticleInverse Parent
variable {A} (E : Evolution A) (t x)
theorem strain_at_normalized_inverse :
    strain A t (normalized E.inverse t $ A.ell⁻¹ • x) =
      fderiv ℝ (fun y ↦ velocity E (t,y)) x := by
  simp [normalized_scaled, strain_eq E, ell_ne A, right_inverse]

theorem curvature_at_normalized_inverse :
    curvature A t (A.ell⁻¹ • inverse E t x) = fderiv ℝ (force E t) x := by
  simp [curvature_eq E, ell_ne A, right_inverse]

include E in
theorem curvature_symmetric :
    (curvature A t x).IsSymmetric := by
  intro v w
  erw [curvature_eq E, ← real_inner_comm v]
  exact second_derivative_symmetric (pressure_gradient E t · ▸ (pressure_differentiable E t _).hasGradientAt) ((toDual ℝ Space).hasFDerivAt.comp _ ((force_smooth E t).differentiable nofun _).hasFDerivAt) v w


open EulerMeanBoundary SmoothTimeField LinearMap in
theorem curl_eq_zero_along_position a
    (hzero : vectorCurl (velocity E ⟨0, ·⟩) a = 0)
    {t : Icc 0 A.T} :
    vectorCurl (velocity E ⟨t, ·⟩) (position A t a) = 0 := by
  let x := A.ell⁻¹ • a
  have hc (s : Icc 0 A.T) : vectorCurl (velocity E ⟨s, ·⟩) (position A s a) = 0 ↔ (strain A s x).IsSymmetric := by
    rw [vectorCurl_eq_matrix _ $ (velocity_smooth E s).differentiable nofun _, strain_eq E, ← isHermitian_toMatrix_iff $ EuclideanSpace.basisFun _ ℝ, Matrix.IsHermitian.ext_iff]
    simp [toMatrix_apply, curlMatrix, funext_iff, Fin.forall_fin_succ, x, ell_ne A]
    grind
  rw [hc]
  intro v w
  let a := A.inverse t x v
  let b := A.inverse t x w
  let F := extendPath A.T_nn A.frame.field
  let G := extendPath A.T_nn A.first.field
  let W r := ⟪G r x a,F r x b⟫-⟪F r x a,G r x b⟫
  have hd (r : Icc 0 A.T) : HasDerivWithinAt W 0 _ r :=
    have hF q := (frame_time A r x).clm_apply $ hasDerivWithinAt_const _ _ q
    have hG q := (first_time A r x).clm_apply $ hasDerivWithinAt_const _ _ q
    ((hG a).inner ℝ (hF b) |>.sub $ (hF a).inner ℝ (hG b)).congr_deriv $ by
      simp only [realField_apply, map_zero, add_zero, second_equation A, inner_neg_left, inner_neg_right, (curvature_symmetric E r x).apply_clm]
      ring
  rcases norm_image_sub_le_of_norm_deriv_le_segment' (hd ⟨·,·⟩) (fun _ _ ↦ le_of_eq norm_zero) t t.2 with hW
  simp only [W,F,G,extendPath,projIcc_val,projIcc_left,strain_equation A,a,b,inverse_right A,norm_le_zero_iff,zero_mul,sub_eq_zero] at hW
  exact sub_eq_zero.mp $ hW.trans $ sub_eq_zero.mpr $ (hc A.zeroTime).mp (by simpa) _ _


theorem initialStrain_eq x :
    initialStrain A x=fderiv ℝ (velocity E ⟨0, ·⟩) (ell A • x) :=
  show A.first A.zeroTime x = _ by
    simp [funext $ velocity_match E _]
    rfl

def lowBoundsFromPhysical {Be Bc r K}
    (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
    (hr : 0 ≤ r) (hrq : r ≤ 1/4) (hK : 0 ≤ K)
    (hexterior : ∀ x, r ≤ norm x → ∀ z,
      -Be*norm z^2 ≤ ⟪fderiv ℝ (fun y ↦ velocity E (0,y)) x z,z⟫)
    (hcore : ∀ x, norm x < r → ∀ z,
      -Bc*norm z^2 ≤ ⟪fderiv ℝ (fun y ↦ velocity E (0,y)) x z,z⟫)
    (hpressure : ∀ t x z, ⟪fderiv ℝ (force E t) x z,z⟫ ≤ K*norm z^2)
    (hsmall : K*(T A^2/2)+Be*T A+boundaryLocalizationC2*Bc*r^3*T A ≤ 1/2) :
    LowBounds A :=
  ⟨Be, Bc, r, K, hBe, hBc, hr, hrq, hK, (initialStrain_eq _ · ▸ hexterior _), (initialStrain_eq _ · ▸ hcore _), by simp [curvature_eq E, hpressure], hsmall⟩

variable {E} in
/-- The core may grow if its new bound also covers the old exterior. -/
def childLowBounds {N} {F : Evolution N} {H : LowBounds A}
    {r Bc eExt eCore ep}
    (initial : ∀ x, ‖fderiv ℝ (fun y ↦ velocity F (0,y)) x -
      fderiv ℝ (fun y ↦ velocity E (0,y)) x‖ ≤ eCore)
    (pressure : ∀ t x z, ⟪fderiv ℝ (force F t) x z,z⟫ ≤ (H.K+ep)*norm z^2)
    (hr : H.r ≤ r) (hrq : r ≤ 1/4) (hc : H.Bc ≤ Bc) (hwide : r ≤ H.r ∨ H.Be ≤ Bc)
    (he : 0 ≤ eExt) (hK : 0 ≤ H.K+ep)
    (herror : ∀ x, r ≤ norm x → ‖fderiv ℝ (fun y ↦ velocity F (0,y)) x-
      fderiv ℝ (fun y ↦ velocity E (0,y)) x‖ ≤ eExt)
    (hsmall : (H.K+ep)*(N.T^2/2)+(H.Be+eExt)*N.T+
      boundaryLocalizationC2*(Bc+eCore)*r^3*T N ≤ 1/2) : LowBounds N := by
  refine lowBoundsFromPhysical F
    ?_ ?_ ?_ hrq hK ?_ ?_ pressure hsmall
  any_goals linarith [H.Be_nonneg, H.Bc_nonneg, H.r_nonneg, le_trans (norm_nonneg _) $ initial 0]
  all_goals
    intro x hx z
    rcases H.exterior_lower (A.ell⁻¹ • x) with h1
    rcases H.core_lower (A.ell⁻¹ • x) with h2
    have := quadratic_lower_of_norm (initial x) z
    try have := quadratic_lower_of_norm (herror x hx) z
    simp [ell_ne A, initialStrain_eq E, inner_sub_left] at *
  linarith [h1 (le_trans hr hx) z]
  rcases le_or_gt H.r ‖x‖ with h3 | h3
  nlinarith [h1 h3 z, hwide.resolve_left $ by linarith]
  nlinarith [h2 h3 z]

variable {m hm} {J : LIsomEquiv U (referencePlane m)} {support} {hSupport : IsCompact support} {κ hk'} {Z R : FieldTower A.T} (B : Budget A.T_pos $ correctionData (A.transverseData hm J hSupport) κ hk' Z R) (residual : ApproximationResidual A.T_pos $ correctionData (A.transverseData hm J hSupport) κ hk' Z R) (k)

theorem exactPacket_derivative_split (hk : k*κ=1) (t : Icc 0 A.T)  x :
    fderiv ℝ (fun y ↦ exactPacketVelocity A B residual k E.inverse E.velocity (t,y)) x =
      fderiv ℝ (fun y ↦ velocity E (t,y)) x+
        fderiv ℝ (fun y ↦ packetCorrectionVelocity A B residual k E.inverse (t,y)) (A.ell⁻¹ • x) ∧
    fderiv ℝ (exactPacketForce A B residual k E.inverse E.force t) x =
      fderiv ℝ (force E t) x+
        fderiv ℝ (gradient fun y ↦ packetCorrectionPressure A B residual k E.inverse (t,y)) (A.ell⁻¹ • x) := by
  have key {u w : Space → Space} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
      fderiv ℝ (u+scale A.ell w) x=fderiv ℝ u x+fderiv ℝ w (A.ell⁻¹ • x) := by
    have := hw.differentiable nofun
    unfold scale
    rw [fderiv_add $ hu.differentiable nofun x, fderiv_fun_const_smul]
    simp [fderiv_comp_smul, ell_ne A]
    all_goals fun_prop
  simp only [exactPacketVelocity, normalizedVelocity, EulerSpatialRescaling.velocity, EulerSpatialRescaling.coordinates_apply, inv_inv, smul_add, smul_inv_smul₀ A.ell_ne, packetCorrectionVelocity_apply A B, exactPacketForce_eq_add_scale A B _ _ _ hk]
  exact ⟨key (velocity_smooth E t) $ ((A.frame.smooth t).clm_apply $
      physicalPointField_smooth ..).const_smul _
      |>.comp $ normalized_smooth E.inverse t, key (force_smooth E t) $
    contDiff_gradient $
      normalizedPacketPressure_smooth A _ _ _ _ hk t⟩


/-- The exact source (20) errors, expressed on the same normalized
packet that defines the physical child. These are precisely the two
errors supplied by the same-Q packet choice. -/
def SourceErrors δ α (w : ℝ → Space → Space) (velocityBound pressureBound : Icc 0 A.T → Space → ℝ)  :=
  let D := transverseData A hm J hSupport
  ∀ t x,
    let y := normalized E.inverse t x
    let slope := deriv (profile δ) $ k*inner ℝ m y
    let r := D.normal t y
    ‖fderiv ℝ (packetCorrectionVelocity A B residual k E.inverse ⟨t, ·⟩) x -
      shearTerm α slope r (w t y)‖ ≤ velocityBound t x ∧
    ‖fderiv ℝ (gradient (packetCorrectionPressure A B residual k E.inverse ⟨t, ·⟩)) x -
      pressureTerm α slope (D.M t y) r (w t y)‖ ≤ pressureBound t x

end Evolution

namespace OddData

variable {A} (O : OddData A) (t)

include O

theorem velocity : Function.Odd (A.velocity t) :=
  fun x ↦ (uniqueDiffOn_Icc A.T_pos _ t.2).eq_deriv _
    (A.displacement_time t _) $ (A.displacement_time t x).neg.congr_of_mem (fun _ _ ↦ O _ x) t.2

theorem position_zero : A.position t 0=0 := by
  simpa [Parent.position, eq_neg_iff_add_eq_zero, ← two_smul ℝ] using O t 0

theorem frame_even : Function.Even (A.frame t) := by
  intro x
  simp [← fderiv_neg_reflect, funext $ O t]

theorem first_even : Function.Even (A.first t) := by
  intro x
  simp [← fderiv_neg_reflect, funext $ O.velocity t]

theorem strain_even : Function.Even (A.strain t) := by
  intro x
  simp [O.first_even t x, O.frame_even t x]

theorem curvature_even : Function.Even (A.curvature t) := by
  intro x
  simp [← fderiv_neg_reflect, funext fun y ↦ (uniqueDiffOn_Icc A.T_pos _ t.2).eq_deriv _ (A.velocity_time t _) $ (A.velocity_time t y).neg.congr_of_mem (fun _ _ ↦ O.velocity _ y) t.2, O.frame_even t x]


end OddData

def SmoothState.restrictTime {A} (S : SmoothState A) {T} (hT : 0 < T) (hTA : T ≤ A.T) :
    SmoothState (A.restrictTime hT hTA) :=
  ⟨S.evolution.restrictTime .., S.regularity.restrictTime .., S.labels.restrictTime .., fun _ ↦ S.odd _⟩
end EulerParentPacketFrames
-- Merged_PacketInitialPolynomialBounds
/-! Fixed-order source polynomial bounds for the literal initial increments.
These use the same finite frequency guard as the constructed exact packet. -/

namespace EulerPacketTerminalDatum

open EulerMeanPacketProvider EulerPacketInitialCost EulerPacketInitializedCost EulerPacketTimeProfile.Scales EulerCylinderPhysicalTensor Field Finset Polynomial EulerLpTranslation.SmoothL2Field EulerCylinderSmoothOrbit
attribute [local simp] initializedProfiles joinedSourceProfiles
theorem initialized_initial_polynomial_bounds {M : Data} [CompleteSpace U] {D : Data U} (hTime : M.T=D.T) {τ} (hτ : 0 < τ) {htT} {B : InitialHistory D hτ htT} {δ} {hd : 0 < δ} (hd1 : δ ≤ 1) {ξ} (hs) {α} (ha : 0 < α) {L : Budget D τ hτ htT B (Fin 4) 6} {NB : NormalBudget D 6 L.R} {Rm} {LM : Budget M 6 Rm} {X} (hX : 1 ≤ X) (hW : RadiusPrimitives LM L NB (joinedCoefficientBudget M hTime B NB) δ ξ $ profileEnvelope X) (hprofile : ∀ t, α*L.fullProfile t ≤ profileEnvelope X) {k} (hk : 4 ≤ k) (hfrequency : frequencyConstant*X^frequencyPower ≤ smallPower k) s :
    tensorNorm s (packetInitialField (N := truncation k)
      (fun i _ ↦ initializedProfileWitness M hTime B  hd ξ hs α i)
      k D.m₀ M.ℓ M.ℓ_pos) ≤
      M.ℓ⁻¹^s*k^s*α*(sourceConstant s*X^sourcePower s) +
      M.ℓ⁻¹^s/k^2*(sourceConstant s*X^sourcePower s) := by
  let BC := joinedCoefficientBudget M hTime B NB
  let L' := initializedJoinedBudget LM L NB BC δ ξ
  let S := ofTimeProfile L.fullProfile_pos hTime.symm ha
  refine (fun ⟨wj,wm,wp,h1,h2,h3⟩ hr hH hk1 hl hp ↦ ?_) (initializedRadius_guards LM L NB BC δ ξ) L'.radius_bounds.1 S.H0_pos.le (by linarith : 1 ≤ k) M.ℓ_pos (actual_parameters S.H0 hd hW $ ofTimeProfile_H0_le _ _ _ hW.one hprofile)
  rcases le_trans zero_le_one hr with z1
  rcases tailBase_frequency k BC.termCost_nonneg hk1 (stage_costs hW.one hr hH BC.multiplierCost_nonneg
    hW.coefficient_cost hW.total_time hp (EulerPacketInitializedOutputCost.envelope_components hW.one
    $ le_trans (frequency_bound X hX) hfrequency).1).1 with hb
  rcases (truncation_bounds k hk1).1 with hn
  let W := initializedProfileWitness M hTime B hd ξ hs α
  let J i (_ : i ≤ truncation k) := W i
  let t : Icc 0 M.T := ⟨0,le_rfl,M.T_nn⟩
  have e T T' g (h : T=T') t : timeProfileChange g h t = g ⟨t,h ▸ t.2⟩ := by
    subst T'
    rfl
  rcases costs_le_envelope s z1 hH hp.2.1 hp.2.2.1 with ⟨ch,cm⟩
  have hgb := wordBound_assembleFamily (J · · |>.high.freeze t |>.smul α⁻¹) (J · · |>.corrector.freeze t |>.smul α⁻¹) hr S.H0_one_le ?_ ?_
  have sg {raw A R} {G : Field _ raw} (hG : G.WordBound 6 R A 0) κ m C K (hK : 1 ≤ K) (hf : frequencyFactor κ m ≤ C*K) :
      tensorNorm s (initialGraphField G t κ m _ hl) ≤ M.ℓ⁻¹^s*K^s*A*physicalDerivativeCost period R C s := by
    unfold tensorNorm physicalDerivativeCost physicalDerivativeCostModel initialGraphField
    rw [mul_sum]
    gcongr with n hn
    grw [norm_jetLp_scale_le _ _ M.ℓ_le_one]
    have := frequencyFactor_nonneg κ m
    have : 0 ≤ C := by nlinarith
    have tw w := (G.toFieldTower.traceWordPath κ m n w).2 t
    simp only [norm_jetLp, raw_graph_eq_pointField G, mem_range_succ_iff] at hn ⊢
    grw [(physicalTensor_memLp_and_bound κ m _ (FieldTower.pointField_smooth _ t) n _ (tw · |>.1)).2, hf, mul_pow, pow_le_pow_right₀ hK hn, pow_le_pow_right₀ ((one_le_inv₀ hl).mpr M.ℓ_le_one) hn, sum_le_card_nsmul univ _ _ fun w _ ↦ le_trans (tw w).2 $ mul_le_mul_of_nonneg_left (le_trans ((pi_norm_le_iff_of_nonneg $ baseSize_nonneg ..).2 fun w ↦ (single_le_sum (by simp) $ mem_univ w.2).trans $ single_le_sum (fun n _ ↦ wordSum_nonneg _ _ n _) $ mem_range.mpr w.1.isLt) $ sum_le_sum fun n _ ↦ (hG n).trans' $ sum_le_sum fun w _ ↦ path_word_evaluation G.orbit w t ▸ (ContinuousMap.norm_coe_le_norm _ t).trans (norm_le_baseSize ..)) $ by positivity]
    simp [mul_pow, majorant, jetCostModel, ← mul_sum]
    linarith
  unfold packetInitialField tensorNorm
  simp only [jetLp_addField]
  grw [sum_le_sum fun n _ ↦ norm_add_le _ _, sum_add_distrib]
  apply add_le_add (le_trans (sg (((((wordBound_evaluateRemainder hn hr S.H0_one_le BC.one_le_termCost hk hb _ (by simp [assemble, shiftUp]) hgb).add $ ((hgb 1).fixed_velocity_grade z1 hH).smul k⁻¹).mono_amplitude _ $ show _ ≤ highCost L'.R S.H0 by
      rcases fixedVelocityGradeCost_nonneg _ S.H0 z1 1 with q1
      rcases fixedVelocityGradeCost_nonneg _ S.H0 z1 2 with q2
      rw [highCost, abs_of_pos $ by positivity]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hk1 (add_nonneg q1 q2)]).smul α).of_raw_eq $ by
    simp [EulerPacketInitial.high, highGrade, fieldSum_eq, evaluate_assemble, t]
    simp [evaluate, smul_sum, smul_smul, mul_left_comm α, ne_of_gt ha, timeSlice]) _ _ _ _ hk1 $ frequencyFactor_le_linear k hk1 _) $ le_of_eq_of_le _ $ mul_le_mul_of_nonneg_left (le_trans ch ?env) _) _
  any_goals positivity
  simp [abs_of_pos ha, D.m₀_unit, coordinateCost]
  ring_nf
  swap
  have := sg ((wordBound_evaluateRemainder hn hr S.H0_one_le BC.one_le_termCost hk hb (meanGradeField J t) (by simp [meanGrade, timeSlice]) $ wordBound_truncateFamily _ _ _ 6 _ z1 (by
        intro
        positivity) ?_).of_raw_eq (H := meanField J t k⁻¹) $ by
      simp [EulerPacketInitial.mean, meanGrade, hn, joinedTerminalPrimary, primaryProfile, timeSlice]) 0 0 coordinateCost 1 le_rfl $ by simp [frequencyFactor, coordinateCost]
  simp [tensorNorm, initialGraphField, t, mean_eq, fieldSum, timeSlice, (W _).mean_angle t, -initializedProfiles] at this ⊢
  grw [this, ← le_trans cm ?env]
  unfold meanCost
  ring_nf
  rfl
  swap
  apply le_of_eq_of_le _ $ le_of_abs_le $ eval_bound _ X hX
  simp [sourcePolynomial]
  rfl
  all_goals
    rintro (_ | i) hi
    apply (wordBound_of_zero (by simp) 6 _ _).mono_amplitude z1
    positivity
    rcases initialized_profile_budgets M hTime B hd ξ hs α L' _ _ wj wm BC h3 h2 hd1 ha h1 wp S (ofTimeProfile_growth ..) _ i.succ_pos with h
  apply ((h.mean.freeze_normalized t).mono_amplitude z1 _).mono_shift hr $ by positivity
  unfold meanShift highShift
  omega
  rotate_left
  apply ((h.high.freeze_normalized t).smul _).mono_amplitude z1
  rotate_left
  apply ((h.corrector.freeze_normalized t).smul _).mono_amplitude z1
  all_goals
    simp [abs_of_pos ha, ne_of_gt ha, highScale, (by simp [S, ofTimeProfile, e,t,Budget.fullProfile, EulerElapsedTimePathGluing.profile, join_left ⟨0, le_rfl, le_of_lt hτ⟩] : S.growth t = α)]
    apply le_trans $ mean_le_coarse S _ t
    simp [H0_pos S]

end EulerPacketTerminalDatum
-- Merged_ParentEulerChild


-- Merged_PacketInitialInput
namespace EulerPacketInitial

open EulerPacketInitialAmplitude

variable (I : PacketStageInput) {τ} (htau : 0 < τ) (ht : τ < I.parent.T)
  {F : SourceFrame I.data τ} {A : GeometryParameters F} (G : PhysicalGeometryData A)
  (ξ) {δ H : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hH : 0 < H)

abbrev joinedSize :=
  I.parameterSize τ⁻¹ (560*F.horizon^10/F.epsilon) δ ξ H

abbrev joinedSize_bounds := I.size_bounds ξ (inv_nonneg_of_nonneg htau.le)
  A.growth_constant_pos.le hd hH.le

include hd hd1 hH in
open EulerParentInitializedRadius EulerTransverseGevreyInverse EulerTransverseCoefficientGevrey EulerTransverseFixedSobolev EulerFixedEvolutionSobolev EulerPacketParentTransverseCosts in
theorem joined_primitives (hray : G.s₀⁻¹ ≤ I.data.frameBound) :
    ∃ (J : Budget I.data τ htau ht (I.history htau ht) (Fin 4) 6)
      (N : NormalBudget I.data 6 J.R)
      (M : EulerMeanPacketProvider.Budget I.meanData 6 J.R),
      let BC := joinedCoefficientBudget I.meanData rfl (I.history htau ht) N
      let X := joinedSize I (F := F) ξ (δ := δ) (H := H)
      RadiusPrimitives M J N BC δ ξ (profileEnvelope X) ∧
      (∀ t, G.amplitude δ H*J.fullProfile t ≤ profileEnvelope X) ∧
      ∀ x, F.sigma*x ≤ 2 →
        G.amplitude δ H ≤ constant*X^degree*exp (-x/8) := by
  let D := I.data
  rcases le_of_lt A.growth_constant_pos with hA
  rcases le_of_lt htau with hu
  have ht0 : τ ≤ D.T := le_of_lt ht
  let Tl := D.tail hu ht
  have e t := D.clamp_coe $ tailInclusion _ hu t
  rcases controlledGrowth Tl G (eq_add_of_sub_eq' rfl)
    (fun x t ↦ congrArg (D.M.field · x) $ e t)
    (fun x t ↦ congrArg (D.normal.field · x) $ e t) hd.le hH.le with ⟨g1,g2,g3,g4⟩
  rcases joinedSize_bounds I htau (A := A) ξ hd hH with ⟨hX,hKX,hTiX,hTiTotalX,hCpX,hLX,hdX,hxX,hh⟩
  let L := I.label
  have hT1 : D.T ≤ 1 := I.total_le_one
  rcases coefficientRadius_nonneg L.K with hR
  rcases frameAmplitude_nonneg L.K with hC
  rcases gradientAmplitude_nonneg L.K with hC1
  rcases physicalCost_nonneg L.K _ hA with hP0
  rcases L.grad with ⟨hb1,hb2,hb3⟩
  let D' := D.initial htau ht0
  rcases D'.frameLower_pos with hk
  have hih : _ ≤ gramInverseEnvelope (frameAmplitude L.K) :=
    le_of_le_of_eq (D'.frameLower_inv_le_of_frame ?_ ?_) $ by
      unfold gramInverseEnvelope
      ring
  let V :=
    have ht' := traceCost_le htau ?_ le_rfl
    have key : _ ∧ _ ∧ _ ∧ _ := ⟨show _ ∧ _ ≤ EulerPacketParentTransverseCosts.historyCost 6 τ _ _ _ (gradientAmplitude L.K) from ibc2 ?_ hR ?_ ?_ (show inverseCost τ (frameAmplitude L.K) (gradientAmplitude L.K) D'.frameLower ≤ _ by
      unfold inverseCost transportCeiling EulerPacketParentMeanCoercivity.inverseEnvelope at *
      dsimp
      grw [ht0.trans hT1, mul_one, ← add_assoc]
      gcongr) le_rfl, acc hR hC hC1 hk hih zero_le_one le_rfl, acc hR hC hC1 hk hih (traceCost_nonneg τ hu) ht', fwd3 hR hC hC1 6 _ (sub_nonneg_of_le ht0) ?_ hP0 ht'⟩
    Budget.mk (B := I.history htau ht) _ g1 g2 _ measurableSet_ball isOpen_ball subset_halfBall (by simp +contextual [le_of_lt]) _ _ _ (curvatureAmplitude _ _) _ _ (EulerPacketParentTransverseCosts.radius ..) hR hC hC1 ?_ hP0 ?_ hb1 hb2
      (coefficientCurvature_bound I.parent.frame_det I.parent.second_equation hR hC hC1 hb1 hb3 · $ initialInclusion ht0 ·)
      (by
        unfold EulerPacketParentTransverseCosts.radius blockCost
        nlinarith only [key])
      ?_ ?_
      (irb2 hR $ Tl.frameLower_inv_le_of_frame ?_ ?_)
      ?_ ?_ $
      propagator_bound_of_deformation Tl halfBall g1 hA hC g3 ?_ ?_
  use V.enlargeRadius (I.sharedRadius _) le_sup_left, I.sharedNormal _, I.sharedMean _
  intro BC X
  rcases inputEnvelope_bounds L.K_one hKX with ⟨hW,hX',hL,_,hP⟩
  rcases leaf_bounds _ $ le_trans zero_le_one L.K_one with ⟨-,hcr,hgK,hf,hh',_,_,_,hgram,hri,hi⟩
  rcases (profileEnvelope_bounds _ hX).1 with hE
  have hw := hE.trans' $ le_sourceRadiusEnvelope _ ?_
  rcases hP _ hA hCpX with hCp'
  rcases I.commonPrimitives BC hKX hTiTotalX hLX
    (by
      apply joined_radius_le
      all_goals first | positivity | linarith
      : V.R ≤ _) hri hdX hxX rfl rfl with hc
  have hr := le_trans hray $
    D.frameBound_le_of_frame hC ?_
  use ⟨hc.mono hE, by linarith, by linarith, le_trans hh' $ le_trans hL hw, le_trans hCp' hw⟩,
    fun t ↦ le_trans ?_ $
      profile_amplitude_le hX hd1 ?_ hh hC hc.linear_frame
  intro x hq
  have := constant_pos
  have := G.ray_scale_pos
  apply le_trans (ratio_bound_from_target_growth this G.Theta_pos _
    le_rfl G.geometryConclusion.target_growth).2
  gcongr ?_ * ?_
  trans 4*X*(1*X)*(1+sourceEnvelope X)
  rw [div_eq_mul_inv]
  gcongr
  apply le_trans _ hCpX
  rw [le_div_iff₀ A.epsilon_pos]
  nlinarith [A.horizon_lower, A.epsilon_small, one_le_pow₀ (n := 9) A.horizon_lower]
  linarith [hc.linear_frame]
  apply le_of_eq_of_le _ $ le_of_abs_le $ eval_bound _ X hX
  simp [polynomial, sourcePolynomial_eval, sq, mul_assoc]
  have := A.sigma_pos
  gcongr
  field_simp
  linarith
  positivity
  unfold Budget.fullProfile Budget.enlargeRadius EulerElapsedTimePathGluing.profile EulerElapsedTimePathGluing.join
  simp [repairJoin, V.initial_one]
  apply le_trans $ g4 _
  rw [div_eq_mul_inv]
  gcongr
  all_goals
    intros
    first
      | unfold EulerPacketParentTransverseCosts.radius
        nlinarith only [key]
      | try delta inverseCost formCost curvatureAmplitude forcingBlockAmplitude derivativeCost sobolevCoefficientAmplitude sobolevCoefficientRadius
        positivity
      | apply Parent.frame_det
      | apply zb hb1
      | linarith

end EulerPacketInitial
-- Merged_PacketInitialScaleSummability
namespace EulerPacketInitialScale
open Nat

variable (J) (hJ : 2 ≤ J)
variable (C c K p q N m X n) in
def meanMajorant  :=
  (supportScale J X n)⁻¹^m/(frequency J X n)^2*
    (K*(parameterEnvelope J C c p q X n)^N)

variable {J}
include hJ
theorem current_real_power_le_previous
     {X : ℝ} (hX : 1 ≤ X) (n p : ℕ)  a (hpa : (p : ℝ) ≤ a) :
    scaleSequence J X n/↑(J+n)^a ≤
      scaleSequence J X n/↑(J-1+n)^p := by
  gcongr
  linarith [sequence_one_le (le_of_succ_le hJ) hX n]
  apply pow_pos
  norm_cast
  omega
  grw [← hpa]
  norm_cast
  bound
  bound

variable {C : ℝ} (c) {K : ℝ} (hC : 0 < C)
include hC
theorem mean_summable (hK : 0 < K) (N m) {X : ℝ} (hX : 1 ≤ X) :
    Summable $ meanMajorant J C c K 20 1000 N m X := by
  refine .of_nonneg_of_le ?_ ?_ $ polynomial_source_scale_summable J 1 3 (by omega)
    (lt_of_lt_of_le zero_lt_one hX) (scaleSequence_succ J X)
    2 2 (m+N*c) (K*C^N) (20*N) (1000*N)
    (by norm_num) two_pos $ by positivity
  all_goals
    intro n
    unfold meanMajorant supportScale parameterEnvelope frequency
  positivity
  simp only [rpow_ofNat, neg_mul, two_mul, add_mul, mul_assoc, exp_add, exp_neg, exp_nat_mul, neg_div, inv_inv]
  grw [current_real_power_le_previous hJ hX n 3 _ $ by norm_num]
  ring_nf
  rfl

end EulerPacketInitialScale

-- Merged_PacketParameterEnvelope
/-! The source size used by the canonical packet solve is bounded by
one explicit polynomial-exponential envelope, including the base-sized
boundary coefficient and both reciprocal time intervals. -/

def EulerPacketParameterEnvelope.constant (Ctheta CB Cxi : ℝ)  := 8+1120*(2*Ctheta)^10+CB+Cxi
-- Merged_StaticCylinderField
namespace EulerStaticCylinder

/-! A genuine smooth spatial L² field, embedded as a time-independent,
angle-independent cylinder field. Tensor bounds give a fixed mixed Sobolev
word bound, and classical divergence zero gives the actual lifted constraint. -/

variable (T) (u : SmoothL2Field Space)

theorem embeddedOrbit_smooth : ContDiff ℝ ∞ (translate · (embedding u.toLp)) :=
  funext (embedding_translate · u.toLp) ▸ (embedding).contDiff.comp (u.translation_contDiff.comp contDiff_fst)

def field : Field T (u.field ·.2.1) :=
  .ofLifted (.const (Icc 0 T) $ embedding u.toLp)
    (constantPath_orbit_contDiff $ embeddedOrbit_smooth u)
    (fun _ z ↦ u z.1)
    (fun _ ↦ u.smooth.continuous.fst')
    (fun _ ↦ (lift_ae ..).trans $ Measure.quasiMeasurePreserving_fst.ae u.toLp_ae)
    $ by simp

theorem field_time (hT : 0 ≤ T) : TimeDerivative hT (field T u) $ Field.zero T :=
  fun _ ↦ hasDerivWithinAt_const ..

end EulerStaticCylinder

-- Merged_StaticEulerTime
set_option maxSynthPendingDepth 5
open EulerTimeRescaling EulerStaticCylinder EulerConstantCorrection

namespace EulerBaseDatum


variable (L i) (β : ℝ)
def potential x :=
  outerCutoff x*linearPotential L i x

theorem potential_smooth :
    ContDiff ℝ ∞ (potential L i) :=
  outerCutoff_contDiff.mul $ by
    unfold linearPotential
    fun_prop

def velocity := curl $ potential L

theorem velocity_support :
    tsupport (velocity L) ⊆ closedBall 0 2 :=
  tsupport_curl_subset _ isClosed_closedBall fun _ ↦ subset_trans tsupport_mul_subset_left outerCutoff_support

theorem velocity_odd x : velocity L (-x)= -velocity L x := by
  ext
  simp +unfoldPartialApp [velocity, partialDerivative, ← fderiv_neg_reflect, potential, outerCutoff_even, linearPotential]
  ring

def field : SmoothL2Field Space :=
  ⟨velocity L, contDiff_curl _ $ potential_smooth L, fun n ↦ ((contDiff_curl _ $ potential_smooth L).continuous_iteratedFDeriv natCastLeInftyPS).memLp_of_hasCompactSupport
    $ .iteratedFDeriv ((isCompact_closedBall 0 2).of_isClosed_subset (isClosed_tsupport _) $ velocity_support L) n⟩

def linear : CLEnd Space :=
  smulRight (EuclideanSpace.proj 1) $ EuclideanSpace.single 0 1+β • EuclideanSpace.single 2 1

@[simp] theorem linear_apply x :
    linear β x=x 1 • (.single 0 1+β • .single 2 1) := rfl

open EulerMeanBoundary

abbrev cutoffAmplitude := (9*(1+3/EulerGevreyCutoff.bumpMass)^2)^3


theorem velocity_sup_bound : HasSupBound (velocity L) (norm curlOperator*(36*cutoffAmplitude*norm L*256)) 1024 := by
  let B := (-1/3 : ℝ) • crossOperator
  let V x := outerCutoff x • B x (L x)
  have := outerCutoff_contDiff
  rcases contDiff_infty_iff_fderiv.1 $ show ContDiff ℝ ∞ V by fun_prop with ⟨hd, hf⟩
  have : HasSupBound V (36*cutoffAmplitude*norm L) 256 := by
    intro n x
    by_cases hx : x ∈ tsupport V
    have := outerCutoff_support $ tsupport_smul_subset_left _ _ hx
    have hl (A : CLEnd Space) k : abs ‖iteratedFDeriv ℝ k A x‖ ≤ 2*norm A*majorant 256 0 k := by
      rcases k with _ | _ | k
      all_goals simp_all [← norm_iteratedFDeriv_fderiv, funext fun y ↦ A.fderiv (x := y), majorant]
      any_goals positivity
      all_goals nlinarith [le_opNorm A x, norm_nonneg A]
    apply ((norm_iteratedFDeriv_smul_le outerCutoff_contDiff _ x natCastLeInftyPS).trans $ le_of_abs_le $ sequence_product_majorant 256 cutoffAmplitude _ _ _ _ 0 0 _ (by simpa using outerCutoff_gevrey · x) ((abs_norm _).trans_le $ (norm_iteratedFDeriv_le_of_bilinear_of_le_one B contDiff_id L.contDiff x le_top $ opNorm_le_bound _ zero_le_one fun a ↦ by
        simp [B, norm_smul]
        linarith [crossLeft_norm_le a, norm_nonneg a]).trans $ le_of_abs_le $ sequence_product_majorant 256 _ _ ?_ ?_ ?_ 0 0 _ (hl 1) (hl L) ·) n).trans_eq
    unfold majorant
    simp
    ring_nf
    any_goals positivity
    fun_prop
    simp [image_eq_zero_of_notMem_tsupport (hx $ tsupport_iteratedFDeriv_subset n ·)]
    positivity
  intro n x
  grw [show velocity L = curlOperator ∘ fderiv ℝ V by
    ext1 x
    simp [velocity, vectorCurl, ← vectorCurl_eq_matrix x $ hd x]
    congr
    ext i x
    fin_cases i
    all_goals simp [V,B,crossLeft_apply,cross,cross_apply,potential,linearPotential], norm_iteratedFDeriv_comp_left _ hf.contDiffAt natCastLeInftyPS, this.derivative _ _ n x]
  ring_nf
  rfl
  all_goals positivity

end EulerBaseDatum
namespace EulerConstantEuler

def inclusion : ℝ × Space →L[ℝ] ℝ × LiftTangent :=
  prodMap (.id ℝ ℝ) $ inl ..

variable {T} {hT : 0 < T} {F R}
  (S : ExactLiftedPacket hT (data F R)) (q : ℝ × Space) (t)

def velocity : Space := S.rawVelocity (q.1,(q.2,0))
def pressure := S.rawGraphPotential 1 q
def force := S.rawPressure (q.1,(q.2,0))

variable {t} in
theorem velocity_hasFDerivAt (ht : t ∈ Ioo 0 T) x :
    HasFDerivAt (velocity S)
      ((fderiv ℝ S.rawVelocity (t,(x,0))).comp inclusion) (t,x) :=
  (S.rawVelocity_hasFDerivAt t ht _).differentiableAt.hasFDerivAt.comp (t,x) inclusion.hasFDerivAt







theorem pressure_gradient x :
    gradient (fun y ↦ pressure S (t,y)) x=force S (t,x) :=
  (S.graphPotential_gradient 1 (one_mul 1) (projIcc _ _ hT.le t) x).trans $ by
    simp [data, force, cylinderGraph]
    rfl

end EulerConstantEuler
namespace EulerSmallCorrection
def growth := energyConstant 0 0 1 1 pressureBound 1 1 0 0 1


def initialRadius (R : ℝ)  := 1/(2*(R+1))

theorem initialRadius_pos R (hR : 0 ≤ R) : 0 < initialRadius R := by
  unfold initialRadius
  positivity

theorem initialRadius_mul R (hR : 0 ≤ R) : initialRadius R*R ≤ 1/2 := by
  unfold initialRadius
  field_simp
  linarith

def residualCost C R := 1+108*productBlockConstant*C^2*R

abbrev SmallScale C R e :=
  0 < e ∧ e ≤ 1 ∧ 2*e*C ≤ 1 ∧ 12*e*C*R ≤ 1 ∧
  2*growth*(8*e*C+e) ≤ initialRadius R/2 ∧
  2*(e^2*residualCost C R)*exp (3*growth) ≤ e/2

theorem exists_scale C R (hR : 0 ≤ R) :
    ∃ e, SmallScale C R e := by
  have near (f : ℝ → ℝ) a (ha : f 0 < a := by simp_all [initialRadius_pos]) (hf : Continuous f := by fun_prop) :
      ∀ᶠ e in 𝓝[>] 0, f e ≤ a :=
    hf.continuousWithinAt.eventually_le_const ha
  refine (eventually_mem_nhdsWithin.and $ (near _ 1).and $ (near _ 1).and $ (near _ 1).and $ (near _ _).and ?_).exists
  filter_upwards [self_mem_nhdsWithin, near (4*exp (3*growth)*residualCost C R*·) 1] with e he h5
  nlinarith [he.out]

def scale C R hR := (exists_scale C R hR).choose

def scaleRadius (C R e : ℝ) : IccPath 1 ℝ :=
  .mk fun t ↦ initialRadius R-2*growth*(8*e*C+e)*t


variable {T raw} (G : Field T raw)

def residual ε := (G.smul ε).spatialTransport $ G.smul ε

def input ε :=
  data (G.smul ε).toFieldTower (residual G ε).toFieldTower

section
open Field
theorem zero_tower q t :
    (zero T).toFieldTower.realization q t=0 :=
  value_injective $ toFieldTower_value ..

variable {G}
def approximationResidual (hT : 0 < T) ε
    (hstatic : TimeDerivative hT.le G $ zero T) :
    ApproximationResidual hT (input G ε) where
  pressure := (zero T).toFieldTower
  gradient _ := zero_mem _
  equation q hq t ht := by
    set g := smul G ε
    apply ((g.toFieldTower_hasDerivWithinAt (zero T) _ (hstatic · |>.const_smul ε |>.congr_deriv $ smul_zero ε) q ⟨t, Ioo_subset_Icc_self ht⟩).hasDerivAt $ Icc_mem_nhds ht.1 ht.2).congr_deriv
    simp [zero_tower, eq_sub_iff_add_eq]
    apply value_injective
    apply Lp.ext
    filter_upwards [nonlinearity_value_ae .., advectionPath_ae g.orbit g.orbit _] with x hn hr
    rw [hn]
    simp [pointNonlinearity,input,data,tower,EulerConstantCorrection.coefficient,transportDirection]
    exact symm hr
end
theorem parityData (hodd : JointOdd T raw) ε : ParityData (input G ε) := by
  rcases hodd.smul ε with h
  constructor
  all_goals intros
  rfl
  rfl
  exact symm neg_zero
  all_goals apply neg_eq_iff_eq_neg.2 $ Field.reflectionOdd_of_raw ..
  assumption
  simp only [JointOdd, (G.smul ε).raw_fderiv_even_of_odd h, h, ← map_neg]
  simp
open EulerCorrectionEnergyData EulerSobolevDriftNorm EulerSobolevTransport
variable (G : Field 1 raw) {C R} (hG : G.WordBound 6 R C 0) (hC : 0 ≤ C) (hR : 0 ≤ R) (e) (hs : SmallScale C R e)
open EulerCoefficientJetPressureBounds EulerH6Pressure Finset Field in
def budget (hdiv : ∀ t, G t ∈ divergenceFreeSpace 1 0) :
    Budget zero_lt_one $ input G e := by
  refine ⟨metricBudget zero_le_one _ _, scaleRadius C R e, growth, e, initialRadius R,
    fun q hq ↦ by
      have he := hs.1
      have h := hs.2.2
      have hc := mul_nonneg he.le hC
      have := productBlockConstant_nonneg
      have : 0 < growth := by
        apply energyConstant_pos
        all_goals linarith [pressureBound_one_le]
      have hp t : 0 < scaleRadius C R e t := sub_pos_of_lt $ by nlinarith [t.2.1, t.2.2, h.2.2.1, initialRadius_pos R hR]
      have hm t : scaleRadius C R e t*R ≤ 1/2 := by
        grw [← initialRadius_mul R hR]
        gcongr
        apply sub_le_self
        positivity [t.2.1]
      have hw := abs_of_pos he ▸ hG.smul e
      have h2 t := hw.toFieldTower_weightedNorm_le_two hR hc (q+3) (q-4) (by omega) (hp t) (hm t) t
      refine ⟨0, pressureBound, 1, 1, 1, 0, 0, e^2*residualCost C R, le_rfl, pressureBound_one_le, zero_le_one, zero_le_one, zero_le_one, le_rfl, le_rfl,
      by unfold residualCost
         positivity, hp,
      ?_, ?_,
      by simp, ?_, ?_,
      fun t ↦ le_trans (h2 t) $ by linarith [h.1],
      fun t ↦ le_trans (hw.toFieldTower_weightedDerivativeNorm_le_twelve hR hc _ _ (by omega) (hp t) (hm t) t) $ by linarith [h.2.1],
      ?_, ?_,
      fun t ↦ le_trans (wsum_le (hp t) fun n hn ↦ toFieldTower_blockNorm_le (by omega) t $ hw.spatialTransport hw hR hc hc n) $ by
        simp_rw [zero_add, weight_majorant_one, ← mul_sum]
        grw [square_geometric_le_twelve _ (by positivity [hp t]) (hm t)]
        unfold residualCost
        nlinarith, 8*e*C, by positivity, fun t ↦ le_trans (weightedDriftNorm_velocityMap_le 6 _ _ (hp t) _ (velocityComponents_norm 1 0 abs_one.le $ by simp) _) $ le_of_le_of_eq (mul_le_mul_of_nonneg_left (h2 t) zero_le_four) $ by ring⟩
      all_goals unfold input data tower
      all_goals try
        intro
        apply le_trans (pressureConstant_le _ _ 1 zero_lt_one zero_le_one) $ le_trans (by norm_num [pressureCost, productCost]) $ pow_le_pow_right₀ _ (by norm_num : 128 ≤ 729)
      all_goals simp +contextual [coefficient_restrict_level, EulerH6Pressure.coefficientBlock, jet_boundLevel, ite_le_one, weightedCoefficient, Nat.one_le_iff_ne_zero], by
    open MetricBudget in norm_num [combinedConstant, metricBudget, growth0, growth1, MetricBudget.multiplier, growthBudgetBase, growthBudgetSlope, growth],
    hs.1, hs.2.1, initialRadius_pos R hR, ?_, ?_, ?_, by
      intros
      rfl, (Submodule.smul_mem _ e $ hdiv ·)⟩
  all_goals
    intros
    simp [hs.2.2.2.2]
end EulerSmallCorrection
namespace EulerStaticEuler
open EulerConstantEuler EulerSmallCorrection EulerBaseDatum

abbrev seed β := field $ linear β


variable {β : ℝ} (hbeta : abs β ≤ 1)
def mixedRadius := sobolevCoefficientRadius (Fin 4) 1024
def mixedAmplitude := √period*sobolevCoefficientAmplitude (Fin 4) 6 1024 (norm curlOperator*(72*cutoffAmplitude*256)*(volume $ closedBall (0 : Space) 2).toReal^(1/2 : ℝ))

theorem mixedRadius_nonneg : 0 ≤ mixedRadius :=
  sobolevCoefficientRadius_nonneg _ $ by norm_num

theorem mixedAmplitude_nonneg : 0 ≤ mixedAmplitude := by
  unfold mixedAmplitude sobolevCoefficientAmplitude sobolevCoefficientRadius
  positivity

def amplitude := scale mixedAmplitude mixedRadius mixedRadius_nonneg

theorem amplitude_pos : 0 < amplitude :=
  (exists_scale _ _ mixedRadius_nonneg).choose_spec.1

def graphField (A : FieldTower 1) (a : ℝ) t :=
  SmoothL2Field.mapField (a • ContinuousLinearMap.id ℝ Space)
    $ A.zeroGraphField $ timeMap amplitude amplitude_pos t

abbrev seedLift β := field 1 (seed β)

include hbeta in
open ContinuousMultilinearMap EulerMeanBoundary EulerMetricHeatEnergy SmoothL2Field PiLp in
theorem seedLift_bound :
    (seedLift β).WordBound 6 mixedRadius mixedAmplitude 0 := by
  let u := seed β
  have := u.translation_contDiff
  intro n
  apply (constantPath_block_le (hY := embeddedOrbit_smooth u) ..).trans
  simp [embedding_translate]
  apply (block_comp_clm_le _ n 0).trans
  rw [mixedAmplitude, mul_assoc]
  gcongr
  apply block_nonneg
  exact embedding_norm
  apply (le_mul_of_one_le_left (block_nonneg ..) $ one_le_pow₀ one_le_two).trans $ coefficientBlock_of_tensor_bound
      (standardDirection_norm · ▸ le_rfl) _ (Rc := 1024) _ _ _ n 0
  any_goals positivity
  any_goals fun_prop
  intro n a
  rcases (u.integrable n).aestronglyMeasurable with hm
  erw [iteratedFDeriv_comp_right (fst ..) this a natCastLeInftyPS]
  grw [norm_compContinuousLinearMap_le, u.norm_iteratedFDeriv_translation_le, norm_jetLp, toReal_eLpNorm hm, lpNorm_le_bound_volume hm measure_closedBall_lt_top.ne
    _ _ (velocity_sup_bound _ n)
    (fun x ↦ not_imp_comm.1 (velocity_support _ $ support_iteratedFDeriv_subset n ·)) 2, opNorm_le_bound (linear β) zero_le_two fun x ↦ by
    grw [linear_apply, norm_smul, mul_comm, norm_add_le]
    gcongr
    simp [norm_smul]
    linarith
    apply norm_apply_le]
  norm_num [majorant]
  linarith
  positivity

def inputData β := input (seedLift β) amplitude

def correctionBudget :
    Budget zero_lt_one $ inputData β :=
  budget _ (seedLift_bound hbeta)
    mixedAmplitude_nonneg mixedRadius_nonneg amplitude (exists_scale _ _ mixedRadius_nonneg).choose_spec
    fun _ ↦ open EulerMeanCylinderSolenoidal EulerCylinderClassicalSolenoidal in
      let u := seed β
      mem_of_classical 1 0 _ ((lift_ae _).trans $ Measure.quasiMeasurePreserving_fst.ae u.toLp_ae) (fun _ ↦ u.smooth.comp $ by fun_prop) $ lift_classical_divergence 1 0 _ u.smooth $ divergence_curl _ $ potential_smooth _

def exactPacket  :=
  exactPacketOfResidual (correctionBudget hbeta)
    $ approximationResidual one_pos
      amplitude $ field_time _ _ zero_le_one

def velocityCoefficient :=
  coefficient amplitude amplitude_pos
    $ (exactPacket hbeta).velocity.zeroGraphCoefficient

def derivativeCoefficient :=
  EulerTimeRescaling.derivativeCoefficient amplitude amplitude_pos
    $ (correctionBudget hbeta).timeDerivativeTower.zeroGraphCoefficient

def localVelocity :=
  EulerTimeRescaling.velocity amplitude
    $ velocity $ exactPacket hbeta

theorem unit_initial x :
    velocity (exactPacket hbeta) (0,x) =
      amplitude • seed β x := by
  simpa [← projIcc_left] using! (congrArg _ $ eq_of_sub_eq_zero $ (exactPacket hbeta).zero_initial_correction 3).trans $ Field.toFieldTower_pointField_raw ..

open EulerGevreyCorrectionSourceBounds
def retainedRadius := initialRadius mixedRadius/4

def baseErrorFactor := metricAmplification 1/2

theorem retainedRadius_pos : 0 < retainedRadius :=
  div_pos (initialRadius_pos _ mixedRadius_nonneg) four_pos

theorem baseErrorFactor_nonneg : 0 ≤ baseErrorFactor := by
  unfold baseErrorFactor
  positivity [metricAmplification_one_le one_pos]

def staticPressureCost := 2*pressureBound*sourceBound 1 1 0 0 1 baseErrorFactor
    (8/initialRadius mixedRadius*baseErrorFactor)

theorem staticPressureCost_nonneg : 0 ≤ staticPressureCost := by
  unfold staticPressureCost sourceBound
  positivity [baseErrorFactor_nonneg, initialRadius_pos _ mixedRadius_nonneg, EulerH6Nonlinear.productConstant_nonneg 3, pressureBound_one_le]


def coverRadius := norm coordinateEquiv.symm.toContinuousLinearMap*retainedRadius⁻¹

def outputRadius := 1+4*coverRadius

theorem coverRadius_nonneg : 0 ≤ coverRadius := by
  unfold coverRadius
  positivity [retainedRadius_pos]

theorem outputRadius_pos : 0 < outputRadius := by
  unfold outputRadius
  positivity [coverRadius_nonneg]

def graphCost :=
  1+sobolevEmbeddingConstant 3+sqrt (2/period+2*period)*(1+coverRadius)

def outputVelocitySize :=
  graphCost*(2*mixedAmplitude+baseErrorFactor)

def outputAccelerationSize :=
  amplitude⁻¹*graphCost*staticPressureCost

theorem outputVelocitySize_nonneg :
    0 ≤ outputVelocitySize := by
  unfold outputVelocitySize graphCost
  positivity [sobolevEmbeddingConstant_nonneg 3, coverRadius_nonneg, mixedAmplitude_nonneg, baseErrorFactor_nonneg]



def _root_.EulerBaseDatum.solutionTime  :=
  min amplitude $ 1/(8*(1+outputVelocitySize*outputRadius))




theorem solutionTime_pos : 0 < solutionTime :=
  lt_min amplitude_pos $ by positivity [outputVelocitySize_nonneg,outputRadius_pos]

theorem baseTime_le : solutionTime ≤ amplitude := min_le_left _ _

def jetLabelCost T C V M :=
  1+sobolevCoefficientAmplitude (Fin 3) 6 V (T*C)+
    sobolevCoefficientAmplitude (Fin 3) 6 V C+
    sobolevCoefficientAmplitude (Fin 3) 6 V M+2*sobolevCoefficientRadius (Fin 3) V

def _root_.EulerBaseDatum.solutionLabelConstant :=
  jetLabelCost solutionTime outputVelocitySize
    (flowRadius outputVelocitySize outputRadius solutionTime outputRadius)
    outputAccelerationSize

variable (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
/-- Use one restricted flow for the particle map and the seed label bounds. -/
def _root_.EulerBaseDatum.solutionState :
    Σ A : Parent, SmoothState A := by
  open SmoothL2Field SmoothTimeField EulerCylinderMeasureDescent EulerLpParameterIntegral EulerChildParticleTime ParticleInverse ContinuousMap ContinuousMultilinearMap EulerCylinderSmoothOrbit in
  let z := exactPacket hbeta
  let c := amplitude⁻¹
  let inc := initialInclusion baseTime_le
  let u := (velocityCoefficient hbeta).compTime inc
  refine (fun hT hB hR hs _ _ _ _ ↦ ?_) solutionTime_pos.le outputVelocitySize_nonneg outputRadius_pos amplitude_pos mixedAmplitude_nonneg
    baseErrorFactor_nonneg coverRadius_nonneg (sobolevEmbeddingConstant_nonneg 3)
  have hsmall : outputVelocitySize*outputRadius*solutionTime ≤ 1/8 := by
    linarith [(le_div_iff₀ (by positivity)).1 $ show solutionTime ≤ _ from min_le_right _ _]
  let B := correctionBudget hbeta
  have hw n t : _ ≤ amplitude*(2*mixedAmplitude+baseErrorFactor) :=
    le_trans (weightedNorm_add_le 6 n le_rfl retainedRadius retainedRadius_pos _ _) $ (add_le_add ((abs_of_pos hs ▸ (seedLift_bound hbeta).smul amplitude).toFieldTower_weightedNorm_le_two mixedRadius_nonneg
    (by positivity) _ n le_rfl retainedRadius_pos (by
      unfold retainedRadius
      linarith [initialRadius_mul _ mixedRadius_nonneg]) t) $ show _ ≤ metricAmplification 1*(amplitude/2) from B.fieldTower_reducedNorm _ n le_rfl t).trans_eq $ by
    unfold baseErrorFactor
    ring
  have hb n : ‖u.jet n‖ ≤ outputVelocitySize*outputRadius^n*n.factorial^2 := by
    grw [compTime_jet_norm, velocityCoefficient, EulerTimeRescaling.coefficient, map_jet_norm_le, norm_smul_le, norm_id_le, norm_inv, norm_of_nonneg hs.le, compTime_jet_norm, mul_one, inv_mul_le_iff₀ hs]
    refine (norm_le _ $ by positivity).2 fun t ↦ BoundedContinuousFunction.norm_le_of_nonempty.2 fun x ↦ le_trans (norm_compContinuousLinearMap_le _ _) ?_
    simp [norm_inl]
    refine z.velocity.toSmoothTimeField.jet_eq .. ▸ le_trans (coverField_tensor_norm_le n (FieldTower.pointField_smooth _ t) _) ?_
    grw [z.velocity.pointField_wordSum_le_block _ le_rfl $ block_le_weighted le_rfl retainedRadius_pos $ hw n t, ← show coverRadius ≤ outputRadius by unfold outputRadius; linarith]
    unfold coverRadius outputVelocitySize graphCost
    rw [← sub_nonneg]
    ring_nf
    positivity [retainedRadius_pos]
    norm_num
  have hg {A a} t x : a • A.rawField zero_le_one (c*inc t,(x,0)) = (graphField A a $ inc t).field x :=
    (show timeMap amplitude hs (inc t) = c*inc t from div_eq_inv_mul ..) ▸ by simp [rawField, graphField]
  have hv {t} : ⇑(u.field t) = c • _ := funext fun x ↦
    (congrArg (c • ·) $ zeroGraphCoefficient_apply ..).trans $ symm $ hg t x
  have hd t x : divergence (u.field t) x=0 := by
    rw [hv, divergence, fderiv_const_smul_field]
    simp
    right
    rcases z.velocity.pointField_smooth $ projIcc 0 1 zero_le_one $ c*inc t with hg
    erw [← divergence, divergence_eq_coordinate_sum, fderiv_comp x ((coverField_contDiff hg).differentiable nofun _) (inl ..).differentiableAt, coverField_fderiv]
    simpa [coordinateDirection] using! EulerClassicalDivergence.divergenceFree_classical_divergence_zero 1 0 _ (z.divergence _) _ (z.velocity.pointField_ae _) hg _
  let F := flowData hT u
  let d := displacementCoefficient hT hB hR hsmall hb
  let v := EulerSmoothBanachFlow.velocityCoefficient hT hB hR hsmall hb
  have hF t : (fun x ↦ x+d.field t x) = F.forward t := funext (add_sub_cancel · _)
  let A : Parent := ⟨solutionTime, solutionTime_pos, ell, hell, hell1, d, v, accelerationCoefficient hT hB hR hsmall hb $ (derivativeCoefficient hbeta).compTime inc, by apply displacementCoefficient_time,
    by
      apply velocityCoefficient_time
      apply TimeDerivative.restrictInitial
      intro t x
      apply ((((((correctionBudget hbeta).packetCoefficient_timeDerivative _ _ $ (field_time 1 (seed β) zero_le_one).smul amplitude).precompLinear (inl ..) (timeMap amplitude amplitude_pos t) x).scomp t.1 ((hasDerivWithinAt_id _ _).div_const amplitude) (timeMap amplitude amplitude_pos ⟨·, ·⟩ |>.2)).const_smul amplitude⁻¹).congr_of_mem _ t.2).congr_deriv
      show _ • _ • (_ + _ : Space) = _
      simp [smul_smul, ← pow_two, derivativeCoefficient, EulerTimeRescaling.derivativeCoefficient, Field.toSmoothTimeField_apply]
      positivity
      intro r hr
      simp [velocityCoefficient, EulerTimeRescaling.coefficient, SmoothTimeField.realField, extendPath, projIcc_of_mem, hr, unitInterval.div_mem hr.1 amplitude_pos.le hr.2]
      exact congrArg _ $ symm $ Budget.packetCoefficient_eq_corrected _ _ rfl _ _,
    fun x ↦ sub_eq_zero.2 $ by simp,
    by
      intros
      rw [operatorMatrix_det, ← (displaced_hasFDerivAt ..).fderiv, hF, forward_det_one _ _ _ hd]⟩
  have hApos t : A.position t = _ := hF t
  have hsc {t} (ht : t ∈ Ioo 0 solutionTime) : c*t ∈ Ioo 0 1 :=
    ⟨by positivity [ht.1], (inv_mul_lt_one₀ hs).2 $ ht.2.trans_le baseTime_le⟩
  let E : Evolution A := ⟨ofFlow (fun _ ↦ id) (fun _ ↦ id)
      hApos (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) continuous_snd,
    localVelocity hbeta, pressure amplitude $ pressure z, fun t x ↦ c^2 • force z $ coordinates amplitude (t,x), by
      have := pointField_joint_continuous z.pressure
      have := coveringMap_isOpenQuotient.continuous
      unfold EulerConstantEuler.force ExactLiftedPacket.rawPressure rawField
      fun_prop,
    fun t x ↦ congrFun hv _,
    fun t ht x ↦
      ((velocity_hasFDerivAt z (hsc ht) x).differentiableAt.comp
        (t,x) (coordinates amplitude).differentiableAt).const_smul c,
    fun t x ↦
      ((z.graphPotential_smooth 1 (one_mul _) $ projIcc _ _ zero_le_one $ c*t).differentiable nofun x).const_mul _,
    fun t x ↦ by simpa [EulerTimeRescaling.pressure, -inv_pow] using (scale_gradient (b := 1) _ x).trans $ congrArg _ $ pressure_gradient ..,
    fun t ht x ↦ momentumResidual_zero (by simp) (one_mul _)
      (velocity_hasFDerivAt z (hsc ht) x).differentiableAt $ by simpa [momentumResidual, (velocity_hasFDerivAt (exactPacket hbeta) (t := amplitude⁻¹*t) (hsc ht) x).fderiv,pressure_gradient z,inputData,input,data,tower,EulerConstantCorrection.coefficient,transportDirection, ← map_add] using! z.raw_normalized_equation _ (hsc ht) _⟩
  have hgc {A a} n : Continuous fun t ↦ jetLp (graphField A a (inc t)) n :=
    continuous_jetLp_mapField _ _ (zeroGraphField_jetLp_continuous A · |>.comp $ by fun_prop) n
  let D : SobolevData E := ⟨fun t ↦ graphField z.velocity c $ inc t, fun t ↦ graphField z.pressure (c^2) $ inc t,
    hg, hg, hgc, hgc⟩
  let V := flowRadius outputVelocitySize outputRadius solutionTime outputRadius
  have hM : 0 ≤ outputAccelerationSize := mul_nonneg (by
    unfold graphCost
    positivity) staticPressureCost_nonneg
  have hV : 0 ≤ V := by
    unfold V flowRadius
    positivity
  let compose (t : Icc 0 solutionTime) (W : SmoothL2Field Space) C hC hw :=
    composeField (F.forward t) (forward_contDiff ..)
      (forward_measurePreserving _ _ _ hd ..) _ _
      (by positivity) (by positivity)
      (forward_positive_bound solutionTime hT u outputVelocitySize outputRadius hB hR hsmall hb · · t)
      W C outputRadius hC hR.le hw
  have hsg F a (ha : 0 ≤ a) M (hM : 0 ≤ M)
      (h : ∀ n t, weightedNorm 6 n retainedRadius (realization F (n+6) t) ≤ M) t :
      HasJetBound (graphField F a t) (a*graphCost*M) outputRadius :=
    fun n ↦ by
      unfold graphField
      grw [norm_jetLp_map_le, norm_smul_le, norm_id_le, norm_of_nonneg ha, (norm_jetLp (zeroGraphField F _) n).trans_le (graph_Lp_bound _ (congrArg (pointField F _) $ coveringMap_deck · ·) (smooth F.toSmoothTimeField _) 1 0 M coverRadius hM coverRadius_nonneg (And.imp_right (·.trans_eq $ by
        unfold coverRadius
        ring) $ coverTensor_le_block $ block_le_weighted le_rfl retainedRadius_pos $ h · _) n).2]
      simp [graphFactor]
      grw [show 4*coverRadius ≤ outputRadius by unfold outputRadius; linarith]
      unfold graphCost
      rw [← sub_nonneg]
      ring_nf
      positivity
  let Z t := compose t (D.velocity t) outputVelocitySize hB $ by
    convert hsg z.velocity c (by positivity) _ (by positivity)
      hw _ using 1
    simp only [c, outputVelocitySize]
    field_simp
  let W t := compose t
    (mapField (-.id ℝ Space) (D.force t)) outputAccelerationSize hM
    fun n ↦ by
      grw [norm_jetLp_map_le, norm_neg, norm_id_le, hsg z.pressure _ (sq_nonneg _) _
        (mul_nonneg staticPressureCost_nonneg hs.le) (fun n t ↦ le_of_eq_of_le (congrArg _ $ add_eq_right.2 $ zero_tower ..) $ (reducedNorm_delta B (n+6) le_add_self n (by omega) _ le_rfl t).1) _ n]
      simp only [c, outputAccelerationSize]
      field_simp
      rfl
  have hZ t x : (Z t).field x = _ :=
    D.velocity_match t _ ▸ symm (hApos t ▸ E.velocity_match t x)
  have hD n t :
      let j := iteratedFDeriv ℝ n $ d.field t
      MemLp j 2 volume ∧ (eLpNorm j 2 volume).toReal ≤ solutionTime*(outputVelocitySize*V^n*n.factorial^2) :=
    (funext fun x ↦ show iteratedFDeriv ℝ n (d.field t) x = ∫ s in 0..t, v.jet n (projIcc 0 solutionTime hT s) x by
      rw [← jet_eq]
      change displacementJetPath solutionTime hT u n x t = _
      rw [displacementJetPath_integral]
      simp [extendPath, realIntegral, velocityJetPath_apply, jet_eq, v, funext (velocityCoefficient_apply hT hB hR hsmall hb _), velocityFamily, superposition]) ▸
    (intervalIntegral_memLp_and_bound t t.2.1
      volume (fun p ↦ v.jet n (projIcc 0 solutionTime hT p.1) p.2) (by fun_prop) _ (by positivity) $
      .of_forall fun s ↦ by
        simp only [jet_eq]
        exact funext (hZ _) ▸ ⟨integrable .., norm_jetLp (Z _) n ▸ composeField_bound ..⟩).imp_right (·.trans $ mul_le_mul_of_nonneg_right t.2.2 $ by positivity)
  let D0 t : SmoothL2Field Space :=
    ⟨d.field t,smooth d t,(hD · t |>.1)⟩
  have hd := mul_nonneg hT hB
  have hA {C} := sobolevCoefficientAmplitude_nonneg (ι := Fin 3) 6 _ C hV
  have := sobolevCoefficientRadius_nonneg (ι := Fin 3) _ hV
  have key := classicalBlockSize_of_jet_bound direction (by simp [direction]) 6 (V := Space)
  refine ⟨A,E,D,⟨jetLabelCost solutionTime outputVelocitySize V outputAccelerationSize,?_,D0,Z,W,by
        intros
        rfl,hZ,by
        intros
        rw [E.acceleration_match, hApos, D.force_match]
        rfl,
      fun t n ↦ le_trans (key (D0 t) _ hd hV (fun n ↦ (norm_jetLp _ n).trans_le $ (hD n t).2.trans_eq $ by ring) n) ?_,
      fun t n ↦ le_trans (key _ _ hB hV (by apply composeField_bound) n) ?_,
      fun t n ↦ le_trans (key _ _ hM hV (by apply composeField_bound) n) ?_⟩,fun t x ↦ neg_sub' _ x ▸ congrArg (· - -x) (forward_odd solutionTime hT u (fun t x ↦ by
      rcases parityData (seedLift β) (fun _ x _ ↦ velocity_odd _ x) amplitude with E
      simpa [hv, rawField, coveringMap] using congrArg (c • ·) $ continuous_representative_odd (by
        erw [map_add, neg_add, E.approximation, Budget.fieldTower_odd _ E]
        rfl) (z.velocity.pointField_joint_continuous.uncurry_left _) (z.velocity.pointField_ae _) (x,0)) t x)⟩
  all_goals try
    rw [pow_succ' _ n]
    gcongr
  all_goals
    unfold jetLabelCost
    linarith [hA hd, hA hB, hA hM]

end EulerStaticEuler
-- Merged_PacketStageChoice
section

/-! The literal seed and the time-zero amplification use the same forward
packet choice: one correction and flow produce the smooth child and its bounds. -/

/-! Concrete support, transverse coordinate and short-time source
budgets for the first packet over the compact base Euler solution. -/


theorem EulerBaseEulerGuards.source_normal_initial {G : Parent}
  m hm (R : LIsomEquiv U $ referencePlane m) S (hS : IsCompact S) x :
    (G.transverseData hm R hS).normal.field G.zeroTime x=m := by
  change adjoint _ m=m
  apply ext_inner_right ℝ
  intro
  erw [adjoint_inner_left, G.inverse_initial]

namespace EulerBaseDatum



def firstNormal : Space := .single 0 1

theorem firstNormal_unit : norm firstNormal=1 := by simp [firstNormal]

abbrev FirstPlane := referencePlane firstNormal

def firstFrame : LIsomEquiv FirstPlane (referencePlane firstNormal) := .refl ℝ _

def firstCoordinate : FirstPlane := ⟨.single 1 1,by
  simp [firstNormal, Submodule.mem_orthogonal_singleton_iff_inner_right, inner]⟩

theorem firstCoordinate_norm : norm firstCoordinate=1 := by
  simp [firstCoordinate]

def initialCoefficientCost :=
  27*(frameAmplitude solutionLabelConstant)^2*gradientAmplitude solutionLabelConstant

theorem initialCoefficientCost_nonneg : 0 ≤ initialCoefficientCost := by
  unfold initialCoefficientCost
  positivity [gradientAmplitude_nonneg solutionLabelConstant]

theorem initialSignRate_nonneg :
    0 ≤ firstSignRate initialCoefficientCost initialCoefficientCost := by
  unfold firstSignRate
  positivity [initialCoefficientCost_nonneg]

def initialTime :=
  min solutionTime $ min 1 (1/(4*(1+initialCoefficientCost+
    firstSignRate initialCoefficientCost initialCoefficientCost)))

theorem initialTime_pos : 0 < initialTime := by
  unfold initialTime
  positivity [EulerStaticEuler.solutionTime_pos,initialCoefficientCost_nonneg,initialSignRate_nonneg]

theorem initialTime_small :
    initialCoefficientCost*initialTime ≤ 1/4 ∧
    firstSignRate initialCoefficientCost initialCoefficientCost*initialTime ≤ 1/4 := by
  have := initialCoefficientCost_nonneg
  have := initialSignRate_nonneg
  have h : initialTime ≤ _ := min_le_of_right_le $ min_le_right _ _
  field_simp at h
  constructor
  all_goals nlinarith

end EulerBaseDatum

namespace EulerParentPacketFrames

open EulerPacketForwardRadius EulerPacketInitializedOutputCost EulerPacketForwardFactorization

section


def packetData (I : PacketStageInput) {k} (hk : UniversalFrequency k)
    {z r} (V : Field I.parent.T z) (R : Field I.parent.T r) :=
  correctionDataOfFields I.data k⁻¹ (by simpa [abs_of_pos hk.pos] using inv_le_one_of_one_le₀ hk.one_le) V R

/-- The primary field and correction data needed to build a child from either source branch. -/
structure PacketModel (I : PacketStageInput) {k} (hk : UniversalFrequency k)
    (_xi : Space → I.Coordinate) (δ _alpha : ℝ) where
  delta_pos : 0 < δ
  rawApproximation : VectorField
  rawRemainder : VectorField
  approximation : Field I.parent.T rawApproximation
  remainder : Field I.parent.T rawRemainder
  residual : ApproximationResidual I.parent.T_pos $ packetData I hk approximation remainder
  initial : SmoothL2Field Space
  initial_eq (Q : Budget I.parent.T_pos $ packetData I hk approximation remainder) :
    scale I.parent.ell (packetPhysicalVelocity I.data Q residual k I.parent.zeroTime id) = initial.field
  initial_support : tsupport initial.field ⊆ closedBall 0 2

namespace PacketModel

variable {I : PacketStageInput} {k} {hk : UniversalFrequency k} {ξ δ α}

abbrev primary (_ : PacketModel I hk ξ δ α) t x :=
  canonicalVelocity I.data (ξ x) t x

abbrev coordinate (_ : PacketModel I hk ξ δ α) := ξ 0

def ofProfiles
    {a : ℕ → Profile} (hd : 0 < δ)
    (W : ∀ i ≤ truncation k, ProfileRegularity I.parent.T I.parent.T_nn support (a i))
    {raw rem} (F : Field I.parent.T raw) (R : Field I.parent.T rem)
    (E : ApproximationResidual I.parent.T_pos $ packetData I hk F R)
    (hF : F.toFieldTower =
      (coordinateField I.data (ProfileRegularity.velocityField I.parent.T_pos W k⁻¹) k).toFieldTower)
    (hmean : ∀ i ≤ truncation k, ∀ θ, tsupport (fun x ↦ (a i).mean (0,(x,θ))) ⊆
      {x | ‖I.parent.ell • x‖ ≤ 2}) : PacketModel I hk ξ δ α :=
  ⟨hd,raw,rem,F,R,E,packetInitialField W k I.normal I.parent.ell I.parent.ell_pos,
    fun Q ↦ by
      funext
      simp [scale,packetInitialField,initialGraphField,SmoothL2Field.scaleField]
      erw [packetPhysicalVelocity_eq _ Q E hk.pos.ne' hF,Budget.pointField,FieldTower.pointField,Budget.fieldTower_initial]
      unfold high highGrade assembledVelocity
      simp [mean_eq, fieldSum_eq, evaluate_assemble]
      simp [evaluate, Finset.sum_add_distrib]
      exact add_right_comm ..,
    subset_trans (tsupport_add _ _) $ union_subset
      (subset_trans (high_scaled_support W _ _ _ _ _ I.parent.ell_pos _ $ subset_halfBall.trans ball_subset_closedBall) $
        closedBall_subset_closedBall $ by grind [Parent.ell_le_one])
      (scale_support I.parent.ell_pos fun y hy ↦ by
        simp (disch := grind) [mean_eq, fieldSum, timeSlice, evaluate, image_eq_zero_of_notMem_tsupport (hy.not_ge $ hmean _ _ _ ·)])⟩

end PacketModel

variable {I : PacketStageInput} (δ : ℝ) (hd : 0 < δ) (ξ α)

abbrev forwardWitness i :=
  forwardInitializedProfileWitness I.meanData I.data rfl hd ξ subset_rfl α i

abbrev forwardModel k (hk : UniversalFrequency k) : PacketModel I hk (fun _ ↦ ξ) δ α :=
  PacketModel.ofProfiles hd (fun i _ ↦ forwardWitness δ hd ξ α i)
    (forwardInitializedNormalizedField I.meanData I.data rfl hd ξ subset_rfl α (truncation k) k)
    (forwardInitializedNormalizedResidualField rfl hd ξ subset_rfl α
      I.agreement (truncation k) (truncation_bounds k hk.one_le).1 k hk.four)
    (forwardInitializedApproximationResidual rfl hd ξ subset_rfl α I.agreement ..)
    rfl fun i _ ↦ by
      unfold forwardInitializedProfiles
      rcases i with _ | _ | p
      iterate 2 simp [sourceProfiles, homogeneousPrimary, primaryProfile]
      erw [source_step rfl _ le_add_self]
      apply EulerMeanPacketProvider.Forcing.initial_vector_support

end

/-- One correction, physical flow, and label budget produce a child packet. -/
structure PacketChoice {I k} {hk : UniversalFrequency k}
    {ξ δ α} (M : PacketModel I hk ξ δ α) (S : SmoothState I.parent) (nextEll : ℝ)
    (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1) where
  Q : Budget I.parent.T_pos $ packetData I hk M.approximation M.remainder
  flow : EulerPhysicalGraphFlowBounds.Data I.parent.T
  graph : ∀ t q, graphConstraint k I.normal (flow.A t q)=0
  coefficient : ∀ t x, flow.A t x =
    transportDirection k⁻¹ I.normal ((Q.correctedFieldTower).pointField t $ coveringMap x)
  odd : ∀ t, Function.Odd (flow.A t : LiftTangent → LiftTangent)
  labels : LabelData (I.parent.child graph hnext hnext1)
  label_constant : labels.K=k^80
  displacement_bound : ∀ (t : Icc 0 I.parent.T) x,
    ‖flow.displacementField k I.normal I.parent.ell I.parent.ell_pos t x‖ ≤ k^(-(1/4 : ℝ))
  errors : S.evolution.SourceErrors
    Q M.residual k δ α M.primary (fun _ _ ↦ k^(-(1/4 : ℝ))) (fun _ _ ↦ k^(-(1/4 : ℝ)))


attribute [local simp] majorant mul_assoc HasSupBound HasDerivativeMajorant in
open EulerPacketInitializedCost EulerPacketCorrectionConstants EulerPacketCorrectionScalar EulerPhysicalGraphFlowBounds ProfileRegularity EulerPacketCorrectionOutput EulerPhysicalGraphGevrey SmoothL2Field EulerChildParticleFieldBounds EulerPhysicalGraphFlowBounds.Data in
theorem uniformCore {I k} (hk : UniversalFrequency k) {nextEll} (hnext hnext1)
    {ξ δ α} {model : PacketModel I hk ξ δ α} {O pr}
    {G : ∀ i, ProfileRegularity _ _ support (profiles O pr i)}
    {S R Rc CF W} {Co : CoefficientData period I.parent.T O}
    (BC : CoefficientBudget Co) {Kc : CorrectionCoefficientBudget I.data}
    (hR : 1 ≤ R) (NB : NormalBudget I.data 6 R)
    (hW : 1 ≤ W) (hCT : BC.termCost ≤ W)
    (hp : EnvelopeBounds Kc W R S.H0 BC.multiplierCost)
    (hZ : EulerPacketInitializedOutputCost.envelope W ≤ smallPower k)
    (hRcW : Rc ≤ W) (hCFW : CF ≤ W) (hNR : NB.Rc ≤ W) (hNC : NB.C ≤ W) (hNI : NB.Ri ≤ W)
    (hinv : I.parent.ell⁻¹ ≤ k^(3/4 : ℝ))
    (ht : model.approximation.path = (coordinateField I.data
      (velocityField (N := truncation k) I.parent.T_pos (fun i _ ↦ G i) k⁻¹) k).path)
    (hG : ∀ i, 1 ≤ i → ProfileBudget (G i) S R i)
    (hcoef : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) (hmean : pr.mean=0)
    (htan : ∀ (t : Icc 0 I.parent.T) x θ, ⟪(O.inverseFrame (t,x,θ)).adjoint I.normal, pr.high (t,x,θ)⟫_ℝ=0)
    (hraw : ∀ (t : Icc 0 I.parent.T) x θ, model.rawApproximation (t,x,θ)=k • O.inverseFrame (t,x,θ)
      (fieldSum (truncation k+1) k⁻¹ (assembledVelocity (truncation k) (profiles O pr)) (t,x,θ)))
    (hres : model.remainder.path = ((Co.inverse.multiply $ tailSumField (N := truncation k) I.parent.T_pos
        (fun i _ ↦ G i) Co (profiles_zero _ _) k⁻¹).smul k).path)
    (hdiv : ∀ t, model.approximation t ∈ divergenceFreeSpace k⁻¹ I.normal)
    (hac : ∀ (Q : Budget I.parent.T_pos $ packetData I hk model.approximation model.remainder),
      tailBase R S.H0 BC.termCost (truncation k) ≤ k^(1/100 : ℝ) →
      I.state.evolution.SourceErrors
        Q model.residual k δ α model.primary
        (fun t x ↦ initializedGlobalShearCost R S.H0 NB.C/k +
          ‖fderiv ℝ (fun y ↦ k⁻¹ • I.data.F t (I.inverse.normalized t y)
            (Q.pointField t $ cylinderGraph k I.normal $ I.inverse.normalized t y)) x‖)
        (fun t x ↦ initializedPressureHessianCost NB R S.H0 Rc CF/k +
          ‖fderiv ℝ (gradient $ Q.physicalPotential I.data k I.inverse.normalized t) x‖))
    (hRc : 0 ≤ Rc) (hCF : 0 ≤ CF)
    (hFb : JetBound I.data.F.field Rc CF)
    (hKk : I.label.K ≤ k)
    (hpar : ParityData $
      packetData I hk model.approximation model.remainder) :
    Nonempty (PacketChoice model I.state nextEll hnext hnext1) := by
  let F := model.approximation
  let A := I.parent
  let D := I.data
  let ell := A.ell
  let L := I.label
  rcases A.ell_pos with hell
  rcases hk.one_le with hk1
  rcases id hk with ⟨k4,kx,kl,kd,kr,kt,kc,ke,kv⟩
  rcases pow_le_pow_right₀ hk1 $ show 2 ≤ 5 by omega with hk25
  have exists_child {PD PV PA d v a}
      (hPD : HasLabelBound L.K PD) (hPV : HasLabelBound L.K PV) (hPA : HasLabelBound L.K PA)
      (hd : HasJetBound d k (k^5)) (hv : HasJetBound v k (k^5)) (ha : HasJetBound a k (k^5))
      (hds : HasSupBound d k (k^2)) (hvs : HasSupBound v k (k^5))
      (hvol : MeasurePreserving (fun x ↦ x+d x) volume volume) :
      ∃ G : Data, (G.parentDisplacement = PD ∧ G.parentVelocity = PV ∧ G.parentAcceleration = PA ∧
        G.displacement = d ∧ G.velocity = v ∧ G.acceleration = a) ∧
        EulerPhysicalChildFields.CombinedLabelBound G 6 (k^80) := by
    rcases L.K_one with hK
    rcases le_trans zero_le_one hk1 with hk0
    rcases pow_nonneg hk0 5 with h50
    rcases sq_nonneg k with hk2
    rcases embeddingCost_nonneg with he
    have hr : sobolevCoefficientRadius (Fin 3) (k^5) ≤ k^6 := by
      norm_num [sobolevCoefficientRadius]
      nlinarith
    rcases sobolevCoefficientRadius_nonneg (ι := Fin 3) _ h50 with hr0
    have hA : 3*sobolevCoefficientAmplitude (Fin 3) 6 (k^5) (k^6) ≤ k^80 := by
      unfold sobolevCoefficientAmplitude
      calc _ ≤ 3*(_*∑ j ∈ _, k^36*_) := by
            gcongr
            grw [hr, ← pow_mul]
            gcongr
            grind
        _ = EulerSobolevSourceExponent.fixedCost 6*3*k^42 := by
          rw [← Finset.mul_sum, EulerSobolevSourceExponent.fixedCost]
          ring
        _ ≤ k*k*_ := by
          gcongr
          linarith
        _ ≤ _ := by
          rw [← sq, ← pow_add]
          gcongr
          omega
    let product {g : Space → EndSpace} {A B}
        (hg : ContDiff ℝ ∞ g ∧ HasDerivativeMajorant g _ B 0) (ab : HasJetBound A k _) :
        {F // HasJetBound F (3*B*k) _} :=
      have hs := hg.1.clm_apply A.smooth
      have hm n := EulerGevreyProductLp.clm_apply_memLp_and_bound volume id _ hg.1 A.smooth n
        (hs.continuous_iteratedFDeriv natCastLeInftyPS).aestronglyMeasurable
        _ _ _ h50 (by simpa using le_trans (norm_nonneg _) $ hg.2 0 0) hk0 0 0 (fun j _ ↦ hg.2 j)
        (fun j _ ↦ A.integrable j) fun j _ ↦ by simpa [← norm_jetLp] using ab j
      ⟨⟨_, hs, (hm · |>.1)⟩,
        fun n ↦ by simpa [norm_jetLp] using (hm n).2⟩
    have hsup {U} (hU : HasLabelBound L.K U) :=
      field_gradient_gevrey _ U.translation_contDiff _ U.smooth U.toLp_ae k hk0 fun n ↦ by
        grw [hU n]
        gcongr
    rcases contDiff_id.add d.smooth with hinn_sm
    have hinn_pos n (hn : 0 < n) x : ‖iteratedFDeriv ℝ n (id + ⇑d) x‖ ≤ (1+k)*(k^2)^n*n.factorial^2 := by
      grw [iteratedFDeriv_add_apply contDiffAt_id $ d.smooth.contDiffAt.of_le natCastLeInftyPS, norm_add_le, hds n, EulerGevreyGeneratingDerivatives.norm_iteratedFDeriv_id_le _ hn, one_add_mul, add_mul]
      bound
    have hcomp {V} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : SmoothL2Field V) {C s} (hgb : HasSupBound _ C s) (hC : 0 ≤ C := by positivity) (hs0 : 0 ≤ s := by positivity) (hs : s ≤ 16*k := by linarith) := And.intro (U.smooth.comp hinn_sm) $ by
      simpa using HasSupBound.mono (S := k^5) (fun n x ↦ iteratedFDeriv_comp U.smooth.contDiffAt hinn_sm.contDiffAt natCastLeInftyPS ▸ (norm_taylorComp_le_sum (hgb · _) fun j hj _ ↦ hinn_pos j hj _).trans $ weighted_partition_bound hC hk2 (by positivity) _) hC (by positivity) le_rfl $ by
        grw [hs]
        nlinarith
    have hpComp {U} (hU : HasLabelBound L.K U) := (composeField_bound _ hinn_sm hvol _ _ (by positivity) hk2 hinn_pos U k k hk0 hk0 fun n ↦ le_trans (jet_norm_le_word_sum U n) $
        le_trans (Finset.sum_le_sum fun w _ ↦ word_toLp_eq_orbit U w ▸ norm_le_baseSize direction 6 _ 0) $
          le_trans (hU n) $ by
            rw [pow_succ' L.K]
            gcongr).mono (S := k^5)
          hk0 (by positivity) le_rfl $ by nlinarith
    rcases hcomp PD.derivative $ hsup hPD with dP
    let vv := product (hcomp PV.derivative $ hsup hPV) hv
    choose c2 c2b using hcomp PD.derivative.derivative $ (hsup hPD).derivative (by positivity) $ by positivity
    let vv2 := product ⟨c2.clm_apply v.smooth, clm_apply_bound c2 v.smooth h50 (by positivity) hk0 (e := 0) c2b $
        by simpa using hvs⟩ hv
    have hb {F : SmoothL2Field Space} := classicalBlockSize_of_jet_bound direction (by simp [direction]) 6 F (k^6) (by positivity) h50
    have add {A B : SmoothL2Field Space} {C D R} (hA : HasJetBound A C R) (hB : HasJetBound B D R) : HasJetBound (addField A B) (C+D) R :=
      fun n ↦ by simpa [jetLp_addField, add_mul] using norm_add_le_of_le (hA n) $ hB n
    refine ⟨{ h1 _ := rfl, h2 _ := rfl, h3 _ := rfl, .. },
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun n ↦ le_trans (add_le_add_three
        (hb ((add (hpComp hPD) hd).mono ?_ h50 ?_ le_rfl) n)
        (hb ((add (add (hpComp hPV) hv) (product dP hv).2).mono ?_ h50 ?_ le_rfl) n)
        $ hb ((add (add (add (add (add (hpComp hPA) vv.2) vv.2) vv2.2) ha) (product dP ha).2).mono ?_ h50 ?_ le_rfl) n) $ by
        rw [pow_succ' _ n]
        nlinarith [mul_le_mul hA (pow_le_pow_left₀ hr0 (le_trans hr $ pow_le_pow_right₀ hk1 $ show 6 ≤ 80 by omega) n) (by positivity) $ by positivity]⟩
    any_goals first | positivity | nlinarith [pow_le_pow_right₀ hk1 $ show 3 ≤ 5 by omega]
  choose hN hcut _ using truncation_bounds k hk1
  rcases le_trans zero_le_one hR with hR'
  rcases BC.multiplierCost_nonneg with hm
  rcases le_of_lt S.H0_pos with hH
  rcases hk.pos with hk0
  have sp p (hp : theta/100 ≤ p) : smallPower k ≤ k^p := rpow_le_rpow_of_exponent_le hk1 hp
  have core {C E r} (hC : C ≤ smallPower k) (hE : E ≤ smallPower k) (h0 : 1 ≤ r) (hr : r ≤ k) : liftedAmplitude C (E*r) k ≤ 2*k^(-(1/2 : ℝ)) := by
    unfold liftedAmplitude smallPower delta theta at *
    grw [hC, hE, hr, kd, ← rpow_sub_one, ← rpow_add_one, ← rpow_add, two_mul]
    all_goals bound
  rcases profiles_zero O pr with hz
  rcases mul_nonneg zero_le_four hR' with hR0
  choose hcost hZ using envelope_components hW hZ
  have hT : D.T ≤ 1 := I.total_le_one
  choose s1 s2 s3 s4 s5 using stage_costs hW hR hH hm hCT hT hp hcost
  rcases tailBase_frequency _ BC.termCost_nonneg hk1 s1 with hb
  have hJ i (_ : i ≤ truncation k) := hG i
  have := fixedVelocityGradeCost_nonneg R S.H0 hR' 1
  rcases fixedVelocityGradeCost_nonneg R S.H0 hR' 2 with h2
  rcases tailBase_nonneg R S.H0 _ BC.termCost_nonneg $ truncation k with hb0
  choose hg1 hg2 using velocityGradeBounds A.T_pos _ hJ hR hz
  have nab {f : ℕ → VectorField} {V : ∀ i, Field A.T (f i)} hz (hV : ∀ i, (V i).WordBound 6 R (3*S.H0^(2*i)) (highShift i)) {coef} (K : MatrixCoefficient _ coef) {Rc C} hRc hC hK hKR :=
    (((Field.wordBound_evaluate_low_high hN k⁻¹ ?_ hb0 (div_eq_inv_mul _ k ▸ grade_ratio_le_half k _ k4 hb) _ _ hR0 hz ((hV 1).fixed_velocity_grade hR' hH) ((hV 2).fixed_velocity_grade hR' hH) fun n _ hn ↦ (hV n).coarse_velocity_grade hR S.H0_one_le _ BC.one_le_termCost _ hN ?_).multiply K Rc C hRc hC ?_ hKR hK).smul k).mono_amplitude hR0 $ le_of_eq_of_le (by rw [abs_of_pos hk0, mul_left_comm]) $ mul_le_mul_of_nonneg_left (normalized_low_high_le _ _ _ _ ?_ h2 $ fourth_power_le_frequency _ _ hk1 hb0 hb) $ mul_nonneg zero_le_three $ sobolevCoefficientAmplitude_nonneg _ _ _ hRc hC
  have nv := @nab _ _ ?_ hg1
  have hv := (nv _ BC.Rc_nonneg BC.amplitude_nonneg BC.inverse_bound ?_).of_raw_eq (H := F) hraw
  have hn := (((BC.normalized_inverse_bound (primaryRemainder_bound A.T_pos _ hJ hR hz ?_ hN BC k k4 hb) ?_ ?_ k hk0.le).map _).mono_amplitude (B := normal R S.H0 BC.multiplierCost/k) hR0 $ le_of_le_of_eq (mul_le_of_le_one_left ?_ $ by simpa [I.normal_unit] using normalComponentMap.le_of_opNorm_le normalComponentMap_norm I.normal) $ by
    field_simp
    rfl).of_raw_eq (H := F.map $ normalComponentMap I.normal) ?_
  let Q := stageAllOrderBudget Kc F hk1 hR' hm
    hv hn ((normalized_tail_bound _ _ hJ hR hz
    hN BC hcoef k k4 hb _
    (le_trans s2 $ rpow_le_rpow_of_exponent_le hk1 ?_)
    ?_ hcut).of_path_eq hres) hdiv kx kl s3 s4 s5
  choose c1 c2 c3 c4 c5 c6 c7 using costs_core hW hH hR' hRc hCF hp hRcW hCFW hNR hNC hNI
  grw [hZ] at *
  have hs : physicalInputSize k (velocity R S.H0 BC.multiplierCost) (normal R S.H0 BC.multiplierCost) (weightSize W*Q.delta) ≤ _ :=
    le_of_eq_of_le (by
      unfold physicalInputSize liftedAmplitude
      ring!) $ core c2 c3 le_rfl hk1
  choose _ r _ _ h using id hp
  cases h
  have := correction_output_bound D Kc hR' hH hm r ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  choose b0 _ g0 he hp' hc' using this
  have hCw : 0 ≤ weightSize W := le_trans b0 he
  rcases le_of_lt Q.delta_pos with h
  choose hw1 hw2 using fun n t ↦ (reducedNorm_delta Q (n+6) le_add_self n (by omega) _ le_rfl t).imp (·.trans $ mul_le_mul_of_nonneg_right hp' h) (·.trans $ le_trans (mul_le_of_le_one_right g0 $ delta_le_one _) hc')
  have he n t : _ ≤ weightSize W*Q.delta := (Q.fieldTower_reducedNorm _ n le_rfl t).trans $ le_of_eq_of_le (by
    rw [Budget.correctionSize, correctionBase]
    ring!) $ mul_le_mul_of_nonneg_right he h
  have hr : 0 < initialRadius R Kc.M Kc.Rc/4 := div_pos Q.radius_pos four_pos
  choose d1 d2 e1 e2 e3 using NB.coefficient_bounds
  let G := Q.physicalFlowData F rfl (ht.symm ▸ coordinateField_time D _ _ k velocityField_time ·) (velocity R S.H0 (6*NB.blockAmplitude)) hk1 rfl I.normal_unit.le hR0 hR0 hr
    (velocity_nonneg _ hR' hm) (normal_nonneg _ hR' hm) (velocity_nonneg _ hR' $ mul_nonneg ?_ NB.blockAmplitude_nonneg)
    ?_ hCw hv hn
    ((((nv (inverseTimeCoefficient D) d1 d2 e2
    $ le_trans NB.radius ?_).add $ nab ?_ hg2 (inverseCoefficient D)
    d1 d2 e1
    (le_trans NB.radius ?_)).of_raw_eq fun _ _ _ ↦ smul_add ..).mono_amplitude hR0
      (by
        unfold NormalBudget.blockAmplitude EulerPacketCorrectionConstants.velocity
        linarith))
    he
    hw2 $ by
      have := liftedInputRadius_pos _ _ hR0 hr
      unfold physicalInputRadius at *
      have := D.T_pos
      grw [hs, hT, c1, sp 4⁻¹ $ by norm_num [theta]]
      norm_num [← rpow_add hk0, rpow_neg hk0.le $ 1/4]
      field_simp
      linarith
  rcases time_nonneg G with ht0
  rcases B_nonneg G with hb0
  rcases le_of_lt G.R_pos with hR0
  rcases velocityRadius_nonneg G with hv0
  have := accelerationRadius_nonneg G
  have := accelerationAmplitude_nonneg G
  have hs' := sp (1/24) ?_
  choose h71 hKw using max_le_iff.1 kt
  have hRw : G.R ≤ _ := le_trans c1 hs'
  have hCw' : G.C₁ ≤ _ := le_trans c4 hs'
  have hq4 : 2*k^(-(1/2:ℝ)) ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_right (kr.trans' ?_) ?_) $ by
    norm_num [← rpow_add hk0]
    rfl
  rcases le_trans hs hq4 with hs
  have hB1 : G.B ≤ 1 := le_trans hs $ rpow_le_one_of_one_le_of_nonpos hk1 ?_
  set c := √(2/period+2*period) with hc0
  have pb {f hp hf m C R hC hR hb} : (physicalField f hp hf k m C R hC hR hb ell hell $ .fst ℝ Vector3 ℝ).HasJetBound (c*C*(1+R)) $ ell⁻¹*(4*R*graphFactor k m) := fun n ↦ by
    grw [physicalField, norm_jetLp_scale_le ell hell A.ell_le_one, norm_jetLp_map_le, norm_fst_le, norm_jetLp, (graph_Lp_bound (hb := hb) ..).2, ← hc0]
    ring_nf
    rfl
    all_goals assumption
  choose hv ha hrr hr' using show c*G.B*(1+velocityRadius G) ≤ k ∧
      c*accelerationAmplitude G*(1+accelerationRadius G) ≤ k ∧
      ell⁻¹*(4*velocityRadius G*graphFactor k I.normal) ≤ k^2 ∧
      ell⁻¹*(4*accelerationRadius G*graphFactor k I.normal) ≤ k^5 by
    unfold accelerationAmplitude
    simp only [graphFactor, I.normal_unit, abs_of_pos hk0]
    set w := k^(1/24 : ℝ)
    choose h4 hi using show w^6 ≤ k ∧ ell⁻¹*w^6 ≤ k by
      simp only [w, ← rpow_mul_natCast hk0.le]
      exact ⟨rpow_le_self_of_one_le hk1 (by norm_num), by
        grw [hinv, ← rpow_add hk0]
        norm_num⟩
    choose hFR hF using show 1+velocityRadius G ≤ w^3 ∧ 1+accelerationRadius G ≤ w^3 by
      unfold velocityRadius accelerationRadius flowRadius
      constructor <;> nlinarith only [mul_le_mul_of_nonneg_right (mul_le_one₀ hB1 ht0 hT) hR0, sq_nonneg w, h71, hRw, hR0]
    and_intros
    iterate 2 exact le_trans (by
      gcongr
      nlinarith only [h71, hB1, hCw', hRw, mul_le_one₀ hB1 hb0 hB1, hR0] : _ ≤ w*w^2*w^3) $ by linarith
    all_goals exact le_trans (by gcongr <;> nlinarith only [h71, hk1, hF, hFR] : _ ≤ ell⁻¹*(w^2*w^3*(w*k))) $ by nlinarith only [hi, hk0, hk25]
  have := graphFactor_nonneg k I.normal
  have sa {f hp hf m C R hC hR hb B S} (hsup : HasSupBound f B S) : HasSupBound (physicalField f hp hf k m C R hC hR hb ell hell $ .fst ℝ Vector3 ℝ).field B $ ell⁻¹*(S*graphFactor k m) := by
    intro n x
    unfold physicalField scaleField mapField
    rw [iteratedFDeriv_scale, norm_smul_of_nonneg]
    grw [mul_le_of_le_one_left _ A.ell_le_one, norm_iteratedFDeriv_comp_left _ _ natCastLeInftyPS, norm_fst_le, iteratedFDeriv_comp_right _ hf _ natCastLeInftyPS, ContinuousMultilinearMap.norm_compContinuousLinearMap_le, Fin.prod_const, mul_comm, EulerCylinderPhysicalTensor.graphMap_norm_le, hsup n]
    ring_nf
    rfl
    all_goals first | positivity | fun_prop
  have hds t := (sa fun j z ↦ by
      unfold displacement
      simpa [extendPath] using displacementFamily_jet_bound hb0 G.R_pos G.small G.sup_bound .. : HasSupBound (displacementField G k _ ell hell t).field _ _).mono ?_ ?_ (le_trans (mul_le_of_le_one_right hb0 hT) hs)
    $ le_trans (by
      gcongr
      unfold velocityRadius flowRadius
      nlinarith only [hR0, mul_nonneg (mul_nonneg hb0 ht0) hR0]) hrr
  all_goals try first | positivity | linarith | norm_num [assemble_zero, assembledVelocity, rawTimeDerivative, funext_iff, hmean, theta, hraw, ← adjoint_inner_left, htan, inner_sub_right, inner_smul_right]
  rcases Q.liftedPacketCoefficient_eq_corrected F rfl with hc
  have hgraph t z : graphConstraint k I.normal (G.A t z)=0 := by
    erw [hc]
    simp [correctionDataOfFields, correctionData, transportDirection, inner_smul_right, ne_of_gt hk0]
    exact sub_self _
  choose E hE hE7 using fun t ↦ by
    refine exists_child (v := G.velocityField k _ ell hell t) (a := G.accelerationFieldL2 k _ ell hell t)
      (L.displacement_bound t) (L.velocity_bound t) (L.acceleration_bound t)
      (pb.mono ?_ ?_ (le_trans (by
        gcongr
        exact mul_le_of_le_one_left hb0 hT) hv) $ hrr.trans hk25)
      (pb.mono ?_ ?_ hv $ hrr.trans hk25)
      (pb.mono ?_ ?_ ha hr')
      ((hds t).mono ?_ ?_ (rpow_le_self_of_one_le hk1 (by norm_num)) le_rfl)
      ((sa (materialVelocity_bound hb0 G.R_pos G.small G.sup_bound · t)).mono hb0 ?_ (hB1.trans hk1)
        $ le_trans (by
          gcongr
          exact le_mul_of_one_le_left hv0 (by norm_num)) $ hrr.trans hk25) ?_
    all_goals try positivity
    convert forward_measurePreserving _ ht0 _ (physicalCoefficient_trace_zero _ _ _ _ hgraph G.divergence ell hell.ne') volume t using 1
    funext x
    erw [displacementField_eq G _ _ hgraph, displacement_eq]
    abel
  refine ⟨⟨Q,G,hgraph,hc,
    fun t z ↦ by
      erw [hc, hc]
      simp [coveringMap, ← Prod.neg_mk, continuous_representative_odd (by
        erw [map_add, neg_add, hpar.approximation, Q.fieldTower_odd hpar]
        rfl) (Q.correctedFieldTower.pointField_joint_continuous.uncurry_left t) $ FieldTower.pointField_ae _ _, transportDirection],
    L.child hgraph hnext hnext1 hE (one_le_pow₀ hk1) hE7,
    rfl,fun t x ↦ le_of_eq_of_le norm_iteratedFDeriv_zero.symm $ le_of_le_of_eq (hds t 0 x) $ by simp,?_⟩⟩
  intro t x
  cases hac Q hb t x
  have := abs_of_pos (inv_pos.2 hk0) ▸ inv_le_one_of_one_le₀ hk1
  rcases mul_nonneg (sobolevEmbeddingConstant_nonneg 3) $ mul_nonneg hCw h with hM
  have F' {X : FieldTower _} (e : ∀ n s, weightedNorm 6 n _ _ ≤ weightSize W*Q.delta) {L C'} := force (L := L) (C' := C') (B' := 1*3*(CF+9*CF*CF)*(sobolevEmbeddingConstant 3*(weightSize W*Q.delta))) k⁻¹ hRc hCF hM (inv_nonneg.2 hr.le) A.frame_det hFb (I.inverse.normalized_hasFDerivAt t) hk1 X.pointField_smooth fun n s _ ↦ le_of_le_of_eq (X.pointField_wordSum_le_block (by omega) le_rfl $ FieldTower.block_le_weighted le_rfl hr $ e n s) $ by ring
  and_intros
  all_goals refine le_trans ‹_› $ le_trans (add_le_add le_rfl ?_) $ le_trans (core ‹_› c5 hk1 le_rfl) hq4
  on_goal 2 =>
    erw [funext $ Q.physicalPotential_gradient D _ _ A.packetPosition_spatial I.inverse.normalized_right I.inverse.normalized_continuous k (mul_inv_cancel₀ $ by positivity) t]
    refine le_of_le_of_eq (F' hw1 (realAdjoint.contDiff.comp $ D.FInv.smooth ·) (by positivity) (fun n s ↦ adjoint_bound (A := D.FInv s) (D.FInv.smooth s) (d := 0) (coefficientInverse_bound A.frame_det D.inverse_left hRc hCF hFb · s) n) ?_) ?_
  refine le_of_le_of_eq (F' he D.F.smooth hCF hFb ?_) ?_
  iterate 2
    · bound
    · unfold weightedPhysicalGradientCost physicalFixedCost
      ring!
namespace PacketChoice

variable {I k} {hk : UniversalFrequency k} {ξ δ α} {M : PacketModel I hk ξ δ α}
  {S nextEll hnext hnext1} (F : PacketChoice M S nextEll hnext hnext1)
def parent := I.parent.child F.graph hnext hnext1
open EulerLpTranslation.SmoothL2Field Parent ExactLiftedPacket EulerLpSmoothCoefficientProduct EulerSpatialRescaling in
def state : SmoothState F.parent := by
  let A := I.parent
  let E := S.evolution
  let D := S.regularity
  let Y := E.inverse
  let B := F.Q
  let r := M.residual
  let m := I.normal
  have hk' := mul_inv_cancel₀ hk.pos.ne'
  have hn t := ((A.normalizedPacketPressure_smooth B r k Y hk' t).comp $ contDiff_const_smul A.ell⁻¹).differentiable nofun
  let E' : Evolution F.parent := ⟨Y.child F.graph hnext hnext1,
    A.exactPacketVelocity B r k Y E.velocity,
    A.exactPacketPressure B r k Y E.pressure,
    A.exactPacketForce B r k Y E.force,
    by
      have := @graphPressure_joint_continuous
      have := Y.continuous
      have := E.force_continuous
      unfold exactPacketForce
      fun_prop,
    fun t x ↦ by
      erw [exactPacketVelocity_eq_corrected, child_velocity_formula, child_position]
      dsimp [correctedPacketVelocity]
      erw [Y.left_inverse, E.velocity_match, physicalCoefficient_apply, F.coefficient, map_smul, map_smul, frame_apply, smul_inv_smul₀ A.ell_ne]
      rfl,
    fun t ht x ↦ (velocity_hasFDerivAt $ (velocity_hasFDerivAt $ E.velocity_differentiable t ht _).differentiableAt.add
      $ correctionVelocity_differentiableAt _ B r k Y ⟨t,Ioo_subset_Icc_self ht⟩ ht _).differentiableAt,
    fun t x ↦ by
      simp [exactPacketPressure, EulerSpatialRescaling.pressure, mul_add, ell_ne]
      exact (E.pressure_differentiable t x).add $ (hn t x).const_mul _,
    fun (t : Icc 0 A.T) x ↦ by
      simp [exactPacketPressure, EulerSpatialRescaling.pressure, mul_add, ell_ne, A.exactPacketForce_eq_add_scale B r k Y hk', ← E.pressure_gradient]
      erw [gradient_add _ _ x (E.pressure_differentiable t x) $ (hn t x).const_mul _]
      simp [scale_gradient fun y ↦ A.packetCorrectionPressure B r k Y (t,y), scale, sq, ell_ne],
    fun t ht x ↦ by
      open SmoothTimeField Function in
      lift t to Icc 0 I.parent.T using Ioo_subset_Icc_self ht
      rcases E.velocity_differentiable with hu
      have hw x := (A.correctionVelocity_differentiableAt B r k Y t ht x).hasFDerivAt
      apply momentumResidual_zero A.ell_ne _ $ (velocity_hasFDerivAt $ hu t ht _).differentiableAt.add (hw _).differentiableAt
      rw [EulerSpatialRescaling.coordinates_apply, ← Y.normalized_right t $ _ • x]
      generalize Y.normalized t _ = y
      let S := exactPacketOfResidual B r
      let L := A.frameEquiv t y
      let w := (y, k * inner ℝ m y)
      rcases velocity_hasFDerivAt (ell := A.ell⁻¹) (q := (t,A.packetPosition (t,y))) $ hu t ht _ with hU
      have hA : A.frame t y = L := rfl
      have hr s y : Y.realNormalized (s, A.packetPosition (s,y)) = y := by
        show _ • Y _ (_ • _ • A.position _ _) = _
        simp [A, ell_ne, Y.left_inverse]
      have hl s y : A.packetCorrectionVelocity B r k Y (s, A.packetPosition (s,y)) = _ := congrArg (graphVelocity k⁻¹ k m A.packetFrame S.rawVelocity ∘ .mk s) $ hr s y
      rcases (((S.graphPotential_smooth k hk' t).comp $ Y.normalized_smooth t).differentiable nofun $ A.packetPosition (t,y)).congr_of_eventuallyEq $ .of_forall $ packetCorrectionPressure_apply A B r k Y t with hq
      rcases ((hw _).comp (t.1, y) $ hasFDerivAt_fst.prodMk $ A.packetPosition_hasFDerivAt t y ht).unique $ (((realField_hasFDerivAt _ _ _ _ A.frame_time t ht y).clm_apply $ (S.rawVelocity_hasFDerivAt t ht w).differentiableAt.hasFDerivAt.comp (↑t, y) (spaceTimeGraph k m).hasFDerivAt).const_smul k⁻¹).congr_of_eventuallyEq $ .of_forall fun q ↦ hl q.1 q.2 with h2D
      have hstrain v := DFunLike.congr_fun (((hu t ht $ A.position t (A.ell • y)).hasFDerivAt.comp (A.ell • y) $ (hasFDerivAt_const t.1 _).prodMk $ A.position_frame t y).unique $ ((A.velocity.smooth t).differentiable nofun _).hasFDerivAt.congr_of_eventuallyEq $ .of_forall fun x ↦ symm (E.velocity_match t x)) $ L.symm v
      simp [hA] at hstrain
      have hP : A.ell • A.packetPosition (t,y) = _ := smul_inv_smul₀ A.ell_ne _
      rcases algebraic_formula I.data k⁻¹ S.rawVelocity (t, w) with hquad
      rcases S.raw_normalized_equation (hT := I.data.T_pos) t ht w with h
      simp [algebraic,rawQuadratic,rawFrame,rawInverse,Data.clamp,projIcc_of_mem I.data.T_nn t.2,packetData,correctionDataOfFields,correctionData,quadraticTower_apply] at hquad h
      let v := S.rawVelocity (t, w)
      replace h := hquad ▸ h
      change fderiv ℝ S.rawVelocity _ _ + (2:ℝ) • L.symm (A.first t y v) + fderiv ℝ S.rawVelocity _ (0, transportDirection _ m v) + _ • L.symm (fderiv ℝ (A.frame t) y v v) + L.symm (L.symm.toContinuousLinearMap.adjoint $ S.rawPressure _) = 0 at h
      rw [← momentumResidual_zero (inv_ne_zero A.ell_ne) (t, A.packetPosition (t,y)) (hu t ht _) $ E.momentum_zero t ht _]
      simp only [A] at *
      simp only [momentumResidual, normalizedVelocity, (hU.fun_add $ hw _).fderiv, hU.fderiv, map_add, fun a b : Space ↦ show ((1 : ℝ), a + b) = (1, a) + (0, b) by simp, gradient_add (fun y ↦ I.parent.normalizedPressure E.pressure (t,y)) _ _ (by simpa using ((E.pressure_differentiable t _).comp _ $ by fun_prop).const_mul _) hq, gradient_pullback_inverse _ _ L y (packetPosition_spatial _ t y) hq]
      have hQg : gradient (fun y ↦ S.rawGraphPotential k (t,y)) y = k⁻¹ • S.rawPressure (t, w) := S.graphPotential_gradient k hk' (projIcc _ _ A.T_nn t) y
      linear_combination (norm := (simp [S, EulerSpatialRescaling.pressure, packetFrame, hl, hQg, -packetPosition_apply, packetCorrectionPressure, jointDerivative, SmoothTimeField.derivative, derivativeField_eq, hA, graphVelocity, comp_def, physicalPressure,
        inverseCoordinates, hr, hstrain, hP, E.velocity_match, EulerSpatialRescaling.velocity, transportDirection, spaceTimeGraph_apply, real_inner_smul_right, ← mul_assoc, hk', ell_ne]
                                   module)) k⁻¹ • congrArg L h + DFunLike.congr_fun h2D (1,0) + DFunLike.congr_fun h2D (0, k⁻¹ • v)⟩
  let L := S.labels
  let Q := exactPacketOfResidual B r
  let packet W C := L.packetField Y m k k⁻¹ W C
  let cv := (frameCoefficient I.data).toCoefficientTower
  let cf := (inverseCoefficient I.data).adjoint.toCoefficientTower
  refine' ⟨E', ⟨fun t ↦ addField (D.velocity t) (packet Q.velocity cv t),
    fun t ↦ addField (D.force t) (packet Q.pressure cf t), _, _,
    continuous_jetLp_addField D.velocity_continuous _,
    continuous_jetLp_addField D.force_continuous _⟩,
    F.labels, _⟩
  any_goals
    intro t x
    dsimp [E']
    erw [L.packetField_apply]
    try erw [exactPacketVelocity_eq_corrected,← D.velocity_match]
    try erw [exactPacketForce,D.force_match,graphPressure,map_smul]
    rfl
  iterate 2
    intro n
    have key {B : Icc 0 A.T → SmoothL2Field Space} (hA : Continuous fun t ↦ (B t).jetLp n) : Continuous fun t ↦ (scaleField _ A.ell_pos $ B t).jetLp n := by
      refine continuous_iff_continuousAt.2 fun t ↦ tendsto_sub_nhds_zero_iff.1 $ squeeze_zero_norm (fun s ↦ ?_) $ mul_zero (A.ell⁻¹^n) ▸ (tendsto_iff_norm_sub_tendsto_zero.1 hA.continuousAt).const_mul _
      rw [← jetLp_subField, ← jetLp_subField, jetLp_congr
        (g := scaleField _ A.ell_pos $ subField ..) $ funext fun _ ↦ symm (smul_sub ..)]
      exact norm_jetLp_scale_le _ _ A.ell_le_one _ n
    exact key $ (L.packetTensorPath ..).1.continuous.congr fun t ↦ .symm $ Lp.ext $ (jetLp_ae _ n).trans ((L.packetTensorPath ..).2 t).symm
  refine fun (t : Icc 0 A.T) ↦ ((S.odd t).comp_odd ?_).add ?_
  all_goals
    intro x
    simp [-graphLinear_apply, EulerPhysicalGraphFlowBounds.Data.physicalDisplacementCoefficient, (forward_odd _ _ _ F.odd t).eq]
    module
theorem state_velocity_initial :
    (fun x ↦ F.state.evolution.velocity (0,x)) =
      (fun x ↦ S.evolution.velocity (0,x))+M.initial.field := by
  funext x
  apply (Parent.exactPacketVelocity_eq_corrected _ _ _ _ _ _ I.parent.zeroTime x).trans
  erw [Parent.correctedPacketVelocity, ParticleInverse.field_initial, ← M.initial_eq]
  rfl

theorem initial_support (hS : tsupport (fun x ↦ S.evolution.velocity (0,x)) ⊆ closedBall 0 2) :
    tsupport (fun x ↦ F.state.evolution.velocity (0,x)) ⊆ closedBall 0 2 :=
  subset_trans (state_velocity_initial F ▸ tsupport_add _ _) $ union_subset hS M.initial_support

/-- The derivative bounds for the seed and all subsequent packets use the same
parent evolution, correction error and localized pressure bound. -/
theorem child_bounds (hd : δ ≤ 1) (ha : 0 ≤ α) {CM CH i} (v p)
    (hCM : ∀ (t : Icc 0 I.parent.T) x, ‖fderiv ℝ (fun y ↦ S.evolution.velocity (t,y)) x‖ ≤ CM)
    (hCH : ∀ t x, ‖fderiv ℝ (S.evolution.force t) x‖ ≤ CH)
    positive [DecidablePred positive] (size : _ → ℝ)
    (hzero : size I.parent.zeroTime ≤ i) (hv : ∀ t, size t ≤ v)
    (hp : ∀ t, (if positive t then δ*size t else size t) ≤ p)
    (hflux : ∀ t, positive t → ∀ y,
      0 ≤ ⟪I.data.normal t y,I.data.M t y (M.primary t y)⟫_ℝ)
    (hsize : ∀ t y, α*(‖I.data.normal t y‖*‖M.primary t y‖) ≤ δ*size t) :
    let e := k^(-(1/4 : ℝ))
    (∀ x, ‖fderiv ℝ (fun y ↦ F.state.evolution.velocity (0,y)) x -
      fderiv ℝ (fun y ↦ S.evolution.velocity (0,y)) x‖ ≤ i+e) ∧
    ∀ (t : Icc 0 _) x,
      ‖fderiv ℝ (fun y ↦ F.state.evolution.velocity (t,y)) x‖ ≤ CM+v+e ∧
      ‖fderiv ℝ (F.state.evolution.force t) x‖ ≤ CH+2*CM*v+e ∧
      ∀ z, ⟪fderiv ℝ (F.state.evolution.force t) x z,z⟫_ℝ ≤ (I.low.K+(2*CM*p+e))*norm z^2 := by
  let E := S.evolution
  choose h1 h2 using E.exactPacket_derivative_split F.Q M.residual k $ mul_inv_cancel₀ hk.pos.ne'
  choose e1 e2 using F.errors
  rcases M.delta_pos with hd0
  have hs θ := abs_le.2 ⟨(neg_le_neg $ (one_le_inv₀ hd0).2 hd).trans $ profile_deriv_lower δ hd0 θ, by
    rw [(profile_hasDerivAt δ hd0 _).deriv, div_le_iff₀ $ denominator_pos δ hd0 θ, denominator]
    field_simp
    nlinarith [cos_le_one θ, sq_nonneg δ]⟩
  have h3 := hsize
  simp only [← mul_inv_le_iff₀' hd0] at h3
  have hc t x := (norm_le_norm_add_norm_sub' _ _).trans $ add_le_add (le_trans (by
      simp [shearTerm,norm_smul,abs_of_nonneg ha]
      grw [hs]
      linarith) $ h3 t $ E.inverse.normalized t x) $ e1 t x
  constructor
  intro x
  erw [h1 I.parent.zeroTime x, add_sub_cancel_left]
  exact (hc _ _).trans $ by linarith
  intro t x
  let u := I.parent.ell⁻¹ • x
  let y := E.inverse.normalized t u
  set r := I.data.normal t y
  set Mm := I.data.M t y
  specialize e2 t u
  have hM : norm Mm ≤ CM := (congrArg norm $ E.strain_at_normalized_inverse t x).trans_le $ hCM t x
  have := le_trans (norm_nonneg _) hM
  rcases norm_le_norm_add_norm_sub' _ _ |>.trans $ add_le_add (by
    simp [pressureTerm, norm_smul, ← sq, abs_of_nonneg ha]
    rw [mul_right_comm, div_mul_cancel_of_imp $ by simp +contextual]
    grw [abs_real_inner_le_norm, le_opNorm, hs, hM]
    nlinarith [h3 t y] : _ ≤ 2*CM*size t) e2 with hP
  erw [h1 t x, h2 t x]
  and_intros
  grw [norm_add_le, hCM t x, hc t u, hv t]
  linarith
  grw [norm_add_le, hCH t x, hP, hv t]
  linarith
  intro z
  have := E.curvature_at_normalized_inverse t x ▸ I.low.curvature_upper t _ z
  specialize hp t
  simp [inner_add_left]
  split_ifs at hp with h
  rcases mul_nonneg ha $ hflux t h y with hf
  have : α*⟪r, Mm $ M.primary t y⟫ ≤ CM*p := by
    grw [real_inner_le_norm, le_opNorm, hM]
    nlinarith [hsize t y]
  have := div_le_of_le_mul₀ (sq_nonneg _) (sq_nonneg _) $ by simpa [mul_comm] using real_inner_mul_inner_self_le r z
  rcases le_trans (quadratic_le_norm _ z) $ mul_le_mul_of_nonneg_right e2 $ sq_nonneg _ with he
  simp [inner_sub_left, pressureTerm, real_inner_smul_left] at he
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc] at he
  nlinarith [mul_nonneg hf $ div_nonneg (mul_self_nonneg ⟪r, z⟫) $ sq_nonneg ‖r‖, profile_deriv_lower δ hd0 $ k*inner ℝ I.normal y]
  grw [this, quadratic_le_norm, hP, hp]
  linarith
end PacketChoice

open EulerTransversePacketForward EulerPacketParentNormalBudget EulerCylinderPhysicalTensor ExactLiftedPacket ProfileBudget ProfileRegularity in
theorem derivative_bounds
    {D : Data U} {T k R Rc C R0 : ℝ} {a : ℕ → Profile}
    {hT : 0 < T} {hTime} {S : Scales $ Icc 0 T}
    {O} {Co : CoefficientData period T O} {BC : CoefficientBudget Co}
    (NB : NormalBudget D 6 R0)
    {G : ∀ i, i ≤ truncation k → ProfileRegularity T hT.le D.support (a i)}
    (K : ∀ i, i ≤ truncation k → PressureBudget T hT.le D.m₀ (a i) S R i)
    (hG : ∀ i hi, 1 ≤ i → ProfileBudget (G i hi) S R i)
    (hR : 1 ≤ R) (hzero : a 0=0) (hmeanV : (a 1).mean=0) (hmean : (a 1).meanPressure=0)
    (hk : 4 ≤ k) (hbase : tailBase R S.H0 BC.termCost (truncation k) ≤ k^(1/100 : ℝ))
    {A}
    {Q} {residual : ApproximationResidual D.T_pos A}
    (hκ : A.κ=k⁻¹) (hm₀ : A.direction=D.m₀)
    {Pa : Field D.T (coordinatePressure D k $ fieldSum (truncation k+1) k⁻¹ $ assembledPressure (truncation k) a)}
    (hPa : residual.pressure=Pa.toFieldTower)
    (hv : A.approximation=(coordinateField D ((ProfileRegularity.velocityField hT G k⁻¹).changeTime hTime) k).toFieldTower)
    {X Y : Icc 0 D.T → Space → Space}
    (hX : ∀ t x, HasFDerivAt (X t) (D.F t x) x)
    (hXY : ∀ t x, X t (Y t x)=x) (hY : Continuous $ Function.uncurry Y)
    (hdet : ∀ t x, (operatorMatrix $ D.F t x).det=1) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hF : JetBound D.F.field Rc C)
    {t : Icc 0 D.T} {x δ c w b} (hδ : 0 < δ)
    (hfac : ∀ θ, (a 1).high (t,Y t x,θ) = (c*profile δ θ) • w)
    (hb : deriv (deriv fun θ ↦ (a 1).highPressure (t,Y t x,θ)) (k*inner ℝ D.m₀ (Y t x))=b) :
    (‖fderiv ℝ (packetPhysicalVelocity D Q residual k t (Y t)) x-shearTerm c (deriv (profile δ) (k*⟪D.m₀,Y t x⟫)) (D.normal t $ Y t x) w‖ ≤
      initializedGlobalShearCost R S.H0 NB.C/k +
        ‖fderiv ℝ (fun y ↦ k⁻¹ • D.F t (Y t y)
          (Q.pointField t $ cylinderGraph k D.m₀ $ Y t y)) x‖) ∧
    ‖fderiv ℝ (gradient ((exactPacketOfResidual Q residual).graphPotential k t ∘ Y t)) x -
      b • rankOne ℝ (D.normal t $ Y t x) (D.normal t $ Y t x)‖ ≤
      initializedPressureHessianCost NB R S.H0 Rc C/k +
        ‖fderiv ℝ (gradient $ Q.physicalPotential D k Y t) x‖ := by
  subst hTime
  rcases lt_of_lt_of_le four_pos hk with hk0
  rcases (truncation_bounds k $ by linarith).1 with hN
  rcases le_trans zero_le_one hR with hR0
  have hYder x : HasFDerivAt (Y t) (D.FInv t $ Y t x) x := (hX _ _).of_comp_of_leftInverse (by fun_prop) (hasFDerivAt_id x) (.of_forall $ hXY t) $ D.inverse_left _ _
  rcases highPressure_smooth (G 1 hN) t with hs
  have := NB.C_nonneg
  have := sobolevEmbeddingConstant_nonneg 3
  have := fixedVelocityGradeCost_nonneg R S.H0 hR0 2
  rcases hYder x with hYx
  let m0 := D.m₀
  rcases S.high_le_coarse with hc
  rcases le_of_lt S.H0_pos with hH
  have hcY {f : Space → Space} (hf : ContDiff ℝ ∞ f) := (hf.hasStrictFDerivAt nofun).hasFDerivAt.comp x hYx
  let y0 := Y t x
  rcases zb NB.inverse_bound t y0 with hinv
  rcases EulerTransverseParameterRegularity.contDiff_adjoint $ D.FInv.smooth t with hadj
  have hP {L} (hL : ContDiff ℝ ∞ L) {p m} {c : ℝ} := (hcY $ (hL.clm_apply $ physicalField_contDiff k m $ pointField_smooth p t).const_smul c).differentiableAt.hasFDerivAt
  constructor
  rw [((((hcY $ ((G 1 hN).high.smul _).raw_graph_contDiff t k _).differentiableAt.hasFDerivAt.add $ hcY $ physicalField_contDiff k _ $ pointField_smooth _ t).add (hP (D.F.smooth t))).congr_of_eventuallyEq (.of_eq _)).fderiv, add_sub_right_comm, add_sub_right_comm]
  unfold initializedGlobalShearCost initializedRemainderDerivativeCost
  grw [add_div, norm_add₃_le, ← le_abs_self, opNorm_comp_le, hinv, ← norm_iteratedFDeriv_one, physicalTensor_norm_le (pointField_smooth _ _), pow_one, frequencyFactor_le_linear k $ by linarith, D.m₀_unit, (primaryRemainder_bound hT G hG hR hzero hmeanV hN BC k hk hbase).pointField_wordSum_le le_add_self]
  gcongr
  set θ := k*⟪D.m₀,y0⟫
  rcases ((G 1 hN).high.raw_smooth t).differentiable nofun (y0, θ) with hq
  erw [((hq.hasFDerivAt.comp x $ (graphMap k D.m₀).hasFDerivAt.comp x hYx).const_smul k⁻¹).fderiv]
  convert_to ‖k⁻¹ • ((fderiv ℝ (fun y ↦ (a 1).high (t,y)) (y0, θ)).comp $ inl ..).comp (D.FInv t y0)‖ ≤ _ using 2 <;> try rfl
  · ext1 v
    simp only [shearTerm,normalCoefficient_apply,sub_apply,smul_apply,comp_apply,rankOne_apply,graph_decomposition,map_add,map_smul,inl_apply,adjoint_inner_left,(hq.hasFDerivAt.comp_hasDerivAt θ $ (hasDerivAt_const _ _).prodMk $ hasDerivAt_id _).unique $ funext hfac ▸ ((profile_hasDerivAt δ hδ θ).differentiableAt.hasDerivAt.const_mul c).smul_const w]
    match_scalars
    all_goals field_simp
    simp
  grw [norm_smul, opNorm_comp_le, opNorm_comp_le, norm_inl, hinv, ((unnorm (hG 1 hN le_rfl).high $ hc 1 le_rfl).mono_amplitude hR0
    (le_mul_of_one_le_left (sq_nonneg _) $ by norm_num)).fixed_velocity_grade hR0 hH |>.raw_fderiv_le _]
  simp [majorant, abs_of_pos hk0, div_eq_inv_mul]
  norm_num
  simp [majorant]
  field_simp
  linarith
  rfl
  ext1
  simp [packetPhysicalVelocity_eq D Q residual hk0.ne' hv,physicalField,Budget.pointField,Field.toFieldTower_pointField_raw,cylinderGraph]
  rcases hκ ▸ mul_inv_cancel₀ hk0.ne' with hkk
  let a1 := angularDerivative fun y ↦ (a 1).highPressure (t,y)
  have hd : ContDiff ℝ ∞ a1 := (hs.fderiv_right le_rfl).clm_apply contDiff_const
  let z := graphMap k m0 y0
  have hb' : angularDerivative a1 z = b := by
    have e {f z} (hf : ContDiff ℝ ∞ f) : angularDerivative f z = _ := symm ((hf.hasStrictFDerivAt nofun).hasFDerivAt.comp_hasDerivAt _ (hasFDerivAt_prodMk_right _ _).hasDerivAt).deriv
    rw [e hd, ← hb]
    congr
    ext
    exact e hs
  let n := adjoint (D.FInv t y0) m0
  erw [((((((((hd.hasStrictFDerivAt nofun).hasFDerivAt.comp x $ (graphMap k m0).hasFDerivAt.comp x hYx).smul $ hcY $ D.normal.smooth t).const_smul k⁻¹).congr_fderiv (show _ = b • rankOne ℝ n n + k⁻¹ • ((a1 z • fderiv ℝ _ y0 + (fderiv ℝ a1 z ∘L inl ..).smulRight n) ∘L _) by
    ext1
    simp [← hb', angularDerivative, graph_decomposition, n, z, adjoint_inner_left, -Prod.smul_mk]
    match_scalars
    all_goals field_simp
    all_goals ring)).add (hP hadj)).add (hP hadj)).congr_of_eventuallyEq (.of_eq _)).fderiv, add_sub_right_comm, add_assoc, add_sub_cancel_left, funext (Q.physicalPotential_gradient D X Y hX hXY hY k hkk t)]
  rcases ((unnorm (K 1 hN).angular_bound $ hc 1 le_rfl).mono_amplitude hR0 (le_mul_of_one_le_left (sq_nonneg _) $ by norm_num)).fixed_velocity_grade
    hR0 hH with hA
  unfold initializedPressureHessianCost fastHessianCost
  grw [norm_add_le, norm_add_le, add_div]
  gcongr
  have := NB.Rc_nonneg
  rcases hA.pointField_wordSum_le le_add_self t 0 (z.1,z.2) with hval
  rcases hA.raw_fderiv_le le_add_self t z with hda
  rcases NB.normal_bound 0 t with hn
  rcases NB.normal_bound 1 t with hnd
  simp_rw [pressureJet_angle] at hda
  erw [fderiv_smul_const (hd.differentiable nofun _)] at hda
  simp [D.m₀_unit, majorant,
    Field.toFieldTower_pointField_raw, norm_smul, pressureJet_angle, -norm_eq_abs, ← angularDerivative.eq_1] at hda hn hnd hval
  grw [norm_smul, opNorm_comp_le, norm_add_le, norm_smul, norm_smulRight_apply, opNorm_comp_le, norm_inl, hnd, hinv, hn, hval, hda]
  simp_all [abs_of_pos]
  field_simp
  linarith
  apply (force 1 hRc hC _ _ hdet hF hYder _ (pointField_smooth _) (fun n s z ↦ le_of_le_of_eq ((Field.wordBound_evaluateRemainder hN hR S.H0_one_le BC.one_le_termCost hk hbase (covectorGradeField hT _ G K) ?_ ?_).pointField_wordSum_le le_add_self s n z) $ symm $ mul_assoc ..) (fun _ ↦ hadj) _ (fun n _ ↦ adjoint_bound (D.FInv.smooth t) (coefficientInverse_bound hdet D.inverse_left hRc hC hF · t) n) le_rfl).trans_eq
  any_goals positivity
  simp [physicalFixedCost]
  field_simp
  linarith
  rotate_left
  apply Field.wordBound_assembleFamily
  any_goals rintro (_ | j) hj
  any_goals
    try apply (Field.wordBound_of_zero _ 6 R _).mono_amplitude hR0
    all_goals simp_all [covectorGrades, assemble, shiftUp, pressureGradient, angularPressure, pressureJet_zero, S.H0_one_le]
    all_goals done
  rw [two_mul]
  apply (unnorm (K _ hj).mean_bound $ S.mean_le_coarse _).mono_shift hR _ _ |>.add $ unnorm (K _ hj).angular_bound $ hc _ le_add_self
  positivity
  unfold meanShift highShift
  omega
  exact unnorm (hG _ hj le_add_self).pressure $ hc _ le_add_self
  rfl
  ext1
  erw [gradient_pullback _ _ _ (hYder _)
      $ (graphPotential_smooth _ k hkk t).differentiable nofun _,
    graphPotential_gradient _ k hkk, add_pointField]
  unfold physicalField cylinderGraph
  simp_all [Field.toFieldTower_pointField_raw]
  have hm {z} i hi := And.intro ((meanPressure_smooth (G i hi) t).differentiable nofun z) ((highPressure_smooth (G i hi) t).differentiable nofun z)
  unfold assembledPressure coordinatePressure pressureGradient
  rw [pressureJet_fieldSum]
  simp_all +contextual [pressureJet_assemble, ne_of_gt hk0, smul_smul, covectorGrades, fieldSum_eq, evaluate_assemble, pow_two, mul_assoc, mul_add]
  open Finset in simp_all +contextual [evaluate, sum_add_distrib, sum_smul, smul_smul, angularPressure, pressureGradient, finsetSum_comp, Prod.snd_sum, sum_eq_zero, (G · · |>.meanPressure_angle t), assemble_interior, pressureJet_zero]
  simp [graphMap_apply, a1, pressureJet_angle, angularDerivative]
  abel
  intros
  unfold assemble shiftUp truncate
  repeat' split
  all_goals simp_all

section
open EulerPacketInitializedCost EulerPacketTimeProfile.Scales EulerParentInitializedRadius EulerPacketParentTransverseCosts ProfileRegularity ProfileParity Field EulerMeanPacketProvider





attribute [local simp] forwardInitializedProfiles sourceProfiles profiles_one homogeneousPrimary primaryProfile pressureGradient pressureJet_zero InitialData.zero HistoryData.forcingPath homogeneousForcing zeroForcing majorant step sourceOperators

theorem exists_forwardPacketChoice (I : PacketStageInput) {δ} hdelta ξ {α k} hk {nextEll} hnext hnext1 (hd1 : δ ≤ 1) (ha : 0 < α)
    {Cp child} (hCp : 0 ≤ Cp) (hchild : 0 ≤ child)
    g (hg : GrowthBounds I.data Cp α (8*exp 6*δ*child) g)
    (hfrequency : frequencyConstant*(I.parameterSize 0 Cp δ ξ child)^frequencyPower ≤ smallPower k)
    (hK : I.label.K ≤ k) (hell : I.parent.ell⁻¹ ≤ k^(3/4 : ℝ)) :
    Nonempty (PacketChoice (forwardModel δ hdelta ξ α k hk) I.state nextEll hnext hnext1) := by
  rcases I.size_bounds ξ le_rfl hCp hdelta hchild with ⟨hX,hKp,-,hI,hC,hL,hD,hN,hh⟩
  rcases hg with ⟨g1,g2,g3,g4⟩
  let A := I.parent
  let K := I.label.K
  let M := I.meanData
  let D := I.data
  rcases coefficientRadius_nonneg K with hR0
  rcases frameAmplitude_nonneg K with hF0
  rcases gradientAmplitude_nonneg K with hE0
  rcases physicalCost_nonneg K Cp hCp with hP0
  rcases I.label.grad with ⟨b1,b2,-⟩
  rcases inputEnvelope_bounds I.label.K_one hKp with ⟨hW,_,hL',_,hP⟩
  rcases leaf_bounds _ $ le_trans zero_le_one I.label.K_one with ⟨-, h⟩
  rcases primitiveLift_bounds _ $ le_trans zero_le_one hW with hb
  have := fwd3 hR0 hF0 hE0 6 1 D.T_nn zero_le_one hP0 $ by norm_num
  let V : EulerTransversePacketForward.Budget D LiftAxis 6 := ⟨g, g1, g2, _, measurableSet_ball,
    isOpen_ball, subset_halfBall, by simp +contextual [le_of_lt], _, _, _, _, _,
    sourceRadiusEnvelope _, hR0, hF0, hE0, hP0, b1, b2,
    irb2 hR0 $ D.frameLower_inv_le_of_frame A.frame_det $ zb b1,
    sourceEnvelope_one _ hX, ?_, ?_, ?_,
    propagator_bound_of_deformation _ halfBall g1 hCp hF0 g3 (by
        intros
        apply A.frame_det)
      $ by
        intros
        apply zb b1⟩
  any_goals
    simp only [sourceRadiusEnvelope, coefficientRadius_eq] at *
    nlinarith [weakEnvelope_nonneg _ $ le_trans zero_le_one hb.1,
      forward_cost_le hW D.T_nn I.total_le_one zero_le_one hW hR0 hF0 (by linarith) hE0 (by linarith) hP0 (hP Cp hCp hC) $ by linarith]
  let L := V.enlargeRadius (I.sharedRadius _) le_sup_left
  let NB := I.sharedNormal V.R
  let LM := I.sharedMean V.R
  let BC := forwardCoefficientBudget M D rfl NB
  rcases (I.commonPrimitives BC hKp hI
    hL le_rfl (show V.Ri ≤ _ by linarith) hD hN rfl rfl).mono (profileEnvelope_bounds _ hX).1 with hW
  rcases forwardInitializedRadius_guards LM L NB BC δ ξ with ⟨W, WM, WP, hR, hcost, hRc⟩
  set J := forwardInitializedLinearBudget LM L NB BC δ ξ
  have := J.radius_one
  rcases ofTimeProfile_growth g1 rfl ha with hg
  rcases I.state.odd with hO
  rcases hO.frame_even with hF
  let Z := InitialData.zero D
  let C := sourceCoefficientData M Z rfl
  have H i (_ : i ≤ truncation k) := sourceProfiles_parity M D Z
    (initialData D hdelta (α • ξ) subset_rfl) rfl ⟨hF, hO.first_even, hO.curvature_even, hO.first_even _⟩ symmetric hF hO.strain_even
    (by simp [Z]) (terminal_reflection _ hdelta _) i
  rcases sourceCoefficientEven M D Z hF hO.strain_even with E
  set S := ofTimeProfile g1 rfl ha
  have gradeBudgets p (hp : 1 ≤ p) : Nonempty (PressureBudget _ M.T_nn I.normal (forwardInitializedProfiles M D hdelta ξ subset_rfl α p) S J.R p) ∧
      ProfileBudget (forwardWitness δ hdelta ξ α p) S J.R p := by
    open ContinuousMap ProfileBudget Forcing EulerTransversePacketForward.Budget in
    induction p using Nat.strong_induction_on
    rename_i p ih
    rcases hp.eq_or_lt with rfl | (hp : 2 ≤ p)
    · rcases grade_fields (G := homogeneousForcing D) _ WP ha 0 20 (by decide) (by intro; simp; positivity [WP.data_nonneg, this]) (initialData_common_radius D δ hdelta (α • ξ) subset_rfl _ standard_norm_TransversePacketJoinedBounds _ hd1 hR · |>.trans_eq $ by
          rw [norm_smul, norm_of_nonneg ha.le]
          ring!) with hw
      refine ⟨?_, .of_profile_eq (.of_wave M.T_pos (.changeTime (.primary (homogeneousForcing D) _ _ rfl) rfl _) (ext S.high_one ▸ hg) (vectorField_time _ _) rfl rfl rfl hw ⟨zero_bound this zero_le_one ?_, zero_bound this zero_le_one ?_⟩) (profiles_one ..).symm⟩
      simp
      refine ⟨.congr (.zero _) ?_, (angularGradientField _ (scalar_eq_pointField _ _) _).changeTime rfl, zero_bound this zero_le_one ?_, time_back (ext S.high_one ▸ hg) hw.angular rfl⟩
      all_goals simp [rawTimeDerivative]
    obtain ⟨⟨Q,hQ⟩, hM, _, hHF⟩ := meanCore WM BC rfl hRc hcost hp (ih · · · |>.2) (by simp) (by simp) $ by
      intros
      apply source_high_tangent (M := M) rfl
    rcases S.high_timeProfile_eq _ hg p with hP
    rcases S.gradeFactor_pos ha p with hpos
    rcases grade_fields (G := Classical.choice ⟨HF rfl C rfl (fun i _ ↦ sourceProfileWitness M rfl Z _ i) hp⟩) (I := .zero D) _ W hpos _ (highShift p) (by unfold highForceShift highShift; omega) ((hHF.normalized_changeTime rfl _ (smul_profile_pos g1 hpos) hP).changeProfile _ g1 hpos.le (by simp) |>.transfer $ (forcingField _).normalized D.T_nn _ g1) (by intro; simp; positivity [WP.data_nonneg, this]) with hw
    rcases source_step (M := M) rfl Z (Iprimary := initialData D hdelta (α • ξ) subset_rfl) hp with h'
    refine ⟨?_, .of_profile_eq (.of_wave M.T_pos (h' ▸ sourceProfileWitness M rfl _ _ p) hP (vectorField_time _ _) rfl rfl rfl hw $ ((profiles_step _ hp).symm.trans h' ▸ hM) _) h'.symm⟩
    simp [profiles_step, hp]
    erw [EulerTransversePacketProvider.highSolve, dite_eq_left ⟨HF rfl C rfl (fun i _ ↦ sourceProfileWitness _ rfl _ _ i) hp⟩]
    exact ⟨Q, (angularGradientField _ (scalar_eq_pointField _ _) _).changeTime rfl, hQ, time_back hP hw.angular rfl⟩
  cases id hW
  refine uniformCore hk hnext hnext1 (Kc := stageBudget NB hR0 hF0 hE0 b1 b2)
    BC this _ ?_ ?_ (envelope_of_primitive ?_ (by apply canonicalRadius_le_envelope <;> assumption) (ofTimeProfile_H0_le g1 rfl ha ?_ fun t ↦ le_trans (g4 t) $ by
    simpa using profile_amplitude_le hX hd1 hchild hh le_rfl $ le_trans zero_le_one V.radius_one)
      ?_ BC.twice_multiplierCost_le
      $ by apply correctionBudget_bounds <;> bound) (le_trans (frequency_bound _ hX) hfrequency)
    ?_ ?_ ?_ ?_ ?_ hell
    rfl
    (gradeBudgets · · |>.2) ?_ rfl (by intros; apply Forcing.vector_tangent) (by intros; rfl) rfl
    (by
      intro t
      erw [path_eq_of_same_raw _ $ (pullField C.inverse (sourceProfileWitness M rfl Z _) ?_ _ _).smul k]
      apply Submodule.smul_mem
      apply pullField_mem rfl I.agreement
      exact A.packetPosition_contDiff t
      intro
      apply HasFDerivAt.fderiv
      apply A.packetPosition_spatial
      apply A.frame_det
      intros
      apply source_high_tangent rfl
      intro i
      cases i <;> simp [↓source_step (M := M) rfl Z, Forcing.vector_mean_zero, divergence, D]
      intro
      apply Forcing.inverse_vector_divergence
      simp)
    (by
      intro Q hb t x
      erw [funext $ A.packetCorrectionVelocity_apply _ _ k _ t,
        funext $ A.packetCorrectionPressure_apply _ _ k _ t]
      refine derivative_bounds (forwardInitializedNormalBudget LM L NB BC δ ξ)
          ?_ (fun _ _ h ↦ (gradeBudgets _ h).2)
          this ?_ ?_ ?_ hk.four hb
          rfl rfl
          rfl rfl
          A.packetPosition_spatial
          I.inverse.normalized_right I.inverse.normalized_continuous A.frame_det hR0 hF0 b1
          hdelta (by intro; simpa using! vector_factorization ..) $ by
            rw [← deriv_const_mul_field]
            congr
            ext
            simp
            erw [scalar_angle, vector_factorization]
            simp [inner_smul_right]
            ring
      intro i _
      cases i
      swap
      exact (gradeBudgets _ le_add_self).1.some
      fconstructor
      all_goals
        try refine .congr (.zero _) ?_
        try apply ProfileBudget.zero_bound this zero_le_one
        simp)
    hR0 hF0 b1 hK
    ⟨metricTower_even D hF,linearTower_even D hF hO.strain_even,quadraticTower_odd D hF _,
      (neg_eq_iff_eq_neg.2 $ reflectionOdd_of_raw (((velocity_odd H _).matrix_apply _ E.inverse).smul k) ·),
      (neg_eq_iff_eq_neg.2 $ ((reflectionOdd_of_raw $ residualTail_odd M.T_pos (fun i _ ↦ forwardWitness ..) H
          C E (by simp)).multiply _ E.inverse).smul k ·)⟩
  all_goals assumption

end

variable (I : PacketStageInput) {τ} (htau : 0 < τ) (ht : τ < I.parent.T)
  (ξ) {δ : ℝ} (hd : 0 < δ)

attribute [local simp] initializedProfiles joinedSourceProfiles profiles_one joinedTerminalPrimary primaryProfile

abbrev joinedModel α {k} (hk : UniversalFrequency k) :
    PacketModel I hk
      (fun x ↦ (I.history htau ht).coefficients.labelCoordinate x ξ ⟨0,le_rfl,htau.le⟩) δ α :=
  let B := I.history htau ht
  PacketModel.ofProfiles hd (fun i _ ↦ initializedProfileWitness I.meanData rfl B
     hd ξ subset_rfl α i)
    (initializedNormalizedField I.meanData rfl B  hd ξ subset_rfl α (truncation k) k)
    (initializedNormalizedResidualField I.meanData rfl B  hd ξ subset_rfl α I.agreement
      (truncation k) (truncation_bounds k hk.one_le).1 k hk.four)
    (initializedApproximationResidual I.meanData rfl B  hd ξ subset_rfl α I.agreement ..)
    rfl fun i _ ↦ by
      rcases i with _ | _ | p <;> simp
      erw [jsolve rfl (joinedTerminalPrimaryWitness _ rfl ..) le_add_self]
      apply EulerMeanPacketProvider.Forcing.initial_vector_support

variable (k) (hk : UniversalFrequency k)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

open EulerPacketInitializedCost EulerPacketTimeProfile.Scales EulerPacketPrimaryFactorization EulerPacketPrimaryPressure


theorem exists_geometryJoinedChoice
    {F : SourceFrame I.data τ} {A : GeometryParameters F} (G : PhysicalGeometryData A)
    {H} (hd1 : δ ≤ 1) (hH : 0 < H) (hray : G.s₀⁻¹ ≤ I.data.frameBound)
    (hfrequency : frequencyConstant*(joinedSize I (F := F) ξ (δ := δ) (H := H))^frequencyPower ≤ smallPower k)
    (hK : I.label.K ≤ k) (hell : I.parent.ell⁻¹ ≤ k^(3/4 : ℝ)) :
    Nonempty (PacketChoice (joinedModel I htau ht ξ hd (G.amplitude δ H) hk) I.state nextEll hnext hnext1) := by
  rcases joined_primitives I htau ht G ξ hd hd1 hH hray with ⟨L,NB,LM,hW,hprofile,-⟩
  let α := G.amplitude δ H
  rcases div_pos (mul_pos hd hH) G.target_positive with ha'
  let P := I.parent
  let BC := joinedCoefficientBudget I.meanData rfl (I.history htau ht) NB
  rcases initializedRadius_guards LM L NB BC δ ξ with ⟨wj, wm, wp, h1, h2, h3⟩
  rcases ofTimeProfile_growth L.fullProfile_pos rfl ha' with hg
  rcases initialized_profile_budgets _ rfl _ hd ξ subset_rfl α
    _ _ _ wj wm BC h3 h2 hd1 ha' h1 wp _ hg with hp
  rcases le_trans BC.one_le_termCost h2 with hR1
  rcases I.state.odd with hO
  refine uniformCore hk hnext hnext1
    BC hR1 (initializedNormalBudget ..) hW.one hW.coefficient_cost (actual_parameters _ hd hW $ ofTimeProfile_H0_le L.fullProfile_pos rfl ha' hW.one hprofile) (le_trans (frequency_bound _ (joinedSize_bounds I htau (A := A) ξ hd hH).1) hfrequency)
    hW.linear_radius hW.linear_frame hW.normal_radius hW.normal_amplitude hW.normal_inverse hell
    rfl
    hp h3 rfl (joinedTerminalPrimary_tangent (M := I.meanData) rfl) (by intros; rfl) rfl
    (by
      intro t
      let t' : EvolutionInterval I.meanData.T := ⟨t, t.2⟩
      apply Submodule.smul_mem
      erw [Field.path_eq_of_same_raw _ $ (pullField (joinedSourceCoefficientData I.meanData (I.history htau ht) rfl).inverse (initializedProfileWitness _ rfl _ hd ξ subset_rfl α) (profiles_zero _ _) ..).changeTime rfl, Field.changeTime_apply _ rfl t']
      apply pullField_mem rfl I.agreement
      exact P.packetPosition_contDiff t
      intro
      apply HasFDerivAt.fderiv
      apply P.packetPosition_spatial
      apply P.frame_det
      intros
      apply joinedSource_high_tangent_all rfl
      unfold initializedProfiles joinedSourceProfiles
      intro i
      cases i
      · simp [divergence]
        exact ⟨rfl, (Wave.vector_mean_zero _ _ ·)⟩
      erw [jsolve rfl (joinedTerminalPrimaryWitness _ rfl ..) le_add_self]
      simp [EulerMeanPacketProvider.Forcing.inverse_vector_divergence]
      exact (Wave.vector_mean_zero _ _ ·))
    (fun Q hb t x ↦ by
      erw [funext $ P.packetCorrectionVelocity_apply _ _ k _ t,
        funext $ P.packetCorrectionPressure_apply _ _ k _ t]
      refine derivative_bounds _
          ?_ (fun i _ ↦ hp i)
          hR1 ?_ ?_ ?_ hk.four hb
          rfl rfl
          rfl rfl
          P.packetPosition_spatial
          I.inverse.normalized_right I.inverse.normalized_continuous P.frame_det L.Rc_nonneg L.C₀_nonneg L.frame_bound
          hd (by intro; simpa using! vector_factorization_scaled ..)
          $ by simpa using! scalar_second_deriv ..
      intro i _
      cases i
      swap
      exact (initialized_grade_budgets wj wm h3 h2 hd1 ha' h1 wp hg _ le_add_self).2.some
      fconstructor
      all_goals
        try refine .congr (.zero _) ?_
        try apply ProfileBudget.zero_bound hR1 zero_le_one
        simp [pressureGradient, pressureJet_zero])
    L.Rc_nonneg L.C₀_nonneg L.frame_bound hK ?_
  apply initializedCorrectionParityData
  exact ⟨hO.frame_even, hO.first_even, hO.curvature_even, hO.first_even _⟩
  exact symmetric
  exact hO.frame_even
  exact hO.strain_even
  exact fun t ↦ hO.curvature_even _
  exact hk.four

end EulerParentPacketFrames
-- Merged_PacketLowConstants
namespace EulerPacketLowConstants

/-! Fixed low-order constants are chosen before the stage and base scale.
Their slack absorbs the universal good-time and first-packet ratios. -/

open EulerBaseDatum

def gradientConstant  := 8*(1+initialCoefficientCost+firstRatio+goodRatio)
def hessianConstant  := 8*(1+initialCoefficientCost+2*gradientConstant*(firstRatio+goodRatio))
def frameConstant  := 1+gradientConstant+hessianConstant

theorem gradient_properties : 4 ≤ gradientConstant ∧
    initialCoefficientCost+firstRatio+1 ≤ gradientConstant ∧ 4*goodRatio ≤ gradientConstant := by
  grind [gradientConstant, initialCoefficientCost_nonneg, firstRatio_pos, goodRatio_pos]

theorem gradient_nonneg : 0 ≤ gradientConstant := le_trans zero_le_four gradient_properties.1

theorem hessian_properties : 4 ≤ hessianConstant ∧
    initialCoefficientCost+2*initialCoefficientCost*firstRatio+1 ≤ hessianConstant ∧
    8*gradientConstant*goodRatio ≤ hessianConstant := by
  unfold hessianConstant
  and_intros
  all_goals nlinarith [initialCoefficientCost_nonneg, firstRatio_pos, goodRatio_pos, gradient_properties]

theorem hessian_nonneg : 0 ≤ hessianConstant := le_trans zero_le_four hessian_properties.1

theorem frame_properties : 1 ≤ frameConstant ∧ gradientConstant ≤ frameConstant ∧
    gradientConstant^2+hessianConstant ≤ frameConstant^2 := by
  unfold frameConstant
  and_intros
  all_goals nlinarith [gradient_nonneg, hessian_nonneg]

end EulerPacketLowConstants
open EulerPacketLowConstants
-- Merged_NormalPacketFrequencyGuards
namespace EulerParentPacketParameterCaps



variable (CM)
def terminalConstant CH :=
  8*(activationConstant CM CH+1)*(1+3*(1+embeddingCost)^2)

def boundaryConstant  := boundaryLocalizationC1*(CM+2)+1

theorem boundaryConstant_pos : 0 < boundaryConstant gradientConstant := by
  unfold boundaryConstant
  positivity [boundaryLocalizationC1_nonneg, gradient_nonneg]

end EulerParentPacketParameterCaps
open EulerParentPacketParameterCaps

namespace EulerNormalPacketParameters

open EulerPacketParameterEnvelope

def terminalCap  := 1+terminalConstant gradientConstant hessianConstant
def sourceConstant C :=
  constant C (boundaryConstant gradientConstant) terminalCap

theorem terminalCap_one : 1 ≤ terminalCap := le_add_of_nonneg_right $ by
  unfold terminalConstant activationConstant
  positivity [hessian_nonneg]

theorem sourceConstant_pos C : 0 < sourceConstant C := by
  unfold sourceConstant constant
  positivity [boundaryConstant_pos, terminalCap_one]

def envelope J C X n := parameterEnvelope J (sourceConstant C) 320 20 1000 X n

def frequencySpec C :=
  frequencyCostSpec (1+frequencyConstant) (sourceConstant C) 320
    (add_pos one_pos frequencyConstant_pos) (sourceConstant_pos C)
    20 1000 (frequencyPower+1) (theta/100) $ by norm_num [theta]

end EulerNormalPacketParameters

-- Merged_PacketInductionScales
/-! A single scale choice for the first packet and every normal stage.
The record contains only numerical inequalities and convergent series;
it does not assume the existence of a packet or of a future frame. -/

namespace EulerBaseDatum


variable (J D) (X : ℝ)

def firstFrequencyCost  :=
  frequencyConstant*(EulerParentInitializedRadius.parameterSize solutionLabelConstant 0 (baseHorizon J X)⁻¹ 2 0 (X^(-1010 : ℝ)) 1+X^1000)^frequencyPower

def firstFrequencyPower  := 1010*frequencyPower

def literalInitialError  := (X^D)^(-(1/4 : ℝ))

def literalInitialPressureCost  :=
  2*initialCoefficientCost*X^(-1010 : ℝ)*(X^1000*firstRatio)+literalInitialError D X

end EulerBaseDatum

open EulerBaseDatum EulerPacketLowConstants EulerParentPacketParameterCaps
namespace EulerPacketInductionScales

open EulerNormalPacketParameters

def activationMargin  :=
  1/(32*(activationConstant gradientConstant hessianConstant+1))

theorem activationMargin_pos : 0 < activationMargin := by
  unfold activationMargin activationConstant
  positivity [hessian_nonneg]

def stepCost J X n :=
  2*gradientConstant*goodRatio*goodCost J (scaleSequence J X) n+
    (badCost J 4 gradientConstant gradientConstant hessianConstant 80 (scaleSequence J X) n+
      (frequency J X n)^(-(1/4 : ℝ)))

structure Scales (c B) where
  J : ℕ
  D : ℕ
  X : ℝ
  δ : ℝ
  stage_large : 3 ≤ J
  x_large : 8 ≤ X
  delta_small : δ ≤ 1/16
  delta_activation : (2*frameConstant+1)*δ ≤ activationMargin
  actual : ActualBounds J D 4 c X δ
  radius_small : baseRadius X ≤ 1/4
  local_time : baseHorizon J X ≤ initialTime
  label_frequency : solutionLabelConstant ≤ X^D
  radius_frequency : (baseRadius X)⁻¹ ≤ (X^D)^(3/4 : ℝ)
  seed_source_frequency : firstFrequencyCost J X ≤ smallPower (X^D)
  pressure_small : literalInitialPressureCost D X ≤ 1/4
  frequency_guard : ∀ n, UniversalFrequency (previousFrequency J D X n) ∧ B ≤ previousFrequency J D X n
  frequency_cost_le : ∀ n, (frequencySpec 4).cost J (scaleSequence J X) n ≤ δ
  correction_series : SmallSeries (fun n ↦ (frequency J X n)^(-(1/4 : ℝ))) δ
  step_series : SmallSeries (stepCost J X) (3*δ)
  renewal_series : SmallSeries (renewalCost J D 4 c frameConstant X) $ 1/4
  localized : baseGuardCost J (initialCoefficientCost+1) (initialCoefficientCost+1)
    gradientConstant boundaryLocalizationC2 X ≤ 1/2
open EulerPacketBaseScales EulerPacketStageCost Asymptotics CostSpec in
theorem exists_scales (c B) (hc : 0 ≤ c) : Nonempty $ Scales c B := open Nat SmallSeries EulerParentInitializedRadius in by
  have W {f δ η} (h : SmallSeries f δ) (hle : δ ≤ η := by linarith) := mk h.1 h.2 $ le_trans h.3 hle
  rcases exists_nat_gt $ max 2000 $ firstFrequencyPower/(theta/100) with ⟨D, hd⟩
  rcases max_lt_iff.1 hd with ⟨hD, hd⟩
  rcases mul_nonneg (mul_nonneg zero_le_two gradient_nonneg) goodRatio_pos.le with hM
  have hE : 0 ≤ errorConstant frameConstant := by
    unfold errorConstant neighborStabilityConstant
    positivity
  rcases exists_pos_mul_lt (lt_min activationMargin_pos one_pos) (16*frameConstant+8*errorConstant frameConstant) with ⟨δ, hd', hm⟩
  rcases lt_min_iff.1 hm with ⟨_, _⟩
  have := mul_nonneg hE hd'.le
  have := mul_le_mul_of_nonneg_left frame_properties.1 hd'.le
  rcases exists_pos_mul_lt hd' (gradientConstant*goodRatio+19) with ⟨η, heta, hgood⟩
  have := mul_nonneg hM heta.le
  have key s : ∀ᶠ J in atTop, ∀ᶠ X in atTop, SmallSeries (cost s J $ scaleSequence J X) η := by
    cases s
    rename_i d B N a b c C p q hB haN hb hC
    rcases eventually_atTop.1 $ (mul_zero c ▸ (stage_ratio_tendsto d.succ d _ _ hB).const_mul c).eventually_le_const $ div_pos hb two_pos with ⟨K, hK⟩
    filter_upwards [eventually_gt_atTop $ d + K, eventually_ge_atTop $ 2 ^ (N + 1), eventually_ge_atTop 1] with J hJ' hN h1
    -- compare with the base scale 1: x_n(X) = X x_n(1), so cost_n(X) ≤ X^q e^{-mX} e^m cost_n(1), m = b/2/J^N
    rcases quadratic_growth_pos J h1 _ one_pos (scaleSequence_succ J 1) with hxp
    have G n : 1 / J ^ N ≤ scaleSequence J 1 n / ↑(J + n) ^ N :=
      n.rec (by simp) fun n ih ↦ ih.trans $ by linarith [scale_doubles (fun _ ↦ by bound) (by grind) hxp (scaleSequence_succ J 1) N n $ by norm_cast; omega, show (0:ℝ) ≤ 1 / J ^ N by positivity]
    have hlin X n : scaleSequence J X n = X * scaleSequence J 1 n :=
      n.rec (by simp) fun n ih ↦ by simp [scaleSequence_succ, ih, mul_left_comm]
    obtain ⟨T, hT⟩ := polynomial_source_scale_summable J d _ (by omega) one_pos (scaleSequence_succ J 1) _ _ c _ p q hB hb hC
    filter_upwards [(((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q (b / 2 / J ^ N) $ by positivity).mul_const $ exp (b / 2 / J ^ N)).mul_const T).eventually_le_const $ by simpa using heta, eventually_ge_atTop 1] with X hX hX1
    refine mono ⟨fun n ↦ by positivity [hxp n], (hT.mul_left _).summable, (hT.mul_left _).tsum_eq.trans_le hX⟩ (fun n ↦ by unfold cost monomialCost; rw [hlin]; positivity [hxp n]) fun n ↦ ?_
    unfold cost monomialCost
    rw [hlin X n, mul_pow, rpow_natCast, mul_div_assoc, mul_div_assoc]
    have := hxp n
    have h4 := mul_le_mul_of_nonneg_right (show c * (↑(J + n) ^ a / ↑(J - d + n) ^ B) ≤ b / 2 by
        convert hK (J - d.succ + n) (by omega) using 5
        all_goals first | rfl | omega) $ show 0 ≤ scaleSequence J 1 n / ↑(J + n) ^ a by positivity
    rw [mul_assoc, div_mul_div_cancel₀' $ by positivity] at h4
    have hy := (G n).trans $ show _ ≤ scaleSequence J 1 n / ↑(J + n) ^ a by
      gcongr
      exact_mod_cast rpow_le_rpow_of_exponent_le (by bound : (1:ℝ) ≤ ↑(J + n)) haN
    generalize scaleSequence J 1 n / ↑(J + n) ^ a = y at *
    generalize scaleSequence J 1 n / ↑(J - d + n) ^ B = z at *
    have : rexp (-b * (X * y) + c * (X * z)) ≤ rexp (-(b / 2 / J ^ N) * X) * rexp (b / 2 / J ^ N) * rexp (-b * y + c * z) := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      simp only [div_eq_mul_inv] at *
      nlinarith [mul_le_mul_of_nonneg_left hy hb.le]
    exact (mul_le_mul_of_nonneg_left this $ by positivity).trans_eq $ by ring
  rcases universal_frequency_eventually.and $ eventually_ge_atTop B with hf
  rcases (tendsto_exp_atTop.eventually hf).exists_forall_of_atTop with ⟨L, hL⟩
  rcases ((eventually_all.2 (key $ sourceCostSpec 4 c one_le_ofNat 60 ·)).and $ (eventually_all.2 (key $ ![frequencySpec 4, .of 1 3 2 2 (1/4) 0 1 0 0, .of 1 4 0 0 (1/8) (degree*80+2)
      (badCoefficient 4 gradientConstant gradientConstant hessianConstant) 10 10 $ by
        unfold badCoefficient
        positivity [badConstant_pos, gradient_nonneg, hessian_nonneg], .of 0 3 2 2 1 0 (exp L) 0 0] ·)).and $ eventually_ge_atTop 3).exists with ⟨J, hJ', hJ'', hJ⟩
  rcases one_le_of_lt hJ with hJ1
  have hpe k m : ∀ᶠ X in atTop, X^k ≤ exp (X/↑(J-1)^m) := by
    simpa [div_eq_inv_mul] using (isLittleO_pow_exp_pos_mul_atTop k $ inv_pos.2 $ pow_pos (cast_pos.2 (tsub_pos_of_lt $ one_lt_two.trans hJ)) m).eventuallyLE.mono fun _ ↦ le_of_abs_le
  apply (@eventually_const ℝ atTop _ _).1
  rcases (tendsto_rpow_neg_atTop (y := 498) ofNat_pos).const_mul (6*J^2 : ℝ) with hS
  rcases tendsto_rpow_neg_atTop (y := 1000) ofNat_pos with hR
  rcases hS.mul $ ((((hS.div_const 2).add_const 1).const_mul $ initialCoefficientCost+1).add $ (hR.pow 2).const_mul $ boundaryLocalizationC2*gradientConstant).add $ (hR.pow 3).const_mul $ 2*boundaryLocalizationC2 with hG
  norm_num at hG
  rcases base_power_decay (8*J^2) with hb
  filter_upwards [eventually_all.2 hJ', eventually_all.2 hJ'',
    hpe 1000 7, hpe D 4,
    ((((hb (-500) 61 0 $ by norm_num).const_mul 128).add $ hb (-D/4) 60 0 $ by linarith).const_mul 16).eventually_le_const $ by simpa using heta,
    eventually_ge_atTop 48000, eventually_ge_atTop 1, eventually_gt_atTop 0, eventually_ge_atTop 0,
    hS.eventually_le_const $ by simpa using initialTime_pos, hR.eventually_le_const $ one_div_pos.2 four_pos,
    hG.eventually_le_const one_half_pos, (tendsto_pow_atTop $ ne_of_gt $ cast_pos.1 $ hD.trans' $ by norm_num).eventually $ hf.and $ eventually_ge_atTop solutionLabelConstant,
    (_root_.tendsto_rpow_atTop $ sub_pos.mpr $ (div_lt_iff₀ $ by norm_num [theta]).1 hd).eventually_ge_atTop $ frequencyConstant*(7+solutionLabelConstant)^frequencyPower,
    (((hb (-1010) 0 1000 $ by norm_num).const_mul $ 2*initialCoefficientCost*firstRatio).add $ hb (-D/4) 0 0 $ by linarith).eventually_le_const (u := 1/4) $ by simp]
    with X hsmall hs hH hK' hg hlarge hX hXp hX0 htime hrad hguard ⟨hfreq, hlabel⟩ hFC hpressure
  rcases sequence_one_le hJ1 hX with hxp
  rcases sourceTheta_bounds (C := 4) hJ1 one_le_ofNat hxp with hth
  rcases hth 0 with ⟨h1, h2⟩
  simp at h2
  set x := scaleSequence J X
  have es L : √(2 / exp L) ≤ 2 * exp (-L / 2) := by
    rw [sqrt_div zero_le_two, ← exp_half, neg_div, exp_neg]
    field_simp
    simp
  obtain ⟨hdata, hGood⟩ : ActualBounds J D 4 c X δ ∧ SmallSeries (goodCost J x) η := by
    refine ⟨⟨fun n ↦ le_trans ?_ $ (W $ hsmall .extra).term_le n, fun n ↦ le_trans ?_ $ (W $ hsmall .parent).term_le n, hH, hK',
      W $ ((((((hsmall .shear).mul_left 16 $ by norm_num).add $ hsmall .prior).add $ hsmall .neighbor).mono ?_ ?_ : SmallSeries (fun n ↦ 16*(√(2 / exp (x n/↑(J+n)^7))*sourceTheta J 4 x n*(4*sourceOlderGradient J x n)^2+exp (-x n/↑(J+n)^4/4)+neighborError J D X c n)*sourceTheta J 4 x n^60) _).add ⟨?_, (hasSum_ite_eq 0 _).summable, le_of_eq_of_le (tsum_ite_eq _ _) $ hg.trans' $ show 16*(64*epsilon J X 2 0*sourceTheta J 4 x 0+X^(-D/4:ℝ))*sourceTheta J 4 x 0^60 ≤ _ by
        grw [(by
          unfold epsilon previousShear
          simp only [← rpow_natCast, rpow_def_of_pos hXp]
          convert es _
          ring : epsilon J X 2 0 ≤ 2*X^(-500:ℝ)), h2, h2]
        ring_nf
        rfl⟩).mono ?_ ?_⟩,
      (hsmall .good).mono ?_ ?_⟩
    all_goals
      try intro n
      have := previousShear_pos J hXp n
      have := previousFrequency_pos J D hXp n
      try delta cost monomialCost extraTimeCost sourceNextTimeWidth parentSquareRatio goodCost maximumError geometryError priorError
      try simp only [rpow_ofNat, sourceCostSpec]
      try unfold x
      rcases hth n with ⟨h1, h2⟩
      have := hxp n
      have : (1:ℝ) ≤ ↑(J-1+n) := by norm_cast
                                    omega
      try
        try delta epsilon neighborError supportScale
        positivity
    grw [sqrt_mul zero_le_two, ← exp_half, show √2 ≤ 2 by simp, add_one_le_two_mul $ one_le_cast.2 $ le_add_right_of_le hJ1, exp_add]
    ring_nf
    rfl
    simp [← exp_sub]
    ring_nf
    rfl
    grw [es, (by
        unfold sourceOlderGradient
        have := Nat.sub_pos_of_lt hJ
        rw [two_mul]
        gcongr
        simp
        positivity
        omega : sourceOlderGradient J x n ≤ 2 * exp (x n / (↑(J - 2 + n) ^ 2 * ↑(J - 2 + n) ^ 7))), (by
        unfold neighborError supportScale
        simp only [two_mul, ← add_assoc, exp_add, exp_mul]
        gcongr
        exact n.casesOn hK' fun _ ↦ (succ_exp hJ1 ..).le
        exact le_trans (previousShear_le_normal hJ1 hH n) $ by gcongr; norm_num : neighborError J D X c n ≤ exp (_ + 2 * (x n / ↑(J-1+n) ^ 4 * c))), h2, h2]
    simp only [exp_add, two_mul (_ / _), zero_mul, exp_zero]
    unfold x
    ring_nf
    rfl
    unfold sourceOlderGradient
    positivity
    cases' n with n
    all_goals simp only [olderShear, previousFrequency, frequency, succ_exp hJ1 _ 2, ← rpow_natCast_mul hX0, ← exp_mul, mul_neg, mul_one_div, neg_div, add_one_ne_zero, ↓reduceIte, add_zero]
    rw [← sub_nonneg]
    ring_nf
    positivity
    have := previousShear_pos J hXp n
    unfold epsilon sourceOlderGradient
    gcongr
    rw [previousShear, shear, succ_exp hJ1 n]
    gcongr
    omega
    rw [tsub_add_eq_add_tsub hJ1, add_succ_sub_one, show J-2+n.succ = J-1+n by omega, scaleSequence_succ, mul_div_mul_left _ _ $ by positivity]
    exact previousShear_le_normal hJ1 hH n
    omega
    simp only [pow_zero, one_mul, neg_one_mul, two_mul, exp_add, mul_assoc]
    gcongr
    all_goals omega
  have hcorrection : SmallSeries (frequency J X · ^ (-(1/4 : ℝ))) η := by
    convert hs 1
    simp [x, cost, monomialCost, frequency, ← exp_mul, mul_comm]
  rcases hasSum_geometric_two.mul_right $ 3000/X with hg2
  exact ⟨J, D, X, δ, hJ, by linarith, by linarith, by linarith, hdata, hrad, htime, hlabel, by
      rw [baseRadius,rpow_neg hX0,inv_inv,← rpow_natCast_mul hX0]
      gcongr
      linarith, by
      refine le_trans ?_ $ le_of_le_of_eq (mul_le_mul_of_nonneg_right hFC $ pow_nonneg hX0 firstFrequencyPower) $ by rw [← rpow_natCast, ← rpow_add hXp, sub_add_cancel, smallPower, rpow_natCast_mul hX0]
      rcases base_inverse_time_le hJ1 hX with htime
      rw [div_eq_mul_inv] at htime
      have : 0 < baseHorizon J X := by
        unfold baseHorizon
        positivity
      have : 1 ≤ solutionLabelConstant := (solutionState abs_one.le 1 one_pos le_rfl).2.labels.K_one
      have := frequencyConstant_pos
      unfold firstFrequencyPower firstFrequencyCost parameterSize
      rw [pow_mul, mul_assoc, ← mul_pow]
      gcongr
      simp [rpow_neg hX0]
      nlinarith [one_le_pow₀ (n := 1010) hX, pow_le_pow_right₀ hX (by norm_num : 1000 ≤ 1010)], hpressure.trans_eq' $ by
      simp [literalInitialPressureCost, literalInitialError, ← rpow_natCast_mul hX0]
      ring_nf,
    fun n ↦ n.casesOn hfreq fun n ↦ hL _ $ by
      have := (hs 3).term_le n
      simp [cost, monomialCost, ← exp_add] at this
      push_cast
      linarith [le_trans (add_one_le_exp _) this],
    (W $ hs 0).term_le, W hcorrection,
    W $ (hGood.mul_left _ hM).add $ (hs 2).add hcorrection,
    W ((mono ⟨fun n ↦ by positivity, hg2.summable, le_of_eq hg2.tsum_eq⟩ (fun n ↦ by positivity [hxp n]) fun n ↦
        le_geom (u := (3000/x ·)) one_half_pos.le n fun k _ ↦ by
          have := hxp k
          unfold x
          grw [← scaleSequence_double J (by omega) X hXp k]
          ring_nf
          rfl).add $ hdata.coefficient.mul_left _ hE) $ by linarith [(div_le_iff₀ hXp).2 (by linarith : 3000 ≤ 1/16*X)],
    hguard.trans_eq' $ by
      simp [baseGuardCost, baseRadius, baseHorizon, rpow_neg hX0]
      field_simp
      ring⟩
end EulerPacketInductionScales
open EulerPacketInductionScales
-- Merged_PacketInductionStage
namespace EulerPacketInduction


open Finset

/-- The zero stage has no prior activation. -/
abbrev stageTime {n} activation :=
  Nat.casesOn (motive := fun k ↦ (k ≠ 0 → ℝ) → ℝ) n (fun _ ↦ 0)
    (fun k f ↦ f k.succ_ne_zero) activation

structure Stage {c B} (S : Scales c B) n where
  parent : Parent
  state : SmoothState parent
  initial_support : tsupport (fun x ↦ state.evolution.velocity (0,x)) ⊆ closedBall 0 2
  low : LowBounds parent
  activation : n ≠ 0 → ℝ
  activation_lower : ∀ hn, baseHorizon S.J S.X/12 ≤ activation hn
  horizon_at_activation : parent.T=stageTime activation+2*timeWidth S.J S.X n
  horizon_le : parent.T ≤ baseHorizon S.J S.X
  scale_eq : parent.ell=supportScale S.J S.X n
  label_eq : state.labels.K=(previousFrequency S.J S.D S.X n)^80
  gradient_bound : ∀ (t : Icc 0 parent.T) x,
    ‖fderiv ℝ (fun y ↦ state.evolution.velocity (t,y)) x‖ ≤
      gradientConstant*previousShear S.J S.X n
  hessian_bound : ∀ t x,
    ‖fderiv ℝ (state.evolution.force t) x‖ ≤
      hessianConstant*previousShear S.J S.X n*olderShear S.J S.X n
  low_cost : max (low.Be-initialCoefficientCost)
      (max (low.Bc-gradientConstant*S.X^1000)
        (low.K-(initialCoefficientCost+literalInitialPressureCost S.D S.X))) ≤
    ∑ i ∈ range n, stepCost S.J S.X i
  radius_eq : low.r=baseRadius S.X
  frame : ParentFrame parent.T (stageTime activation) parent.centerStrain
  frame_shear : frame.shear=previousShear S.J S.X n
  frame_bound : frame.G ≤ frameConstant*(1+olderShear S.J S.X n)
  frame_error : frame.error ≤ priorError S.J S.D S.X n
  coupling_error : |frame.a-1| ≤ 2*∑ i ∈ range n, renewalCost S.J S.D 4 c frameConstant S.X i
  tilt_lower : 1/2 ≤ frame.sigma^2*(scaleSequence S.J S.X n)^2
  tilt_upper : frame.sigma^2*(scaleSequence S.J S.X n)^2 ≤ 2
  compression : n ≠ 0 →
    let t := stageTime activation
    ⟪frame.B t (unit $ frame.m t),unit (frame.m t)⟫+priorError S.J S.D S.X n < 0

end EulerPacketInduction

namespace EulerParentPacketFrames

open EulerPacketForwardFactorization

variable {I k} {hk : UniversalFrequency k} {ξ δ α} {M : PacketModel I hk ξ δ α} {S ell hell hell1}
  (F : PacketChoice M S ell hell hell1)

theorem Parent.centerStrain_apply (A : Parent)
    (t : Icc 0 A.T) : centerStrain A t = A.strain t 0 := by
  simp [centerStrain, extendPath]
/-- The seed and every successor renew their frame from the same packet state. -/
def PacketChoice.renewFrame τ (h0 : 0 ≤ τ) {p q} (hp : 1 ≤ p) (hq : q ≤ p)
    (hM : ∀ t ∈ Icc τ I.parent.T, ‖I.parent.centerStrain t‖ ≤ gradientConstant*p)
    (hH : ∀ t ∈ Icc τ I.parent.T, ‖I.parent.centerCurvature t‖ ≤ hessianConstant*p*q)
    (hc : M.coordinate ≠ 0) :
    ParentFrame F.parent.T τ F.parent.centerStrain := open HistoryData Parent Evolution in by
  have := frame_properties
  let A := I.parent
  let m := A.sourceNormal I.normal
  let v := A.sourceVelocity I.normal_unit I.coordinates compact M.coordinate
  have hm s : I.data.normal.field s 0 = m s :=
    source_normal_eq ..
  have hv t ht : v t ≠ 0 := fun h' ↦ hc $ by
    have := EulerPacketPrimaryFactorization.physical_homogeneous_unique (fun _ ↦ 0) (uncutVelocity_equation _ _ · 0) ⟨t,Icc_subset_Icc_left h0 ht⟩ A.zeroTime h'
    erw [uncutVelocity_initial, coefficient_apply, frame_initial] at this
    simpa using this
  refine ⟨A.centerStrain,A.centerStrainDerivative,m,v,α/δ,frameConstant*(1+p),k^(-(1/4 : ℝ)),by nlinarith,
    rpow_nonneg hk.pos.le _,?_,?_,?_,?_,hv,?_,fun t ht ↦ by nlinarith [hM t ht],?_,?_⟩
  all_goals
    intro t ht
    lift t to Icc 0 A.T using Icc_subset_Icc_left h0 ht
    try simp only [← hm t, centerStrain_apply]
    try refine .mono ?_ $ Icc_subset_Icc_left h0
  exact timeDerivative_pointwise A.strain_time _ t.2 0
  exact EulerPacketPrimaryFactorization.canonicalNormal_equation (D := I.data) t 0
  exact uncutVelocity_equation I.data _ t 0
  exact normal_ne_zero _ 0
  exact physical_tangent ..
  change ‖-(centerStrain A t * centerStrain A t + centerCurvature A t)‖ ≤ _
  grw [norm_neg, norm_add_le, norm_mul_le, ← sq, hM t ht, hH t ht]
  nlinarith [mul_le_mul_of_nonneg_left hq hessian_nonneg, sq_nonneg p]
  erw [centerStrain_apply, primaryShear, ← hm, F.state.evolution.strain_eq, S.evolution.strain_eq, smul_zero, smul_zero, F.state.odd.position_zero, S.odd.position_zero, (exactPacket_derivative_split S.evolution ..).1]
  have := errors F t 0
  simp [profile_deriv_zero δ M.delta_pos,canonicalVelocity,innerCutoff_zero,ParticleInverse.normalized,S.odd.position_zero t ▸ S.evolution.inverse.left_inverse ..] at *
  convert this.1 using 3
  simp [unit, smul_smul, shearTerm]
  field_simp [hv t ht.1 ht.2, normal_ne_zero (D := I.data) t 0]
  rfl
  exact mul_inv_cancel₀ hk.pos.ne'

end EulerParentPacketFrames

namespace EulerPacketInductionScales.Scales


open EulerNormalPacketParameters EulerBaseEulerGuards EulerPacketInduction EulerPacketForwardFactorization EuclideanSpace EulerStaticEuler PiLp

variable {c B} (S : Scales c B)

theorem time_small : baseHorizon S.J S.X ≤ 1 := by
  grind [initialTime, local_time]

theorem x_one : 1 ≤ S.X := by grind [x_large]
theorem x_pos : 0 < S.X := lt_of_lt_of_le zero_lt_one S.x_one
theorem j_one : 1 ≤ S.J := by grind [stage_large]


theorem horizon_pos : 0 < baseHorizon S.J S.X := by
  unfold baseHorizon
  positivity [S.j_one, S.x_pos]

def seedParent :=
  (solutionState ((abs_of_nonneg $ rpow_nonneg S.x_pos.le (-2)).trans_le $ rpow_le_one_of_one_le_of_nonpos S.x_one $ by norm_num) _
    (baseRadius_pos S.x_pos) $ S.radius_small.trans $ by norm_num).1.restrictTime
    S.horizon_pos $ S.local_time.trans $ min_le_left _ _

def seedState : SmoothState S.seedParent :=
  (solutionState ..).2.restrictTime ..

theorem seed_gradient (t : Icc 0 S.seedParent.T) x :
    ‖fderiv ℝ (fun y ↦ S.seedState.evolution.velocity (t,y)) x‖ ≤ initialCoefficientCost :=
  Evolution.strain_at_normalized_inverse .. ▸ zb S.seedState.labels.strain_bound t _

theorem seed_hessian t x :
    ‖fderiv ℝ (S.seedState.evolution.force t) x‖ ≤ initialCoefficientCost :=
  Evolution.curvature_at_normalized_inverse .. ▸ zb S.seedState.labels.curvature_scaled_bound t _

theorem seed_velocity :
    (fun x ↦ S.seedState.evolution.velocity (0,x)) = velocity (linear $ S.X^(-2 : ℝ)) := by
  funext x
  show localVelocity .. = _
  simp [localVelocity, EulerTimeRescaling.velocity, unit_initial, ne_of_gt amplitude_pos]
  rfl

theorem seed_initialStrain x (hx : innerCutoff x ≠ 0) :
    S.seedParent.strain S.seedParent.zeroTime x=linear (S.X^(-2 : ℝ)) := by
  erw [Evolution.strain_eq, Parent.position_initial, seed_velocity]
  refine ((linear _).hasFDerivAt.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [(isOpen_ball.eventually_mem $ balanced_ball_zero.smul_mem (le_of_eq_of_le (abs_of_pos S.seedParent.ell_pos) S.seedParent.ell_le_one) $ subset_halfBall $ subset_tsupport _ hx).eventually_nhds] with y hy
  generalize S.X^(-2:ℝ) = β
  have h2 i j := (hasFDerivAt_apply 2 y i).mul (proj 2 _ j ∘L linear β).hasFDerivAt
  have hd i : HasFDerivAt (potential (linear β) i) _ y := (((h2 (i+1) $ i+2).sub $ h2 (i+2) $ i+1).const_mul $ -1/3).congr_of_eventuallyEq $ hy.mono fun z hz ↦ by simp [potential, linearPotential, outerCutoff_one z $ by simp at hz; linarith]
  ext i
  fin_cases i
  all_goals simp [EulerBaseDatum.velocity, partialDerivative, (hd _).fderiv]
  all_goals ring

def seedInput : PacketStageInput :=
  PacketStageInput.mk S.seedParent S.seedState (S.seedState.evolution.lowBoundsFromPhysical
    initialCoefficientCost_nonneg le_rfl le_rfl (by norm_num) initialCoefficientCost_nonneg
    (fun x _ ↦ quadratic_lower_of_norm $ seed_gradient S S.seedParent.zeroTime x)
    (by simp)
    (by
      intros
      grw [quadratic_le_norm, seed_hessian]) $ by
    simp only [seedParent, Parent.restrictTime]
    nlinarith [mul_le_mul_of_nonneg_left S.local_time initialCoefficientCost_nonneg,initialTime_small.1,time_small S,S.horizon_pos.le])
    S.time_small firstNormal firstNormal_unit

abbrev seedData :=
  S.seedParent.transverseData firstNormal_unit firstFrame compact

theorem refl_norm (m r : Space) : ‖-r+(2*inner ℝ m r/norm m^2) • m‖ = norm r :=
  (ℝ ∙ m).reflection.norm_map r ▸ by
    rw [Submodule.reflection_singleton_apply]
    congr 1
    module

theorem seed_two {T f} {f' : ℝ → Space}
    (hd : ∀ t ∈ EvolutionInterval T, HasDerivWithinAt f (f' t) (EvolutionInterval T) t)
    (hb : ∀ t ∈ EvolutionInterval T, ‖f' t‖ ≤ initialCoefficientCost*‖f t‖)
    (s t : EvolutionInterval T) (hst : s ≤ t) (hT : T ≤ initialTime) :
    ‖f t‖ ≤ 2*‖f s‖ :=
  have hsub := Icc_subset_Icc_left s.2.1
  by
    grw [norm_le_gronwallBound_of_norm_deriv_right_le ((HasDerivWithinAt.continuousOn hd).mono hsub) (fun x hx ↦ (hd x $ hsub $ Ico_subset_Icc_self hx).mono_of_mem_nhdsWithin $ mem_of_superset (Icc_mem_nhdsGE_of_mem hx) hsub) le_rfl
      (fun x hx ↦ le_add_of_le_of_nonneg (hb x $ hsub $ Ico_subset_Icc_self hx) le_rfl)
      t ⟨hst,t.2.2⟩, gronwallBound_ε0, mul_comm, sub_le_self _ s.2.1, t.2.2, hT, initialTime_small.1, exp_le_two_add_div_two_sub]
    gcongr
    all_goals norm_num [initialCoefficientCost_nonneg]

theorem seed_v0 x : uncutVelocity S.seedData firstCoordinate 0 x=single 1 1 :=
  (uncutVelocity_initial ..).trans $ DFunLike.congr_fun (S.seedParent.frame_initial x) _

theorem seed_primary t x :
    ‖S.seedData.normal t x‖*‖canonicalVelocity S.seedData firstCoordinate t x‖ ≤ firstRatio ∧
    0 ≤ ⟪S.seedData.normal t x,S.seedData.M t x (canonicalVelocity S.seedData firstCoordinate t x)⟫ := by
  rcases S.seedData.T_nn with hT
  rcases innerCutoff_nonneg x with hc
  have := initialCoefficientCost_nonneg
  have hm0 : S.seedData.normal ⟨0,le_rfl,hT⟩ x=single 0 1 := source_normal_initial ..
  have hM : ∀ t, ‖S.seedData.M t x‖ ≤ initialCoefficientCost := (zb S.seedState.labels.strain_bound · x)
  have hM' : ∀ t : Icc 0 S.seedData.T, ‖S.seedParent.strain t x‖ ≤ initialCoefficientCost := hM
  have E r hr : ↑(S.seedData.clamp r) = r := congrArg Subtype.val $ projIcc_of_mem hT hr
  have hv r hr := E r hr ▸ uncutVelocity_equation _ firstCoordinate (S.seedData.clamp r) x
  have Bm s : ‖S.seedData.normal s x‖ ≤ 2 := by
    simpa [extendPath, hm0] using seed_two
      (S.seedData.normal_hasDerivWithinAt · · x) (by
        intros
        simp [extendPath]
        grw [le_opNorm, adjoint.norm_map, hM])
      ⟨0,le_rfl,hT⟩ s s.2.1 S.local_time
  have Bv (s : EvolutionInterval S.seedData.T) : ‖uncutVelocity S.seedData firstCoordinate s x‖ ≤ 2 := by
    simpa [seed_v0 S] using seed_two hv (by
      intros
      grw [EulerPacketPrimaryFactorization.physicalGenerator_apply, refl_norm, le_opNorm, hM])
      ⟨0,le_rfl,hT⟩ s s.2.1 S.local_time
  unfold canonicalVelocity firstRatio
  constructor
  grw [norm_smul_of_nonneg hc, Bm, Bv, cutoff_le]
  linarith
  rw [map_smul, real_inner_smul_right]
  by_cases hx : innerCutoff x=0
  simp [hx]
  apply mul_nonneg hc
  have := norm_image_sub_le_of_norm_deriv_le_segment' (C := firstSignRate initialCoefficientCost initialCoefficientCost)
    (fun r hr ↦ (S.seedData.normal_hasDerivWithinAt r hr x).inner ℝ $ (E r hr ▸ show HasDerivWithinAt (extendPath hT S.seedData.M.field · x) _ _ _ from
    (S.seedParent.strain_time (S.seedData.clamp r) x).congr_deriv (Parent.strainDerivative_apply ..)).clm_apply $ hv r hr) (fun r hr ↦ by
    simp only [extendPath, Data.clamp, Data.normalDerivative_apply]
    grw [norm_add_le, norm_inner_le_norm, norm_inner_le_norm, norm_add_le, EulerPacketPrimaryFactorization.physicalGenerator_apply,
      le_opNorm, le_opNorm, refl_norm, le_opNorm, norm_sub_le, norm_neg, opNorm_comp_le, norm_neg,
      le_opNorm, adjoint.norm_map, Bm, Bv ⟨r, Ico_subset_Icc_self hr⟩, hM, hM, hM', hM', show ∀ t : Icc 0 S.seedData.T, _ ≤ initialCoefficientCost from (zb S.seedState.labels.curvature_scaled_bound · x)]
    unfold firstSignRate
    linarith) t t.2
  simp [extendPath, hm0, seed_v0 S, show S.seedData.M ⟨0,le_rfl,hT⟩ x = _ from seed_initialStrain S x hx,
    inner_single_left, abs_le] at this ⊢
  nlinarith [t.2.2.trans S.local_time, initialTime_small, initialSignRate_nonneg]

variable (n : ℕ)
theorem sequence_one : 1 ≤ scaleSequence S.J S.X n :=
  sequence_one_le S.j_one S.x_one n

theorem previousShear_one : 1 ≤ previousShear S.J S.X n := by
  cases n
  exact one_le_pow₀ S.x_one
  exact one_le_exp $ by positivity [S.sequence_one ‹_›]

theorem shear_pos : 0 < shear S.J S.X n := exp_pos _

theorem spike_pos : 0 < spike S.J S.X n := exp_pos _

theorem spike_one : spike S.J S.X n ≤ 1 := by
  simp [spike, neg_div]
  positivity [S.sequence_one n]

theorem support_pos : 0 < supportScale S.J S.X n := exp_pos _

theorem support_one : supportScale S.J S.X n ≤ 1 := by
  simp [supportScale, neg_div]
  positivity [S.sequence_one n]

theorem normal_frequency : UniversalFrequency (frequency S.J S.X n) := (S.frequency_guard $ n+1).1

theorem priorError_one : priorError S.J S.D S.X n ≤ 1 := by
  grind [priorError, rpow_le_one_of_one_le_of_nonpos, frequency_guard, UniversalFrequency.one_le]

theorem parentSq_le : previousShear S.J S.X n^2 ≤ S.δ*shear S.J S.X n := by
  grw [previousShear_le_normal S.j_one S.actual.initial_shear, ← exp_nat_mul, ← (div_le_iff₀ $ shear_pos S n).1 $ S.actual.parent n]
  ring_nf
  rfl
  linarith [previousShear_one S n]

theorem shear_separation :
    previousShear S.J S.X n^2 ≤ shear S.J S.X n/4 :=
  by nlinarith [S.parentSq_le n, S.delta_small, S.shear_pos n]

theorem previousShear_monotone : Monotone $ previousShear S.J S.X :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [previousShear]
    nlinarith [shear_separation S n, previousShear_one S n]

theorem olderShear_le : olderShear S.J S.X n ≤ previousShear S.J S.X n := by
  cases n
  exact S.previousShear_one 0
  exact S.previousShear_monotone le_self_add

theorem source_frequency {P} (hP : 1 ≤ P)
    (hPE : P ≤ envelope S.J 4 S.X n) :
    frequencyConstant*P^frequencyPower ≤ smallPower (frequency S.J S.X n) := by
  refine le_trans ?_ $ guard_of_cost_le $ le_trans (S.frequency_cost_le n) $ by linarith [S.delta_small]
  gcongr
  linarith [frequencyConstant_pos]
  linarith
  grw [hPE]
  exact pow_le_pow_right₀ (le_trans hP hPE) le_self_add

theorem activation_small {n} (hn : n ≠ 0) :
    frameConstant*(1+olderShear S.J S.X n)+priorError S.J S.D S.X n ≤
      activationMargin*previousShear S.J S.X n := by
  cases' n with n
  contradiction
  rcases previousShear_one S n with hp
  unfold previousShear olderShear
  nlinarith [le_self_pow₀ hp two_ne_zero, frame_properties.1, priorError_one S $ n+1, parentSq_le S n, delta_activation S, shear_pos S n]


def firstStage : Stage S 0 := by
  have hX := x_pos S
  let hd := rpow_pos_of_pos hX (-1010)
  let hh := pow_pos hX 1000
  let ha := mul_pos hd hh
  have hL : S.seedInput.low.L=0 := by simp [LowBounds.L,seedInput,Evolution.lowBoundsFromPhysical]
  let F := Classical.choice $ exists_forwardPacketChoice S.seedInput hd firstCoordinate
      (frequency_guard S 0).1 (support_pos S 0) (support_one S 0)
      (rpow_le_one_of_one_le_of_nonpos S.x_one $ by norm_num) ha
      zero_le_two hh.le 1
      ⟨by simp, rfl, fun x _ w hd _ t s hst ↦ by
        simpa using seed_two
          (f' := fun r ↦ physicalRhs _ (projIcc _ _ S.seedInput.data.T_nn r) x $ w r)
          (fun r hr ↦ by simpa only [projIcc_of_mem _ hr] using hd ⟨r,hr⟩)
          (fun r hr ↦ by
            simp only [projIcc_of_mem _ hr, physicalRhs, refl_norm]
            grw [le_opNorm]
            gcongr
            exact zb S.seedState.labels.strain_bound _ x)
          s t hst S.local_time,
        fun _ ↦ (mul_one _).trans_le $ by nlinarith [add_one_le_exp 6]⟩
      (by
        simp only [PacketStageInput.parameterSize, hL]
        exact firstCoordinate_norm ▸ seed_source_frequency S)
      S.label_frequency S.radius_frequency
  let P := F.renewFrame 0 le_rfl le_rfl le_rfl
      (fun _ _ ↦ (zb S.seedState.labels.strain_bound ..).trans $ show initialCoefficientCost ≤ _ by linarith [gradient_properties.2.1, firstRatio_pos])
      (fun _ _ ↦ (zb S.seedState.labels.curvature_scaled_bound ..).trans $ show initialCoefficientCost ≤ _ by linarith [hessian_properties.2.1, mul_nonneg initialCoefficientCost_nonneg firstRatio_pos.le])
      $ ne_zero_of_norm_ne_zero $ firstCoordinate_norm ▸ one_ne_zero
  let T := baseHorizon S.J S.X
  let d := S.X^(-1010 : ℝ)
  let e := literalInitialError S.D S.X
  let R := S.X^1000*firstRatio
  choose b0 b1 b2 b3 using F.child_bounds (rpow_le_one_of_one_le_of_nonpos S.x_one $ by norm_num) ha.le R
    (d*R) S.seed_gradient S.seed_hessian
    ⊤ _ le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl)
    (fun t _ x ↦ (seed_primary S t x).2)
    fun t x ↦ le_of_le_of_eq (mul_le_mul_of_nonneg_left (seed_primary S t x).1 ha.le) $ mul_assoc ..
  have : e ≤ 1 := priorError_one S 0
  have h : initialCoefficientCost+R+e ≤ gradientConstant*S.X^1000 ∧
      initialCoefficientCost+2*initialCoefficientCost*R+e ≤ hessianConstant*S.X^1000*1 := by
    constructor <;> nlinarith [initialCoefficientCost_nonneg, gradient_properties, hessian_properties, one_le_pow₀ (n := 1000) S.x_one]
  have hep : 2*initialCoefficientCost*(d*R)+e=literalInitialPressureCost S.D S.X := by
    simp only [literalInitialPressureCost,d,R,e,mul_assoc]
  have hr := baseRadius_pos hX
  let L := Evolution.childLowBounds b0 b3
    hr.le S.radius_small
    initialCoefficientCost_nonneg (.inr le_rfl) le_rfl (add_nonneg initialCoefficientCost_nonneg $ hep ▸ by
      unfold literalInitialPressureCost literalInitialError
      positivity [firstRatio_pos, initialCoefficientCost_nonneg])
    (fun x hx ↦ by
      rw [F.state_velocity_initial, (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ by linarith [mem_closedBall_zero_iff.1 $ union_subset (high_scaled_support (fun i _ ↦ forwardWitness ..) _ _ _ _ _ hr _ $ subset_trans subset_halfBall ball_subset_closedBall) (scale_support hr fun y _ ↦ by simp [mean_eq, fieldSum, evaluate, timeSlice, forwardInitializedProfiles, source_mean_initial_zero S.seedInput.meanData rfl (.zero S.seedInput.data) _ hL]) $ tsupport_add _ _ h]).add_left.fderiv_eq]
      simp) $ by
      change (initialCoefficientCost+(_+e))*(T^2/2)+(initialCoefficientCost+0)*T+_*(initialCoefficientCost+(R+e))*_*T ≤ _
      refine le_trans ?_ S.localized
      unfold baseGuardCost
      gcongr ?_ * _ + ?_ * _ + _ * ?_ * _ * _
      all_goals linarith [pressure_small S, horizon_pos S, boundaryLocalizationC2_nonneg]
  refine ⟨F.parent, F.state, F.initial_support $ seed_velocity S ▸ velocity_support _, L, fun h ↦ (h rfl).elim, by simp, zero_add (_ : ℝ) ▸ baseHorizon_eq_timeWidth _ hX, le_rfl, rfl, F.label_constant,
    (b1 · · |>.trans h.1), (b2 · · |>.trans h.2), ?_, rfl, P, ?_, le_rfl, le_rfl, ?_, ?_, ?_, by simp⟩
  simp
  exact ⟨le_of_eq $ add_zero _, (add_assoc ..).symm.trans_le h.1, hep ▸ le_rfl⟩
  all_goals simp [ParentFrame.a, ParentFrame.sigma, ParentFrame.shear, primaryShear, previousShear, stageTime,
    show P.B 0=_ from (S.seedParent.centerStrain_apply S.seedParent.zeroTime).trans $ seed_initialStrain S 0 $ by simp [innerCutoff_zero],
    show P.m 0=firstNormal from (S.seedParent.source_normal_eq firstNormal_unit firstFrame compact S.seedParent.zeroTime).symm.trans $ source_normal_initial ..,
    show P.v 0=_ from seed_v0 S 0, show P.c=_ from mul_div_cancel_left₀ _ hd.ne',
    normalizedTilt,normalizedCoupling,unit,firstNormal,cross,cross_apply,Fin.sum_univ_three,PiLp.inner_apply,sqrt_sq hX.le,hX.ne']
  all_goals norm_num

end EulerPacketInductionScales.Scales
open EulerPacketInductionScales.Scales

namespace EulerParentNeighborThreshold

open EulerPacketStageCost

def joinedThreshold CM CH :=
  constant*(2*(1+CM+CH))^degree*4^degree

def commonThreshold CM CH :=
  max (constant*4^degree) $ joinedThreshold CM CH

def requiredExponent := 80*degree+1

end EulerParentNeighborThreshold
open EulerParentNeighborThreshold

namespace EulerPacketInduction.Stage
section
variable {c B} {S : Scales c B} {n} (P : Stage S n)

abbrev time := stageTime P.activation

theorem time_lower (hn : n ≠ 0) : baseHorizon S.J S.X/12 ≤ P.time := by
  cases n
  contradiction
  exact activation_lower P hn

theorem coupling_bounds : 1/2 ≤ P.frame.a ∧ P.frame.a ≤ 2 := by
  grind [finite_sum_le S.renewal_series n, coupling_error P]
open EulerPacketSourceGeometry.ParentFrame
theorem coupling_pos : 0 < P.frame.a := by linarith [coupling_bounds P]
theorem sigma_pos : 0 < P.frame.sigma :=
  lt_of_le_of_ne' (sqrt_nonneg _) fun h ↦ by linarith [h ▸ tilt_lower P]

theorem time_lt : P.time < P.parent.T := by
  linarith [horizon_at_activation P, timeWidth_pos _ S.j_one S.x_pos n]

theorem time_one : P.time ≤ 1 := by linarith [time_lt P, horizon_le P, time_small S]

theorem time_pos (hn : n ≠ 0) : 0 < P.time := by
  linarith [time_lower P hn, horizon_pos S]

theorem time_nonneg : 0 ≤ P.time := by
  cases n
  rfl
  apply le_of_lt
  apply time_pos
  simp

theorem normalized_sigma : P.frame.sigma*scaleSequence S.J S.X n ≤ 2 := by
  nlinarith [tilt_upper P]

def step :=
  scaleSequence S.J S.X (n+1)/(P.frame.sigma*(P.frame.a/P.frame.epsilon))

def nextTime := P.time+P.step

def nextHorizon := P.nextTime+2*timeWidth S.J S.X (n+1)

theorem frameRate :
    P.frame.a/P.frame.epsilon=sqrt (P.frame.a*previousShear S.J S.X n) := by
  rw [ParentFrame.epsilon,frame_shear,sqrt_div P.coupling_pos.le,div_div_eq_mul_div,
    sqrt_mul P.coupling_pos.le,mul_div_right_comm,div_sqrt]

theorem step_bounds : timeWidth S.J S.X n/6 ≤ P.step ∧
    P.step ≤ 2*timeWidth S.J S.X n/3 := by
  cases coupling_bounds P
  have := previousShear_pos S.J S.x_pos n
  have := sequence_one S $ n+1
  have := sigma_pos P
  unfold step timeWidth
  rw [frameRate, sqrt_mul $ by positivity]
  constructor
  all_goals field_simp
  all_goals nlinarith [tilt_upper P, tilt_lower P, sq_sqrt P.coupling_pos.le, mul_nonneg (mul_nonneg P.sigma_pos.le $ sqrt_nonneg P.frame.a) $ le_trans zero_le_one $ sequence_one S n]

theorem time_lt_nextTime : P.time < P.nextTime := by
  unfold nextTime
  linarith [timeWidth_pos _ S.j_one S.x_pos n, P.step_bounds.1]

theorem nextTime_lt_nextHorizon : P.nextTime < P.nextHorizon :=
  lt_add_of_pos_right _ $ mul_pos two_pos $ timeWidth_pos _ S.j_one S.x_pos _

theorem time_lt_nextHorizon : P.time < P.nextHorizon :=
  lt_trans P.time_lt_nextTime P.nextTime_lt_nextHorizon

theorem nextHorizon_le : P.nextHorizon ≤ P.parent.T := by
  have := sqrt_pos_of_pos $ previousShear_pos S.J S.x_pos n
  have : 3 ≤ sqrt (previousShear S.J S.X n)*timeWidth S.J S.X n := by
    unfold timeWidth
    field_simp
    nlinarith [sequence_one S n, sequence_one S $ n+1]
  have := S.actual.extra_time_le (n := n) S.j_one S.x_pos one_le_two
  simp at this
  unfold nextHorizon nextTime
  nlinarith [horizon_at_activation P, step_bounds P, delta_small S]

theorem nextTime_lower : baseHorizon S.J S.X/12 ≤ P.nextTime := by
  cases n
  unfold nextTime
  linarith [P.step_bounds.1, baseHorizon_eq_timeWidth S.J S.x_pos, time_nonneg P]
  linarith [time_lower P $ by omega, time_lt_nextTime P]

theorem physical_target_eq_nextTime :
    physicalTime P.time P.frame.a P.frame.epsilon
      (scaleSequence S.J S.X (n+1)/P.frame.sigma)=P.nextTime := by
  unfold physicalTime nextTime step
  field_simp

def restrictedParent :=
  P.parent.restrictTime (P.time_nonneg.trans_lt P.time_lt_nextHorizon) P.nextHorizon_le

def restrictedState : SmoothState P.restrictedParent :=
  P.state.restrictTime ..

def restrictedLow : LowBounds P.restrictedParent :=
  P.low.restrictTime ..


def crossAxis :=
  cross (unit $ P.frame.m P.time) $ unit $ P.frame.v P.time

theorem crossAxis_unit : norm P.crossAxis=1 :=
  (P.frame.orthonormal $ left_mem_Icc.2 P.time_lt.le).norm_eq_one 2

/-- Choose the same transverse direction at every activation, using the
deformation there. At time zero the deformation is the identity. -/
def stageNormal :=
  activationDirection (P.restrictedParent.frameEquiv
    ⟨_,P.time_nonneg,P.time_lt_nextHorizon.le⟩ 0) P.crossAxis


def restrictedPacketInput : PacketStageInput :=
  ⟨P.restrictedParent,P.restrictedState,P.restrictedLow,P.nextHorizon_le.trans $ P.horizon_le.trans S.time_small,P.stageNormal,
    unit_norm $ forward_adjoint_ne_zero _ $ ne_zero_of_norm_ne_zero $ P.crossAxis_unit ▸ one_ne_zero⟩

section
attribute [local irreducible] stageNormal

def stageData : Data (referencePlane P.stageNormal) := P.restrictedPacketInput.data

def stageFrame : SourceFrame P.stageData P.time :=
  P.frame.transport P.nextHorizon_le fun t ht ↦ by
    rw [sourceMatrix, Data.clamp_coe _ ⟨t, Icc_subset_Icc_left P.time_nonneg ht⟩, Parent.centerStrain_apply _ ⟨t, Icc_subset_Icc P.time_nonneg P.nextHorizon_le ht⟩]
    rfl
@[simp] theorem stageFrame_sigma : P.stageFrame.sigma=P.frame.sigma := rfl
@[simp] theorem stageFrame_shear : P.stageFrame.shear=P.frame.shear := rfl

theorem epsilon_pos : 0 < P.frame.epsilon :=
  sqrt_pos_of_pos $ div_pos P.coupling_pos $ frame_shear P ▸ previousShear_pos _ S.x_pos n

theorem stageFrame_horizon :
    P.stageFrame.horizon-scaleSequence S.J S.X (n+1)/P.frame.sigma ∈ Icc 0 (1/16) := by
  have := coupling_pos P
  have := epsilon_pos P
  change P.frame.a*(nextHorizon P-_)/P.frame.epsilon-_ ∈ _
  rw [nextHorizon, nextTime, step]
  convert mem_Icc.2 ⟨_, le_trans (frameRate P ▸ S.actual.extra_time_le S.j_one S.x_pos P.coupling_bounds.2) S.delta_small⟩ using 1
  field_simp
  ring
  positivity [timeWidth_pos _ S.j_one S.x_pos $ n+1]

theorem source_horizon_bound :
    P.stageFrame.horizon ≤ sourceTheta S.J 4 (scaleSequence S.J S.X) n := by
  have := sequence_one S n
  have : scaleSequence S.J S.X (n+1)/P.frame.sigma ≤ ↑(S.J+n)^2*scaleSequence S.J S.X n*(2*scaleSequence S.J S.X n) := by
    rw [scaleSequence_succ, div_le_iff₀ P.sigma_pos, mul_assoc]
    apply le_mul_of_one_le_right $ by positivity
    nlinarith [mul_pos P.sigma_pos $ lt_of_lt_of_le one_pos this, tilt_lower P]
  unfold sourceTheta
  nlinarith [P.stageFrame_horizon.2]

def geometryParameters : GeometryParameters P.stageFrame := by
  have hx m : 8 ≤ scaleSequence S.J S.X m := m.rec S.x_large fun m ih ↦ by linarith [scaleSequence_double _ (le_of_lt S.stage_large) _ S.x_pos m]
  have := hx $ n+1
  refine ⟨(scaleSequence S.J S.X $ n+1)⁻¹, P.coupling_bounds.1, frame_shear P ▸ previousShear_pos _ S.x_pos n,
    sigma_pos P, by nlinarith [normalized_sigma P, hx n, stageFrame_sigma P], ?_, by positivity, inv_le_of_inv_le₀ one_half_pos $ by linarith, by simpa using P.stageFrame_horizon.1, by simp; linarith [P.stageFrame_horizon.2]⟩
  rw [ParentFrame.epsilon,stageFrame_shear,frame_shear,sqrt_le_one,div_le_one $ previousShear_pos _ S.x_pos n]
  exact le_trans P.coupling_bounds.2 $ le_trans (le_trans (S.x_large.trans' $ by norm_num) $ le_self_pow₀ S.x_one $ by decide) $ previousShear_monotone S n.zero_le

theorem geometry_cost {E K} (hK : K ≤ 30000000) (hE0 : 0 ≤ E)
    (hE : E ≤ priorError S.J S.D S.X n+neighborError S.J S.D S.X c n) :
    K*neighborStabilityConstant*(16*(P.stageFrame.epsilon*P.stageFrame.horizon*(4*P.stageFrame.G)^2+E))*P.stageFrame.horizon^40 ≤
      errorConstant frameConstant*maximumError S.J S.D 4 c S.X n := by
  rcases P.source_horizon_bound with h
  rcases P.geometryParameters.horizon_lower with h1
  have := P.stageFrame.G_lower
  have := P.geometryParameters.epsilon_pos
  rcases frame_properties.1 with hF
  have := h1.trans h
  unfold errorConstant maximumError geometryError neighborStabilityConstant
  grw [hK, h, h, show P.stageFrame.G ≤ _ from P.frame_bound, le_mul_of_one_le_left hE0 $ one_le_mul_of_one_le_of_one_le hF hF,
    pow_le_pow_right₀ this $ show 40 ≤ 60 by decide, hE, show P.stageFrame.epsilon ≤ epsilon S.J S.X 2 n from sqrt_le_sqrt $ by
      rw [stageFrame_shear, frame_shear]
      exact div_le_div_of_nonneg_right P.coupling_bounds.2 (previousShear_pos _ S.x_pos n).le]
  linarith

theorem epsilon_inv_le : P.stageFrame.epsilon⁻¹ ≤ 2*previousShear S.J S.X n := by
  have : 1/2 ≤ P.stageFrame.a := P.coupling_bounds.1
  have := previousShear_one S n
  rw [ParentFrame.epsilon, stageFrame_shear, frame_shear, ← sqrt_inv, inv_div, sqrt_le_left, div_le_iff₀]
  all_goals nlinarith
open EulerParentInitializedRadius EulerNormalPacketParameters EulerPacketParameterEnvelope in
theorem source_parameter_bound {Ti ξ} (hTi : Ti ≤ previousShear S.J S.X n)
    (hxi : ξ ≤ terminalCap*P.restrictedState.labels.K^4) :
    parameterSize P.restrictedState.labels.K Ti P.restrictedParent.T⁻¹
      (560*P.stageFrame.horizon^10/P.stageFrame.epsilon) P.restrictedLow.L
      (spike S.J S.X n) ξ + shear S.J S.X n ≤ envelope S.J 4 S.X n := by
  rcases j_one S with hJ1
  rcases x_one S with hX
  rcases P.restrictedState.labels.K_one with hK1
  rcases S.sequence_one n with hs
  have pw p (hp : 3 ≤ p) {y} (hy : ↑(J S-1+n) ≤ y) : scaleSequence S.J S.X n/y^p ≤ predecessorExponent S.J S.X n := by
    have := stage_large S
    have : 0 < J S-1+n := by omega
    unfold predecessorExponent
    grw [← hy, ← pow_le_pow_right₀ _ hp]
    norm_cast
  rcases exp_le_exp_of_le $ le_mul_of_one_le_left ((pw 3 le_rfl le_rfl).trans' $ by positivity) $ Nat.one_le_ofNat (n := 320) with hExp
  have hK : P.restrictedState.labels.K^4 ≤ rexp (320*predecessorExponent S.J S.X n) := by
    erw [label_eq P, ← pow_mul]
    grw [show previousFrequency S.J S.D S.X n ≤ exp (scaleSequence S.J S.X n/↑(S.J-1+n)^4) from n.casesOn S.actual.initial_frequency fun _ ↦ (succ_exp hJ1 ..).le, pw 4 (by norm_num) le_rfl, ← exp_nat_mul]
    norm_num
    exact le_of_lt $ previousFrequency_pos _ _ S.x_pos n
  have := le_mul_of_one_le_left (le_trans (by positivity) hK) $ show 1 ≤ polynomialFactor S.J S.X n from one_le_mul_of_one_le_of_one_le (by bound) $ one_le_pow₀ hs
  rcases le_trans (le_trans (previousShear_le_normal hJ1 S.actual.initial_shear n) $ exp_le_exp_of_le $ pw 7 (by norm_num) le_rfl) hExp with hH
  have := P.geometryParameters.horizon_lower
  have key p hp := exp_le_exp_of_le $ pw p hp (y := ↑(J S+n)) $ by simp
  unfold envelope sourceConstant parameterSize
    parameterEnvelope constant polynomialFactor predecessorExponent spike EulerPacketSourceScaleSequence.shear at *
  rw [div_eq_mul_inv, neg_div, exp_neg, inv_inv]
  grw [epsilon_inv_le P, hH,
    le_trans P.source_horizon_bound (sourceTheta_bounds hJ1 Nat.one_le_ofNat S.sequence_one n).2, pow_le_pow_right₀ hs (by norm_num : 2 ≤ 100)]
  nlinarith [base_inverse_time_le hJ1 hX, key 3 le_rfl, key 5 $ by norm_num, le_self_pow₀ hK1 four_ne_zero,
    terminalCap_one, show X S^1000 ≤ _ from previousShear_monotone S n.zero_le, boundaryConstant_pos,
    show P.restrictedParent.T⁻¹ ≤ _ from le_of_le_of_eq (inv_anti₀ (by positivity [horizon_pos S]) $ le_trans P.nextTime_lower P.nextTime_lt_nextHorizon.le) $ inv_div _ _, show P.restrictedLow.L ≤ boundaryConstant gradientConstant*X S^1000 by
      unfold boundaryConstant LowBounds.L restrictedLow LowBounds.restrictTime
      split
      all_goals nlinarith [le_of_max_le_left $ le_of_max_le_right P.low_cost, finite_sum_le S.step_series n, delta_small S,
        one_le_pow₀ hX (n := 1000), boundaryLocalizationC1_nonneg]]
end

def activationGradient :=
  ‖fderiv ℝ (fun x ↦ P.state.evolution.velocity (P.time,x)) 0‖

theorem forward_normal_choice (P : Stage S 0) : P.stageData.m₀ =
    cross (unit $ P.stageFrame.m 0) (unit $ P.stageFrame.v 0) := by
  change unit ((P.restrictedParent.frame P.restrictedParent.zeroTime 0).adjoint _) = _
  simp [P.restrictedParent.frame_initial,adjoint_id,unit,crossAxis_unit]
  rfl

theorem restricted_strain_bound t :
    ‖P.restrictedParent.strain t 0‖ ≤ gradientConstant*previousShear S.J S.X n :=
  P.restrictedState.evolution.strain_eq t 0 ▸ gradient_bound P (initialInclusion P.nextHorizon_le t) _

theorem restricted_curvature_bound t :
    ‖P.restrictedParent.curvature t 0‖ ≤
      hessianConstant*previousShear S.J S.X n*olderShear S.J S.X n :=
  P.restrictedState.evolution.curvature_eq t 0 ▸ hessian_bound P (initialInclusion P.nextHorizon_le t) _


variable (hn : n ≠ 0)
include hn
theorem history_layer : P.time⁻¹ ≤ previousShear S.J S.X n := by
  apply le_trans _ $ le_trans (base_inverse_time_le S.j_one S.x_one) $ le_trans _ $ previousShear_monotone S hn.bot_lt
  simpa using inv_anti₀ (by positivity [horizon_pos S]) $ time_lower P hn
  show 2*previousShear S.J _ 0 ≤ shear _ _ 0
  nlinarith [shear_separation S 0, previousShear_one S 0]

def joinedHistory :
    InitialHistory P.stageData (time_pos P hn) P.time_lt_nextHorizon :=
  P.restrictedPacketInput.history _ _

theorem gradient_lower : previousShear S.J S.X n/2 ≤ activationGradient P := by
  rcases left_mem_Icc.2 P.time_lt.le with ht
  rcases previousShear_one S n with hs
  have := le_trans (norm_le_insert _ _) $ add_le_add (norm_sub_le _ _) $ P.parent.centerStrain_apply ⟨_,time_nonneg P,ht.2⟩ ▸ remainder_bound P.frame _ ht
  simp [← ParentFrame.shear.eq_1, norm_smul,frame_shear,abs_of_nonneg $ le_trans zero_le_one hs,
      unit_norm, velocity_nonzero P.frame _ ht, ray_nonzero P.frame _ ht, P.state.evolution.strain_eq, P.state.odd.position_zero, activationGradient] at this ⊢
  have : activationMargin ≤ 1/2 := one_div_le_one_div_of_le two_pos $ by
    unfold activationConstant
    nlinarith [hessian_nonneg]
  nlinarith [B_bound P.frame _ ht, frame_bound P, frame_error P, activation_small S hn]

end
variable {q : ℕ} {B} {S : Scales q B}
section
open ContinuousMap
variable {n} (P : Stage S n) (hn : n ≠ 0) (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)

open EulerPacketStageCost in
include hq hB in
theorem neighbor_error {E Ti Ei Hi} (hTi : 0 ≤ Ti) (hTik : Ti ≤ previousShear S.J S.X n) (hEi : 0 ≤ Ei)
    (hEik : Ei ≤ 2*previousShear S.J S.X n) (hHi : 0 ≤ Hi) (hHik : Hi ≤ 1)
    (hE : E ≤ envelope P.restrictedPacketInput.label.K Ti Ei Hi gradientConstant hessianConstant) :
    E*P.restrictedParent.ell ≤ neighborError S.J S.D S.X q n := by
  rcases frequency_guard S n with ⟨hk, hf⟩
  have := hk.one_le
  rcases previousShear_one S n with hH
  rcases P.restrictedPacketInput.label.K_one with hK
  unfold requiredExponent at hq
  have := gradient_nonneg
  have := hessian_nonneg
  have := constant_pos
  have := embeddingCost_nonneg
  have := labelHistoryConstant_pos
  rw [neighborError, rpow_natCast, rpow_natCast, ← P.scale_eq, mul_rotate]
  set X := 1+P.restrictedPacketInput.label.K+Ti+Ei+Hi+gradientConstant+hessianConstant
  refine mul_le_mul_of_nonneg_right (le_trans hE $ ge_trans (le_trans (le_of_abs_le $ eval_bound polynomial X $ by linarith) ?_) ?_) P.restrictedParent.ell_pos.le
  trans joinedThreshold gradientConstant hessianConstant*(P.restrictedPacketInput.label.K*previousShear S.J S.X n)^degree
  simp only [joinedThreshold, constant, degree, ← mul_pow, mul_assoc]
  gcongr
  nlinarith [one_le_mul_of_one_le_of_one_le hK hH]
  grw [le_trans (le_max_right _ _) $ le_trans hB hf]
  erw [label_eq, mul_pow, ← pow_mul, ← mul_assoc, ← pow_succ']
  gcongr
  omega
  rw [polynomial_eval]
  unfold envelope neighbor historySize frameAmplitude gradientAmplitude coefficientRadius
  apply le_add_of_le_of_nonneg
  swap
  positivity
  gcongr
  any_goals apply max_le
  any_goals linarith

open EulerPacketStageCost LabelData EulerPacketSourceGeometry.ParentFrame in
include hq hB in
theorem joined_source_neighbor :
    P.stageFrame.neighborCost (joinedHistory P hn) gradientConstant hessianConstant ≤ neighborError S.J S.D S.X q n := by
  let I := P.restrictedPacketInput
  let L := I.label
  let G := I.parent
  let D := P.stageData
  rcases time_pos P hn with ht
  have := hessian_nonneg
  have := L.K_one
  have hH : 1 ≤ P.stageFrame.shear := frame_shear P ▸ previousShear_one S n
  have := P.geometryParameters.epsilon_pos
  rcases frameAmplitude_nonneg L.K with hFn
  have := D.inverseBound_pos
  have := labelHistoryConstant_pos
  have := G.ell_pos
  refine le_trans ?_ $ neighbor_error P hq hB (by positivity) (history_layer P hn) (by positivity) P.epsilon_inv_le (by positivity) (inv_le_one_of_one_le₀ hH) le_rfl
  show _ ≤ _*G.ell
  unfold neighborCost terminalBound activationConstant envelope neighbor
  simp only [div_eq_mul_inv, mul_inv]
  grw [rayScale_inv_le_frameBound _ ht P.time_lt_nextHorizon, D.frameBound_le_of_frame hFn $ zb L.frame_scaled_bound, show norm D.M.derivative.field ≤ _ from scaled_first_majorant L ▸ SmoothCoefficientPath.derivative_norm_le_of_bound (le_trans (norm_nonneg _) $ L.strain_bound 1 G.zeroTime 0) (L.strain_bound 1), show norm D.normal.derivative.field ≤ _ from SmoothCoefficientPath.derivative_norm_le_of_bound (by positivity [coefficientRadius_nonneg L.K]) fun t x ↦ le_of_le_of_eq (normalCoefficient_derivative_bound _ _ I.normal_unit 1 _ (coefficientInverse_bound G.frame_det G.inverse_left L.scaledRadius_nonneg hFn L.frame_scaled_bound 1) t x) $ scaled_first_majorant L, show historyLabelDifferenceCost (joinedHistory P hn) ≤ _ from (I.initialHistoryCosts ht P.time_lt_nextHorizon P.time_one le_rfl).2, D.inverseBound_le_of_frame G.frame_det $ zb L.frame_scaled_bound]
  linarith
abbrev activation_exists :=
  let F := P.stageFrame
  have ht := lmem (D := stageData P) P.time_lt_nextHorizon
  have hs := P.frame_shear
  have hc := P.stageData.clamp_coe ⟨time P,P.time_nonneg,ht.2⟩
  exists_activated_primary _ _ _ (joinedHistory P hn) _ _ (F.ray_nonzero _ ht) (F.velocity_nonzero _ ht) (F.tangent _ ht)
    rfl (fun t ↦ P.restrictedState.evolution.curvature_symmetric _ 0)
    _ _ _ _ F.a _
    P.geometryParameters.shear_pos (hs.symm ▸ (inv_le_iff_one_le_mul₀ $ time_pos P hn).1 (history_layer P hn)) hessian_nonneg activationMargin_pos.le
    P.geometryParameters.epsilon_pos (fun t ↦ hs ▸ restricted_strain_bound P _) (hs ▸ (norm_le _ $ by positivity [hessian_nonneg]).2 fun t ↦ (restricted_curvature_bound P _).trans $ by nlinarith [mul_le_mul_of_nonneg_left (olderShear_le S n) hessian_nonneg, previousShear_one S n]) (by
      have := hessian_nonneg
      unfold activationMargin activationConstant
      field_simp
      linarith) ((norm_le_insert' _ _).trans $ (add_le_add (F.B_bound _ ht) (by
      rw [sub_right_comm, ← hc]
      exact F.remainder_bound _ ht)).trans $
        hs.symm ▸ (add_le_add P.frame_bound P.frame_error).trans (activation_small S hn)) $ (by
      rcases F.remainder_bound _ ht with h
      rw [sourceMatrix, hc] at h
      have := (quadratic_le_norm _ $ unit $ F.m P.time).trans $ mul_le_mul_of_nonneg_right h $ by positivity
      simp [inner_sub_left, real_inner_smul_left, inner_eq_zero_symm.1 $ unit_inner_zero $ F.tangent _ ht,
        unit_norm $ F.ray_nonzero _ ht] at this
      linarith : _ ≤ ⟪F.B P.time (unit $ F.m P.time),unit $ F.m P.time⟫+F.error).trans_lt $
      (add_le_add_right P.frame_error _).trans_lt $ compression P hn

def joinedPhysical : PhysicalGeometryData P.geometryParameters :=
  let h := (activation_exists P hn).choose_spec.choose_spec.2
  P.stageFrame.joinedPhysical _ _ _ _
    _ _ h.2.2.1 h.1 h.2.2.2.1 h.2.2.2.2
    ((P.geometry_cost (by norm_num) (by
      unfold ParentFrame.neighborCost ParentFrame.rayScale activationRayScale ParentFrame.epsilon
      positivity [le_trans (norm_nonneg _) h.2.2.1, P.frame.error_nonneg, historyLabelDifferenceCost_nonneg $ joinedHistory P hn])
      $ add_le_add P.frame_error $ joined_source_neighbor P hn hq hB).trans $ le_trans (le_add_of_nonneg_left $ by positivity [sequence_one S n]) $
    le_trans (S.renewal_series.term_le n) $ by norm_num) rfl

open EulerNormalPacketParameters in
theorem joined_parameter_bound : @joinedSize _ _ P.stageFrame (activation_exists P hn).choose (spike S.J S.X n) (shear S.J S.X n) ∈ Icc 1 (envelope S.J 4 S.X n) := by
  refine ⟨(joinedSize_bounds _ (time_pos P hn) (A := P.geometryParameters) _ (spike_pos S n) $ shear_pos S n).1, source_parameter_bound P (history_layer P hn) ?_⟩
  let L := P.restrictedState.labels
  have := frameAmplitude_nonneg L.K
  have := hessian_nonneg
  apply (activation_exists P hn).choose_spec.choose_spec.2.2.2.1.trans
  unfold terminalCap terminalConstant activationConstant
  grw [div_le_self (by
    unfold Data.inverseBound
    positivity) $ frame_shear P ▸ previousShear_one S n, P.stageData.inverseBound_le_of_frame P.restrictedParent.frame_det $ zb L.frame_scaled_bound,
    show frameAmplitude L.K ≤ (1+embeddingCost)*L.K^2 by
      unfold frameAmplitude gradientAmplitude
      nlinarith [L.K_one]]
  nlinarith [one_le_pow₀ (n := 4) L.K_one]

end

section
open Finset EulerPacketStageCost

variable {n} (P : Stage S n)
structure StepSource where
  geometry : PhysicalGeometryData P.geometryParameters
  model : PacketModel P.restrictedPacketInput (S.normal_frequency n) geometry.coordinates
    (spike S.J S.X n) $ geometry.amplitude (spike S.J S.X n) $ shear S.J S.X n
  choice : PacketChoice model P.restrictedState _ (S.support_pos $ n+1) (S.support_one _)
  error_le : geometry.d ≤ priorError S.J S.D S.X n+neighborError S.J S.D S.X q n
  coordinate_ne : model.coordinate ≠ 0
  ratio : ℝ
  ratio_nonneg : 0 ≤ ratio
  Q : ℝ
  Q_nonneg : 0 ≤ Q
  Q_le : Q ≤ (4+gradientConstant+hessianConstant)*exp (80*(scaleSequence S.J S.X n/↑(S.J-1+n)^4))
  ratio_le : ratio ≤ badConstant*Q^degree*P.stageFrame.horizon^5*exp (-(1/(4*P.frame.sigma)))
  early_size : ∀ t : Icc 0 P.nextHorizon, scaledTime P.time geometry.a geometry.ε t ≤ 1 →
    ∀ x, ‖P.stageData.normal t x‖*‖geometry.cutoffVelocity t x‖/geometry.targetSize ≤ ratio

-- Each branch supplies source data; one transition constructs the child stage.

def nextOfPacket (E : StepSource P) : Stage S (n+1) := open PhysicalGeometryData EulerPacketInitialScale Evolution in by
  let F := E.choice
  let G := E.geometry
  let A := P.geometryParameters
  let R := P.stageFrame
  have hy : G.y⁻¹=_ := inv_inv _
  rcases lt_of_lt_of_le one_pos $ S.sequence_one n with hx
  rcases A.y_pos with hy0
  have := A.epsilon_pos
  have := A.horizon_lower
  have herr : G.couplingError ≤ renewalCost S.J S.D 4 q frameConstant S.X n ∧
      1500*G.σ+30000000*neighborStabilityConstant*G.error*G.Θ^40 ≤ 1/4 := by
    have : G.y ≤ _ := inv_anti₀ hx $ by linarith [scaleSequence_double _ (le_of_lt S.stage_large) _ S.x_pos n]
    have : G.σ ≤ _ := (le_div_iff₀ hx).mpr P.normalized_sigma
    have := P.geometry_cost le_rfl G.d_nonneg E.error_le
    have := S.renewal_series.term_le n
    simp only [couplingError, error, renewalCost, div_eq_mul_inv] at *
    constructor
    all_goals nlinarith [A.y_small, A.sigma_small, pow_pos hy0 3, mul_pos (mul_pos A.sigma_pos hy0) hy0]
  rcases P.coupling_pos with ha
  let r := E.ratio
  have := E.ratio_nonneg
  have := gradient_nonneg
  have := goodRatio_pos
  have := (S.normal_frequency n).pos
  have := hessian_nonneg
  let pS := previousShear S.J S.X n
  let δ := spike S.J S.X n
  let H := shear S.J S.X n
  rcases S.spike_pos n with hd
  have := S.shear_pos n
  rcases S.previousShear_one n with z2
  have : 4*pS ≤ H := by nlinarith [S.shear_separation n]
  rcases G.target_positive with ht0
  rcases G.geometryConclusion with gc
  let s := scaledTime P.time G.a G.ε
  choose b0 b1 b2 b3 using
    F.child_bounds (S.spike_one n) (by
      unfold amplitude
      positivity)
      (H*(goodRatio+r)) (H*(δ*goodRatio+r))
      (P.gradient_bound $ initialInclusion P.nextHorizon_le ·) (fun _ ↦ P.hessian_bound _) (1 ≤ s ·) (if 1 ≤ s · then H*goodRatio else H*r) (ite_eq_right ((mul_nonpos_of_nonneg_of_nonpos (by positivity) $ sub_nonpos.2 G.time_nonneg).trans_lt one_pos).not_ge).le
      (by
        intro
        split_ifs
        all_goals nlinarith)
      (by
        intro
        split_ifs
        all_goals nlinarith [mul_pos hd goodRatio_pos])
      (by
        intro t ht x
        erw [map_smul, real_inner_smul_right]
        by_cases hx : innerCutoff x=0
        simp [hx]
        have := gc.positive_pressure ⟨x,le_of_lt $ mem_ball_zero_iff.1 $ innerCutoff_support $ subset_tsupport _ hx⟩ _ ⟨ht,G.scaledTime_upper t⟩
        erw [G.time_eq,G.ray,G.strain] at this
        have := innerCutoff_nonneg x
        positivity) (by
        intro t x
        erw [mul_comm_div, mul_assoc]
        split_ifs with h
        all_goals gcongr
        exact G.cut_size t x goodRatio_pos.le le_rfl ((div_le_iff₀ ht0).2 $ gc.horizon_size · _ ⟨h,G.scaledTime_upper t⟩)
        exact E.early_size t (le_of_not_ge h) x)
  have htime : G.targetTime=P.nextTime := (hy ▸ P.physical_target_eq_nextTime :)
  let Q := F.renewFrame P.nextTime (le_trans P.time_nonneg P.time_lt_nextTime.le) z2 (S.olderShear_le n)
    (fun _ _ ↦ P.restricted_strain_bound _) (fun _ _ ↦ P.restricted_curvature_bound _) E.coordinate_ne
  have := S.step_series.term_le n
  have := S.delta_small
  have : 0 ≤ gradientConstant*goodRatio*δ*H*pS := by positivity
  have : H*r ≤ 2*gradientConstant*pS*(H*r) := le_mul_of_one_le_left (by positivity) $ by nlinarith [gradient_properties]
  have : _ ≤ stepCost S.J S.X n := add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (a := δ*H) (previousShear_le_normal S.j_one S.actual.initial_shear n) $ by positivity) $ by positivity) $ add_le_add_left (show 2*gradientConstant*pS*H*E.ratio ≤ _ by
    have := badConstant_pos
    have := E.Q_nonneg
    have : H ≤ _ := exp_le_exp.2 $ rpow_natCast _ 5 ▸ current_real_power_le_previous (le_of_lt S.stage_large) S.x_one n 4 5 $ by norm_num
    grw [show pS ≤ H by linarith, this, this, E.ratio_le, E.Q_le, P.source_horizon_bound.trans (sourceTheta_bounds S.j_one Nat.one_le_ofNat S.sequence_one n).2,
      show -(1/(4*P.frame.sigma)) ≤ -scaleSequence S.J S.X n/8 by
        have := P.sigma_pos
        field_simp
        linarith [P.normalized_sigma]]
    simp only [badCost, monomialCost, badCoefficient, ↓mul_pow, rpow_zero, add_mul, two_mul, exp_add, ← exp_nat_mul]
    apply le_of_sub_nonneg
    ring_nf
    positivity) _
  have := P.low_cost
  simp at this
  have hT : F.parent.T ≤ _ := le_trans P.nextHorizon_le P.horizon_le

  have := abs_le.mp gc.next_frame.2
  rw [hy, show G.nextTilt=Q.sigma^2 by
    rw [nextTilt, htime] at *
    exact (sq_sqrt $ by nlinarith).symm] at this
  have := le_trans gc.next_frame.1 herr.1
  refine ⟨F.parent, F.state, F.initial_support P.initial_support, childLowBounds (H := P.restrictedLow) b0 b3
    le_rfl P.restrictedLow.r_le_quarter le_rfl (.inl le_rfl) (by positivity)
    (by positivity [P.low.K_nonneg])
    (fun x _ ↦ b0 x) $ by
      apply S.localized.trans'
      simp [restrictedLow, LowBounds.restrictTime, P.radius_eq, baseGuardCost]
      have := boundaryLocalizationC2_nonneg
      have := baseRadius_pos S.x_pos
      have := P.restrictedParent.T_pos
      have := initialCoefficientCost_nonneg
      gcongr ?_ * (?_^2/2) + ?_ * ?_ + _ * ?_ * _ * ?_
      all_goals linarith [S.pressure_small, finite_sum_le S.step_series n], fun _ ↦ P.nextTime, fun _ ↦ P.nextTime_lower,
    rfl, hT, rfl, F.label_constant, (b1 · · |>.trans $ by
      change _ ≤ gradientConstant*H
      nlinarith [gradient_properties]),
    (b2 · · |>.trans $ by
      change _ ≤ hessianConstant*H*pS
      nlinarith [mul_le_mul_of_nonneg_left z2 hessian_nonneg, one_le_mul_of_one_le_of_one_le (show 1 ≤ H by linarith) z2, S.olderShear_le n, hessian_properties]), by
      simp [childLowBounds, lowBoundsFromPhysical, restrictedLow, LowBounds.restrictTime, sum_range_succ]
      and_intros
      all_goals linarith, P.radius_eq, Q, by
      simp [ParentFrame.shear,primaryShear,← htime]
      change _*H/G.targetSize/_*G.targetSize=H
      field_simp, le_rfl, le_rfl, by
      rw [nextCoupling, htime] at this
      change |Q.a/P.frame.a-1| ≤ _ at this
      rw [div_sub_one ha.ne', abs_div, abs_of_pos ha, div_le_iff₀ ha] at this
      rw [sum_range_succ]
      nlinarith [abs_sub_le Q.a P.frame.a 1, P.coupling_error, P.coupling_bounds.2, S.renewal_series.nonneg n], by linarith, by linarith, ?_⟩
  intro
  simp [← htime, real_inner_comm]
  have := G.error_le_one
  have := G.target_pos
  unfold error at *
  have : 3*(R.G+G.d)+1 < G.compressionScale := (lt_div_iff₀ $ by positivity).2 $ calc
    _ ≤ 5*R.G^2*(20*G.ε*G.Θ) := by
      gcongr
      all_goals linarith [le_self_pow₀ R.G_lower two_ne_zero, G.target_le_Theta, R.G_lower, (by positivity : 0 ≤ G.ε*G.Θ*R.G^2)]
    _ < G.a := by linarith [A.coupling_lower, G.d_nonneg]
  have : -(G.targetShear*G.ε)/(10*G.target) ≤ -G.compressionScale := by
    grw [← G.target_shear_lower, compressionScale]
    field_simp
    linarith
  exact (add_le_add gc.compression_bound $ S.priorError_one _).trans_lt $ by linarith

variable (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)

open EulerNormalPacketParameters in
def stepSource : StepSource P := open Scales EulerPacketPrimaryFactorization PhysicalGeometryData ParentFrame LabelData PacketStageInput Data ContinuousMap in by
  rcases spike_pos S n with hd
  rcases shear_pos S n with hH
  rcases le_of_lt hH with hH'
  rcases normal_frequency S n with hu
  have G := geometryParameters P
  rcases le_of_lt G.growth_constant_pos with hg
  rcases j_one S with hj
  have := horizon_pos S
  have := sequence_one S n
  rcases previousShear_one S n with hs
  rcases size_bounds P.restrictedPacketInput 0 le_rfl hg hd hH' with hX
  have hP : parameterSize P.restrictedPacketInput 0 _ _ 0 _ ≤ _ := source_parameter_bound P (by positivity) $ by
    simp
    positivity [terminalCap_one]
  rcases le_trans hX.1 hP with hE
  rcases le_trans (le_trans hP $ le_trans (le_self_pow₀ hE frequencyPower.succ_ne_zero) $ le_mul_of_one_le_left (by positivity) $
    le_add_of_nonneg_right frequencyConstant_pos.le) $ guard_of_cost_le $ le_trans (frequency_cost_le S n) $ by linarith [delta_small S] with henv
  rcases le_trans hX.2.1 $ le_trans henv $ rpow_le_self_of_one_le hu.one_le $ by norm_num [theta] with hK
  have hl : P.parent.ell⁻¹ ≤ frequency S.J S.X n^(3/4 : ℝ) := by
    rw [scale_eq]
    refine le_trans (inv_anti₀ hd $ exp_le_exp.2 ?_) $ le_trans hX.2.2.2.2.2.2.1 $ le_trans henv $ rpow_le_rpow_of_exponent_le hu.one_le $ by norm_num [theta]
    simp only [neg_div, neg_le_neg_iff, ← rpow_natCast]
    gcongr
    all_goals
      norm_cast
      linarith
  have := cutoffBound_pos
  rcases G.horizon_lower with hh
  rcases le_of_lt $ div_pos P.coupling_pos P.epsilon_pos with hce
  have := gradient_nonneg
  have := hessian_nonneg
  cases n
  · have hE : forwardError P.stageFrame ≤ _ := add_le_add P.frame_error $ le_trans (scaled_first_majorant _ ▸ SmoothCoefficientPath.derivative_norm_le_of_bound (le_trans (norm_nonneg _) $ P.restrictedPacketInput.label.strain_bound 1 P.restrictedParent.zeroTime 0) (P.restrictedPacketInput.label.strain_bound 1)) $ neighbor_error P hq hB zero_le_one hs le_rfl (by linarith) le_rfl zero_le_one $ by simp [EulerPacketStageCost.envelope,neighbor]
    let F := P.stageFrame.forwardPhysical P.forward_normal_choice P.geometryParameters P.restrictedParent.frame_initial $ (P.geometry_cost (by norm_num) forwardError_nonneg hE).trans $ le_trans (le_add_of_nonneg_left $ by positivity [sequence_one S 0]) $
    le_trans (S.renewal_series.term_le 0) $ by norm_num
    have hr : 0 ≤ earlyRatio P.stageFrame := by
      unfold earlyRatio
      positivity
    have hc : norm (P.stageFrame.forwardCoordinate P.forward_normal_choice) = 1 := by
      simp [ParentFrame.forwardCoordinate, unit_norm $ velocity_nonzero P.stageFrame 0 $ lmem P.stageData.T_pos]
    let C := Classical.choice $ exists_forwardPacketChoice P.restrictedPacketInput hd
      (P.stageFrame.forwardCoordinate P.forward_normal_choice) hu
      (support_pos S 1) (support_one S 1) (spike_one S 0) (div_pos (mul_pos hd hH) F.target_positive)
      hg hH' _
      (div_one (_ : ℝ) ▸ controlledGrowth P.stageData F (by simp) (by simp [sourceMatrix]) (by simp [sourceRay]) hd.le hH')
      (source_frequency S 0 (size_bounds P.restrictedPacketInput _ le_rfl hg hd hH').1 $
        source_parameter_bound P (by positivity) $ hc ▸
          one_le_mul_of_one_le_of_one_le terminalCap_one (one_le_pow₀ $ K_one P.restrictedState.labels))
      hK hl
    exact ⟨F,_,C,hE,
      ne_zero_of_norm_ne_zero $ hc ▸ one_ne_zero,
      _,hr,1,zero_le_one,
      one_le_mul_of_one_le_of_one_le (by linarith) $ one_le_exp $ by positivity,
      by
        rw [earlyRatio, stageFrame_sigma, badConstant]
        apply le_of_sub_nonneg
        ring_nf
        positivity [constant_pos],
      fun t ht x ↦ cut_size F t x hr le_rfl (F.geometryConclusion.early_size · _ ⟨mul_nonneg hce $ sub_nonneg.2 t.2.1, ht⟩)⟩
  · rename_i j
    rcases j.succ_ne_zero with hn
    rcases time_pos P hn with htp
    rcases time_lt_nextHorizon P with htT
    let F := joinedPhysical P hn hq hB
    rcases (activation_exists P hn).choose_spec.choose_spec with h
    rcases h.2.2.2.1 with hnorm
    let ξ := (activation_exists P hn).choose
    let C := Classical.choice $ exists_geometryJoinedChoice P.restrictedPacketInput htp
      htT _ hd _ hu _
      (support_pos S $ j+2) (support_one S _) F (spike_one S _) hH
      (rayScale_inv_le_frameBound P.stageFrame htp htT) ((joined_parameter_bound P hn).elim $ source_frequency S _) hK hl
    rcases le_trans (norm_nonneg _) hnorm with hb
    rcases badRatio_nonneg P.stageFrame (joinedHistory P hn) _ _ F.ray_scale_pos
        hh hb with hr0
    let L := P.restrictedPacketInput.label
    set X := 1+L.K+P.time⁻¹+P.stageFrame.shear⁻¹+gradientConstant+hessianConstant with hXd
    exact ⟨F,_,C,
      add_le_add P.frame_error $ joined_source_neighbor P hn hq hB,
      P.restrictedParent.joined_initialCoordinate_ne_zero _ P.restrictedPacketInput.coordinates _ _ _ h.1,
      _,hr0,X,
      by positivity [K_one L, G.shear_pos],
      by
        rw [hXd, stageFrame_shear, frame_shear]
        have := sequence_one S j
        have hK : L.K = _ := P.label_eq.trans $ by rw [previousFrequency, frequency, succ_exp hj, ← exp_nat_mul]
        have : _ ≤ L.K := le_trans (history_layer P hn) $ le_trans (exp_le_exp.2 $ by
          gcongr
          all_goals norm_cast
          linarith) $
          le_of_le_of_eq (le_self_pow₀ (one_le_exp $ by positivity) $ by norm_num) P.label_eq.symm
        nlinarith [hK ▸ K_one L, inv_le_one_of_one_le₀ hs],
      by
        let D := P.stageData
        refine (fun _ _ _ _ _ _ hf0 _ ↦ ?_) (K_one L) (inv_pos_of_pos htp) (inv_pos_of_pos G.shear_pos) embeddingCost_nonneg labelHistoryConstant_pos constant_pos (frameAmplitude_nonneg X) D.inverseBound_pos
        have hX : 1 ≤ X := by linarith
        have hF t x : _ ≤ frameAmplitude X :=
          (zb L.frame_scaled_bound t x).trans $ by
            unfold frameAmplitude gradientAmplitude
            gcongr
            linarith
        have := historyLabelSizeCost_nonneg $ joinedHistory P hn
        have := F.ray_scale_pos
        rw [badRatio, stageFrame_sigma, mul_div_assoc, show badConstant*X^degree*P.stageFrame.horizon^5 = cutoffBound*(8232*exp 9*(X^degree*P.stageFrame.horizon^5)+4*P.stageFrame.horizon*(constant*X^degree*P.stageFrame.horizon^4)) by
          unfold badConstant
          ring]
        gcongr
        apply le_mul_of_one_le_left _ $ one_le_pow₀ hX
        positivity
        apply le_trans _ $ le_mul_of_one_le_right _ $ one_le_pow₀ hh
        apply le_trans _ $ le_of_abs_le $ eval_bound polynomial X hX
        rw [polynomial_eval]
        apply le_add_of_nonneg_of_le
        unfold neighbor gradientAmplitude
        positivity
        calc
          _ = 8*(5+64*gradientConstant^2+2*hessianConstant)*D.inverseBound^2*F.s₀⁻¹*historyLabelSizeCost (joinedHistory P hn)*P.stageFrame.shear⁻¹ := by
            unfold activationConstant
            ring
          _ ≤ _ := by
            unfold historySize
            gcongr
            any_goals linarith [D.inverseBound_pos]
            exact D.inverseBound_le_of_frame P.restrictedParent.frame_det hF
            exact le_trans (P.stageFrame.rayScale_inv_le_frameBound htp htT) $ D.frameBound_le_of_frame hf0 hF
            apply le_trans (initialHistoryCosts _ htp htT P.time_one le_rfl).1
            gcongr
            linarith
        positivity,
      fun t ht x ↦ by
        have := inverseBound_pos P.stageData
        rcases historyLabelSizeCost_nonneg $ joinedHistory P hn with hl
        by_cases hh : t ≤ time P
        refine cut_size F t x hr0 ?_ fun y ↦
          (ratio_bound_from_target_growth F.ray_scale_pos F.Theta_pos (mul_nonneg (mul_nonneg this.le hl) hb) ?_
            F.geometryConclusion.target_growth).2
        rotate_left
        erw [size, time_eq, ray, w, show ∀ s, velocity F y s = uncutVelocity (joinedHistory P hn) ξ s y from fun _ ↦ rfl, uncutVelocity_history (t := ⟨t,t.2.1,hh⟩), mul_assoc]
        gcongr
        exact le_trans ((P.stageData.FInv _ y).adjoint.le_opNorm_of_le P.stageData.m₀_unit.le) $
          by simpa using inverse_norm P.stageData _ y
        exact le_trans (norm_coe_le_norm ..) $
            le_of_opNorm_le_of_le _ (label_core _ y).1 hnorm
        refine cut_size F t x hr0 ?_ (F.geometryConclusion.early_size · _ ⟨mul_nonneg hce $ by linarith, ht⟩)
        all_goals
          rw [badRatio, mul_assoc cutoffBound]
          gcongr
          simp
          positivity [F.ray_scale_pos]⟩

end
open SmoothL2Field EulerPacketInitialScale EulerPacketInitialAmplitude EulerPacketInitialCost

def initialField {n} (P : Stage S n) :=
  P.state.regularity.velocity P.parent.zeroTime

variable (P : ∀ n, Stage S n) (hq hB)
  (hstep : ∀ n, subField (P $ n+1).initialField (P n).initialField = ((P n).stepSource hq hB).model.initial)

include hstep in
theorem initialSteps_summable s :
    Summable fun n ↦ tensorNorm s $ subField (P $ n+1).initialField (P n).initialField := by
  rcases Nat.le_of_succ_le S.stage_large with hJ
  rcases EulerNormalPacketParameters.sourceConstant_pos 4 with hC
  have hK : 0 < sourceConstant s := coefficientCost_pos
  have := constant_pos
  refine ((mean_summable hJ 320 hC (mul_pos this hK) (degree+sourcePower s) s S.x_one).add
    $ mean_summable hJ 320 hC hK (sourcePower s) s S.x_one).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop $ 8*(s+2)] with n hn
  rcases n with _|n
  omega
  let Q := P $ n+1
  rcases Q.time_pos n.succ_ne_zero with ht
  rcases Q.joined_parameter_bound n.succ_ne_zero with ⟨hX, hp⟩
  have := S.support_pos $ n+1
  have := (S.normal_frequency $ n+1).pos
  rcases joined_primitives _ ht _ (Q.joinedPhysical n.succ_ne_zero hq hB) _ (S.spike_pos _) (S.spike_one _) (S.shear_pos _) $ Q.stageFrame.rayScale_inv_le_frameBound ht Q.time_lt_nextHorizon with ⟨J,N,M,hp',ha,hamp⟩
  rw [norm_of_nonneg $ tensorNorm_nonneg _ _, hstep]
  refine le_trans (initialized_initial_polynomial_bounds rfl ht (S.spike_one _) subset_rfl ?_ hX hp' ha (S.normal_frequency _).four (S.source_frequency _ hX hp) s) ?_
  exact div_pos (mul_pos (S.spike_pos _) $ S.shear_pos _) (Q.joinedPhysical ..).target_positive
  unfold meanMajorant
  grw [show Q.restrictedPacketInput.meanData.ℓ = _ from Q.scale_eq, hamp _ Q.normalized_sigma, show ∀ a b c d e f g : ℝ, a*b*(c*d*e)*(f*g) = a*(b*e)*(c*f*(d*g)) by intros; ring, pow_add]
  have := le_trans hX hp
  gcongr
  any_goals exact hp
  refine mul_le_mul_of_nonneg_left ?_ $ by positivity
  have : (s+(2:ℕ):ℝ)*8 ≤ (S.J+(n+1):ℕ)^2 := by
    norm_cast
    nlinarith
  have := S.sequence_one $ n+1
  simp only [frequency, ← exp_nat_mul, ← exp_neg, ← exp_add, exp_le_exp]
  field_simp
  nlinarith

end Stage

def constructionScales :=
  Classical.choice $ exists_scales requiredExponent
    (commonThreshold gradientConstant hessianConstant) $ by positivity

def packets n := (n.rec constructionScales.firstStage fun _ P ↦ P.nextOfPacket $ P.stepSource le_rfl le_rfl : Stage constructionScales n)

end EulerPacketInduction
open SmoothTimeField
namespace EulerParentPacketFrames.SobolevData
variable {A} {E : Evolution A} (S : SobolevData E)
theorem velocity_solenoidal t : (S.velocity t).toLp ∈ solenoidalSpace := by
  apply smooth_mem_solenoidal $ SmoothL2Field.smooth _
  intro
  simpa [divergence_eq_trace, ← funext $ velocity_match S t, ← E.strain_at_normalized_inverse, realField, extendPath, ← operatorMatrix_det, A.determinant] using symm $ ((fun a ↦ EulerLinearEvolutionDeterminant.operatorJacobi _ (fun _ ↦ A.strain t a) _ $ (A.frame_time t a).congr_deriv $ ext $ by simpa using A.strain_equation t a) _).derivWithin $ uniqueDiffOn_Icc A.T_pos _ t.2

def ordinaryEvolution : EulerOrdinarySobolev.Evolution A.T A.T_nn :=
  ⟨S.velocity, S.force, velocity_continuous S, force_continuous S, velocity_solenoidal S, fun t ↦ by
    refine gradient_mem (potential_smooth (E.pressure_differentiable t) ?h) ?h
    simp [E.pressure_gradient, force_match S], fun t ht x ↦ by
    rcases (E.velocity_differentiable t ht x).hasFDerivAt with hu
    refine ((hu.comp t $ hasFDerivAt_prodMk_left t x).hasDerivAt.congr_deriv ?_).congr_of_eventuallyEq ?_
    simp [(Function.comp_def .. ▸ hu.comp x (hasFDerivAt_prodMk_right t x)).fderiv, ← funext $ velocity_match S _, ← force_match S, ← E.pressure_gradient, eq_neg_of_add_eq_zero_right $ E.momentum_zero t ht x, neg_add_eq_sub, ← map_sub]
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    simp [← velocity_match S, projIcc_of_mem, Ioo_subset_Icc_self hr]⟩
