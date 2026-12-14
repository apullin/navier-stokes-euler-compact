import Euler.PacketProviders
import Mathlib.Data.Int.Star
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# The all-order drift correction tower

The all-order drift correction assembly, packet cylinder fields, joined/forward/primary
transverse packets, constant corrections and packet time profiles.
-/

open ContinuousLinearMap EulerAllOrderCorrectionData EulerBoundedFieldCalculus EulerCorrectionEnergyData EulerCylinderSobolev EulerCylinderSobolevSpace EulerGevrey EulerGevreyOrderZero EulerH6Pressure EulerJetProductBounds EulerLiftedGradientSpace EulerLpCylinderRectangular EulerMeanCoefficients EulerMetricTransport EulerOperatorGevreyCalculus EulerPacketWeights EulerSmoothLimit EulerSobolevCoefficientPressure EulerSobolevDriftNorm EulerSobolevGevreyOperators EulerSobolevL2Product EulerSobolevPointEvaluation EulerSobolevTransport EulerSpatialSobolevInverse EulerTransportDerivatives EulerVectorCylinder EulerVolterraConvolution Filter Finset InnerProductSpace MeasureTheory Set
set_option maxSynthPendingDepth 5
open scoped ContDiff RealInnerProductSpace

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 3600000
set_option maxRecDepth 2048

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
noncomputable section
variable {T : ℝ}
open ContinuousMap EulerPacketProfileRecursion EulerPacketPiola EulerPacketPointJets EulerLpCylinderTranslation EulerCylinderSmoothOrbit EulerParameterWordGevrey EulerLpCylinderPaths EulerCylinderScalarPrimitive EulerTransversePacketProvider EulerFiniteGrades EulerPacketCofactor EulerContinuousBoundedTensor EulerCylinderPathProduct EulerCylinderConstantMap EulerPacketTailBound EulerSobolevJointEvaluation EulerCylinderCoordinates EulerCylinderJetLp EulerCylinderPhysicalTensor EulerTransversePacketProvider.Data EulerLpSupportedSubspace EulerCylinderAngleAverage EulerTransverseBoundedFrame QuotientAddGroup EulerSourceCylinderEquation EulerPacketCylinderField EulerCylinderFieldReflection EulerTimeLpGramGevrey EulerSourceCylinderForwardSobolev EulerSourceCylinderTimeBounds EulerSourceForwardCoefficient EulerLinearFundamentalExistence EulerLinearDuhamel EulerTransverseForwardCoefficientGevrey EulerSourceNormalCoefficient EulerSourcePotentialCoefficient EulerFixedEvolutionSobolev EulerTransverseFixedSobolev EulerTimeLpGramSobolev EulerTimeIntervalRestriction EulerElapsedTimePathGluing EulerSourceNormalResidualBounds EulerCylinderDirichlet.Coefficients EulerTransversePacketEndpoint Lp EulerContinuousPathCalculus EulerLpCylinderCoefficients EulerLpOperatorField EulerSourceCylinderForcing
open scoped BoundedContinuousFunction

-- Merged_LiftedVelocitySplit

-- Merged_PacketFiniteFieldAlgebra

-- Merged_PacketShiftArithmetic
namespace EulerPacketShiftArithmetic

variable (p)
def highShift := 100*p-80
def meanShift := 100*p-140
def highForceShift := highShift p-10
def meanForceShift := meanShift p-10

end EulerPacketShiftArithmetic

-- Merged_PacketParentCoefficientBounds
namespace EulerPacketCofactor
variable {K} [TopologicalSpace K] [CompactSpace K] {F F1 M F2 H : SmoothCoefficientPath K EndSpace} {I : ContinuousMap K (BoundedContinuousFunction Space EndSpace)} (hdet : ∀ t x, (operatorMatrix $ F t x).det = 1)
  (h1 : ∀ t x v, F1 t x v = M t x (F t x v)) (h2 : ∀ t x v, F2 t x v = -H t x (F t x v)) (hI : ∀ t x v, I t x (F t x v) = v)
  {R C C1 C2} (hR : 0 ≤ R) (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
  (hF : HasUniformSpatialMajorant (fun t x ↦ F t x) R C)
  (hF1 : HasUniformSpatialMajorant (fun t x ↦ F1 t x) R C1)
  (hF2 : HasUniformSpatialMajorant (fun t x ↦ F2 t x) R C2)
include hC in
theorem coefficientPath_norm_le (hF : ∀ t x, ‖F t x‖ ≤ C) : norm F.field ≤ C :=
  by simp_all [norm_le, BoundedContinuousFunction.norm_le]

include hdet hI in
theorem coefficientInverse_norm_le (hF : ∀ t x, ‖F t x‖ ≤ C) :
    norm I ≤ 3*C^2 :=
  (norm_le I $ by positivity).2 fun t ↦ BoundedContinuousFunction.norm_le_of_nonempty.2 fun x ↦ by grw [inverse_eq_adjugate (hdet t x) $ hI t x, adjugate_norm, hF]

include hR hC hF
theorem adjb t : HasDerivativeMajorant (adjugate $ F t ·) R (9*C^2) 0 := fun n x ↦ by
  have h k := le_of_eq_of_le (abs_norm _) $ hF k t x
  unfold adjugate cofactorBilinear
  grw [norm_iteratedFDeriv_le_of_bilinear _ (F.smooth t) (F.smooth t) x natCastLeInftyPS, cofactorLinear.mkContinuous₂_norm_le zero_le_three cofactorValue_norm, le_of_abs_le $ sequence_product_majorant R C C hR hC hC 0 0 _ h h n]
  linarith

variable (n t x)
include hdet h1 hC1 hF1 in
theorem coefficientStrain_bound :
    ‖iteratedFDeriv ℝ n (M t) x‖ ≤ 27*C^2*C1*majorant R 0 n := by
  refine Eq.trans_le ?_ $ le_of_le_of_eq (clm_comp_bound (F1.smooth t) ?_ hR hC1 ?_ (hF1 · t ·) (adjb hR hC hF t) n x) ?_
  congr 2
  ext y v : 2
  exact ((h1 t y _).trans $ congrArg _ $ DFunLike.congr_fun (comp_adjugate _ $ hdet t y) v).symm
  have := F.smooth t
  unfold adjugate
  fun_prop
  positivity
  ring_nf

include hdet h2 hC2 hF2 in
theorem coefficientCurvature_bound :
    ‖iteratedFDeriv ℝ n (H t) x‖ ≤ 27*C^2*C2*majorant R 0 n :=
  by simpa using neg_bound (coefficientStrain_bound (M := H.map $ -1) hdet (by simp [h2]) hR hC hC2 hF hF2 · t) n x

include hdet hI in
theorem coefficientInverse_bound :
    ‖iteratedFDeriv ℝ n (I t) x‖ ≤ 9*C^2*majorant R 0 n :=
  funext (fun x ↦ inverse_eq_adjugate (hdet t x) $ hI t x) ▸ adjb hR hC hF t n x

end EulerPacketCofactor

-- Merged_PacketFieldSobolev

-- Merged_PacketFieldSobolev


namespace EulerAllOrderCorrectionData.FieldTower
variable (A B : FieldTower T) (t : EvolutionInterval T)

def pointField x :=
  pointEvaluation x $ realization A 3 t

theorem pointField_ae :
    A t =ᵐ[liftMeasure] A.pointField t :=
  value_eq A 3 t ▸ representative_ae _

theorem pointField_joint_continuous : Continuous A.pointField.uncurry :=
  continuous_eval.comp $ (boundedRepresentative.continuous.comp (realization A 3).continuous).prodMap continuous_id

theorem pointField_unique  {g} (hg : Continuous g) (ha : A t =ᵐ[liftMeasure] g) :
    pointField A t = g :=
  Measure.eq_of_ae_eq ((pointField_ae A t).symm.trans ha) (representative_continuous _) hg

theorem pointField_smooth  x :
    ContDiff ℝ ∞ (localFieldLift (pointField A t) x) :=
  let ⟨_,hg,ha⟩ := exists_smooth_representative _ _ (value_eq A · t)
  pointField_unique _ t (smoothField_continuous _ hg) ha ▸ hg x

def add : FieldTower T where
  field := field A+field B
  realization q := realization A q+realization B q
  value_eq q t := congrArg₂ (·+·) (value_eq A q t) $ value_eq B q t

def smul (c : ℝ) : FieldTower T where
  field := c • field A
  realization q := c • realization A q
  value_eq q t := congrArg (c • ·) $ value_eq A q t

theorem add_pointField :
    (add A B).pointField t = fun x ↦ pointField A t x+pointField B t x :=
  funext fun x ↦ map_add (pointEvaluation x) _ _

def multiply (C : CoefficientTower T) : FieldTower T where
  field := (valueOperator 0).compLeftContinuous ℝ _
    ⟨fun t ↦ coefficientSobolevOperator _ $ realization A 0 t,
      (C.continuous 0).clm_apply (A.realization 0).continuous⟩
  realization q := ⟨fun t ↦ coefficientSobolevOperator _ $ realization A q t,
    (C.continuous q).clm_apply (A.realization q).continuous⟩
  value_eq q t := by
    change _=value (coefficientSobolevOperator _ _)
    simp [value_eq A]

section
variable {s q n} (hq : 3 ≤ q) (hn : n+q ≤ s)
include hq hn
theorem pointField_wordAtLevel w x :
    pointEvaluation x (restrictOperator hq $ wordAtLevel q n w hn $ realization A s t) =
      iteratedFieldDerivative w (pointField A t) x :=
  pointEvaluation_eq _ _ _ (smoothField_continuous _ $ iteratedFieldDerivative_smooth w _ $ pointField_smooth A t) $ wordAtLevel_ae q n w hn _ _ (value_eq A s t ▸ A.pointField_ae t) $ pointField_smooth A t

theorem pointField_wordSum_le_block {t x X} (h : blockNorm (toJet $ realization A s t) q n ≤ X) :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative w (pointField A t) x‖) ≤
      sobolevEmbeddingConstant 3*X := by
  grw [← h, blockNorm_wordSum _ hn, mul_sum]
  gcongr
  grw [← pointField_wordAtLevel A t hq hn _ x, le_opNorm, pointEvaluation_norm_le, restrictOperator_bound, norm_le_sumNorm]
  all_goals apply sobolevEmbeddingConstant_nonneg

end

theorem block_le_weighted {s q N n ρ C} {u : SobolevSpace s} (hnN : n ≤ N) (hr' : 0 < ρ) (hC : weightedNorm q N ρ u ≤ C) :
    blockNorm (toJet u) q n ≤ C*ρ⁻¹^n*↑n.factorial^2 :=
  ((le_div_iff₀' $ weight_pos hr' n).2 $ le_trans (single_le_sum (fun j _ ↦ mul_nonneg (weight_pos hr' j).le $ blockNorm_nonneg _) $ by simpa) hC).trans_eq $ by
    simp [weight]
    field_simp

def toSmoothTimeField : SmoothTimeField (EvolutionInterval T) LiftTangent Space :=
  let cpm := ((BoundedContinuousFunction.compContinuousCLM Space ℝ ⟨coveringMap, coveringMap_isOpenQuotient.continuous⟩).comp boundedRepresentative).compLeftContinuous ℝ $ EvolutionInterval T
  let cb := (EuclideanSpace.basisFun _ ℝ).toBasis.map coordinateLinearEquiv
  ⟨cpm $ A.realization 3, (coverField_contDiff $ A.pointField_smooth ·),
    fun n ↦ coordinatePath cb n fun w ↦ cpm $ (wordAtLevel 3 n w le_rfl).compLeftContinuous ℝ _ $ A.realization _,
    fun n t x ↦ coordinatePath_eq _ fun w ↦ (A.pointField_wordAtLevel t le_rfl le_rfl w $ coveringMap x).trans $ by
      show _ = iteratedFDeriv ℝ n (fun y ↦ A.pointField t $ coveringMap y) x _
      rw [coverField_eq_euclidean, coordinateEquiv.symm.toContinuousLinearMap.iteratedFDeriv_comp_right (euclideanLift_smooth _ (A.pointField_smooth t) 0) x natCastLeInftyPS]
      simpa [euclideanLift, localFieldLift, cb, coveringMap, coordinateEquiv] using euclideanLift_iteratedFieldDerivative w _ (A.pointField_smooth t) 0 (coordinateEquiv.symm x)⟩

@[simp] theorem toSmoothTimeField_apply x :
    toSmoothTimeField A t x = pointField A t (coveringMap x) := rfl

variable {A} in
open EulerCylinderCoverDescent EulerLpFiniteTensor in
theorem coverTensor_le_block {q n X t} (h : blockNorm (toJet $ A.realization (n+q) t) q n ≤ X) :
    MemLp (tensor (A.pointField t) n) 2 liftMeasure ∧ (eLpNorm (tensor (A.pointField t) n) 2 liftMeasure).toReal ≤
      norm coordinateEquiv.symm.toContinuousLinearMap^n * X :=
  have hw w := word_ae (A.realization (n+q) t) le_self_add w _ (A.value_eq _ t ▸ A.pointField_ae t) $ A.pointField_smooth t
  (finite_norm_domination _ univ _ (jetSeries_aestronglyMeasurable (A.toSmoothTimeField.smooth t) n) (fun w _ ↦ (Lp.memLp _).ae_eq $ hw w) (norm coordinateEquiv.symm.toContinuousLinearMap^n) (by positivity) fun q ↦ le_of_le_of_eq (coverField_tensor_norm_le n (A.pointField_smooth t) _) $ by rw [coveringMap_sectionPoint]).imp_right (·.trans $ by
  grw [← h, blockNorm, sum_range_succ', levelNorm_eq_words, ← le_add_of_nonneg_left $ sum_nonneg fun _ _ ↦ levelNorm_nonneg _]
  gcongr
  rw [toJet_word _ le_self_add, Lp.norm_def, eLpNorm_congr_ae $ hw _])

end EulerAllOrderCorrectionData.FieldTower
namespace EulerPacketCylinderField.Field
variable {raw raw' raw_t} (G : Field T raw) {H : Field T raw'} {q d e R A B A0 A1}

def toFieldTower : FieldTower T where
  field := path G
  realization q := sobolevPath q _ G.orbit
  value_eq := (sobolevPath_value · _ _)

@[simp] theorem toFieldTower_value q t :
    value (G.toFieldTower.realization q t) = G t := G.toFieldTower.value_eq q t





def toSmoothTimeField :=
  G.toFieldTower.toSmoothTimeField

theorem toSmoothTimeField_apply  t  x :
    toSmoothTimeField G t x = raw (t,x) := symm (raw_eq G ..)

theorem toFieldTower_hasDerivWithinAt (H : Field T raw_t) hT (hd : TimeDerivative hT G H) q t :
    HasDerivWithinAt (extendPath hT $ G.toFieldTower.realization q)
      (H.toFieldTower.realization q t) (EvolutionInterval T) t :=
  sobolevPath_hasDerivWithinAt G.orbit H.orbit hd ..

variable {G} in
theorem toFieldTower_blockNorm_le {n X s} (hn : n+q ≤ s) t (h : block standardDirection q (pathTranslate · G.path) n 0 ≤ X) :
    blockNorm (toJet $ G.toFieldTower.realization s t) q n ≤ X := by
  grw [← h, block_eq_sum_levels G.orbit]
  simp [blockNorm, levelNorm_eq_words, wordSum]
  gcongr
  rw [toJet_word]
  exact path_word_evaluation G.orbit _ t ▸ norm_coe_le_norm _ t
  grind

theorem toFieldTower_pointField_raw  t x (θ : ℝ) :
    G.toFieldTower.pointField t (x,θ) = raw (t,x,θ) :=
  symm (raw_eq G ..)

theorem raw_graph_eq_pointField (t : EvolutionInterval T)  k  m :
    (fun x ↦ raw (t,x,k*inner ℝ m x)) =
      physicalField k m (G.toFieldTower.pointField t) :=
  funext (raw_eq G t · _)

include G in
theorem raw_graph_contDiff (t : EvolutionInterval T)  k  m :
    ContDiff ℝ ∞ (fun x ↦ raw (t,x,k*inner ℝ m x)) :=
  G.raw_graph_eq_pointField .. ▸ physicalField_contDiff k m $ G.toFieldTower.pointField_smooth t





theorem wsum_le {N ρ} {b m : ℕ → ℝ} (hr' : 0 < ρ) (h : ∀ n < N, b n ≤ A*m n) :
    ∑ n ∈ range N, weight ρ n*b n ≤ A*∑ n ∈ range N, weight ρ n*m n := by
  simp_rw [mul_sum, mul_left_comm A, weight]
  gcongr
  simp_all

theorem geom_two {N ρ} {b : ℕ → ℝ} (hr' : 0 < ρ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hs : ρ*R ≤ 1/2) (h : ∀ n < N, b n ≤ B*majorant R 0 n) :
    ∑ n ∈ range N, weight ρ n*b n ≤ 2*B := by
  grw [wsum_le hr' h, ← sum_geometric_le_two _ _ hs N, mul_comm B]
  gcongr
  simp [weight, majorant, mul_pow, field]
  positivity






theorem weight_majorant_one ρ R n :
    weight ρ n*majorant R 1 n = R*((ρ*R)^n*↑(n+1)^2) := by
  simp [weight, majorant, Nat.factorial_succ]
  field_simp
  ring

theorem square_geometric_le_twelve  r (hr : 0 ≤ r) (hrhalf : r ≤ 1/2)  N :
    (∑ n ∈ range N, r^n*((n+1 : ℕ) : ℝ)^2) ≤ 12 :=
  by
  grw [hrhalf, one_div, sum_range_induction _ fun N ↦ 12 - (2*N^2+8*N+12 : ℝ)*2⁻¹^N, sub_le_self_iff]
  positivity
  norm_num
  intros
  push_cast
  ring

variable {G}
def WordBound (G : Field T raw) q R A d :=
  ∀ n, block standardDirection q (pathTranslate · G.path) n 0 ≤
    A*majorant R d n

section
variable (h : WordBound G q R A d)
include h
theorem WordBound.transfer (H : Field T raw) : WordBound H q R A d :=
  (G.path_eq_of_same_raw H ▸ h ·)

theorem WordBound.mono_amplitude (hR : 0 ≤ R) (hAB : A ≤ B) :
    G.WordBound q R B d := fun n ↦ le_trans (h n) $ mul_le_mul_of_nonneg_right hAB $ majorant_nonneg R hR d n

theorem WordBound.mono_shift (hR : 1 ≤ R) (hA : 0 ≤ A) (hde : d ≤ e) :
    G.WordBound q R A e := fun n ↦ by grw [h n, majorant_mono_shift R hR d e n hde]

end
theorem wordBound_zero {T} q R d :
    (zero T).WordBound q R 0 d := fun n ↦ by
  simp [zero, ofLifted]

theorem wordBound_finsetSum {ι s} {f}
    {G : ∀ i, Field T $ f i} (A : ι → ℝ)
    (h : ∀ i ∈ s, (G i).WordBound q R (A i) d) :
    (finsetSum s f G).WordBound q R (∑ i ∈ s,A i) d := fun n ↦ by
  simp [finsetSum, ofLifted, ← sum_fn, sum_mul]
  grw [block_finset_sum_le fun i _ ↦ (G i).orbit]
  exact sum_le_sum (h · · n)

theorem finite_cost_absorbed C (hC : 0 ≤ C) (hCR : C ≤ R)
    (m n : ℕ) (hd : 0 < d) (hm : m ≤ d^2) :
    C*m*majorant R (d-1) n ≤ majorant R d n := by
  cases d
  omega
  simp [majorant_succ_identity]
  gcongr
  apply majorant_nonneg
  linarith
  linarith
  norm_cast
  grw [hm]
  gcongr
  omega

theorem WordBound.absorb_amplitude_to (hG : WordBound G q R A d) (hR : 1 ≤ R) (hA : 0 ≤ A) (hAR : A ≤ R) (hde : d+1 ≤ e) : G.WordBound q R 1 e :=
  WordBound.mono_shift (fun n ↦ le_trans (hG n) $ by simpa using finite_cost_absorbed A hA hAR 1 n d.succ_pos NeZero.one_le) hR zero_le_one hde

section
variable (hG : WordBound G q R A d)
include hG
theorem WordBound.add (hH : WordBound H q R B d) :
    (G.add H).WordBound q R (A+B) d := fun n ↦ by
  simp [Field.add, ofLifted, add_mul]
  grw [← hG n, ← hH n]
  apply block_add_le G.orbit H.orbit

theorem WordBound.smul  c :
    (G.smul c).WordBound q R (abs c * A) d := fun n ↦ by
  simp [Field.smul, ofLifted, mul_assoc]
  grw [block_smul_le G.orbit, hG n]

theorem WordBound.derivative  i :
    (derivative G i).WordBound q R A $ d+1 :=
  derivativePath_majorant _ G.orbit i q R A d hG

theorem WordBound.map  L :
    (G.map L).WordBound q R (norm L*A) d := fun n ↦
  le_trans (pathMap_translation L G.path ▸ block_comp_le G.orbit $ EulerCompactPath.norm_compLeftContinuous_le.trans L.norm_compLpL_le) $ by grw [hG n, mul_assoc]

theorem WordBound.multiply {coef} (K : MatrixCoefficient T coef)
    Rc C (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hK : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath K.path) a‖ ≤
      C*majorant Rc 0 n) :
    (K.multiply G).WordBound q R (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*A) d :=
  by
  apply product_orbit_block_bound K.orbit (by simp [EulerMetricHeatEnergy.standardDirection_norm]) G.orbit
  all_goals assumption

variable (hq : 3 ≤ q) (t : EvolutionInterval T)
include hq
theorem WordBound.pointField_wordSum_le  n  x :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative w (G.toFieldTower.pointField t) x‖) ≤
      sobolevEmbeddingConstant 3*A*majorant R d n :=
  le_of_le_of_eq (G.toFieldTower.pointField_wordSum_le_block hq le_rfl $ toFieldTower_blockNorm_le le_rfl t $ hG n) $ by ring

theorem WordBound.raw_fderiv_le z :
    ‖fderiv ℝ (fun y ↦ raw (t,y)) z‖ ≤
      norm coordinateEquiv.symm.toContinuousLinearMap *
        (sobolevEmbeddingConstant 3*A*majorant R d 1) := by
  simpa [coveringMap, toFieldTower_pointField_raw] using le_trans (coverField_tensor_norm_le 1 (G.toFieldTower.pointField_smooth t) z) $ by grw [hG.pointField_wordSum_le hq t 1, pow_one]

end
section
variable (hG : WordBound G 6 R A d) (hH : WordBound H 6 R B e)
include hG hH
theorem WordBound.scalarProduct
     L hL (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (G.scalarProduct H L hL).WordBound 6 R (3*productBlockConstant*A*B) (d+e) := fun n ↦ by
  have key {p : VectorCylinderTimePath T} hp k : block standardDirection 6 (pathTranslate · p) k 0 = ∑ w : SobolevWord 6, ∑ v : Fin k → _, ‖(wordOperator w).compLeftContinuous ℝ _ (wordDerivative standardDirection (sobolevOrbit 6 p hp) v 0)‖ := by
    simp_rw [← wordDerivative_comp_clm _ $ sobolevOrbit_contDiff 6 p hp, show ∀ w : SobolevWord 6, (wordOperator w).compLeftContinuous ℝ _ ∘ sobolevOrbit 6 p hp = _ from fun w ↦ funext fun a ↦ ext fun t ↦ sobolevOrbit_coordinate .., ← wordSum.eq_1, Fintype.sum_sigma, sum_wordSum_wordDerivative _ _ hp, block_eq_sum_levels hp, add_comm, sum_range]
  have swb {r A d} {F : Field T r} (h : WordBound F 6 R A d) k : |wordSum standardDirection (sobolevOrbit 6 _ F.orbit) k 0| ≤ A*majorant R d k := by
    grw [abs_of_nonneg $ wordSum_nonneg .., ← h k, key F.orbit, sum_comm, wordSum]
    gcongr
    exact (norm_le _ $ by positivity).2 fun t ↦ le_trans (norm_le_sumNorm _) $ sum_le_sum fun w _ ↦ (norm_coe_le_norm _ t).trans' le_rfl
  refine le_of_le_of_eq (le_of_eq_of_le (key (scalarProductPath_orbit ..) n) $ sum_le_sum fun w _ ↦ le_trans (sum_le_sum fun v _ ↦ (norm_le _ $ norm_nonneg _).2 fun t ↦ (word_norm_le _ w).trans $ norm_coe_le_norm _ t) $ Eq.trans_le ?_ $ le_trans (wordSum_bilinear_le standardDirection (pathBilinear $ productHqBilinear le_rfl L hL) _ _ (sobolevOrbit_contDiff 6 _ G.orbit) (sobolevOrbit_contDiff 6 _ H.orbit) n 0) $ mul_le_mul ?_ (le_of_abs_le $ sequence_product_majorant R A B hR hA hB d e _ (swb hG) (swb hH) n) ?_ $ sobolevProductConstant_nonneg 6) ?_
  unfold wordSum
  congr! 4
  ext t : 1
  apply value_injective
  simp [scalarProductPath_orbit_formula]
  rfl
  unfold pathBilinear productHqBilinear
  grw [opNorm_comp_le, coefficientMap_norm, one_mul, EulerContinuousPathComposition.postcomposition_norm]
  apply LinearMap.mkContinuous₂_norm_le _ $ sobolevProductConstant_nonneg 6
  unfold leibnizConvolution wordSum
  positivity
  simp [productBlockConstant]
  ring

theorem WordBound.spatialTransport
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (spatialTransport G H).WordBound 6 R (9*productBlockConstant*A*B) (d+e+1) := fun n ↦
  le_of_le_of_eq (wordBound_finsetSum _ (fun i _ ↦ hG.scalarProduct (hH.derivative _) _ _ hR hA hB) n) $ by
    simp
    ring_nf

end

variable (hG : WordBound G q R A 0)
include hG

section
variable (hR : 0 ≤ R) (hA : 0 ≤ A) (s N) (hN : N+q ≤ s) {ρ} (hr' : 0 < ρ) (hsmall : ρ*R ≤ 1/2)
include hR hA hN hr' hsmall
theorem WordBound.toFieldTower_weightedNorm_le_two t :
    weightedNorm q N ρ (G.toFieldTower.realization s t) ≤ 2*A :=
  geom_two hr' hR hA hsmall fun n hn ↦ toFieldTower_blockNorm_le (by omega) t $ hG n

theorem WordBound.toFieldTower_weightedDerivativeNorm_le_twelve t :
    (∑ i, weightedNorm q N ρ
      (derivativeOperator s i $ G.toFieldTower.realization (s+1) t)) ≤ 12*A*R := by
  simp (disch := grind) [weightedNorm, sum_comm, ← mul_sum, derivative_block_sum]
  grw [wsum_le (m := majorant R 1) hr' fun n hn ↦ toFieldTower_blockNorm_le ?_ t $ hG _]
  simp_rw [weight_majorant_one, ← mul_sum]
  grw [square_geometric_le_twelve]
  all_goals nlinarith

end

end EulerPacketCylinderField.Field

-- Merged_PacketGradeAbsorption
/-! One spare factorial shift pays all finite grade sums without changing the external radius. -/

-- Even a padded quadratic family of grade terms is paid by the source's spare shift.

-- Merged_PacketLinearCostAbsorption
/-! A single spare shift absorbs every fixed linear-operator amplitude at the same radius. -/

-- Merged_PacketCylinderWeightedAdvection

open EulerContinuousTimeWeight
namespace EulerPacketCylinderField

/-! Actual path and time-derivative witnesses for finite coefficient assembly. -/

namespace Field

variable (M f)
def truncateFamily (G : ∀ i, i ≤ M → Field T (f i)) n : Field T $ truncate M f n := by
  by_cases hn : n ≤ M
  exact (G n hn).congr $ by simp_all
  exact (zero T).congr $ by simp_all

def assembleFamily c (G : ∀ i, i ≤ M → Field T (f i)) (H : ∀ i, i ≤ M → Field T (c i)) :
    ∀ n, Field T (assemble M f c n)
  | 0 => (truncateFamily M f G 0).congr $ by
    intros
    apply add_zero
  | n+1 => (truncateFamily M f G $ n+1).add $ truncateFamily M c H n

def evaluateFamily M κ (f : ℕ → VectorField) (G : ∀ i, Field T $ f i) :
    Field T $ fieldSum M κ f :=
  (finsetSum (range $ M+1) (fun i ↦ κ^i • f i) fun i ↦ (G i).smul $ κ^i).congr
    $ by simp [fieldSum,evaluate]

end Field

theorem normalComponentMap_norm : norm normalComponentMap ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun m ↦ opNorm_le_bound _ (by positivity) fun v ↦ by simpa [scalarEmbed, norm_smul, unitVector_norm] using abs_real_inner_le_norm m v

theorem MatrixCoefficient.adjoint_bound {raw} (K : MatrixCoefficient T raw) {Rc C}
    (hK : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath K.path) a‖ ≤ C*majorant Rc 0 n)
     n  a :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath K.adjoint.path) a‖ ≤ C*majorant Rc 0 n :=
  le_trans (mapCoefficientPath_bound (LinearMap.mkContinuous_norm_le _ zero_le_one _) K.orbit n a) $ hK n a
structure AngleIndependentJet (J : ℝ → VectorJet) : Prop where
  value : ∀ θ, (J θ).1 = (J 0).1
  spatial : ∀ θ v, (J θ).2 (spatialInjection v) = (J 0).2 (spatialInjection v)
  angular : ∀ θ, (J θ).2 angleDirection = 0
section
variable {raw raw'} (G : Field T raw) (H : Field T raw') (hT : 0 ≤ T) (g b : IccPath T ℝ) (hg : ∀ t, 0 < g t) (hb : ∀ t, 0 < b t)

namespace Field
include G in
theorem slicedJet_angleIndependent  s
    (h : ∀ (t : EvolutionInterval T) x θ, raw (t,x,θ) = raw (t,x,0))
    (t : EvolutionInterval T)  x :
    AngleIndependentJet fun θ ↦ slicedJet s raw (t,x,θ) :=
  have hD θ : fderiv ℝ (raw ⟨t,·⟩) (x,θ) = _ := (((raw_smooth G t).comp $ contDiff_prodMk_left 0).differentiable nofun x).hasFDerivAt.comp _ hasFDerivAt_fst |>.congr_of_eventuallyEq (.of_forall fun _ ↦ by apply h) |>.fderiv
  ⟨h t x, by simp [slicedJet_space, hD], by simp [slicedJet_angle, hD]⟩

def normalized :
    Field T fun z ↦ (g $ projIcc 0 T hT z.1)⁻¹ • raw z :=
  let r := reciprocal g hg
  ofLifted (weight r _) (normalize_orbit_contDiff hg G.orbit)
    (fun t ↦ r t • pointField G.orbit t)
    (continuous_const.smul $ pfCont ·)
    ((coeFn_smul _ _).trans $ pointField_ae _ · |>.const_smul _)
    $ by
      simp [raw_eq G]
      intros
      rfl

@[simp] theorem normalized_path :
    (normalized G hT g hg).path = normalize g hg G.path := rfl

variable {G q d R A}
theorem WordBound.of_path_eq (hG : WordBound G q R A d)
    {H : Field T raw'} (he : H.path = G.path) : H.WordBound q R A d := (he ▸ hG ·)

theorem WordBound.clm (hG : WordBound G q R A d) (L : CLM _ _) {C} (hL : norm L ≤ C) (he : ∀ a, pathTranslate a H.path = L (pathTranslate a G.path)) : H.WordBound q R (C*A) d := fun n ↦ by
  grw [funext he, mul_assoc, ← hG n]
  exact block_comp_le G.orbit hL
  linarith [norm_nonneg L]

variable {H} in
theorem WordBound.of_raw_eq (hG : WordBound G q R A d)
    (he : ∀ (t : EvolutionInterval T) x θ, raw' (t,x,θ) = raw (t,x,θ)) :
    H.WordBound q R A d :=
  (path_eq_of_same_raw (congr G he) H ▸ hG ·)






theorem wordBound_of_zero {G : Field T raw} (hz : ∀ (t : EvolutionInterval T) x θ, raw (t,x,θ) = 0) q R d : WordBound G q R 0 d :=
  (wordBound_zero q R d).of_raw_eq hz
theorem wordBound_evaluate_low_high {N} (hN : 1 ≤ N) (κ) {B C1 C2}
    (hk : 0 ≤ κ) (hB : 0 ≤ B) (hsmall : κ*B ≤ 1/2)
    {f} (G : ∀ i, Field T $ f i)  q  {R} (hR : 0 ≤ R)
    (hzero : ∀ (t : EvolutionInterval T) x θ, f 0 (t,x,θ)=0)
    (hone : (G 1).WordBound q R C1 0) (htwo : (G 2).WordBound q R C2 0)
    (htail : ∀ n, 3 ≤ n → n ≤ N+1 → (G n).WordBound q R (B^(n+1)) 0) :
    (evaluateFamily (N+1) κ f G).WordBound q R (κ*C1+κ^2*C2+2*B*(κ*B)^3) 0 :=
  (wordBound_finsetSum (fun n ↦ |κ^n| * [0,C1,C2].getD n (B^(n+1))) fun i hi ↦ .smul (by
    rcases i with _ | _ | _ | i
    apply wordBound_of_zero hzero
    exact hone
    exact htwo
    apply htail
    all_goals grind) _).mono_amplitude hR $ by
    cases N
    omega
    simp [sum_range_succ', abs_of_nonneg hk, pow_succ, ← mul_assoc, ← sum_mul, mul_right_comm _ κ, ← mul_pow]
    grw [sum_geometric_le_two _ _ hsmall]
    linarith
    positivity
variable {g hg} (hG : (normalized G hT g hg).WordBound q R A d)
include hG
theorem WordBound.normalized_neg :
    (G.neg.normalized hT g hg).WordBound q R A d := by
  simpa using (hG.smul $ -1).of_raw_eq $ by simp

theorem WordBound.normalized_angleMean :
    (G.angleMean.normalized hT g hg).WordBound q R A d :=
  one_mul A ▸ hG.clm _ _ (le_trans EulerCompactPath.norm_compLeftContinuous_le $ angleOperator_norm zero_le_one) fun _ ↦ (congrArg _ $ ContinuousMap.ext fun _ ↦ symm (map_smul EulerCylinderAngleAverage.average _ _)).trans (pathAverage_translation ..).symm

variable {hT} in
theorem WordBound.changeProfile {C} (hC : 0 ≤ C) (hgb : ∀ t, g t ≤ C*b t) :
    (G.normalized hT b hb).WordBound q R (C*A) d :=
  hG.clm _ (weight $ reciprocal b hb * g) (le_trans (EulerContinuousTimeIntegral.multiplier_norm _) $ (norm_le _ hC).2 fun t ↦ by
    dsimp
    grw [norm_smul, norm_id_le]
    simpa [reciprocal, abs_of_pos, hb, hg, inv_mul_le_iff₀'] using hgb t) fun a ↦ by
    ext
    simp [smul_smul, reciprocal, hg, ne_of_gt]

theorem WordBound.enlargeProfile (hgb : ∀ t, g t ≤ b t) :
    (normalized G hT b hb).WordBound q R A d := by
  simpa using hG.changeProfile b hb zero_le_one $ by simpa using hgb

end Field
end
def Field.transverseForcingOfRaw (D : Data U) {raw} (G : Field D.T raw) (hs : ∀ (t : EvolutionInterval D.T) x, x ∉ support D → ∀ θ, raw (t,x,θ) = 0) (hm : ∀ (t : EvolutionInterval D.T) x, (∫ θ in 0..period, raw (t,x,θ)) = 0) :
    Forcing D raw :=
  ⟨⟨fun t ↦ ⟨G t, (mem_supportedSpace_ae ..).2 $ (pointField_ae _ t).mono fun ⟨x,q⟩ hz hzs ↦ hz.trans $ induction_on q fun θ ↦ raw_eq G .. ▸ hs t x hzs θ⟩, by fun_prop⟩, orbit G, raw_eq G, by simpa [pointField_mean_zero_iff G.orbit, raw_eq G] using hm⟩
inductive KnownPiece where
  | high
  | mean
  | corrector
  deriving DecidableEq

instance : Fintype KnownPiece where
  elems := {.high, .mean, .corrector}
  complete k := by
    cases k
    all_goals simp

namespace KnownPiece
def active (k : KnownPiece) (p i : ℕ) :=
  match k with
  | .high => 1 ≤ i ∧ i < p
  | .mean => 2 ≤ i ∧ i < p
  | .corrector => 2 ≤ i ∧ i ≤ p

instance (k : KnownPiece) p i : Decidable $ k.active p i := by
  cases k
  all_goals unfold active
  all_goals infer_instance

def raw (k : KnownPiece) (p : ℕ) (a : ℕ → Profile) (i : ℕ) : VectorField :=
  if k.active p i then
    match k with
    | .high => (a i).high
    | .mean => (a i).mean
    | .corrector => (a $ i-1).corrector
  else 0

variable (k : KnownPiece) (O : Operators) (p a z i)
def jet  :=
  slicedJet O.interval (k.raw p a i) z

end KnownPiece
open KnownPiece
variable {O : Operators} {p a} (F : PrefixFields T p a)
def PrefixFields.piece (k : KnownPiece) i :
    Field T $ k.raw p a i := by
  by_cases hi : k.active p i
  cases k
  exact (high F i hi.2).congr $ by simp_all [raw]
  exact (mean F i hi.2).congr $ by simp_all [raw]
  refine (corrector F (i-1) ?_).congr ?_
  cases hi
  omega
  simp_all [raw]
  exact (Field.zero T).congr $ by simp_all [raw]

def PrefixFields.pieceJet O (k : KnownPiece) i :
    SpatialJetField T (k.jet O p a · i) :=
  SpatialJetField.ofField _ $ piece F k i

section
variable (h : ∀ i < p, ∀ (t : EvolutionInterval T) x θ, (a i).mean (t,x,θ) = (a i).mean (t,x,0))
include h
theorem KnownPiece.mean_angle  i (t : EvolutionInterval T)  x  θ :
    mean.raw p a i (t,x,θ) = mean.raw p a i (t,x,0) := by
  unfold raw
  split_ifs with hi
  apply h _ hi.2
  rfl

include F in
theorem PrefixFields.meanPiece_angleIndependent  {i} (t : EvolutionInterval T)  x :
    AngleIndependentJet fun θ ↦ KnownPiece.mean.jet O p a (t,x,θ) i := by
  apply (piece F .mean i).slicedJet_angleIndependent
  apply mean_angle h
end
structure CoefficientBudget (C : CoefficientData period T O) where
  Rc : ℝ
  amplitude : ℝ
  Rc_nonneg : 0 ≤ Rc
  amplitude_nonneg : 0 ≤ amplitude
  inverse_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath C.inverse.path) a‖ ≤
    amplitude*majorant Rc 0 n
  strain_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath C.strain.path) a‖ ≤
    amplitude*majorant Rc 0 n
  normal_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath C.normal.path) a‖ ≤
    amplitude*majorant Rc 0 n

namespace CoefficientBudget
variable {C : CoefficientData period T O} (B : CoefficientBudget C)
def multiplierCost  := 3*sobolevCoefficientAmplitude (Fin 4) 6 B.Rc B.amplitude
def slowCost  := 9*productBlockConstant*multiplierCost B
def fastCost  := 3*productBlockConstant*multiplierCost B
def termCost  := 2*(1+multiplierCost B+slowCost B)

theorem multiplierCost_nonneg : 0 ≤ multiplierCost B :=
  mul_nonneg zero_le_three $ sobolevCoefficientAmplitude_nonneg 6 _ _ B.Rc_nonneg B.amplitude_nonneg

theorem fastCost_le_slowCost : fastCost B ≤ slowCost B :=
  mul_le_mul_of_nonneg_right (by linarith [productBlockConstant_nonneg]) B.multiplierCost_nonneg

theorem slowCost_nonneg : 0 ≤ slowCost B :=
  mul_nonneg (by positivity [productBlockConstant_nonneg]) B.multiplierCost_nonneg

theorem one_le_termCost : 1 ≤ termCost B := by
  unfold termCost
  linarith [multiplierCost_nonneg B, slowCost_nonneg B]

theorem termCost_nonneg : 0 ≤ termCost B := le_trans zero_le_one B.one_le_termCost

theorem twice_multiplierCost_le : 2*multiplierCost B ≤ termCost B := by
  unfold termCost
  linarith [slowCost_nonneg B]

variable {J K} (G : SpatialJetField T J) (H : SpatialJetField T K)
  (hT : 0 ≤ T) {g h b : IccPath T ℝ}
  (hg : ∀ t, 0 < g t) (hh : ∀ t, 0 < h t) (hb : ∀ t, 0 < b t)
  {R d e} (hG : (G.field.normalized hT g hg).WordBound 6 R 1 d) (hH : (H.field.normalized hT h hh).WordBound 6 R 1 e) (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) B.Rc ≤ R) (hp : ∀ t, g t*h t ≤ b t)
include hG hH hR hRc hp
theorem slow_bound :
    ((SpatialJetField.slowAdvection C.inverse G H).normalized hT b hb).WordBound 6 R
      B.slowCost $ d+e+1 :=
  by simpa [slowCost, multiplierCost] using (((hG.multiply _ _ _ B.Rc_nonneg B.amplitude_nonneg zero_le_one hRc B.inverse_bound).spatialTransport hH hR (mul_nonneg B.multiplierCost_nonneg zero_le_one) zero_le_one).of_raw_eq (H := .normalized _ hT (g*h) fun t ↦ mul_pos (hg t) $ hh t) fun t x θ ↦ by
    simp [slowAdvection, spatialInjection, H.spatial_eq, ← Pi.smul_def, fderiv_const_smul_field, ← Prod.smul_mk_zero, -Prod.smul_mk]
    module).enlargeProfile hT b hb hp

theorem fast_bound :
    ((SpatialJetField.fastAdvection C.normal G H).normalized hT b hb).WordBound 6 R
      B.fastCost $ d+e+1 :=
  by simpa [fastCost, multiplierCost, add_assoc] using (((hG.multiply C.normal.normalMatrix _ _ B.Rc_nonneg B.amplitude_nonneg zero_le_one hRc fun n a ↦ (mapCoefficientPath_bound normalComponentMap_norm C.normal.orbit n a).trans $ B.normal_bound n a).scalarProduct (hH.derivative 0) scalarProject scalarProject_norm.le hR (mul_nonneg B.multiplierCost_nonneg zero_le_one) zero_le_one).of_raw_eq (H := .normalized _ hT (g*h) fun t ↦ mul_pos (hg t) $ hh t) fun t x θ ↦ by
    simp [fastAdvection, angleDirection, H.spatial_eq, ← Pi.smul_def, fderiv_const_smul_field]
    module).enlargeProfile hT b hb hp
end CoefficientBudget

inductive KnownTerm where
  | previousLinear
  | previousPressure
  | slow (left right : KnownPiece)
  | fastMeanHigh
  | fastMeanCorrector
  | fastCorrectorHigh
  | fastCorrectorCorrector
  deriving Fintype

namespace KnownTerm
variable (k : KnownTerm)
def raw (O : Operators) (p : ℕ) (a : ℕ → Profile) (i j : ℕ) : VectorField := fun z ↦
  match k with
  | .previousLinear => if i=0 ∧ j=0 then
      linearPart (O.strain z) $ slicedJet O.interval (a $ p-1).corrector z else 0
  | .previousPressure => if i=0 ∧ j=0 then
      slowPressure (O.inverseFrame z) $ pressureJet (a $ p-1).highPressure z else 0
  | .slow l r => if i+j=p then
      slowAdvection (O.inverseFrame z) (l.jet O p a z i) $ r.jet O p a z j else 0
  | .fastMeanHigh => if i+j=p+1 then
      fastAdvection (O.normal z) (mean.jet O p a z i) $ high.jet O p a z j else 0
  | .fastMeanCorrector => if i+j=p+1 then
      fastAdvection (O.normal z) (mean.jet O p a z i) $ corrector.jet O p a z j else 0
  | .fastCorrectorHigh => if i+j=p+1 then
      fastAdvection (O.normal z) (corrector.jet O p a z i) $ high.jet O p a z j else 0
  | .fastCorrectorCorrector => if i+j=p+1 then
      fastAdvection (O.normal z) (corrector.jet O p a z i) $ corrector.jet O p a z j else 0

def zeroMean : Bool :=
  match k with
  | .fastMeanHigh | .fastMeanCorrector => true
  | _ => false

def meanOnly : Bool :=
  match k with
  | .slow .mean .mean => true
  | _ => false
end KnownTerm
abbrev KnownTermIndex := KnownTerm × ℕ × ℕ
variable (O p)
def knownTermIndices : Finset KnownTermIndex :=
  univ.product $ (range $ p+2).product $ range $ p+2

end EulerPacketCylinderField
-- Merged_PacketCylinderTimeUnique
/-! Genuine time-derivative witnesses are unique, including at both endpoints. -/

-- Merged_PacketFiniteSumBounds
/-! A finite packet sum keeps its first two grades separate from the geometric tail. -/

-- Merged_TransversePacketJoinedField
section

theorem EulerElapsedTimePathGluing.join_mem2 {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {S τ} {ht0 : 0 ≤ τ} {htS : τ ≤ S} {u v u' v'} (hm : u ⟨τ,ht0,le_rfl⟩ = v ⟨0,le_rfl,by linarith⟩) (hm' : u' ⟨τ,ht0,le_rfl⟩ = v' ⟨0,le_rfl,by linarith⟩) (J : _ → E → E → Prop) (hu : ∀ t, J (initialInclusion htS t) (u t) $ u' t) (hv : ∀ t, J (tailInclusion S ht0 t) (v t) $ v' t) t : J t (join ht0 htS u v t) $ join ht0 htS u' v' t := by
  rcases t with ⟨t, h0, h1⟩
  by_cases ht : t ≤ τ
  simpa [initialInclusion, join_left ⟨t, h0, ht⟩] using hu ⟨t, by grind⟩
  simpa (disch := grind) [tailInclusion, join, repairJoin, projIcc_of_right_le, projIcc_of_mem, hm, hm'] using hv ⟨t-τ, by grind⟩


namespace EulerTransversePacketProvider

theorem fastPressure_pressureJet {p : ScalarField} {m t x θ}
    (hp : ContDiff ℝ ∞ fun y ↦ p (t,y)) :
    fastPressure m (pressureJet p (t,x,θ)) = deriv (fun s ↦ p (t,x,s)) θ • m :=
  ((hp.hasStrictFDerivAt nofun).hasFDerivAt.comp_hasDerivAt θ (hasFDerivAt_prodMk_right x θ).hasDerivAt).deriv ▸ congrArg (· • m) (pressureJet_angle p _)

namespace Data
def correctorCoefficientRadius (R Ri : ℝ) := R+4*Ri+1

def correctorCoefficientAmplitude (C Ri : ℝ) :=
  1+C+3*C^2+3*Ri*C+27*(3*Ri*C)^2*(3*C^2)

variable (D : Data U)
section
variable {C} (hC : 0 ≤ C) (hdet : ∀ t x, (operatorMatrix $ F D t x).det = 1) (hF : ∀ t x, ‖F D t x‖ ≤ C)
include hC hF
theorem frameBound_le_of_frame : frameBound D ≤ 1+C := add_le_add le_rfl $ coefficientPath_norm_le hC hF

theorem normalLower_inv_le_of_frame : D.normalLower⁻¹ ≤ (1+C)^2 := by
  unfold normalLower
  simpa using pow_le_pow_left₀ D.frameBound_pos.le (frameBound_le_of_frame D hC hF) 2

omit hC
include hdet
theorem inverseBound_le_of_frame : inverseBound D ≤ 1+3*C^2 := add_le_add le_rfl $ coefficientInverse_norm_le hdet D.inverse_left hF

theorem frameLower_inv_le_of_frame : D.frameLower⁻¹ ≤ (1+3*C^2)^2 := by
  unfold frameLower
  simpa using pow_le_pow_left₀ D.inverseBound_pos.le (inverseBound_le_of_frame D hdet hF) 2

end
variable (hF : ∀ t x, F D t (-x) = F D t x) (t x)
include hF
theorem frame_even : frame D t (-x) = frame D t x := by
  ext
  simp [hF]

theorem inverse_even : FInv D t (-x) = FInv D t x := by
  ext v
  rw [← inverse_right D t x v, inverse_left D, ← hF, inverse_left D]
end Data
variable [CompleteSpace U]
namespace Forcing
variable {D : Data U} {raw} (G : Forcing D raw) (I : InitialData D)
  (hSym : ∀ x, -x ∈ support D ↔ x ∈ support D)
  (hF : ∀ t x, F D t (-x) = F D t x)
  (hM : ∀ t x, M D t (-x) = M D t x)
  (hraw : ∀ (t : EvolutionInterval D.T) x θ, raw (t,-x,-θ) = -raw (t,x,θ))
  (hinit : reflection (I.value : CylinderL2 U) = -I.value)
def forcingField : Field D.T raw where
  path := includePath G.path
  orbit := path_orbit G
  raw_eq := raw_eq G


include hSym hF hM hraw hinit in
theorem velocityPath_reflection_neg t :
    reflection (G.fullVelocityPath I t) = -G.fullVelocityPath I t := by
  erw [reflection_fullOperator, ← map_neg $ fullOperatorMap _]
  congr 1
  apply congrArg Subtype.val $ EulerCylinderForwardParity.solution_reflection_neg ..
  assumption
  swap
  intro
  ext1
  dsimp [supportedReflection]
  erw [reflection_fullOperator, G.forcingField.reflection_neg_of_raw_odd _ $ hraw _]
  apply map_neg
  any_goals simp [sourceGenerator_apply, sourceForcing_apply, *, frame_strain, frame_even]
  exact Subtype.ext hinit

theorem scalar_eq_pointField (t : EvolutionInterval D.T) x θ :
    G.scalar I (t,x,θ) =
      scalarPointField _ (G.pressurePath_orbit I) t (x,θ) := by
  rw [scalar, clamp_coe]


theorem jet_equation (t : EvolutionInterval D.T) x θ :
    linearPart (D.strain (t,x,θ)) (slicedJet (EvolutionInterval D.T) (G.vector I) (t,x,θ))+
      fastPressure (D.normalField (t,x,θ)) (pressureJet (G.scalar I) (t,x,θ)) = raw (t,x,θ) := by
  dsimp [linearPart]
  rw [Field.slicedJet_temporal _ D.T_pos _ $ G.vectorField_time I, fastPressure_pressureJet $ G.scalar_spatial_smooth ..]
  exact G.equation ..

variable {I}
  {g : IccPath D.T ℝ} {hg : ∀ t, 0 < g t}
  {ι} [Fintype ι] {directions : ι → LiftTangent} (hdir : ∀ i, ‖directions i‖ ≤ 1) {q}
  {Ω} (hO : MeasurableSet Ω) (hOo : IsOpen Ω) (hsub : D.support ⊆ Ω)
  (hOball : ∀ x ∈ Ω, norm x ≤ 1/2)
  (hg0 : g ⟨0,le_rfl,D.T_nn⟩ = 1)
  {C A Cf Rc C₀ C₁ Ri R}
  (hC : 0 ≤ C) (hA : 0 ≤ A) (hCf : 0 ≤ Cf) (hRc : 0 ≤ Rc) (hC0' : 0 ≤ C₀) (hC1' : 0 ≤ C₁)
  (hRi : 2*gramCost D.frameLower C₀ 1*(Rc+1) ≤ Ri)
  (hbF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F t) x‖ ≤ C₀*majorant Rc 0 n)
  (hbF1 : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁ t) x‖ ≤ C₁*majorant Rc 0 n)
  (hRforcing : sobolevCoefficientRadius ι (4*Ri) ≤ R)
  (hR : 2*forwardSobolevCost ι q D.T C A (forcingCost ι q Ri C₀*Cf) (18*Ri*C₀*C₁) (4*Ri)*
    (sobolevCoefficientRadius ι (4*Ri)+1) ≤ R)
  (hH3 : ∀ t s, s ≤ t → ∀ x, norm x ≤ 1/2 →
    ‖((fundamentalPath D.T_nn $
        sourceGenerator D.frameDerivative D.frameLower_pos D.frame_lower).forward t x).comp $
      (fundamentalPath D.T_nn $
        sourceGenerator D.frameDerivative D.frameLower_pos D.frame_lower).backward s x‖ ≤ C*g t/g s)
  {d}
  (hforce : ∀ n, block directions q (pathTranslate ·
    (normalize g hg $ includePath G.path)) n 0 ≤ Cf*majorant R d n)
  (hinitial : ∀ n, block directions q
    (translate · (I.value : CylinderL2 U)) n 0 ≤ A*majorant R d n)

include hdir hO hOo hsub hOball hg0 hC hA hCf hRc hC0' hC1' hRi hbF hbF1 hRforcing hR hH3 hforce hinitial

open EulerLpCylinderRegularForward in
theorem normalized_forward_bounds n :
    (sobolevCoefficientRadius ι Rc ≤ R →
      block directions q (pathTranslate ·
        (normalize g hg $ includePath $ G.velocityPath I)) n 0 ≤
          3*sobolevCoefficientAmplitude ι q Rc C₀*majorant R (d+1) n) ∧
    (1 ≤ R →
      block directions q (pathTranslate ·
        (normalize g hg $ includePath $ G.derivativePath I)) n 0 ≤
          physicalCost ι q Ri C₀ C₁ Cf 1*majorant R (d+1) n) := by
  rw [velocityPath, derivativePath, ← weight_normalize g hg G.path, velocity, velocityDerivative, ← weight_normalize g hg $ coordinates .., coordinates]
  simp [physicalRhs, coordinateRhs, projectedForcing, supportedMultiplier_weight, ← map_add, include_weight, normalize_weight, EulerSourceCylinderForcing.physicalVelocity]
  have hc := D.frameLower_pos
  have hl := D.frame_lower
  let B := sourceGenerator D.frameDerivative hc hl
  have hB : CoefficientOrbitSmooth B := sourceGenerator_translation_contDiff ..
  have hq := D.frame.translation_contDiff
  have hq1 := D.frameDerivative.translation_contDiff
  have hf : CylinderOrbitSmooth (includePath $ normalize g hg G.path) := normalize_orbit_contDiff hg G.path_orbit
  have hu := coordinates_contDiff' D.support_compact D.T_nn D.frameDerivative hc hl g hg hf I.orbit
  obtain ⟨hRi0,hbase⟩ := inverseRadius_bounds hc hRc hRi
  have h4 := hRc.trans hbase
  have hcf := sourceForcing_translation_contDiff hc hl
  have hpf := supported_product_orbit_contDiff hcf hf
  have hb := (D.frame_spatial_bound _ $ hbF ·)
  have hsb := sourceForcing_translation_bound hc hl hRc hC0' hRi hb
  have h0 := tb hRc hC0' hb
  have h1 := tb h4 hC1' fun k ↦ D.frameDerivative_spatial_bound _ (hbF1 k · · |>.trans $ by unfold majorant; gcongr)
  have hgen : HasDerivativeMajorant _ (4*Ri) (18*Ri*C₀*C₁) 0 :=
    (linear_bound_of_le (L := (-2 : ℝ) • ContinuousLinearMap.id ℝ _) (M := 2) (by simpa [norm_smul] using norm_id_le) (by fun_prop) (pathComposition_bound hcf hq1 h4 (by positivity) hC1' hsb h1) · · |>.trans_eq $ by ring)
  have hF {d} := product_orbit_block_bound (q := q) hcf hdir hf (R := R) (D := Cf) h4 (by positivity) hCf hRforcing hsb (d := d)
  have hub j :=
    le_of_eq_of_le (block_eq_of_eventuallyEq directions q (solutionFamily_translation_eventually _ _ Ω hO B _ _ D.support_compact hOo hsub ..) j).symm $ (block_comp_le (solutionFamily_contDiff _ _ Ω hO _ hB g hg _ _ hpf I.orbit) (includePath_norm ..)).trans $
      mul_le_mul_of_nonneg_left (weightedSolution_block_gevrey_at directions hdir q _ _ _ g hg _
      (mixedCoefficient_contDiff Ω hO _ _ hB) (hpf.continuousLinearMap_comp _) (I.orbit.continuousLinearMap_comp _)
      hg0 hC hA (by unfold forcingCost sobolevCoefficientAmplitude sobolevCoefficientRadius; positivity) (by positivity) h4 hR
      (fun j _ ↦ clm_fst_jet_bound hB (liftedOperatorPathMap ..) (LinearMap.mkContinuous_norm_le _ zero_le_one _) $ hgen j)
      (fun t s hst ↦ by
        erw [Evolution.propagator, ← supported_mul, show translateCoefficientPath B 0 = B by simp [translateCoefficientPath]; rfl]
        exact supported_norm_le _ _ _ _ (by bound [hg t, hg s]) fun x hx ↦ hH3 t s hst _ $ hOball _ hx) d
      (fun j ↦ (block_comp_le hpf (projectPath_norm ..)).trans $ (one_mul _).trans_le $ hF hforce j)
      (fun j ↦ (block_comp_le I.orbit (projection_norm ..)).trans $ by simpa using hinitial j) j) zero_le_one
  exact ⟨fun h ↦ (product_orbit_block_bound hq hdir hu hRc hC0' zero_le_one h h0 hub n).trans_eq $ by simp, fun h ↦
    have hcoord := coordinateRhs_contDiff hc hl D.frameDerivative hf hu
    (block_add_le
      (supported_product_orbit_contDiff hq1 hu) (supported_product_orbit_contDiff hq hcoord) n 0).trans $
      (add_le_add (product_orbit_block_bound hq1 hdir hu h4 hC1' zero_le_one hRforcing h1 hub n) $
      product_orbit_block_bound hq hdir hcoord h4 hC0'
        (by unfold sobolevCoefficientAmplitude sobolevCoefficientRadius; positivity) hRforcing
        (h0 · · |>.trans $ by unfold majorant; gcongr) (fun j ↦
          (block_add_le (supported_product_orbit_contDiff hB hu) hpf j 0).trans $
          (add_le_add (product_orbit_block_bound hB hdir hu h4 (by positivity) zero_le_one hRforcing hgen hub j) $
          hF (hforce · |>.trans $ mul_le_mul_of_nonneg_left (majorant_mono_shift R h d _ _ d.le_succ) hCf) j).trans_eq (add_mul ..).symm) n).trans_eq (add_mul ..).symm⟩

theorem source_velocity_normalized_bound
    (hRframe : sobolevCoefficientRadius ι Rc ≤ R) n :
    block directions q (pathTranslate ·
      (normalize g hg $ includePath $ velocityPath G I)) n 0 ≤
        3*sobolevCoefficientAmplitude ι q Rc C₀*majorant R (d+1) n := by
  apply (normalized_forward_bounds (hR := hR) ..).1
  assumption'

theorem source_derivative_normalized_bound (hRone : 1 ≤ R) n :
    block directions q (pathTranslate ·
      (normalize g hg $ includePath $ derivativePath G I)) n 0 ≤
        physicalCost ι q Ri C₀ C₁ Cf 1*majorant R (d+1) n := by
  apply (normalized_forward_bounds (hRc := hRc) (hR := hR) ..).2
  assumption'
end Forcing

end EulerTransversePacketProvider
namespace EulerTransversePacketJoin
structure NormalBudget (D : Data U) (q : ℕ) (R : ℝ) where
  (Rc C Ri : ℝ)
  Rc_nonneg : 0 ≤ Rc
  C_nonneg : 0 ≤ C
  inverse_radius : 2*gramCost D.normalLower C 1*(Rc+1) ≤ Ri
  inverse_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (FInv D t) x‖ ≤ C*majorant Rc 0 n
  strain_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (M D t) x‖ ≤ C*majorant Rc 0 n
  radius : sobolevCoefficientRadius (Fin 4) (correctorCoefficientRadius Rc Ri) ≤ R

namespace NormalBudget

variable {D : Data U} {q R} (N : NormalBudget D q R)

theorem Ri_nonneg : 0 ≤ Ri N :=
  (inverseRadius_bounds D.normalLower_pos N.Rc_nonneg N.inverse_radius).1

def coefficientRadius := correctorCoefficientRadius N.Rc N.Ri
def coefficientAmplitude := correctorCoefficientAmplitude N.C N.Ri
def blockAmplitude := sobolevCoefficientAmplitude (Fin 4) q N.coefficientRadius N.coefficientAmplitude

theorem normal_bound n t x :
    ‖iteratedFDeriv ℝ n (normal D t) x‖ ≤ C N*majorant N.Rc 0 n := by
  apply normalCoefficient_derivative_bound
  exact m₀_unit D
  apply inverse_bound N

open EulerPacketCrossProduct in
theorem coefficient_bounds :
    0 ≤ N.coefficientRadius ∧ 0 ≤ N.coefficientAmplitude ∧
    ∀ n a,
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤
        N.coefficientAmplitude*majorant N.coefficientRadius 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤
        N.coefficientAmplitude*majorant N.coefficientRadius 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialCoefficientPath) a‖ ≤
        N.coefficientAmplitude*majorant N.coefficientRadius 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialDerivative) a‖ ≤
        N.coefficientAmplitude*majorant N.coefficientRadius 0 n := by
  unfold coefficientRadius coefficientAmplitude correctorCoefficientRadius correctorCoefficientAmplitude
  have hR := N.Rc_nonneg
  let I := EvolutionInterval D.T
  have hP := opNorm_le_bound normalPotentialMap zero_le_one fun x ↦ by simpa using le_trans (crossLeft_norm_le _) $ le_opNorm x.adjoint 1
  have hC := N.C_nonneg
  obtain ⟨h0, h4⟩ := inverseRadius_bounds D.normalLower_pos hR N.inverse_radius
  have := D.normalDerivative_orbit
  have hN := normalFunctional_translation_contDiff _ _ D.normalLower_pos D.normal_lower
  have hI := tb hR hC N.inverse_bound
  have hD := neg_bound $ pathComposition_bound D.FInv.translation_contDiff D.M.translation_contDiff hR hC hC hI $ tb hR hC N.strain_bound
  have hbN := sourceForcing_translation_bound D.normalLower_pos (normalColumn_lower _ _ D.normal_lower) hR hC N.inverse_radius (SmoothCoefficientPath.map_derivative_bound _ (LinearIsometry.norm_toContinuousLinearMap_le _) $ N.normal_bound ·)
  have' hbQ1 := contraction_bound (L := columnPath (K := I)) (le_trans (mapCoefficientPath_norm_le _) $ LinearIsometry.norm_toContinuousLinearMap_le _) this (R := 4*N.Ri) fun n a ↦ le_trans (le_trans (mapCoefficientPath_bound (normalMap_norm _ D.m₀_unit) D.inverseDerivative_orbit n a) $ hD n a) $ by
    unfold majorant
    gcongr
  have' hbB := pathComposition_bound _ hN _ _ _ (pathComposition_bound hN _ _ _ _ hbN hbQ1) hbN
  refine' ⟨_, _, fun n a ↦ ⟨le_trans (hI n a) _, le_trans (hD n a) _, le_trans (le_trans (mapCoefficientPath_bound hP hN n a) $ hbN n a) _, le_trans ((contraction_bound (L := potentialPathMap (K := I)) (le_trans (mapCoefficientPath_norm_le _) hP) _ (sub_bound _ _ (pathComposition_bound _ _ _ _ _ (pathComposition_bound hN _ _ _ _ hbN $ contraction_bound (L := (pathAdjointMap : C(I, NormalField) →L[ℝ] _)) pathAdjointMap_norm hN hbN) $ contraction_bound (L := (pathAdjointMap : _ →L[ℝ] C(I, NormalField))) pathAdjointMap_norm _ hbQ1) $ add_bound _ _ hbB hbB) n a).trans_eq' $ by simp only [← two_smul ℝ]; rfl) _⟩⟩
  all_goals first | positivity | fun_prop | unfold majorant; gcongr ?_ * (?_ ^ _ * _) <;> nlinarith

theorem blockAmplitude_nonneg : 0 ≤ blockAmplitude N :=
  N.coefficient_bounds.elim (sobolevCoefficientAmplitude_nonneg _ _ _ · ·.1)

end NormalBudget

end EulerTransversePacketJoin
variable [CompleteSpace U]
namespace EulerTransversePacketForward

structure Budget (D : Data U) (ι : Type*) [Fintype ι] (q : ℕ) where
  g : IccPath D.T ℝ
  positive : ∀ t, 0 < g t
  initial_one : g ⟨0,le_rfl,D.T_nn⟩ = 1
  neighborhood : Set Space
  neighborhood_measurable : MeasurableSet neighborhood
  neighborhood_open : IsOpen neighborhood
  support_subset : support D ⊆ neighborhood
  neighborhood_halfball : ∀ x ∈ neighborhood, norm x ≤ 1/2
  (Rc C₀ C₁ C Ri R : ℝ)
  Rc_nonneg : 0 ≤ Rc
  C₀_nonneg : 0 ≤ C₀
  C₁_nonneg : 0 ≤ C₁
  C_nonneg : 0 ≤ C
  frame_bound : ∀ n t x, ‖iteratedFDeriv ℝ n (F D t) x‖ ≤
    C₀*majorant Rc 0 n
  frameDerivative_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (F₁ D t) x‖ ≤ C₁*majorant Rc 0 n
  forward_inverse : 2*gramCost D.frameLower C₀ 1*(Rc+1) ≤ Ri
  radius_one : 1 ≤ R
  frame_radius : sobolevCoefficientRadius ι Rc ≤ R
  forcing_radius : sobolevCoefficientRadius ι (4*Ri) ≤ R
  forward_radius :
    2*forwardSobolevCost ι q D.T C 1 (forcingCost ι q Ri C₀*1)
      (18*Ri*C₀*C₁) (4*Ri)*(sobolevCoefficientRadius ι (4*Ri)+1) ≤ R
  propagator : ∀ t s, s ≤ t → ∀ x, norm x ≤ 1/2 →
    ‖((fundamentalPath D.T_nn
        $ sourceGenerator D.frameDerivative D.frameLower_pos D.frame_lower).forward t x).comp
      $ (fundamentalPath D.T_nn
        $ sourceGenerator D.frameDerivative D.frameLower_pos D.frame_lower).backward s x‖ ≤
      C*g t/g s

namespace Budget

variable {D : Data U} {ι : Type*} [Fintype ι] {q} (L : Budget D ι q)

def velocityCost := 3*sobolevCoefficientAmplitude ι q L.Rc L.C₀
def derivativeCost := physicalCost ι q L.Ri L.C₀ L.C₁ 1 1
def commonCost := velocityCost L+derivativeCost L

def enlargeRadius R' (hR : R L ≤ R') : Budget D ι q :=
  { L with
    R := R'
    radius_one := le_trans L.radius_one hR
    frame_radius := le_trans L.frame_radius hR
    forcing_radius := le_trans L.forcing_radius hR
    forward_radius := le_trans L.forward_radius hR }

theorem cost_nonneg : 0 ≤ velocityCost L ∧ 0 ≤ derivativeCost L := by
  have := (inverseRadius_bounds D.frameLower_pos L.Rc_nonneg L.forward_inverse).1
  cases L
  unfold velocityCost derivativeCost physicalCost coordinateCost forcingCost sobolevCoefficientAmplitude sobolevCoefficientRadius
  constructor
  all_goals positivity
theorem commonCost_nonneg : 0 ≤ commonCost L := L.cost_nonneg.elim add_nonneg

end Budget
end EulerTransversePacketForward

namespace EulerTransversePacketJoin

variable
  (D : Data U) (τ) (hτ : 0 < τ) (htT : τ < D.T)
  (B : HistoryData $ initial D hτ htT.le)
variable (ι : Type*) [Fintype ι] (q)

structure Budget where
  g : IccPath (D.T-τ) ℝ
  positive : ∀ t, 0 < g t
  initial_one : g ⟨0,le_rfl,by linarith⟩ = 1
  neighborhood : Set Space
  neighborhood_measurable : MeasurableSet neighborhood
  neighborhood_open : IsOpen neighborhood
  support_subset : support D ⊆ neighborhood
  neighborhood_halfball : ∀ x ∈ neighborhood, norm x ≤ 1/2
  (Rc C₀ C₁ CH C Ri R : ℝ)
  Rc_nonneg : 0 ≤ Rc
  C₀_nonneg : 0 ≤ C₀
  C₁_nonneg : 0 ≤ C₁
  CH_nonneg : 0 ≤ CH
  C_nonneg : 0 ≤ C
  history_length : τ ≤ 1
  frame_bound : ∀ n t x, ‖iteratedFDeriv ℝ n (F D t) x‖ ≤ C₀*majorant Rc 0 n
  frameDerivative_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (F₁ D t) x‖ ≤ C₁*majorant Rc 0 n
  hessian_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (B.H t) x‖ ≤ CH*majorant Rc 0 n
  history_weak :
    2*blockCost ι q τ Rc C₀ C₁ CH (D.initial hτ htT.le).frameLower 1*
      (sobolevCoefficientRadius ι Rc+1) ≤ R
  history_strong :
    2*gramBlockCost ι q (D.initial hτ htT.le).frameLower Rc C₀
      (accelerationBlockAmplitude ι q Rc C₀ C₁ 1 1)*(sobolevCoefficientRadius ι Rc+1) ≤ R
  history_uniform :
    2*gramBlockCost ι q (D.initial hτ htT.le).frameLower Rc C₀
      (accelerationBlockAmplitude ι q Rc C₀ C₁ 1 $ traceCost τ)*(sobolevCoefficientRadius ι Rc+1) ≤ R
  forward_inverse : 2*gramCost (D.tail hτ.le htT).frameLower C₀ 1*(Rc+1) ≤ Ri
  forcing_radius : sobolevCoefficientRadius ι (4*Ri) ≤ R
  forward_radius :
    2*forwardSobolevCost ι q (D.T-τ) C (traceCost τ)
      (forcingCost ι q Ri C₀*1) (18*Ri*C₀*C₁) (4*Ri)*(sobolevCoefficientRadius ι (4*Ri)+1) ≤ R
  propagator : ∀ t s, s ≤ t → ∀ x, norm x ≤ 1/2 →
    ‖((fundamentalPath (sub_pos.mpr htT).le
        $ sourceGenerator (D.tail hτ.le htT).frameDerivative
          (frameLower_pos _)
          (D.tail hτ.le htT).frame_lower).forward t x).comp
      $ (fundamentalPath (sub_pos.mpr htT).le
        $ sourceGenerator (D.tail hτ.le htT).frameDerivative
          (frameLower_pos _)
          (D.tail hτ.le htT).frame_lower).backward s x‖ ≤ C*g t/g s

namespace Budget

variable {D τ hτ htT B ι q} (L : Budget D τ hτ htT B ι q)

def fullProfile :=
  profile hτ.le htT.le L.g

theorem fullProfile_pos t : 0 < L.fullProfile t :=
  profile_pos _ _ _ L.initial_one L.positive t

theorem radius_bounds : 1 ≤ R L ∧ sobolevCoefficientRadius ι L.Rc ≤ L.R := by
  cases L
  apply weak_radius_bounds (hR := by assumption)
  all_goals positivity

def velocityCost :=
  3*sobolevCoefficientAmplitude ι q L.Rc L.C₀*traceCost τ+
    3*sobolevCoefficientAmplitude ι q L.Rc L.C₀

def derivativeCost :=
  3*sobolevCoefficientAmplitude ι q L.Rc L.C₁*traceCost τ+
    3*sobolevCoefficientAmplitude ι q L.Rc L.C₀+
      physicalCost ι q L.Ri L.C₀ L.C₁ 1 1

theorem cost_nonneg : 0 ≤ L.velocityCost ∧ 0 ≤ L.derivativeCost := by
  have := (inverseRadius_bounds (frameLower_pos _) L.Rc_nonneg L.forward_inverse).1
  cases L
  unfold velocityCost derivativeCost physicalCost coordinateCost forcingCost sobolevCoefficientAmplitude sobolevCoefficientRadius traceCost
  constructor
  all_goals positivity

def commonCost := L.velocityCost+L.derivativeCost

theorem commonCost_nonneg : 0 ≤ L.commonCost := L.cost_nonneg.elim add_nonneg

end Budget
variable {D raw} (G : Forcing D raw)
open HistoryData

theorem time_match {T X} [TopologicalSpace X] (h : τ < T) (f : IccPath T X) : f (initialInclusion h.le ⟨τ,by linarith,le_rfl⟩) = f (tailInclusion _ hτ.le ⟨0,le_rfl,by linarith⟩) := by
  simp [initialInclusion, tailInclusion]

/-- The a.e. momentum balance at time `s`, with the normal pressure residual of the forcing `G`. -/
abbrev Balanced (s : EvolutionInterval D.T) (v d : LiftL2)  :=
  ∀ᵐ x ∂liftMeasure, d x+M D s x.1 (v x)+residualValue (M D s) (normal D s) (forcingPath G s) v x • D.normal s x.1 = forcingPath G s x

/-- A history velocity on `[0,τ]` glued to the forward solve of the same forcing on `[τ,T]`;
the forced (`Join`) and initial-datum (`Primary`) packets are the two instances. -/
structure Wave where
  past : VectorCylinderTimePath τ
  pastD : VectorCylinderTimePath τ
  past_orbit : CylinderOrbitSmooth past
  pastD_orbit : CylinderOrbitSmooth pastD
  I : InitialData (tail D hτ.le htT)
  match_v : past ⟨τ,by linarith,le_rfl⟩ = (G.tail ..).fullVelocityPath I ⟨0,le_rfl,T_nn _⟩
  match_d : pastD ⟨τ,by linarith,le_rfl⟩ = (G.tail ..).fullDerivativePath I ⟨0,le_rfl,T_nn _⟩
  past_time t : HasDerivWithinAt (extendPath hτ.le past) (pastD t) (EvolutionInterval τ) t
  past_supported t : past t ∈ Supported Space D.support_measurable
  past_mean t : average (past t) = 0
  past_tangent t : ∀ᵐ x ∂liftMeasure, ⟪normal D (initialInclusion htT.le t) x.1,past t x⟫ = 0
  past_balance t : Balanced G (initialInclusion htT.le t) (past t) (pastD t)

namespace Wave
variable {τ hτ htT G} (W : Wave τ hτ htT G)

def velocityPath  :=
  join hτ.le htT.le W.past $ (G.tail ..).fullVelocityPath W.I

def derivativePath  :=
  join hτ.le htT.le W.pastD $ (G.tail ..).fullDerivativePath W.I

theorem velocityPath_orbit : CylinderOrbitSmooth W.velocityPath := by
  apply join_orbit_contDiff
  exact W.past_orbit
  apply Forcing.velocityPath_orbit

theorem derivativePath_orbit : CylinderOrbitSmooth W.derivativePath := by
  apply join_orbit_contDiff
  exact W.pastD_orbit
  apply Forcing.derivativePath_orbit

theorem velocityPath_supported t : W.velocityPath t ∈ Supported Space D.support_measurable := by
  apply join_mem2 W.match_v W.match_v (fun _ u _ ↦ u ∈ _) W.past_supported
  intro
  apply Subtype.prop

theorem velocityPath_mean_zero t : average (W.velocityPath t) = 0 := by
  apply join_mem2 W.match_v W.match_v (fun _ u _ ↦ average u = 0) W.past_mean
  intro
  apply Forcing.vam

def pressurePath  :=
  sourcePressure D.M _ _ D.normalLower_pos D.normal_lower (forcingPath G) W.velocityPath

theorem pressurePath_orbit : CylinderOrbitSmooth W.pressurePath := by
  apply sourcePressure_contDiff
  exact G.path_orbit
  exact W.velocityPath_orbit

def vector : VectorField := fun z ↦
  pointField W.velocityPath_orbit (D.clamp z.1) (z.2.1,z.2.2)

def vectorDerivative : VectorField := fun z ↦
  pointField W.derivativePath_orbit (D.clamp z.1) (z.2.1,z.2.2)

def scalar : ScalarField := fun z ↦
  pointPressure D.M D.normalLower_pos D.normal_lower
    G.path_orbit W.velocityPath_orbit (D.clamp z.1) (z.2.1,z.2.2)

def vectorField : Field D.T W.vector :=
  Field.clamped _ W.velocityPath_orbit

def vectorDerivativeField : Field D.T W.vectorDerivative :=
  Field.clamped _ W.derivativePath_orbit

open EulerTimeIntervalGlue in
theorem vectorField_time : TimeDerivative D.T_nn W.vectorField W.vectorDerivativeField := fun ⟨t, ht⟩ ↦ by
  have jext {u : VectorCylinderTimePath τ} {v} (hm : u ⟨τ,by linarith,le_rfl⟩ = v ⟨0,le_rfl,by linarith⟩) s (hs : s ∈ EvolutionInterval D.T) :
      extendPath D.T_nn (join hτ.le htT.le u v) s =
        glue τ (extendPath hτ.le u) (extendPath (by linarith) v $ · - τ) s := by
    unfold EulerElapsedTimePathGluing.join glue
    split_ifs
    all_goals simp_all [extendPath, repairJoin, projIcc, le_of_lt]
  have hr : ∀ s ∈ Icc τ D.T, s - τ ∈ EvolutionInterval (D.T-τ) := by grind
  refine (glue_hasDerivWithinAt _ τ hτ.le htT.le _ _ _ _ ?_ ?_ (W.past_time ⟨·,·⟩ |>.congr_deriv ?_) (fun s hs ↦ (Forcing.vectorField_time _ W.I ⟨_,hr _ hs⟩).scomp s ((hasDerivWithinAt_id ..).sub_const τ) hr |>.congr_deriv ?_) t ht).congr_of_mem (jext W.match_v) ht |>.congr_deriv $ (jext W.match_d t ht).symm.trans ?_
  all_goals simp_all [extendPath, projIcc_of_mem, W.match_v, W.match_d]
  all_goals rfl
theorem scalar_eq_pointField (t : EvolutionInterval D.T) x θ :
    W.scalar (t,x,θ) = scalarPointField _ W.pressurePath_orbit t (x,θ) := by
  rw [scalar, clamp_coe]
  rfl

def scalarGradientField : Field D.T $ pressureGradient W.scalar :=
  EulerPacketCylinderField.scalarGradientField _ _ _ W.scalar_eq_pointField

theorem scalar_smooth t : ContDiff ℝ ∞ fun y ↦ W.scalar (t,y) :=
  coverField_contDiff $ scalarPointField_smooth _ _ $ D.clamp t

theorem jet_equation (t : EvolutionInterval D.T) x θ :
    linearPart (strain D (t,x,θ)) (slicedJet (EvolutionInterval D.T) W.vector (t,x,θ))+
      fastPressure (D.normalField (t,x,θ)) (pressureJet W.scalar (t,x,θ)) = raw (t,x,θ) := by
  dsimp [linearPart]
  rw [Field.slicedJet_temporal _ D.T_pos _ W.vectorField_time, fastPressure_pressureJet $ W.scalar_smooth ..]
  simpa [G.raw_eq, vector, vectorDerivative, strain, normalField, scalar, slicedJet] using pointPressure_balance G.path_orbit W.velocityPath_orbit W.derivativePath_orbit D.normalLower_pos D.normal_lower G.mean_zero W.velocityPath_mean_zero (join_mem2 W.match_v W.match_d (Balanced G) W.past_balance
    ((G.tail ..).balance_ae W.I) t) x θ

theorem vector_mean_zero t x : (∫ θ in 0..period, W.vector (t,x,θ)) = 0 :=
  (pointField_mean_zero_iff ..).1 (velocityPath_mean_zero W $ clamp D t) x

theorem vector_tangent (t : EvolutionInterval D.T) x θ : ⟪normalField D (t,x,θ),W.vector (t,x,θ)⟫ = 0 :=
  pointField_tangent (join_mem2 W.match_v W.match_v (fun s v _ ↦ ∀ᵐ z, ⟪normal D s z.1, v z⟫ = 0) W.past_tangent (fun _ ↦ (fullOperatorMap_ae ..).mono fun _ hz ↦ hz ▸ frame_tangent ..) _) (x,θ)

theorem scalar_zero_outside (t : EvolutionInterval D.T) x (hx : x ∉ D.support) θ : W.scalar (t,x,θ) = 0 := by
  simp_all [scalar, pointPressure_integral, EulerCylinderAnglePrimitive.integralField, coveringMap, residualValue, EulerCylinderLocalSupport.pointField_zero_outside (hS := D.support_measurable) D.support_compact.isClosed, W.velocityPath_supported, includePath]

def paths  := (W.velocityPath, W.derivativePath)

/-- Reflection oddness of the history and of the forward initial datum. -/
abbrev Odd  := (∀ t, reflection (W.past t) = -W.past t) ∧ reflection (W.I.value : CylinderL2 U) = -W.I.value

end Wave

abbrev Adm (D : Data U) (p : CylinderTimePath τ U) :=
  ∀ s, p s ∈ Supported U D.support_measurable ∧ average (p s) = 0

def ofT (p : CylinderTimePath τ U) (hp : CylinderOrbitSmooth p) (h : Adm τ D p) : InitialData (D.tail hτ.le htT) :=
  ⟨⟨p ⟨τ,by linarith,le_rfl⟩, (h _).1⟩, hp.continuousLinearMap_comp $ evalCLM ℝ _, (h _).2⟩

theorem gs : Adm τ D (B.coordinatePath $ G.initial ..) := by
  intro
  rw [cutoff_fix]
  refine ⟨((history_cutoff ..).1 _ ?_ _).1.trans $ one_smul .., (B.coefficients.history_average.1 _ ?_ _).1 ▸ zero_smul ..⟩
  all_goals simp [← cutoff_fix]; solve_by_elim [Subtype.prop, G.mean_zero]

def forwardInitial : InitialData (tail D hτ.le htT) :=
  ofT _ hτ htT _ (B.coordinatePath_orbit _) $ gs _ _ htT B G

variable {τ hτ htT} in
open EulerContinuousTimeIntegral EulerTransverseGramInverse in
def mkWave {raw} {G : Forcing D raw} (I : InitialData (D.tail hτ.le htT))
    {c a : CylinderTimePath τ U} (hc : CylinderOrbitSmooth c) (ha : CylinderOrbitSmooth a)
    (hI : ↑I.value = c ⟨τ,by linarith,le_rfl⟩)
    (ht : IccPath.HasDerivative hτ.le c a) (hs : Adm τ D c)
    (hg : ∀ s, ∀ᵐ x ∂liftMeasure, gram ((D.initial hτ htT.le).frame.field s x.1) (a s x) =
      ((D.initial hτ htT.le).frame.field s x.1).adjoint (forcingPath (G.initial hτ htT.le) s x -
        (2 : ℝ) • (D.initial hτ htT.le).frameDerivative.field s x.1 (c s x))) :
    Wave τ hτ htT G :=
  have vm := congrArg₂ (fullOperatorMap · ·) (time_match τ hτ htT D.frame.field) $
      hI ▸ congrArg _ (by simp [coordinates] : I.value = _)
  have bal s := physical_balance_of_projected_ae (normal_ne_zero s)
      (frame_tangent _ s) (frame_range _ s) (frame_strain _ s) _ _ _ $ hg s
  ⟨multiplier B.coefficients.frame c,
    multiplier B.coefficients.frameDerivative c + multiplier B.coefficients.frame a,
    product_orbit_contDiff _ (SmoothCoefficientPath.translation_contDiff _) hc,
    (product_orbit_contDiff _ (SmoothCoefficientPath.translation_contDiff _) hc).add $ product_orbit_contDiff _ (SmoothCoefficientPath.translation_contDiff _) ha,
    I, vm, by
      ext1
      filter_upwards [bal _, (G.tail ..).balance_ae I _] with x hx hy
      erw [time_match τ hτ htT _, time_match τ hτ htT D.normal.field, time_match τ hτ htT $ forcingPath G, vm] at hx
      exact add_right_cancel $ add_right_cancel $ hx.trans hy.symm,
    fun s ↦ multiplier_hasDerivWithinAt _ s (B.coefficients.frame_derivative s) $ ht s,
    fun s ↦ full_mem _ _ _ _ ⟨_, (hs s).1⟩,
    fun s ↦ by erw [average_fullOperator, (hs s).2, map_zero],
    fun _ ↦ (fullOperatorMap_ae ..).mono fun _ hz ↦ hz ▸ frame_tangent ..,
    bal⟩

variable {τ hτ} in
/-- The forced history glued to the forward solve. -/
def wave : Wave τ hτ htT G :=
  { mkWave B (forwardInitial _ _ htT B G) (coordinatePath_orbit ..)
      (B.coefficients.accelerationPath_orbit_contDiff (SmoothCoefficientPath.translation_contDiff _)
        (SmoothCoefficientPath.translation_contDiff _) B.H.translation_contDiff _ (G.initial ..).path_orbit)
      rfl (velocity_hasDerivWithinAt _ _) (gs _ _ htT B G) fun s ↦ by
        filter_upwards [gram_equation_ae _ _ (forcingPath (G.initial ..) s-(2 : ℝ) • fullOperatorMap (B.coefficients.Q₁ s) _) $ B.coefficients.projected_equation .., fullOperatorMap_ae (B.coefficients.Q₁ s) _, coeFn_sub (_ : LiftL2) _, coeFn_smul (2 : ℝ) (_ : LiftL2)] with x h hw hd hs
        rwa [hd,Pi.sub_apply,hs,Pi.smul_apply,hw] at h with
    past := B.velocityPath $ G.initial ..
    pastD := B.derivativePath $ G.initial .. }
end EulerTransversePacketJoin

-- Merged_PacketParentNormalBudget
namespace EulerPacketParentNormalBudget

/-! The normal/pressure/corrector budget follows from the actual deformation
and its first time derivative. Its radius is an explicit polynomial in their
Gevrey radius and amplitudes; no inverse or strain jet bound is an input. -/

def amplitude (C C1 : ℝ)  := 9*C^2+27*C^2*C1

def inverseRadius (R C C1 : ℝ)  :=
  2*(1+(1+C)^2*(3*(amplitude C C1)^2+2))*(R+1)

def radius (R C C1 : ℝ)  := 16*(R+4*inverseRadius R C C1+1)

end EulerPacketParentNormalBudget
-- Merged_TransversePacketPrimaryField
variable {D : Data U}

namespace EulerTransversePacketProvider

namespace Forcing

variable {raw raw'} (G : Forcing D raw) (H : Forcing D raw') {I J : InitialData D} {a : ℝ} (h : H.path = a • G.path) (hi : J.value = a • I.value)
include h hi
theorem velocityPath_eq_smul :
    H.velocityPath J = a • G.velocityPath I := by
  simp [*, velocity, EulerSourceCylinderForcing.physicalVelocity, coordinates, projectedForcing, Evolution.solution_eq_operators]

theorem derivativePath_eq_smul :
    H.derivativePath J = a • G.derivativePath I := by
  simp [*, velocityDerivative, physicalRhs, coordinateRhs, projectedForcing, coordinates, Evolution.solution_eq_operators]

end EulerTransversePacketProvider.Forcing

variable (τ) (htau : 0 < τ) (htT : τ < D.T) (B : HistoryData $ D.initial htau htT.le)

namespace EulerTransversePacketJoin

variable {τ htau htT} in
theorem Wave.paths_eq_smul {raw raw'} {G : Forcing D raw} {G' : Forcing D raw'} {W : Wave τ htau htT G} {W' : Wave τ htau htT G'} {a : ℝ} (hG : G'.path = a • G.path) (hI : W'.I.value = a • W.I.value) (hp : W'.past = a • W.past) (hd : W'.pastD = a • W.pastD) : W'.paths = a • W.paths :=
  have hG := congrArg (ContinuousMap.comp · _) hG
  by ext : 2
     apply join_mem2 W.match_v W'.match_v fun _ x y ↦ y = a • x
     simp [hp]
     exact (congrArg Subtype.val $ DFunLike.congr_fun (Forcing.velocityPath_eq_smul _ _ hG hI) ·)
     apply join_mem2 W.match_d W'.match_d fun _ x y ↦ y = a • x
     simp [hd]
     exact (congrArg Subtype.val $ DFunLike.congr_fun (Forcing.derivativePath_eq_smul _ _ hG hI) ·)

end EulerTransversePacketJoin

namespace EulerTransversePacketPrimary

variable (Y : InitialData D)
open EulerTransversePacketJoin

def zeroForcing (D : Data U) : Forcing D (0 : VectorField) where
  path := 0
  path_orbit := by simp; fun_prop
  raw_eq t x θ := .symm $ congrFun (pf_eq continuous_const $ coeFn_zero ..) _
  mean_zero _ := map_zero _

theorem ps : Adm τ D (B.coefficients.endpointCoordinate ↑Y.value) := by
  intro
  rw [cutoff_fix]
  refine ⟨((history_cutoff ..).2 _ ?_ _).1.trans $ one_smul .., (B.coefficients.history_average.2 _ ?_ _).1 ▸ zero_smul ..⟩
  all_goals simp [← cutoff_fix, Y.mean_zero]

def forwardInitial : InitialData (tail D htau.le htT) :=
  ofT τ htau htT _ (by apply_rules [endpointCoordinate_orbit_contDiff, SmoothCoefficientPath.translation_contDiff, Y.orbit]) $ ps _ _ htT B Y

variable {τ htau}
/-- The endpoint history of the datum `Y` glued to the unforced forward solve. -/
def primaryWave : Wave τ htau htT (zeroForcing D) :=
  { mkWave B (forwardInitial _ _ htT B Y) (by apply_rules [endpointCoordinate_orbit_contDiff, SmoothCoefficientPath.translation_contDiff, Y.orbit])
      (by apply_rules [endpointAcceleration_orbit_contDiff, SmoothCoefficientPath.translation_contDiff, Y.orbit])
      rfl (endpointCoordinate_hasDerivWithinAt _ _) (ps _ _ htT B Y) fun s ↦ by
        filter_upwards [endpoint_coordinate_equation_ae B.coefficients .., coeFn_zero Space 2 _] with x hx h0
        erw [h0, zero_sub, ← neg_smul]
        exact hx with
    past := velocityPath B ⟨Y.value, Y.orbit, Y.mean_zero⟩
    pastD := derivativePath B ⟨Y.value, Y.orbit, Y.mean_zero⟩ }

def normalResidual (t : EvolutionInterval D.T) (x : LiftDomain)  :=
  -(2*⟪D.normal t x.1,D.M t x.1
    (pointField (primaryWave htT B Y).velocityPath_orbit t x)⟫)/
      ‖D.normal t x.1‖^2

theorem scalar_hasDerivAt (t : EvolutionInterval D.T) x (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (primaryWave htT B Y).scalar (t,x,s))
      (normalResidual htT B Y t (x,θ)) θ :=
  (pointPressure_angle _ _ _ (zeroForcing D).path_orbit (Wave.velocityPath_orbit _) (D.clamp t) (zeroForcing D).mean_zero (Wave.velocityPath_mean_zero _) x θ).congr_deriv $
    by simp [normalResidual, residualValue, ← Forcing.raw_eq]

end EulerTransversePacketPrimary
end
end

noncomputable section
-- Merged_CoefficientPathOrbit
namespace EulerMeanCoefficients

open BoundedContinuousFunction
variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (A : ContinuousMap K (BoundedContinuousFunction Space V))
def orbitDerivativePath v :=
  fderiv ℝ (translateCoefficientPath A) 0 v

variable (hA : CoefficientOrbitSmooth A) (v)
include hA
theorem coefficientOrbit_smooth t :
    ContDiff ℝ ∞ (A t) := by
  have h := hA.continuousLinearMap_comp $ (evalCLM ℝ 0).comp $ ContinuousMap.evalCLM ℝ t
  change ContDiff ℝ ∞ ( A t $ 0+·) at h
  simpa using h

theorem coefficientOrbit_iteratedFDeriv_apply n a t x v :
    (iteratedFDeriv ℝ n (translateCoefficientPath A) a v) t x =
      iteratedFDeriv ℝ n (A t) (x+a) v := by
  erw [← iteratedFDeriv_comp_add_left, (evalCLM ℝ x ∘L ContinuousMap.evalCLM ℝ t).iteratedFDeriv_comp_left hA.contDiffAt natCastLeInftyPS]
  rfl

theorem orbitDerivativePath_apply t x :
    orbitDerivativePath A v t x = fderiv ℝ (A t) x v := by
  simpa [orbitDerivativePath] using coefficientOrbit_iteratedFDeriv_apply A hA 1 0 t x fun _ ↦ v

theorem orbitDerivativePath_translation a :
    translateCoefficientPath (orbitDerivativePath A v) a =
      fderiv ℝ (translateCoefficientPath A) a v := by
  ext t x
  exact (orbitDerivativePath_apply A hA ..).trans $ .symm $ by simpa using coefficientOrbit_iteratedFDeriv_apply A hA 1 a t x fun _ ↦ v

theorem orbitDerivativePath_orbit :
    ContDiff ℝ ∞ (translateCoefficientPath $ orbitDerivativePath A v) :=
  funext (orbitDerivativePath_translation A hA v) ▸ (hA.fderiv_right $ by simp).clm_apply contDiff_const

end EulerMeanCoefficients

-- Merged_CorrectionAssemblyCommon
section
open EulerCylinderReflection
namespace EulerCorrectionAssembly
/-- A continuous representative of an actual odd L² field is pointwise odd. -/
theorem continuous_representative_odd {u g}
    (hu : -reflection u = u) (hg : Continuous g)
    (hrep : ⇑u =ᵐ[liftMeasure] g) :
    ∀ x, g (-x) = -g x :=
  congrFun $ Measure.eq_of_ae_eq (by
      filter_upwards [reflection_ae u,
        measurePreserving_reflection.quasiMeasurePreserving.ae hrep,
        hrep, Lp.coeFn_neg $ reflection u]
      simp_all) (by fun_prop) hg.neg

structure ParityData {T} (A : Data T) where
  metric : ∀ t x, A.metric t (-x) =
    A.metric t x
  linear : ∀ t x, A.linear t (-x) =
    A.linear t x
  quadratic : ∀ t i x, A.quadratic i t (-x) =
    -A.quadratic i t x
  approximation : ∀ t, -reflection (A.approximation t) = A.approximation t
  residual : ∀ t, -reflection (A.residual t) = A.residual t
end EulerCorrectionAssembly
end

def EulerQuadraticSource.Coefficients.comp {K U X Y : Type*} [TopologicalSpace K] [TopologicalSpace U] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (C : EulerQuadraticSource.Coefficients K X Y) (f : ContinuousMap U K) : EulerQuadraticSource.Coefficients U X Y :=
  ⟨C.projection.comp f, C.forcing.comp f, C.linear.comp f, C.quadratic.comp f⟩

section
open Classical ContinuousMap EulerBaseTransportCommutator EulerBaseTransportL2 EulerCorrectionAssembly EulerCorrectionOperators EulerCorrectionResidualCancellation EulerCylinderReflection EulerExternalTransportCommutator EulerFiniteMetricEnergy EulerGaussianCylinderHeat EulerGevreyCorrectionBound EulerGevreyCorrectionSourceBounds EulerGevreyGrowthCoefficient EulerGevreyMetricEstimate EulerGradientReflection EulerH6Nonlinear EulerIntegralPathLimit EulerLiftedPressure EulerMetricHeatEnergy EulerMixedH5Product EulerNonlinearEnergyConstants EulerQuadraticSource EulerSmoothInequalityTransfer EulerSmoothSobolev EulerSobolevCauchyInterpolation EulerSobolevHeat EulerSobolevHeatGenerator EulerSobolevReflection EulerTimePathGluing EulerWeightedConvolution Fin Nat Real WithLp intervalIntegral
open scoped Topology NNReal
variable {T} {hT : 0 < T} {A : Data T}

namespace EulerAllOrderDriftCorrection
structure Budget (hT : 0 < T) (A : Data T) where
  metric : MetricBudget T hT.le A.metric.coefficient
  radius : IccPath T ℝ
  growthCoefficient : ℝ
  delta : ℝ
  initialRadius : ℝ
  spatial : ∀ q (hq : 6 ≤ q), SpatialBudget
    (q := q+1) (by omega) A (q-4) radius
  growth_bound : ∀ q hq, combinedConstant (spatial q hq)
    metric ≤ growthCoefficient
  delta_pos : 0 < delta
  delta_le_one : delta ≤ 1
  radius_pos : 0 < initialRadius
  decay : ∀ q hq, 2*growthCoefficient*((spatial q hq).drift+delta)*T ≤ initialRadius/2
  scale : ∀ q hq, initialRadius*(spatial q hq).Rc ≤ 1
  small : ∀ q hq, 2*(spatial q hq).residual*exp (3*growthCoefficient*T) ≤ delta/2
  radius_eq : ∀ q hq t,
    radius t = initialRadius-2*growthCoefficient*((spatial q hq).drift+delta)*t
  divergence : ∀ t, A.approximation t ∈ divergenceFreeSpace A.κ A.direction

structure ApproximationResidual (hT : 0 < T) (A : Data T) where
  pressure : FieldTower T
  gradient : ∀ t, pressure t ∈ gradientSpace A.κ A.direction
  equation : ∀ q (hq : 6 ≤ q) t (ht : t ∈ Ioo 0 T),
    HasDerivAt (extendPath hT.le $ A.approximation.realization q)
      (A.residual.realization q ⟨t, Ioo_subset_Icc_self ht⟩ -
        nonlinearity A hq ⟨t, Ioo_subset_Icc_self ht⟩
          (A.approximation.realization (q+1) ⟨t, Ioo_subset_Icc_self ht⟩) -
        coefficientSobolevOperator (A.metric.jet q ⟨t, Ioo_subset_Icc_self ht⟩)
          (pressure.realization q ⟨t, Ioo_subset_Icc_self ht⟩)) t

variable (B : Budget hT A)

theorem Budget.growth_pos : 0 < B.growthCoefficient :=
  let S := B.spatial 6 le_rfl
  let ⟨h0, h1, hk⟩ := B.metric.constants_nonneg _ S.B0_nonneg
  lt_of_lt_of_le (energyConstant_pos h0 h1 hk S.B_nonneg (le_trans zero_le_one S.M_one_le) S.B0_nonneg S.B1_nonneg S.A0_nonneg S.A2_nonneg B.metric.c_pos) $ B.growth_bound 6 le_rfl

theorem Budget.radius_bounds t :
    B.initialRadius/2 ≤ B.radius t ∧ B.radius t ≤ B.initialRadius := by
  constructor
  all_goals nlinarith [decay B 6 le_rfl, t.2.1, t.2.2, radius_eq B 6 le_rfl t, mul_nonneg B.growth_pos.le $ add_nonneg (spatial B 6 le_rfl).drift_nonneg B.delta_pos.le]

open EulerPressureSpatialRegularity EulerLiftedWeakDerivative in
/-- The pressure-orthogonal parabolic energy inequality along the budget metric `K t = (B.metric.metric τ).operator`
(the pressure enters through the inverse metric `A.metric τ`). -/
theorem metric_parabolic_energy τ {K v M K' d transport p forcing w} {t ν : ℝ} (hnu : 0 ≤ ν)
    (hK : HasDerivAt K K' t) (hKt : K t = (B.metric.metric τ).operator) (hv : HasDerivAt v d t)
    (heq : d + transport + (A.metric τ).operator p = forcing + ν • arrayLaplacian w) (hw : v t = value w)
    (he : v t ∈ divergenceFreeSpace A.κ A.direction) (hp : p ∈ gradientSpace A.κ A.direction)
    (ht : |⟪K t (v t), transport⟫| ≤ M * ‖v t‖ ^ 2) :
    ∃ D, HasDerivAt (fun r ↦ ⟪K r (v r), v r⟫) D t ∧
      D ≤ (norm K' + 2*M + 2*ν*(2 * (B.metric.metric τ).firstBound ^ 2 / B.metric.c ^ 2)) * ‖v t‖ ^ 2 + 2 * ‖K t‖ * (‖v t‖ * norm forcing) :=
  ⟨_, (hK.clm_apply hv).inner ℝ hv, by
    let C := B.metric.metric τ
    let c := B.metric.c
    have : 0 < c := B.metric.c_pos
    have hl : ⟪K t (v t), arrayLaplacian w⟫ ≤ 2 * C.firstBound ^ 2 / c ^ 2 * ‖v t‖ ^ 2 := by
      let f := value w
      rw [hKt, hw, arrayLaplacian, inner_sum]
      refine (sum_le_card_nsmul _ _ ((C.firstBound * norm f / c) ^ 2 / 2) fun i _ ↦ ?_).trans_eq (by simp; ring)
      have h n hn := (cons_self_tail fun _ : Fin $ n + 1 ↦ i) ▸ word_hasDerivAt w hn (fun _ ↦ i) i
      let f' := word w one_le_two fun _ ↦ i
      have h0 : HasDerivAt (lineOrbit _ f) f' 0 := (Subsingleton.elim (fun _ : Fin 0 ↦ i) elim0 ▸ h 0 two_pos :)
      let Q := coefficientOperator (translatedCoefficientDerivative_measurable _ _ C.smooth) $ translatedCoefficientDerivative_bound (standardDirection i) _ C.norm_first
      have hQ := ((C.operator_translation_hasDerivAt _).clm_apply h0).congr_of_eventuallyEq $ .of_forall fun t ↦ coefficientOperator_translation _ _ C.measurable ..
      unfold lineOrbit translatedCoefficient at hQ
      simp at hQ
      unfold SmoothCoefficient.operator
      have hpair := translation_derivative_pairing _ f' _ hQ $ h 1 one_lt_two
      rw [inner_add_left] at hpair
      field_simp
      nlinarith [coefficientOperator_coercive C.measurable C.norm_bound (B.metric.coercive τ) f', neg_le_of_abs_le $ abs_real_inner_le_norm (Q f) f', mul_le_mul_of_nonneg_right (standardDirection_norm i ▸ Q.le_of_opNorm_le (coefficientOperator_norm_le ..) f) $ norm_nonneg f', sq_nonneg $ c ^ 2 * norm f' - C.firstBound * norm f, sq_nonneg $ c ^ 2 * norm f']
    have hs a b : ⟪K t a, b⟫ = ⟪a, K t b⟫ := hKt ▸ integral_congr_ae (by filter_upwards [(B.metric.metric τ).operator_ae a, (B.metric.metric τ).operator_ae b]; simp_all [B.metric.symmetric])
    have hp' : ⟪K t (v t), (A.metric τ).operator p⟫ = 0 := hKt ▸ (integral_congr_ae $ by filter_upwards [(B.metric.metric τ).operator_ae (v t), (A.metric τ).operator_ae p]; simp_all [B.metric.symmetric, B.metric.inverse]).trans (Submodule.inner_left_of_mem_orthogonal hp he)
    simp only [eq_sub_of_add_eq $ eq_sub_of_add_eq heq, inner_add_left, (hs _ $ v t).trans $ real_inner_comm _ _, inner_sub_right, inner_add_right, real_inner_smul_right, hp']
    nlinarith [neg_le_of_abs_le ht, mul_le_mul_of_nonneg_left hl hnu, real_inner_le_norm (K' $ v t) (v t), le_opNorm K' (v t), real_inner_le_norm (K t $ v t) forcing, le_opNorm (K t) (v t), norm_nonneg (v t), norm_nonneg forcing]⟩


include B in
theorem dvb {q} (hq : 6 ≤ q) R (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {ν μ : ℝ}, 0 ≤ ν → ν ≤ 1 →
      ∀ (u v : IccPath T $ SobolevSpace $ q+1), norm u ≤ R → norm v ≤ R →
      u ⟨0, le_rfl, le_of_lt hT⟩ = v ⟨0, le_rfl, le_of_lt hT⟩ →
      (∀ r (hr : r ∈ Ioo 0 T),
        HasDerivAt (fun s ↦ value (extendPath hT.le u s) - value (extendPath hT.le v s))
          ((ν • laplacianEvaluation (q+1) (by omega) (u ⟨r, Ioo_subset_Icc_self hr⟩) +
            value ((A.coefficients hq).apply ⟨r, Ioo_subset_Icc_self hr⟩ $ u ⟨r, Ioo_subset_Icc_self hr⟩)) -
           (μ • laplacianEvaluation (q+1) (by omega) (v ⟨r, Ioo_subset_Icc_self hr⟩) +
            value ((A.coefficients hq).apply ⟨r, Ioo_subset_Icc_self hr⟩ $ v ⟨r, Ioo_subset_Icc_self hr⟩))) r) →
      (∀ t, value (u t) ∈ divergenceFreeSpace A.κ A.direction) →
      (∀ t, value (v t) ∈ divergenceFreeSpace A.κ A.direction) →
      ∀ t, ‖value (u t - v t)‖ ≤ C * |ν - μ| := by
  let S6 := B.spatial 6 le_rfl
  let Bm := B.metric
  have hc := Bm.c_pos
  have := Bm.first_nonneg
  have := S6.A0_nonneg
  have := S6.A2_nonneg
  have := sobolevEmbeddingConstant_nonneg q
  let V := sobolevEmbeddingConstant q * (norm (A.approximation.realization $ q+1) + R)
  let L := S6.A0 + (4 + 2 * S6.A2) * V
  let c2 := Bm.c ^ 2
  let R4 := 4 * R
  let B' := norm Bm.operatorPath
  let Ag := (norm Bm.derivative + 2 * Bm.first * V + 4 * Bm.first ^ 2 / c2 + 2 * B' * L + 1) / c2
  use B' * R4 * √(exp (Ag * T) / (Ag * c2)), by positivity
  intro ν μ hn0 hn1 u v huR hvR hi hdiff hud hvd t
  let e := valueOperator _ ∘ extendPath hT.le (u - v)
  let E s := ⟪extendPath hT.le Bm.operatorPath s (e s), e s⟫
  let Bc := B' * R4 * |ν - μ|
  have := extendPath_continuous T hT.le $ u - v
  have := extendPath_continuous T hT.le Bm.operatorPath
  have hv3 := @value_ae_bound q $ by omega
  have henergy r (hr : r ∈ interior (EvolutionInterval T)) : ∃ d' ≤ 0, HasDerivAt (fun s ↦ (Ag * E s + Bc ^ 2) * exp (-Ag * s)) d' r := by
    simp at hr
    let τ := projIcc 0 T hT.le r
    let d := u τ - v τ
    let tr := transportBilinear hq _ $ velocityComponents_norm _ _ A.scale_bound A.direction_bound
    let alg := algebraicBilinear hq fun i ↦ (A.quadratic i).operatorPath q τ
    let wu := A.approximation.realization (q+1) τ + u τ
    let wv := A.approximation.realization (q+1) τ + v τ
    let rem := A.rawSource hq τ (u τ) - A.rawSource hq τ (v τ) - tr wu d
    let F := (ν - μ) • laplacianEvaluation _ (by omega) (v τ) - value rem
    have hforce : norm F ≤ |ν - μ| * R4 + L * ‖e r‖ := by
      grw [norm_sub_le, norm_smul, norm_eq_abs, laplacianEvaluation_bound, norm_coe_le_norm, hvR]
      gcongr
      rw [show rem = tr d wv + A.linear.operatorPath q τ (truncateOperator q d) + alg wu d + alg d wv by
        simp +zetaDelta [Data.rawSource, Data.coefficients]
        abel]
      let M0 := V * ‖e r‖
      have hright {J b} (hJ : norm J ≤ 1) (hb : norm b ≤ norm wv) :
          ‖value (productHq hq J hJ (truncateOperator q d) b)‖ ≤ M0 :=
        Lp.norm_le_mul_norm_of_ae_le_mul $ by
          filter_upwards [productHq_ae .., hv3 b] with x hp hx
          grw [hp, norm_smul, mul_comm, le_opNorm, hJ, one_mul, hx, hb, norm_add_le, norm_coe_le_norm, norm_coe_le_norm, hvR]
          rfl
      have hco {X : CoefficientTower T} a {M} (h : ‖value a‖ ≤ M) :
          ‖value (coefficientSobolevOperator (X.jet q τ) a)‖ ≤ weightedCoefficient (X.jet 8 τ) 6 2 (B.radius τ) * M := by
        rw [coefficientSobolevOperator_value]
        refine le_of_opNorm_le_of_le _ ((coefficientOperator_norm_le ..).trans $ le_trans ?_ $ single_le_sum (fun n _ ↦ mul_nonneg (weight_pos (S6.radius_pos τ) n).le $ coefficientBlock_nonneg _) (mem_range.2 three_pos)) h
        rw [coefficientBlock, sum_range_succ']
        simp [weight, boundLevel]
        linarith [(X τ).bound.coe_nonneg, sum_nonneg (s := range 6) fun k _ ↦ boundLevel_nonneg (n := k+1) $ X.jet 8 τ]
      have halg a b (hb : ∀ i, ‖value (coordinateProduct hq i a b)‖ ≤ M0) :
          ‖valueOperator q (alg a b)‖ ≤ S6.A2 * M0 := by
        rw [algebraicBilinear_apply, map_sum]
        refine le_trans (norm_sum_le_of_le _ fun i _ ↦ hco _ $ hb i) ?_
        rw [← sum_mul]
        gcongr
        exact S6.quadratic τ
      have ht' : ‖valueOperator q (tr d wv)‖ ≤ 4 * M0 := by
        rw [transportBilinear_apply, map_sum]
        exact le_trans (norm_sum_le_of_le _ fun i _ ↦ hright _ $ derivativeOperator_bound ..) $ by simp
      exact (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le ht' $ (mul_le_mul_of_nonneg_right (S6.linear τ) $ norm_nonneg $ e r).trans' $ hco (truncateOperator q d) le_rfl) $
        halg wu d fun i ↦ Lp.norm_le_mul_norm_of_ae_le_mul $ by
          filter_upwards [productHq_ae .., hv3 _] with x hp hu'
          grw [coordinateProduct_apply, hp, norm_smul, le_opNorm, coordinate_norm_le, one_mul, hu', truncateOperator_bound, norm_add_le, norm_coe_le_norm, norm_coe_le_norm, huR]
          rfl) $
        halg d wv fun i ↦ hright (coordinate_norm_le 3 i) $ truncateOperator_bound ..).trans $ by linarith
    obtain ⟨D', hD', hb⟩ := metric_parabolic_energy B τ (K := extendPath hT.le Bm.operatorPath) (v := e) (forcing := F) (transport := value $ tr wu d) (w := restrictOperator (by omega) d) hn0 (Bm.hasDeriv r hr) rfl (projIcc_of_mem _ (Ioo_subset_Icc_self hr) ▸ hdiff r hr)
      (by
        have hvn (x : SobolevSpace q) : value (-x) = -value x := rfl
        rw [← laplacianEvaluation_eq_array]
        simp +zetaDelta only [Data.source_sobolev, coefficientSobolevOperator_value, map_sub, sobolevValue_sub, hvn, SmoothCoefficient.operator]
        module) rfl
      (sub_mem (hud τ) $ hvd τ) (sub_mem (A.pressure_mem_gradient hq τ $ u τ) $ A.pressure_mem_gradient hq τ $ v τ)
      ((transportBilinear_value hq _ _ wu d).trans (transportL2Bilinear_apply _ _ _ $ restrictOperator (by omega) d).symm ▸
        metric_transport_bound _ _ _ _ _ (Bm.symmetric τ) (add_mem (A.approximation.value_eq _ τ ▸ B.divergence τ :) $ hud τ) (.mk _ $ by positivity) (hv3 _))
    refine ⟨_, ?_, ((hD'.const_mul _).add_const _).mul (hasDerivAt_const_mul _).exp⟩
    grw [hb, hn1, Bm.first_le τ, A.scale_bound, A.direction_bound, NNReal.coe_mk, truncateOperator_bound, norm_add_le, norm_coe_le_norm, norm_coe_le_norm, huR, extendPath_norm_le, extendPath_norm_le, show 2 * B' * (‖e r‖ * norm F) ≤ (2 * B' * L + 1) * ‖e r‖ ^ 2 + Bc ^ 2 by
          grw [hforce]
          linarith [two_mul_le_add_sq ‖e r‖ Bc], show ‖e r‖ ^ 2 ≤ E r / c2 from (le_div_iff₀' $ by positivity).2 $ Bm.operator_coercive _ _]
    dsimp +zetaDelta only
    ring_nf
    rfl
  choose! F' hF' hF using henergy
  have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) (by fun_prop) (hF · · |>.hasDerivWithinAt) hF' ⟨le_rfl, hT.le⟩ t.2 t.2.1
  simp [show E 0 = 0 by simp +zetaDelta [extendPath, hi], exp_neg, mul_inv_le_iff₀ $ exp_pos _] at this
  apply le_of_pow_le_pow_left₀ two_ne_zero $ by positivity
  rw [← projIcc_val hT.le t, mul_right_comm, mul_pow, sq_sqrt $ by positivity, mul_div_assoc', le_div_iff₀' $ by positivity, mul_assoc]
  refine le_trans ?_ $ (le_add_of_nonneg_right $ by positivity).trans $ this.trans $ by
    gcongr
    exact t.2.2
  gcongr
  exact Bm.operator_coercive _ _

def wLoss {s0} N0 r0 (u0 : SobolevSpace s0) :=
  ∑ n0 ∈ range (N0+1), (n0 : ℝ)*weight r0 n0*blockNorm (toJet u0) 6 n0

theorem cwd {s0} N0 (hN0 : N0+6 ≤ s0) ρ L :
    Continuous (weightedDriftNorm (s := s0) 6 N0 ρ L) :=
  continuous_finsetSum _ fun _ _ ↦ .const_mul (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ by
    simp (disch := grind) [toJet_word]
    exact (L.compLpL 2 _ ∘L wordOperator _).continuous.norm) _

/-- The order-zero part of the raw source, bounded by a spatial budget at its radius `ρ = R t`. -/
theorem orderZeroSource_le {q N R hq} (S : SpatialBudget hq A N R) t {ρ} (hR : ρ = R t) (hN : N+6 ≤ q+1) e :
    weightedNorm 6 N ρ (orderZeroSource hq _ (velocityComponents_norm _ _ A.scale_bound A.direction_bound)
      (coefficientSobolevOperator $ A.linear.jet _ t) (fun i ↦ coefficientSobolevOperator $ (A.quadratic i).jet _ t)
      (A.approximation.realization (q+2) t) (A.residual.realization _ t) e) ≤
      S.residual+(productConstant 3*S.B1+S.A0+2*S.A2*productConstant 3*S.B0)*weightedNorm 6 N ρ e+
        S.A2*productConstant 3*(weightedNorm 6 N ρ e)^2 := by
  subst hR
  have := productConstant_nonneg 3
  have hr := S.radius_pos t
  have := S.A2_nonneg
  have := S.residual_bound t
  unfold orderZeroSource
  simp only [transportBilinear_apply, algebraicBilinear_apply, coordinateProduct_apply]
  repeat grw [weightedNorm_add_le ..]
  repeat grw [weightedNorm_sum_le ..]
  repeat grw [sum_le_sum fun i _ ↦ le_trans (weightedNorm_coefficient ..) $ mul_le_mul_of_nonneg_left (weightedNorm_product ..) $ weightedCoefficient_nonneg ..]
  grw [sum_le_sum fun i _ ↦ weightedNorm_product .., weightedNorm_coefficient ..]
  simp [← sum_mul, ← mul_sum, weightedNorm_truncate, hN]
  have := weightedNorm_nonneg 6 N _ hr e
  have := weightedNorm_nonneg 6 N _ hr (A.approximation.realization (q+2) t)
  grw [S.background_derivative t, S.linear t, S.quadratic t, S.background t]
  linarith
  all_goals tauto

theorem hb_est {q} (hq : 6 ≤ q) {ν hnu} (hnu1 : ν ≤ 1)
    {T'} hT' {hTS E}
    (hsol : IsMild _ ν hnu T' hT' 0 (sourcePath (A.coefficients (by omega : 6 ≤ q+4)) (timeInclusion hTS) E) E)
    (he : ∀ t, value (E t) ∈ divergenceFreeSpace A.κ A.direction) t :
    energyNorm (q-4) (by omega) (B.radius $ timeInclusion hTS t)
      (B.metric.operatorPath $ timeInclusion hTS t)
      (iccMap T' (restrictOperator (by omega : q+2 ≤ q+5)) E t) ≤ B.delta / 2 := by
  let N := q - 4
  let ord := q + 2
  let G := B.spatial q hq
  let K := B.metric
  have hq2 : 6 ≤ ord := by omega
  have hN : N + 6 ≤ ord := by omega
  let deg (I : SobolevWord N) := I.1.val
  let V : SobPath T' $ q+3 := iccMap T' (restrictOperator $ by omega) E
  let e : SobPath T' ord := iccMap T' (restrictOperator $ by omega) E
  let f := timeInclusion hTS
  let F := sourcePath (A.coefficients (by omega : 6 ≤ q+4)) f E
  let p τ := A.pressure hq2 (f τ) (V τ)
  let ma := metricAmplification K.c
  have hma1 := metricAmplification_one_le K.c_pos
  have hCp := B.growth_pos
  have he0 : e ⟨0, le_rfl, hT'⟩ = 0 := by change restrictOperator _ (E _) = 0; rw [hsol]; simp
  let Kop := K.operatorPath.comp f
  let Rt := B.radius.comp f
  have hrad τ : 0 < Rt τ := G.radius_pos $ f τ
  let Rd := -2*B.growthCoefficient*(G.drift+B.delta)
  let X : IccPath T' ℝ := ⟨fun τ ↦ energyNorm _ hN (Rt τ) (Kop τ) $ e τ,
    by unfold energyNorm weightedMetricSum weight familyMetricNorm familyEnergy; fun_prop⟩
  let Y τ := ∑ I, (deg I : ℝ) * weight (Rt τ) (deg I) * familyMetricNorm (Kop τ) (energyValues 6 N hN (e τ) I)
  let g x := K.growth0 G.B0 + K.growth1 * extendPath hT' X x
  let cL := linearCoefficient G.B G.M G.B0 G.B1 G.A0 G.A2 K.c
  let cQ := quadraticCoefficient G.B G.M G.A2 K.c
  let FM t := sourceConstant G.B G.M * G.residual + cL * X t + cQ * X t ^ 2 +
    lossCoefficient G.M K.c * ((Rt t)⁻¹ + G.Rc) * (G.drift + X t) * Y t
  have hX_nn τ : 0 ≤ X τ := sum_nonneg fun _ _ ↦ mul_nonneg (weight_pos (hrad τ) _).le $ sqrt_nonneg _
  have hY_nn τ : 0 ≤ Y τ := sum_nonneg fun _ _ ↦ mul_nonneg (by have := hrad τ; unfold weight; positivity) $ sqrt_nonneg _
  let zPath := iccMap T' (truncateOperator ord) ((A.approximation.realization (ord+1)).comp f) + e
  have hr := G.residual_pos
  have el_le {s0 N0 q0} (h0 : N0+q0 ≤ s0) (I0 : SobolevWord N0) (a0 : SobolevWord q0) : energyLength I0 a0 ≤ s0 := by
    unfold energyLength; omega
  have hw0 := el_le hN
  have hr3 : 3 ≤ ord := by omega
  let E1 i j := wordAtLevel (s := q+5) 1 (energyLength i j) (energyWord i j) (by have := hw0 i j; omega)
  let F0 := energyValues 6 N (by omega : N+6 ≤ q+4)
  let P0 := energyValues 6 N hN
  let Lc := velocityComponents A.κ A.direction
  let Tr := iccMap T' (transportL2Bilinear hr3 Lc) zPath
  let H τ i j := F0 (F τ) i j + Tr τ (E1 i j $ E τ) + (A.metric.coefficient $ f τ).operator (P0 (p τ) i j)
  have hcnn : 0 ≤ cL ∧ 0 ≤ cQ ∧ 0 ≤ lossCoefficient G.M K.c := by
    have := le_trans zero_le_one G.M_one_le
    dsimp only [cL, cQ, linearCoefficient, quadraticCoefficient, lossCoefficient, lossConstant, metricAmplification]
    refine ⟨?_, ?_, ?_⟩ <;> positivity [sourceConstant_nonneg G.B_nonneg this, transportConstant_nonneg G.B_nonneg this, productConstant_nonneg 3, G.B0_nonneg, G.B1_nonneg, G.A0_nonneg, G.A2_nonneg, K.c_pos]
  have snr {s0} (h : 6 ≤ s0) r0 (hr0 : 0 < r0) u0 : sumNorm (restrictOperator h u0) ≤ weightedNorm 6 N r0 u0 := by
    refine le_trans ?_ $ weightedNorm_le 6 bot_le hr0.le le_rfl
    simp [weightedNorm, weight, blockNorm_eq_word_sizes, sumNorm_eq_size, h]
  have hM_le τ : weightedForcingSum (Rt τ) deg (H τ) ≤ FM τ := by
    have hLc := velocityComponents_norm _ _ A.scale_bound A.direction_bound
    let ft := f τ
    let f0 := orderZeroSource hq2 Lc hLc
      (coefficientSobolevOperator $ A.linear.jet ord ft)
      (fun i ↦ coefficientSobolevOperator $ (A.quadratic i).jet ord ft)
      (A.approximation.realization (ord+1) ft) (A.residual.realization ord ft) (V τ)
    let KG := A.metric.jet ord ft
    let Mop := (A.metric.coefficient ft).operator
    let KG0 := CoefficientJet.restrict KG 6 hq2
    let u_tot := A.approximation.realization (ord+1) ft + V τ
    let ru := restrictOperator (by omega : 7 ≤ ord+1) u_tot
    let Pg := pressureSobolevOperator KG A.κ A.direction A.coercivity A.coercivity_pos (A.metric_pos ft)
    let tr := transportBilinear hq2 Lc hLc u_tot (V τ)
    let extComm (I : SobolevWord N) := compL ℝ _ _ _ (wordAtLevel 6 I.1.val I.2 (by omega)) ∘SL transportBilinear hq2 Lc hLc -
      bilinearComp (transportBilinear le_rfl Lc hLc) (restrictOperator $ by omega) (wordAtLevel 7 I.1.val I.2 $ by omega)
    let extTr I := (extComm I u_tot $ V τ).val
    let W7 (I : SobolevWord N) := wordAtLevel 7 I.1.val I.2 (by omega) (V τ)
    let baseTr I (a0 : SobolevWord 6) :=
      value (wordAtLevel 0 a0.1.val a0.2 a0.1.is_le $ transportBilinear le_rfl Lc hLc ru (W7 I)) -
      transportL2Bilinear (by norm_num : 3 ≤ 7) Lc ru (wordAtLevel 1 a0.1.val a0.2 (by omega) $ W7 I)
    let extPr pr (I : SobolevWord N) :=
      (coefficientCommutator KG (q := 6) I.2 (by omega) pr).val
    let basePr (pr : SobolevSpace ord) (I : SobolevWord N) (a0 : SobolevWord 6) :=
      let u0 := wordAtLevel 6 I.1.val I.2 (by omega) pr
      word (coefficientSobolevOperator KG0 u0) a0.1.is_le a0.2 -
        Mop (word u0 a0.1.is_le a0.2)
    have hH : H τ = -P0 f0 + -extTr + -baseTr +
        extPr (Pg f0) + basePr (Pg f0) + extPr (Pg tr) + basePr (Pg tr) := funext₂ fun I a0 ↦ ?_
    · rw [hH]
      have h7 : N + 6 ≤ ord + 1 := by omega
      have hE_eq : energyValues 6 N h7 (V τ) = energyValues 6 N hN (e τ) :=
        funext₂ fun I a0 ↦ word_of_value_eq (V τ) (e τ) rfl (el_le h7 I a0) (el_le hN I a0) _
      have hf_u := orderZeroSource_le G ft (N := N) (ρ := Rt τ) rfl hN (V τ)
      obtain ⟨⟩ := G
      rename_i Rc M_p B_m Z0 B1 A0 A2 R0 hRc hMp hBm hz0 hb1 ha0 hA2 _ hr' hbase5 hbase6 hsmall hcoeff hGm hz_b hd_b hl_b hqd_b hres_b B0 hb0 hb_d
      have hKM := K.operator_coercive ft
      dsimp [FM, X, Y, cL, cQ]
      simp only [energyNorm, ← hE_eq] at hf_u ⊢
      change weightedNorm 6 N (Rt τ) f0 ≤ _ at hf_u
      clear_value f0
      specialize hbase6 ft; specialize hcoeff ft; specialize hGm ft
      replace hr' : 0 < Rt τ := hr' _
      replace hsmall : 4*M_p*(Rt τ*Rc) ≤ 1 := hsmall _
      set ρ := Rt τ
      have fls {ι} [Fintype ι] ord0 (u0 : ι → SobolevSpace 6) : weightedForcingSum ρ ord0 (fun i ↦ (u0 i).val) ≤ ∑ i, weight ρ (ord0 i) * sumNorm (u0 i) := by
        unfold weightedForcingSum weight; gcongr; apply familyNorm_le_sum_norm
      have wws {s0} (h : N+6 ≤ s0) (u0 : SobolevSpace s0) : ∑ I : SobolevWord N, weight ρ I.1 * sumNorm (wordAtLevel 6 I.1 I.2 (by omega) u0) = weightedNorm 6 N ρ u0 := by
        simp (disch := omega) [Fintype.sum_sigma, weightedNorm, sum_range, blockNorm_wordSum, mul_sum]
      let wV := weightedNorm 6 N ρ (V τ)
      let pC := productConstant 3
      let W := weightedDriftNorm (s := ord+1) 6 N ρ (velocityMap Lc)
      have hM0 := le_trans zero_le_one hMp
      have := productConstant_nonneg 3
      have hE0 := weightedNorm_nonneg 6 N ρ hr' (V τ)
      have hY0 : 0 ≤ wLoss N ρ (V τ) := by
        unfold wLoss weight blockNorm; simp [levelNorm_eq_words]; positivity
      have hD' : W u_tot ≤ 4*(B0 + wV) := by linarith [le_trans (show W (A.approximation.realization (ord+1) ft + V τ) ≤ W (A.approximation.realization (ord+1) ft) + W (V τ) by
        clear * - hr' hN
        simp only [W, weightedDriftNorm, weight, mappedBlockNorm, ← mul_add, ← sum_add_distrib]
        gcongr with n0 hn0 r0 hr0
        simp only [toJet_word _ (by grind : n0+r0 ≤ ord+1)]
        exact le_of_eq_of_le (congrArg norm $ map_add ((velocityMap Lc).compLpL 2 _) _ _) $ norm_add_le _ _) $ add_le_add (hb_d _) $ weightedDriftNorm_velocityMap_le 6 N ρ hr' Lc hLc (V τ)]
      have hhalf : ρ*Rc ≤ 1/2 := by nlinarith only [hsmall, hMp, mul_nonneg hr'.le hRc]
      let bcs := ∑ l ∈ range 6, boundLevel KG0 (l+1)
      have hbcs_nn : 0 ≤ bcs := sum_nonneg fun _ _ ↦ boundLevel_nonneg _
      have hb_cs : bcs ≤ 6*B_m := by
        simpa [bcs] using sum_le_sum (s := range 6) fun r0 hr0 ↦ (coefficient_restrict_level (K := KG) hq2 $ mem_range.1 hr0).trans_le $ hGm _ $ mem_range.1 hr0
      have hsf' : 1 + 2*M_p*(weightedCoefficient KG 6 N ρ + 448*bcs) ≤ sourceConstant B_m M_p := by
        unfold sourceConstant
        linarith [mul_le_mul_of_nonneg_left (weightedCoefficient_uniform KG N ρ Rc B_m hr' hRc hhalf hGm hcoeff) hM0, mul_le_mul_of_nonneg_left hb_cs hM0]
      have htf' : 5461*baseTransportConstant + (448*bcs)*(8*M_p*(5460*lowerProductConstant 3)) ≤ transportConstant B_m M_p := by
        unfold transportConstant
        linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_cs hM0) $ lowerProductConstant_nonneg 3]
      have hext pr : weightedForcingSum ρ deg (extPr pr) ≤ ∑ n0 ∈ range (N+1), weight ρ n0 * commutatorBlock KG (toJet pr) 6 n0 :=
        (fls deg _).trans_eq $ by simp [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range, commutatorBlock, mul_sum, coefficientCommutator_norm, deg]
      have hp1e : weightedForcingSum ρ deg (extPr (Pg tr)) ≤ 8*Rc*M_p*pC*W u_tot*wLoss N ρ (V τ) := by
        refine (hext _).trans ?_
        dsimp only [W]
        rcases hq4 : N with _ | N'
        omega
        have hN' : N' + 6 ≤ ord := by omega
        have h7' : N' + 1 + 6 ≤ ord + 1 := by omega
        exact (commutatorBlock_weighted_shifted KG _ (N'+1) (by omega) ρ Rc hr' hRc hhalf $ hq4 ▸ hcoeff).trans $
          (mul_le_mul_of_nonneg_left ((pressure_shifted_Hq_bound KG _ _ _ _ _ _ N' hN' ρ Rc M_p hr' hRc hMp hbase6 hsmall fun l hl hn0 ↦ hcoeff l hl $ by omega).trans $ mul_le_mul_of_nonneg_left (binary_le_of_smooth _
          (fun pr ↦ 2*pC*weightedDriftNorm 6 (N'+1) ρ (velocityMap Lc) pr.1*wLoss (N'+1) ρ pr.2)
          ((continuous_block_sum hN' fun n0 ↦ (n0+1 : ℕ)*weight ρ (n0+1)).comp (transportBilinear hq2 Lc hLc).continuous₂)
          (((cwd _ h7' ρ _).fst'.const_mul _).mul $ (continuous_block_sum h7' fun n0 ↦ n0 * weight ρ n0).snd')
          (fun u1 v1 f1 g1 hu1 hv1 hf1 hg1 hfL1 hgL1 ↦ by
            dsimp only
            rw [weightedDriftNorm_eq_classical _ _ h7' ρ u1 f1 hu1 hf1, wLoss, block_sum_eq_classical v1 h7' g1 hv1 hg1]
            have hb1' := postcomp_smooth (velocityMap Lc) f1 hf1
            exact le_of_eq_of_le (block_sum_eq_classical _ hN' _ (transportBilinear_ae hq2 Lc hLc _ _ _ _ hu1 hv1 hg1) $ transportField_smooth g1 hb1' hg1) $ transport_shifted_weighted_bound 3 _ ρ hr' (velocityMap Lc ∘ f1) g1 hb1' hg1 (fun j ↦ postcomp_word_memLp le_rfl _ f1 hf1 fun r0 _ ↦ hfL1 r0) hgL1) u_tot (V τ)) $ by linarith) $ mul_nonneg zero_le_two hRc).trans_eq (by ring)
      let p0 := Pg f0
      have : weightedForcingSum ρ deg (extPr p0) ≤ weightedCoefficient KG 6 N ρ * weightedNorm 6 N ρ p0 :=
        (hext p0).trans $ (sum_le_sum fun n0 hn0 ↦ mul_le_mul_of_nonneg_left (le_trans (commutatorBlock_bound KG _
          (by simp at hn0; omega)) $ sub_le_self _ (mul_nonneg (coefficientBlock_nonneg KG) $ blockNorm_nonneg _)) (weight_pos hr' n0).le).trans $
          unshifted_product_sum ρ hr' N (fun _ ↦ coefficientBlock_nonneg KG) fun _ ↦ blockNorm_nonneg _
      have hw0_p0 : weightedNorm 6 N ρ p0 ≤ 2 * M_p * weightedNorm 6 N ρ f0 :=
        pressure_unshifted_Hq_bound KG _ _ _ _ _ _ N hN ρ Rc M_p hr' hRc hMp hbase6 hsmall hcoeff
      have : weightedForcingSum ρ deg (P0 f0) ≤ weightedNorm 6 N ρ f0 :=
        (fls deg fun I ↦ wordAtLevel 6 I.1.val I.2 (by omega) f0).trans_eq $ wws hN f0
      have hE_comm := (fls deg _).trans
        $ binary_le_of_smooth (fun pr ↦ ∑ I, weight ρ (deg I) * sumNorm (extComm I pr.1 pr.2)) (fun pr ↦ pC*ρ⁻¹*W pr.1*wLoss N ρ pr.2) (by have := continuous_sumNorm 6; fun_prop) (((cwd N h7 ρ _).fst'.const_mul _).mul $ (continuous_block_sum h7 fun n0 ↦ n0 * weight ρ n0).snd') (fun u1 v1 f1 g1 hu1 hv1 hf1 hg1 hfL1 hgL1 ↦ by
          have hb1' := postcomp_smooth (velocityMap Lc) f1 hf1
          dsimp only [W]
          rw [weightedDriftNorm_eq_classical 6 N h7 ρ u1 f1 hu1 hf1, wLoss, block_sum_eq_classical v1 h7 g1 hv1 hg1]
          refine Eq.trans_le ?_ (transportCommutator_weighted_bound N ρ hr' _ g1 hb1' hg1 (fun j ↦ postcomp_word_memLp le_rfl _ f1 hf1 fun r0 _ ↦ hfL1 r0) hgL1)
          rw [← Fin.sum_univ_eq_sum_range]
          simp only [Fintype.sum_sigma, mul_sum, transportCommutatorNorm, deg]
          refine sum_congr rfl fun n0 _ ↦ sum_congr rfl fun w0 _ ↦ ?_
          congr 1
          refine sumNorm_eq_classical _ _ ?_ fun x ↦ (iteratedFieldDerivative_smooth w0 _ (transportField_smooth g1 hb1' hg1) x).sub $ transportField_smooth _ hb1' (iteratedFieldDerivative_smooth w0 g1 hg1) x
          dsimp [extComm]
          change ((valueOperator 6) $ _ - _ : LiftDomain → Vector3) =ᵐ[liftMeasure] _
          rw [map_sub]
          exact (Lp.coeFn_sub _ _).trans $ (wordAtLevel_ae 6 n0 w0 (by omega) _ _ (transportBilinear_ae hq2 Lc hLc _ _ _ _ hu1 hv1 hg1) $ transportField_smooth g1 hb1' hg1).sub $ transportBilinear_ae (by norm_num) Lc hLc _ _ _ _ hu1 (wordAtLevel_ae 7 n0 w0 (by omega) v1 g1 hv1 hg1) (iteratedFieldDerivative_smooth w0 g1 hg1)) u_tot (V τ)
      dsimp only at hE_comm
      grw [hD'] at hE_comm hp1e
      have hE_le : wV ≤ ma * weightedMetricSum _ _ _ _ := weighted_block_metric_lower N h7 _ (weight_pos hr' · |>.le) (Kop τ) _ _ K.c_pos hKM
      have hY_le : wLoss N ρ (V τ) ≤ ma * _ :=
        weighted_block_metric_lower N h7 (fun n0 ↦ n0 * weight ρ n0) (fun _ ↦ by unfold weight; positivity) (Kop τ) _ _ K.c_pos hKM
      have hwfs_add (a1 b1 : _ → SobolevWord 6 → LiftL2) :
          weightedForcingSum ρ deg (a1 + b1) ≤ weightedForcingSum ρ deg a1 + weightedForcingSum ρ deg b1 := by
        simp [weightedForcingSum, ← sum_add_distrib, ← mul_add, weight]
        gcongr with i0
        simpa [PiLp.norm_eq_of_L2, familyNorm, familySquaredNorm] using norm_add_le (toLp 2 $ a1 i0) (toLp 2 $ b1 i0)
      have hwfs_neg (a1 : _ → SobolevWord 6 → LiftL2) :
          weightedForcingSum ρ deg (-a1) = weightedForcingSum ρ deg a1 := by
        simp [weightedForcingSum, familyNorm, familySquaredNorm]
      have : weightedForcingSum ρ deg baseTr ≤ 5461*baseTransportConstant*weightedNorm 6 N ρ u_tot*weightedNorm 6 N ρ (V τ) := by
        have hbc r0 (hr0 : r0 ≤ 6) w0 (u0 v0 : SobolevSpace 7) :
            ‖value (wordAtLevel 0 r0 w0 hr0 $ transportBilinear (by norm_num) Lc hLc u0 v0) -
              transportL2Bilinear (by norm_num) Lc u0 (wordAtLevel 1 r0 w0 (by omega) v0)‖ ≤
              baseTransportConstant * sumNorm (restrictOperator (by norm_num : 6 ≤ 7) u0) * sumNorm (restrictOperator (by norm_num : 6 ≤ 7) v0) := by
          have := continuous_sumNorm 6
          apply binary_le_of_smooth (fun pr ↦ ‖valueOperator 0 (wordAtLevel 0 r0 w0 hr0 $ transportBilinear le_rfl Lc hLc pr.1 pr.2) - transportL2Bilinear _ Lc pr.1 (wordAtLevel 1 r0 w0 _ pr.2)‖)
            (fun pr ↦ baseTransportConstant * sumNorm (restrictOperator _ pr.1) * sumNorm (restrictOperator _ pr.2))
          · fun_prop
          · fun_prop
          intro a b f1 g1 ha hb hf1 hg1 hfL hgL
          rw [Lp.norm_def, transportL2Bilinear_apply, eLpNorm_congr_ae $ (Lp.coeFn_sub _ _).trans (?_ : _ =ᵐ[_] transportCommutator w0 (velocityMap Lc ∘ f1) g1), sumNorm_eq_classical (restrictOperator (Nat.le_succ 6) a) f1 ha hf1,
            sumNorm_eq_classical (restrictOperator (Nat.le_succ 6) b) g1 hb hg1, transportCommutator_eq_sum w0 _ g1 (postcomp_smooth _ f1 hf1) hg1, sum_fn]
          swap
          · filter_upwards [wordAtLevel_ae 0 r0 w0 hr0 _ _ (transportBilinear_ae le_rfl Lc hLc a b f1 g1 ha hb hg1) $ transportField_smooth g1 (postcomp_smooth (velocityMap Lc) f1 hf1) hg1,
              sum_scalarProduct_ae _ Lc a ha (wordAtLevel_ae 1 r0 w0 _ b g1 hb hg1) $ iteratedFieldDerivative_smooth w0 g1 hg1] with x h1 h2
            exact congr_arg₂ (· - ·) h1 h2
          have hs i := scalarCommutator_bound hr0 w0 _ _ (postcomp_smooth (Lc i) f1 hf1) (fieldDerivative_smooth (standardDirection i) g1 hg1)
            (fun j hj ↦ postcomp_word_memLp hj _ f1 hf1 fun s0 _ ↦ hfL s0) fun j _ w1 ↦ word_memLp le_rfl w1 ![i] g1 fun r1 _ ↦ hgL r1
          have := mixedConstant_nonneg; have := liftSobolevNorm_nonneg 6 f1
          refine le_trans (L2_sum_le fun i _ ↦ (hs i).1) $ le_of_le_of_eq (sum_le_card_nsmul _ _ (63 * 5460 * 1365 * mixedConstant * liftSobolevNorm 6 f1 * liftSobolevNorm 6 g1) fun i _ ↦ le_trans (hs i).2 ?_) ?_
          · gcongr
            · apply liftSobolevNorm_nonneg
            · exact sum_nonneg fun _ _ ↦ liftSobolevNorm_nonneg _ _
            · interval_cases r0 <;> norm_num
            grw [sum_derivative_sobolev_le, postcomp_sobolevNorm_le 6 _ (hLc i) f1 hf1 fun j _ ↦ hfL j]
            exact le_trans (single_le_sum (fun j _ ↦ liftSobolevNorm_nonneg 5 $ fieldDerivative _ g1) $ mem_univ i) $ sum_derivative_sobolev_le g1
          simp [baseTransportConstant]; ring
        rw [← wws h7 $ V τ, mul_sum]
        refine sum_le_sum fun I _ ↦ ?_
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ((familyNorm_le_sum_norm _).trans $ (sum_le_card_nsmul _ _ _ fun a0 _ ↦ by
          have h := hbc a0.1.val a0.1.is_le a0.2 ru (W7 I)
          rwa [restrictOperator_comp, restrict_wordAtLevel] at h).trans ?_) (weight_pos hr' _).le
        rw [Finset.card_univ, card_baseWord_six, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (snr (by omega) ρ hr' u_tot) $ baseTransportConstant_nonneg) $ sum_nonneg fun _ _ ↦ norm_nonneg _) $ by norm_num).trans_eq $ by unfold sumNorm; ring
      have hbpr pr : weightedForcingSum ρ deg (basePr pr) ≤ 448 * bcs * weightedNorm 5 N ρ pr := by
        simp [basePr, deg, Mop, weightedForcingSum, Fintype.sum_sigma, weightedNorm, weight, ← sum_univ_eq_sum_range, mul_sum]
        gcongr with n0
        rw [mul_left_comm, blockNorm_wordSum pr $ by omega, mul_sum, mul_sum]
        gcongr with w0
        set u0 := wordAtLevel 6 n0 w0 (by omega) pr
        grw [familyNorm_le_sum_norm, Fintype.sum_sigma, sum_le_card_nsmul _ _ (64 * bcs * blockNorm (toJet u0) 5 0) ?_]
        · simp [blockNorm_eq_word_sizes, sumNorm_eq_size, u0]; linarith
        intro r0 _
        trans commutatorBlock KG0 (toJet u0) 0 r0
        · simp [commutatorBlock, coefficientSobolevOperator_word, toJet_word _ r0.is_le]
        grw [commutatorBlock_bound _ _ r0.is_le, commutatorConvolution_eq_sum]
        dsimp only [bcs]
        rw [mul_sum, sum_mul]
        refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) $ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono $ by have := r0.is_le; omega)
          fun _ _ _ ↦ mul_nonneg (mul_nonneg (by norm_num) $ boundLevel_nonneg KG0) $ blockNorm_nonneg _
        simp [coefficientBlock, blockNorm]
        have := r0.is_le; have := Finset.mem_range.1 hi
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mod_cast (choose_le_two_pow ..).trans $ pow_le_pow_right₀ one_le_two r0.is_le) $ boundLevel_nonneg KG0)
          (Finset.single_le_sum (f := levelNorm $ toJet u0) (fun _ _ ↦ levelNorm_nonneg _) $ Finset.mem_range.2 $ by omega)
          (levelNorm_nonneg _) (mul_nonneg (by norm_num) $ boundLevel_nonneg KG0)
      have : weightedForcingSum ρ deg (basePr p0) ≤ 448 * bcs * weightedNorm 6 N ρ p0 :=
        (hbpr p0).trans $ by unfold weightedNorm blockNorm weight; gcongr <;> simp [levelNorm_nonneg]
      have htp : weightedNorm 5 N ρ (Pg tr) ≤ 8*M_p*(5460*lowerProductConstant 3)*weightedNorm 6 N ρ u_tot*wV := by
        refine binary_le_of_smooth (fun pr : SobolevSpace (ord+1) × SobolevSpace (ord+1) ↦ weightedNorm 5 N ρ $ Pg $ transportBilinear hq2 Lc hLc pr.1 pr.2)
          (fun pr ↦ 8*M_p*(5460*lowerProductConstant 3)*weightedNorm 6 N ρ pr.1*weightedNorm 6 N ρ pr.2)
          ((continuous_block_sum (by omega) _).comp $ (map_continuous _).comp (transportBilinear hq2 Lc hLc).continuous₂)
          (((continuous_block_sum (by omega) _).fst'.const_mul _).fun_mul (continuous_block_sum (by omega) _).snd')
          (fun u1 v1 f1 g1 hu1 hv1 hf1 hg1 hfL hgL ↦ ?_) u_tot (V τ)
        dsimp only [Pg]
        unfold weightedNorm
        have hb1 := postcomp_smooth (velocityMap Lc) f1 hf1
        have ht1 := transport_lower_weighted_bound N ρ hr' _ g1 hb1 hg1 (fun j ↦ postcomp_word_memLp le_rfl _ f1 hf1 fun r0 _ ↦ hfL r0) hgL
        have hc5 l (hl : 1 ≤ l) (hn0 : l ≤ N) : coefficientBlock KG 5 l ≤ Rc^l*l !^2 :=
          le_trans (b := coefficientBlock KG 6 l) (by unfold coefficientBlock; gcongr <;> simp [boundLevel_nonneg, sum_nonneg]) $ hcoeff l hl hn0
        refine (pressure_unshifted_Hq_bound KG _ _ _ _ _ _ N (by omega) ρ Rc M_p hr' hRc hMp (hbase5 ft) hsmall hc5).trans ?_
        grw [le_of_eq_of_le (block_sum_eq_classical _ (by omega) _ (transportBilinear_ae hq2 Lc hLc u1 v1 f1 g1 hu1 hv1 hg1) (transportField_smooth _ hb1 hg1)) ht1,
          ← weightedDriftNorm_eq_classical 6 N _ ρ u1 f1 hu1 hf1, ← block_sum_eq_classical v1 _ g1 hv1 hg1, ← weightedNorm, ← weightedNorm, weightedDriftNorm_velocityMap_le 6 N ρ hr' Lc hLc]
        any_goals linarith [lowerProductConstant_nonneg 3, weightedNorm_nonneg 6 N ρ hr' v1]
      repeat grw [hwfs_add]
      simp only [hwfs_neg, linearCoefficient, quadraticCoefficient, lossCoefficient, lossConstant]
      obtain ⟨hl, hm, -⟩ := hcnn
      have hBE := (add_le_add (le_mul_of_one_le_left hb0 hma1) hE_le).trans_eq (mul_add _ _ _).symm
      linarith [mul_le_mul_of_nonneg_left hE_le (nonneg_of_mul_nonneg_left hl $ one_pos.trans_le hma1), mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE0 hE_le 2) (nonneg_of_mul_nonneg_left hm $ pow_pos (one_pos.trans_le hma1) 2), mul_le_mul_of_nonneg_left (mul_le_mul hBE hY_le hY0 $ (add_nonneg hb0 hE0).trans hBE) (by positivity : 0 ≤ (4+32*M_p)*pC*(ρ⁻¹+Rc)), hbpr (Pg tr), mul_le_mul_of_nonneg_left hw0_p0 $ weightedCoefficient_nonneg KG 6 N ρ hr', mul_le_mul_of_nonneg_left hw0_p0 hbcs_nn, mul_le_mul_of_nonneg_left htp hbcs_nn, mul_le_mul hsf' hf_u (weightedNorm_nonneg 6 N ρ hr' f0) $ sourceConstant_nonneg hBm hM0, mul_le_mul_of_nonneg_right (mul_le_mul htf' ((weightedNorm_add_le 6 N h7 ρ hr' (A.approximation.realization (ord+1) ft) (V τ)).trans $ add_le_add_left (hz_b _) _) (weightedNorm_nonneg 6 N ρ hr' u_tot) $ transportConstant_nonneg hBm hM0) hE0, mul_nonneg (mul_nonneg (by positivity : 0 ≤ pC*Rc+8*M_p*pC*ρ⁻¹) $ add_nonneg hb0 hE0) hY0]
    have hraw_sp : A.rawSource hq2 ft (V τ) = tr + f0 := correctionData_rawSource_split A hq2 ft (V τ)
    change word (F τ) (el_le (by omega) I a0) _ + _ + Mop (P0 (-Pg (A.rawSource hq2 ft $ V τ)) I a0) = _
    rw [word_of_value_eq (F τ) (-projectedSourceOperator KG A.κ A.direction A.coercivity A.coercivity_pos (A.metric_pos ft) (A.rawSource hq2 ft $ V τ)) (congrArg value $ A.source_restrict hq2 (by omega : q+2 ≤ q+4) ft (E τ)) _ (el_le hN I a0) _, hraw_sp]
    have hp_tel pr :
        extPr pr I a0 + basePr pr I a0 =
          P0 (coefficientSobolevOperator KG pr) I a0 - Mop (P0 pr I a0) :=
      sub_add_sub_cancel ..
    let Yt := transportBilinear le_rfl Lc hLc ru (W7 I)
    let Dop := wordOperator a0
    have hb_base : baseTr I a0 = Dop Yt - Tr τ (E1 I a0 $ E τ) :=
      congrArg₂ (· - ·) (wordAtLevel_value ..) (by
        rw [show E1 I a0 (E τ) = wordAtLevel 1 a0.1.val a0.2 (by omega) (W7 I) from value_injective $ by
          simp only [E1, W7, wordAtLevel_value, wordAtLevel_word]
          exact word_of_value_eq (E τ) (V τ) rfl _ _ _]
        exact (transportL2Bilinear_apply _ Lc _ _).trans $
          (sum_congr rfl fun i _ ↦ scalarProduct_of_value_eq _ hr3 (Lc i) _ (zPath τ) (rfl : value ru = value (zPath τ)) _).trans
          (transportL2Bilinear_apply hr3 Lc (zPath τ) _).symm)
    have he_ext : extTr I a0 = P0 tr I a0 - Dop Yt := Dop.map_sub (wordAtLevel 6 I.1.val I.2 (by omega) tr) Yt
    have hw_eq2 u0 : word u0 (el_le hN I a0) (energyWord I a0) = P0 u0 I a0 := rfl
    simp [Pg, tr, hw_eq2, projectedSourceOperator]
    linear_combination (norm := module) he_ext + hb_base - hp_tel (Pg f0) - hp_tel (Pg tr)
  let gS := gradientSpace A.κ A.direction
  let sgp r0 := liftOperator r0 (gradientProjection A.κ A.direction) $ by simp [gradientProjection_translation]
  let Lw i j := wordAtLevel (s := q+4) 2 (energyLength i j) (energyWord i j) (add_le_add_left (hw0 i j) 2)
  set taup := projIcc 0 T' hT'
  let Ew i j x := Lw i j (truncateOperator (q+4) $ E $ taup x)
  let ww i x := weight (Rt $ taup x) (deg i)
  let ww' i x := Rd / Rt (taup x) * deg i * ww i x
  let Qw i x := familyEnergy (Kop $ taup x) (value $ Ew i · x)
  let Fw i x := K.multiplier * familyNorm (H (taup x) i)
  have he_w i j x : value (Ew i j x) = P0 (e $ taup x) i j :=
    (wordAtLevel_value ..).trans $ word_of_value_eq _ (e $ taup x) rfl (el_le (by omega) i j) (el_le hN i j) _
  have hV_c i j := (valueOperator 2).continuous.comp $ (Lw i j).continuous.comp $ (truncateOperator $ q+4).continuous.comp $ extendPath_continuous T' hT' E
  have hQ_c i : Continuous $ Qw i := continuous_finsetSum _ fun j _ ↦ ((Kop.continuous.comp continuous_projIcc).clm_apply $ hV_c i j).inner $ hV_c i j
  let Z ε u := ∑ i, ww i u * √(Qw i u + ε)
  let Ψ ε u := ∑ i, ((ww i u * g u + ww' i u) * √(Qw i u + ε) + ww i u * Fw i u)
  have hz : Continuous Z.uncurry := by simp only [Z, ww, weight]; fun_prop
  have hpsi : Continuous Ψ.uncurry := by
    have : Continuous p := Continuous.neg $ Continuous.clm_apply (continuous_iff_continuousAt.2 fun _ ↦ pressureSobolev_continuousAt _ _ _ _ _ $ ((A.metric.continuous ord).comp f.continuous).continuousAt) $ by unfold Data.rawSource; fun_prop
    have : Continuous fun τ ↦ (A.metric.coefficient $ f τ).operator := A.metric_continuous.comp f.continuous
    simp only [Ψ, ww', ww, weight, Fw, familyNorm, familySquaredNorm, g, extendPath]; fun_prop (disch := exact fun _ ↦ (hrad _).ne')
  have hX_eq x : ∑ i, ww i x * √(Qw i x) = extendPath hT' X x := by
    simp only [Qw, he_w]
    rfl
  have halg x : Ψ 0 x = g x * extendPath hT' X x + Rd / Rt (taup x) * Y (taup x) + K.multiplier * weightedForcingSum (Rt $ taup x) deg (H $ taup x) := by
    simp only [Ψ, ← hX_eq, Y, familyMetricNorm, Qw, he_w, add_zero, weightedForcingSum, mul_sum, ← sum_add_distrib, ww', Fw, ww]
    exact sum_congr rfl fun i _ ↦ by ring
  have hdn := G.drift_nonneg
  rw [← projIcc_val hT' t]
  refine (image_le_of_liminf_slope_right_lt_deriv_boundary (extendPath_continuous _ _ X).continuousOn (fun s hs r0 hr0 ↦ ((((hpsi.uncurry_left 0).integral_hasStrictDerivAt s s).hasDerivAt.hasDerivWithinAt.liminf_right_slope_le hr0).and_eventually $ inter_mem (Icc_mem_nhdsGT_of_mem hs) self_mem_nhdsWithin).mono fun t0 ⟨hys, ht0, hst⟩ ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ $ inv_nonneg.2 $ sub_nonneg.2 $ le_of_lt hst) hys) ?_ (fun _ ↦ (hasDerivAt_const_mul $ 3*B.growthCoefficient).exp.const_mul $ 2*G.residual) (fun r hr' hXF ↦ ?_) t.2).trans $ le_trans (by gcongr; exact t.2.2.trans hTS) $ B.small q hq
  · simp [extendPath, X, he0, energyNorm, weightedMetricSum, familyMetricNorm, familyEnergy]; positivity
  · obtain ⟨hg0, hg1, hk⟩ := K.constants_nonneg _ G.B0_nonneg
    obtain ⟨hl, hm, hd⟩ := hcnn
    grw [halg, hM_le]
    simp only [g, extendPath, taup, projIcc_of_mem hT' $ Ico_subset_Icc_self hr'] at hXF ⊢
    set taur : EvolutionInterval T' := ⟨r, Ico_subset_Icc_self hr'⟩
    let k := K.multiplier
    let C := B.growthCoefficient
    have hC' := B.growth_bound q hq
    have := mul_nonneg hk $ sourceConstant_nonneg G.B_nonneg $ le_trans zero_le_one G.M_one_le
    have := mul_nonneg hk hl; have := mul_nonneg hk hm; have := mul_nonneg hk hd
    dsimp only [combinedConstant, energyConstant] at hC'
    have hR := hrad taur
    have hXd : X taur ≤ B.delta/2 := hXF ▸ le_trans (by gcongr; exact hr'.2.le.trans hTS) (B.small q hq)
    have hRc : G.Rc ≤ (Rt taur)⁻¹ * 1 := (le_inv_mul_iff₀ hR).2 $ (mul_le_mul_of_nonneg_right (B.radius_bounds _).2 G.Rc_nonneg).trans $ B.scale q hq
    simp only [FM, Rd]
    linear_combination
      mul_le_mul_of_nonneg_right (by linarith : k * sourceConstant G.B G.M ≤ C) hr.le +
      mul_le_mul_of_nonneg_right (by linarith : K.growth0 G.B0 + k * cL ≤ C) (hX_nn taur) +
      mul_le_mul_of_nonneg_right (by linarith : K.growth1 + k * cQ ≤ C) (sq_nonneg $ X taur) +
      mul_le_mul_of_nonneg_right (by linarith : k * lossCoefficient G.M K.c ≤ C) (mul_nonneg (mul_nonneg (add_nonneg (inv_nonneg.2 hR.le) G.Rc_nonneg) $ add_nonneg hdn $ hX_nn taur) $ hY_nn taur) +
      mul_le_mul_of_nonneg_left (hXd.trans $ by linarith [B.delta_le_one] : X taur ≤ 1) (mul_nonneg hCp.le $ hX_nn taur) +
      mul_le_mul_of_nonneg_right hRc (mul_nonneg (mul_nonneg hCp.le $ add_nonneg hdn $ hX_nn taur) $ hY_nn taur) +
      mul_le_mul_of_nonneg_right (hXd.trans $ half_le_self B.delta_pos.le) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCp.le) $ inv_nonneg.2 hR.le) $ hY_nn taur) +
      mul_lt_mul_of_pos_left (by linarith [one_le_exp $ mul_nonneg (mul_nonneg zero_le_three hCp.le) hr'.1] : 1 < 2 * exp (3*C*r)) (mul_pos hCp hr) + 2 * C * hXF
  have hsub := Ioo_subset_Ioo hs.1 ht0.2
  have hreg i δ (hdel : 0 < δ) x (hx : x ∈ Ioo s t0) : ∃ d,
      HasDerivAt (fun r ↦ √(Qw i r + δ)) d x ∧ d ≤ g x * √(Qw i x + δ) + Fw i x := by
      replace hx := hsub hx
      let taux := taup x
      have := sobolevEmbeddingConstant_nonneg 6; have := G.B0_nonneg; have := hX_nn taux
      let vB : ℝ≥0 := ⟨sobolevEmbeddingConstant 6 * (G.B0 + ma * X taux), by positivity⟩
      let ft := f taux
      have hco := K.operator_coercive ft
      have hrho := hrad taux
      let v j := value $ Ew i j x
      let E0 := √(Qw i x + δ) / K.c
      have := (mul_nonneg (sq_nonneg _) $ familySquaredNorm_nonneg _).trans $ familyEnergy_coercive _ v _ hco
      have hN0 : familyNorm v ≤ E0 := (le_div_iff₀' K.c_pos).2 $ (familyMetricNorm_lower _ _ _ hco).trans $ sqrt_le_sqrt $ le_add_of_nonneg_right hdel.le
      have hKd : HasDerivAt (Kop ∘ taup) _ x := (K.hasDeriv x $ Ioo_subset_Ioo_right hTS hx).congr_of_eventuallyEq $ eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun r hr ↦ by simp [extendPath, taup, projIcc_of_mem, hr.1.le, hr.2.le, hr.2.le.trans hTS]; rfl
      have hpar j := metric_parabolic_energy B ft (v := (value $ Ew i j ·)) (d := ν • arrayLaplacian (Ew i j x) + F0 (F $ taup x) i j)
        (forcing := H taux i j) (p := P0 (p taux) i j) hnu.le hKd rfl
        (by
          have h := viscous_mild_block_hasDerivAt le_rfl (Lw i j) (fun v u ↦ value_injective $ by simp [Lw, wordAtLevel_value]; rfl) ν hnu T' hT' 0 F E hsol x hx
          simp [Ew, taup, F0, energyValues, wordOperator, arrayOperator, word, projIcc_of_mem hT' $ Ioo_subset_Icc_self hx, extendPath, laplacianEvaluation_apply, arrayLaplacian, Lw, wordAtLevel_value] at h ⊢
          exact h)
        (by dsimp [H, E1, Tr, ft]; abel!) rfl
        (gS.starProjection_apply_eq_zero_iff.mp $ congrArg (value ∘ Lw i j ∘ truncateOperator _) (value_injective $ gS.starProjection_apply_eq_zero_iff.mpr $ he _ : sgp _ (E taux) = 0))
        (gS.starProjection_eq_self_iff.mp $ congrArg (P0 · i j) (value_injective $ gS.starProjection_eq_self_iff.mpr $ A.pressure_mem_gradient hq2 ft $ V _ : sgp _ (p taux) = p taux))
        (metric_transport_bound hr3 A.κ A.direction (zPath taux) (E1 i j $ E taux) (K.symmetric ft)
          ((divergenceFreeSpace _ _).add_mem (A.approximation.value_eq _ _ ▸ B.divergence _ : value (A.approximation.realization (ord+1) ft) ∈ _) $ he taux)
          vB (by
            filter_upwards [value_ae_bound (by norm_num : 3 ≤ 6) $ restrictOperator (by omega) (zPath taux)] with y hy
            exact hy.trans $ mul_le_mul_of_nonneg_left ((norm_le_sumNorm _).trans $ (snr _ _ hrho _).trans $ (weightedNorm_add_le 6 N hN _ hrho _ _).trans $ add_le_add ((weightedNorm_truncate 6 N hN _ _).trans_le $ G.background ft) $ weighted_block_metric_lower N hN _ (weight_pos hrho · |>.le) _ _ _ K.c_pos hco) $ sobolevEmbeddingConstant_nonneg 6))
      dsimp only [Qw, Fw, familyEnergy]
      choose D hD hD' using hpar
      refine ⟨_, ((HasDerivAt.fun_sum fun j _ ↦ hD j).add_const _).sqrt $ by positivity, ?_⟩
      rw [div_le_iff₀ $ by positivity]
      have := K.first_le ft; have := K.first_nonneg; have := K.time_nonneg; have := K.bound_nonneg; have := sqrt_nonneg (familySquaredNorm v)
      calc
        _ ≤ ∑ j, _ := sum_le_sum fun j _ ↦ hD' j
        _ ≤ (K.time + 2 * (1 / 2 * K.first * ((1 + 1) * (sobolevEmbeddingConstant 6 * (G.B0 + ma * X taux)))) + 2 * 1 * (2 * K.first ^ 2 / K.c ^ 2)) * E0 ^ 2 + 2 * K.bound * (E0 * familyNorm (H taux i)) := by
          simp only [sum_add_distrib, ← mul_sum]
          rw [← familySquaredNorm, ← familyNorm_sq]
          gcongr
          exacts [K.time_le _, A.scale_bound, A.direction_bound, le_rfl, le_trans (coefficientOperator_norm_le ..) (K.bound_le _), (sum_mul_le_sqrt_mul_sqrt ..).trans $ mul_le_mul_of_nonneg_right hN0 $ sqrt_nonneg _]
        _ = _ := by
          dsimp [g, extendPath, MetricBudget.multiplier, E0, Qw, familyEnergy, taux, taup, MetricBudget.growth0, MetricBudget.growth1, growthBudgetBase, growthBudgetSlope]
          field_simp
          ring
  have hwd i u (hu : u ∈ Ioo s t0) : HasDerivAt (ww i) (ww' i u) u := by
    have := hrad (taup u)
    rcases i with ⟨⟨_ | n, _⟩, _⟩
    all_goals refine ((((((hasDerivAt_id u).const_mul _).const_sub _).congr_of_eventuallyEq $ eventually_of_mem (isOpen_Ioo.mem_nhds $ hsub hu) fun r hr ↦
      (congrArg (B.radius ∘ f) $ projIcc_of_mem hT' $ Ioo_subset_Icc_self hr).trans $ B.radius_eq q hq _).pow _).div_const _).congr_deriv ?_; simp [deg, ww', ww, weight, pow_succ, Rd, G]
    field_simp
    rw [mul_comm]
    rfl
  choose! d hd hd' using hreg
  have heps ε (he' : 0 < ε) : Z ε t0 - Z ε s ≤ ∫ u in s..t0, Ψ ε u :=
    sub_le_integral_of_hasDeriv_right_of_le (le_of_lt hst) (hz.uncurry_left ε).continuousOn
      (fun u hu ↦ (HasDerivAt.fun_sum fun i _ ↦ (hwd i u hu).fun_mul $ hd i ε he' u hu).hasDerivWithinAt)
      (hpsi.uncurry_left ε).integrableOn_Icc fun u hu ↦ sum_le_sum fun i _ ↦ by linarith [mul_le_mul_of_nonneg_left (hd' i ε he' u hu) (weight_pos (hrad $ taup u) (deg i)).le]
  simpa [Z, hX_eq] using (isClosed_le ((hz.uncurry_right t0).sub $ hz.uncurry_right s) $
    continuous_parametric_intervalIntegral_of_continuous' hpsi s t0).closure_subset_iff.2 heps (by simp : (0 : ℝ) ∈ closure (Ioi 0))

abbrev Solves (A : Data T) h q hq (u : SobPath T $ q+1) :=
  ∀ t (ht : t ∈ Ioo 0 T), HasDerivAt (value $ extendPath h u ·)
    (value $ (A.coefficients hq).apply ⟨t, Ioo_subset_Icc_self ht⟩ $ u ⟨t, Ioo_subset_Icc_self ht⟩) t

open EulerParabolicContinuation in
theorem finite_exists q hq :
    ∃ e : IccPath T (SobolevSpace $ q+1),
      e ⟨0, le_rfl, hT.le⟩ = 0 ∧
      (∀ t, value (e t) ∈ divergenceFreeSpace A.κ A.direction) ∧
      (∀ P (_ : P ≤ q-4) hP t,
        energyNorm P hP (B.radius t) (B.metric.operatorPath t) (e t) ≤ B.delta/2) ∧
      Solves A hT.le q hq e := by
  let nuSeq (n : ℕ) : ℝ := 1 / (n + 1)
  have hnu_pos n : 0 < nuSeq n := one_div_pos_of_nat
  have hnu_le n : nuSeq n ≤ 1 := div_le_one_of_le₀ (by simp) $ by positivity
  have hnu_lim : Tendsto nuSeq atTop $ 𝓝 0 := tendsto_one_div_add_atTop_nhds_zero_nat
  let K := B.metric
  have hq' := le_trans hq q.le_succ
  have h0 := half_pos B.radius_pos
  have := B.delta_pos
  have ha := le_trans zero_le_one $ metricAmplification_one_le K.c_pos
  let w n := metricAmplification K.c * (B.delta/2) * (B.initialRadius/2)⁻¹ ^ n * ↑n ! ^ 2
  let M := ∑ n ∈ range (q-3), w n
  have hM : 0 ≤ M := by positivity
  have capp p hp R0 (hR0 : 0 ≤ R0) : ∃ C ≥ 0, ∀ t e0, ‖truncateOperator p e0‖ ≤ R0 →
      ‖(A.coefficients hp).apply t e0‖ ≤ C * (1 + norm e0) := by
    let Ck := A.coefficients hp
    have hs := sobolevProductConstant_nonneg p
    let Bk := ∑ i, ‖(A.quadratic i).operatorPath p‖ * (sobolevProductConstant p * R0 * R0)
    refine ⟨norm Ck.projection * (norm Ck.forcing + norm Ck.linear + 4*sobolevProductConstant p*R0 + Bk), by positivity, fun t e0 he0 ↦ ((norm_neg _).trans_le $
      le_of_opNorm_le_of_le _ (norm_coe_le_norm _ t) $ norm_add_le_of_le (norm_add_le_of_le (norm_coe_le_norm _ t) $
        le_of_opNorm_le_of_le _ (norm_coe_le_norm _ t) le_rfl) $ norm_add_le_of_le
        (le_of_eq_of_le (congrArg norm (transportBilinear_apply ..)) $ (norm_sum_le_of_le _ fun i _ ↦ (productHq_norm ..).trans $
          mul_le_mul (mul_le_mul_of_nonneg_left he0 hs) (derivativeOperator_bound ..) (norm_nonneg _) $ by positivity).trans_eq $ Fin.sum_const ..)
        ((congrArg norm (algebraicBilinear_apply ..)).trans_le $
        norm_sum_le_of_le _ fun i _ ↦ le_of_opNorm_le_of_le _ (norm_coe_le_norm _ t) $ (productHq_norm hp _ (coordinate_norm_le 3 i) ..).trans $ by gcongr <;> exact he0 : _ ≤ Bk)).trans $ sub_nonneg.1 $ by simp only [Ck]; ring_nf; positivity⟩
  let lower {S} E := iccMap S (restrictOperator (by omega : q+2 ≤ q+5)) E
  have hall n : ∃ u, IsMild _ _ (hnu_pos n) T hT.le 0 (sourcePath (A.coefficients hq') (.id _) u) u ∧ norm u ≤ M ∧
      (∀ t, value (u t) ∈ divergenceFreeSpace A.κ A.direction) ∧
      ∀ t, energyNorm (q-4) (by omega) (B.radius t) (K.operatorPath t) (u t) ≤ B.delta/2 := by
    let ν := nuSeq n; have hnu := hnu_pos n
    let C4 := A.coefficients (by omega : 6 ≤ q+4)
    have mr {q0 p0} hq0 hqp {T0 hT0} hTS0 {u0}
        (hsol0 : IsMild p0 ν hnu T0 hT0 0 (sourcePath (A.coefficients (by omega : 6 ≤ p0)) (timeInclusion hTS0) u0) u0) :
        IsMild q0 ν hnu T0 hT0 0 (sourcePath (A.coefficients hq0) (timeInclusion hTS0) $ iccMap T0 (restrictOperator $ succ_le_succ hqp) u0)
          (iccMap T0 (restrictOperator $ succ_le_succ hqp) u0) := fun t ↦ by
      change restrictOperator _ (u0 t) = _
      simp only [hsol0 t, map_zero, zero_add]
      rw [← intervalIntegral_comp_comm _ $ heat_convolution_integrable p0 ν hnu T0 hT0 _ t]
      refine integral_congr fun r _ ↦ value_injective ?_
      unfold heatKernel; split_ifs
      · simp
        erw [heatGain_value, heatGain_value]
        rw [← value_restrictOperator hqp]
        exact congrArg _ $ congrArg _ $ A.source_restrict ..
      simp
    have cmdf {T0 hT0} hTS0 {e0}
        (hsol0 : IsMild _ ν hnu T0 hT0 0 (sourcePath C4 (timeInclusion hTS0) e0) e0) t :
        value (e0 t) ∈ divergenceFreeSpace A.κ A.direction := by
      rw [divergenceFreeSpace, ← Submodule.starProjection_apply_eq_zero_iff]
      have h r s x : gradientProjection A.κ A.direction (value $ heatKernel _ ν hnu r $ C4.apply s x) = 0 := by
        unfold heatKernel; split_ifs
        erw [heatGain_value, cylinderHeat_commute _ fun a f ↦ (gradientProjection_translation _ _ a f).symm, map_neg, projectedSource_gradient_zero, neg_zero, map_zero]
        exact map_zero _
      rw [hsol0, map_zero, zero_add]
      exact ((intervalIntegral_comp_comm ((gradientProjection _ _).comp $ valueOperator _)
        $ heat_convolution_integrable _ ν hnu T0 hT0 _ t).symm.trans
          $ (integral_congr fun r _ ↦ h r _ _).trans integral_zero)
    have hnorm {S hS} {hTS : S ≤ T} {E} hsol : ‖lower E‖ ≤ M :=
      (norm_le _ hM).2 fun t ↦ (pi_norm_le_iff_of_nonneg hM).2 fun w0 ↦ by
        have hdeltarho := (B.radius_bounds $ timeInclusion hTS t).1
        let n0 := w0.1.val - 6
        have := w0.1.isLt
        have h1 := single_le_sum (fun v _ ↦ norm_nonneg $ (toJet $ lower E t).word v) $ mem_univ w0.2
        rw [toJet_word _ (by omega) w0.2, ← levelNorm_eq_words] at h1
        have h2 := single_le_sum (fun r _ ↦ (levelNorm_nonneg $ toJet $ lower E t : 0 ≤ levelNorm _ (n0+r)))
          (mem_range.mpr $ by omega : w0.1.val-n0 ∈ range 7)
        rw [add_sub_of_le $ sub_le _ _] at h2
        refine (h1.trans h2).trans $ (FieldTower.block_le_weighted (by omega) h0 $ (weightedNorm_le _ le_rfl h0.le hdeltarho).trans $ (weighted_block_metric_lower _ (by omega) _ (weight_pos (h0.trans_le hdeltarho) · |>.le) _ _ _ K.c_pos $ K.operator_coercive _).trans $
          mul_le_mul_of_nonneg_left (hb_est B hq (hnu_le n) hS hsol (cmdf hTS hsol) t) ha).trans ?_
        refine single_le_sum (f := w) (fun i _ ↦ ?_) $ mem_range.2 ?_ <;> first | positivity | omega
    have h_ladder k0 : ∃ R ≥ 0, ∀ {T0 hT0 hTS0} u0,
        IsMild _ ν hnu T0 hT0 0 (sourcePath (A.coefficients (by omega : 6 ≤ q+1+k0)) (timeInclusion hTS0) u0) u0 →
        ‖iccMap T0 (restrictOperator (by omega : q+2 ≤ _)) u0‖ ≤ M → norm u0 ≤ R := by
      induction k0
      exact ⟨M, hM, fun _ _ ↦ id⟩
      rename_i k0 ih
      obtain ⟨R0, hR0, hcap0⟩ := ih
      obtain ⟨C0, hC0, hF0⟩ := capp (q+1+(k0+1)) (by omega) R0 hR0
      have hb_dom (a0 : ℕ) : ∀ᵐ r ∂volume.restrict (Ioc 0 T), ‖parabolicKernelBound ν r * C0 * exp (-a0*r)‖ ≤ ‖parabolicKernelBound ν r * C0‖ :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ (norm_mul_le _ _).trans $ mul_le_of_le_one_right (norm_nonneg _) $ by simpa using mul_nonneg a0.cast_nonneg hr.1.le
      have hpi := ((parabolicKernelBound_integrable ν T hT.le).mul_const C0).norm
      obtain ⟨a0, hmass⟩ := ((tendsto_integral_of_dominated_convergence _ (fun _ ↦ by unfold parabolicKernelBound; fun_prop) hpi hb_dom $ ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
        simpa using (tendsto_exp_neg_atTop_nhds_zero.comp $ tendsto_natCast_atTop_atTop.atTop_mul_const hr.1).const_mul $ parabolicKernelBound ν r * C0).eventually_lt_const $ (MeasureTheory.integral_zero _ _).trans_lt one_half_pos).exists
      have hki := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 $ hpi.mono' (by unfold parabolicKernelBound; fun_prop) $ hb_dom a0
      refine ⟨2 * exp (a0*T), by positivity, fun {T0 hT0 hTS0} u0 hsol0 hu0 ↦ ?_⟩
      let U0 : IccPath T0 ℝ := ⟨fun t ↦ exp (a0*(T-t)) * (1 + ‖u0 t‖), by fun_prop⟩
      have hU0 t : exp (a0*(T-t.val)) * (1 + ‖u0 t‖) ≤ exp (a0*T) + norm U0/2 := by
        rw [hsol0 t, map_zero, zero_add, mul_add, mul_one, ← norm_smul_of_nonneg (exp_nonneg _), ← intervalIntegral.integral_smul]
        refine add_le_add (by gcongr; linarith [t.2.1]) $ (intervalIntegral.norm_integral_le_of_norm_le t.2.1 (ae_of_all _ fun r hr ↦ ?_) $
          (hki.mono_set $ uIcc_subset_uIcc_left $ mem_uIcc_of_le t.2.1 $ t.2.2.trans hTS0).mul_const (norm U0)).trans ?_
        · have hrt : t - r ∈ EvolutionInterval T0 := ⟨sub_nonneg.2 hr.2, by linarith [hr.1, t.2.2]⟩
          rw [norm_smul_of_nonneg (exp_nonneg _)]
          calc _ ≤ _ := mul_le_mul_of_nonneg_left ((heatKernel_bound _ ν hnu r hr.1 _).trans $
                mul_le_mul_of_nonneg_left (hF0 _ _ $ (norm_coe_le_norm _ _).trans $ hcap0 (iccMap T0 (restrictOperator _) u0) (mr (by omega) (q+1+k0).le_succ _ hsol0) hu0)
                  (parabolicKernelBound_nonneg ν r hr.1)) (exp_nonneg _)
            _ = parabolicKernelBound ν r * C0 * exp (-a0*r) * (exp (a0*(T-(t-r))) * (1 + ‖u0 ⟨t-r, hrt⟩‖)) := by
              rw [projIcc_of_mem hT0 hrt, show a0*(T-t.val) = -a0*r + a0*(T-(t.val-r)) by ring, exp_add]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left ((le_norm_self _).trans $ U0.norm_coe_le_norm ⟨t-r, hrt⟩) $ by have := parabolicKernelBound_nonneg ν r hr.1; positivity
        · rw [intervalIntegral.integral_mul_const]
          nlinarith [le_trans (le_of_le_of_eq (integral_mono_interval le_rfl t.2.1 (le_trans t.2.2 hTS0) (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by have := parabolicKernelBound_nonneg ν r hr.1; positivity) hki) $
            integral_of_le hT.le) hmass.le, norm_nonneg U0]
      refine (norm_le _ $ by positivity).2 fun t ↦ ?_
      have := (norm_le _ $ by positivity).2 fun s ↦ le_of_eq_of_le (norm_of_nonneg (by change 0 ≤ rexp _ * _; positivity : 0 ≤ U0 s)) $ hU0 s
      nlinarith [hU0 t, one_le_exp $ mul_nonneg a0.cast_nonneg $ sub_nonneg.2 $ le_trans t.2.2 hTS0, norm_nonneg (u0 t)]
    obtain ⟨R, hR, hcap⟩ := h_ladder 3
    obtain ⟨C', hC', hF'⟩ := capp (q+4) (by omega) (R+1) (by positivity)
    let bB := C' * (R+2)
    let bL := norm C4.projection * (norm C4.linear + 2*norm C4.quadratic*(R+1))
    have hev_lt c : ∀ᶠ T0 in 𝓝[≥] 0, (T0 + 2 * parabolicConstant ν * √T0) * c < 1 :=
      (Continuous.continuousWithinAt $ by fun_prop).eventually_lt_const $ by simp
    obtain ⟨eps0, heps0, hsub0⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 $ (hev_lt bB).and $ hev_lt bL
    have hind (m : ℕ) : ∃ a0 ha0 haT0, min (m*eps0) T ≤ a0 ∧
        ∃ E0 : SobPath a0 _, IsMild _ ν hnu a0 ha0 0 (sourcePath C4 (timeInclusion haT0) E0) E0 := by
      induction m
      exact ⟨0, le_rfl, le_of_lt hT, by simp, 0, fun t ↦ by simp [le_antisymm t.2.2 t.2.1]⟩
      rename_i ih
      obtain ⟨a0, ha0, haT0, hgrid, E0, hsolu⟩ := ih
      let b0 := min eps0 $ T - a0
      have hb0 : 0 ≤ b0 := le_min heps0.le $ sub_nonneg.mpr haT0
      have habT : a0 + b0 ≤ T := le_sub_iff_add_le'.1 $ min_le_right _ _
      have hab := add_nonneg ha0 hb0
      let tw : IccPath b0 _ := (EulerTimeIntervalRestriction.tailInclusion T ha0).comp $ timeInclusion $ min_le_right _ _
      obtain ⟨hb', hl'⟩ := hsub0 ⟨hb0, min_le_left _ _⟩
      have hk : kernelMass b0 _ = _ := parabolicKernelBound_integral ν b0 hb0
      obtain ⟨v, _, hsolv⟩ := exists_mild_solution b0 hb0 _ _
        (heatKernel_joint_continuous _ ν hnu) (parabolicKernelBound_integrable ν b0 hb0)
        (parabolicKernelBound_nonneg ν · ·.1) (heatKernel_bound _ ν hnu · ·.1)
        (freeHeatPath _ ν b0 $ E0 ⟨a0, ha0, le_rfl⟩) _ (C4.comp tw).continuous (R+1) bB bL (by positivity) (by positivity) (by positivity)
        (fun t u1 hu1 ↦ le_trans (hF' _ _ $ le_trans (truncateOperator_bound _) hu1) $ mul_le_mul_of_nonneg_left (by linarith) hC')
        (fun t u1 v1 hu1 hv1 ↦ by
          let s := tw t
          rw [show (C4.comp tw).apply t u1 - (C4.comp tw).apply t v1 = -C4.projection s (C4.linear s (u1-v1) + C4.quadratic s (u1-v1) u1 + C4.quadratic s v1 (u1-v1)) by unfold Coefficients.comp Coefficients.apply source; simp [s]; abel, norm_neg]
          exact (le_of_opNorm_le_of_le _ (norm_coe_le_norm _ s) $ norm_add_le_of_le (norm_add_le_of_le
            (le_of_opNorm_le_of_le _ (norm_coe_le_norm _ s) le_rfl) $ le_of_opNorm₂_le_of_le _ (norm_coe_le_norm _ s) le_rfl hu1) $
              le_of_opNorm₂_le_of_le _ (norm_coe_le_norm _ s) hv1 le_rfl).trans_eq $ by dsimp only [bL]; ring)
        (add_le_add (((norm_le _ $ norm_nonneg _).2 fun _ ↦ heatOperator_bound ..).trans $ (norm_coe_le_norm _ _).trans $ hcap E0 hsolu $ hnorm hsolu) $ hk ▸ hb'.le) $ hk ▸ hl'
      let fg := sourcePath C4 (timeInclusion habT) $ gluePath a0 b0 ha0 hb0 E0 v ((hsolv _).trans $ by simp [freeHeatPath]).symm
      let f1 := sourcePath C4 (timeInclusion haT0) E0
      let f2 := sourcePath C4 tw v
      have hul := (gained_mild_iff (f := f1)).mp hsolu
      have hfg r : fg r = C4.apply (timeInclusion habT r) (glueFunction ha0 hb0 E0 v r) := rfl
      have hf_l s (hs : s ∈ Icc 0 a0) : duhamel ν a0 ha0 f1 s = duhamel ν (a0+b0) hab fg s :=
        integral_congr fun r hr ↦ by
          have hr' := uIcc_subset_Icc ⟨le_rfl, ha0⟩ hs hr
          congr 1; unfold extendPath
          rw [projIcc_of_mem ha0 hr', projIcc_of_mem hab ⟨hr'.1, by linarith [hr'.2]⟩, hfg, glueFunction, ite_eq_left hr'.2, extendPath, projIcc_of_mem ha0 hr']; rfl
      have hF2 r (hr : r ∈ Ioc 0 b0) : extendPath hab fg (a0+r) = extendPath hb0 f2 r := by
        have hr' := Ioc_subset_Icc_self hr
        unfold extendPath
        rw [projIcc_of_mem hb0 hr', projIcc_of_mem hab ⟨by linarith [hr.1], by linarith [hr.2]⟩, hfg, glueFunction, ite_eq_right (not_le.2 $ by linarith [hr.1]), add_sub_cancel_left, extendPath, projIcc_of_mem hb0 hr']; rfl
      refine ⟨a0+b0, hab, habT, by clear * - hgrid heps0; grind, _, (gained_mild_iff (f := fg)).mpr fun t ↦ ?_⟩
      dsimp only [gluePath, glueFunction, ContinuousMap.coe_mk]
      split_ifs with hta
      rw [extendPath, projIcc_of_mem ha0 ⟨t.2.1, hta⟩, hul, hf_l _ ⟨t.2.1, hta⟩]
      · have hr : t - a0 ∈ Icc 0 b0 := ⟨by linarith [not_le.1 hta], by linarith [t.2.2]⟩
        have hc := shiftedHeat_continuous ν _ hab fg t
        rw [extendPath, projIcc_of_mem hb0 hr, (gained_mild_iff (f := f2)).mp hsolv, hul, hf_l a0 ⟨ha0, le_rfl⟩]
        simp only [map_zero, zero_add, duhamel]
        rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 a0) $ hc.intervalIntegrable a0 t, ← intervalIntegral_comp_comm _ $ (shiftedHeat_continuous ν _ _ fg a0).intervalIntegrable 0 a0]
        congr 1
        exact integral_congr fun s hs ↦ by
            simp only [heatFlow, heatOperator_semigroup]
            rw [← toNNReal_add (by nlinarith [hr.1]) $ by nlinarith [(uIcc_of_le ha0 ▸ hs).2]]; ring_nf
        simpa [sub_sub] using ((integral_comp_add_left (fun s ↦ heatFlow _ ν (t-s) $ extendPath _ fg s) a0).symm.trans $ integral_congr_ae $ .of_forall fun r hr' ↦ congrArg _ $ hF2 r $ Ioc_subset_Ioc_right hr.2 (uIoc_of_le hr.1 ▸ hr')).symm
    obtain ⟨a0, ha0, haT0, hgrid, E, hsol⟩ := hind ⌈T / eps0⌉₊
    obtain rfl : T = a0 := le_antisymm (by simpa [min_eq_right $ (div_le_iff₀ heps0).mp $ le_ceil _] using hgrid) haT0
    exact ⟨lower E, mr hq' (by omega) le_rfl hsol, hnorm hsol, cmdf le_rfl hsol, hb_est B hq (hnu_le n) _ hsol $ cmdf le_rfl hsol⟩
  choose u hsol hu hd henergy using hall
  have hi n : u n ⟨0, le_rfl, hT.le⟩ = 0 := (hsol n _).trans $ by simp
  have vmhd n := viscous_mild_block_hasDerivAt (by omega) (.id ℝ _) (by simp) _ _ _ _ 0 _ _ $ hsol n
  obtain ⟨C, hC, hdvb⟩ := dvb B hq' M hM
  obtain ⟨e, hconv⟩ := cauchySeq_tendsto_of_complete (cauchy_restrict_of_value (lt_add_one _) T M u hu $ by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 $ squeeze_zero (fun _ ↦ dist_nonneg) ?_ (by simpa using (cauchySeq_iff_tendsto_dist_atTop_0.1 hnu_lim.cauchySeq).const_mul C)
    rintro ⟨m, n⟩; rw [dist_eq_norm, Real.dist_eq]
    exact (norm_le _ $ by positivity).mpr fun t ↦
      hdvb (hnu_pos m).le (hnu_le m) _ _ (hu m) (hu n) ((hi m).trans (hi n).symm)
        (fun r hr ↦ (vmhd m r hr).sub $ vmhd n r hr) (hd m) (hd n) t)
  refine ⟨e, tendsto_nhds_unique (hconv.eval_const _) $ tendsto_const_nhds.congr fun n ↦ ((congrArg (truncateOperator _) $ hi n).trans $ map_zero _).symm, fun t ↦ (gradientSpace _ _).isClosed_orthogonal.mem_of_tendsto ((valueOperator _).continuous.continuousAt.tendsto.comp $ hconv.eval_const t) $ .of_forall (hd · t), fun P hPN hP t ↦ ?_, fun t ht ↦ ?_⟩
  · refine le_of_tendsto' ((show Continuous (energyNorm P hP _ _) by unfold energyNorm weightedMetricSum familyMetricNorm familyEnergy; fun_prop).continuousAt.tendsto.comp $ hconv.eval_const t) fun n ↦ le_trans ?_ $ henergy n t
    unfold energyNorm weightedMetricSum
    exact sum_le_sum_of_injOn (Sigma.map (Fin.castLE $ succ_le_succ hPN) fun _ ↦ id) ((Fin.castLE_injective $ succ_le_succ hPN).sigma_map fun _ ↦ Function.injective_id).injOn (subset_univ _) (fun I _ ↦ le_rfl) fun I _ _ ↦ mul_nonneg (weight_pos ((B.spatial q hq).radius_pos t) _).le $ sqrt_nonneg _
  · generalize hC : A.coefficients hq = C0
    let L := iccMap T $ laplacianEvaluation (q+2) $ by omega
    let f n := nuSeq n • L (u n) + iccMap T (valueOperator _) (sourcePath C0 (.id _) $ iccMap T (restrictOperator $ le_succ _) $ u n)
    have hU := (iccMap T $ valueOperator _).continuous.continuousAt.tendsto.comp hconv
    refine (hasDerivAt_of_integral_equation T _ _ _ (fun s ↦ tendsto_nhds_unique ((hU.eval_const s).congr fun n ↦ integral_equation_of_hasDerivAt T _ _ (f n) (fun r hr ↦ ?_) s) $ (hU.eval_const _).add $ ((pathIntegralOperator T hT.le 0 s).continuous.tendsto _).comp
      (by simpa only [f, Function.comp_def, zero_add, Pi.smul_apply'] using
            (NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hnu_lim $ isBoundedUnder_of ⟨norm L*M, fun n ↦ L.le_opNorm_of_le $ hu n⟩).add
              $ (iccMap T $ valueOperator q).continuous.continuousAt.tendsto.comp $
                (continuous_of_continuous_uncurry (sourcePath C0 $ .id _) $ C0.continuous.comp $ continuous_snd.prodMk continuous_eval).seqContinuous hconv)) t ht).congr_deriv ?_
    · refine (vmhd n r hr).congr_deriv ?_
      rw [extendPath, projIcc_of_mem _ $ Ioo_subset_Icc_self hr]
      exact congrArg (_ + ·) $ hC ▸ congrArg value (A.source_restrict hq q.le_succ _ _)
    rw [extendPath, projIcc_of_mem _ $ Ioo_subset_Icc_self ht]; rfl

def sol q hq :=
  choose $ finite_exists B q hq

theorem sol_initial q hq : sol B q hq ⟨0, le_rfl, hT.le⟩ = 0 :=
  (choose_spec $ finite_exists B q hq).1

theorem sol_div q hq t :
    value (sol B q hq t) ∈ divergenceFreeSpace A.κ A.direction :=
  (choose_spec $ finite_exists B q hq).2.1 t


theorem sol_eq q hq : Solves A hT.le q hq (sol B q hq) :=
  (choose_spec $ finite_exists B q hq).2.2.2

theorem uniq {q} hq {u} (hu : Solves A hT.le q hq u)
    (hi : u ⟨0, le_rfl, hT.le⟩ = 0) (hud : ∀ t, value (u t) ∈ divergenceFreeSpace A.κ A.direction) : u = sol B q hq :=
  ContinuousMap.ext fun t ↦ value_injective $ by
    simpa [sobolevValue_sub, sub_eq_zero] using (dvb B hq (max ‖u‖ ‖sol B q hq‖) $ by positivity).choose_spec.2 (μ := 0) le_rfl zero_le_one _ _ le_sup_left le_sup_right (hi ▸ (sol_initial ..).symm) (fun r hr ↦ ((hu r hr).sub $ sol_eq B q hq r hr).congr_deriv $ by simp) hud (sol_div B q hq) t

variable {B} in
theorem restrict_solution q hq :
    iccMap T (restrictOperator $ by omega) (sol B q hq) = sol B 6 le_rfl :=
  uniq B le_rfl (A.source_restrict le_rfl hq _ _ ▸ sol_eq B q hq · ·) (congrArg (restrictOperator _) $ sol_initial ..) $ sol_div B q hq

theorem pressure_restrict {p q} (hq : 6 ≤ q) (hqp : q ≤ p) t u :
    restrictOperator hqp (A.pressure (hq.trans hqp) t u) =
      A.pressure hq t (restrictOperator (succ_le_succ hqp) u) := by
  simp [Data.pressure, ← A.rawSource_restrict hq hqp]
  apply value_injective
  simp

def Budget.fieldTower : FieldTower T :=
  .ofOrders (·+6+1) (by omega)
    (fun q ↦ sol B (q+6) le_add_self)
    fun _ _ ↦ restrict_solution _ le_add_self ▸ rfl

def Budget.pressureTower : FieldTower T :=
  .ofOrders (·+6) (by omega)
    (fun q ↦ ⟨fun t ↦ A.pressure le_add_self t $ sol B (q+6) le_add_self t,
      Continuous.neg $ Continuous.clm_apply (continuous_iff_continuousAt.2 fun _ ↦ pressureSobolev_continuousAt _ _ _ _ _ (A.metric.continuous _).continuousAt) $ by unfold Data.rawSource; fun_prop⟩)
    fun _ t ↦ DFunLike.congr_fun (restrict_solution _ le_add_self) t ▸ congrArg value (pressure_restrict le_rfl le_add_self t _)

def Budget.timeDerivativeTower : FieldTower T :=
  .ofOrders (·+6) (by omega) (fun q ↦ sourcePath
    (A.coefficients le_add_self) (.id _) (sol B (q+6) le_add_self))
    fun _ t ↦ restrict_solution _ le_add_self ▸ congrArg value (A.source_restrict le_rfl le_add_self t _)

theorem pressure_eq_realization {q} (hq : 6 ≤ q) t :
    A.pressure hq t (B.fieldTower.realization (q+1) t) =
      B.pressureTower.realization q t :=
  B.pressureTower.restrict_realization q.le_succ t ▸ (pressure_restrict hq (by omega) t _).symm

theorem source_eq_timeDerivativeTower {q} (hq : 6 ≤ q) t :
    (A.coefficients hq).apply t (B.fieldTower.realization (q+1) t) =
      B.timeDerivativeTower.realization q t :=
  B.timeDerivativeTower.restrict_realization q.le_succ t ▸ (A.source_restrict hq (by omega) t _).symm

theorem Budget.fieldTower_initial q :
    B.fieldTower.realization q ⟨0, le_rfl, hT.le⟩ = 0 :=
  congrArg (restrictOperator _) $ sol_initial ..

def Budget.pointField (t : EvolutionInterval T) (x : LiftDomain) :=
  B.fieldTower.pointField t x

theorem Budget.fieldTower_odd (P : ParityData A) t :
    -reflection (B.fieldTower t) = B.fieldTower t :=
  have vor {q0} u0 : value (oddReflection q0 u0) = -reflection (value u0) := neg_inj.2 $ value_sobolevReflection _
  vor _ ▸ (congrArg (value $ · t) $ uniq B le_rfl (u := ⟨oddReflection 7 ∘ sol B 6 le_rfl, by fun_prop⟩) (fun t ht ↦ by
      convert! (-reflection.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t $ sol_eq B 6 le_rfl t ht
      apply vor
      -- reflection facts consumed by the final `simp [*]`: odd coefficients, products, odd fields,
      -- derivatives, and operators commuting with the reflection at the level of values
      have {Ac} {Kc : CoefficientJet standardDirection 6 Ac}
          (hAc : ∀ x, Ac (-x) = -Ac x) u0 :
          sobolevReflection 6 (coefficientSobolevOperator Kc u0) =
            coefficientSobolevOperator Kc (oddReflection 6 u0) := by
        apply value_injective
        simp [vor, -oddReflection_apply]
        apply Lp.ext
        filter_upwards [reflection_ae _, measurePreserving_reflection.quasiMeasurePreserving.ae $ Ac.operator_ae _, Lp.coeFn_neg $ Ac.operator _, Ac.operator_ae $ reflection _, reflection_ae _] with x h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.neg_apply, h4, h5, hAc]
        rfl
      have hprod Lc hLc u0 v0 :
          sobolevReflection 6 (productHqBilinear le_rfl Lc hLc u0 v0) =
            productHqBilinear le_rfl Lc hLc (sobolevReflection 6 u0) (sobolevReflection 6 v0) := by
        apply value_injective
        apply Lp.ext
        filter_upwards [reflection_ae $ value $ productHq le_rfl Lc hLc u0 v0,
          measurePreserving_reflection.quasiMeasurePreserving.ae $ productHq_ae le_rfl Lc hLc u0 v0,
          productHq_ae le_rfl Lc hLc (sobolevReflection 6 u0) $ sobolevReflection 6 v0, reflection_ae $ value u0, reflection_ae $ value v0]
        intros
        simp_all
      have {k} X (h : -reflection (value X) = value X) : sobolevReflection k X = -X :=
        neg_eq_iff_eq_neg.1 $ value_injective $ vor _ ▸ h
      have hd i v0 : sobolevReflection 6 (derivativeOperator 6 i v0) = derivativeOperator 6 i (oddReflection _ v0) := by
        ext : 2
        show (-1 : ℝ) ^ _ • (_ : LiftL2) = -((-1 : ℝ) ^ (_ + 1) • _); simp [pow_succ]
        rfl
      have (Op : _ → _) (h : ∀ u0, value (Op $ sobolevReflection 6 u0) = reflection (value $ Op u0)) u0 : sobolevReflection 6 (Op u0) = Op (sobolevReflection 6 u0) :=
        value_injective $ by simp [h]
      apply (congrArg value _).trans $ vor _
      cases P
      simp [*, Coefficients.apply, source, Data.coefficients, CoefficientTower.operatorPath, coefficientOperator_reflection, pressure_reflection, transportBilinear_apply, algebraicBilinear_apply, ← productHqBilinear_apply, ← truncate_reflection, FieldTower.value_eq]
      abel) (by simp [sol_initial]) fun t ↦ show -value (sobolevReflection 7 _) ∈ _ from neg_mem fun w hw ↦ by rw [value_sobolevReflection, ← reflection.inner_map_map, reflection_involutive]; exact sol_div B 6 le_rfl t _ $ grad_refl_mem hw)

def Budget.reducedRadius  := B.initialRadius/4

def Budget.correctionSize  :=
  metricAmplification B.metric.c*(delta B/2)

theorem reducedRadius_le t :
    B.reducedRadius ≤ B.radius t/2 ∧ B.reducedRadius ≤ B.radius t := by
  grind [Budget.reducedRadius, B.radius_bounds t, B.radius_pos]

section
variable (s N) (hN : N+6 ≤ s) (t)
include hN
theorem fieldTower_weightedNorm_delta :
    weightedNorm 6 N (B.radius t) (B.fieldTower.realization s t) ≤
      B.correctionSize :=
  le_trans (weighted_block_metric_lower N hN _ (weight_pos ((B.spatial 6 le_rfl).radius_pos t) · |>.le) _ _ _ B.metric.c_pos $ B.metric.operator_coercive t) $ mul_le_mul_of_nonneg_left ((choose_spec $ finite_exists B _ le_add_self).2.2.1 N (by omega) (by omega) t) $ le_trans zero_le_one $ metricAmplification_one_le B.metric.c_pos

theorem Budget.fieldTower_reducedNorm :
    weightedNorm 6 N B.reducedRadius
      (B.fieldTower.realization s t) ≤ B.correctionSize :=
  le_trans (weightedNorm_le 6 le_rfl (div_pos B.radius_pos four_pos).le (reducedRadius_le B t).2)
    $ fieldTower_weightedNorm_delta B s N hN t

end
def Budget.correctedFieldTower :=
  A.approximation.add B.fieldTower

theorem Budget.correctedFieldTower_divergence t :
    correctedFieldTower B t ∈ divergenceFreeSpace A.κ A.direction :=
  add_mem (divergence B t) $ sol_div B 6 le_rfl t




section
variable (q) (hq : 6 ≤ q) (N) (hNq : N+4 ≤ q) (s) (hs : N+6 ≤ s) (t)
def sourceCost :=
  let S := B.spatial q hq
  let b := metricAmplification B.metric.c/2
  sourceBound S.B0 S.B1 S.A0 S.A2 1 b (8/B.initialRadius*b)

def Budget.pressureCost  :=
  2*(B.spatial q hq).M*sourceCost B q hq

include hNq hs
theorem reducedNorm_delta :
    weightedNorm 6 N B.reducedRadius (B.pressureTower.realization s t) ≤
      B.pressureCost q hq*B.delta ∧
    weightedNorm 6 N B.reducedRadius (B.timeDerivativeTower.realization s t) ≤
      ((1+2*(B.spatial q hq).M*(448*(B.spatial q hq).B+1))*sourceCost B q hq)*B.delta := by
  have wnn r u0 : weightedNorm 6 N r (-u0 : SobolevSpace $ q+2) = weightedNorm 6 N r u0 := by
    unfold weightedNorm blockNorm
    congr! 3
    simp (disch := grind) [levelNorm_eq_words, toJet_word]
    exact sum_congr rfl fun _ _ ↦ norm_neg _
  let S := B.spatial q hq
  have hN2 := Nat.add_le_add_right hNq 2
  have hq2 : 6 ≤ q+2 := by omega
  have hNP := Nat.le_sub_of_add_le hNq
  have := productConstant_nonneg 3
  have := S.A2_nonneg
  have hM := S.M_one_le
  have := S.B1_nonneg
  have := S.A0_nonneg
  have := S.B0_nonneg
  have he := fieldTower_weightedNorm_delta B (q+3) (q-4) (by omega) t
  have := B.radius_pos
  have hr : 0 < B.reducedRadius := div_pos this four_pos
  have := B.delta_pos
  have hR := S.radius_pos t
  have := (weightedNorm_nonneg _ _ _ hR _).trans he
  rcases reducedRadius_le B t with ⟨hr2, hrR⟩
  have hc := S.Rc_nonneg
  have hsmall' := S.radius_small t
  grw [← hrR] at hsmall'
  have hU (F : FieldTower T) r : weightedNorm 6 N r (F.realization s t) = weightedNorm 6 N r _ :=
    sum_congr rfl fun n hn ↦ congrArg _ $ blockNorm_unique _ (F.value_eq (q+2) t ▸ F.value_eq s t) (by grind) $ by grind
  simp only [hU, ← pressure_eq_realization B hq2, ← source_eq_timeDerivativeTower B hq2, Data.source_sobolev, ← neg_add', wnn]
  refine (fun h1 ↦ ⟨h1, (weightedNorm_add_le 6 N hN2 _ hr ..).trans $ (add_le_add ?h $ (weightedNorm_coefficient 6 N hN2 _ hr _).trans $ mul_le_mul (weightedCoefficient_uniform _ N _ _ _ hr hc ?x (S.metric_base t) ?m) h1 (weightedNorm_nonneg 6 N _ hr _) $ by positivity [S.B_nonneg]).trans_eq ?_⟩) $ (wnn ..).trans_le $ (pressure_unshifted_Hq_bound _ _ _ _ _ _ _ N hN2 _ _ _ hr hc hM (S.inverse_six t) hsmall' ?m).trans $ (mul_le_mul_of_nonneg_left ?h $ by positivity).trans_eq (mul_assoc ..).symm
  -- the shared hole ?m: metric derivative bounds up to level N
  exact fun l hl _ ↦ S.metric_derivatives t l hl $ by omega
  -- the shared hole ?h: bound on the raw source (its goal comes out in Σ-form, hence `← weightedNorm`)
  grw [← weightedNorm, correctionData_rawSource_split, transportBilinear_apply, weightedNorm_add_le 6 N hN2 _ hr, weightedNorm_sum_le 6 N hN2 _ hr, sum_le_sum fun i _ ↦ weightedNorm_product hq2 N hN2 _ hr .., ← mul_sum, weightedNorm_truncate 6 N hN2, mul_assoc, (?_ : ∑ i, _ ≤ 2/B.reducedRadius*B.correctionSize), weightedNorm_le 6 hNP hr.le hrR, weightedNorm_le 6 hNP hr.le hrR, orderZeroSource_le S t rfl (by omega) _, weightedNorm_add_le 6 _ (by omega) _ hR, S.background t, he]
  unfold sourceCost sourceBound Budget.correctionSize Budget.reducedRadius
  linarith [mul_le_mul_of_nonneg_left B.delta_le_one (by positivity : 0 ≤ productConstant 3*metricAmplification B.metric.c^2*(8/B.initialRadius+S.A2)*B.delta), B.small q hq, le_mul_of_one_le_right S.residual_pos.le $ one_le_exp $ mul_nonneg (mul_nonneg zero_le_three B.growth_pos.le) hT.le]
  iterate 2 exact weightedNorm_nonneg _ _ _ ‹_› _
  -- derivative bound: shift one level and halve the radius
  grw [← fieldTower_weightedNorm_delta B (q+3) (N+1) (by omega) t]
  unfold weightedNorm weight
  rw [sum_range_succ', sum_comm, mul_add, mul_sum]
  apply le_add_of_le_of_nonneg _ $ mul_nonneg (by positivity) $ by simp [blockNorm_nonneg]
  gcongr with n0
  rw [← mul_sum, derivative_block_sum 6 n0 $ by grind, ← mul_assoc]
  gcongr
  apply blockNorm_nonneg
  have hc := choose_succ_le_two_pow (n0+1) 2
  rify at hc
  grw [← (le_div_iff₀' two_pos).1 hr2]
  push_cast [factorial_succ, cast_choose_two, mul_pow, pow_succ] at hc ⊢
  field_simp
  linarith [n0.cast_nonneg (α := ℝ)]
  -- the hole ?x: smallness of the reduced radius against the metric derivative growth
  nlinarith
  ring

end
end EulerAllOrderDriftCorrection
end

-- Merged_ConstantCorrectionData
namespace EulerConstantCorrection

/-! Actual constant coefficient towers for the ordinary Euler correction
equation: identity pressure metric, zero lower-order coefficients, spatial
scale one and angular direction zero. No solution is included in the data. -/

variable {T}

def coefficient (A : CLEnd Space) : SmoothCoefficient :=
  ⟨fun _ ↦ A, fun _ ↦ contDiff_const, ‖A‖₊, by simp, 0, by unfold localFieldLift; simp, 0, by unfold localFieldLift; simp⟩

def jet (A : CLEnd Space) :
    (q : ℕ) → CoefficientJet standardDirection q (coefficient A)
  | 0 => .zero _
  | q+1 => .succ (fun _ ↦ coefficient 0) (fun _ ↦ jet 0 q)
      $ by intros; erw [fieldDerivative, fderiv_const_apply]; rfl

def tower (T : ℝ) (A : CLEnd Space) : CoefficientTower T where
  coefficient _ := coefficient A
  jet q _ := jet A q
  continuous _ := continuous_const

def data (F R : FieldTower T) : Data T :=
  ⟨1, 0, by norm_num, by simp, tower T $ .id ℝ Space, continuous_of_const fun _ _ ↦ rfl, 1,
    zero_lt_one, by simp [tower, coefficient], tower T 0, fun _ ↦ tower T 0, F, R⟩

def metricBudget hT F R :
    MetricBudget T hT (data F R).metric.coefficient :=
  ⟨fun _ ↦ coefficient $ .id ℝ Space, continuous_const, 0, by intros; apply hasDerivAt_const, 1,
    zero_lt_one, by intros; rfl, by simp [coefficient], by intros; rfl, 1, 0, 0, fun _ ↦ le_rfl,
    by simp, zero_le_one, le_rfl, le_rfl, by simp [coefficient]⟩

def pressureBound : ℝ := 9^729

theorem pressureBound_one_le : 1 ≤ pressureBound :=
  one_le_pow₀ $ by norm_num

theorem jet_boundLevel A q r :
    boundLevel (jet A q) r = if r=0 then norm A else 0 := by
  induction q generalizing A r
  all_goals cases r
  all_goals simp [jet, boundLevel, *]
  all_goals rfl





end EulerConstantCorrection

-- Merged_PacketMatrixCoefficientAlgebra
namespace EulerPacketCylinderField.MatrixCoefficient

variable {T a b} (A : MatrixCoefficient T a) (B : MatrixCoefficient T b) (v : Space)

def comp :
    MatrixCoefficient T (fun z ↦ (a z).comp $ b z) :=
  ⟨pathCompositionMap A.path B.path, pathComposition_contDiff A.orbit B.orbit, by intros; rw [A.raw_eq,B.raw_eq]; rfl⟩

def smul (c : ℝ) : MatrixCoefficient T (c • a) :=
  ⟨c • A.path, A.orbit.const_smul c, by simp [A.raw_eq]⟩

def spatialDerivative :
    MatrixCoefficient T (fun z ↦ fderiv ℝ (fun x ↦ a (z.1,(x,z.2.2))) z.2.1 v) :=
  ⟨orbitDerivativePath A.path v, orbitDerivativePath_orbit _ A.orbit _, by simp [A.raw_eq, orbitDerivativePath_apply _ A.orbit]⟩

end EulerPacketCylinderField.MatrixCoefficient

-- Merged_PacketMatrixCoefficientGevrey

-- Merged_PacketTimeProfileArithmetic
namespace EulerPacketTimeProfile

/-! Exact time-profile bookkeeping for the high, mean, and previous-corrector terms. -/

def meanScale (H : ℝ) p := H^(2*p-2)
def highScale γ H p := γ*meanScale H p

end EulerPacketTimeProfile

-- Merged_CoefficientPathBounds
section
open ContinuousMultilinearMap Fin EulerParameterWordGevrey BoundedContinuousFunction
namespace EulerCoefficientPath
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (A : ContinuousMap K (Space →ᵇ CLEnd Space))
  (hA : CoefficientOrbitSmooth A)

include hA in
theorem cylinder_fieldDerivative t v x :
    orbitDerivativePath A v.1 t x.1 = fieldDerivative v (A t ·.1) x := by
  erw [fieldDerivative, (((coefficientOrbit_smooth A hA t).differentiable nofun _).hasFDerivAt.comp 0 $ hasFDerivAt_fst.const_add _).fderiv, orbitDerivativePath_apply A hA]
  simp

def smoothCoefficient (t : K) : SmoothCoefficient :=
  have := coefficientOrbit_smooth A hA t
  have hb n x y : ‖iteratedFDeriv ℝ n (localFieldLift (A t ·.1) x) y‖ ≤ _ :=
    EulerLpCylinderCoefficients.clm_fst_jet_bound (f := (A t $ x.1 + ·)) (by fun_prop) (.id ℝ _) norm_id_le fun _ ↦ opNorm_le_bound (norm_nonneg _) fun v ↦ by grw [iteratedFDeriv_comp_add_left, ← add_zero $ x.1 + _, ← coefficientOrbit_iteratedFDeriv_apply A hA, norm_coe_le_norm, ContinuousMap.norm_coe_le_norm, ContinuousMultilinearMap.le_opNorm]
  ⟨fun x ↦ A t x.1, by unfold localFieldLift; fun_prop, ‖A t‖₊, fun _ ↦ norm_coe_le_norm .., ‖iteratedFDeriv ℝ 1 (translateCoefficientPath A) 0‖₊, by simpa using (hb 1 · 0), ‖iteratedFDeriv ℝ 2 (translateCoefficientPath A) 0‖₊, by simpa [← norm_iteratedFDeriv_fderiv] using hb 2⟩

def coefficientJet A hA q (t : K) :
    CoefficientJet standardDirection q (smoothCoefficient A hA t) :=
  match q with
  | 0 => .zero _
  | n+1 => .succ _
      (fun i ↦ coefficientJet (orbitDerivativePath A (standardDirection i).1)
        (orbitDerivativePath_orbit _ hA _) n t)
      fun _ _ ↦ cylinder_fieldDerivative _ hA ..

theorem smoothCoefficient_operator t :
    (smoothCoefficient A hA t).operator = fullOperatorMap (A t) := by
  ext
  exact (SmoothCoefficient.operator_ae ..).trans (fullOperatorMap_ae ..).symm

theorem smoothCoefficient_operator_continuous :
    Continuous fun t ↦ (smoothCoefficient A hA t).operator := by
  simp_rw [smoothCoefficient_operator]
  fun_prop
def normalizedCoefficientRadius q Rc C :=
  max 1 (sobolevCoefficientAmplitude (Fin 4) q Rc C) * sobolevCoefficientRadius (Fin 4) Rc

end EulerCoefficientPath

namespace EulerPacketCylinderField.MatrixCoefficient
open EulerCoefficientPath
variable {T raw} (A : MatrixCoefficient T raw)
def toCoefficientTower :
    CoefficientTower T where
  coefficient := smoothCoefficient A.path A.orbit
  jet q t := coefficientJet A.path A.orbit q t
  continuous q := by
    induction q generalizing raw
    apply continuous_of_valueComposition
    swap
    rename_i ih
    -- derivatives: Leibniz rule, the coefficient jet times the field jet
    apply continuous_of_value_and_derivatives _ _ fun i ↦ (((ih A).clm_comp_const $ derivativeOperator _ i).add $ (ih $ spatialDerivative A _).clm_comp_const $ truncateOperator _).congr fun t ↦ by
      ext1 u
      apply value_injective
      change value _ + value _ = _
      exact HasDerivAt.unique (by simpa using (smoothCoefficient _ A.orbit t).product_hasDerivAt (smoothCoefficient _ (spatialDerivative A _).orbit t) _ (fun _ ↦ cylinder_fieldDerivative _ A.orbit ..) $ derivativeOperator_hasDerivAt i u) $ derivativeOperator_hasDerivAt i _
    -- value compositions at orders `0` and `q+1`
    all_goals exact ((smoothCoefficient_operator_continuous ..).clm_comp_const $ valueOperator _).congr fun t ↦ by ext1; exact (coefficientSobolevOperator_value _ _).symm

@[simp] theorem toCoefficientTower_coefficient t x :
    toCoefficientTower A t x = A t x.1 := rfl

theorem jet_block_bound {Rc C} (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A.path) x‖ ≤ C*majorant Rc 0 n) s q n t :
    coefficientBlock (A.toCoefficientTower.jet s t) q n ≤
      sobolevCoefficientAmplitude (Fin 4) q Rc C * majorant (sobolevCoefficientRadius (Fin 4) Rc) 0 n := by
  have hbw B hB s n : boundLevel (coefficientJet B hB s t) n ≤ wordSum (Prod.fst ∘ standardDirection) (translateCoefficientPath B) n 0 := by
    induction s generalizing B n
    all_goals cases n
    all_goals simp [coefficientJet, boundLevel, smoothCoefficient, wordSum_zero, wordSum_nonneg, ContinuousMap.norm_coe_le_norm, show translateCoefficientPath B 0 = B by simp [translateCoefficientPath]; rfl]
    rw [wordSum_succ _ _ hB]
    unfold boundLevel directional
    simp [← orbitDerivativePath_translation B hB]
    gcongr
    apply_assumption
  apply (coefficientBlock_of_tensor_bound (directions := Prod.fst ∘ standardDirection) (by simp [forall_fin_succ]) A.orbit hRc hC hb n 0).trans'
  simp [EulerH6Pressure.coefficientBlock, EulerParameterWordGevrey.coefficientBlock, block_eq_sum_levels, A.orbit]
  gcongr
  apply hbw

end EulerPacketCylinderField.MatrixCoefficient

end

-- Merged_PacketTimeProfiles
namespace EulerPacketTimeProfile

variable (K : Type*) [TopologicalSpace K]

structure Scales where
  growth : ContinuousMap K ℝ
  growth_pos : ∀ t, 0 < growth t
  H0 : ℝ
  H0_one_le : 1 ≤ H0
  growth_le : ∀ t, growth t ≤ H0

namespace Scales

variable {K} (S : Scales K)

variable (p)
def mean := ContinuousMap.const K $ meanScale S.H0 p
def high := growth S*mean S p

@[simp] theorem mean_apply t : mean S p t = meanScale S.H0 p := rfl
@[simp] theorem high_apply t : high S p t = highScale (growth S t) S.H0 p := rfl

theorem H0_pos : 0 < H0 S := lt_of_lt_of_le zero_lt_one S.H0_one_le
theorem mean_pos p t : 0 < mean S p t := pow_pos S.H0_pos _
theorem high_pos p t : 0 < high S p t :=
  mul_pos (growth_pos S t) $ mean_pos S p t

theorem high_mono {i j} (hij : i ≤ j)  t : high S i t ≤ high S j t :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ S.H0_one_le $ by omega) (growth_pos S t).le

@[simp] theorem high_one  t : high S 1 t = growth S t := mul_one _

end Scales
end EulerPacketTimeProfile

-- Merged_PacketTailNormalization
namespace EulerPacketCylinderField.CoefficientBudget

variable {T O} {C : CoefficientData period T O}
theorem slowCost_le (B : CoefficientBudget C) : slowCost B ≤ termCost B := by
  grind [termCost, multiplierCost_nonneg B, slowCost_nonneg B]
variable (BC : CoefficientBudget C) {raw} {G : Field T raw}

open EulerParameterWordGevrey
theorem normalized_inverse_bound {R A d}
    (hG : G.WordBound 6 R A d) (hA : 0 ≤ A)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)  k (hk : 0 ≤ k) :
    ((C.inverse.multiply G).smul k).WordBound 6 R (k*multiplierCost BC*A) d := by
  simpa [abs_of_nonneg hk,multiplierCost,mul_assoc] using (hG.multiply _ _ _ BC.Rc_nonneg BC.amplitude_nonneg hA hRc BC.inverse_bound).smul k

end EulerPacketCylinderField.CoefficientBudget

-- Merged_PacketMatrixNormalization

/-! Fixed smooth matrix coefficients preserve the finite packet's
inverse-frequency normalization with an explicit, frequency-independent
cost. This also applies to the actual inverse-frame time derivative. -/
