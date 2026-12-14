import PDE.Sobolev.SobolevPointEvaluation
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
# Classical cylinder fields and mean Gevrey estimates

Classical solenoidal fields and potentials on the cylinder, covering derivatives and physical
tensors, Sobolev orbits of mean fields, scalar time paths, and Gevrey bounds for accelerations.
-/

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 2000000
open ContinuousLinearMap EuclideanSpace EulerCanonicalGraphPotential EulerCoerciveProjection EulerContinuousGramAcceleration EulerContinuousPathCalculus EulerContinuousTimeIntegral EulerCylinderCoordinates EulerCylinderSobolev EulerCylinderSobolevSpace EulerGevrey EulerGraphPullback EulerLiftedGradientSpace EulerLiftedWeakDerivative EulerLpConvergence EulerLpCylinderRectangular EulerLpCylinderTranslation EulerLpDerivative EulerLpFiniteTensor EulerLpTranslation EulerMeanCoordinatePath EulerMeanFixedSpaceInverse EulerMeanFixedSymmetry EulerMeanFixedTranslation EulerMeanGramTranslation EulerMeanOperatorTranslation EulerMeanTimeContinuousTranslation EulerMeanTimeTranslation EulerMetricTransport EulerOperatorGevreyCalculus EulerSmoothLimit EulerTimeH1Reconstruction EulerTimeLp EulerTimeLpCoefficientGevrey EulerTimeLpCoefficientMap EulerTimeLpGramGevrey EulerTimeLpGramInverse EulerTransportDerivatives EulerTransverseGramInverse EulerTransverseParameterRegularity Fact InnerProductSpace MeasureTheory Metric EulerCompactPath EulerSobolevPointEvaluation
open EulerParameterWordGevrey hiding commutatorBlock coefficientBlock commutatorBlock_bound
open Finset hiding Icc
open EulerMeanCoefficients hiding multiplier
open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace Topology

variable {E F U V W ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]
noncomputable section

section
open Set
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Continuous cylinder fields, measured uniformly in the path parameter. -/
abbrev CylinderPath (K V : Type*) [TopologicalSpace K] [NormedAddCommGroup V] :=
  ContinuousMap K $ CylinderL2 V

abbrev CylinderTimePath T (V : Type*) [NormedAddCommGroup V] :=
  CylinderPath (EvolutionInterval T) V

variable (K) in
abbrev VectorCylinderPath :=
  CylinderPath K Space

abbrev VectorCylinderTimePath T :=
  CylinderTimePath T Space

abbrev CylinderOrbitSmooth (p : CylinderPath K V) :=
  ContDiff ℝ ∞ (pathTranslate · p)

abbrev CoefficientOrbitSmooth (p : ContinuousMap K $ BoundedContinuousFunction Space V) :=
  ContDiff ℝ ∞ $ translateCoefficientPath p

-- Merged_CylinderClassicalSolenoidal
/-! Classical lifted divergence zero implies membership in the actual closed L² constraint space. -/
open Submodule EulerClassicalPressureCurl EulerLiftedCurl in
theorem EulerCylinderClassicalSolenoidal.mem_of_classical κ m {u : LiftL2} f
    (hrep : u =ᵐ[liftMeasure] f)
    (hf : LiftSmooth f)
    (hdiv : ∀ x, ∑ i, fieldDerivative (coordinateDirection κ m i) f x i = 0) :
    u ∈ divergenceFreeSpace κ m := by
  refine topologicalClosure_minimal _ (span_le.2 ?_) (innerSLFlip ℝ u).isClosed_ker
  rintro g ⟨ψ, ⟨hc, hs⟩, hg⟩
  have hfi i : LiftSmooth (proj i $ f ·) := fun x ↦ contDiff_euclidean.1 (hf x) i
  refine (integral_congr_ae ?_).trans $ (integral_finsetSum univ fun i _ ↦ scalar_product_integrable _ _ (hfi i) (fieldDerivative_smooth (coordinateDirection κ m i) ψ hs) $ fieldDerivative_compact _ ψ hc).trans ?_
  · filter_upwards [hrep, hg]
    simp_all [PiLp.inner_apply, liftedGradient_component, mul_comm]
  rw [← neg_eq_zero, ← sum_neg_distrib]
  simp_rw [← scalar_integration_by_parts_test _ _ ψ (hfi _) hs hc, ← integral_finsetSum _ fun i _ ↦ scalar_product_integrable _ ψ (fieldDerivative_smooth _ _ $ hfi i) hs hc, ← sum_mul]
  simp [↓fieldDerivative_linear _ f hf, hdiv]

-- Merged_CylinderConstantMap
section
theorem EulerParameterWordGevrey.block_comp_le {directions : ι → F} {q f n a C} {L : CLM V W} (hf : ContDiff ℝ ∞ f) (hL : norm L ≤ C) :
    block directions q (L ∘ f) n a ≤ C * block directions q f n a :=
  le_trans (block_comp_clm_le hf n a) $ mul_le_mul_of_nonneg_right hL $ block_nonneg ..
namespace EulerCylinderConstantMap
variable (L : CLM W F)
def map  :=
  L.compLpL 2 liftMeasure

theorem map_ae u :
    map L u =ᵐ[liftMeasure] (L $ u ·) := coeFn_compLpL L u

theorem map_translation a u :
    map L (translate a u) = translate a (map L u) := by
  ext1
  filter_upwards [map_ae L $ translate a u,translate_ae a u,
    translate_ae a $ map L u,
    (measurePreserving_translation $ coveringMap a).quasiMeasurePreserving.ae
      $ map_ae L u]
  simp_all

variable (u : CylinderPath K W)

def pathMap : CylinderPath K W →L[ℝ] CylinderPath K F :=
  (map L).compLeftContinuous ℝ K

omit [CompactSpace K] in
theorem pathMap_translation :
    (pathTranslate · (pathMap L u)) = pathMap L ∘ (pathTranslate · u) := by
  ext : 2
  exact symm (map_translation ..)

theorem pathMap_orbit_contDiff (hu : CylinderOrbitSmooth u) :
    ContDiff ℝ ∞ (pathTranslate · (pathMap L u)) :=
  pathMap_translation L u ▸ (pathMap L).contDiff.comp hu

end EulerCylinderConstantMap

-- Merged_MeanWeakCurl
open EulerMeanSolenoidal
theorem EulerMeanClassical.solenoidal_representative_divergence {u} (hu : u ∈ solenoidalSpace) {f} (hf : ContDiff ℝ ∞ f) (hrep : u =ᵐ[volume] f) :
    ∀ x, divergence f x = 0 :=
  have hc := (LinearMap.trace ℝ Space ∘ₗ coeLM ℝ).continuous_of_finiteDimensional.comp $ hf.continuous_fderiv $ by simp
  congrFun $ Measure.eq_of_ae_eq (ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable fun φ hf' hcf ↦ by
    rcases weak_divergence_test hu φ hcf hf' with hw
    rw [integral_congr_ae $ .comp₂ .rfl _ hrep, gradient_test_integration_by_parts f hf φ hcf hf'] at hw
    simpa using hw) hc continuous_const

-- Merged_MeanPressurePotential
open LinearMap EulerMeanClassical in
theorem EulerMeanPressure.gradientSpace_radial_potential {p} (hp : p ∈ EulerMeanSolenoidal.gradientSpace) {g} (hrep : p =ᵐ[volume] g) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (radialPotential g) ∧ radialPotential g 0 = 0 ∧
      ∀ x, gradient (radialPotential g) x = g x :=
  let ⟨q, hq, hgrad⟩ := smooth_gradient_potential g hg fun x a b ↦ by
    let L := rankOne ℝ a b - rankOne ℝ b a
    have key {G y} (hG : ContDiff ℝ ∞ G) : divergence (L ∘ G) y = 0 ↔ ⟪fderiv ℝ G y a, b⟫ = ⟪fderiv ℝ G y b, a⟫ := by
      rw [divergence_eq_trace, fderiv_comp y L.differentiableAt $ hG.differentiable nofun y, L.fderiv]
      simp [L, rankOne_comp, toLinearMap_rankOne, trace_smulRight, ContinuousLinearMap.adjoint_inner_left, real_inner_comm, sub_eq_zero]
    refine (key hg).1 $ solenoidal_representative_divergence (mem_solenoidal_iff fun φ hc hs ↦ ?_) (by fun_prop) ((coeFn_compLpL L p).trans $ hrep.fun_comp L) x
    have hl := L.comp_memLp' $ gradient_memLp hc hs
    erw [← neg_zero, ← smooth_mem_solenoidal (L.contDiff.comp $ contDiff_gradient hs) hl ?_ p hp, ← integral_neg]
    · apply integral_congr_ae
      filter_upwards [coeFn_compLpL L p, hl.coeFn_toLp]
      intros
      simp_all [L, inner_sub_right, inner_smul_right, real_inner_comm]
      ring
    intro y
    erw [key $ contDiff_gradient hs, LinearIsometryEquiv.comp_fderiv, toDual_symm_apply, toDual_symm_apply]
    simp [(hs.contDiffAt.isSymmSndFDerivAt $ by simp) a b]
  ⟨radialPotential_smooth g hg.continuous q hq hgrad, by simp [radialPotential], radialPotential_gradient g hg.continuous q hq hgrad⟩

-- Merged_CylinderPotentialTime
variable (P : ℝ) (hP : 0 < P) (L : ℝ → CLEnd W) (hL : ∀ u, Continuous (L · u))

theorem map_angleIntegral [CompleteSpace W] [CompleteSpace F]
    (L : CLM W F) {u} {v : ℝ → F}
    (hu : Continuous u) (h : ∀ s, L (u s) = v s) :
    L (P⁻¹ • ∫ s in 0..P, u s) = P⁻¹ • ∫ s in 0..P, v s := by
  simp [← intervalIntegral_comp_comm L, hu.intervalIntegrable, h]

def angleOperator C
    (hC : ∀ u s, s ∈ Ioc 0 P → ‖L s u‖ ≤ C*norm u) : CLEnd W :=
  LinearMap.mkContinuous
    { toFun u := P⁻¹ • ∫ s in 0..P, L s u
      map_add' := by simp [hL, Continuous.intervalIntegrable]
      map_smul' := by simp [smul_smul, mul_comm] }
    C fun u ↦ by
      have := intervalIntegral.norm_integral_le_of_norm_le_const $ uIoc_of_le hP.le ▸ hC u
      simp [norm_smul, abs_of_pos hP, inv_mul_le_iff₀ hP] at *
      linarith

variable {P hP L hL} in
theorem angleOperator_norm {C hC} (h0 : 0 ≤ C) :
    ‖angleOperator P hP L hL C hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ h0 _

end

section
open Function ContinuousMap EulerCylinderSmoothOrbit EulerContinuousTimeWeight Lp
namespace EulerCylinderAnglePrimitive

theorem angleOrbit_continuous (u : CylinderL2 V) :
    Continuous fun s ↦ translate (0,s) u :=
  (translate_continuous u).comp $ by fun_prop

def primitive : CLEnd (CylinderL2 V) :=
  angleOperator period out (fun s ↦ s • (translate (0,s)).toContinuousLinearMap)
    (continuous_id.smul $ angleOrbit_continuous ·) period fun u s hs ↦ by
      simp [norm_smul, abs_of_pos hs.1, mul_le_mul_of_nonneg_right hs.2]

def pathPrimitive : CLEnd (CylinderPath K V) :=
  primitive.compLeftContinuous ℝ K

theorem pathPrimitive_norm : ‖(pathPrimitive : CLEnd (CylinderPath K V))‖ ≤ period :=
  le_trans norm_compLeftContinuous_le $ angleOperator_norm $ le_of_lt out

variable [CompleteSpace V] (p : CylinderPath K V)

omit [CompactSpace K] in
theorem pathPrimitive_translation a :
    pathPrimitive (pathTranslate a p) = pathTranslate a (pathPrimitive p) :=
  ext fun t ↦ symm (map_angleIntegral period (translate a).toContinuousLinearMap
    (continuous_id.smul $ angleOrbit_continuous $ p t) fun s ↦
      by simp [translate_add, add_comm])

theorem pathPrimitive_orbit_contDiff (hp : CylinderOrbitSmooth p) : CylinderOrbitSmooth $ pathPrimitive p := by
  simpa [pathPrimitive_translation] using hp.continuousLinearMap_comp pathPrimitive

variable (w : ℝ → ℝ) (hw : Continuous w) (u : CylinderL2 V) (f) (hf : Continuous f) (hrep : u =ᵐ[liftMeasure] f)

def integralField x :=
  period⁻¹ • ∫ s in 0..period, w s • f (x + coveringMap (0,s))

include hf
include hw hrep in
theorem integralField_ae :
    (period⁻¹ • ∫ s in 0..period, w s • translate (0,s) u) =ᵐ[liftMeasure]
      integralField w f := by
  nth_rw 1 [← liftMeasure.restrict_univ, ← iUnion_compactCovering, ae_eq_restrict_iUnion_iff]
  intro n
  rcases isCompact_compactCovering LiftDomain n with hc
  have := isCompact_iff_compactSpace.mp hc
  let μ : Measure (compactCovering LiftDomain n) := liftMeasure.comap Subtype.val
  have : IsFiniteMeasureOnCompacts μ := .comap' _ continuous_subtype_val $ .subtype_coe hc.measurableSet
  have h : MeasurePreserving _ μ _ := measurePreserving_subtype_coe hc.measurableSet
  let L :=
    (compMeasurePreservingₗᵢ ℝ _ h).toContinuousLinearMap ∘L LpToLpRestrictCLM _ V ℝ _ 2 _
  have hL u : L u =ᵐ[μ] (u ·) :=
    (coeFn_compMeasurePreserving _ h).trans $ h.quasiMeasurePreserving.ae $ LpToLpRestrictCLM_coeFn ℝ _ u
  let g := curry ⟨fun x : ℝ × compactCovering LiftDomain n ↦ w x.1 • f (x.2 + coveringMap (0,x.1)), by
    unfold coveringMap
    fun_prop⟩
  apply (ae_restrict_iff_subtype hc.measurableSet).2
  refine (hL _).symm.trans ?_
  rw [map_angleIntegral period L ?_ fun s ↦ ext $ (hL _).trans $ (h.quasiMeasurePreserving.ae_eq_comp $ ae_restrict_of_ae $ (coeFn_smul _ _).trans $ ((translate_ae _ u).trans $ (measurePreserving_translation _).quasiMeasurePreserving.ae hrep).const_smul _).trans (coeFn_toLp (𝕜 := ℝ) μ $ g s).symm, ← map_angleIntegral period (toLp 2 μ ℝ) g.continuous fun _ ↦ rfl]
  exact (coeFn_toLp ..).trans $ .of_forall fun x ↦ map_angleIntegral period (evalCLM ℝ x) g.continuous fun _ ↦ rfl
  exact hw.smul $ angleOrbit_continuous u

theorem primitiveField_cover (hmean : ∀ y, ∫ s in 0..period, f (y,s) = 0) y (θ : ℝ) :
    integralField id f (y,θ) =
      EulerAngleMeanZeroPrimitive.primitive period (fun s ↦ f (y,s)) θ := by
  simp [EulerAngleMeanZeroPrimitive.primitive_eq_translation_kernel period (ne_of_gt out) _ (by fun_prop) (by simp [Periodic]) $ hmean y, integralField, coveringMap]

end EulerCylinderAnglePrimitive
open EulerCylinderAnglePrimitive

namespace EulerCylinderGraphTrace
omit [CompactSpace K]

theorem graph_norm_sq_le f (hf : LiftSmooth f) {u v : LiftL2}
    (hu : u =ᵐ[liftMeasure] f) (hv : v =ᵐ[liftMeasure] fieldDerivative (0,1) f)
    θ (hq' : Continuous θ) {w : Lp Vector3 2 (volume : Measure Vector3)}
    (hw : w =ᵐ[volume] fun x ↦ f (x,θ x)) :
    norm w^2 ≤ (2/period)*norm u^2+(2*period)*norm v^2 :=
  norm_sq_eq_integral_of_ae hw ▸ norm_sq_eq_integral_of_ae hu ▸ norm_sq_eq_integral_of_ae hv ▸ (graph_memLp_and_energy_bound f hf
    ((Lp.memLp u).ae_eq hu) ((Lp.memLp v).ae_eq hv) θ hq').2

variable (u v : VectorCylinderPath K) (f : K → LiftDomain → Vector3) (hf : ∀ t x, ContDiff ℝ ∞ $ localFieldLift (f t) x) (hu : ∀ t, u t =ᵐ[liftMeasure] f t) (hv : ∀ t, v t =ᵐ[liftMeasure] fieldDerivative (0,1) (f t)) (θ : Vector3 → AddCircle period) (hq' : Continuous θ)
def graphPathValue t :=
  (graph_memLp_and_energy_bound _ (hf t) ((Lp.memLp _).ae_eq $ hu t) ((Lp.memLp _).ae_eq $ hv t) θ hq').1.toLp fun x ↦ f t (x,θ x)
theorem graphPathValue_ae t :
    graphPathValue u v f hf hu hv θ hq' t =ᵐ[volume]
      fun x ↦ f t (x,θ x) :=
  MemLp.coeFn_toLp _

def graphPath : ContinuousMap K (Lp Vector3 2 (volume : Measure Vector3)) :=
  ⟨_, continuous_iff_continuousAt.mpr fun t ↦ tendsto_sub_nhds_zero_iff.1 $
    squeeze_zero_norm (fun s ↦ Real.le_sqrt_of_sq_le $ graph_norm_sq_le (f s - f t) (fun x ↦ (hf s x).sub $ hf t x) ((coeFn_sub _ _).trans $ (hu s).sub $ hu t) (((coeFn_sub _ _).trans $ (hv s).sub $ hv t).trans $ .of_forall (EulerMollifierUniform.fieldDerivative_sub (hf s) (hf t) · |>.symm)) θ hq' $ (coeFn_sub _ _).trans $ (graphPathValue_ae u v f hf hu hv θ hq' s).sub $ graphPathValue_ae ..) $ Continuous.tendsto' (by fun_prop) t 0 $ by simp⟩

end EulerCylinderGraphTrace

namespace EulerCylinderSmoothOrbit

variable (q : ℕ) (p : VectorCylinderPath K) (hp : CylinderOrbitSmooth p)

def wordPath {n} (w : Fin n → _) :=
  wordDerivative standardDirection (pathTranslate · p) w 0

def derivativePath i := wordPath p fun _ : Fin 1 ↦ i

include hp
variable {p} in
theorem path_evaluation_smooth t :
    SmoothOrbit $ p t := (evalCLM (M := LiftL2) ℝ t).contDiff.comp hp

variable {p} in
theorem path_word_evaluation {n} (w : Fin n → _) t :
    wordDerivative standardDirection (translate · (p t)) w 0 =
      wordDerivative standardDirection (pathTranslate · p) w 0 t :=
  wordDerivative_comp_clm (evalCLM ℝ t) hp w 0

def sobolevPath : ContinuousMap K (SobolevSpace q) :=
  ⟨fun t ↦ sobolev q (p t) $ path_evaluation_smooth hp t, .subtype_mk (continuous_pi fun w ↦ (map_continuous _).congr fun t ↦ (path_word_evaluation hp w.2 t).symm) _⟩

@[simp] theorem sobolevPath_value t :
    value (sobolevPath q p hp t) = p t :=
  sobolev_value q _ $ path_evaluation_smooth hp t

variable (a : LiftTangent)
def sobolevOrbit := (sobolevTranslation q $ coveringMap a).compLeftContinuous ℝ K $ sobolevPath q p hp

variable (i : Fin 4)
theorem derivativePath_translation :
    (pathTranslate · (derivativePath p i)) = directional standardDirection (pathTranslate · p) i :=
  funext fun a ↦ (orbit_wordDerivative standardDirection pathTranslate_add hp _ a).trans $ iteratedFDeriv_one_apply _

theorem derivativePath_orbit :
    ContDiff ℝ ∞ (pathTranslate · (derivativePath p i)) :=
  derivativePath_translation p hp i ▸ directional_contDiff _ hp i

theorem derivativePath_majorant q R D d
    (hb : ∀ n, block standardDirection q (pathTranslate · p) n 0 ≤
      D*majorant R d n) n :
    block standardDirection q (pathTranslate · (derivativePath p i)) n 0 ≤
      D*majorant R (d+1) n := by
  unfold majorant at *
  grw [derivativePath_translation, ← add_assoc, add_right_comm, ← hb, block_succ, ← single_le_sum]
  intros
  apply block_nonneg
  simp
  all_goals assumption

@[simp] theorem sobolevOrbit_value t : value (sobolevOrbit q p hp a t) = pathTranslate a p t :=
  congrArg (translation ..) $ sobolevPath_value q p hp t

theorem sobolevOrbit_coordinate t w :
    (sobolevOrbit q p hp a t).val w =
      wordDerivative standardDirection (pathTranslate · p) w.2 a t :=
  (congrArg (translate a) $ path_word_evaluation hp _ t).trans $ DFunLike.congr_fun (orbit_wordDerivative _ pathTranslate_add hp _ a) t

end EulerCylinderSmoothOrbit

section
variable (G : ContinuousMap K (Space →ᵇ CLEnd Space)) (hG : CoefficientOrbitSmooth G) (p : VectorCylinderPath K) (hp : CylinderOrbitSmooth p)
namespace EulerCylinderPotential

def potentialPath : VectorCylinderPath K := fullMultiplierMap G $ pathPrimitive p

variable {G p} in
include hG hp in
theorem potentialPath_orbit :
    ContDiff ℝ ∞ (pathTranslate · (potentialPath G p)) :=
  product_orbit_contDiff G hG $ pathPrimitive_orbit_contDiff p hp

variable (g : ContinuousMap K ℝ) (p : VectorCylinderPath K) (B : ContinuousMap K (Space →ᵇ CLEnd Space))

theorem derivativePath_weight (hp : CylinderOrbitSmooth p) i : derivativePath (weight g p) i = weight g (derivativePath p i) := by
  simp [derivativePath, wordPath, translate_weight]
  apply wordDerivative_comp_clm _ hp

theorem fullMultiplier_weight : fullMultiplierMap B (weight g p) =
    weight g (fullMultiplierMap B p) := by
  ext
  simp [fullMultiplierMap]

theorem potentialPath_weight : potentialPath B (weight g p) = weight g (potentialPath B p) := by
  ext
  simp [potentialPath, fullMultiplierMap, pathPrimitive, AddMonoidHom.compLeftContinuous]

end EulerCylinderPotential

end
namespace EulerCylinderSlowCurl
variable (T) (G G1 : IccPath T (Space →ᵇ CLEnd Space)) (hG : CoefficientOrbitSmooth G) (hG1 : CoefficientOrbitSmooth G1) (p f : VectorCylinderTimePath T) (hp : CylinderOrbitSmooth p) (hf : CylinderOrbitSmooth f)
open EulerCylinderPotential in
def _root_.EulerCylinderPotential.potentialDerivative : VectorCylinderTimePath T :=
  potentialPath G1 p + potentialPath G f

end EulerCylinderSlowCurl
end

-- Merged_CylinderCoveringDerivative
section
open EulerGraphPressurePotential EulerCylinderSmoothOrbit ContinuousMultilinearMap
/-! Exact ordinary derivatives of the raw covering field of a smooth cylinder representative. -/

namespace EulerCylinderSmoothOrbit
variable (n : ℕ) (f : LiftDomain → V) (hf : ∀ x, ContDiff ℝ ∞ $ localFieldLift f x)
theorem coverField_fderiv z :
    fderiv ℝ (fun y ↦ f (y.1,y.2)) z =
      fieldFDeriv f (z.1,z.2) :=
  by
  erw [fieldFDeriv, fderiv_localFieldLift_cover]
  unfold localFieldLift
  simp

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem coverField_eq_euclidean :
    (f $ coveringMap ·) =
      euclideanLift f 0 ∘ coordinateEquiv.symm.toContinuousLinearMap := by
  ext
  simp [euclideanLift, localFieldLift]
  rfl

include hf
variable {f}
theorem coverField_contDiff :
    ContDiff ℝ ∞ fun z : LiftTangent ↦ f (z.1,z.2) := by
  unfold localFieldLift at hf
  simpa using hf 0

theorem coverField_tensor_norm_le x :
    ‖iteratedFDeriv ℝ n (f $ coveringMap ·) x‖ ≤
      norm coordinateEquiv.symm.toContinuousLinearMap^n *
        ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative w f (coveringMap x)‖ := by
  grw [coverField_eq_euclidean, iteratedFDeriv_comp_right, norm_compContinuousLinearMap_le, mul_comm, euclideanLift_tensor_norm_le]
  simp [euclideanLift, localFieldLift]
  rfl
  assumption
  apply euclideanLift_smooth
  assumption
  simp
end EulerCylinderSmoothOrbit

-- Merged_CylinderPhysicalTensor
namespace EulerCylinderPhysicalTensor

variable (k m f) (hf : LiftSmooth f) (n)
  (u : (Fin n → Fin 4) → Lp Vector3 2 (volume : Measure Vector3))
  (hu : ∀ w, u w =ᵐ[volume]
    (iteratedFieldDerivative w f $ cylinderGraph k m ·))

def frequencyFactor  :=
  norm coordinateEquiv.symm.toContinuousLinearMap*(1+abs k * norm m)

theorem frequencyFactor_nonneg : 0 ≤ frequencyFactor k m := by
  unfold frequencyFactor
  positivity

theorem graphMap_norm_le : ‖graphMap k m‖ ≤ 1+abs k * norm m := by
  simp [graphMap, norm_smul]
  positivity

def physicalField :=
  (f $ cylinderGraph k m ·)

include hf
variable {f} in
theorem physicalField_contDiff :
    ContDiff ℝ ∞ $ physicalField k m f :=
  (coverField_contDiff hf).comp (graphMap k m).contDiff

variable {k m f} in
theorem physicalTensor_norm_le x :
    ‖iteratedFDeriv ℝ n (physicalField k m f) x‖ ≤
      frequencyFactor k m ^ n *
        ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative w f (cylinderGraph k m x)‖ := by
  erw [iteratedFDeriv_comp_right (graphMap k m) (coverField_contDiff hf) x natCastLeInftyPS, frequencyFactor, mul_pow, mul_right_comm]
  grw [norm_compContinuousLinearMap_le, Fin.prod_const, graphMap_norm_le]
  gcongr
  apply coverField_tensor_norm_le n hf

include hu
theorem physicalTensor_memLp_and_bound :
    MemLp (iteratedFDeriv ℝ n $ physicalField k m f) 2 volume ∧
      (eLpNorm (iteratedFDeriv ℝ n $ physicalField k m f) 2 volume).toReal ≤
        frequencyFactor k m^n * ∑ w, ‖u w‖ :=
  by
  simpa [Lp.norm_def, eLpNorm_congr_ae $ hu _] using finite_norm_domination _ _ _
    ((physicalField_contDiff k m hf).continuous_iteratedFDeriv (m := n) natCastLeInftyPS).aestronglyMeasurable
    (fun w _ ↦ (Lp.memLp _).ae_eq $ hu w) _
    (by unfold frequencyFactor; positivity) $ physicalTensor_norm_le hf n

def physicalTensorLp  :=
  (physicalTensor_memLp_and_bound k m f hf n u hu).1.toLp $ iteratedFDeriv ℝ n $ physicalField k m f

end EulerCylinderPhysicalTensor
end
-- Merged_MeanOrbitSobolev
section
open Module EulerMeanSolenoidal
namespace EulerCylinderSpatialEmbedding
variable (V) in
abbrev SpatialL2 := Lp V 2 (volume : Measure Space)

theorem fst_measurePreserving :
    MeasurePreserving Prod.fst liftMeasure $ ENNReal.ofReal period • (volume : Measure Space) :=
  ⟨measurable_fst, by simp [liftMeasure]⟩

def embedding : SpatialL2 V →L[ℝ] CylinderL2 V :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst fst_measurePreserving).toContinuousLinearMap.comp
    $ Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top le_rfl

theorem lift_ae u :
    (embedding u : LiftDomain → V) =ᵐ[liftMeasure] (u ·.1) :=
  (Lp.coeFn_compMeasurePreserving ..).trans
    $ fst_measurePreserving.quasiMeasurePreserving.ae
      $ Lp.coeFn_LpToLpOfMeasureLeSMul ..

theorem embedding_norm : ‖embedding (V := V)‖ ≤ √period := by
  grw [embedding, LinearIsometry.norm_toContinuousLinearMap_comp, Lp.norm_LpToLpOfMeasureLeSMul_le]
  simp [Real.sqrt_eq_rpow, le_of_lt out]
end EulerCylinderSpatialEmbedding
open EulerCylinderSpatialEmbedding

theorem EulerCylinderSpatialMean.embedding_translate a (u : SpatialL2 V) :
    translate a (embedding u) = embedding (translation a.1 u) :=
  Lp.ext $ (((translate_ae ..).trans $ (measurePreserving_translation _).quasiMeasurePreserving.ae $ lift_ae u).trans $ Measure.quasiMeasurePreserving_fst.ae (translation_ae _ u).symm).trans (lift_ae ..).symm

namespace EulerMeanOrdinaryLift

abbrev ordinaryLift : CLM L2 LiftL2 := embedding

theorem exists_smooth_of_lift u (g : LiftDomain → Space)
    (hg : LiftSmooth g)
    (hrep : ordinaryLift u =ᵐ[liftMeasure] g) :
    ∃ f, ContDiff ℝ ∞ f ∧ u =ᵐ[volume] f :=
  (Measure.ae_ae_of_ae_prod $ Measure.measurePreserving_swap.quasiMeasurePreserving.ae $ (lift_ae u).symm.trans hrep).exists.elim fun θ hq' ↦
  ⟨_, by simpa [Function.comp_def, localFieldLift] using (hg (0, θ)).comp $ contDiff_prodMk_left 0, hq'⟩
end EulerMeanOrdinaryLift
namespace EulerMeanSmoothRepresentative
open EulerMeanOrdinaryLift EulerCylinderSpatialMean EulerCylinderSmoothOrbit EulerMetricHeatEnergy
abbrev SmoothOrbit (u : L2) :=
  ContDiff ℝ ∞ (translation · u)

def coordinateTuple {n} (w : Fin n → Fin 4) : Fin n → Space :=
  fun i ↦ (standardDirection $ w i).1

variable (q : ℕ) (u) (hu : SmoothOrbit u) (x : Space)
include hu
theorem ordinaryLift_smooth :
    EulerCylinderSmoothOrbit.SmoothOrbit $ ordinaryLift u := by
  convert ordinaryLift.contDiff.comp $ hu.comp contDiff_fst
  exact embedding_translate ..

theorem exists_smooth_representative :
    ∃ f, ContDiff ℝ ∞ f ∧ u =ᵐ[volume] f :=
  let ⟨f,hf,hae⟩ := EulerCylinderSmoothOrbit.exists_smooth_representative _ $ ordinaryLift_smooth u hu
  exists_smooth_of_lift u f hf hae

def representative :=
  Classical.choose $ exists_smooth_representative u hu

theorem representative_smooth :
    ContDiff ℝ ∞ $ representative u hu :=
  (exists_smooth_representative u hu).choose_spec.1

theorem representative_ae :
    u =ᵐ[volume] representative u hu :=
  (exists_smooth_representative u hu).choose_spec.2

variable {u hu} in
theorem representative_unique
    {f} (hf : Continuous f) (hrep : u =ᵐ[volume] f) :
    representative u hu = f :=
  Measure.eq_of_ae_eq ((representative_ae u hu).symm.trans hrep)
    (representative_smooth u hu).continuous hf

def ordinarySobolev :=
  sobolev q (ordinaryLift u) $ ordinaryLift_smooth u hu

@[simp] theorem ordinarySobolev_value :
    value (ordinarySobolev q u hu) = ordinaryLift u := sobolev_value ..

theorem ordinarySobolev_coordinate w :
    (ordinarySobolev q u hu).val w = ordinaryLift
      (iteratedFDeriv ℝ w.1 (translation · u) 0
        $ coordinateTuple w.2) := by
  simp [ordinarySobolev, sobolev, embedding_translate]
  erw [wordDerivative_comp_clm ordinaryLift $ hu.comp contDiff_fst]
  exact congrArg _ $ DFunLike.congr_fun ((fst ℝ Space ℝ).iteratedFDeriv_comp_right hu 0 natCastLeInftyPS) _

theorem ordinarySobolev_norm_le :
    ‖ordinarySobolev q u hu‖ ≤ √period * ∑ n ∈ range (q+1),
      ‖iteratedFDeriv ℝ n (translation · u) 0‖ := by
  rw [Submodule.coe_norm, pi_norm_le_iff_of_nonempty]
  intro
  grw [ordinarySobolev_coordinate, le_opNorm, embedding_norm, ContinuousMultilinearMap.unit_le_opNorm, ← single_le_sum]
  simp
  simp
  omega
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro
  exact standardDirection_norm _ ▸ norm_fst_le _

end EulerMeanSmoothRepresentative
open EulerMeanSmoothRepresentative EulerMeanOrdinaryLift
namespace EulerSmoothFieldSobolevTime
omit [CompactSpace K]
variable (A : K → SmoothL2Field Space) (hA : ∀ n, Continuous fun t ↦ (A t).jetLp n) (q : ℕ)
include hA in
theorem ordinarySobolev_continuous :
    Continuous fun t ↦ ordinarySobolev q (A t).toLp (A t).translation_contDiff := by
  refine continuous_induced_rng.2 $ continuous_pi fun w ↦ ?_
  simp [ordinarySobolev_coordinate]
  refine ordinaryLift.continuous.comp $ (continuous_eval_const _).comp ?_
  convert (multilinearBundling volume _).continuous.comp $ hA w.1 using 1
  ext t v : 3
  filter_upwards [(A t).iteratedFDeriv_translation_ae _ 0 v, show multilinearBundling volume _ ((A t).jetLp _) v =ᵐ[volume] _ from coeFn_compLp .., (A t).jetLp_ae w.1]
  simp_all

def sobolevPath : ContinuousMap K (SobolevSpace q) :=
  ⟨fun t ↦ ordinarySobolev q (A t).toLp (A t).translation_contDiff,ordinarySobolev_continuous A hA q⟩

theorem restrict_sobolev {p q} h (A : SmoothL2Field Space) :
    restrictOperator h (ordinarySobolev p A.toLp A.translation_contDiff) =
      ordinarySobolev q A.toLp A.translation_contDiff :=
  value_injective $ by simp

end EulerSmoothFieldSobolevTime
namespace EulerMeanSobolevBoundedField
open SmoothL2Field EulerSmoothFieldSobolevTime
variable [FiniteDimensional ℝ V]
def sobolevMap : CLM (SobolevSpace 3) (BoundedContinuousFunction Space Space) :=
  (BoundedContinuousFunction.compContinuousCLM Space ℝ ⟨fun x ↦ (x,0), by fun_prop⟩).comp boundedRepresentative

def spaceField (A : SmoothL2Field Space) :=
  sobolevMap $ ordinarySobolev 3 A.toLp A.translation_contDiff

def scalarEmbedding : CLM ℝ Space :=
  smulRight (.id ℝ ℝ) $ single 0 1

def scalarField (A : SmoothL2Field ℝ) :=
  (proj 0 : CLM Space ℝ).compLeftContinuousBounded Space
    $ spaceField $ mapField scalarEmbedding A

variable (A : SmoothL2Field V)
def finiteField :=
  ∑ i : Fin $ finrank ℝ V, (smulRight (.id ℝ ℝ) $ finBasis ℝ V i).compLeftContinuousBounded Space
    (scalarField $ mapField ((finBasis ℝ V).coord i).toContinuousLinearMap A)

variable (A : K → SmoothL2Field V) (hA : ∀ n, Continuous fun t ↦ (A t).jetLp n)
variable {A} in
omit [CompactSpace K] in
include hA in
/-- Continuity of the real L² spatial jets implies continuity in the uniform field norm. -/
theorem continuous_finiteField : Continuous (finiteField $ A ·) :=
  continuous_finsetSum _ fun i _ ↦ by
    have := ordinarySobolev_continuous _ (continuous_jetLp_mapField scalarEmbedding _ $ continuous_jetLp_mapField ((finBasis ℝ V).coord i).toContinuousLinearMap A hA) 3
    unfold scalarField spaceField
    fun_prop

open ContinuousMultilinearMap in
local instance {n} : FiniteDimensional ℝ $ CMLM n Space V :=
  .of_injective toMultilinearMapLinear toMultilinearMap_injective

end EulerMeanSobolevBoundedField
namespace EulerMeanClassicalWordBounds
open Fin EulerStrongSmoothJet
variable {ι : Type*} (directions : ι → Space) (u) (hu : SmoothOrbit u) {n} (w : Fin n → ι)
def ordinaryWord :=
  wordDerivative directions (translation · u) w 0

include hu
theorem ordinaryWord_translation a :
    translation a (ordinaryWord directions u w) =
      wordDerivative directions (translation · u) w a :=
  orbit_wordDerivative directions translation_add hu w a

theorem ordinaryWord_smooth : SmoothOrbit $ ordinaryWord directions u w := by
  simpa [SmoothOrbit, ordinaryWord_translation, hu] using wordDerivative_contDiff directions hu w

theorem representative_word x :
    wordDerivative directions (representative u hu) w x =
      representative (ordinaryWord directions u w) (ordinaryWord_smooth directions u hu w) x := by
  induction n generalizing u
  · simp [ordinaryWord, wordDerivative_zero]
  cases w using snocCases
  rename_i ih w i
  have hr := representative_smooth u hu
  simp [wordDerivative_snoc directions _ hr, ← representative_unique (hu := ordinaryWord_smooth directions u hu ![i]) (directional_contDiff _ hr _).continuous $ lp_derivative_ae volume _ _ (fun t ↦ (translation_ae _ u).trans $ (measurePreserving_add_right volume _).quasiMeasurePreserving.ae_eq_comp $ representative_ae u hu) (by simpa [HasLineDerivAt, ordinaryWord, wordDerivative, iteratedFDeriv_one_apply] using (hu.differentiable nofun 0).hasFDerivAt.hasLineDerivAt _) fun y ↦ (hr.differentiable nofun y).hasFDerivAt.hasLineDerivAt _, ih]
  simp [↓ordinaryWord_translation directions u hu, ordinaryWord, ↓wordDerivative_snoc directions _ hu, wordDerivative, iteratedFDeriv_one_apply]
  rfl

def _root_.EulerMeanSmoothRepresentative.smoothL2Field : SmoothL2Field Space where
  field := representative u hu
  smooth := representative_smooth u hu
  integrable _ := (Lp.memLp _).ae_eq $ tensorLpReassembly_eq_ae _ _ fun _ ↦ (representative_ae _ _).trans $ .of_forall fun _ ↦ (representative_word ..).symm

@[simp] theorem _root_.EulerMeanSmoothRepresentative.smoothL2Field_toLp :
    (smoothL2Field u hu).toLp = u :=
  Lp.ext $ (smoothL2Field u hu).toLp_ae.trans (representative_ae u hu).symm

-- Keep the smoothness witness visible when packet clients match the Sobolev lift.
attribute [irreducible] ordinarySobolev
end EulerMeanClassicalWordBounds
-- Merged_MeanClassicalConstraints
-- Merged_CylinderScalarTime
open EulerCylinderAnglePrimitive Function
namespace EulerCylinderSpatialMean
variable (f : LiftDomain → V)
def rawMean (y : Space) :=
  period⁻¹ • ∫ s in 0..period, f (y,s)

theorem rawMean_continuous (hf : Continuous f) :
    Continuous $ rawMean f :=
  by
  unfold rawMean
  fun_prop

def mean : CylinderL2 E →L[ℝ] SpatialL2 E := period⁻¹ • embedding.adjoint

theorem mean_embedding (u : SpatialL2 E) : mean (embedding u) = u := by
  apply ext_inner_right ℝ
  intro v
  rw [mean, smul_apply, real_inner_smul_left, adjoint_inner_left]
  simp [↓L2.inner_def, ↓integral_congr_ae $ (lift_ae u).comp₂ _ $ lift_ae v, liftMeasure, integral_fun_fst fun x ↦ ⟪u x, v x⟫, measureReal_def, ne_of_gt out, le_of_lt out]

def pathMean : CLM (CylinderPath K E) C(K,SpatialL2 E) :=
  mean.compLeftContinuous ℝ K

theorem pathMean_block_bound (directions : ι → F) q
    {f : F → CylinderPath K E} (hf : ContDiff ℝ ∞ f) n x :
    block directions q (pathMean $ f ·) n x ≤
      (period⁻¹*√period)*block directions q f n x :=
  block_comp_le hf $ le_trans norm_compLeftContinuous_le $ by simp [mean, norm_smul, abs_of_pos, embedding_norm, period_pos.out]
end EulerCylinderSpatialMean
open EulerCylinderSpatialMean EulerCylinderSmoothOrbit EulerCylinderConstantMap

namespace EulerCylinderAngleAverage
variable [CompleteSpace V]

def average : CLEnd (CylinderL2 V) :=
  angleOperator period out (fun s ↦ (translate (0,s)).toContinuousLinearMap)
    angleOrbit_continuous 1 fun u s _ ↦ by simp

omit [CompactSpace K] in
theorem pathAverage_translation a (u : CylinderPath K V) :
    average.compLeftContinuous ℝ K (pathTranslate a u) = pathTranslate a (average.compLeftContinuous ℝ K u) :=
  ContinuousMap.ext fun t ↦ symm $ map_angleIntegral period (translate a).toContinuousLinearMap (angleOrbit_continuous $ u t) $ by
    simp [translate_add, add_comm]

variable (u : CylinderL2 V) (f) (hf : Continuous f) (hrep : u =ᵐ[liftMeasure] f)
include hf hrep
theorem average_ae_rawMean :
    average u =ᵐ[liftMeasure] fun x ↦ rawMean f x.1 := by
  rcases integralField_ae (fun _ ↦ 1) continuous_const u f hf hrep with h
  simp at h
  refine h.trans $ .of_forall ?_
  rintro ⟨y, θ⟩
  induction θ using QuotientAddGroup.induction_on
  simp [integralField, rawMean, coveringMap, ← AddCircle.coe_add, -QuotientAddGroup.mk_add, intervalIntegral.integral_comp_add_left (f ⟨y, ·⟩), (show Periodic (f ⟨y, ·⟩ : ℝ → _) period by simp [Periodic]).intervalIntegral_add_eq _ 0]

theorem average_eq_zero_iff :
    average u = 0 ↔ ∀ y, ∫ s in 0..period, f (y,s) = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero, (average_ae_rawMean u f hf hrep).congr_left, (rawMean_continuous f hf).fst'.ae_eq_iff_eq liftMeasure continuous_zero]
  simp [funext_iff, rawMean, ne_of_gt out]

omit hf hrep
theorem average_fullOperator (A : Space →ᵇ CLM E U) u :
    average (fullOperatorMap A u) = fullOperatorMap A (average u) :=
  symm (map_angleIntegral period _ (angleOrbit_continuous u) fun s ↦ by
    simpa using fullOperator_translation (0,s) A u)

end EulerCylinderAngleAverage

namespace EulerCylinderScalarPrimitive
def unitVector : Space := single 0 1

theorem unitVector_norm : norm unitVector = 1 := by simp [unitVector]

def scalarEmbed := toSpanSingleton ℝ unitVector

def scalarProject := innerSL ℝ unitVector

theorem scalarProject_norm : norm scalarProject = 1 :=
  unitVector_norm ▸ innerSL_apply_norm _ _

@[simp] theorem project_embed r : scalarProject (scalarEmbed r) = r := by
  simp [scalarProject, scalarEmbed, unitVector_norm]

end EulerCylinderScalarPrimitive

-- Merged_MeanCylinderSolenoidal
/-! A genuine smooth ordinary solenoidal L² field remains solenoidal on the periodic cylinder. -/

theorem EulerMeanCylinderSolenoidal.lift_classical_divergence κ (m : Space) f
    (hf : ContDiff ℝ ∞ f) (hd : ∀ x, divergence f x = 0) z :
    ∑ i, fieldDerivative (coordinateDirection κ m i)
      (f ·.1) z i = 0 := by
  unfold fieldDerivative
  erw [((hf.differentiable nofun _).hasFDerivAt.comp 0 $ hasFDerivAt_fst.const_add _).fderiv]
  simp [coordinateDirection, ← mul_sum, ← divergence_eq_coordinate_sum, hd]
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
variable {f} in
theorem jetLp_congr {g : SmoothL2Field V} (h : f.field = g.field) n :
    f.jetLp n = g.jetLp n := by
  cases f
  cases h
  rfl

end EulerLpSmoothCoefficientProduct

-- Merged_MeanAccelerationGevrey
section
variable (T : ℝ) (hT : 0 ≤ T)
namespace EulerMeanFixedCoefficientRegularity
open EulerMeanVariationalInverse
variable {T} {F F1 : W → IccPath T (CLEnd L2)} {n} (hF : ContDiff ℝ n F)

include hF
theorem contDiff_solenoidalFrame :
    ContDiff ℝ n (solenoidalFrame $ F ·) := (((compL ℝ solenoidalSpace L2 L2).flip solenoidalSpace.subtypeL).compLeftContinuous ℝ $ EvolutionInterval T).contDiff.comp hF

variable (hF1 : ContDiff ℝ n F1)
include hF1
theorem contDiff_fixedMeanPrimitive :
    ContDiff ℝ n fun p ↦ fixedMeanPrimitive T hT (F p) $ F1 p :=
  by apply_rules [contDiff_const.clm_comp, contDiff_productDerivative, contDiff_solenoidalFrame]

end EulerMeanFixedCoefficientRegularity

section
variable (ι) (q : ℕ)
def EulerTimeLpGramSobolev.gramBlockCost c Rc C D :=
  inverseBlockCost ι q c⁻¹ Rc (3*C^2) D

def EulerMeanTranslatedGevrey.operatorAmplitude CF CF1 CH CM CA L :=
  9*(T*CF1+CF)^2*(1+(T^2/2)*CH+T*(CM+abs L * CA))

namespace EulerMeanFixedSobolevGevrey
open EulerMeanTranslatedGevrey
def operatorBlockAmplitude T Rc CF CF1 CH CM CA L :=
  sobolevCoefficientAmplitude ι q Rc $ operatorAmplitude T CF CF1 CH CM CA L

def forcingBlockAmplitude T Rc CF CF1 Cf :=
  3*sobolevCoefficientAmplitude ι q Rc (T*(T*CF1+CF))*Cf

end EulerMeanFixedSobolevGevrey
end

theorem EulerGramNaturality.acceleration_intertwines {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (A : CLM U V) (B : CLM E F)
    {Q Q1 : CLM U E} {R R1 : CLM V F}
    {c} hc (hQ : ∀ u, c*norm u^2 ≤ ‖Q u‖^2)
    {d} hd (hR : ∀ v, d*norm v^2 ≤ ‖R v‖^2)
    (hforward : ∀ u, R (A u) = B (Q u)) (hforward1 : ∀ u, R1 (A u) = B (Q1 u))
    (hAdj : ∀ f, adjoint R (B f) = A (adjoint Q f)) {f v} :
    gramInverse hd hR (adjoint R $ B f-(2 : ℝ) • R1 (A v)) =
      A (gramInverse hc hQ $ adjoint Q $ f-(2 : ℝ) • Q1 v) := by
  rw [hforward1, ← map_smul, ← map_sub, hAdj, ← gram_inverse_apply hc hQ $ adjoint Q _, inverse_gram_apply]
  erw [← hAdj, ← hforward, inverse_gram_apply]

namespace EulerTimeLpAccelerationForcing

variable (Q Q1 : W → IccPath T (CLM U E)) (f : W → TimeLp T E) (v : W → TimeLp T U)

def forcing x :=
  (timeMultiplier hT $ Q x).adjoint
    $ f x - (2 : ℝ) • timeMultiplier hT (Q1 x) (v x)

variable {T Q Q1 f v} in
theorem forcing_contDiff {n}
    (hQ : ContDiff ℝ n Q) (hQ1 : ContDiff ℝ n Q1)
    (hf : ContDiff ℝ n f) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (forcing T hT Q Q1 f v) :=
  (contDiff_adjoint $ contDiff_timeMultiplier T hT Q hQ).clm_apply
    $ hf.sub $ .const_smul 2 $ (contDiff_timeMultiplier T hT Q1 hQ1).clm_apply hv

end EulerTimeLpAccelerationForcing

section
open EulerTimeLpAccelerationForcing EulerTimeLpGramSobolev EulerTransverseGramPath EulerContinuousPathComposition
variable (directions : ι → W) (hd : ∀ i, ‖directions i‖ ≤ 1) (q) (T : ℝ) (Q Q1 : W → IccPath T (CLM U E))
  (c) (hc : 0 < c) (hLower : ∀ x t w, c*norm w^2 ≤ ‖Q x t w‖^2) (hQ : ContDiff ℝ ∞ Q) (hQ1 : ContDiff ℝ ∞ Q1)
  (Rc R C0 C1 Cf Cv) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
  (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
  (hR : 2*gramBlockCost ι q c Rc C0 (accelerationBlockAmplitude ι q Rc C0 C1 Cf Cv)*(sobolevCoefficientRadius ι Rc+1) ≤ R)
  (hbQ : HasDerivativeMajorant Q Rc C0 0) (hbQ1 : HasDerivativeMajorant Q1 Rc C1 0) (d : ℕ) (v : W → IccPath T U) (f : W → IccPath T E)

theorem EulerContinuousAccelerationGevrey.acceleration_contDiff {n} (hQ : ContDiff ℝ n Q) (hQ1 : ContDiff ℝ n Q1) (hv : ContDiff ℝ n v) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ accelerationPath T (Q x) (Q1 x) c hc (hLower x) (v x) $ f x) :=
  .clm_apply (by
    let e x := ContinuousLinearEquiv.equivOfInverse' (coefficientMap $ gramPath T $ Q x) (coefficientMap $ gramInversePath hc $ hLower x) ?_ ?_
    convert contDiff_iff_contDiffAt.2 fun x ↦ (contDiffAt_map_inverse $ e x).comp x ((contDiff_multiplier $ contDiff_adjoint Q hQ).clm_comp $ contDiff_multiplier hQ).contDiffAt
    exact (inverse_equiv $ e _).symm
    all_goals ext; apply_rules [gram_inverse_apply, inverse_gram_apply]) $ contDiff_apply _ (contDiff_adjoint Q hQ) $ hf.sub $ .const_smul 2 $ contDiff_apply _ hQ1 hv

include hd hQ hQ1 hRc hRcR hC0 hC1 hCf hCv hR hbQ hbQ1

theorem EulerTimeLpAccelerationSobolev.solution_block_bound hT
    {f v} (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (hbf : ∀ n x, block directions q f n x ≤ Cf*majorant R d n) (hbv : ∀ n x, block directions q v n x ≤ Cv*majorant R d n) n x :
    block directions q (fun y ↦ gramSolver hT (Q y) c hc (hLower y) $ forcing T hT Q Q1 f v y) n x ≤ majorant R (d+1) n := by
  rcases contDiff_timeMultiplier T hT Q hQ with hM
  rcases timeMultiplier_bound hT hQ hbQ with hb
  rcases contDiff_adjoint hM with hA
  rcases adjoint_bound hM hb with hAb
  have := contDiff_timeMultiplier _ hT _ hQ1
  have := timeMultiplier_bound hT hQ1 hbQ1
  have := forcing_contDiff hT hQ hQ1 hf hv
  apply inverse_block_gevrey_of_tensor directions hd q (hA.clm_comp hM) _ this _ _ (inverse_operator_apply _ c hc $ gramOperator_coercive _ _ _ _ $ hLower ·) _ _ hRc _ _ _ _ hR d _
  apply gramSolution_contDiff
  assumption
  assumption
  intro
  apply operator_inverse_apply
  positivity
  unfold accelerationBlockAmplitude sobolevCoefficientAmplitude sobolevCoefficientRadius
  positivity
  intro
  apply coerciveInverse_norm_le
  convert clm_comp_bound hA hM hRc hC0 hC0 hAb hb using 1
  ring
  intros
  have := hCv
  apply le_of_le_of_eq
  apply block_clm_apply_gevrey
  pick_goal 7
  apply coefficientBlock_of_tensor_bound
  pick_goal 5
  pick_goal 14
  apply block_sub_gevrey
  pick_goal 4
  apply block_smul_gevrey
  fun_prop
  apply block_clm_apply_gevrey
  pick_goal 7
  apply coefficientBlock_of_tensor_bound
  pick_goal 5
  all_goals first
    | fun_prop
    | assumption
    | delta sobolevCoefficientAmplitude sobolevCoefficientRadius
      positivity
    | rw [abs_two, accelerationBlockAmplitude]
      ring

theorem EulerContinuousAccelerationSobolev.acceleration_block_bound
    (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f)
    (hbf : ∀ n x, block directions q f n x ≤ Cf*majorant R d n) (hbv : ∀ n x, block directions q v n x ≤ Cv*majorant R d n) n x :
    block directions q (fun y ↦ accelerationPath T (Q y) (Q1 y) c hc (hLower y) (v y) $ f y) n x ≤ majorant R (d+1) n := by
  rcases contDiff_adjoint Q hQ with hQa
  rcases contDiff_multiplier hQa with hAdj
  rcases contDiff_multiplier hQ1 with hM1
  rcases multiplier_bound hQa $ contraction_bound (by exact le_trans postcomposition_norm $ LinearMap.mkContinuous_norm_le _ zero_le_one _) hQ hbQ with hb
  apply inverse_block_gevrey_of_tensor directions hd q (hAdj.clm_comp $ contDiff_multiplier hQ) _ (hAdj.clm_apply $ hf.sub $ (hM1.clm_apply hv).const_smul (2 : ℝ)) _ (fun y ↦ multiplier $ gramInversePath hc $ hLower y) _ _ _ hRc _ _ (fun y ↦ le_trans (multiplier_norm _) $ (ContinuousMap.norm_le _ $ by positivity).2 fun t ↦ gramInverse_norm hc $ hLower y t) _ hR d
  · intros
    have := multiplier_bound hQ1 hbQ1
    apply le_of_le_of_eq
    apply block_clm_apply_gevrey
    pick_goal 7
    apply coefficientBlock_of_tensor_bound
    pick_goal 5
    pick_goal 14
    apply block_sub_gevrey
    pick_goal 4
    apply block_smul_gevrey
    fun_prop
    apply block_clm_apply_gevrey
    pick_goal 7
    apply coefficientBlock_of_tensor_bound
    pick_goal 5
    all_goals first
      | fun_prop
      | assumption
      | delta sobolevCoefficientAmplitude sobolevCoefficientRadius
        positivity
      | rw [abs_two, accelerationBlockAmplitude]
        ring
  apply EulerContinuousAccelerationGevrey.acceleration_contDiff
  any_goals assumption
  iterate 2
    intros
    ext
    apply_rules [gram_inverse_apply, inverse_gram_apply]
  positivity
  unfold accelerationBlockAmplitude sobolevCoefficientAmplitude sobolevCoefficientRadius
  positivity
  simpa [HasDerivativeMajorant, pow_two, mul_assoc] using clm_comp_bound hAdj (contDiff_multiplier hQ) hRc hC0 hC0 hb $ multiplier_bound hQ hbQ
end
end

-- Merged_MeanSourceGevrey

open EulerMeanCoefficients
namespace EulerMeanVariationalInverse
variable {T} {F : C(Icc 0 T,CLEnd L2)} (F1 : C(Icc 0 T,CLEnd L2)) (c) (hc : 0 < c) (hLower : ∀ t v, c*norm v^2 ≤ ‖solenoidalFrame F t v‖^2) (fC : ContinuousMap (Icc 0 T) L2) (vC : ContinuousMap (Icc 0 T) solenoidalSpace)

abbrev pressurePath :=
  fC - multiplier (solenoidalFrame F) (accelerationPath _ _ (solenoidalFrame F1) c hc hLower vC fC) -
    (2 : ℝ) • multiplier (solenoidalFrame F1) vC

open EulerGramNaturality EulerMeanFixedCoefficientRegularity EulerTimeLpAccelerationForcing
theorem meanAcceleration_orbit_eq hT v f :
    (timeSolenoidalTranslation T · (meanAcceleration T hT F F1 c hc hLower v f)) =
    fun a ↦ gramSolver hT _ c hc
      (translatedFrame_lower T hLower a)
      $ forcing T hT
        (solenoidalFrame $ translatePath · F)
        (solenoidalFrame $ translatePath · F1)
        (timeTranslation T · f) (timeSolenoidalTranslation T · v) a := by
  funext a
  refine' symm $ acceleration_intertwines (timeSolenoidalTranslation T a).toContinuousLinearMap (timeTranslation T a).toContinuousLinearMap ..
  simpa [gramOperator, adjoint_inner_left] using gramOperator_coercive T hT _ c hLower
  simpa [gramOperator, adjoint_inner_left] using gramOperator_coercive T hT _ c $ translatedFrame_lower T hLower a
  all_goals try apply adjoint_intertwine _ (⟨_, timeSolenoidalTranslation_neg_cancel T a ·⟩)
  all_goals exact timeMult_cov T hT _ _ fun t u ↦ translateOperator_translation a _ u

theorem meanAccelerationPath_orbit_eq :
    (coordinatePathTranslation T · (accelerationPath T _ (solenoidalFrame F1) c hc hLower vC fC)) =
      fun a ↦ accelerationPath T _
        (solenoidalFrame $ translatePath a F1) c hc (translatedFrame_lower T hLower a)
        (coordinatePathTranslation T a vC) $ pathTranslation T a fC := by
  funext a
  ext1 t
  exact symm $ acceleration_intertwines
    (solenoidalTranslation a).toContinuousLinearMap (translation a).toContinuousLinearMap
    hc (hLower t) hc (translatedFrame_lower T hLower a t)
    (translateOperator_translation a (F t) ·) (translateOperator_translation a _ ·) (adjoint_intertwine _
    (⟨solenoidalTranslation (-a) ·, by simp [solenoidalTranslation_add]⟩) _ _ _ (translateOperator_translation a _ ·))

theorem framePathApply_translation :
    (pathTranslation T · (multiplier (solenoidalFrame F) vC)) = fun a ↦ multiplier (solenoidalFrame $ translatePath a F) (coordinatePathTranslation T a vC) := by
  ext : 2
  exact symm (translateOperator_translation ..)

variable {vC} in

theorem framePathApply_translation_contDiff {n}
    (hF : ContDiff ℝ n (translatePath · F))
    (hv : ContDiff ℝ n (coordinatePathTranslation T · vC)) :
    ContDiff ℝ n (pathTranslation T · (multiplier (solenoidalFrame F) vC)) := by
  rw [framePathApply_translation]
  apply EulerContinuousPathCalculus.contDiff_apply
  apply contDiff_solenoidalFrame
  all_goals assumption

end EulerMeanVariationalInverse

namespace EulerMeanScalarPressure
open EulerMeanPressure

variable (T) (p : IccPath T L2) (hp : ContDiff ℝ ∞ (pathTranslation _ · p)) (t : EvolutionInterval T)
variable {T} in
def pathRepresentative :=
  representative _ $ pathTranslation_evaluation_contDiff T p hp t

theorem pathRepresentative_smooth :
    ContDiff ℝ ∞ (pathRepresentative p hp t) := representative_smooth _ _

variable {p} in
theorem pathRepresentative_ae :
    p t =ᵐ[volume] pathRepresentative p hp t := representative_ae _ _

variable (F : SmoothCoefficientPath (Icc 0 T) $ CLEnd Space) (p : ContinuousMap (Icc 0 T) L2) (hR : ContDiff ℝ ∞ (pathTranslation _ · p))

def pressureScalar (t : Icc 0 T) : Space → ℝ :=
  radialPotential fun x ↦ (F t x).adjoint $ pathRepresentative p hR t x

variable {T F p} in
theorem pressureScalar_spec (hp : ∀ t, (multiplier $ F t).adjoint (p t) ∈ EulerMeanSolenoidal.gradientSpace) t :
    ContDiff ℝ ∞ (pressureScalar T F p hR t) ∧
    ∀ x, gradient (pressureScalar T F p hR t) x =
      (F t x).adjoint (pathRepresentative p hR t x) :=
  (gradientSpace_radial_potential (hp t) ((multiplier_adjoint _ (adjointField _) fun _ ↦ rfl) ▸
      (multiplier_ae ..).trans $ (pathRepresentative_ae ..).mono fun _ ↦ congrArg _)
    $ (contDiff_adjoint $ F.smooth t).clm_apply
      $ pathRepresentative_smooth ..).imp_right And.right

end EulerMeanScalarPressure

end
