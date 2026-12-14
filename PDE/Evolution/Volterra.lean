import PDE.FourierElliptic.PressureInverse

/-!
# Volterra convolution, interpolation and Sobolev heat flow

Volterra convolution operators and their fixed points, limits of integral paths, Sobolev–Cauchy
interpolation, and the heat semigroup on cylinder Sobolev spaces with its generator.
-/

/-- The closed interval of a time evolution. -/
abbrev EvolutionInterval (T : ℝ) := Set.Icc 0 T

abbrev IccPath T (E : Type*) [TopologicalSpace E] := ContinuousMap (EvolutionInterval T) E

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
noncomputable section
open scoped ContDiff RealInnerProductSpace Topology ENNReal
open EulerCoerciveProjection EulerCylinderSobolevSpace EulerGaussianCylinderHeat EulerInverseRegularity EulerLiftedGradientSpace MeasureTheory Metric Real Set ContinuousLinearMap Filter Function intervalIntegral L2 LipschitzWith EulerLpConvergence

-- Merged_VolterraConvolution
namespace EulerVolterraConvolution

open ContinuousMap
/-! A genuine singular-kernel Volterra convolution on continuous Banach-valued paths. -/

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T) (hT : 0 ≤ T) (K : ℝ → CLM Y X) (k) (hK : ContinuousOn (fun p ↦ K p.1 p.2) $ Ioi 0 ×ˢ univ) (hk : IntegrableOn k $ Ioc 0 T) (hk0 : ∀ r ∈ Ioc 0 T, 0 ≤ k r) (hbound : ∀ r ∈ Ioc 0 T, ∀ y, ‖K r y‖ ≤ k r * norm y) (f : IccPath T Y) (t : EvolutionInterval T)

open Finset in
theorem clm_apply_absolutelyContinuous {a b} {A : ℝ → CLM Y X} {u}
    (hA : AbsolutelyContinuousOnInterval A a b)
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ A t $ u t) a b := by
  rcases hA.exists_bound with ⟨C, hC⟩
  rcases hu.exists_bound with ⟨D, hD⟩
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity) (mem_inf_of_right fun _ hnI ↦ ?_) $ by simpa using (Tendsto.const_mul C hu).add $ Tendsto.const_mul D hA
  simp [mul_sum, ← sum_add_distrib]
  gcongr with i hi
  have := hnI.1 i hi
  exact le_trans (dist_triangle ..) $ add_le_add (le_trans ((A _).dist_le_opNorm _ _) $ by
      gcongr
      exact hC _ this.1) $ by
    simpa [dist_eq_norm, mul_comm] using le_opNorm_of_le (A _ - A _) $ hD _ this.2

variable {T} in
/-- Continuous extension of a compact-interval path by clamping its time argument. -/
def extendPath t := f $ projIcc 0 T hT t

/-- A derivative of a time path, with one-sided values at the endpoints. -/
abbrev _root_.IccPath.HasDerivative {T} (hT : 0 ≤ T)
    (u : IccPath T Y) (v : EvolutionInterval T → Y) :=
  ∀ t : EvolutionInterval T, HasDerivWithinAt (extendPath hT u) (v t) (EvolutionInterval T) t

open scoped BoundedContinuousFunction in
/-- The pointwise time equation for a path of bounded continuous fields. -/
abbrev _root_.IccPath.HasPointwiseDerivative {T Z} [TopologicalSpace Z]
    (hT : 0 ≤ T) (u v : IccPath T $ BoundedContinuousFunction Z Y) :=
  ∀ t ∈ EvolutionInterval T, ∀ x, HasDerivWithinAt (extendPath hT u · x)
    (extendPath hT v t x) (EvolutionInterval T) t

section
omit [NormedSpace ℝ Y]
/-- The clamped extension of a continuous path is continuous. -/
theorem extendPath_continuous : Continuous $ extendPath hT f := by
  unfold extendPath
  fun_prop

/-- The clamped extension is bounded by the actual uniform path norm. -/
theorem extendPath_norm_le  t : ‖extendPath hT f t‖ ≤ norm f :=
  norm_coe_le_norm ..
end

/-- The fixed-domain integrand for a causal, possibly singular, time convolution. -/
def causalIntegrand
    r :=
  (Iic t.val).indicator (fun r ↦ K r $ extendPath hT f $ t - r) r

variable {T K k f} in
include hk0 hbound in
/-- The causal integrand is bounded by an integrable scalar kernel times the path norm. -/
theorem causalIntegrand_bound :
    ∀ᵐ r ∂volume.restrict $ Ioc 0 T, ‖causalIntegrand T hT K f t r‖ ≤ k r * norm f :=
  ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
    unfold causalIntegrand
    grw [norm_indicator_le_norm_self, hbound r hr, extendPath_norm_le]
    bound

include hK hk hk0 hbound in
/-- The actual causal kernel integral is a Bochner-integrable Banach-valued function. -/
theorem causalIntegrand_integrable :
    Integrable (causalIntegrand T hT K f t) $ volume.restrict $ Ioc 0 T :=
  (hk.mul_const _).mono' (((hK.comp (continuous_id.prodMk $ (extendPath_continuous ..).comp $ continuous_sub_left _).continuousOn fun _ ↦ And.imp_right fun _ ↦ trivial).aestronglyMeasurable measurableSet_Ioc).indicator measurableSet_Iic) $ causalIntegrand_bound hT hk0 hbound t

/-- The actual causal convolution as a continuous path. -/
def convolution :=
  mk (∫ r in Ioc 0 T, causalIntegrand T hT K f · r) $ continuous_iff_continuousAt.2 fun t ↦ continuousAt_of_dominated
    (.of_forall fun t ↦ (causalIntegrand_integrable T hT K k hK hk hk0 hbound f t).1)
    (.of_forall $ causalIntegrand_bound hT hk0 hbound) (hk.mul_const _) $ (Measure.ae_ne _ t.val).mono fun r hr ↦ ContinuousOn.continuousAt_indicator (by unfold extendPath; fun_prop) (hr $ frontier_le_subset_eq continuous_const continuous_subtype_val ·)

/-- The scalar mass of an integrable time-kernel bound on the chosen time interval. -/
def kernelMass := ∫ r in Ioc 0 T, k r

variable [CompleteSpace X] (a : IccPath T X) (F : EvolutionInterval T → X → Y) (hF : Continuous fun p : EvolutionInterval T × X ↦ F p.1 p.2)
/-- Pointwise application of an actual continuous time-dependent nonlinearity to a path. -/
def pathNonlinearity
    (u : IccPath T X) :=
  mk (fun t ↦ F t $ u t) $ by fun_prop

include hK hk hk0 hbound hF in
/-- An actual continuous mild solution exists by contraction of the explicitly defined Volterra integral. -/
theorem exists_mild_solution
    R M L (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hFM : ∀ t x, norm x ≤ R → ‖F t x‖ ≤ M)
    (hFL : ∀ t x y, norm x ≤ R → norm y ≤ R → ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hbudget : norm a + kernelMass T k * M ≤ R) (hsmall : kernelMass T k * L < 1) :
    ∃ u : IccPath T X, norm u ≤ R ∧ ∀ t,
      u t = a t + ∫ r in 0..t,
        K r (F (projIcc 0 T hT $ t - r) $ u $ projIcc 0 T hT $ t - r) :=
  have hkM : 0 ≤ kernelMass T k := setIntegral_nonneg measurableSet_Ioc hk0
  let C := convolution T hT K k hK hk hk0 hbound
  have B f : ‖C f‖ ≤ kernelMass T k * norm f :=
    (norm_le _ $ by positivity).2 fun t ↦ le_of_le_of_eq (norm_integral_le_of_norm_le (hk.mul_const _) $ causalIntegrand_bound hT hk0 hbound t) $ integral_mul_const ..
  have Lin f g : C f - C g = C (f - g) := by
    ext
    simp [C, convolution, ← integral_sub', causalIntegrand_integrable T hT K k hK hk hk0 hbound]
    simp [causalIntegrand, indicator_sub, extendPath]
  let ⟨u, hu, hfix, _⟩ := ContractingWith.exists_fixedPoint' (K := .mk _ $ mul_nonneg hkM hL) (f := fun u ↦ a + C (pathNonlinearity T F hF u)) isClosed_closedBall.isComplete (fun u hu ↦ by
    grw [mem_closedBall_zero_iff, norm_add_le, B, ← hbudget]
    gcongr
    exact (norm_le _ hM).2 fun t ↦ hFM t _ $ le_trans (norm_coe_le_norm _ t) hu) ⟨hsmall, of_dist_le_mul fun u v ↦ by
    simp [Subtype.dist_eq, dist_eq_norm, mul_assoc, Lin, MapsTo.restrict]
    grw [B]
    gcongr
    exact (norm_le _ $ by positivity).2 fun t ↦ le_trans (hFL t _ _ (le_trans (norm_coe_le_norm _ t) u.2) $ le_trans (norm_coe_le_norm _ t) v.2) $ mul_le_mul_of_nonneg_left (norm_coe_le_norm (u.1 - v.1) t) hL⟩ (mem_closedBall_self hR) $ edist_ne_top _ _
  ⟨u, hu, fun t ↦ by
    rw [← integral_indicator t.2, integral_of_le hT]
    nth_rw 1 [← hfix]
    rfl⟩
end EulerVolterraConvolution
open EulerVolterraConvolution

-- Merged_IntegralPathLimit

-- Merged_SobolevCauchyInterpolation
namespace EulerSobolevCauchyInterpolation

open Fin Nat ContinuousMap EulerLiftedWeakDerivative Finset

theorem cauchy_restrict_of_value {s q} (hq : q < s) T M (u : ℕ → IccPath T (SobolevSpace s)) (hu : ∀ k, ‖u k‖ ≤ M) (h0 : CauchySeq ((valueOperator s).compLeftContinuous ℝ (EvolutionInterval T) $ u ·)) :
    CauchySeq ((restrictOperator hq.le).compLeftContinuous ℝ (EvolutionInterval T) $ u ·) := by
  have H  n hn w : CauchySeq ((wordOperator ⟨⟨n, lt_succ_of_lt hn⟩, w⟩).compLeftContinuous ℝ (EvolutionInterval T) $ u ·) := by
    induction n
    exact Subsingleton.elim elim0 w ▸ h0
    rename_i ih
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 $ squeeze_zero (fun _ ↦ dist_nonneg) (fun ⟨m, k⟩ ↦ ?_) $ by simpa [← sqrt_mul] using ((cauchySeq_iff_tendsto_dist_atTop_0.1 $ ih (by omega) $ tail w).mul_const $ M + M).sqrt
    simp only [dist_eq_norm, ← map_sub]
    refine (norm_le _ $ sqrt_nonneg _).2 fun t ↦ le_sqrt_of_sq_le ?_
    have hp := translation_derivative_pairing _ _ _ (word_hasDerivAt ((u m - u k) t) ?_ (tail w) _) $ word_hasDerivAt ((u m - u k) t) hn w $ w 0
    rw [cons_self_tail, real_inner_self_eq_norm_sq] at hp
    erw [hp]
    grw [neg_le_abs, abs_real_inner_le_norm]
    gcongr
    exact (norm_coe_le_norm _ t).trans_eq' rfl
    refine le_trans (word_norm_le ..) ?_
    grw [norm_coe_le_norm, _root_.norm_sub_le, hu, hu]
    omega
  refine cauchySeq_iff_tendsto_dist_atTop_0.2 $ squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) $ by simpa using tendsto_finsetSum univ fun (w : SobolevWord q) _ ↦ cauchySeq_iff_tendsto_dist_atTop_0.1 $ H w.1 (by omega) w.2
  exact (dist_le $ by positivity).2 fun t ↦ (dist_pi_le_iff $ by positivity).2 fun w ↦ (le_trans (dist_apply_le_dist t) $ single_le_sum (fun w _ ↦ dist_nonneg) $ mem_univ w).trans_eq' rfl
end EulerSobolevCauchyInterpolation

-- Merged_VolterraFixedPoint

-- Merged_SobolevHeat
section
variable (q) (v w : NNReal) (hv : 0 < v) (hq : 2 ≤ q) (ν T : ℝ) (hn : 0 < ν) (u : SobolevSpace q)
/-- All derivative words of the heat-smoothed field; the top-order words use the gained derivative. -/
def EulerSobolevSmoothing.smoothingDerivative : SobolevWord (q+1) → LiftL2
  | ⟨⟨0, _⟩, w⟩ => cylinderHeat v $ word u q.zero_le w
  | ⟨⟨n+1, _⟩, w⟩ => if h : n+1 ≤ q then cylinderHeat v $ word u h w
    else (cylinderHeat_one_derivative hv (word u (by omega) $ Fin.tail w) $ w 0).choose
open EulerSobolevSmoothing Continuous LinearMap ContinuousMap
namespace EulerSobolevHeat

theorem liftOperator_bound {q} A
    hA
    (h : ∀ f, ‖A f‖ ≤ ‖f‖) u :
    ‖liftOperator q A hA u‖ ≤ norm u :=
  (pi_norm_le_iff_of_nonneg $ norm_nonneg u).mpr (le_trans (h _) $ word_norm_le u ·)

def heatOperator :=
  liftOperator q _ $ cylinderHeat_translation v

def heatGain : SobolevSpace q →L[ℝ] SobolevSpace (q + 1) :=
  mkContinuous
    ⟨⟨fun u ↦ ⟨smoothingDerivative q v hv u, ClosedSubmodule.mem_iInf.mpr fun ⟨n,w,i⟩ ↦ by
      change HasDerivAt (lineOrbit _ $ smoothingDerivative q v hv u ⟨⟨n, _⟩, w⟩) (smoothingDerivative q v hv u ⟨⟨n+1, by omega⟩, Fin.cons i w⟩) 0
      rw [show smoothingDerivative q v hv u ⟨⟨n, by omega⟩, w⟩ = cylinderHeat v (word u n.is_le w) by rcases n with ⟨_ | n, _⟩; rfl; exact dite_eq_left _, smoothingDerivative]
      split
      exact ((cylinderHeat v).hasFDerivAt.comp_hasDerivAt 0 $ word_hasDerivAt u ‹_› w i).congr_of_eventuallyEq
          $ .of_forall fun _ ↦ (cylinderHeat_translation ..).symm
      exact (cylinderHeat_one_derivative hv _ _).choose_spec.1⟩, fun _ _ ↦ value_injective $ map_add (cylinderHeat v) ..⟩, fun _ _ ↦ value_injective $ map_smul (cylinderHeat v) ..⟩
    (max ‖cylinderHeat v‖ $ gaussianAbsMoment 1 / sqrt v) fun u ↦ (pi_norm_le_iff_of_nonneg $ by positivity).2
      fun w ↦ by
        dsimp [smoothingDerivative]
        repeat' split
        iterate 2 exact (le_opNorm (cylinderHeat v) _).trans $ by gcongr; simp; exact word_norm_le ..
        refine (cylinderHeat_one_derivative hv _ _).choose_spec.2.trans ?_
        gcongr
        simp
        exact word_norm_le ..

variable {q}
theorem heatOperator_bound :
    ‖heatOperator q v u‖ ≤ norm u :=
  liftOperator_bound _ _ (fun f ↦ by simpa using (cylinderHeat v).le_of_opNorm_le (mkContinuous_norm_le _ zero_le_one _) f) u

@[simp]
theorem heatOperator_value :
    value (heatOperator q v u) = cylinderHeat v (value u) := rfl

/-- Zero variance is the identity on the complete Sobolev space. -/
@[simp]
theorem heatOperator_zero : heatOperator q 0 u = u :=
  value_injective $ by
    show heatList cylinderDirections 0 (value u) = _
    exact cylinderDirections.rec rfl fun a tail ih ↦ by simp [heatList, ih, lineHeat, lineOrbit]

theorem heatOperator_semigroup :
    heatOperator q v (heatOperator q w u) = heatOperator q (v + w) u :=
  value_injective $ cylinderHeat_semigroup ..

@[simp]
theorem heatGain_value :
    value (heatGain q v hv u) = cylinderHeat v (value u) := rfl

local instance sobolevNormedGroup q : NormedAddCommGroup $ SobolevSpace q := inferInstance

/-- A local name for the inherited Sobolev scalar structure. -/
local instance sobolevNormedSpace q : NormedSpace ℝ $ SobolevSpace q := inferInstance

variable (q)
/-- Strong continuity and contraction imply joint continuity of the Sobolev heat flow. -/
theorem heatOperator_joint_continuous :
    Continuous fun p : NNReal × SobolevSpace q ↦ heatOperator q p.1 p.2 :=
  continuous_prod_of_continuous_lipschitzWith' _ 1 (fun v ↦
    of_dist_le_mul fun u z ↦ by
      simpa [dist_eq_norm, ← map_sub] using
        heatOperator_bound ..)
    fun u ↦ subtype_mk (continuous_pi (cylinderHeat_continuous $ u.val ·)) _

/-- The positive real-time heat kernel, with zero chosen at nonpositive time. -/
def heatKernel (t : ℝ) :
    SobolevSpace q →L[ℝ] SobolevSpace (q + 1) :=
  if ht : 0 < t then
    heatGain q ⟨2 * ν * t, by positivity⟩ (mul_pos (by positivity) ht)
  else 0

/-- The scalar coefficient multiplying the inverse square root in the heat-kernel bound. -/
def parabolicConstant := gaussianAbsMoment 1 / sqrt (2 * ν)

/-- The explicit integrable majorant for one-derivative heat smoothing. -/
def parabolicKernelBound t := 1 + parabolicConstant ν * t ^ (-(1 / 2 : ℝ))

/-- The scalar parabolic majorant is nonnegative on positive times. -/
theorem parabolicKernelBound_nonneg t (ht : 0 < t) : 0 ≤ parabolicKernelBound ν t := by
  unfold parabolicKernelBound parabolicConstant
  positivity [gaussianAbsMoment_nonneg 1]

/-- The actual viscosity-scaled heat kernel satisfies the explicit inverse-square-root bound. -/
theorem heatKernel_bound t (ht : 0 < t)
    u :
    ‖heatKernel q ν hn t u‖ ≤ parabolicKernelBound ν t * norm u := by
  simp [heatKernel, ht]
  unfold heatGain
  refine le_of_opNorm_le _ (le_trans (mkContinuous_norm_le _ ?_ _) $ le_trans (max_le_add_of_nonneg (norm_nonneg _) $ by positivity [gaussianAbsMoment_nonneg 1]) $ add_le_add (mkContinuous_norm_le _ zero_le_one _) $ le_of_eq ?_) _
  positivity
  change _ / √(2 * ν * t) = _
  rw [sqrt_mul $ by positivity, rpow_neg ht.le, ← sqrt_eq_rpow, parabolicConstant]
  ring

section
variable (hT : 0 ≤ T)
include hT
/-- The scalar heat majorant is genuinely integrable at time zero. -/
theorem parabolicKernelBound_integrable :
    IntegrableOn (parabolicKernelBound ν) $ Ioc 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 $ intervalIntegrable_const.add $ (intervalIntegrable_rpow' $ by norm_num).const_mul _

/-- The exact kernel mass is T plus the square-root parabolic contribution. -/
theorem parabolicKernelBound_integral :
    (∫ t in Ioc 0 T, parabolicKernelBound ν t) = T + 2 * parabolicConstant ν * sqrt T := by
  rw [← integral_of_le hT]
  unfold parabolicKernelBound
  rw [integral_add intervalIntegrable_const $ (intervalIntegrable_rpow' $ by norm_num).const_mul _, intervalIntegral.integral_const_mul, integral_rpow $ Or.inl $ by norm_num]
  norm_num [← sqrt_eq_rpow]
  ring
end

/-- The heat kernel is jointly continuous at positive physical times. -/
theorem heatKernel_joint_continuous :
    ContinuousOn (fun p ↦ heatKernel q ν hn p.1 p.2)
      $ Ioi 0 ×ˢ univ := by
  refine continuousOn_of_forall_continuousAt fun p hp ↦ ?_
  have h0 : 0 < p.1 := hp.1
  refine ((heatGain q _ $ toNNReal_pos.2 $ mul_pos hn h0).continuous.comp $ (heatOperator_joint_continuous q).comp $ (by fun_prop : Continuous fun z : ℝ × _ ↦ (2 * ν * z.1 - ν * p.1).toNNReal).prodMk continuous_snd).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt $ half_lt_self h0] with z hz
  apply value_injective
  erw [heatKernel, dite_eq_left $ by linarith, heatGain_value]
  simp [cylinderHeat_semigroup]
  congr
  simp [max_def]
  split_ifs <;> nlinarith

/-- The free viscous heat evolution is an actual continuous path in every Sobolev space. -/
def freeHeatPath u0 :=
  mk (fun t : EvolutionInterval T ↦ heatOperator q (2 * ν * t).toNNReal u0) $ by
    have := heatOperator_joint_continuous q
    fun_prop

end EulerSobolevHeat

open Nat Finset

namespace EulerSobolevHeatGenerator

open EulerSobolevHeat

def laplacianEvaluation :=
  ∑ i, wordOperator ⟨⟨2, lt_succ_of_le hq⟩, fun _ ↦ i⟩

variable {q}
theorem laplacianEvaluation_apply :
    laplacianEvaluation q hq u =
      ∑ i, word u hq fun _ ↦ i := rfl

theorem laplacianEvaluation_bound :
    ‖laplacianEvaluation q hq u‖ ≤ 4 * norm u := by
  grw [laplacianEvaluation_apply, norm_sum_le]
  exact le_of_le_of_eq (sum_le_sum fun _ _ ↦ word_norm_le ..) $ by simp

theorem laplacianEvaluation_eq_array :
    laplacianEvaluation q hq u = arrayLaplacian (restrictOperator hq u) := rfl

def heatFlow q (ν t : ℝ) :=
  heatOperator q (2 * ν * t).toNNReal

include hq hn
theorem heatFlow_value_hasDerivAt  t (ht : 0 < t) :
    HasDerivAt (fun s ↦ value $ heatFlow q ν s u)
      (ν • laplacianEvaluation q hq (heatFlow q ν t u)) t :=
  ((realCylinderHeat_generator_pos (restrictOperator hq u) $ by positivity).scomp t $ (hasDerivAt_id t).const_mul $ 2 * ν).congr_deriv $ by
    rw [smul_smul, ← laplacianEvaluation_eq_array, laplacianEvaluation_apply, laplacianEvaluation_apply, map_sum]
    congr 1
    ring

end EulerSobolevHeatGenerator
end
