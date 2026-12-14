import PDE.Evolution.LinearDuhamel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Combinatorics.Matroid.Basic

/-!
# Isometric actions, harmonic estimates and mixed boundary problems

Differentiability of strongly continuous isometric group actions, H² harmonic estimates on ℝ³,
smooth Lp fields, and coercivity of the mixed boundary (Neumann-type) problems for the mean flow
inverse.
-/

noncomputable section
open scoped ContDiff
open EulerGevrey MeasureTheory Set

section
open scoped RealInnerProductSpace Topology
open ENNReal EulerLpConvergence EulerMeanCutoffCurl EulerMeanSolenoidal EulerNoncompactTransport EulerSmoothLimit EulerVectorCalculus Filter Fin Finset InnerProductSpace Laplacian LinearIsometry Metric EuclideanSpace

-- Merged_IsometricActionCalculus
namespace EulerIsometricAction

/-! Closed differentiability for strongly continuous linear isometric actions. -/

theorem hasFDerivAt_all {P E} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] (τ : P → LIsom E E) (hadd : ∀ a b u, τ a (τ b u) = τ (a+b) u)
    u (D : CLM P E) (h : HasFDerivAt (τ · u) D 0) a :
    HasFDerivAt (τ · u) ((τ a).toContinuousLinearMap.comp D) a := by
  simpa using (hasFDerivAt_comp_add_left (x := 0) a).1 $ by simpa [Function.comp_def, hadd] using (τ a).toContinuousLinearMap.hasFDerivAt.comp 0 h

end EulerIsometricAction

-- Merged_MeanHarmonicH2
namespace EulerMeanHarmonic

theorem gradient_coordinate (f : Space → ℝ) x i : gradient f x i = partialDerivative f i x := by
  simp [partialDerivative, ← inner_gradient_left, inner_single_right]

theorem lapSum {F} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Space → F) (hf : ContDiff ℝ ∞ f) x :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f · (single i 1)) x (single i 1) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis f $ basisFun (Fin 3) ℝ, fderiv_clm_apply $ (contDiff_infty_iff_fderiv.1 hf).2.differentiable nofun _, iteratedFDeriv_two_apply]

section
variable (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (x)
include hf
theorem laplacian_eq_coordinate_sum :
    Δ f x = ∑ i, partialDerivative (partialDerivative f i) i x := lapSum f hf x

theorem divergence_gradient_eq_laplacian :
    divergence (gradient f) x = Δ f x := by
  simp [divergence_eq_coordinate_sum, laplacian_eq_coordinate_sum f hf, ← fderiv_coordinate _ x $ (contDiff_gradient hf).differentiable nofun _, gradient_coordinate]
  rfl
end

theorem partialDerivative_sum {f : Fin 3 → Space → ℝ} (hf : ∀ i, ContDiff ℝ ∞ $ f i) j x :
    partialDerivative (fun y ↦ ∑ i, f i y) j x = ∑ i, partialDerivative (f i) j x := by
  simp [partialDerivative, fderiv_fun_sum fun i _ ↦ (hf i).differentiable nofun x]

theorem lap_shift_smul (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) x a z :
    Δ (f $ x + a • ·) z = a^2 * Δ f (x + a • z) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis _ $ basisFun (Fin 3) ℝ, iteratedFDeriv_comp_const_smul a $ contDiff_infty.1 (by fun_prop : ContDiff ℝ ∞ (f $ x + ·)) 2, mul_sum, iteratedFDeriv_comp_add_left]

theorem w_sq {w g : Space → ℝ} (hw0 : ∀ y, 0 ≤ w y) (hwi : Integrable w)
    (hwg : Integrable fun y ↦ w y * g y) (hwg2 : Integrable fun y ↦ w y * g y ^ 2)
    m (hm : (∫ y, w y * g y) = (∫ y, w y) * m) :
    (∫ y, w y) * m ^ 2 ≤ ∫ y, w y * g y ^ 2 := by
  have h1 := hwg.const_mul $ 2 * m
  have h2 := hwi.const_mul $ m ^ 2
  refine le_of_eq_of_le ?_ $ integral_mono (h1.sub' h2) hwg2 fun y ↦ by
      nlinarith [hw0 y, sq_nonneg $ g y - m]
  simp [integral_sub h1 h2, integral_const_mul, hm]
  ring
open intervalIntegral Continuous Measure IntegrableOn in
theorem exists_harmonic_quarterBall_bound :
    ∃ K, 0 ≤ K ∧ ∀ f : Space → ℝ, ContDiff ℝ ∞ f → MemLp f 2 →
      (∀ x ∈ ball 0 (1/2), Δ f x = 0) →
      ∀ x ∈ closedBall 0 (1/4), f x ^ 2 ≤ K * lpNorm f 2 volume ^ 2 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/128, 1/64, by norm_num, by norm_num⟩
  let P (z : Space) := intervalIntegral b 1 (norm z ^ 2) volume
  let w (z : Space) := b $ norm z ^ 2
  have hb := b.continuous
  have hsP : P.support ⊆ closedBall 0 (1/8) := fun z ↦ by
    contrapose!
    simp
    intro
    apply integral_zero_ae
    filter_upwards with u hu
    apply b.zero_of_le_dist
    simp [b]
    cases min_lt_iff.1 hu.1
    all_goals nlinarith [le_abs_self u]
  have hwc : HasCompactSupport w := .intro (isCompact_closedBall 0 1) fun z hz ↦ b.zero_of_le_dist $ by
    simp [b] at *
    nlinarith
  let c0 := ∫ z, w z
  have hc0 : 0 < c0 := integral_pos_of_hasCompactSupport_nonneg_nonzero (by fun_prop) hwc (fun _ ↦ b.nonneg) (x := 0) $ by simp [w, b.eventuallyEq_one.eq_of_nhds]
  use c0⁻¹, by positivity
  intro f hf hLp hharm x hx
  have := hf.continuous_fderiv nofun
  rw [le_inv_mul_iff₀ hc0]
  refine le_trans (w_sq (fun _ ↦ b.nonneg) ?K ?I ?J _ $ (eq_of_sub_eq_zero $ (integral_sub ?I $ Integrable.mul_const ?K _).symm.trans $ (integral_congr_ae $ .of_forall fun z ↦ .symm $ by
      simpa [-intervalIntegral.integral_const_mul] using integral_eq_sub_of_hasDerivAt (fun t _ ↦ ((hf.differentiable nofun _).hasFDerivAt.comp_hasDerivAt t $ ((hasDerivAt_id t).smul_const z).const_add x).const_mul $ w z) $ intervalIntegrable (by fun_prop) 0 1).trans $
    (intervalIntegral_integral_swap $ by
      rw [restrict_prod_eq_prod_univ]
      exact of_forall_sdiff_eq_zero ((by fun_prop : ContinuousOn _ _).integrableOn_compact $ isCompact_Icc.prod hwc) (by measurability) fun p hp ↦ mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h ↦ hp.2 ⟨Ioc_subset_Icc_self hp.1.1, h⟩) _).symm.trans $ integral_zero_ae $ .of_forall fun t ht ↦ by
    simp at ht
    simpa [fun z ↦ (ext_inner_right ℝ fun v ↦ by
        erw [inner_gradient_left, ((hb.integral_hasStrictDerivAt 1 _).comp_hasStrictFDerivAt z $ hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]
        simp [w, real_inner_smul_left]
        ring : gradient P z = (2 * w z) • z), mul_mul_mul_comm, MeasureTheory.integral_const_mul, fderiv_comp_smul (f := (f $ x + ·)), fderiv_comp_add_left, ne_of_gt ht.1] using (gradient_test_integration_by_parts (gradient (f $ x + t • ·)) (contDiff_gradient $ by fun_prop) P (.of_support_subset_isCompact (isCompact_closedBall _ _) hsP) $ (contDiff_infty_iff_deriv.mpr ⟨differentiable_integral_of_continuous hb, (funext $ hb.deriv_integral _ 1).symm ▸ b.contDiff⟩).comp $ contDiff_norm_sq ℝ).trans $ neg_eq_zero.2 $ integral_eq_zero_of_ae $ .of_forall fun z ↦ mul_eq_zero_of_ne_zero_imp_eq_zero fun hz ↦ by
      rw [divergence_gradient_eq_laplacian _ (by fun_prop) z, lap_shift_smul f hf, hharm _ $ by
        have := hsP hz
        simp at *
        nlinarith [norm_add_le x $ t • z, norm_smul_of_nonneg ht.1.le z], mul_zero]).trans $ integral_mul_const _ _) $ le_of_le_of_eq (integral_mono ?J (hLp.integrable_sq.comp_add_left x) fun z ↦ mul_le_of_le_one_left (sq_nonneg _) b.le_one) $ by
      simp [integral_add_left_eq_self (f · ^ 2), lpNorm_two_sq volume hLp.aestronglyMeasurable]
  all_goals exact integrable_of_hasCompactSupport (by fun_prop) $ hwc.mono $ by simp [w]
def harmonicQuarterBallConstant := Classical.choose exists_harmonic_quarterBall_bound
variable {V} [NormedAddCommGroup V] (f : Space → V)
theorem memLp_dilation (hf : MemLp f 2) (a : ℝ) (ha : a ≠ 0) :
    MemLp (f $ a • ·) 2 :=
  (memLp_two_iff_integrable_sq_norm $ hf.aestronglyMeasurable.comp_quasiMeasurePreserving $ Measure.quasiMeasurePreserving_smul volume ha).2
    $ hf.norm.integrable_sq.comp_smul ha

theorem lpNorm_dilation_sq
 (hf : AEStronglyMeasurable f volume) a (ha : 0 < a) :
    lpNorm (f $ a • ·) 2 volume ^ 2 = (a^3)⁻¹ * lpNorm f 2 volume ^ 2 := by
  erw [lpNorm_two_sq volume $ hf.comp_quasiMeasurePreserving
      $ Measure.quasiMeasurePreserving_smul volume ha.ne',
    lpNorm_two_sq volume hf]
  simpa using Measure.integral_comp_smul_of_nonneg volume (‖f ·‖^2) a (hR := le_of_lt ha)

def localL2Energy (s : Set Space) (u : L2) := ∫ x in s, ‖u x‖ ^ 2

variable (u : L2)
theorem integrable_norm_sq_L2 : Integrable (‖u ·‖ ^ 2) := (Lp.memLp u).norm.integrable_sq
theorem integral_norm_sq_L2 : (∫ x, ‖u x‖ ^ 2) = norm u ^ 2 := symm (norm_sq_eq_integral volume u)

theorem localL2Energy_le_of_decomposition s z w : localL2Energy s z ≤ 2 * localL2Energy s (z-w) + 2 * norm w^2 := by
  have hu := ((integrable_norm_sq_L2 $ z-w).integrableOn (s := s)).const_mul 2
  have hv := ((integrable_norm_sq_L2 w).integrableOn (s := s)).const_mul 2
  refine le_trans (integral_mono_ae (integrable_norm_sq_L2 z).integrableOn (hu.fun_add hv) ?_) ?_
  · filter_upwards [ae_restrict_of_ae $ Lp.coeFn_sub z w] with x hx
    rw [hx, Pi.sub_apply]
    nlinarith [norm_le_insert' (z x) $ w x, norm_nonneg $ z x, sq_nonneg $ ‖w x‖ - ‖z x - w x‖]
  simp only [integral_add hu hv, integral_const_mul]
  grw [setIntegral_le_integral (integrable_norm_sq_L2 w) $ .of_forall fun _ ↦ sq_nonneg _, integral_norm_sq_L2]
  rfl

end EulerMeanHarmonic

-- Merged_LpSmoothField

namespace EulerLpTranslation
open EulerIsometricAction EulerLpDerivative ContinuousLinearMap
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev L2Space V [NormedAddCommGroup V] := Lp V 2 (volume : Measure Space)

variable (f : Space → V) (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
def compactDerivative :
    L2Space $ CLM Space V :=
  ((hf.continuous_fderiv nofun).memLp_of_hasCompactSupport
    $ hc.fderiv ℝ).toLp $ fderiv ℝ f

theorem compactField_hasFDerivAt :
    HasFDerivAt (translation · ((hf.continuous.memLp_of_hasCompactSupport hc).toLp f))
      (derivativeBundling volume $ compactDerivative f hc hf) 0 := by
  rcases hc.exists_pos_le_norm with ⟨R, -, hR⟩
  rcases hf.lipschitzWith_of_hasCompactSupport hc nofun with ⟨C, hC⟩
  refine hasFDerivAt_of_dominated volume (fun a x ↦ f $ x+a) (fun a ↦ (translation_ae a _).trans $ (measurePreserving_add_right volume a).quasiMeasurePreserving.ae $ MemLp.coeFn_toLp _) _ ((MemLp.coeFn_toLp _).mono fun x hx ↦ ((hasFDerivAt_comp_add_left x).2 $ by simpa using (hf.differentiable nofun x).hasFDerivAt).congr_fderiv hx.symm) ((closedBall 0 $ R+1).indicator fun _ ↦ C) (memLp_indicator_const 2 measurableSet_closedBall _ $ .inr measure_closedBall_lt_top.ne) (.of_forall $ indicator_nonneg fun _ _ ↦ C.2) ?_
  filter_upwards [ball_mem_nhds 0 one_pos] with a ha
  filter_upwards with x
  classical
  rw [indicator_apply]
  split_ifs with hx
  · simpa using hC.norm_sub_le (x+a) x
  · simp at hx ha
    simp [hR x $ by linarith, hR (x+a) $ by linarith [norm_le_add_norm_add x a]]

def cutoff n x := spatialBump $ cutoffScale n • x

theorem cutoff_smooth n : ContDiff ℝ ∞ $ cutoff n :=
  spatialBump.contDiff.comp $ contDiff_id.const_smul $ cutoffScale n

theorem cutoff_compact n : HasCompactSupport $ cutoff n :=
  spatialBump.hasCompactSupport.comp_smul (cutoffScale_pos n).ne'

theorem cutoff_bounds n (x : Space) : 0 ≤ cutoff n x ∧ cutoff n x ≤ 1 :=
  ⟨spatialBump.nonneg, spatialBump.le_one⟩

theorem cutoff_derivative_bound : ∃ M, 0 ≤ M ∧
    ∀ n x, ‖fderiv ℝ (cutoff n) x‖ ≤ M * cutoffScale n := by
  rcases spatialBump.contDiff.lipschitzWith_of_hasCompactSupport spatialBump.hasCompactSupport one_ne_zero with ⟨M, hM⟩
  use M, M.2
  intro n x
  have := cutoffScale_pos n
  erw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos this, mul_comm]
  gcongr
  exact norm_fderiv_le_of_lipschitz ℝ hM

def cutoffField (n : ℕ) (x : Space) := cutoff n x • f x

theorem cutoffField_compact n : HasCompactSupport $ cutoffField f n :=
  (cutoff_compact n).smul_right

theorem cutoffField_tendsto x :
    Tendsto (cutoffField f · x) atTop $ 𝓝 $ f x := by
  simpa [cutoffField, cutoff, spatialBump.eventuallyEq_one.eq_of_nhds] using (spatialBump.continuous.continuousAt.tendsto.comp $ cutoffScale_tendsto.smul_const x).smul_const $ f x

include hf
theorem cutoffField_smooth n :
    ContDiff ℝ ∞ $ cutoffField f n := (cutoff_smooth n).smul hf

theorem cutoffField_fderiv_tendsto x :
    Tendsto (fun n ↦ fderiv ℝ (cutoffField f n) x) atTop $ 𝓝 $ fderiv ℝ f x := by
  rcases cutoff_derivative_bound with ⟨M, _, hM⟩
  unfold cutoffField
  simpa [cutoffField, fderiv_fun_smul ((cutoff_smooth _).differentiable nofun _) $ hf.differentiable nofun _] using (cutoffField_tendsto (fun _ ↦ fderiv ℝ f x) x).add $ (((smulRightL ℝ Space V).flip $ f x).continuous.tendsto 0).comp $ squeeze_zero_norm (hM · x) $ by simpa using cutoffScale_tendsto.const_mul M

def cutoffDerivativeLp n :=
  compactDerivative (cutoffField f n) (cutoffField_compact f n) $ cutoffField_smooth f hf n

theorem cutoffDerivativeLp_tendsto (hLp : MemLp f 2) (hDLp : MemLp (fderiv ℝ f) 2) :
    Tendsto (cutoffDerivativeLp f hf) atTop $ 𝓝 $ hDLp.toLp $ fderiv ℝ f := by
  rcases cutoff_derivative_bound with ⟨M, hM0, hM⟩
  refine tendsto_of_dominated volume _ _ (fun _ ↦ by
    unfold cutoffDerivativeLp
    exact MemLp.coeFn_toLp _) hDLp.coeFn_toLp (hDLp.norm.add $ hLp.norm.const_mul M) ?_ $ .of_forall $ cutoffField_fderiv_tendsto f hf
  filter_upwards with n
  filter_upwards with x
  erw [fderiv_fun_smul ((cutoff_smooth n).differentiable nofun x) $ hf.differentiable nofun x, add_sub_right_comm]
  refine norm_add_le_of_le (by simpa [dist_eq_norm] using dist_smul_add_one_sub_smul_le (x := fderiv ℝ f x) (y := 0) $ cutoff_bounds n x) ?_
  grw [norm_smulRight_apply, hM n x, cutoffScale_le_one n, mul_one]

end

universe u
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
structure SmoothL2Field (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : Space → V
  smooth : ContDiff ℝ ∞ field
  integrable : ∀ n : ℕ, MemLp (iteratedFDeriv ℝ n field) 2 volume

namespace SmoothL2Field
instance : CoeFun (SmoothL2Field V) fun _ ↦ Space → V := ⟨field⟩

variable (A : SmoothL2Field V)
theorem memLp : MemLp A.field 2 volume :=
  (continuousMultilinearCurryFin0 ℝ Space V).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
    $ A.integrable 0

def toLp : L2Space V := A.memLp.toLp A.field

theorem toLp_ae : toLp A =ᵐ[volume] A.field := A.memLp.coeFn_toLp

def jetLp n  :=
  (integrable A n).toLp $ iteratedFDeriv ℝ n A.field

def derivative : SmoothL2Field (CLM Space V) where
  field := fderiv ℝ A.field
  smooth := A.smooth.fderiv_right le_rfl
  integrable n := (integrable A $ n+1).congr_norm
    ((contDiff_infty_iff_fderiv.1 A.smooth).2.continuous_iteratedFDeriv $ by simp).aestronglyMeasurable
    $ .of_forall fun x ↦ norm_iteratedFDeriv_fderiv.symm

theorem translation_hasFDerivAt a :
    HasFDerivAt (translation · A.toLp)
      (derivativeBundling volume $ translation a A.derivative.toLp) a := by
  refine (hasFDerivAt_of_tendstoUniformly (tendstoUniformly_iff.2 fun ε heps ↦ ((derivativeBundling volume).continuous.continuousAt.tendsto.comp (cutoffDerivativeLp_tendsto _ A.smooth A.memLp A.derivative.memLp) |>.eventually (ball_mem_nhds _ heps)).mono fun n hn b ↦ by
        rwa [dist_eq_norm, ← comp_sub, norm_toContinuousLinearMap_comp, ← dist_eq_norm, dist_comm])
      (fun n ↦ hasFDerivAt_all _ translation_add _ _ $ compactField_hasFDerivAt _ (cutoffField_compact _ n) $ cutoffField_smooth _ A.smooth n)
      (fun b ↦ (translation b).continuous.continuousAt.tendsto.comp $ tendsto_of_dominated volume A.toLp _ (fun n ↦ MemLp.coeFn_toLp _) A.toLp_ae A.memLp.norm ?_ $ .of_forall $ cutoffField_tendsto _) a).congr_fderiv ?_
  filter_upwards with n
  filter_upwards with x
  simpa [dist_eq_norm, cutoffField] using dist_smul_add_one_sub_smul_le (x := A x) (y := 0) $ cutoff_bounds n x
  ext v : 2
  filter_upwards [derivativeBundling_ae volume (translation a A.derivative.toLp) v, translation_ae a A.derivative.toLp] with x hm ht
  erw [hm, ht]

theorem translation_contDiff :
    ContDiff ℝ ∞ fun a : Space ↦ translation a A.toLp := by
  rw [contDiff_infty]
  intro n
  induction n generalizing V
  · exact contDiff_zero.2 $ Differentiable.continuous fun a ↦ (A.translation_hasFDerivAt a).differentiableAt
  rename_i ih _ _
  exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, (derivativeBundling (V := V) volume).contDiff.comp $ ih A.derivative, A.translation_hasFDerivAt⟩

theorem norm_jetLp_zero : ‖jetLp A 0‖ = norm A.toLp := by
  simp [jetLp, toLp]
  congr 1
  exact eLpNorm_congr_norm_ae $ .of_forall fun x ↦ norm_iteratedFDeriv_zero

theorem norm_derivative_jetLp n :
    ‖A.derivative.jetLp n‖ = ‖jetLp A (n+1)‖ := by
  simp [jetLp]
  congr 1
  exact eLpNorm_congr_norm_ae $ .of_forall fun x ↦ norm_iteratedFDeriv_fderiv

theorem norm_iteratedFDeriv_translation_le n a :
    ‖iteratedFDeriv ℝ n (translation · A.toLp) a‖ ≤ ‖A.jetLp n‖ := by
  induction n generalizing V
  · simp [norm_jetLp_zero A]
  rename_i n ih _ _
  rw [← norm_iteratedFDeriv_fderiv, funext fun a ↦ (translation_hasFDerivAt A a).fderiv]
  refine le_trans ((derivativeBundling (V := V) volume).norm_iteratedFDeriv_comp_left
    A.derivative.translation_contDiff.contDiffAt $ by simp) ?_
  grw [derivativeBundling_norm_le_one volume, one_mul, ih, norm_derivative_jetLp]

theorem jetLp_ae n :
    jetLp A n =ᵐ[volume] iteratedFDeriv ℝ n A.field := (integrable A n).coeFn_toLp

theorem iteratedFDeriv_translation_ae n a v :
    iteratedFDeriv ℝ n (translation · A.toLp) a v =ᵐ[volume]
      fun x ↦ iteratedFDeriv ℝ n A.field (x+a) v := by
  induction n generalizing V
  simpa using (translation_ae a _).trans $ (measurePreserving_add_right volume a).quasiMeasurePreserving.ae A.toLp_ae
  rename_i n ih _ _
  erw [iteratedFDeriv_succ_apply_right, funext fun a ↦ (translation_hasFDerivAt A a).fderiv, (derivativeBundling volume).iteratedFDeriv_comp_left A.derivative.translation_contDiff.contDiffAt $ by simp]
  refine (derivativeBundling_ae volume _ _).trans ?_
  filter_upwards [ih A.derivative $ init v] with x hi
  erw [hi, iteratedFDeriv_succ_apply_right]
  rfl

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (L : CLM V W) (A : SmoothL2Field V)
def mapField : SmoothL2Field W where
  field := L ∘ field A
  smooth := L.contDiff.comp A.smooth
  integrable n := (compContinuousMultilinearMapL ℝ (fun _ : Fin n ↦ Space) V W L).comp_memLp' (integrable A n) |>.ae_eq
    (.of_forall fun x ↦ (iteratedFDeriv_comp_left L A.smooth.contDiffAt $ by simp).symm)

@[simp] theorem mapField_field x :
    mapField L A x = L (A x) := rfl

variable (B : SmoothL2Field V)
def addField : SmoothL2Field V where
  field := field A+field B
  smooth := A.smooth.add B.smooth
  integrable n := iteratedFDeriv_add (contDiff_infty.1 A.smooth n) (contDiff_infty.1 B.smooth n) ▸ (integrable A n).add (integrable B n)

@[simp] theorem addField_field x :
    addField A B x = A x+B x := rfl

theorem toLp_addField : (addField A B).toLp = toLp A+toLp B := by aesop

theorem jetLp_addField n :
    (addField A B).jetLp n = jetLp A n+jetLp B n := by
  simp only [jetLp, ← MemLp.toLp_add]
  congr 1
  exact iteratedFDeriv_add (contDiff_infty.1 A.smooth n) $ contDiff_infty.1 B.smooth n

def directionalField v :=
  mapField (apply ℝ V v) A.derivative

@[simp] theorem directionalField_field v x :
    directionalField A v x = fderiv ℝ A.field x v := rfl

variable {K : Type*} [TopologicalSpace K]

theorem continuous_toLp (A : K → SmoothL2Field V)
    (hA : Continuous fun t ↦ (A t).jetLp 0) : Continuous fun t ↦ (A t).toLp :=
  ((continuousMultilinearCurryFin0 ℝ Space V).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    2 volume).continuous.comp hA

theorem continuous_jetLp_mapField (L : CLM V W) (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous fun t ↦ (A t).jetLp n) n :
    Continuous fun t ↦ (mapField L $ A t).jetLp n := by
  let P := compContinuousMultilinearMapL ℝ (fun _ : Fin n ↦ Space) V W L
  refine ((P.compLpL _ _).continuous.comp $ hA n).congr fun t ↦ Lp.ext $ (P.coeFn_compLpL _).trans ?_
  filter_upwards [(mapField L $ A t).jetLp_ae n, (A t).jetLp_ae n] with x h1 h3
  simp [h1, h3, P]
  exact symm (iteratedFDeriv_comp_left L (A t).smooth.contDiffAt $ by simp)

theorem continuous_jetLp_addField {A B : K → SmoothL2Field V}
    (hA : ∀ n, Continuous fun t ↦ (A t).jetLp n)
    (hB : ∀ n, Continuous fun t ↦ (B t).jetLp n) n :
    Continuous fun t ↦ (addField (A t) $ B t).jetLp n := by
  simp [jetLp_addField]
  fun_prop

theorem continuous_jetLp_derivative (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous fun t ↦ (A t).jetLp n) n :
    Continuous fun t ↦ (A t).derivative.jetLp n := by
  let L := (continuousMultilinearCurryRightEquiv' ℝ n Space V).toContinuousLinearEquiv.toContinuousLinearMap
  refine ((L.compLpL _ _).continuous.comp $ hA $ n+1).congr fun t ↦ Lp.ext ?_
  filter_upwards [(A t).derivative.jetLp_ae n, coeFn_compLpL (𝕜' := ℝ) (F := CMLM n Space $ CLM Space V) L $ (A t).jetLp $ n+1, (A t).jetLp_ae $ n+1] with x h1 h2 h3
  simp [h1, h2, h3, iteratedFDeriv_succ_eq_comp_right, L]
  rfl

def jetField {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (n : ℕ) → SmoothL2Field V → SmoothL2Field (CMLM n Space V)
  | 0, A => mapField (continuousMultilinearCurryFin0 ℝ Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap A
  | n + 1, A => mapField
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ Space) V).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (jetField n A).derivative

end SmoothL2Field

end EulerLpTranslation

-- Merged_MeanBoundaryMixed
section
open WithLp EulerOperatorGevreyCalculus EulerSpatialCutoffs
set_option maxSynthPendingDepth 5

namespace EulerMeanGradientTest
def testSpace : Submodule ℝ (Space → Space) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, .zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' _ _ hf := ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

abbrev Test := ↥testSpace

variable (f : Test)
theorem Test.smooth : ContDiff ℝ ∞ f.1 := f.property.1

theorem Test.compact : HasCompactSupport f.1 := f.property.2

theorem Test.column_memLp i :
    MemLp (fderiv ℝ f.1 · (single i 1)) 2 volume := ((f.smooth.continuous_fderiv nofun).clm_apply continuous_const).memLp_of_hasCompactSupport
    $ f.compact.fderiv_apply ℝ _

def derivativeColumn i :=
  (f.column_memLp i).toLp _

abbrev GradientTensor := PiLp 2 (fun _ : Fin 3 ↦ L2)

def testGradient : LinMap Test GradientTensor where
  toFun f := toLp 2 (derivativeColumn f ·)
  map_add' f g := by
    ext i : 1
    simp only [PiLp.add_apply, derivativeColumn, ← MemLp.toLp_add]
    congr 1
    funext x
    simp [fderiv_add (f.smooth.differentiable nofun x) $ g.smooth.differentiable nofun x]
  map_smul' c f := by
    ext i : 1
    simp only [PiLp.smul_apply, derivativeColumn, ← MemLp.toLp_const_smul]
    congr 1
    funext x
    simp [fderiv_const_smul $ f.smooth.differentiable nofun x]

theorem opNorm_le_sum_columns {A : CLEnd Space} :
    ‖A‖ ≤ ∑ i, ‖A (single i 1)‖ := by
  apply A.opNorm_le_bound $ by positivity
  intro v
  have hv := by simpa using congrArg A ((basisFun (Fin 3) ℝ).sum_repr v).symm
  rw [hv, sum_mul]
  apply norm_sum_le_of_le
  intro i _
  grw [norm_smul, PiLp.norm_apply_le v i, mul_comm]

def homogeneousSpace := testGradient.range.topologicalClosure

instance : CompleteSpace homogeneousSpace := testGradient.range.isClosed_topologicalClosure.completeSpace_coe

def homogeneousGradient :=
  testGradient.codRestrict homogeneousSpace
    $ fun f ↦ subset_closure ⟨f, rfl⟩

theorem homogeneousGradient_dense : DenseRange homogeneousGradient := by
  rw [DenseRange, Subtype.dense_iff, ← range_comp]
  exact subset_rfl

end EulerMeanGradientTest
open EulerMeanGradientTest

namespace EulerMeanBoundary
open ContinuousLinearMap

structure Cutoff where
  field : Space → ℝ
  smooth : ContDiff ℝ ∞ field
  compact : HasCompactSupport field
instance : CoeFun Cutoff fun _ ↦ Space → ℝ := ⟨Cutoff.field⟩

def curlMatrix (A : CLEnd Space) : Space :=
  toLp 2 (fun i ↦
    (A $ single (i+1) 1) (i+2) -
      (A $ single (i+2) 1) (i+1))

theorem vectorCurl_eq_matrix {f} x
    (hf : DifferentiableAt ℝ f x) : vectorCurl f x = curlMatrix (fderiv ℝ f x) := by
  ext
  simp [vectorCurl, partialDerivative, fderiv_coordinate f x hf, curlMatrix]

theorem curlMatrix_add A B :
    curlMatrix (A+B) = curlMatrix A + curlMatrix B := by
  ext
  simp [curlMatrix]
  ring

theorem curlMatrix_smul (c : ℝ) A :
    curlMatrix (c • A) = c • curlMatrix A := by
  ext
  simp [curlMatrix]
  ring

theorem vectorCurl_lin (a b : ℝ) {f g} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    vectorCurl (a • f + b • g) = a • vectorCurl f + b • vectorCurl g := by
  funext x
  simp (disch := fun_prop) [vectorCurl_eq_matrix, fderiv_add, fderiv_const_smul, curlMatrix_add, curlMatrix_smul]

variable (χ : Cutoff)
theorem testCurl_memLp (f : Test) :
    MemLp (vectorCurl fun x ↦ χ x • f.1 x) 2 volume :=
  (contDiff_curl _ $ contDiff_euclidean.1 $ χ.smooth.smul f.smooth).continuous.memLp_of_hasCompactSupport
    $ χ.compact.of_isClosed_subset (isClosed_tsupport _) $ tsupport_curl_subset _ (isClosed_tsupport _) fun _ ↦ tsupport_mul_subset_left

def testCurl (f : Test) : L2 := (testCurl_memLp χ f).toLp _

theorem testCurl_lin (ψ κ : Cutoff) f g h (a b : ℝ)
    (H : ∀ x, κ x • h.1 x = a • χ x • f.1 x + b • ψ x • g.1 x) :
    testCurl κ h = a • testCurl χ f + b • testCurl ψ g := by
  simp only [testCurl, ← MemLp.toLp_const_smul, ← MemLp.toLp_add, H]
  congr 1
  exact vectorCurl_lin a b ((χ.smooth.smul f.smooth).differentiable nofun) $ (ψ.smooth.smul g.smooth).differentiable nofun

def cutoffBound :=
  3 * cutoffCurlConstant *
    (lpNorm χ.field ∞ volume + lpNorm (gradient χ.field) 3 volume)

theorem testCurl_bound f :
    ‖testCurl χ f‖ ≤ cutoffBound χ * ‖testGradient f‖ := by
  rw [testCurl, Lp.norm_toLp, toReal_eLpNorm (testCurl_memLp χ f).aestronglyMeasurable]
  let : HolderTriple 3 6 2 := .of_toReal $ by constructor
                                              all_goals norm_num
  have hpm := χ.smooth.continuous.memLp_top_of_hasCompactSupport χ.compact volume
  have hfm : MemLp f.1 6 volume := f.smooth.continuous.memLp_of_hasCompactSupport f.compact
  have hpd : MemLp _ 3 volume := (χ.smooth.continuous_fderiv nofun).memLp_of_hasCompactSupport $ χ.compact.fderiv ℝ
  have hfd : MemLp _ 2 volume := (f.smooth.continuous_fderiv nofun).memLp_of_hasCompactSupport $ f.compact.fderiv ℝ
  have ha : MemLp _ 2 volume := hfd.norm.mul' hpm.norm
  have hG : lpNorm (fderiv ℝ f.1) 2 volume ≤ 3 * ‖testGradient f‖ := by
    refine le_trans ?_ $ le_of_le_of_eq (sum_le_sum (s := univ) fun i _ ↦ PiLp.norm_apply_le (testGradient f) i) ?_
    · simpa [toReal_eLpNorm hfd.1, derivativeColumn, EulerMeanGradientTest.testGradient] using (EulerLpFiniteTensor.finite_norm_domination volume univ _ hfd.1 (fun i _ ↦ f.column_memLp i) 1 zero_le_one $ by simpa using fun x ↦ opNorm_le_sum_columns).2
    simp
  refine le_trans (lpNorm_mono_real ((ha.add $ hfm.norm.mul' hpd.norm).const_mul 6) fun x ↦ by
    have h1 := χ.smooth.differentiable nofun x
    have h2 := f.smooth.differentiable nofun x
    have hc i j := le_of_eq_of_le (congrArg norm $ fderiv_coordinate _ x (h1.smul h2) i $ single j 1) $ le_trans (PiLp.norm_apply_le _ i) $ unit_le_opNorm _ _ $ by simp
    refine le_trans (EulerSobolevDerivativeNorm.norm_le_sum_coordinates 3 _) $ le_trans (sum_le_sum fun i _ ↦ norm_sub_le_of_le (hc _ _) $ hc _ _) ?_
    grw [fderiv_smul h1 h2, norm_add_le]
    simp [norm_smul]
    linarith) ?_
  unfold cutoffBound cutoffCurlConstant
  erw [lpNorm_fun_natCast_mul 6, lpNorm_gradient_eq_fderiv _ χ.smooth]
  push_cast
  have := toReal_mono (by finiteness) $ eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume (f.smooth.of_le $ by simp) f.compact (p' := 6) one_le_two Module.finrank_pos $ by norm_num
  simp [toReal_eLpNorm, hfm.1, hfd.1, ← sobolevConstant.eq_1] at this
  have hA : 0 ≤ lpNorm χ.field ∞ volume := lpNorm_nonneg
  have hB : 0 ≤ lpNorm (fderiv ℝ χ.field) 3 volume := lpNorm_nonneg
  nlinarith [le_trans (lpNorm_add_le ha one_le_two) $ add_le_add (lpNorm_norm_mul_le hpm hfd) $ lpNorm_norm_mul_le hpd hfm,
    mul_nonneg sobolevConstant.coe_nonneg hA, mul_nonneg sobolevConstant.coe_nonneg hB, norm_nonneg $ testGradient f]

def cutoffCurl : CLM homogeneousSpace L2 :=
  ({toFun := testCurl χ,
    map_add' f g := by simpa using testCurl_lin χ χ χ f g (f+g) 1 1 $ by simp [smul_add],
    map_smul' c f := by simpa using testCurl_lin χ χ χ f f (c • f) c 0 $ by simp [smul_smul, mul_comm]} :
    LinMap Test L2).extendOfNorm homogeneousGradient

theorem cutoffCurl_on_test f :
    cutoffCurl χ (homogeneousGradient f) = testCurl χ f :=
  LinearMap.extendOfNorm_eq homogeneousGradient_dense ⟨_, testCurl_bound χ⟩ f

def weakPotential  := (cutoffCurl χ).adjoint

def boundaryOperator : CLEnd L2 := (cutoffCurl χ).comp $ weakPotential χ

theorem boundaryOperator_solenoidal z :
    boundaryOperator χ z ∈ solenoidalSpace := by
  simp [boundaryOperator]
  refine homogeneousGradient_dense.induction_on (weakPotential χ z) (gradientSpace.isClosed_orthogonal.preimage $ map_continuous _) fun f ↦ ?_
  rw [cutoffCurl_on_test]
  exact curl_mem_solenoidal (contDiff_euclidean.1 $ χ.smooth.smul f.smooth) $ testCurl_memLp χ f

def supportedSpace : Submodule ℝ L2 :=
  (LpToLpRestrictCLM Space Space ℝ volume 2 (tsupport χ.field)ᶜ).ker

theorem mem_supportedSpace_iff z :
    z ∈ supportedSpace χ ↔
      (z : Space → Space) =ᵐ[volume.restrict (tsupport χ.field)ᶜ] 0 :=
  Lp.ext_iff.trans $ (LpToLpRestrictCLM_coeFn ℝ _ z).congr_left.trans (Lp.coeFn_zero ..).congr_right

theorem cutoffCurl_supported u :
    cutoffCurl χ u ∈ supportedSpace χ := by
  refine homogeneousGradient_dense.induction_on u ((isClosed_ker _).preimage $ map_continuous _) fun f ↦ ?_
  rw [cutoffCurl_on_test, mem_supportedSpace_iff]
  filter_upwards [ae_restrict_of_ae (testCurl_memLp χ f).coeFn_toLp,
    ae_restrict_mem (isClosed_tsupport χ.field).measurableSet.compl] with x hx hm
  erw [hx]
  exact image_eq_zero_of_notMem_tsupport $ notMem_subset (tsupport_curl_subset _ (isClosed_tsupport _) fun _ ↦ tsupport_mul_subset_left) hm

def Cutoff.translate (χ : Cutoff) (a : Space) : Cutoff :=
  ⟨fun x ↦ χ $ x+a, χ.smooth.comp $ by fun_prop,
    χ.compact.comp_homeomorph $ .addRight a⟩

theorem cutoffCurl_lin (ψ κ : Cutoff) a b (h : ∀ x, κ x = a * χ x + b * ψ x) :
    cutoffCurl κ = a • cutoffCurl χ + b • cutoffCurl ψ :=
  DFunLike.coe_injective $ homogeneousGradient_dense.equalizer (map_continuous _) (map_continuous _) $ funext fun f ↦ by
    simpa [cutoffCurl_on_test] using testCurl_lin χ ψ κ f f f a b $ by simp [h, add_smul, mul_smul]

def mixedBoundaryOperator (ψ : Cutoff)  :=
  (cutoffCurl χ).comp $ weakPotential ψ
theorem mixedBoundaryOperator_covariant
    (φ : Homeomorph Space Space) (hphi : ContDiff ℝ ∞ φ) (hphii : ContDiff ℝ ∞ φ.symm)
    (hmp : MeasurePreserving φ volume volume) (hmpi : MeasurePreserving φ.symm volume volume)
    (s : ℝ) (B : LIsomEquiv L2 L2)
    (hB : ∀ u, B u =ᵐ[volume] fun x ↦ u $ φ x)
    (hBi : ∀ u, B.symm u =ᵐ[volume] fun x ↦ u $ φ.symm x)
    (hd : ∀ (g : Space → Space) x, Differentiable ℝ g →
      fderiv ℝ (fun y ↦ s • g (φ y)) x = fderiv ℝ g (φ x))
    (hdi : ∀ (g : Space → Space) x, Differentiable ℝ g →
      fderiv ℝ (fun y ↦ s • g (φ.symm y)) x = fderiv ℝ g (φ.symm x))
    (χ ψ chi' psi' : Cutoff)
    (hChi : ∀ x, chi' x = χ (φ x)) (hpsi : ∀ x, psi' x = ψ (φ x)) z :
    B (mixedBoundaryOperator χ ψ z) = mixedBoundaryOperator chi' psi' (B z) := by
  let G (B : LIsomEquiv L2 L2) := LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin 3 ↦ B
  have key (φ : Space ≃ₜ Space) (hp : ContDiff ℝ ∞ φ) (hmp : MeasurePreserving φ) (B : LIsomEquiv L2 L2)
      (hB : ∀ u, B u =ᵐ[volume] u ∘ φ)
      (hd : ∀ (g : Space → Space) x, Differentiable ℝ g → fderiv ℝ (s • g ∘ φ) x = fderiv ℝ g (φ x)) f :
      G B (homogeneousGradient f) = testGradient ⟨_, (f.smooth.comp hp).const_smul s, (f.compact.comp_homeomorph φ).comp_left $ smul_zero s⟩ := by
    ext i : 2
    filter_upwards [(Test.column_memLp _ i).coeFn_toLp, hB $ derivativeColumn f i,
      hmp.quasiMeasurePreserving.ae (f.column_memLp i).coeFn_toLp] with x ht hb hf
    exact .symm $ ht.trans $ (DFunLike.congr_fun (hd f x $ f.smooth.differentiable nofun) _).trans
      $ hf.symm.trans hb.symm
  have mem φ hp hmp B hB hd (u : homogeneousSpace) : G B u ∈ homogeneousSpace :=
    homogeneousGradient_dense.induction_on u (isClosed_closure.preimage $ by fun_prop)
      fun f ↦ key φ hp hmp B hB hd f ▸ (homogeneousGradient _).2
  let H := ((G B).submoduleMap homogeneousSpace).trans $ .ofEq _ homogeneousSpace $ le_antisymm (Submodule.map_le_iff_le_comap.2 (mem φ hphi hmp B hB hd ⟨·, ·⟩)) fun v hv ↦ ⟨_, mem _ hphii hmpi _ hBi hdi ⟨v, hv⟩, (G B).apply_symm_apply v⟩
  have hcurl {k l : Cutoff} (hk : ∀ x, l x = k (φ x)) u :
      B (cutoffCurl k u) = cutoffCurl l (H u) := by
    refine homogeneousGradient_dense.induction_on u (isClosed_eq ?_ ?_) fun f ↦ ?_
    any_goals fun_prop
    simp [cutoffCurl_on_test, show H (homogeneousGradient f) = homogeneousGradient _ from Subtype.ext $ key φ hphi hmp B hB hd f]
    ext1
    filter_upwards [hB $ testCurl k f, hmp.quasiMeasurePreserving.ae (testCurl_memLp k f).coeFn_toLp,
      (testCurl_memLp l _).coeFn_toLp] with x hb hc ht
    erw [hb, hc, ht]
    have hg : Differentiable ℝ fun y ↦ k y • f.1 y := (k.smooth.smul f.smooth).differentiable nofun
    rw [vectorCurl_eq_matrix, ← hd _ x hg, ← vectorCurl_eq_matrix x]
    · congr 1
      funext y
      rw [hk, smul_comm]
    exact (hg.comp $ hphi.differentiable nofun).const_smul s x
    exact hg _
  simp [mixedBoundaryOperator, hcurl hChi]
  congr 1
  refine ext_inner_right ℝ $ H.surjective.forall.2 fun w ↦ ?_
  simp [weakPotential, adjoint_inner_left, ← hcurl hpsi]

/-- A support-volume bound, derived from the genuine Lp seminorm. -/
theorem lpNorm_le_bound_volume {E} [NormedAddCommGroup E]
    {f : Space → E} (hf : AEStronglyMeasurable f volume) {K}
    (hK : volume K ≠ (∞ : ℝ≥0∞)) C (hC : 0 ≤ C)
    (hbound : ∀ x, ‖f x‖ ≤ C) (hzero : ∀ x ∉ K, f x = 0) p :
    lpNorm f p volume ≤ C * (volume K).toReal ^ (1 / p.toReal) := by
  rw [← toReal_eLpNorm hf, ← eLpNorm_restrict_eq_of_support_subset $ Function.support_subset_iff'.2 hzero, toReal_rpow]
  refine toReal_le_of_le_ofReal (by positivity) $ le_of_le_of_eq (eLpNorm_le_of_ae_bound $ .of_forall hbound) ?_
  simp [mul_comm, hC, hK]

def Cutoff.directional (a : Space) : Cutoff :=
  ⟨fun x ↦ fderiv ℝ χ.field x a,
    by
      have := χ.smooth
      fun_prop,
    χ.compact.fderiv_apply ℝ a⟩

abbrev cutoffUnitBallFactor := (Real.pi * 4 / 3) ^ (1/3 : ℝ)
/-- A compactly supported cutoff is bounded in the exact duality norm by pointwise data. -/
theorem cutoffBound_le_of_support c R M0 M1 (hR : 0 ≤ R)
    (hs : tsupport χ.field ⊆ closedBall c R)
    (hb : ∀ x, ‖χ x‖ ≤ M0) (hdb : ∀ x, ‖fderiv ℝ χ.field x‖ ≤ M1) :
    ‖cutoffCurl χ‖ ≤ 3 * cutoffCurlConstant * (M0 + M1 * (R * cutoffUnitBallFactor)) := by
  have := cutoffCurlConstant_pos
  refine le_trans (LinearMap.opNorm_extendOfNorm_le homogeneousGradient_dense (mul_nonneg (by positivity) $ add_nonneg lpNorm_nonneg lpNorm_nonneg) $ testCurl_bound χ) ?_
  have h0 := lpNorm_le_bound_volume χ.smooth.continuous.aestronglyMeasurable measure_closedBall_lt_top.ne
    M0 (le_trans (norm_nonneg _) $ hb 0) hb (fun _ ↦ image_eq_zero_of_notMem_tsupport ∘ notMem_subset hs) ⊤
  have h1' := lpNorm_le_bound_volume
    (χ.smooth.continuous_fderiv nofun).aestronglyMeasurable measure_closedBall_lt_top.ne M1 (le_trans (norm_nonneg _) $ hdb 0) hdb
    (fun _ ↦ fderiv_of_notMem_tsupport ℝ ∘ notMem_subset hs) 3
  simp [hR, Real.mul_rpow, ← Real.rpow_natCast_mul hR, lpNorm_gradient_eq_fderiv _ χ.smooth, cutoffUnitBallFactor] at h0 h1' ⊢
  rw [toReal_ofReal $ by positivity] at h1'
  gcongr

open Cutoff
def cutoffDirectionalMap  :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ cutoffCurl $ χ.directional a
      map_add' a b := by simpa using cutoffCurl_lin (χ.directional a) (χ.directional b) (χ.directional $ a+b) 1 1 fun x ↦ by simp [directional]
      map_smul' c a := by simpa using cutoffCurl_lin (χ.directional a) χ (χ.directional $ c • a) c 0 fun x ↦ by simp [directional] }

@[simp] theorem cutoffDirectionalMap_apply a :
    cutoffDirectionalMap χ a = cutoffCurl (χ.directional a) := rfl

set_option maxHeartbeats 400000 in
theorem cutoffOperation_hasFDerivAt a :
    HasFDerivAt (cutoffCurl $ χ.translate ·)
      (cutoffDirectionalMap $ χ.translate a) a := by
  generalize hq : χ.translate a = ψ
  rcases ψ.compact.isBounded.subset_closedBall_lt 0 0 with ⟨R, hR, hs⟩
  have hs1 := (contDiff_infty_iff_fderiv.1 ψ.smooth).2
  have z0 := (ψ.compact.fderiv ℝ).fderiv ℝ
  rcases z0.exists_bound_of_continuous $ hs1.continuous_fderiv nofun with ⟨M2, h2'⟩
  rcases (z0.fderiv ℝ).exists_bound_of_continuous $ (contDiff_infty_iff_fderiv.1 hs1).2.continuous_fderiv nofun with ⟨M3, h3⟩
  refine hasFDerivAt_of_quadratic (C := 3 * cutoffCurlConstant * (M2 + M3 * (R+1) * cutoffUnitBallFactor)) ?_
  filter_upwards [closedBall_mem_nhds a one_pos] with b hb
  have hsub χ ψ : cutoffCurl χ - cutoffCurl ψ = cutoffCurl ⟨_, χ.smooth.sub ψ.smooth, χ.compact.sub ψ.compact⟩ := by
    simp [cutoffCurl_lin χ ψ _ 1 $ -1, sub_eq_add_neg]
  rw [cutoffDirectionalMap_apply, show χ.translate b = ψ.translate (b-a) by simp [translate, add_assoc, ← hq], hq, hsub, hsub]
  rw [mem_closedBall_iff_norm] at hb
  generalize b - a = h at hb ⊢
  refine le_of_le_of_eq (cutoffBound_le_of_support _ 0 (R+1) _ (M3*norm h^2) (by linarith) ?_
      (norm_linearization_remainder_le ψ.smooth M2 h2' · h) fun x ↦ ?_) $ by ring
  have hChi := le_trans hs $ closedBall_subset_closedBall $ le_add_of_nonneg_right zero_le_one
  refine le_trans (tsupport_sub _ _) $ union_subset (le_trans (tsupport_sub _ _) $ union_subset ?_ hChi) $ le_trans (tsupport_fderiv_apply_subset ℝ _) hChi
  intro x hx
  have := hs $ tsupport_comp_subset_preimage _ (continuous_add_const h) hx
  simp at *
  linarith [norm_le_add_norm_add x h]
  convert norm_linearization_remainder_le hs1 M3 h3 x h
  rfl
  erw [fderiv_sub, fderiv_sub, fderiv_comp_add_right]
  ext v
  simpa [directional, fderiv_clm_apply, hs1.differentiable nofun x] using ψ.smooth.contDiffAt.isSymmSndFDerivAt (by simp) v h
  all_goals exact (smooth _).differentiable nofun x

theorem cutoffCurl_contDiff :
    ContDiff ℝ ∞ fun a ↦ cutoffCurl $ χ.translate a := by
  refine contDiff_infty.2 fun n ↦ ?_
  induction n generalizing χ
  · exact contDiff_zero.2 $ continuous_iff_continuousAt.2 fun a ↦ (cutoffOperation_hasFDerivAt χ a).continuousAt
  rename_i ih
  exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, contDiff_clm_apply_iff.2 fun b ↦ by simpa [translate, directional, fderiv_comp_add_right] using ih $ χ.directional b, cutoffOperation_hasFDerivAt χ⟩

theorem weakPotential_contDiff :
    ContDiff ℝ ∞ fun a ↦ weakPotential $ χ.translate a :=
  (EulerTransverseGramInverse.realAdjoint (U := homogeneousSpace) (E := L2)).contDiff.comp
    $ cutoffCurl_contDiff χ
variable (ℓ : ℝ) (hell : 0 < ℓ)
def scaledCutoff : Cutoff where
  field := fun x ↦ outerCutoff $ ℓ • x
  smooth := outerCutoff_contDiff.comp $ contDiff_const_smul ℓ
  compact := .comp_smul (isCompact_of_isClosed_isBounded (isClosed_tsupport _) $ isBounded_closedBall.subset outerCutoff_support) hell.ne'

theorem scaledCutoff_support :
    tsupport (scaledCutoff ℓ hell).field ⊆ {x : Space | ‖ℓ • x‖ ≤ 2} := by
  intro x hx
  simpa using
    outerCutoff_support $ tsupport_comp_subset_preimage outerCutoff (continuous_const_smul ℓ) hx

abbrev scaledCutoffGevreySize := (9 * (1 + 3 / EulerGevreyCutoff.bumpMass)^2)^3

def scaledCutoffOperatorAmplitude :=
  3 * cutoffCurlConstant * scaledCutoffGevreySize * (1 + 512 * cutoffUnitBallFactor)

def scaledBoundaryOperatorAmplitude := 3 * scaledCutoffOperatorAmplitude^2

theorem scaledBoundaryOperatorAmplitude_nonneg : 0 ≤ scaledBoundaryOperatorAmplitude := by
  unfold scaledBoundaryOperatorAmplitude
  positivity

theorem scaledBoundaryOperator_gevrey (hl1 : ℓ ≤ 1) n a :
    ‖iteratedFDeriv ℝ n
      (fun b ↦ boundaryOperator $ (scaledCutoff ℓ hell).translate b) a‖ ≤
      scaledBoundaryOperatorAmplitude * majorant 1024 0 n := by
  let χ := scaledCutoff ℓ hell
  have := cutoffCurlConstant_pos
  have hC : 0 ≤ scaledCutoffOperatorAmplitude := by
    unfold scaledCutoffOperatorAmplitude
    positivity
  have hChi : HasDerivativeMajorant (cutoffCurl $ χ.translate ·) (4*(256*ℓ)) scaledCutoffOperatorAmplitude 0 := by
    intro k b
    have key n (χ : Cutoff) (M : ℕ → ℝ)
        (hs : tsupport χ.field ⊆ {x | ‖ℓ • x‖ ≤ 2})
        (h0 : ∀ j x, ‖iteratedFDeriv ℝ j χ.field x‖ ≤ M j) :
        ‖iteratedFDeriv ℝ n ( cutoffCurl $ χ.translate ·) b‖ ≤
          3 * cutoffCurlConstant * (M n + M (n+1) * (2/ℓ * cutoffUnitBallFactor)) := by
      induction n generalizing χ M
      · rw [norm_iteratedFDeriv_zero]
        refine cutoffBound_le_of_support _ (-b) _ _ _ ?_ ?_ ?_ ?_
        positivity
        intro x hx
        simpa [dist_eq_norm, norm_smul, abs_of_pos hell, le_div_iff₀ hell, mul_comm] using hs $ tsupport_comp_subset_preimage _ (continuous_add_const b) hx
        simpa [translate] using (h0 0 $ · + b)
        simpa [translate, fderiv_comp_add_right] using (h0 1 $ · + b)
      rename_i n ih
      refine ContinuousMultilinearMap.opNorm_le_bound ?_ fun m ↦ ?_
      positivity [(norm_nonneg _).trans $ h0 (n+1) 0, (norm_nonneg _).trans $ h0 (n+1+1) 0]
      rw [iteratedFDeriv_succ_apply_right, ← iteratedFDeriv_clm_apply_const_apply ((cutoffCurl_contDiff χ).fderiv_right le_rfl) natCastLeInftyPS, funext fun b ↦ (cutoffOperation_hasFDerivAt χ b).fderiv]
      simp [translate, directional, fderiv_comp_add_right]
      exact le_of_le_of_eq (ContinuousMultilinearMap.le_of_opNorm_le (ih (χ.directional _) _ (le_trans (tsupport_fderiv_apply_subset ℝ _) hs) fun j x ↦ le_trans (le_of_le_of_eq (norm_iteratedFDeriv_clm_apply_const (χ.smooth.fderiv_right le_rfl).contDiffAt natCastLeInftyPS) $ by rw [norm_iteratedFDeriv_fderiv]) $ mul_le_mul_of_nonneg_left (h0 _ x) $ norm_nonneg _) _) $ by
          simp [prod_univ_castSucc, init_def]
          ring
    have h4 : ((k : ℝ)+1)^2 ≤ 4^k := mod_cast (Nat.pow_le_pow_left Nat.lt_two_pow_self 2).trans_eq $ pow_right_comm ..
    have h2 R (_ : 0 ≤ R) : majorant R 0 (k+1) ≤ R * majorant (4*R) 0 k := by
      unfold majorant
      simp [Nat.factorial_succ, pow_succ, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ R * R ^ k * (k.factorial : ℝ) ^ 2)]
    refine (key k χ (scaledCutoffGevreySize * majorant (256*ℓ) 0 ·) (scaledCutoff_support ℓ hell) fun n x ↦ by
      erw [iteratedFDeriv_comp_const_smul ℓ
        $ outerCutoff_contDiff.of_le natCastLeInftyPS, norm_smul_of_nonneg]
      grw [outerCutoff_gevrey]
      unfold scaledCutoffGevreySize majorant
      ring_nf
      rfl
      positivity).trans ?_
    grw [majorant_radius_mono _ (4*(256*ℓ)) _ _ 0 k, h2]
    unfold scaledCutoffOperatorAmplitude
    field_simp
    ring_nf
    rfl
    all_goals linarith
  refine le_trans (clm_comp_bound
    (cutoffCurl_contDiff χ) (weakPotential_contDiff χ)
    ?_ hC hC hChi
    (adjoint_bound
      (cutoffCurl_contDiff χ) hChi) n a) ?_
  any_goals positivity
  rw [scaledBoundaryOperatorAmplitude, pow_two, ← mul_assoc 3]
  gcongr
  apply majorant_radius_mono
  positivity
  linarith

end EulerMeanBoundary

namespace EulerMeanCurlTensor
variable (i j : Fin 3)
def coordinateInsertion : CLEnd Space :=
  (proj j).smulRight $ single i 1

def coordinateL2 : CLEnd L2 :=
  (coordinateInsertion i j).compLpL 2 volume

def curlTensor : CLM GradientTensor L2 :=
  ∑ i,
    ((coordinateL2 i $ i+2).comp (PiLp.proj 2 (fun _ ↦ L2) $ i+1) -
      (coordinateL2 i $ i+1).comp (PiLp.proj 2 (fun _ : Fin 3 ↦ L2) $ i+2))

end EulerMeanCurlTensor

end

-- Merged_MeanBoundaryCoercivity
open ContDiff EulerMeanGradientTest EulerMeanHarmonic

namespace EulerMeanVectorIdentities
variable (f : Space → Space)
def vectorPartial i x :=
  fderiv ℝ f x $ single i 1

section
variable (hf : ContDiff ℝ ∞ f)
include hf
theorem vector_laplacian_coordinate x i :
    (Δ f x) i = Δ (f · i) x := symm ((contDiff_infty.1 hf 2).contDiffAt.laplacian_CLM_comp_left (l := proj i))

theorem vector_laplacian_eq_sum :
    Δ f = fun x ↦ ∑ i, vectorPartial (vectorPartial f i) i x := funext $ lapSum f hf

theorem vectorCurl_smooth :
    ContDiff ℝ ∞ $ vectorCurl f := contDiff_curl _ $ contDiff_euclidean.1 hf

end
theorem vectorCurl_support : tsupport (vectorCurl f) ⊆ tsupport f :=
  tsupport_curl_subset _ (isClosed_tsupport f)
    fun i ↦ tsupport_comp_subset (g := fun v : Space ↦ v i) rfl f

def curlTest (f : Test) : Test :=
  ⟨vectorCurl f.1, vectorCurl_smooth f f.smooth,
    f.compact.of_isClosed_subset (isClosed_tsupport _) $ vectorCurl_support f⟩

def laplacianTest (f : Test) : Test :=
  ⟨Δ f.1, vector_laplacian_eq_sum f f.smooth ▸ by
      unfold vectorPartial
      have := f.smooth
      fun_prop,
    (f.compact.iteratedFDeriv (𝕜 := ℝ) 2).mono fun x hx h ↦ hx $ by simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, h]⟩

theorem partialDerivative_sub {f g} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) i x :
    partialDerivative (fun y ↦ f y - g y) i x = partialDerivative f i x - partialDerivative g i x := by
  simp [partialDerivative, fderiv_fun_sub (hf.differentiable nofun x) $ hg.differentiable nofun x]

variable (hf : ContDiff ℝ ∞ f)
include hf
theorem divergence_coordinate_sum :
    divergence f = fun x ↦ ∑ i, partialDerivative (f · i) i x := by
  funext x
  simp [divergence_eq_coordinate_sum, partialDerivative, fderiv_coordinate f x $ hf.differentiable nofun x]

theorem vectorCurl_vectorCurl :
    vectorCurl (vectorCurl f) = gradient (divergence f) - Δ f := by
  have hc := contDiff_euclidean.1 hf
  have hsub a b c d := partialDerivative_sub (contDiff_partialDerivative _ (hc a) b) $ contDiff_partialDerivative _ (hc c) d
  have hcomm a := partialDerivative_comm _ $ contDiff_infty.1 (hc a) 2
  ext x i
  simp [gradient_coordinate, vector_laplacian_coordinate f hf,
    divergence_coordinate_sum f hf,
    partialDerivative_sum fun j ↦ contDiff_partialDerivative _ (hc j) j,
    laplacian_eq_coordinate_sum _ $ hc i, vectorCurl, hsub]
  fin_cases i
  all_goals simp [sum_univ_three, add_def, hcomm _ 0 1, hcomm _ 0 2, hcomm _ 1 2]
  all_goals ring

end EulerMeanVectorIdentities
open EulerMeanVectorIdentities EulerMeanCurlTensor EulerMeanBoundary

variable (f : Test)
namespace EulerMeanCurlIntegration
def partialTest (i : Fin 3) : Test :=
  ⟨vectorPartial f.1 i, by
      unfold vectorPartial
      have := f.smooth
      fun_prop,
    f.compact.fderiv_apply ℝ _⟩

theorem test_memLp : MemLp f.1 2 volume :=
  f.smooth.continuous.memLp_of_hasCompactSupport f.compact

def testValue : L2 := (test_memLp f).toLp f.1

theorem testValue_ae : testValue f =ᵐ[volume] f.1 :=
  (test_memLp f).coeFn_toLp

variable (g : Test)
theorem test_inner_integrable :
    Integrable fun x ↦ ⟪f.1 x, g.1 x⟫ :=
  (f.smooth.continuous.inner g.smooth.continuous).integrable_of_hasCompactSupport
    $ f.compact.comp₂_left g.compact $ inner_zero_left 0

theorem testGradient_pairing :
    ⟪testGradient f, testGradient g⟫ =
      -∫ x, ⟪f.1 x, Δ g.1 x⟫ := by
  rw [PiLp.inner_apply, vector_laplacian_eq_sum _ g.smooth]
  simp_rw [inner_sum]
  erw [integral_finsetSum _ fun i _ ↦ test_inner_integrable f $ partialTest (partialTest g i) i, ← sum_neg_distrib]
  congr 1
  ext i
  erw [integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := innerSL ℝ) (test_inner_integrable (partialTest f i) $ partialTest g i) (test_inner_integrable f $ partialTest (partialTest g i) i) (test_inner_integrable f $ partialTest g i) (fun x _ ↦ f.smooth.differentiable nofun _) fun x _ ↦ (partialTest g i).smooth.differentiable nofun _, neg_neg]
  exact integral_congr_ae $ (f.column_memLp i).coeFn_toLp.comp₂ _ (g.column_memLp i).coeFn_toLp

theorem curlTensor_test_eq :
    curlTensor (testGradient f) = testValue (curlTest f) := by
  apply Lp.ext
  simp only [curlTensor, _root_.sum_apply, sub_apply, sum_sub_distrib]
  refine ((Lp.coeFn_sub _ _).trans $ (Lp.coeFn_finsetSum _ _).sub $ Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ae_all_iff.2 fun k ↦ (coordinateInsertion i j).coeFn_compLpL $ testGradient f k,
    testValue_ae $ curlTest f, ae_all_iff.2 fun i ↦ (f.column_memLp i).coeFn_toLp] with x hc ht hdc
  rw [ht]
  simp [coordinateL2, hc, curlTest]
  ext j
  fin_cases j
  all_goals simp [sum_univ_three, coordinateInsertion, EulerMeanGradientTest.testGradient, derivativeColumn, hdc, vectorCurl_eq_matrix x $ f.smooth.differentiable nofun _, curlMatrix]

end EulerMeanCurlIntegration

namespace EulerMeanHarmonic
open EulerMeanCurlIntegration
theorem l2_test_pairing u f :
    ⟪u, testValue f⟫ = ∫ x, ⟪u x, f.1 x⟫ :=
  integral_congr_ae $ .comp₂ .rfl _ $ testValue_ae f

theorem solenoidal_curlcurl_pairing z (hz : z ∈ solenoidalSpace) f :
    ⟪z, testValue (curlTest $ curlTest f)⟫ = -⟪z, testValue (laplacianTest f)⟫ := by
  let D := testGradient (divergence f.1) ((f.compact.fderiv ℝ).mono fun x hx h ↦ hx $ by simp [divergence, h]) $
    by
      rw [divergence_coordinate_sum f f.smooth]
      have := f.smooth
      unfold partialDerivative
      fun_prop
  rw [← zero_sub, ← hz D $ testGradient_mem _ _ _, real_inner_comm z, ← inner_sub_right]
  congr 1
  ext1
  filter_upwards [testValue_ae $ curlTest $ curlTest f, testGradient_ae _ _ _, testValue_ae $ laplacianTest f, Lp.coeFn_sub D $ testValue $ laplacianTest f] with x hcc hg hl hs
  simp_all [curlTest, laplacianTest, vectorCurl_vectorCurl f f.smooth]
  exact symm hg

def weakHarmonicSmallBallConstant := (Real.pi * 4 / 3) * harmonicQuarterBallConstant

theorem weakHarmonicSmallBallConstant_nonneg : 0 ≤ weakHarmonicSmallBallConstant :=
  mul_nonneg (by positivity) exists_harmonic_quarterBall_bound.choose_spec.1

section
variable (u : L2) (R) (hR : 0 < R) (hu : ∀ φ : Space → Space, HasCompactSupport φ →
  ContDiff ℝ ∞ φ → tsupport φ ⊆ ball 0 R → (∫ x, ⟪u x, Δ φ x⟫) = 0)
include hR hu
open ContinuousLinearMap ContDiffBump Homeomorph Classical Convolution in
theorem weakHarmonic_pointwise_scaled :
    ∀ᵐ x ∂volume, x ∈ closedBall 0 (R/4) →
      ‖u x‖^2 ≤ (harmonicQuarterBallConstant * (R^3)⁻¹) * norm u^2 := by
  rcases choose_spec exists_harmonic_quarterBall_bound with ⟨h0, hK⟩
  have hm i := (proj i : StrongDual ℝ Space).comp_memLp u
  let φ n : ContDiffBump (0 : Space) := ⟨_, _, half_pos $ cutoffScale_pos n, half_lt_self $ cutoffScale_pos n⟩
  filter_upwards [ae_all_iff.2 fun i ↦ ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) cutoffScale_tendsto (.of_forall fun n ↦ ge_of_eq $ mul_div_cancel₀ _ two_ne_zero) $ (hm i).locallyIntegrable one_le_two] with x hx hxb
  simp_rw [← integral_norm_sq_L2, real_norm_sq_eq]
  rw [integral_finsetSum, mul_sum]
  gcongr with i
  let f x := u x i
  have hfl : LocallyIntegrable f := (hm i).locallyIntegrable one_le_two
  have hq := (hm i).integrable_sq
  refine le_of_tendsto ((hx i).pow 2) ?_
  filter_upwards [cutoffScale_tendsto.eventually_le_const $ half_pos hR] with n hn
  let b := φ n
  let g := b.normed volume
  have hgs : ContDiff ℝ ∞ g := b.contDiff_normed
  have hgc : HasCompactSupport g := b.hasCompactSupport_normed
  let h := g ⋆ f
  have hs : ContDiff ℝ ∞ h := hgc.contDiff_convolution_left _ hgs hfl
  have hJ y : h y ^ 2 ≤ (g ⋆ (f · ^ 2)) y := by
    simpa [h, convolution_def, b.integral_normed] using
      w_sq b.nonneg_normed b.integrable_normed (hgc.convolutionExists_left (lsmul ℝ ℝ) b.continuous_normed hfl y) (hgc.convolutionExists_left (lsmul ℝ ℝ) b.continuous_normed hq.locallyIntegrable y) _ $ by simp [g, b.integral_normed]
  have hi := b.integrable_normed.integrable_convolution (lsmul ℝ ℝ) hq
  have hmem := (memLp_two_iff_integrable_sq hs.continuous.aestronglyMeasurable).2 $ hi.mono' (hs.continuous.aestronglyMeasurable.pow 2) $ .of_forall $ by simpa using hJ
  have hharm y (hy : ‖y‖ < R/2) : Δ h y = 0 := by
    have hpd k (hs : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) j :
        partialDerivative (convolution f k (lsmul ℝ ℝ).flip volume) j = _ := funext fun y ↦ by
      unfold partialDerivative
      rw [(hc.hasFDerivAt_convolution_right _ hfl (hs.of_le natCastLeInftyPS) y).fderiv, convolution_precompR_apply _ hfl (hc.fderiv ℝ) $ hs.continuous_fderiv nofun]
    simp_rw [laplacian_eq_coordinate_sum _ hs, show h = _ from symm (convolution_flip _), hpd g hgs hgc, fun j ↦ hpd _ (by fun_prop) $ hgc.fderiv_apply ℝ $ single j 1, convolution_def]
    rw [← integral_finsetSum]
    let ψ x := g $ y - x
    simpa [((by fun_prop : ContDiff ℝ ∞ ψ).of_le natCastLeInftyPS).contDiffAt.laplacian_CLM_comp_left, fun t ↦ (by simpa [ψ, sub_eq_add_neg] using lap_shift_smul g hgs y (-1) t : Δ ψ t = Δ g (y - t)), inner_smul_right, inner_single_right, ← sum_mul, ← lapSum g hgs] using hu (toSpanSingleton ℝ (single i 1) ∘ ψ) ((hgc.comp_homeomorph $ subLeft y).comp_left $ map_zero _) (by fun_prop) fun t ht ↦ by
      have h1 := tsupport_comp_subset_preimage g (by fun_prop) $ tsupport_comp_subset (map_zero _) _ ht
      simp +zetaDelta [tsupport_normed_eq] at h1 ⊢
      linarith [norm_le_insert y t]
    exact fun j _ ↦ ((hgc.fderiv_apply ℝ _).fderiv_apply ℝ _).convolutionExists_right _ hfl (by fun_prop (disch := simp)) y
  have := hK _ ?_ (memLp_dilation h hmem R hR.ne') (fun y hy ↦ by
    simpa [hharm (R • y) $ by
      simp [norm_smul, abs_of_pos hR] at hy ⊢
      nlinarith] using lap_shift_smul h hs 0 R y) (R⁻¹ • x) $ by simpa [norm_smul, abs_of_pos hR, inv_mul_le_iff₀ hR, div_eq_mul_inv] using hxb
  rw [lpNorm_dilation_sq h hmem.1 R hR, smul_inv_smul₀ hR.ne', ← mul_assoc] at this
  refine le_trans this ?_
  gcongr
  rfl
  simp [lpNorm_two_sq volume hmem.aestronglyMeasurable]
  exact le_of_le_of_eq (integral_mono hmem.integrable_sq hi hJ) $ by
    erw [integral_convolution _ b.integrable_normed hq, b.integral_normed]
    simp
  fun_prop
  exact fun i _ ↦ (hm i).integrable_sq
theorem weakHarmonic_scaled_smallBall_energy
    r (hr : 0 ≤ r) (hrquarter : r ≤ 1/4) :
    localL2Energy (ball 0 $ R*r) u ≤
      weakHarmonicSmallBallConstant * r^3 * norm u^2 := by
  refine le_of_le_of_eq (setIntegral_mono_on_ae (integrable_norm_sq_L2 u).integrableOn integrableOn_const measurableSet_ball $ (weakHarmonic_pointwise_scaled u R hR hu).mono fun x hx hxball ↦ hx $ closedBall_subset_closedBall (by nlinarith) $ ball_subset_closedBall hxball) ?_
  simp [measureReal_def, mul_nonneg hR.le hr, weakHarmonicSmallBallConstant]
  rw [toReal_ofReal $ by positivity]
  field_simp

end

def boundaryLocalizationC1 := 36 * (2 + 4 * weakHarmonicSmallBallConstant)
def boundaryLocalizationC2 := 4 * weakHarmonicSmallBallConstant

theorem boundaryLocalizationC1_nonneg : 0 ≤ boundaryLocalizationC1 := by
  unfold boundaryLocalizationC1
  positivity [weakHarmonicSmallBallConstant_nonneg]

theorem boundaryLocalizationC2_nonneg : 0 ≤ boundaryLocalizationC2 :=
  mul_nonneg zero_le_four weakHarmonicSmallBallConstant_nonneg

end EulerMeanHarmonic

theorem EulerMeanCurlIntegration.homogeneous_curl_pairing u g :
    ⟪u, homogeneousGradient (curlTest g)⟫ =
      -⟪curlTensor (u : GradientTensor), testValue (laplacianTest g)⟫ := by
  refine homogeneousGradient_dense.induction_on u (isClosed_eq (by fun_prop) $ by fun_prop) fun f ↦ ?_
  let h := curlTest $ curlTest g
  have hs (p : Test) := contDiff_euclidean.1 p.smooth
  erw [testGradient_pairing, curlTensor_test_eq, ← solenoidal_curlcurl_pairing (testValue $ curlTest f) $ curl_mem_solenoidal (hs f) $ test_memLp $ curlTest f, real_inner_comm, l2_test_pairing, integral_congr_ae $ (testValue_ae h).comp₂ _ .rfl, show Δ (vectorCurl g.1) = -vectorCurl h.1 by
    erw [vectorCurl_vectorCurl _ $ vectorCurl_smooth _ g.smooth, funext $ divergence_curl _ $ hs g]
    ext
    simp]
  have hd (p : Test) a i := (contDiff_partialDerivative _ (hs p a) i).continuous
  have hi {w} (hw : Continuous w) (q : Test) b : Integrable fun x ↦ w x * q.1 x b :=
    (hw.mul (hs q b).continuous).integrable_of_hasCompactSupport (q.compact.comp_left $ map_zero $ proj b).mul_left
  have hibp a b i : ∫ x, partialDerivative (h.1 · b) i x * f.1 x a = -∫ x, partialDerivative (f.1 · a) i x * h.1 x b := by
    simpa [mul_comm, partialDerivative] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi (hd f a i) h b) (by simpa [mul_comm, partialDerivative] using hi (hd h b i) f a) (hi (hs f a).continuous h b) (fun x _ ↦ (hs f a).differentiable nofun x) fun x _ ↦ (hs h b).differentiable nofun x
  simp [integral_neg, PiLp.inner_apply, integral_finsetSum, hi, curlTest, fun p i ↦ (contDiff_euclidean.1 (vectorCurl_smooth _ $ Test.smooth p) i).continuous]
  simp [vectorCurl, sum_univ_three, hibp, integral_sub, hi, hd, sub_mul]
  ring

end
