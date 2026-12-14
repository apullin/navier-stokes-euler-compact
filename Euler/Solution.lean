import Euler.SingularityAssembly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Euler Comparator submission

The independent solution to the unforced Euler Comparator challenge.
Its definitions come from `Euler.Definitions`, never from the reference
module or its placeholder theorem.
-/

noncomputable section

open Function Set Filter MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerSmoothL2Series EulerMeanSobolevBoundedField EulerMeanBoundary EulerMeanCutoffCurl EulerPacketPiola EulerOrdinarySobolev EulerMeanClassical EulerSmoothSobolev EulerPacketSourceScaleSequence EulerPacketPressureScale EulerMeanVectorIdentities EulerParentPacketFrames EulerTimeIntervalRestriction Metric EuclideanSpace InnerProductSpace Laplacian Real EulerPacketCrossProduct EulerVolterraConvolution EulerContinuousTimeIntegral EulerPacketInduction EulerSmoothBanachFlow EulerLinearDuhamel EulerCompactSmoothTimeField EulerLinearEvolutionDeterminant EulerComparatorCurlTransport EulerVectorCalculus EulerParameterWordGevrey EulerLpFiniteTensor EulerMeanHarmonic EulerNoncompactTransport EulerSobolevDerivativeNorm EulerLpParameterIntegral EulerMeanGradientTest
open Finset hiding Icc Ioo Ioc Ici univ mem_Icc
open scoped Topology ContDiff ENNReal RealInnerProductSpace
-- Merged_OrdinaryEulerCluster01
set_option maxHeartbeats 800000


theorem dif (A : SmoothL2Field Space) : Differentiable ℝ A :=
  A.smooth.differentiable nofun

namespace EulerPacketInduction
open Stage SobolevData PacketChoice EulerTimePathGluing EulerTimeIntervalGlue

def datumLimit := limitOfSummableSteps (initialField $ packets ·) $ initialSteps_summable packets le_rfl le_rfl fun n ↦ by
  apply field_ext
  simp [subField, initialField, ← funext $ velocity_match _ _, sub_eq_iff_eq_add']
  exact state_velocity_initial (stepSource ..).choice

def initialDatum := datumLimit.field ⟨0, by grind⟩

theorem initialDatum_close s : Tendsto (fun n ↦ tensorNorm s $ fieldSub (packets n).initialField initialDatum) atTop $ 𝓝 0 := by
  simpa [tensorNorm, jetLp_fieldSub, jetPath, initialDatum] using tendsto_finsetSum _ fun j _ ↦ tendsto_iff_norm_sub_tendsto_zero.1 $ (datumLimit.jetPath_convergence j).eval_const _

theorem initialDatum_solenoidal : toLp initialDatum ∈ solenoidalSpace :=
  gradientSpace.isClosed_orthogonal.mem_of_tendsto (datumLimit.toLp_convergence _)
    $ .of_forall fun _ ↦ velocity_solenoidal _ _


/-- Restricted packet evolutions are H³-close to any evolution from the limiting datum. -/
theorem packets_h3_close {S hS} (U : Evolution S hS)
    (hU : U.velocity ⟨0, by grind⟩ = initialDatum) (hST : ∀ n, S ≤ (packets n).parent.T) (t : ℕ → _) x :
    Tendsto (fun n ↦ fderiv ℝ ((packets n).state.regularity.velocity $ initialInclusion (hST n) $ t n) x - fderiv ℝ (U.velocity $ t n) x) atTop $ 𝓝 0 := by
  refine squeeze_zero_norm ?_ $ by
    simpa using (U.sampled_h3_tendsto_of_initial_h3 ((ordinaryEvolution _).restrictTime S hS $ hST ·) (hU ▸ initialDatum_close 3) t).const_mul $ 9 * smoothEmbeddingConstant
  intro
  rw [tensorNorm_eq, ← fderiv_fun_sub (dif _ x) $ dif _ x]
  exact real_smooth_fderiv_le_H3 3 _ (fieldSub ..).smooth (fun j _ ↦ integrable _ j) x

theorem initialDatum_no_packet_horizon N T :
    HasEulerEvolution initialDatum T → T ≤ (packets N).parent.T := by
  rintro ⟨hT, U, hU0⟩
  by_contra hN
  have h := mem_iInter.1 $ ciSup_mem_iInter_Icc_of_antitone_Icc (antitone_nat_of_succ_le fun n ↦ Icc_subset_Icc
    (packets n).time_lt_nextTime.le (packets n).nextHorizon_le)
      fun n ↦ le_of_lt $ time_lt _
  have hd := packets_h3_close (U.restrictTime _ (h 0).1 $ by grind) hU0 (fun _ ↦ by grind) (fun n ↦ ⟨_, time_nonneg _, (h n).1⟩) 0
  simp [← funext $ velocity_match _ _] at hd
  exact not_tendsto_atTop_of_tendsto_nhds (hd.norm.const_add _)
    $ tendsto_atTop_mono' _ ((eventually_ne_atTop 0).mono fun n hn ↦ le_trans (gradient_lower _ hn) $ le_trans (norm_le_insert' _ _) $ add_le_add_left (le_trans (U.pointwise_gradient_le _ 0)
      $ ContinuousMap.apply_le_norm _ _) _) $ (tendsto_atTop_of_geom_le (previousShear_pos _ constructionScales.x_pos 0) one_lt_two fun n ↦ show 2 * _ ≤ shear _ _ n by nlinarith [constructionScales.shear_separation n, constructionScales.previousShear_one n]).atTop_div_const two_pos

def lifespan : FiniteLifespan initialDatum :=
  have hl : HasEulerEvolution initialDatum _ := ⟨regularizedTime_pos _, exists_localEvolution _ initialDatum_solenoidal⟩
  have hb : BddAbove {T | HasEulerEvolution initialDatum T} := ⟨_, initialDatum_no_packet_horizon 0⟩
  ⟨_, lt_of_lt_of_le hl.1 $ le_csSup hb hl, fun S hS hST ↦ let ⟨_, ⟨_, U, hU⟩, h⟩ := exists_lt_of_lt_csSup (by exact ⟨_, hl⟩) hST
    ⟨hS, U.restrictTime _ _ h.le, hU⟩, fun _ hST hS ↦ hST.not_ge $ le_csSup hb hS⟩

abbrev Tm := lifespan.duration


/-- A solenoidal path with continuous jets solving the projected equation in L² is an evolution. -/
def ofProjected {T hT} W
    (hW : ContinuousL2Jets W) (hs : ∀ t, toLp (W t) ∈ solenoidalSpace)
    (hd : ∀ t ht, HasDerivAt (toLp $ W $ projIcc 0 T hT ·)
      (projectedRhs $ W ⟨t, Ioo_subset_Icc_self ht⟩).toLp t) : Evolution T hT :=
  ⟨W, pressureField ∘ W, hW, pressureField_continuous W hW, hs, fun _ ↦ pressureField_mem_gradient _, fun _ ht x ↦
    projectedRhs_field _ x ▸ (pointwise_derivative_of_l2 hT hW (projectedRhs_continuous W hW) hd
      _ x).hasDerivAt $ Icc_mem_nhds ht.1 ht.2⟩

theorem extendEv {T} (hT : 0 < T) (U : Evolution T hT.le)
    (hU : U.velocity ⟨0, by grind⟩ = initialDatum) :
    T + regularizedTime (U.velocity ⟨T, by grind⟩) ≤ Tm :=
  let B := U.velocity ⟨T, by grind⟩
  let ⟨V, hV⟩ := exists_localEvolution B $ U.solenoidal _
  have hp := regularizedTime_pos B
  let f := U.velocity ∘ projIcc 0 T hT.le
  let g := V.velocity ∘ projIcc 0 _ hp.le ∘ (· - T)
  have hshift : MapsTo (· - T) (Icc T $ T + regularizedTime B) $ Icc 0 $ regularizedTime B :=
    by grind [MapsTo]
  le_of_not_gt fun h ↦ lifespan.maximal _ h ⟨by linarith, ofProjected (glue T f g ·) (fun n ↦ (gluePath T _ hT.le hp.le
    ⟨_, U.velocity_continuous n⟩ ⟨_, V.velocity_continuous n⟩ $ by simp [B, hV]).continuous.congr
      fun r ↦ symm (apply_ite (jetLp · n) ..))
    (by intro
        unfold glue
        split
        all_goals apply Evolution.solenoidal) fun r hr ↦ by
    have := Ioo_subset_Icc_self hr
    apply (glue_hasDerivWithinAt _ T hT.le (by linarith)
      (toLp ∘ f) (toLp ∘ g) (toLp ∘ projectedRhs ∘ f) (toLp ∘ projectedRhs ∘ g) _ _
      (fun u hu ↦ by simpa [f, projIcc_of_mem, hu, ← U.derivative_toLp_projected hT, U.velocityPath_extend, comp_def] using
        U.velocityPath_hasDerivWithinAt ⟨u, hu⟩)
      (fun u hu ↦ by simpa [g, projIcc_of_mem, hshift hu, ← V.derivative_toLp_projected hp, V.velocityPath_extend, comp_def] using
        (V.velocityPath_hasDerivWithinAt ⟨u - T, hshift hu⟩).scomp u ((hasDerivWithinAt_id u _).sub_const T) hshift) r
      this |>.congr_of_mem (fun y hy ↦ projIcc_of_mem _ hy ▸ apply_ite toLp ..) this
      |>.hasDerivAt $ Icc_mem_nhds hr.1 hr.2).congr_deriv (apply_ite (toLp ∘ projectedRhs) ..).symm
    all_goals simp [f, g, B, hV], by simpa [f, le_of_lt hT, ofProjected, glue]⟩

variable (t : Ico 0 Tm)
abbrev intermediateHorizon := (t + Tm) / 2

theorem intermediateHorizon_pos : 0 < intermediateHorizon t :=
  by grind

theorem intermediateHorizon_lt : intermediateHorizon t < Tm :=
  by grind

def intermediateTime : Icc 0 $ intermediateHorizon t :=
  ⟨t, by grind⟩

abbrev horizonEvolution := lifespan.evolution _ (intermediateHorizon_pos t) $ intermediateHorizon_lt t

def maximalField :=
  (horizonEvolution t).velocity $ intermediateTime t

theorem maximalField_eq_evolution {S} hS hSL
    t :
    maximalField (inclusion (Icc_subset_Ico_right hSL) t) = (lifespan.evolution S hS hSL).velocity t :=
  Evolution.velocity_eq_of_initial (.restrictTime _ t (by grind) $ by grind) (.restrictTime _ t (by grind) $ by grind)
    (by erw [lifespan.evolution_initial, lifespan.evolution_initial]) ⟨t, by grind⟩

/-- Jets of `F` applied to the maximal field are continuous as soon as they are continuous along
every lifespan evolution; with the default `F = id` this is automatic. -/
theorem maximalField_jet_continuous (F := id)
    (hF : ∀ S hS hSL, ContinuousL2Jets (F ∘ (lifespan.evolution S hS hSL).velocity) := by intros; apply Evolution.velocity_continuous) :
    ContinuousL2Jets (F ∘ maximalField) := fun n ↦ continuous_iff_continuousAt.2 fun t ↦ by
  apply ((hF _ (by grind) (intermediateHorizon_lt t) n).comp $ (continuous_projIcc (h := by grind)).comp
    continuous_subtype_val).continuousAt.congr_of_eventuallyEq
  filter_upwards [continuousAt_subtype_val $ Iio_mem_nhds $ left_lt_add_div_two.2 t.2.2] with s hs
  simp [projIcc_of_mem _ ⟨s.2.1, le_of_lt hs⟩, ← maximalField_eq_evolution]


-- Merged_OrdinaryEulerVorticity

/-! Genuine ordinary vorticity fields, their continuous supremum norms,
and actual time integrals. These are literal curls of the velocity. -/




def vorticityField A :=
  mapField curlOperator $ derivative A

theorem vorticityField_eq {A} :
    field (vorticityField A) = vectorCurl A :=
  funext fun x ↦ symm (vectorCurl_eq_matrix x $ dif _ x)

def vortNorm A := ‖finiteField (vorticityField A)‖

-- Merged_CanonicalVorticityConfinement

/-!
# Uniformly compact vorticity of the canonical packet solution

All finite packet horizons contain the maximal open lifespan. H³ stability
therefore passes their common vorticity support to every shorter ordinary
Euler evolution, and hence to the canonical maximal field itself.
-/


abbrev packetDisplacement n := (packets n).parent.displacement.field

theorem packets_displacement_le n t x :
      ‖packetDisplacement n t x‖ ≤
        ‖packetDisplacement 0‖ +
          ∑ i ∈ range n, (frequency constructionScales.J constructionScales.X i)^(-(1/4 : ℝ)) := by
  induction n generalizing x
  simpa using le_trans (BoundedContinuousFunction.norm_coe_le_norm _ x) $ (packetDisplacement 0).norm_coe_le_norm t
  rename_i n ih
  rw [sum_range_succ, ← add_assoc]
  cases n
  all_goals exact norm_add_le_of_le (ih (initialInclusion (nextHorizon_le _) t) _) $ by erw [EulerPhysicalGraphFlowBounds.Data.physicalDisplacementCoefficient_eq]; exact displacement_bound ..

def canonicalVorticityBall : Set Space :=
  closedBall 0 $ 2 + (‖packetDisplacement 0‖ + constructionScales.δ)




theorem canonical_vorticity_eq_zero_outside x
    (hx : x ∉ canonicalVorticityBall) : vectorCurl (maximalField t) x = 0 := by
  have hST n := initialDatum_no_packet_horizon n _ $ lifespan.shorter _ (intermediateHorizon_pos t) $ intermediateHorizon_lt t
  rw [← vorticityField_eq]
  refine isClosed_singleton.mem_of_tendsto ((curlOperator.continuous.tendsto _).comp $ tendsto_sub_nhds_zero_iff.mp $ packets_h3_close _ (lifespan.evolution_initial ..) hST (fun _ ↦ intermediateTime t) x) $ .of_forall fun n ↦ (congrFun vorticityField_eq x).trans ?_
  rw [← (packets n).state.evolution.inverse.right_inverse ⟨t, by grind⟩ x] at hx ⊢
  exact funext (velocity_match _ _) ▸ Evolution.curl_eq_zero_along_position _ _ (image_eq_zero_of_notMem_tsupport fun h ↦
    hx $ mem_closedBall_zero_iff.mpr $ norm_add_le_of_le
      (mem_closedBall_zero_iff.mp $ initial_support _ $ vectorCurl_support _ h)
      $ by grw [packets_displacement_le, finite_sum_le constructionScales.correction_series])


-- Merged_WholeSpaceGaussian
open GaussianFourier BoundedContinuousFunction

/-! Whole-space Gaussian smoothing and the three heat scales used in the
logarithmic gradient bound. The parameter convention gives generator `Δ/4`. -/



abbrev normalization t := (π*t)^(-3/2:ℝ)

def kernel t (x : Space) :=
  normalization t * exp (-t⁻¹*‖x‖^2)

theorem kernel_smooth t : ContDiff ℝ ∞ (kernel t) :=
  contDiff_const.mul (contDiff_const.mul $ contDiff_norm_sq ℝ).exp

def wideKernel t x :=
  2 ^ (3/2:ℝ) * kernel (2 * t) x

def firstKernel t a x :=
  -2*t⁻¹*⟪x,a⟫ * kernel t x




variable {V} [NormedAddCommGroup V] [NormedSpace ℝ V] {t : ℝ} (ht : 0 < t)

theorem kernel_fderiv {a} x :
    fderiv ℝ (kernel t) x a = firstKernel t a x := by
  erw [(((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul _).exp.const_mul _).fderiv]
  simp [firstKernel, kernel]
  ring

theorem firstKernel_fderiv a b x :
    fderiv ℝ (firstKernel t a) x b =
      (4*t⁻¹^2*⟪x,a⟫*⟪x,b⟫ - 2*t⁻¹*⟪a,b⟫) * kernel t x := by
  erw [((((hasFDerivAt_id x).inner ℝ $ hasFDerivAt_const a x).const_mul _).mul ((kernel_smooth t).differentiable nofun x).hasFDerivAt).fderiv]
  simp [firstKernel, kernel_fderiv, real_inner_comm]
  ring

/-- The actual whole-space Gaussian average, with no periodic identification. -/
def average t (f : Space → V) x :=
  ∫ y, kernel t y • f (x+y)


/-- This formula continues the actual heat average to t=0 by dilation. -/
def scaledAverage (t : ℝ) (f : Space → V) x :=
  ∫ y, kernel 1 y • f (x + t • y)

section
variable [FiniteDimensional ℝ V] {A : SmoothL2Field V}
theorem field_sup_bound {x} :
    ‖A x‖ ≤ ‖finiteField A‖ := by
  simpa using (finiteField A).norm_coe_le_norm x

theorem ofReal_finiteField_norm :
    ENNReal.ofReal ‖finiteField A‖ = ⨆ x, .ofReal ‖A x‖ := by
  simp [enorm_eq_iSup_enorm]

/-- Smooth L² fields have bounded representatives. -/
theorem field_memLp_top x : MemLp (A $ x + ·) ∞ :=
  memLp_top_of_bound (by have := smooth A
                         fun_prop) _ $ .of_forall fun _ ↦ field_sup_bound

/-- Integration by parts uses genuine spatial derivatives and only the
ordinary integrability of the scalar kernel and its derivative. -/
theorem integration_by_parts {k : Space → ℝ} {k'} (hk : ContDiff ℝ ∞ k)
    (hki : Integrable k) {a} (hk' : ∀ y, fderiv ℝ k y a = k' y)
    (hkai : Integrable k') x :
    (∫ y, k y • fderiv ℝ A (x+y) a) =
      -(∫ y, k' y • A (x+y)) := by
  have := A.smooth.differentiable nofun
  simpa [fderiv_comp_add_left, ← hk'] using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    ((funext hk' ▸ hkai).smul_of_top_left $ field_memLp_top x)
    (by simp [fderiv_comp_add_left]
        exact hki.smul_of_top_left $ field_memLp_top (A := directionalField A a) x)
    (hki.smul_of_top_left $ field_memLp_top x) (fun y _ ↦ hk.differentiable nofun y) fun y _ ↦ by fun_prop

end

section
include ht
theorem kernel_nonneg x : 0 ≤ kernel t x := by
  unfold kernel
  positivity

theorem integral_kernel :
    (∫ x, kernel t x) = 1 := by
  norm_num [kernel, integral_const_mul, integral_rexp_neg_mul_sq_norm, ← rpow_add, pi_pos, ht, -neg_mul]

theorem kernel_integrable : Integrable $ kernel t :=
  .of_integral_ne_zero $ by simp [integral_kernel ht]

theorem wideKernel_integrable : Integrable $ wideKernel t :=
  (kernel_integrable $ by positivity).const_mul _


/-- The widened Gaussian absorbs a constant and a quadratic term together. -/
theorem kernel_moment_bound x {C b}
    (hb : ‖b‖ ≤ C * ((2*t)⁻¹ * ‖x‖^2 + 1)) (hC : 0 ≤ C := by positivity) :
    ‖b * kernel t x‖ ≤ C * wideKernel t x := by
  have := kernel_nonneg ht x
  rw [norm_mul, norm_of_nonneg this, show wideKernel t x = kernel t x * exp ((2*t)⁻¹ * ‖x‖^2) by
    simp [wideKernel, kernel, mul_rpow, le_of_lt pi_pos, le_of_lt ht]
    field_simp
    simp [← rpow_add, ← exp_add]
    ring_nf]
  grw [hb, add_one_le_exp]
  linarith

theorem norm_kernel_integrable : Integrable fun x ↦ ‖x‖ * kernel t x :=
  ((wideKernel_integrable ht).const_mul $ 1+t).mono' (by unfold kernel
                                                         fun_prop) $ .of_forall fun x ↦ by
    apply kernel_moment_bound ht
    simp
    field_simp
    nlinarith [sq_nonneg $ ‖x‖ - 1]












theorem firstKernel_integrable {a} :
    Integrable $ firstKernel t a :=
  ((norm_kernel_integrable ht).const_mul $ 2*t⁻¹*‖a‖).mono' (by unfold firstKernel kernel
                                                                fun_prop) $ .of_forall fun x ↦ by
    have := kernel_nonneg ht x
    simp [firstKernel, abs_of_pos ht, abs_of_nonneg this]
    grw [abs_real_inner_le_norm]
    linarith

/-- Hölder's inequality for the actual integral against a translated field. -/
theorem norm_integral_smul_le (A : SmoothL2Field V) x :
    ‖average t A x‖ ≤ t ^ (-3/4:ℝ) * ‖toLp A‖ := by
  have h x : kernel t x ^ 2 ≤ normalization t * kernel t x := by
    rw [sq, kernel]
    gcongr
    exact mul_le_of_le_one_right (by positivity) $ by simp
                                                      positivity
  have hk := (kernel_integrable ht).const_mul $ normalization t
  have hi := hk.mono' ((kernel_smooth t).continuous.pow 2).aestronglyMeasurable $ .of_forall $ by simpa
  have := integral_mul_norm_le_Lp_mul_Lq .two_two (by simpa using (memLp_two_iff_integrable_sq $ by unfold kernel
                                                                                                    fun_prop).2 hi) $ by simpa using (A.memLp.comp_measurePreserving $ measurePreserving_add_left volume x).norm
  norm_num [← sqrt_eq_rpow, integral_add_left_eq_self (‖A ·‖ ^ 2) x, integral_norm_sq_eq, memLp, ← field_norm] at this
  unfold average
  grw [norm_integral_le_integral_norm]
  simp [norm_smul]
  grw [this]
  gcongr
  apply le_trans (sqrt_le_sqrt $ integral_mono hi hk h)
  rw [integral_const_mul, integral_kernel ht, mul_one, sqrt_eq_rpow, ← rpow_mul $ by positivity]
  norm_num
  exact rpow_le_rpow_of_nonpos ht (by nlinarith [two_le_pi]) $ by norm_num


theorem scaledAverage_eq (f : Space → V) x :
    scaledAverage √t f x = average t f x := by
  simpa [show ∀ y, kernel t (√t • y) = (√t ^ 3)⁻¹ * kernel 1 y by
    intro
    simp [kernel, norm_smul, mul_pow, le_of_lt ht, ne_of_gt ht, mul_rpow, le_of_lt pi_pos, sqrt_eq_rpow, ← rpow_mul_natCast, ← rpow_neg]
    ring_nf, mul_smul, integral_smul, Space, scaledAverage, average, sqrt_ne_zero'.2 ht] using
    Measure.integral_comp_smul_of_nonneg volume (fun y ↦ kernel t y • f (x + y)) √t (hR := by positivity)

theorem average_laplacian (A : SmoothL2Field Space) x :
    average t (Δ A.field) x =
      ∑ i, average t (fderiv ℝ (directionalField A $ axis i) · (axis i)) x := by
  rw [funext $ lapSum _ A.smooth]
  simp [average, smul_sum]
  exact integral_finsetSum _ fun i _ ↦ (kernel_integrable ht).smul_of_top_left $ field_memLp_top (A := directionalField (directionalField A _) _) x
end


theorem fderiv_directional {f : Space → V} (hf : ContDiff ℝ ∞ f) a :
    fderiv ℝ (fderiv ℝ f · a) = fun x ↦ fderiv ℝ (fderiv ℝ f) x a := by
  ext x b
  simpa [fderiv_clm_apply $ (contDiff_infty_iff_fderiv.1 hf).2.differentiable nofun x] using hf.contDiffAt.isSymmSndFDerivAt (by simp) b a

theorem laplacian_comp_fderiv {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (L : CLM _ Space) : Δ (L ∘ fderiv ℝ f) = L ∘ fderiv ℝ (Δ f) := by
  have hd := (contDiff_infty_iff_fderiv.1 hf).2
  have hs a := hd.clm_apply $ contDiff_const (c := a)
  funext x
  apply (hd.contDiffAt.of_le $ by simp).laplacian_CLM_comp_left.trans $ congrArg L _
  simp_rw [lapSum _ hd, funext $ lapSum _ hf, fderiv_fun_sum fun i _ ↦ ((contDiff_infty_iff_fderiv.1 $ hs _).2.clm_apply contDiff_const).differentiable nofun x, fderiv_directional $ hs _, fderiv_directional hf]



abbrev middleCost : ℝ := 30*2^(3/2:ℝ)



-- Merged_OrdinaryEulerBKM

/-! The Beale–Kato–Majda criterion for the maximal ordinary Euler evolution. -/








theorem laplacian_eq_neg_curl_curl {f} (hf : ContDiff ℝ ∞ f)
    (hdiv : ∀ x, divergence f x = 0) : Δ f = -vectorCurl (vectorCurl f) := by
  ext
  simp [vectorCurl_vectorCurl f hf, funext hdiv]

abbrev logarithmicGronwallConstant :=
  12*√(wordEnergy 3 initialDatum)+2*gradientEnergyConstant*middleCost



/-- Every density dominating the maximal vorticity has infinite integral up to the lifespan. -/
theorem lintegral_eq_top_of_vorticity_le {ρ : ℝ → ℝ≥0∞}
    (hrho : ∀ t, ENNReal.ofReal (vortNorm $ maximalField t) ≤ ρ t) :
    (∫⁻ r in Ico 0 Tm, ρ r) = ⊤ := by
  by_contra hfinite
  have := tameEnergyConstant_nonneg 3
  have := wordEnergy_nonneg 3 initialDatum
  have : 0 ≤ gradientEnergyConstant := by
    unfold gradientEnergyConstant
    positivity
  let δ := (2*(1+tameEnergyConstant 3)*(1+wordEnergy 3 initialDatum * exp (gradientEnergyConstant * exp (logarithmicGronwallConstant * (Tm + (∫⁻ r in Ico 0 Tm, ρ r).toReal)))))⁻¹
  rcases exists_between $ max_lt (sub_lt_self _ $ show 0 < δ by positivity) lifespan.duration_pos with ⟨S, hS', hSL⟩
  rcases max_lt_iff.1 hS' with ⟨h1, hS⟩
  let U := lifespan.evolution S hS hSL
  let W := ContinuousMap.mk _ (continuous_finiteField $ continuous_jetLp_mapField curlOperator _
    $ continuous_jetLp_derivative _ U.velocity_continuous).norm
  have hd r := (realIntegral_hasDerivAt S hS.le U.gradientNormPath r).const_add 1
  have h := variable_linear_stability hS.le
    logarithmicGronwallConstant (1 + W)
    (HasDerivAt.continuousOn fun r _ ↦ hd r)
    (fun r _ ↦ (hd r).hasDerivWithinAt) (fun r hr ↦ by
      let s : Icc 0 S := ⟨r, by grind⟩
      simp [extendPath, projIcc_of_mem _ $ Ico_subset_Icc_self hr]
      set Gs := U.gradientIntegral s
      have hg : 0 ≤ Gs := intervalIntegral.integral_nonneg_of_forall hr.1 fun _ ↦ norm_nonneg (finiteField _)
      have hj := sqrt_le_sqrt $ lifespan.evolution_initial .. ▸ U.h3_energy_gradientIntegral s
      set A := U.velocity s
      have hw : 0 ≤ vortNorm A := norm_nonneg _
      set L := gradientEnergyConstant * Gs
      refine le_trans (?_ : _ ≤ ∑ _ : Fin 3, logarithmicGronwallConstant * (1 + vortNorm A) * (1 + Gs) / 3) ?_
      let B := vorticityField A
      let G i := wordField (mapField (-crossLeft (axis i)) B) ![i]
      rw [sqrt_mul' _ $ exp_nonneg _, ← exp_half, ← mul_inv_le_iff₀ $ exp_pos _, ← exp_neg] at hj
      refine norm_le_of_nonempty.mpr fun x ↦ le_trans opNorm_le_sum_columns $ sum_le_sum fun j _ ↦ ?_
      rw [finiteField_apply]
      let D := wordField A ![j]
      change ‖D x‖ ≤ _
      have hS C {a b B} (ha : 0 ≤ a) (hab : a ≤ b)
          (hb : ∀ t > 0, ‖average t (Δ D.field) x‖ ≤ B t * C)
          (hB : IntervalIntegrable B volume a b) :
          ‖scaledAverage √b D x - scaledAverage √a D x‖ ≤ ∫ t in a..b, C / 4 * B t := by
        have := (kernel_smooth 1).continuous
        have := smooth D
        have := smooth D.derivative
        have hl (c : ℝ) := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := c)
            (F := fun s y ↦ kernel 1 y • D (x + s • y)) (F' := fun s y ↦ kernel 1 y • derivative D (x + s • y) y)
            univ_mem (.of_forall fun s ↦ by fun_prop)
            ((kernel_integrable one_pos).smul_bdd _ (by fun_prop) $ .of_forall fun y ↦ field_sup_bound)
            (by fun_prop) (.of_forall fun y s _ ↦ by
              have := kernel_nonneg one_pos y
              grw [norm_smul_of_nonneg this, le_opNorm, field_sup_bound]
              linarith)
            ((norm_kernel_integrable one_pos).const_mul ‖finiteField D.derivative‖) $ .of_forall fun y s _ ↦ by
              simpa [derivative] using ((dif D _).hasFDerivAt.comp_hasDerivAt s
                $ ((hasDerivAt_id s).smul_const y).const_add x).fun_const_smul $ kernel 1 y).2
        have hd t (ht : 0 < t) := ((hl _).scomp t $ hasDerivAt_sqrt ht.ne').congr_deriv $ show _ = (4⁻¹ : ℝ) • average t (Δ D.field) x by
          have hexp z : kernel t z • fderiv ℝ D (x + z) z =
              -(t/2) • ∑ i, firstKernel t (axis i) z • (directionalField D $ axis i) (x + z) := by
            nth_rw 3 [← (basisFun _ ℝ).sum_repr' z]
            simp [firstKernel, axis, smul_sum, smul_smul, real_inner_comm]
            field_simp
          rw [show (∫ y, kernel 1 y • derivative D (x + √t • y) y) = (√t)⁻¹ • average t (fun w ↦ fderiv ℝ D w $ w - x) x by
            rw [← scaledAverage_eq ht, scaledAverage, ← integral_smul]
            simp [smul_comm (√t)⁻¹, sqrt_ne_zero'.2 ht, derivative], average_laplacian ht]
          simp only [average, integration_by_parts (kernel_smooth t) (kernel_integrable ht) kernel_fderiv $ firstKernel_integrable ht, add_sub_cancel_left, hexp, integral_smul]
          rw [integral_finsetSum, sum_neg_distrib]
          match_scalars
          field_simp
          linarith [sq_sqrt ht.le]
          exact fun i _ ↦ (firstKernel_integrable ht).smul_of_top_left $ field_memLp_top x
        exact norm_sub_le_integral_of_norm_deriv_le_of_le hab
          ((continuous_iff_continuousAt.2 (hl ·|>.continuousAt)).comp continuous_sqrt).continuousOn
          (fun t ht ↦ (hd t $ by grind).differentiableAt.differentiableWithinAt)
          (.of_forall fun t ht ↦ (hd t $ by grind).deriv ▸ by
            simp [norm_smul]
            linarith [hb t $ by grind]) $ hB.const_mul _
      have heps := exp_pos $ -(2*L)
      have hh := hS _ le_rfl heps.le
          (fun t ht ↦ le_of_le_of_eq (average_laplacian ht D x ▸ norm_sum_le_of_le _ fun i _ ↦ le_trans (norm_integral_smul_le ht (wordField A ![i, i, j]) x)
          $ mul_le_mul_of_nonneg_left (wordBound_sqrt_energy 3 A 3 le_rfl _) $ by positivity) $ by rw [mul_sum]) $ intervalIntegral.intervalIntegrable_rpow' $ by norm_num
      have hT := exp_pos $ 2*L/3
      have hmid := hS (middleCost * vortNorm A) heps.le (by gcongr
                                                            nlinarith)
        (fun t ht ↦ by
        simp only [show Δ D.field = fun y ↦ ∑ i, (directionalField (G i) $ axis j) y by
          funext y
          erw [laplacian_comp_fderiv A.smooth, comp_apply, show Δ A.field = ∑ i, ⇑(G i) by
              ext y k
              rw [laplacian_eq_neg_curl_curl A.smooth $ solenoidal_representative_divergence (U.solenoidal s) A.smooth A.toLp_ae,
                ← vorticityField_eq, Pi.neg_apply,
                vectorCurl_eq_matrix _ $ dif B y]
              simp [G, wordField_map]
              fin_cases k
              all_goals simp [wordField, curlMatrix, crossLeft_apply, cross, cross_apply, Fin.sum_univ_three, axis],
            fderiv_sum fun i _ ↦ dif (G i) y]
          simp, average, smul_sum]
        erw [integral_finsetSum _ fun i _ ↦ (kernel_integrable ht).smul_of_top_left $ field_memLp_top x]
        have hw := (wideKernel_integrable ht).const_mul $ 10/t
        refine le_of_le_of_eq (norm_sum_le_of_le _ fun i _ ↦ (by
            have hk : ContDiff ℝ ∞ (firstKernel t $ axis j) := (contDiff_const.mul $ contDiff_id.inner ℝ contDiff_const).mul $ kernel_smooth t
            have hb y : ‖fderiv ℝ (firstKernel t $ axis j) y (axis i)‖ ≤ 10/t*wideKernel t y := by
              rw [firstKernel_fderiv]
              apply kernel_moment_bound ht
              grw [norm_sub_le]
              simp [abs_of_pos ht]
              repeat grw [abs_real_inner_le_norm]
              simp
              field_simp
              nlinarith
            erw [integration_by_parts (kernel_smooth t) (kernel_integrable ht) kernel_fderiv $ firstKernel_integrable ht, norm_neg, integration_by_parts hk (firstKernel_integrable ht) (congrFun rfl) $ hw.mono' ((hk.continuous_fderiv nofun).clm_apply continuous_const).aestronglyMeasurable $ .of_forall hb, norm_neg]
            exact norm_integral_le_of_norm_le (hw.mul_const _) $ .of_forall fun y ↦ by
              rw [norm_smul]
              exact mul_le_mul_of_nonneg (hb y) (le_of_eq_of_le (norm_neg _) $ le_trans (cross_norm_le _ _)
                $ by simpa [vortNorm] using field_sup_bound) (norm_nonneg _) $ norm_nonneg _ : _ ≤ ∫ y, _ * vortNorm A)) ?_
        simp [wideKernel, integral_mul_const, integral_const_mul, integral_kernel, ht]
        ring) $ intervalIntegrable_inv_iff.2 $ .inr $ notMem_uIcc_of_lt heps hT
      have hl := norm_integral_smul_le hT D x
      grw [wordBound_sqrt_energy 3 A 1 le_add_self _] at hl
      norm_num [↓scaledAverage_eq heps, ↓scaledAverage_eq hT, scaledAverage, integral_smul_const, integral_kernel, integral_rpow, integral_inv_of_pos heps hT, ← exp_sub, ← exp_mul] at *
      ring_nf at *
      nlinarith [le_trans (norm_le_insert _ _) $ add_le_add (le_trans (norm_le_insert _ _) $ add_le_add hl hmid) hh, mul_nonneg hw hg, sqrt_nonneg $ wordEnergy 3 initialDatum, show 0 ≤ gradientEnergyConstant * middleCost by positivity]
      simp [mul_div_cancel₀]
      rfl) ⟨S, by grind⟩
  rw [← integral_apply _ _ $ 1 + W, map_add] at h
  simp [realIntegral, extendPath] at h
  have : δ ≤ regularizedTime (U.velocity ⟨S, by grind⟩) := inv_anti₀ (inv_pos.1 $ regularizedTime_pos _) $ by
    grw [U.h3_energy_gradientIntegral, lifespan.evolution_initial]
    gcongr
    refine le_trans (le_add_of_nonneg_left zero_le_one) $ le_trans h ?_
    gcongr
    rw [intervalIntegral.integral_of_le hS.le]
    refine le_trans (le_norm_self _) $ le_trans (norm_integral_le_lintegral_norm _) $ ENNReal.toReal_mono hfinite $ le_trans (setLIntegral_mono' measurableSet_Ioc ?_)
      $ lintegral_mono_set $ le_trans Ioc_subset_Icc_self $ Icc_subset_Ico_right hSL
    intro r hr
    dsimp [W]
    rw [projIcc_of_mem _ $ Ioc_subset_Icc_self hr, ← maximalField_eq_evolution, abs_norm]
    bound
  linarith [extendEv hS U $ lifespan.evolution_initial ..]

end EulerPacketInduction

-- Merged_ComparatorMaximalSolution

/-! The canonical maximal fields and their conversion to the reference Sobolev
class. Extension by zero supplies total time paths. -/



namespace Euler
open ENNReal ComparatorBridge

def maximalFieldExtension t :=
  if ht : t ∈ Ico 0 Tm then maximalField ⟨t, ht⟩ else initialDatum

theorem maximalFieldExtension_eq {t} ht :
    maximalFieldExtension t = maximalField ⟨t, ht⟩ := dite_eq_left ht
















theorem vorticityNorm_le_c1 v :
    vorticityNorm v ≤ ‖curlOperator‖ₑ * velocityC1Norm v := by
  simp only [vorticityNorm, velocityC1Norm, ofReal_norm, mul_add, mul_iSup]
  exact le_add_left $ iSup_mono fun x ↦ curlOperator.le_opENorm _

theorem toL2_field {B : SmoothL2Field Space} : toL2 B = toLp B :=
  dite_eq_left B.memLp

theorem maximal_sobolevSolution {I} (hI : I ⊆ Ico 0 Tm := by rfl) :
    ∃ p, EulerSobolevExistenceAndSmoothnessR3On I initialDatum (fun x t ↦ maximalFieldExtension t x) p :=
  have hp t := EulerMeanPressure.gradientSpace_radial_potential (pressureField_mem_gradient $ maximalFieldExtension t) (toLp_ae _) $ smooth _
  have hs (F : _ → _) (hF : ContinuousL2Jets (F ∘ maximalField)) :
      SobolevSmoothOn I fun x t ↦ F (maximalFieldExtension t) x :=
    have hb n :=
      ((hF n).comp $ continuous_inclusion hI).congr
        fun t ↦ maximalFieldExtension_eq (hI t.2) ▸ rfl
    ⟨fun _ _ ↦ smooth _, fun _ _ ↦ memLp _,
      fun n _ _ ↦ integrable _ n,
      continuousOn_iff_continuous_domRestrict.mpr
        $ (continuous_toLp _ $ hb 0).congr fun _ ↦ symm toL2_field,
      fun n ↦ continuousOn_iff_continuous_domRestrict.mpr
        $ (hb n).congr fun _ ↦ symm (dite_eq_left $ integrable _ n)⟩
  ⟨_, fun x t ht ↦ solenoidal_representative_divergence
      (maximalFieldExtension_eq (hI ht) ▸ Evolution.solenoidal _ _) (smooth _) (toLp_ae _) x, by simp [maximalFieldExtension, maximalField, intermediateTime, lifespan.evolution_initial],
    hs id maximalField_jet_continuous,
    fun t _ ↦ (hp t).1.differentiable nofun, _,
    hs projectedRhs $ maximalField_jet_continuous projectedRhs fun _ _ _ ↦
        projectedRhs_continuous _ $ Evolution.velocity_continuous _, fun t ht ↦ by
    have ht' := interior_Ico.le $ interior_mono hI ht
    let s : Ico 0 Tm := ⟨t, Ioo_subset_Ico_self ht'⟩
    let U := horizonEvolution s
    simp only [toL2_field, maximalFieldExtension_eq $ Ioo_subset_Ico_self ht']
    exact ((U.velocityPath_extend ▸ U.derivative_toLp_projected (intermediateHorizon_pos s) _ ▸ U.velocityPath_hasDerivWithinAt (intermediateTime s)).congr_of_mem (fun r hr ↦ by rw [projIcc_of_mem _ hr, maximalFieldExtension_eq $ Icc_subset_Ico_right (intermediateHorizon_lt s) hr, ← maximalField_eq_evolution]) (intermediateTime s).property).hasDerivAt
      $ Icc_mem_nhds ht'.1 $ left_lt_add_div_two.2 ht'.2, fun x t _ ↦ by
      simp [(hp t).2.2, projectedRhs_field]
      abel⟩

-- Merged_ComparatorIdentification

/-!
# Identification of the classical and canonical velocities

On a short interval a stopped flow confines the classical vorticity. Compact
vorticity gives uniform bounds for the spatial jets, and testing the integrated
Euler equation supplies time continuity. Restarting at times of agreement
identifies the whole maximal interval by ordinary Euler uniqueness.
-/



theorem initialDatum_compact : HasCompactSupport initialDatum :=
  .intro (isCompact_closedBall 0 2) fun x hout ↦ isClosed_singleton.mem_of_tendsto (tendsto_sub_nhds_zero_iff.1 $ squeeze_zero_norm (fun n ↦ real_pointwise_H2 (fieldSub (packets n).initialField initialDatum) x) $ by simpa [tensorNorm] using (initialDatum_close 2).const_mul smoothEmbeddingConstant) $ .of_forall fun n ↦ by
    simpa [Stage.initialField, ← SobolevData.velocity_match, Parent.zeroTime] using image_eq_zero_of_notMem_tsupport (hout $ (packets n).initial_support ·)
/-- Compact smooth fields satisfy the comparator's decay: each weighted jet is continuous
with compact support, hence bounded. -/
theorem initialDatum_decay : InitialVelocityConditionDecay initialDatum :=
  ⟨⟨solenoidal_representative_divergence initialDatum_solenoidal initialDatum.smooth initialDatum.toLp_ae, smooth _⟩, fun m K ↦ ((initialDatum_compact.iteratedFDeriv m).norm.mul_right.exists_bound_of_continuous
    $ (initialDatum.smooth.continuous_iteratedFDeriv $ by simp).norm.mul $ (continuous_norm.const_add 1).rpow_const fun x ↦ .inl $ by positivity).imp
      fun C hC x ↦ (le_div_iff₀ $ by positivity).2 $ le_of_abs_le $ hC x⟩



open Fin intervalIntegral EulerNonnegativeLogConvex EulerIntegralPathLimit Measure ContinuousMultilinearMap LinearMap EulerMeanCurlIntegration Submodule Continuous in
theorem local_evolution_of_compactCurl {u0 v p} (h : EulerExistenceAndSmoothnessR3 u0 v p)
    (hc : HasCompactSupport $ vectorCurl u0)
    {S} (hS : 0 < S) :
    ∃ δ ∈ Ioc 0 S, ∃ hd, ∃ U : Evolution δ hd,
      ∀ t, field (U.velocity t) = (v · t) := by
  have hJ := (h.velocity_smooth.prodMk h.pressure_smooth).comp (contDiffOn_snd.prodMk contDiffOn_fst) $ mapsTo_swap_prod _ _
  have hv := hJ.fst
  have hfc t (ht : 0 ≤ t) : ContDiff ℝ ∞ fun x ↦ (v x t, p x t) := hJ.comp_contDiff (contDiff_prodMk_right t) $ by grind
  rcases h.globally_bounded_energy with ⟨E, hE⟩
  obtain ⟨T, R, hTI, hsupport⟩ : ∃ δ R, δ ∈ Ioc 0 S ∧ ∀ t ∈ Icc 0 δ,
      tsupport (vectorCurl (v · t)) ⊆ closedBall 0 R := by
    rcases hc.isBounded.exists_norm_le with ⟨A, hAbound⟩
    rcases (((isCompact_Icc (b := S)).prod $ isCompact_closedBall _ $ A + 2).image_of_continuousOn $ hv.continuousOn.mono $ prod_mono Icc_subset_Ici_self le_top).isBounded.exists_pos_norm_lt with ⟨M, hM, hMb⟩
    refine ⟨min S $ 1 / M, A + 2, by simp [*], fun T ⟨hT, hT'⟩ ↦ closure_minimal ?_ isClosed_closedBall⟩
    intro x hx
    simp
    by_contra! hb
    let K := norm x + 1
    let S := norm ⁻¹' Ioo (A + 2) K ∩ support (vectorCurl (v · T))
    have ho : IsOpen S := (isOpen_Ioo.preimage continuous_norm).inter (vectorCurl_smooth _ (hfc T hT).fst).continuous.isOpen_support
    have hescape R (hR : 0 < R) :
        ∫⁻ _ in S, .ofReal (R - K - T) ≤ ∫⁻ _ in Icc 0 T, .ofReal E := by
      let χ : ContDiffBump (0 : Space) := ⟨R + 1, R + 2, by positivity, by linarith⟩
      have hu : ContDiffOn ℝ ∞ (fun z ↦ χ z.2 • -v z.2 (T - z.1)) (Icc 0 T ×ˢ univ) := (χ.contDiff.comp_contDiffOn contDiffOn_snd).smul (hv.comp ((contDiffOn_const.sub contDiffOn_fst).prodMk contDiffOn_snd) fun _ ↦ by grind).neg
      let path {W} [NormedAddCommGroup W] {f} (hf : ContinuousOn f $ Icc 0 T ×ˢ univ) (hs : ∀ t, tsupport (fun x ↦ f (t, x)) ⊆ tsupport χ) : ContinuousMap _ (BoundedContinuousFunction Space W) :=
        have hu := hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) fun z ↦ ⟨z.1.2, trivial⟩
        ⟨fun t ↦ (⟨⟨_, hu.comp $ .prodMk_right t⟩, χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) $ hs t⟩ : CompactlySupportedContinuousMap Space W).toBoundedContinuousFunction, by
          refine continuous_iff_continuousAt.mpr fun t ↦ BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr fun U hU ↦ ?_
          filter_upwards [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ((⟨_, hu⟩ : ContinuousMap _ W).curry.continuous.tendsto t) _ χ.hasCompactSupport U hU] with a ha x
          by_cases hx : x ∈ tsupport χ
          exact ha x hx
          have hz b := image_eq_zero_of_notMem_tsupport (hx $ hs b ·)
          simp [hz, refl_mem_uniformity hU]⟩
      let C : SmoothTimeField _ Space Space := ⟨path hu.continuousOn fun _ ↦ tsupport_smul_subset_left _ _, fun t ↦ (hu.comp_contDiff (contDiff_prodMk_right _) fun _ ↦ ⟨t.2, trivial⟩ :), fun n ↦ path (contDiffOn_spatial_jet hu n).continuousOn fun t ↦ le_trans (tsupport_iteratedFDeriv_subset (f := fun x ↦ χ x • -v x (T - t)) n) $ tsupport_smul_subset_left _ _, fun _ _ _ ↦ rfl⟩
      let F := flowData hT C
      let X := F.forward
      let V := F.velocity
      have := F.forward_joint_continuous
      -- positions whose trajectories have stayed in the closed ball up to time t
      let Q := ⋂ r ∈ Icc 0 1, {z : ℝ × Space | ‖X (z.1 * r) z.2‖ ≤ R}
      have hQ {t x} (ht : 0 ≤ t) : (t, x) ∈ Q ↔ ∀ r ∈ Icc 0 t, ‖X r x‖ ≤ R := by
        simp [Q, ← show (t * ·) '' Icc 0 1 = Icc 0 t by simp [image_mul_left_Icc ht], -mem_Icc]
      have hnear s x (hx : ‖x‖ ≤ R) :
          C s =ᶠ[𝓝 x] (-v · (T - s)) := by
        filter_upwards [χ.eventuallyEq_one_of_mem_ball $ by simp [χ]; linarith] with y hy
        simp [C, path, hy]
      have hV s hs x hx :
          V s x = -v x (T - s) :=
        (congrArg (C · x) $ projIcc_of_mem hT hs).trans (hnear _ x hx).eq_of_nhds
      clear_value C
      let g t x := indicator Q (fun z ↦ ‖V z.1 (X z.1 z.2)‖ₑ ^ 2) (t, x)
      have hTube : MeasurableSet Q := (isClosed_biInter fun r _ ↦
        isClosed_le (by fun_prop) continuous_const).measurableSet
      have hc := F.continuous.comp $ continuous_fst.prodMk this
      refine le_trans (setLIntegral_mono' (g := fun x ↦ ∫⁻ t in Icc 0 T, g t x) ho.measurableSet fun x hx ↦ ?_) ?_
      rcases (isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const
          $ by fun_prop) inter_subset_left).exists_isLeast $ show ∃ t ∈ Icc 0 T, R ≤ ‖X t x‖ by
        by_contra! hstay
        let Y r := X (T - r) x
        have hY r (hr : r ∈ Icc 0 T) : HasDerivAt Y (v (Y r) r) r := by
          simpa [hV (T - r) (by grind) (Y r) (hstay _ $ by grind).le] using show HasDerivAt Y (-V _ (Y r)) r from (F.forward_hasDerivAt ..).comp_const_sub T r
        have hYT : Y T = x := by simp [Y, X]
        have hcY := HasDerivAt.continuousOn hY
        have hM1 := (le_div_iff₀ hM).mp $ le_trans hT' $ min_le_right _ _
        linarith [hx.1.1, hYT ▸ image_norm_le_of_norm_deriv_right_lt_deriv_boundary hcY
          (fun r hr ↦ (hY r $ Ico_subset_Icc_self hr).hasDerivWithinAt) (by
            simpa using hAbound _ $ subset_tsupport _ $ funext h.initial_condition ▸ fun hz ↦
              hx.2 $ hYT ▸ by
                let w r := vectorCurl (v · r) $ Y r
                let B r := fderiv ℝ (v · r) $ Y r
                have hp := continuousOn_id.prodMk hcY
                have hw := (joint_vectorCurl_contDiffOn hv).continuousOn.comp hp fun _ ↦ by grind
                have hB := (contDiffOn_spatial_fderiv hv).continuousOn.comp hp fun _ ↦ by grind
                have hd r (hr : r ∈ Ioo 0 T) : HasDerivAt w (B r $ w r) r := by
                  let x := Y r
                  let u (z : ℝ × Space) := v z.2 z.1
                  let C := curlOperator.comp $ (compL ℝ ..).flip $ inr ℝ ℝ Space
                  have hu : ContDiffAt ℝ (1 + 1) u (r, x) :=
                    (hv.contDiffAt $ prod_mem_nhds (Ici_mem_nhds hr.1) univ_mem).of_le $ by simp
                  let D := C.comp $ fderiv ℝ (fderiv ℝ u) (r, x)
                  have hdu := hu.fderiv_right_succ.differentiableAt_one
                  have hnear := (hu.eventually nofun).mono fun _ hs ↦ hs.differentiableAt nofun
                  have hc : HasFDerivAt (fun z ↦ vectorCurl (v · z.1) z.2) D (r, x) := by
                    apply (C.hasFDerivAt.comp _ hdu.hasFDerivAt).congr_of_eventuallyEq
                    filter_upwards [hnear] with ⟨s, y⟩ hz
                    have hs := hz.hasFDerivAt.comp y $ hasFDerivAt_prodMk_right s y
                    erw [vectorCurl_eq_matrix _ hs.differentiableAt, hs.fderiv]
                    rfl
                  have hvel := ((apply ℝ Space (1, 0)).hasFDerivAt.comp x
                    $ hdu.hasFDerivAt.comp x $ hasFDerivAt_prodMk_right r x).congr_of_eventuallyEq $ by
                      filter_upwards [((prodMk_right r).tendsto x).eventually hnear] with y hy
                      exact ((h.pointwise_euler y r hr.1.le).hasDerivAt $ Ici_mem_nhds hr.1).unique (hy.hasFDerivAt.comp_hasDerivAt r $ (hasDerivAt_id r).prodMk $ hasDerivAt_const r y :)
                  have hs := hfc r hr.1.le
                  refine (hc.comp_hasDerivAt r $ (hasDerivAt_id r).prodMk $ hY r $ by grind).congr_deriv ?_
                  erw [← Prod.fst_add_snd ((1 : ℝ), v x r), map_add, show D (1, 0) = vectorCurl (fun y ↦ -fderiv ℝ (v · r) y (v y r) - gradient (p · r) y) x by
                      rw [vectorCurl_eq_matrix _ hvel.differentiableAt, hvel.fderiv]
                      exact congrArg curlMatrix $ ext fun b ↦ hu.isSymmSndFDerivAt (by norm_num) .., ← DFunLike.congr_fun (hc.comp x $ hasFDerivAt_prodMk_right r x).fderiv $ v x r]
                  simp [vectorCurl_euler_rhs hs.fst hs.snd x
                    $ h.div_free _ r hr.1.le, comp_def]
                  rfl
                rcases isCompact_Icc.exists_bound_of_continuousOn hB with ⟨K, hK⟩
                refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hw ?_ hz
                  (fun r hr ↦ (B r).le_of_opNorm_le (hK r $ Ico_subset_Icc_self hr) _)
                  T $ by grind
                intro r hr
                have hn := Ioo_mem_nhdsGT hr.2
                apply hasDerivWithinAt_Ici_of_tendsto_deriv
                  (fun s hs ↦ (hd s $ by grind).differentiableAt.differentiableWithinAt)
                  ((hw r $ by grind).mono $ by grind) hn
                exact (hB.clm_apply hw r $ by grind).mono_of_mem_nhdsWithin
                  (mem_of_superset hn $ by grind) |>.congr'
                    (eventuallyEq_of_mem hn fun s hs ↦ symm (hd s $ by grind).deriv))
          (fun r ↦ (hasDerivAt_mul_const M).const_add A) (fun r hr he ↦ hMb _ ⟨(r, Y r), ⟨by grind, mem_closedBall_zero_iff.mpr $ by nlinarith [hr.2]⟩, rfl⟩) (by grind)]
      with ⟨s, ⟨hsI, hs⟩, hbefore⟩
      rw [ofReal_sub _ hT, tsub_le_iff_right]
      grw [le_trans (sub_le_sub hs $ F.forward_zero x ▸ hx.1.2.le) $ (show (∫ r in Ico 0 s, V r (X r x)) = X s x - X 0 x by
          rw [integral_Ico_eq_integral_Ioc, ← integral_of_le hsI.1]
          exact integral_eq_sub_of_hasDerivAt (fun r _ ↦ F.forward_hasDerivAt r x) $ (hc.comp $ .prodMk_left x).intervalIntegrable _ _) ▸ norm_sub_norm_le _ _, ofReal_norm, enorm_integral_le_lintegral_enorm, lintegral_mono fun r ↦ (le_total ‖V r (X r x)‖ₑ 1).elim (·.trans le_add_self) fun h ↦ le_trans (le_self_pow₀ h two_ne_zero) le_self_add]
      simp [lintegral_add_right _ measurable_const]
      exact add_le_add (le_trans (setLIntegral_mono' measurableSet_Ico fun r hr ↦ ge_of_eq (indicator_of_mem ((hQ hr.1).2 fun q hq ↦ le_of_not_gt fun h ↦ by grind [hbefore ⟨by grind, le_of_lt h⟩]) _))
        $ lintegral_mono_set $ by grind) $ ofReal_le_ofReal hsI.2
      rw [← lintegral_lintegral_swap (f := g) ((hc.measurable.enorm.pow_const 2).indicator hTube).aemeasurable]
      refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
      have hB := hTube.preimage $ measurable_prodMk_left (x := s)
      grw [setLIntegral_le_lintegral]
      refine le_trans (lintegral_indicator hB _).le ?_
      calc
        _ = ∫⁻ y in X s '' _, ‖v y (T - s)‖ₑ ^ 2 := by
          rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB
            (fun x _ ↦ (forward_hasFDerivAt_label T hT C ⟨s, hs⟩ x).hasFDerivWithinAt)
            (F.flowHomeomorph 0 s).injective.injOn]
          refine setLIntegral_congr_fun hB fun x hx ↦ ?_
          replace hx := (hQ hs.1).1 hx
          simp [show ((jacobianEvolution hT C x).forward ⟨s, hs⟩).det = 1 by
            let U := jacobianEvolution hT C x
            simpa [det, jacobianEvolution, extendPath, U, constructedEvolution_initial, projIcc_of_mem hT hs] using deriv_zero_const s (g := fun u ↦ (extendPath hT U.forward u).det) (fun r hr ↦ by
              simpa [show trace ℝ Space (C.derivative.superposition (pathFamily hT C x) ⟨r, by grind⟩).toLinearMap = 0 by
                erw [C.derivativeField_eq, (hnear _ _ $ hx r hr).fderiv_eq]
                simpa [divergence] using h.div_free _ _ $ by grind] using operatorJacobi _ (fun _ ↦ _) r $ ((U.derivative ⟨r, by grind⟩).congr_deriv $ congrArg _ (IccExtend_of_mem hT _ _).symm).mono $ by grind) ⟨s, by grind⟩, hV s hs _ $ hx s $ by grind]
          rfl
        _ ≤ .ofReal E := by
          grw [setLIntegral_le_lintegral]
          have he := ofReal_integral_norm_eq_lintegral_enorm
            (h.integrable _ $ sub_nonneg.mpr hs.2).integrable_sq
          simp at he
          exact he ▸ ofReal_le_ofReal (hE _ $ by grind).le
    rcases exists_nat_mul_gt (ho.measure_pos volume ⟨x, ⟨hb, lt_add_one _⟩, hx⟩).ne'
      $ mul_ne_top ofReal_ne_top ofReal_ne_top with ⟨n, hlarge⟩
    apply hlarge.not_ge
    simpa using hescape (K + (T + n)) $ by positivity
  have hT := le_of_lt hTI.1
  let V (t : Icc 0 T) := (v · t)
  have hu (t : Icc 0 T) := (hfc t t.2.1).fst
  rcases cutoff_derivative_bound with ⟨N, hN0, hN⟩
  have hS {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) (hL2 : MemLp h 2) (hLapL2 : MemLp (Δ h) 2) :
      MemLp (gradient h) 2 ∧
        (∫ x, ‖gradient h x‖ ^ 2) ≤ (N ^ 2 + 1) * (∫ x, h x ^ 2) + ∫ x, Δ h x ^ 2 := by
    have ha := (contDiff_gradient hh).continuous
    have hF n := (gradient_memLp (cutoff_compact n).mul_right $ (cutoff_smooth n).mul hh).norm.integrable_sq
    rw [memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) $ ha.aestronglyMeasurable.norm.pow 2]
    refine ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal $ ae_of_all _ fun _ ↦ sq_nonneg _).2 $ lt_of_le_of_lt ?hi ofReal_lt_top⟩, toReal_le_of_le_ofReal (by positivity) ?hi⟩
    exact le_trans (le_of_eq_of_le (lintegral_congr fun x ↦ (tendsto_ofReal $ ((toDual ℝ Space).symm.continuous.continuousAt.tendsto.comp $ cutoffField_fderiv_tendsto h hh x).norm.pow 2).liminf_eq).symm $ lintegral_liminf_le' fun n ↦ (hF n).1.aemeasurable.ennreal_ofReal) $
        liminf_le_of_frequently_le' $ .of_forall fun n ↦ ofReal_integral_eq_lintegral_ofReal (hF n) (ae_of_all _ fun _ ↦ sq_nonneg _) ▸ ofReal_le_ofReal (by
      have hsn := cutoff_smooth n
      have := contDiff_gradient hsn
      have hlocC : Integrable fun x ↦ h x ^ 2 * ‖gradient (cutoff n) x‖ ^ 2 :=
        integrable_of_hasCompactSupport (by fun_prop) $ (compactSupport_gradient $ cutoff_compact n).mono fun x hx h0 ↦ hx $ by simp [h0]
      have hsource : Integrable fun x ↦ cutoff n x * (cutoff n x * h x) * Δ h x :=
        ((hsn.mul $ hsn.mul hh).continuous.memLp_of_hasCompactSupport (p := 2) (cutoff_compact n).mul_right).integrable_mul hLapL2
      have hip := gradient_test_integration_by_parts _ (contDiff_gradient hh) (cutoff n * (cutoff n * h)) (cutoff_compact n).mul_right $ hsn.mul $ hsn.mul hh
      simp only [Pi.mul_apply, divergence_gradient_eq_laplacian h hh] at hip
      rw [funext fun x ↦ show ⟪gradient (cutoff n * (cutoff n * h)) x, gradient h x⟫ = ‖gradient (cutoff n * h) x‖ ^ 2 - h x ^ 2 * ‖gradient (cutoff n) x‖ ^ 2 by
        have hdeta := hsn.differentiable nofun x
        have hdh := hh.differentiable nofun x
        have gm {g} (hg : DifferentiableAt ℝ g x) : gradient (cutoff n * g) x = g x • gradient (cutoff n) x + cutoff n x • gradient g x := by
          simp [gradient, fderiv_mul hdeta hg, add_comm]
        rw [gm $ hdeta.mul hdh, gm hdh]
        simp only [Pi.mul_apply, inner_add_left, real_inner_smul_left, norm_add_sq_real, norm_smul, mul_pow, norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq, real_inner_smul_right]
        ring, integral_sub (hF n) hlocC, sub_eq_iff_eq_add] at hip
      rw [hip, neg_add_eq_sub, ← integral_sub hlocC hsource,
        ← MeasureTheory.integral_const_mul, ← integral_add (hL2.integrable_sq.const_mul _) hLapL2.integrable_sq]
      refine integral_mono (hlocC.sub hsource) ((hL2.integrable_sq.const_mul _).add hLapL2.integrable_sq)
        fun x ↦ ?_
      simp [gradient]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (le_trans (hN n x) $ mul_le_of_le_one_right hN0 $ cutoffScale_le_one n) 2, sq_nonneg $ h x + Δ h x, (cutoff_bounds n x).elim (pow_le_one₀ (n := 2))])
  have hrec n (w : Fin n → Fin 3) :
      (∃ B, ∀ t, MemLp (wordDerivative direction (V t) w) 2 ∧
        (∫ x, ‖wordDerivative direction (V t) w x‖ ^ 2) ≤ B) ∧
        ∀ t, Δ (wordDerivative direction (V t) w) = wordDerivative direction (-vectorCurl (vectorCurl $ V t) ·) w := by
    induction n
    exact ⟨⟨E, fun t ↦
        ⟨(memLp_norm_iff (hu t).continuous.aestronglyMeasurable).mp $ h.integrable t t.2.1,
          le_of_lt (hE t t.2.1)⟩⟩, fun t ↦ laplacian_eq_neg_curl_curl (hu t) (h.div_free · t t.2.1)⟩
    rename_i n ih
    have hw {f : Space → Space} (hf : ContDiff ℝ ∞ f) :
        wordDerivative direction f w = directional direction (wordDerivative direction f $ tail w) (w 0) :=
      funext fun x ↦ (hf.differentiable_iteratedFDeriv (by norm_cast; simp) x).iteratedFDeriv_succ_apply_left'
    rcases ih $ tail w with ⟨⟨B, hB⟩, he⟩
    let eval := apply ℝ _ Space $ direction ∘ tail w
    let g r := wordDerivative direction (-vectorCurl (vectorCurl (v · r))) $ tail w
    have hsub t ht x (hx : ¬_) : g t x = 0 :=
      image_eq_zero_of_notMem_tsupport (hx $ le_trans (tsupport_comp_subset eval.map_zero _) (le_trans (tsupport_iteratedFDeriv_subset n) $ le_trans (tsupport_neg _).le $ le_trans (vectorCurl_support _) $ hsupport t ht) ·)
    rcases isCompact_Icc.bddAbove_image
      $ continuousOn_integral_of_compact_support (μ := volume) (isCompact_closedBall (0 : Space) R) ((eval.contDiff.comp_contDiffOn $ contDiffOn_spatial_jet ((joint_vectorCurl_contDiffOn $ joint_vectorCurl_contDiffOn hv).neg.mono $ prod_mono_left Icc_subset_Ici_self) n).continuousOn.norm.pow 2)
        fun t x ht hx ↦ by
          change ‖g t x‖ ^ 2 = 0
          simp [hsub t ht x hx]
      with ⟨D, hD⟩
    have hc t := (vectorCurl_smooth _ $ vectorCurl_smooth _ $ hu t).neg
    refine ⟨⟨(N ^ 2 + 1) * B + D, fun t ↦ ?_⟩, fun t ↦ ?_⟩
    rw [hw $ hu t]
    rcases hB t with ⟨hL2, hb⟩
    have hf := wordDerivative_contDiff direction (hu t) $ tail w
    set f := wordDerivative direction (V t) $ tail w
    have hLap : MemLp (Δ f) 2 := he t ▸ (wordDerivative_contDiff direction (hc t) _).continuous.memLp_of_hasCompactSupport
        (.intro (isCompact_closedBall _ _) $ hsub t t.2)
    have hk j x : directional direction f (w 0) x j = partialDerivative (f · j) (w 0) x :=
      symm (fderiv_coordinate f x (hf.differentiable nofun x) j _)
    have hj j := hS ((contDiff_piLp 2).mp hf j) (hL2.eval_piLp j)
      $ by simpa [vector_laplacian_coordinate f hf] using hLap.eval_piLp j
    have hm j : MemLp (directional direction f (w 0) · j) 2 :=
      by simpa [hk, gradient_coordinate] using (hj j).1.eval_piLp $ w 0
    use .of_eval_piLp hm
    grw [← hb, ← (he t ▸ hD ⟨t, t.2, rfl⟩ : ∫ x, ‖Δ f x‖ ^ 2 ≤ D)]
    simp_rw [real_norm_sq_eq]
    rw [integral_finsetSum _ fun j _ ↦ (hm j).integrable_sq, integral_finsetSum _ fun j _ ↦ (hL2.eval_piLp j).integrable_sq,
      integral_finsetSum _ fun j _ ↦ (hLap.eval_piLp j).integrable_sq, mul_sum, ← sum_add_distrib]
    gcongr with j
    grw [integral_mono (hm j).integrable_sq (hj j).1.norm.integrable_sq fun x ↦ by simpa [hk, ← gradient_coordinate] using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (gradient (f · j) x) $ w 0) 2]
    simpa [← vector_laplacian_coordinate f hf] using (hj j).2
    rw [hw $ hu t, hw $ hc t, ← he]
    exact laplacian_comp_fderiv (wordDerivative_contDiff direction (hu t) _)
      $ apply ℝ Space $ direction $ w 0
  choose B hB using fun n w ↦ (hrec n w).1
  have hj t n := finite_domination volume _
    (iteratedFDeriv ℝ n $ V t) ((hu t).continuous_iteratedFDeriv $ by simp).aestronglyMeasurable
    (fun w _ ↦ (hB n w t).1.norm) fun x ↦ multilinear_norm_le_coordinate_sum ..
  let W t := mk (V t) (hu t) (hj t · |>.1)
  let M n := ∑ w, √(B n w)
  have hM n t : ‖jetLp (W t) n‖ ≤ M n := by
    grw [norm_jetLp, (hj t n).2]
    exact sum_le_sum fun w _ ↦ le_sqrt_of_sq_le $ by simpa [integral_norm_sq_eq _ (hB n w t).1] using! (hB n w t).2
  have hs t :=
    smooth_mem_solenoidal (hu t) (W t).memLp (h.div_free · t t.property.1)
  let u r : solenoidalSpace := ⟨toLp (W r), hs r⟩
  let b r : solenoidalSpace := ⟨toLp (projectedRhs $ W $ projIcc 0 T hT r),
    projectedRhs_toLp _ ▸ solenoidalSpace.neg_mem (solenoidalProjection_mem _)⟩
  have htest ψ s t :
      ⟪(compactCurlMap ψ : L2), toLp (W t) - toLp (W s)⟫ =
        ∫ r in s..t, ⟪compactCurlMap ψ, b r⟫ := by
    let φ : Space → Space := curlTest ψ
    have hrep : _ =ᵐ[_] φ := coe_compactCurlMap ψ ▸ testValue_ae _
    have hpair A := (L2.inner_def _ _).trans $ integral_congr_ae $ hrep.comp₂ (inner ℝ) $ toLp_ae A
    have hphi := (curlTest ψ).smooth.continuous
    have hc := (curlTest ψ).compact
    let F r x := ⟪φ x, -fderiv ℝ (v · r) x (v x r) - gradient (p · r) x⟫
    have ha :=
      (contDiffOn_spatial_fderiv hv).continuousOn.neg.clm_apply hv.continuousOn
    have hG :=
      (toDual ℝ Space).symm.continuous.comp_continuousOn
        (contDiffOn_spatial_fderiv hJ.snd).continuousOn
    have hforce := ha.sub hG
    have hst := uIcc_subset_Icc s.property t.property
    have hst' := le_trans hst Icc_subset_Ici_self
    have hFTC x :
        (∫ r in s..t, F r x) = ⟪φ x, v x t - v x s⟫ := by
      have hi := (hforce.comp (prodMk_left x).continuousOn
          fun _ hr ↦ ⟨hst' hr, trivial⟩).intervalIntegrable (μ := volume)
      exact ((innerSL ℝ _).intervalIntegral_comp_comm hi).trans $ congrArg _
        $ integral_eq_sub_of_hasDeriv_right
          ((h.velocity_time_contDiffOn x).continuousOn.mono hst')
          (fun r hr ↦ let h0 := hst' $ Ioo_subset_Icc_self hr
            (h.pointwise_euler x r h0).mono $ Ioi_subset_Ici h0) hi
    rw [← toLp_fieldSub, hpair]
    simp [W, V, ← hFTC]
    refine (intervalIntegral_integral_swap ?_).symm.trans $ integral_congr fun r hr ↦ ?_
    rw [restrict_prod_eq_prod_univ]
    refine ((((hphi.comp continuous_snd).continuousOn.inner hforce).mono $ prod_mono hst' le_top).integrableOn_compact
      $ isCompact_uIcc.prod hc).of_forall_sdiff_eq_zero (measurableSet_uIoc.prod .univ) ?_
    rintro ⟨r, x⟩ ⟨hx, hx'⟩
    simp [F, φ, image_eq_zero_of_notMem_tsupport fun h ↦ hx' ⟨uIoc_subset_uIcc hx.1, h⟩]
    have hi {q} (hq : ContinuousOn q $ Ici 0 ×ˢ univ) :=
      (hphi.inner (𝕜 := ℝ) $ hq.comp_continuous (.prodMk_right r)
        fun _ ↦ ⟨hst' hr, trivial⟩).integrable_of_hasCompactSupport (μ := volume)
        $ hc.mono fun x hx h0 ↦ hx $ by simp [h0]
    simp only [b, F, inner_sub_right]
    erw [integral_sub (hi ha) $ hi hG, show ∫ x, ⟪φ x, gradient (p · r) x⟫ = 0 by
        rcases hc.isBounded.subset_ball_lt 0 0 with ⟨R, hR0, hR⟩
        let k : ContDiffBump (0 : Space) := ⟨R, R + 1, hR0, by linarith⟩
        let q x := k x * p x r
        refine (MeasureTheory.integral_congr_ae ?_).trans $ weak_divergence_test (compactCurlMap ψ).2 q k.hasCompactSupport.mul_right $ k.contDiff.mul (hfc r $ hst' hr).snd
        filter_upwards [hrep] with x hx
        rw [hx]
        by_cases hs : x ∈ tsupport φ
        rw [(show q =ᶠ[𝓝 x] (p · r) from (k.eventuallyEq_one_of_mem_ball $ hR hs).mono fun y hy ↦ by simp [q, hy]).gradient_eq, real_inner_comm]
        simp [image_eq_zero_of_notMem_tsupport hs], projIcc_of_mem hT $ hst hr,
      projectedRhs_toLp, inner_neg_right, solenoidalProjection, starProjection_apply, ← coe_inner, inner_orthogonalProjectionOnto_eq_of_mem_left, hpair]
    simp [W, V, φ, MeasureTheory.integral_neg]
  let K := smoothEmbeddingConstant * ∑ n ∈ range 3, M n

  have hl : LipschitzWith (K * M 1).toNNReal u := .of_dist_le_mul fun t s ↦ by
    rw [dist_eq_norm, ← innerSL_apply_norm ℝ]
    refine (innerSL ℝ _).opNorm_le_bound (by positivity)
      $ isClosed_property compactCurlMap_dense
        (isClosed_le (by fun_prop) $ by fun_prop) fun φ ↦ ?_
    erw [innerSL_apply_apply, real_inner_comm, htest]
    exact le_of_le_of_eq (norm_integral_le_of_norm_le_const (fun r _ ↦ by
          grw [norm_inner_le_norm]
          gcongr
          have hK x : ‖(W $ projIcc 0 T hT r) x‖ ≤ K := le_trans (real_pointwise_H2 _ x)
            $ mul_le_mul_of_nonneg_left (by gcongr; apply hM) smoothEmbeddingConstant_nonneg
          refine (congrArg Norm.norm $ projectedRhs_toLp _).trans_le ?_
          grw [norm_neg, solenoidalProjection_apply_norm_le, advection_norm_velocity _ _ K hK, ← le_coe_toNNReal]
          gcongr
          exact le_trans (norm_nonneg _) $ hK 0
          simpa [← norm_jetLp_zero, norm_derivative_jetLp] using hM 1 _)) $ mul_rotate ..
  have hj : ContinuousL2Jets W := fun q ↦ by
    refine continuous_iff_continuousAt.mpr fun s ↦ tendsto_sub_nhds_zero_iff.mp $ squeeze_zero_norm (fun t ↦ ?_) $ by
      simpa [-sqrt_mul] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp $ hl.continuous.subtype_val.continuousAt).mul_const $ M (q + q) + M (q + q)).sqrt.const_mul $ 3 ^ q
    grw [← jetLp_fieldSub, jet_norm_le_word_sum, sum_le_sum fun w _ ↦ word_norm_le_maximum _ w]
    simp [-sqrt_mul]
    apply le_sqrt_of_sq_le
    grw [sq, between _ (wordMaximum_nonneg _) (wordMaximum_logconvex _) 0 q q bot_le le_rfl]
    gcongr
    exact wordMaximum_nonneg _ _
    simp [u, toLp_fieldSub, wordMaximum]
    refine sup'_le _ _ fun w _ ↦ ?_
    grw [wordField_toLp_norm_le, jetLp_fieldSub]
    exact norm_sub_le_of_le (hM _ t) $ hM _ s
  let ι := solenoidalSpace.subtypeL
  have hint s : ι (u s) = ι (u ⟨0, by grind⟩) + ∫ r in 0..s, ι (b r) := by
    have hi := (show Continuous b from ((projectedRhsPath hj).continuous.comp continuous_projIcc).subtype_mk _).intervalIntegrable (μ := volume) 0 s
    rw [ι.intervalIntegral_comp_comm hi, ← map_add]
    exact congrArg ι $ sub_eq_iff_eq_add'.mp
      $ compactCurlMap_dense.eq_of_inner_right (𝕜 := ℝ)
        fun φ ↦ (htest φ _ s).trans $ (innerSL ℝ _).intervalIntegral_comp_comm hi
  exact ⟨T, hTI, hT, ofProjected W hj hs fun r hr ↦ projIcc_of_mem hT (Ioo_subset_Icc_self hr) ▸
    hasDerivAt_of_integral_equation _ _ (fieldPath hj) (projectedRhsPath hj) hint r hr, fun _ ↦ rfl⟩

theorem initialDatum_no_global_solution :
    ¬∃ v p, EulerExistenceAndSmoothnessR3 initialDatum v p := by
  rintro ⟨v, p, h⟩
  have hsh a (ha : 0 ≤ a) : EulerExistenceAndSmoothnessR3 (v · a) (v · $ a + ·) (p · $ a + ·) :=
    have hs := (h.velocity_smooth.prodMk h.pressure_smooth).comp (contDiffOn_fst.prodMk $ contDiffOn_const.add contDiffOn_snd) $ (mapsTo_id _).prodMap fun _ ↦ add_nonneg ha
    ⟨⟨fun x t ht ↦ by
      erw [((h.pointwise_euler x _ $ add_nonneg ha ht).scomp t ((hasDerivWithinAt_id t _).const_add a) fun _ ↦ add_nonneg ha).derivWithin $ uniqueDiffOn_Ici _ _ ht]
      module, fun x _ ↦ h.div_free x _ ∘ add_nonneg ha, by simp, hs.fst, hs.snd⟩, fun _ ↦ h.integrable _ ∘ add_nonneg ha, h.globally_bounded_energy.imp fun _ hE _ ↦ hE _ ∘ add_nonneg ha⟩
  rcases (isCompact_Icc.prod $ isCompact_closedBall _ _).exists_bound_of_continuousOn
    $ (joint_vectorCurl_contDiffOn $ h.velocity_smooth.comp (contDiffOn_snd.prodMk contDiffOn_fst) $ mapsTo_swap_prod _ _).continuousOn.mono
      $ prod_mono Icc_subset_Ici_self le_top with ⟨M, hM⟩
  apply ne_of_lt (lintegral_const_lt_top ofReal_ne_top) ∘ lintegral_eq_top_of_vorticity_le
  intro t
  erw [ofReal_finiteField_norm, vorticityField_eq]
  apply iSup_le
  intro x
  by_cases hx : x ∈ canonicalVorticityBall
  gcongr
  convert hM (t, x) ⟨Ico_subset_Icc_self t.2, hx⟩ using 3
  rfl
  let U := horizonEvolution t
  have := Fact.mk $ le_of_lt $ intermediateHorizon_pos t
  apply ((isClosed_eq ((BoundedContinuousFunction.continuous_coe.comp $ continuous_finiteField U.velocity_continuous).congr fun _ ↦ funext $ finiteField_apply _) $ continuous_pi fun x ↦
      ((h.velocity_time_contDiffOn x).continuousOn.mono Icc_subset_Ici_self).domRestrict).inter isClosed_Icc).mem_of_ge_of_forall_exists_gt
    (funext h.initial_condition ▸ congrArg field (lifespan.evolution_initial ..) :) bot_le
  intro r hr
  rcases local_evolution_of_compactCurl (hsh r r.2.1)
    (hr.1 ▸ maximalField_eq_evolution .. ▸ .intro (isCompact_closedBall _ _) (canonical_vorticity_eq_zero_outside _)) $ sub_pos.mpr hr.2.2 with ⟨d, ⟨hd, hdb⟩, _, W, hW⟩
  exact ⟨⟨r + d, by grind⟩, W.velocity_eq_of_initial ⟨(U.velocity ⟨r + ·, by grind⟩), (U.pressureForce ⟨r + ·, by grind⟩),
    (U.velocity_continuous · |>.comp $ by fun_prop), (U.pressure_continuous · |>.comp $ by fun_prop),
    fun _ ↦ U.solenoidal _, fun _ ↦ U.gradient _, fun s hs x ↦ ((U.time_law _ (by grind) x).comp_const_add _ s).congr_of_eventuallyEq $ by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with q hq
      simp (disch := grind) [projIcc_of_mem]⟩
    (congrArg toLp $ field_ext $ by simpa [hW] using hr.1) ⟨d, by grind⟩ ▸ hW _,
    lt_add_of_pos_right _ hd, le_sub_iff_add_le'.1 hdb⟩
  simp [canonical_vorticity_eq_zero_outside, hx]


local notation "ℝ³" => EuclideanSpace ℝ $ Fin 3

theorem euler_breakdown_R3 :
    ∃ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ ∧
      ¬ (∃ v p, EulerExistenceAndSmoothnessR3 u₀ v p) :=
  ⟨_, initialDatum_decay, initialDatum_no_global_solution⟩

-- Match the reference's elaboration of ENNReal suprema independently of import order.
attribute [local instance] CompletePartialOrder.toSupSet

theorem exists_compact_smooth_euler_singularity :
    ∃ (u₀ : ℝ³ → ℝ³) (Tstar : ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      InitialVelocityConditionDecay u₀ ∧ HasCompactSupport u₀ ∧ u₀ ≠ 0 ∧
      0 < Tstar ∧ Tstar ≤ 1 ∧
      EulerSobolevExistenceAndSmoothnessR3On (Ico 0 Tstar) u₀ v p ∧
      (∃ E : ℝ, ∀ t ∈ Ico (0 : ℝ) Tstar, (∫ x : ℝ³, ‖v x t‖ ^ 2) < E) ∧
      (∀ T : ℝ, 0 < T →
        ((∃ w q, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) u₀ w q) ↔ T < Tstar)) ∧
      (∀ T ∈ Ioo 0 Tstar,
        (⨆ t ∈ Icc (0 : ℝ) T, velocityC1Norm (v · t)) < ⊤ ∧
        (∫⁻ t in Ico (0 : ℝ) T, vorticityNorm (v · t)) < ⊤) ∧
      Filter.limsup (fun t : ℝ => velocityC1Norm (v · t)) (𝓝[<] Tstar) = ⊤ ∧
      (∫⁻ t in Ico (0 : ℝ) Tstar, vorticityNorm (v · t)) = ⊤ ∧
      ¬ (∃ w q, EulerExistenceAndSmoothnessR3 u₀ w q) :=
    have hI := lintegral_eq_top_of_vorticity_le (maximalFieldExtension_eq ·.2 ▸ ofReal_finiteField_norm.le)
    have hc S (hSL : S < Tm) : (⨆ t ∈ Icc 0 S, velocityC1Norm (maximalFieldExtension t)) < ⊤ :=
      (isCompact_range
        $ ((continuous_finiteField maximalField_jet_continuous).norm.add $ (continuous_finiteField $ continuous_jetLp_derivative _ maximalField_jet_continuous).norm).comp $ continuous_inclusion $ Icc_subset_Ico_right hSL).bddAbove.elim fun M hM ↦
      lt_of_le_of_lt (iSup₂_le fun t ht ↦ by simpa [maximalFieldExtension_eq $ Icc_subset_Ico_right hSL ht, ofReal_add, ofReal_finiteField_norm, -ofReal_norm] using!
        ofReal_le_ofReal $ hM $ mem_range_self ⟨t, ht⟩) ofReal_lt_top
    ⟨_, _, _, _, initialDatum_decay, initialDatum_compact, fun hz ↦ initialDatum_no_global_solution ⟨0, 0, by
      constructor
      constructor
      all_goals simp_all [divergence, contDiffOn_const, uncurry_def]
      use 1
      simp⟩,
    lifespan.duration_pos, le_trans (Real.sSup_le (initialDatum_no_packet_horizon 0) (le_of_lt $ Parent.T_pos _))
    $ le_trans (packets 0).horizon_le constructionScales.time_small, Exists.choose_spec maximal_sobolevSolution,
    ⟨_, fun t ht ↦ by
      simp_rw [← real_inner_self_eq_norm_sq, ← field_inner, real_inner_self_eq_norm_sq, maximalFieldExtension_eq ht, maximalField, Evolution.velocity_norm_conserved, lifespan.evolution_initial]
      apply lt_add_one⟩,
    fun T hT ↦ by
      constructor
      rintro ⟨v, p, hdiv, hinit, hvel, hpress, w, hw, hd, he⟩
      let V (t : Icc 0 T) := mk _ (hvel.spatial_smooth t t.2) (hvel.jets_integrable · t t.2)
      have hs s :=
        smooth_mem_solenoidal (V s).smooth (memLp _) (hdiv · s s.property)
      refine lt_of_lt_of_le (lt_add_of_pos_right _ $ regularizedTime_pos _) $ extendEv hT (ofProjected V (hvel.jets_continuous · |>.domRestrict.congr
          fun t ↦ dite_eq_left $ integrable (V t) _) hs ?_) $ field_ext $ funext hinit
      intro t hi
      rw [← interior_Icc] at hi
      have hc := interior_subset hi
      have hgrad x : field (addField (mk _ (hw.spatial_smooth t hc) (hw.jets_integrable · t hc)) $ advectionField (V ⟨t, hc⟩) $ V ⟨t, hc⟩) x = gradient (-p · t) x := by
        simpa [gradient] using he x t hi
      rw [projectedRhs_toLp, neg_eq_of_add_eq_zero_left $ by simpa [toLp_addField, ← solenoidalProjection_eq_zero_iff] using gradient_mem (potential_smooth (hpress t hi).neg hgrad) hgrad, ← toL2_field]
      apply (solenoidalProjection.hasFDerivAt.comp_hasDerivAt t $ hd t hi).congr_of_eventuallyEq
      filter_upwards [mem_interior_iff_mem_nhds.1 hi] with r hr
      rw [projIcc_of_mem _ hr]
      exact (projection_eq_self $ hs _).symm.trans $ congrArg solenoidalProjection toL2_field.symm
      intro hLT
      exact ⟨_, maximal_sobolevSolution $ Icc_subset_Ico_right hLT⟩,
    fun T hT ↦ have h := hc T hT.2
      ⟨h, lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ico fun t ht ↦ by
        grw [vorticityNorm_le_c1]
        gcongr
        exact le_iSup₂_of_le t (Ico_subset_Icc_self ht) le_rfl) $ lintegral_const_lt_top $ mul_ne_top enorm_ne_top h.ne⟩,
    by
      by_contra! h
      rcases exists_between h.lt_top with ⟨b, hb, hbt⟩
      rcases mem_nhdsLT_iff_exists_Ioo_subset.1 $ eventually_lt_of_limsup_lt hb with ⟨a, ha, htail⟩
      exact hI.not_lt $ lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ico fun t ht ↦ by
        grw [vorticityNorm_le_c1]
        gcongr
        rcases Ico_subset_Icc_union_Ioo ht with ht | ht
        exact le_sup_of_le_left $ le_iSup₂_of_le t ht le_rfl
        grind) $ lintegral_const_lt_top $ mul_ne_top enorm_ne_top $ ne_of_lt $ max_lt (hc a ha) hbt,
    hI, initialDatum_no_global_solution⟩

#print axioms euler_breakdown_R3

#print axioms exists_compact_smooth_euler_singularity
