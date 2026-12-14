import NavierStokes.FuturePressureBounds
import PDE.Evolution.HeatProfileExtension

/-!
# Renormalized heat moments

Heat edits of outgoing tails, release moments and terminal compensations, extended heat debts,
outgoing and dilated profiles, heated outgoing profiles with compensation witnesses, and the
renormalized heat moments in similarity coordinates.
-/

noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Filter Function MeasureTheory Set CorrectedPulseAmplitude Metric OutgoingSchedule OutgoingTail RadialHeatProfile Real UniformAngularReset SchedulePressure SimilarityCoordinates SmoothParameterIntegral SpacetimeGluing

-- === NavierStokes.HeatProfileExtension ===
namespace HeatProfileExtension
variable {z}
def physicalProfile a X η := scaledProfile a X $ 1 - η ^ 2
end HeatProfileExtension

-- === NavierStokes.HeatTailEdit ===
namespace HeatTailEdit
open HeatProfileExtension
variable {K X} (E : Rfn)
section
variable (h ν K X : ℝ)
def exponent := 1 / 2 + h
def switch := sigma $ log (X / K) / (3 / 10)
def multiplier := 1 + switch K X * (scaledProfile (1 + h) X ν - 1)
def edit := E X * multiplier h ν K X
def change := edit E h ν K X - E X
def squareChange := edit E h ν K X ^ 2 - E X ^ 2
end
def enlargedBand : Set ℝ := Icc (-3 / 2) $ 3 / 2
theorem switch_bounds K X : 0 ≤ switch K X ∧ switch K X ≤ 1 := ⟨sigma_nonneg _, sigma_le_one _⟩
theorem switch_one (h : 3 / 10 ≤ log (X / K)) : switch K X = 1 := sigma_one $ by linarith
theorem switch_before (hK : 0 < K) (hX : 0 < X) (hXK : X ≤ K) : switch K X = 0 :=
  sigma_zero $ by linarith [log_nonpos (by positivity) $ (div_le_one hK).mpr hXK]
variable (d)
def switchStart := tailStart d + 1 / 5
def outgoingAmplitude := powerConstant d * exp (-exponent d.h * switchStart d)
abbrev powerTail K X := outgoingAmplitude d * (X / K) ^ (-exponent d.h) * tailShape d (log (X / K) + 1 / 5)
def outgoingProfile K eta X := finalAngular d (switchStart d + log (X / K), eta)
theorem outgoingAmplitude_pos : 0 < outgoingAmplitude d := by
  unfold outgoingAmplitude powerConstant carrier radialAmplitude
  have := d.P_pos
  have := d.one_sub_rho_pos
  positivity
theorem outgoingProfile_eq_powerTail_of_log (h : 1 ≤ X / K) :
    outgoingProfile d K eta X = powerTail d K X := by
  unfold outgoingProfile powerTail outgoingAmplitude exponent switchStart
  rw [finalAngular_tail d eta $ by linarith [log_nonneg h], mul_add, exp_add, rpow_def_of_pos $ lt_of_lt_of_le one_pos h]
  ring_nf
end HeatTailEdit
open HeatTailEdit

-- === NavierStokes.ParametricHeatTail ===
namespace ParametricHeatTail
open HeatProfileExtension
variable {a b : ℕ → Rfn}
variable (d : TailData) (K eta X : ℝ)
def tailDecay (square : Bool) := -exponent d.h * (square.toNat + 1 : ℕ)
def diffusion := 1 - eta ^ 2
def physicalAngular :=
  ∫ X in Ioi K, sqrt (2 * X) * change (outgoingProfile d K eta) d.h (diffusion eta) K X
theorem diffusion_hasDerivAt : HasDerivAt diffusion (-2 * eta) eta :=
  ((hasDerivAt_pow 2 eta).const_sub 1).congr_deriv $ by norm_num
abbrev sqSel := ![true, true, false]
abbrev qSel := ![(-1 : ℝ), 0, 1 / 2]
theorem tail_decay j : tailDecay d (sqSel j) + qSel j < 0 := by
  fin_cases j
  all_goals
    unfold tailDecay exponent
    norm_num
    linarith [d.h_pos]
def physicalEdit :=
  edit (outgoingProfile d K eta) d.h (diffusion eta) K X
theorem physicalEdit_heat_carrier {K q s τ eta} (hK : 0 < K) (hq : 0 < q) (hs : 0 < s) (hnu : diffusion eta = τ / q) (ht0 : 0 ≤ τ)
    (hfull : 1 / 2 ≤ log (s / q / K) + 1 / 5) :
    q ^ (-exponent d.h) * physicalEdit d K eta (s / q) =
      outgoingAmplitude d * K ^ exponent d.h *
        spatialProfile (1 + d.h) τ s *
          tailShape d (log (s / q / K) + 1 / 5) := by
  have hX := div_pos hs hq
  unfold physicalEdit edit multiplier
  rw [switch_one $ by linarith, scaledProfile_eq_profile hX $ hnu ▸ div_nonneg ht0 hq.le, outgoingProfile_eq_powerTail_of_log d $ (log_nonneg_iff $ div_pos hX hK).1 $ by linarith, powerTail, hnu]
  unfold spatialProfile spatialExponent exponent
  simp only [div_rpow hs.le hq.le, div_rpow hX.le hK.le, rpow_neg hK.le]
  field_simp
  ring_nf
end ParametricHeatTail

-- === NavierStokes.ReleaseMoments ===
section
variable {g w : Rfn} (heq : ∀ y, |exp y| • g (exp y) = w y)
include heq
theorem exp_subst (hs : MeasurableSet s) :
    ∫ X in exp '' s, g X = ∫ y in s, w y ∧ (IntegrableOn w s → IntegrableOn g (exp '' s)) :=
  have h y _ := (hasDerivAt_exp y).hasDerivWithinAt
  funext heq ▸ ⟨integral_image_eq_integral_abs_deriv_smul hs h exp_injective.injOn _,
    integrableOn_image_iff_integrableOn_abs_deriv_smul hs h exp_injective.injOn _ |>.2⟩
theorem exp_subst_Ioi :
    ∫ X in Ioi 0, g X = ∫ y, w y ∧ (Integrable w → IntegrableOn g (Ioi 0)) := by
  simpa using exp_subst heq .univ
end
theorem exponential_prefix_integral (hf : Continuous f)
    a b (he : ∀ y ≤ 0, f y = a * exp (b * y))
    (hy : 0 ≤ y) (hb : 0 < b := by norm_num) :
    IntegrableOn f (Iic y) ∧ ∫ t in Iic y, f t = a / b + ∫ t in 0..y, f t := by
  have h0 := (integrableOn_congr_fun he measurableSet_Iic).2 $ (integrableOn_exp_mul_Iic hb 0).const_mul a
  have hi := Iic_union_Ioc_eq_Iic hy ▸ h0.union hf.integrableOn_Ioc
  have h := intervalIntegral.integral_Iic_sub_Iic h0 hi
  rw [setIntegral_congr_fun measurableSet_Iic he, integral_const_mul, integral_exp_mul_Iic hb] at h
  grind [exp_zero]
local instance instRHMRW {d K} : CoeFun (ResetWitness d K) fun _ ↦ ℝ → AngularMomentReset.Coeff := ⟨ResetWitness.coefficients⟩
namespace ReleaseMoments
open TailEnergyBounds TailData intervalIntegral AngularMomentReset
variable {K} (d : TailData)
def correctedWeight c eta y :=
  exp (3 * y / 2) * correctedAngular d c (y, eta)
def history c eta y :=
  5 / 8 * d.P * shape eta + primitive (correctedWeight d c eta) y
def releaseWeight y :=
  exp (3 * y / 2) * finalAngular d (y, 0)
theorem releaseWeight_contDiff : Sm $ releaseWeight d := by
  unfold releaseWeight Sm
  fun_prop
variable {c}
theorem correctedWeight_contDiff (w : ResetWitness d K) : Continuous $ correctedWeight d w eta := by
  have := correctedAngular_contDiff d w.smooth
  unfold correctedWeight
  fun_prop
section
variable (eta) {y}
theorem corrected_eq_release (hy : releaseStart d ≤ y) : correctedAngular d c (y, eta) = finalAngular d (y, 0) :=
  (correctedAngular_unchanged d c eta fun h ↦ not_le_of_gt h.2 hy).trans $ finalAngular_eta_independent d eta $ le_trans (releaseStart_gt_flattenEnd d).le hy
theorem correctedWeight_ideal y
    (hy : y ≤ 0) : correctedWeight d c eta y =
      d.P * shape eta * exp (8 / 5 * y) := by
  unfold correctedWeight
  rw [correctedAngular_unchanged d c eta $ by grind [flattenEnd_pos d, last_four_after_flatten], finalAngular_before d eta
    $ le_trans hy (endpoint_pos d).le,
    angular_ideal d.dropLength_pos hy, mul_left_comm, ← exp_add]
  ring_nf
end
def momentCandidate (q : Rfn) y :=
  (1 + q y) * releaseWeight d y / (1 - h d)
theorem profileSlope_before_tail (hy : y ≤ tailStart d) :
    profileSlope d y = releaseSlope d (y - releaseStart d) := by
  unfold profileSlope tailShapeDeriv
  simp [sigma_derivative_zero_left (by linarith : (y - tailStart d - 1) / 2 < 0)]
def normalizedLag d c eta y :=
  (1 - h d) * history d c eta y / releaseWeight d y - 1
namespace ResetWitness
variable {d} (w : ResetWitness d K) (eta) {y}
theorem history_eq_integral (hy : 0 ≤ y) :
    history d w eta y = ∫ t in Iic y, correctedWeight d w eta t := by
  rw [(exponential_prefix_integral (correctedWeight_contDiff d w) _ _ (correctedWeight_ideal _ eta) hy).2, history, primitive]
  ring
theorem history_at_release :
    history d w eta d.releaseStart = releaseWeight d d.releaseStart / (1 - d.lam) := by
  have hf : flattenEnd d ≤ correctionCenter d := by grind [correctionCenter, last_four_after_flatten]
  have hrf := le_of_lt $ releaseStart_gt_flattenEnd d
  let φ y := exp (3 * y / 2) * finalAngular d (y, eta)
  have hi := (by fun_prop : Continuous φ).intervalIntegrable (μ := volume)
  have hchange :
      (∫ y in 0..releaseStart d, correctedWeight d w eta y) -
      ∫ y in 0..releaseStart d, φ y =
        baseWeight d d.flattenEnd / (2 * (1 - d.lam)) - flatHistory d eta d.flattenEnd := by
    trans baseWeight d (correctionCenter d) / 2 * normalizedDebt d eta
    rw [← integral_sub ((correctedWeight_contDiff d w).intervalIntegrable _ _) $ hi _ _]
    unfold φ correctedWeight
    simp_rw [← mul_sub]
    rw [integral_eq_integral_of_support_subset fun y hy ↦ by_contra fun hn ↦ hy $ by rw [correctedAngular_unchanged d _ eta fun hw ↦ hn ⟨lt_trans (flattenEnd_pos d) $ lt_trans (last_four_after_flatten d) hw.1, le_of_lt hw.2⟩, sub_self, mul_zero]]
    simp_rw [(corrected_map_reference d w eta · fun x ↦ x), modifiedE, mul_one_add, add_sub_cancel_left, ← mul_assoc, weighted_baseE, mul_assoc]
    rw [MeasureTheory.integral_const_mul, weighted_translate_integral, w.angular eta, ← mul_assoc, ← weighted_baseE, reference_matches d hf]
    unfold baseWeight
    ring
    unfold normalizedDebt flatRatio
    rw [← show baseWeight d _ * decayFactor d = baseWeight d d.flattenEnd by
      unfold baseWeight decayFactor
      rw [radialAmplitude_hold d.dropLength_pos (le_trans (coreEndpoint_ge_hold d) (flattenEnd_gt_core d).le) hf, mul_right_comm, mul_left_comm, ← exp_add, ← exp_add]
      dsimp [releaseStart, correctionCenter]
      ring_nf]
    field_simp [ne_of_gt $ baseWeight_pos d _, decayFactor]
  have hflat : ∫ y in 0..flattenEnd d, φ y = primitive (flatWeight d eta) d.flattenEnd :=
    integral_congr fun t ht ↦ by
      unfold φ
      rw [finalAngular_before_release d eta $ le_trans (uIcc_of_le (flattenEnd_pos d).le ▸ ht).2 hrf]
      rfl
  have hinc := integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
      choose h1 h2 using uIcc_of_le hrf ▸ ht
      convert! (baseWeight_hasDerivAt d t).div_const $ 2 * (1 - d.lam) using 1
      unfold φ
      rw [finalAngular_uniform_wait d eta h1 h2, slope_hold d.dropLength_pos $ le_trans (coreEndpoint_ge_hold d) $ le_trans (flattenEnd_gt_core d).le h1]
      unfold baseWeight
      grind [d.lam_lt]) $ hi _ _
  unfold history primitive releaseWeight
  grind [baseWeight, flatHistory, finalAngular_uniform_wait, integral_add_adjacent_intervals]
theorem history_hasDerivAt_release (hy : releaseStart d ≤ y) :
    HasDerivAt (history d w eta) (releaseWeight d y) y :=
  (primitive_hasDerivAt (correctedWeight_contDiff d w) y).const_add _ |>.congr_deriv $ congrArg _ $ corrected_eq_release d eta hy
theorem history_eq_candidate {eta} (ha : releaseStart d ≤ a) (hay : a ≤ y) (hq : ∀ t ∈ Icc a y,
      HasDerivAt q (-profileSlope d t - h d - (1 + profileSlope d t) * q t) t) (hinit : history d w eta a = momentCandidate d q a) :
    history d w eta y = momentCandidate d q y := by
  have := integral_eq_sub_of_hasDerivAt (f := history d _ eta - momentCandidate d q) (f' := 0) (fun t ht ↦ by
      have ht := uIcc_of_le hay ▸ ht
      convert! (history_hasDerivAt_release w eta $ le_trans ha ht.1).sub $ (((hq t ht).const_add 1).mul $ ((hasDerivAt_const_mul 3).div_const 2).exp.mul $ finalAngular_hasDerivAt_on_release d 0 $ le_trans ha ht.1).div_const $ 1 - _ using 1
      dsimp [releaseWeight]
      grind [one_sub_h_pos d]) intervalIntegrable_const
  simp_all
  linarith
theorem history_release
    (hy : releaseStart d ≤ y) (hy' : y ≤ releaseStart d + rampEnd d) :
    history d w eta y =
      momentCandidate d (releaseLag d $ · - releaseStart d) y := by
  apply history_eq_candidate w le_rfl hy
  intro t ht
  rw [profileSlope_before_tail d]
  exact (linearLag_hasDerivAt (releaseRate_contDiff d).continuous ((releaseSlope_contDiff d).neg.sub contDiff_const).continuous _ _).comp_sub_const t _
  grind [tailStart, decayHold_pos]
  unfold momentCandidate releaseLag linearLag primitive initialLag
  simp [history_at_release]
  grind [d.lam_lt, one_sub_h_pos d]
theorem history_hold
    (hy : releaseStart d + rampEnd d ≤ y) (hy' : y ≤ tailStart d) :
    history d w eta y =
      momentCandidate d (holdLag d $ · - (releaseStart d + rampEnd d)) y := by
  have := rampEnd_pos d
  apply history_eq_candidate w (by linarith) hy
  intro t ht
  convert! ((hasDerivAt_const_mul _).exp.const_mul _).comp_sub_const t _ using 1
  rw [profileSlope_before_tail d $ le_trans ht.2 hy', releaseSlope_late d]
  grind [holdLag]
  grind
  simp [history_release w eta (by linarith) le_rfl, momentCandidate, (holdLag_matches d).1]
theorem history_tail (hy : tailStart d ≤ y) :
    history d w eta y =
      momentCandidate d (tailLag d $ · - tailStart d) y := by
  apply history_eq_candidate w (tailStart_gt_release d).le hy
  intro t ht
  convert! (((hasDerivAt_const_mul _).exp.mul $ (primitive_hasDerivAt (g := weightedTailDerivative d) ((contDiff_const.mul contDiff_id).exp.mul $ tailShapeDeriv_contDiff d).continuous _).const_sub $ primitive (weightedTailDerivative d) 3).div (tailShape_hasDerivAt d _) (tailShape_pos d).ne').comp_sub_const t _ using 1
  unfold tailLag tailNumerator weightedTailDerivative
  simp only [(by grind [profileSlope, tailLogSlope, releaseSlope_late, tailStart, decayHold_pos] : profileSlope d t = tailLogSlope d (t - tailStart d)), tailLogSlope, neg_mul, exp_neg, Pi.mul_apply]
  field_simp [ne_of_gt $ tailShape_pos d]
  ring
  simp [history_hold w eta (by grind [tailStart, decayHold_pos]) le_rfl, momentCandidate, show tailStart d - (releaseStart d + rampEnd d) = decayHold d by grind [tailStart], (holdLag_matches d).2]
theorem normalizedLag_eq_of_history {q y} (heq : history d w eta y = momentCandidate d q y) :
    normalizedLag d w eta y = q y := by
  rw [normalizedLag, heq]
  unfold momentCandidate releaseWeight
  field_simp [ne_of_gt $ finalAngular_pos d _, ne_of_gt d.one_sub_h_pos]
  ring
end ResetWitness
abbrev powerWeight y :=
  powerConstant d * exp ((1 - h d) * y)
theorem releaseWeight_eq_power (hy : tailEnd d ≤ y) :
    releaseWeight d y = powerWeight d y := by
  unfold releaseWeight tailEnd at *
  rw [finalAngular_tail d 0 $ by linarith, tailShape_late d $ by linarith, mul_one, mul_left_comm, ← exp_add]
  grind
theorem exponential_radial_weight :
    exp y * sqrt (2 * exp y) = sqrt 2 * exp (3 * y / 2) := by
  rw [sqrt_mul zero_le_two, ← exp_half, mul_left_comm, ← exp_add]
  ring_nf
end ReleaseMoments

-- === NavierStokes.TerminalCompensation ===
namespace TerminalCompensation
open Finset LocalizedMomentRepair Matrix AngularMomentReset
variable {n}
open Patch
variable (P : Patch)
variable (j : Fin n)
section
variable (lam R a : ℝ)
def slope := -1 / 2 - lam
abbrev linearEquiv (hlam : 0 ≤ lam) := matrixEquiv P ![-1 + slope lam, slope lam, 1 / 2] (StrictMono.injective $ by
  simp [slope]
  linarith)
def quadraticCLM :=
  diagQuadraticCLM ![squareMoment P (-1) / 2, squareMoment P 0 / 2, (0 : R3)]
def baseProfile (x : ℝ) := x ^ slope lam
section
variable (c : Coeff)
def weightedChange w x :=
  2 * (x ^ (w + slope lam) * correction P c x) + x ^ w * correction P c x ^ 2
def physicalProfile X :=
  a * (baseProfile lam (X / R) + correction P c (X / R))
end
def cleanProfile X := a * baseProfile lam (X / R)
def physicalMoments (c : Coeff) : Coeff :=
  ![∫ X, (physicalProfile P lam R a c X ^ 2 - cleanProfile lam R a X ^ 2) / X,
    ∫ X, physicalProfile P lam R a c X ^ 2 - cleanProfile lam R a X ^ 2,
    ∫ X, sqrt (2 * X) * (physicalProfile P lam R a c X - cleanProfile lam R a X)]
abbrev diffRow a b X := ![(a ^ 2 - b ^ 2) / X, a ^ 2 - b ^ 2, sqrt (2 * X) * (a - b)]
def momentRow c X := diffRow (physicalProfile P lam R a c X) (cleanProfile lam R a X) X
end
theorem weightedChange_spec :
    Integrable (weightedChange P lam c w) ∧ ∫ x, weightedChange P lam c w x =
      2 * (∫ x, x ^ (w + slope lam) * correction P c x) + ∑ j, c j ^ 2 * squareMoment P w j := by
  unfold weightedChange
  simp [integral_add, integral_const_mul, correction_square_moment, weighted_correction_integrable, weighted_correction_sq_integrable, Integrable.const_mul]
theorem density_rescale (hR : 0 < R) :
    momentRow P lam R a c (R * x) = ![a ^ 2 / R * weightedChange P lam c (-1) x, a ^ 2 * weightedChange P lam c 0 x, sqrt (2 * R) * a * (x ^ (1 / 2 : ℝ) * correction P c x)] := by
  ext i
  fin_cases i
  all_goals
    unfold momentRow physicalProfile cleanProfile weightedChange
    simp [ne_of_gt hR]
    by_cases hc : correction P c x = 0
    simp [hc]
    simp [rpow_neg_one, sqrt_mul hR.le, sqrt_eq_rpow, baseProfile, rpow_add $ lt_of_lt_of_le P.left_pos (correction_support P c hc).1]
    ring
theorem physicalMoments_cancel (hR : 0 < R) hlam :
    physicalMoments P lam R a c = ![2 * a ^ 2, 2 * R * a ^ 2, R * sqrt (2 * R) * a] * quadraticMap (linearEquiv P lam hlam) (quadraticCLM P) c := by
  ext i
  rw [show physicalMoments P lam R a c i = ∫ X, momentRow P lam R a c X i by
    fin_cases i
    all_goals rfl, show ∀ F : Rfn, ∫ X, F X = R * ∫ x, F (R * x) by simp [Measure.integral_comp_mul_left, abs_of_pos hR, ne_of_gt hR]]
  fin_cases i
  all_goals
    unfold quadraticMap quadraticCLM diagQuadraticCLM
    simp [density_rescale _ hR, integral_const_mul, matrixEquiv_apply, weightedChange_spec, mul_sum, mul_add]
    grind
end TerminalCompensation
open TerminalCompensation ParametricHeatTail ReleaseMoments

-- === NavierStokes.ParametricTerminalCompensation ===

-- === NavierStokes.ExtendedHeatDebts ===
namespace ExtendedHeatDebts
open ENat HeatProfileExtension
section
variable {α} [MeasurableSpace α] {μ} {J : ℕ → ℝ → α → ℝ}
def ChainDominated (J : ℕ → ℝ → α → ℝ) μ :=
  ∀ n L, 0 < L → ∃ b : α → ℝ, Integrable b μ ∧
    ∀ᵐ t ∂μ, ∀ ν : ℝ, abs ν ≤ L → ‖J n ν t‖ ≤ b t
variable
  (hJ : ∀ᵐ t ∂μ, ∀ n ν, HasDerivAt (J n · t) (J (n + 1) ν t) ν)
  (hm : ∀ n ν, AEStronglyMeasurable (J n ν) μ)
  (hb : ChainDominated J μ)
include hm hb
theorem chain_integrable n ν : Integrable (J n ν) μ :=
  let ⟨b, hi, hbound⟩ := hb n (abs ν + 1) $ by positivity
  hi.mono' (hm n ν) $ hbound.mono fun t ht ↦ ht ν $ by linarith
include hJ
theorem integral_chain_hasDerivAt n ν :
    HasDerivAt (fun u ↦ ∫ t, J n u t ∂μ) (∫ t, J (n + 1) ν t ∂μ) ν := by
  choose b hi hbound using hb _ (abs ν + 1) $ by positivity
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds ν one_pos)
    (.of_forall $ hm n) (chain_integrable hm hb n ν) (hm _ ν)
    (hbound.mono fun t ht u hu ↦ ht u $ by grind [mem_ball, dist_eq]) hi
    $ hJ.mono fun t ht u _ ↦ ht n u).2
theorem contDiff_integral_chain : Sm fun u ↦ ∫ t, J 0 u t ∂μ := by
  have h n : iteratedDeriv n (∫ t, J 0 · t ∂μ) = fun ν ↦ ∫ t, J n ν t ∂μ := by
    induction n
    rfl
    rename_i ih
    ext ν
    rw [iteratedDeriv_succ, ih]
    exact (integral_chain_hasDerivAt hJ hm hb _ ν).deriv
  exact contDiff_of_differentiable_iteratedDeriv fun n _ ↦ h n ▸ fun ν ↦ (integral_chain_hasDerivAt hJ hm hb n ν).differentiableAt
end
section
variable (square : Bool) (h K n ν X)
def correction :=
  switch K X * (scaledProfile (1 + h) X ν - 1)
def correctionJet :=
  iteratedDeriv n (correction h K · X) ν
theorem correctionJet_zero : correctionJet h K 0 ν X = correction h K ν X := rfl
def squareCorrectionJet :=
  2 * correctionJet h K n ν X +
    jetProduct (correctionJet h K · ν X) (correctionJet h K · ν X) n
theorem squareCorrectionJet_zero :
    squareCorrectionJet h K 0 ν X = multiplier h ν K X ^ 2 - 1 := by
  unfold squareCorrectionJet jetProduct multiplier
  simp [correctionJet_zero, correction]
  ring
def correctionBound h L n :=
  if n = 0 then 2 * derivativeBound (1 + h) 1 * L
  else 2 ^ n * derivativeBound (1 + h) n
def editJet :=
  if square then squareCorrectionJet h K n ν X else correctionJet h K n ν X
def editBound h L n :=
  if square then 2 * correctionBound h L n + jetProduct (correctionBound h L) (correctionBound h L) n
  else correctionBound h L n
end
theorem correction_contDiff {h} (hh : 0 < h) K X :
    Sm (correction h K · X) := by
  have := extension_contDiff $ lt_add_of_pos_right 1 hh
  unfold Sm correction scaledProfile at *
  fun_prop
theorem correctionJet_succ (hh : 0 < h) (hn : n ≠ 0) :
    correctionJet h K n ν X = switch K X * (2 / X) ^ n *
      iteratedDeriv n (extension $ 1 + h) (2 * ν / X) := by
  unfold correctionJet correction scaledProfile
  simp [← div_mul_eq_mul_div, sub_eq_neg_add, iteratedDeriv_const_add hn.bot_lt, iteratedDeriv_comp_const_mul $ (extension_contDiff $ lt_add_of_pos_right 1 hh).of_le $ nat_le_infty n]
  ring
theorem editJet_hasDerivAt {h} (hh : 0 < h) K X square n ν :
    HasDerivAt (editJet square h K n · X) (editJet square h K (n + 1) ν X) ν := by
  have hc i : HasDerivAt (correctionJet h K i · X) (correctionJet h K (i + 1) ν X) ν := by
    simpa [correctionJet, iteratedDeriv_succ] using ((correction_contDiff hh K X).differentiable_iteratedDeriv i (natCast_lt_of_coe_top_le_withTop le_rfl i) ν).hasDerivAt
  cases square
  aesop
  exact ((hc n).const_mul 2).add $ jetProduct_hasDerivAt hc hc n
theorem editJet_continuousOn_X {h K} (hh : 0 < h) (hK : 0 < K)
    square n ν : ContinuousOn (editJet square h K n ν ·) $ Ioi 0 := by
  have hc n : ContinuousOn (correctionJet h K n ν ·) $ Ioi 0 := by
    have := (extension_contDiff $ lt_add_of_pos_right 1 hh).continuous_iteratedDeriv n $ nat_le_infty n
    have := sigma_contDiff.continuous
    rcases n with _ | n <;> [simp [correctionJet, correction, switch, scaledProfile] at *; simp_rw [correctionJet_succ hh n.add_one_ne_zero, switch]]
    all_goals fun_prop (disch := grind)
  cases square
  aesop
  exact (continuousOn_const.mul $ hc n).add $ jetProduct_continuousOn hc hc n
theorem editJet_bound {h K L ν X} (hh : 0 < h) (hX : 1 ≤ X)
    (hnu : abs ν ≤ L) square n :
    |editJet square h K n ν X| ≤ editBound square h L n / X := by
  have hXp := lt_of_lt_of_le zero_lt_one hX
  have ha := lt_add_of_pos_right 1 hh
  have correctionJet_bound n : |correctionJet h K n ν X| ≤ correctionBound h L n / X := by
    choose hs0 hs1 using switch_bounds K X
    rcases eq_or_ne n 0 with rfl | hn
    unfold correctionJet correction scaledProfile
    simp [abs_of_nonneg hs0]
    have := le_trans (norm_nonneg _) $ extension_derivative_bound ha 1 0
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ (extension_contDiff ha).diff y) (fun y _ ↦ by simpa using extension_derivative_bound ha 1 y) (mem_univ 0) $ mem_univ $ 2 * ν / X
    simp [extension_zero ha, abs_of_pos hXp] at this
    grw [hs1, this, hnu]
    simp [correctionBound]
    ring_nf
    rfl
    have := le_of_eq_of_le (div_pow 2 X n) $ div_le_div_of_nonneg_left (by positivity) hXp $ le_self_pow₀ hX hn
    simp [correctionJet_succ hh hn, abs_of_nonneg hs0, abs_div, abs_of_pos hXp, correctionBound, hn]
    grw [hs1, this, ← norm_eq_abs, extension_derivative_bound ha n]
    ring_nf
    rfl
  cases square
  aesop
  unfold editJet editBound squareCorrectionJet
  simp
  grw [abs_add_le, abs_mul, abs_two, correctionJet_bound n, jetProduct_bound hX correctionJet_bound correctionJet_bound n]
  ring_nf
  rfl
section
variable (d) (K square) (q : ℝ) (n)
abbrev weightedJet ν X := X ^ q / (K ^ q * K) * powerTail d K X ^ (square.toNat + 1) * editJet square d.h K n ν X
def etaDebt η := ∫ X in Ioi K, weightedJet d K square q 0 (diffusion η) X
end
theorem weightedJet_chain (hq : tailDecay d square + q < 0) : ∀ᶠ B in atTop, ∀ K ≥ 1,
    let e := etaDebt d K square q
    (∀ ν, IntegrableOn (weightedJet d K square q 0 ν) $ Ioi K) ∧ Sm e ∧ ∀ η ∈ enlargedBand,
      |e η| ≤ B / K ∧ |deriv e η| ≤ B / K := by
  let M L n := outgoingAmplitude d ^ (square.toNat + 1) * editBound square d.h L n
  let N n := M 3 n / -(tailDecay d square + q)
  filter_upwards [eventually_ge_atTop $ N 0, eventually_ge_atTop $ N 1 * 3] with B hB hB' K hK e
  have hKp := lt_of_lt_of_le zero_lt_one hK
  have := outgoingAmplitude_pos d
  have := (tailShape_contDiff d).continuous
  have hi := integrableOn_Ioi_rpow_of_lt (a := tailDecay d square + q - 1) (by linarith) hKp
  have hb n L X (hX : K < X) ν (hnu : abs ν ≤ L) : ‖weightedJet d K square q n ν X‖ ≤
      M L n / (K ^ tailDecay d square * (K ^ q * K)) * X ^ (tailDecay d square + q - 1) := by
    have hXp := lt_trans hKp hX
    simp (disch := positivity) [abs_of_pos, M]
    grw [le_of_eq_of_le (abs_of_pos $ tailShape_pos d) (tailShape_bounds d _).2, editJet_bound d.h_pos (le_trans hK hX.le) hnu square n]
    rw [mul_one, mul_pow, ← rpow_mul_natCast $ by positivity, div_rpow hXp.le hKp.le, tailDecay, rpow_sub hXp, rpow_one, rpow_add hXp]
    ring_nf
    rfl
  have h1 := ae_of_all (volume.restrict $ Ioi K) fun X n ν ↦ (editJet_hasDerivAt d.h_pos K X square n ν).const_mul $ X ^ q / (K ^ q * K) * powerTail d K X ^ (square.toNat + 1)
  have h2 n ν : AEStronglyMeasurable (weightedJet d K square q n ν) $ volume.restrict $ Ioi K :=
    .mul (Measurable.aestronglyMeasurable $ by fun_prop) $ ((editJet_continuousOn_X d.h_pos hKp square n ν).mono $ Ioi_subset_Ioi hKp.le).aestronglyMeasurable measurableSet_Ioi
  have h3 : ChainDominated _ _ := fun n L _ ↦ ⟨_, hi.const_mul _, ae_restrict_of_forall_mem measurableSet_Ioi $ hb n L⟩
  use chain_integrable h2 h3 0, (contDiff_integral_chain h1 h2 h3).comp $ by
    unfold diffusion
    fun_prop
  intro η ⟨_, _⟩
  have hb n : _ ≤ N n / K :=
    le_of_le_of_eq (norm_integral_le_of_norm_le (hi.const_mul _) $ ae_restrict_of_forall_mem measurableSet_Ioi (hb n 3 · · (diffusion η) (by
      simp [diffusion, abs_le]
      constructor
      all_goals nlinarith))) $ by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hKp, sub_add_cancel, rpow_add hKp]
      unfold N M
      field_simp
  rw [show deriv e η = _ from ((integral_chain_hasDerivAt h1 h2 h3 0 _).comp η $ diffusion_hasDerivAt η).deriv]
  use le_trans (hb 0) $ by gcongr, le_trans (norm_mul_le_of_le (r₂ := 3) (hb 1) $ abs_le.2 ⟨by linarith, by linarith⟩) $ by
    rw [div_mul_eq_mul_div]
    gcongr
variable (d : TailData)
abbrev heatRow K η i X := diffRow (edit (outgoingProfile d K η) d.h (diffusion η) K X) (outgoingProfile d K η X) X i
theorem physical_rows (hK : 0 < K) η i X (hX : K < X) : heatRow d K η i X =
    weightedJet d K (sqSel i) (qSel i) 0 (diffusion η) X * ![1, K, K * sqrt (2 * K)] i := by
  fin_cases i
  all_goals
    simp [weightedJet, editJet, squareCorrectionJet_zero, correctionJet_zero, rpow_neg_one, sqrt_mul zero_le_two, sqrt_eq_rpow, edit, multiplier, correction, outgoingProfile_eq_powerTail_of_log d $ (one_le_div hK).mpr hX.le]
    field_simp
  ring
def physicalDebt (K η : ℝ) : Coeff :=
  ![∫ X in Ioi K, squareChange (outgoingProfile d K η) d.h (diffusion η) K X / X, ∫ X in Ioi K, squareChange (outgoingProfile d K η) d.h (diffusion η) K X, physicalAngular d K η]
end ExtendedHeatDebts
open ExtendedHeatDebts FuturePressureBounds

-- === NavierStokes.OutgoingProfile ===
structure OutgoingProfile.Profile where
  data : TailData
  coefficientBound : ℝ
  reset : ResetWitness data coefficientBound
open OutgoingProfile
instance : Coe Profile TailData := ⟨Profile.data⟩
namespace OutgoingProfile
variable {X : ℝ}
namespace Profile
variable (F : Profile)
protected abbrev h := F.data.h
protected abbrev h_pos := F.data.h_pos
protected abbrev h_lt_half := F.data.h_lt_half
protected abbrev h_nonneg := F.data.h_pos.le
protected abbrev core := F.data.core
protected abbrev lam := F.data.lam
protected abbrev endpoint := F.data.endpoint
protected abbrev holdStart := F.data.holdStart
protected abbrev pulseStart := F.data.pulseStart
protected abbrev lam_pos := F.data.lam_pos
protected abbrev dropLength := F.data.dropLength
protected abbrev pulseLength_pos := F.data.pulseLength_pos
protected abbrev P := F.data.P
protected abbrev P_pos := F.data.P_pos
def amp :=
  amplitude F F.reset
def logE :=
  correctedAngular F F.reset
def logU := axial F.core F.amp
variable (p : R2)
def E := logE F (log p.1, p.2)
def U := logU F (log p.1, p.2)
def H := sqrt (2 * p.1) * E F p
section
variable (X : ℝ)
def powerE :=
  powerConstant F * X ^ (-(1 / 2 + F.h))
def powerH := sqrt (2 * X) * powerE F X
end
section
variable (eta y)
def massWeight := exp y * logU F (y, eta)
def energyDensity X :=
  U F (X, eta) ^ 2 - E F (X, eta) ^ 2 / 2
def totalS := ∫ X in Ioi 0, energyDensity F eta X
def pressureWeight := logE F (y, eta) ^ 2
def axisDatum :=
  -(1 / 2) * ∫ y, pressureWeight F eta y
theorem amp_contDiff : Sm F.amp :=
  amplitude_contDiff _ F.reset.smooth
@[fun_prop] theorem logE_contDiff : ContDiff ℝ ∞ F.logE :=
  correctedAngular_contDiff _ F.reset.smooth
@[fun_prop] theorem logU_contDiff : ContDiff ℝ ∞ F.logU :=
  axial_contDiff _ F.amp_contDiff
theorem E_pos : 0 < E F p :=
  F.reset.positive _
section
variable {y}
theorem logE_before (hy : y ≤ F.endpoint) :
    logE F (y, eta) = angular F.P F.dropLength F.lam (y, eta) := by
  rw [logE, correctedAngular_unchanged _ _ eta $ by grind [last_four_after_flatten, flattenEnd_gt_core],
    finalAngular_before _ eta hy]
theorem logU_after (hy : F.endpoint ≤ y) :
    logU F (y, eta) = 0 := axial_after_pulse hy
end
variable (hX : 0 < X) (hX' : X ≤ 1)
include hX hX'
theorem E_ideal :
    E F (X, eta) = F.P * shape eta * X ^ (1 / 10 : ℝ) := by
  have := log_nonpos hX.le hX'
  rw [E, logE_before F eta $ le_trans this (endpoint_pos _).le, angular_ideal F.data.dropLength_pos this, rpow_def_of_pos hX]
  field_simp
theorem U_ideal :
    U F (X, eta) = 4 * eta := axial_ideal $ log_nonpos hX.le hX'
end
theorem axisDatum_eq : axisDatum F = axisPressure F :=
  funext fun eta ↦ congrArg _ $ sub_eq_zero.1 $ (integral_sub (corrected_square_integrable _ eta) $ angular_square_integrable _ eta).symm.trans $ F.reset.pressure_neutral eta
theorem axisDatum_contDiff : Sm F.axisDatum :=
  axisDatum_eq F ▸ axisPressure_contDiff _
variable (eta)
theorem massWeight_integral_Iic (hy : 0 ≤ y) :
    IntegrableOn (massWeight F eta) (Iic y) ∧
      ∫ t in Iic y, massWeight F eta t = massMoment F.core F.amp eta y := by
  simpa [massMoment, massWeight, logU] using exponential_prefix_integral (f := massWeight F eta) (by
    unfold massWeight
    fun_prop) _ 1 (fun t ht ↦ by
      unfold massWeight logU
      simp [axial_ideal ht]
      ring) hy
theorem angular_integrable :
    IntegrableOn (fun X ↦ H F (X, eta) * U F (X, eta)) $ Ioi 0 :=
  (exp_subst_Ioi $ by
    unfold H E U
    simp [← exponential_radial_weight, mul_assoc]).2 $ (exponential_prefix_integral (f := fun y ↦ sqrt 2 * exp (3 * y / 2) * logE F (y, eta) * logU F (y, eta)) (by
    fun_prop) (4 * sqrt 2 * F.P * eta * shape eta) (8 / 5) (fun t ht ↦ by
      unfold logU logE
      rw [axial_ideal ht, mul_assoc $ sqrt 2, ← correctedWeight, correctedWeight_ideal _ eta t ht]
      ring) (endpoint_pos F).le).1.integrable_of_forall_notMem_eq_zero fun _ hy ↦ by simp [logU_after F eta $ le_of_not_ge hy]
theorem energy_integrable : IntegrableOn (energyDensity F eta) $ Ioi 0 :=
  (exp_subst_Ioi $ by
    unfold energyDensity E U logE logU energyIntegrand
    simp [PulseAmplitude.axial_eq_of_amplitude_eq]).2 $ energyIntegrand_integrable F F.reset (amp F eta) eta
theorem totalS_eq :
    totalS F eta = totalEnergy F F.reset (amp F eta) eta :=
  (exp_subst_Ioi $ by
    unfold energyDensity E U logE logU energyIntegrand
    simp [PulseAmplitude.axial_eq_of_amplitude_eq]).1
def canonicalKernel X := E F (X, eta) ^ 2 / X
theorem canonicalKernel_comp_exp y :
    |exp y| • canonicalKernel F eta (exp y) = pressureWeight F eta y := by
  unfold canonicalKernel E pressureWeight
  simp
  field_simp
theorem canonicalKernel_integrable :
    IntegrableOn (canonicalKernel F eta) $ Ioi 0 :=
  (exp_subst_Ioi $ canonicalKernel_comp_exp F eta).2 $ corrected_square_integrable _ eta
end Profile
abbrev Specification (F : Profile) :=
  ∀ eta, eta ^ 2 ≤ 1 → F.totalS eta = 0
end OutgoingProfile

-- === NavierStokes.OutgoingDilation ===
namespace OutgoingDilation
open Parameters PulseAmplitude
section
variable (f : Rfn) (R X : ℝ) (hR : 0 < R)
include hR
theorem integral_dilate_Ioc :
    ∫ x in Ioc 0 X, f (x / R) = R * ∫ x in Ioc 0 (X / R), f x := by
  simpa [div_eq_inv_mul, LinearOrderedField.smul_Ioc $ inv_pos.2 hR] using Measure.setIntegral_comp_smul_of_pos volume f (Ioc 0 X) $ inv_pos.2 hR
theorem integrable_dilate_Ioc
    (hf : IntegrableOn f $ Ioc 0 $ X / R) :
    IntegrableOn (f $ · / R) $ Ioc 0 X := by
  rw [← integrable_indicator_iff measurableSet_Ioc] at *
  exact (hf.comp_div hR.ne').congr $ .of_forall fun _ ↦ by simp [indicator, div_pos_iff_of_pos_right hR, div_le_div_iff_of_pos_right hR]
theorem integral_dilate_Ioi :
    ∫ x in Ioi X, f (x / R) = R * ∫ x in Ioi (X / R), f x := by
  simpa [div_eq_mul_inv] using
    integral_comp_mul_right_Ioi f X $ inv_pos.mpr hR
end
theorem dilate_integrable {g : Rfn} (hR : 0 < R) (hg : IntegrableOn g $ Ioi 0) : IntegrableOn (g $ · * R⁻¹) $ Ioi 0 :=
  (integrableOn_Ioi_comp_mul_right_iff g 0 $ inv_pos.mpr hR).mpr $ by grind
variable (F : Profile)
section
variable (XR X)
section
variable (p : R2)
def E := F.E (p.1 / XR, p.2)
def U := F.U (p.1 / XR, p.2)
def H := sqrt (2 * p.1) * E F XR p
end
def powerE := F.powerE $ X / XR
def powerH := sqrt (2 * X) * powerE F XR X
section
variable (eta X : ℝ)
def energyDensity := U F XR (X, eta) ^ 2 - E F XR (X, eta) ^ 2 / 2
def canonicalKernel := E F XR (X, eta) ^ 2 / X
def M := ∫ u in Ioc 0 X, U F XR (u, eta)
theorem canonicalKernel_scaling (hXR : 0 < XR) :
    canonicalKernel F XR eta X = XR⁻¹ * F.canonicalKernel eta (X / XR) := by
  unfold canonicalKernel E Profile.canonicalKernel
  field_simp
end
theorem H_scaling {F XR} (hXR : 0 < XR) :
    (∀ p, H F XR p = sqrt XR * F.H (p.1 / XR, p.2)) ∧ ∀ x, powerH F XR x = sqrt XR * F.powerH (x / XR) := by
  unfold H E Profile.H powerH powerE Profile.powerH
  constructor
  all_goals
    intro
    rw [← mul_assoc, ← sqrt_mul hXR.le]
    field_simp
end
section
variable (XR eta : ℝ) (hXR : 0 < XR)
include hXR
theorem energy_integrable :
    IntegrableOn (energyDensity F XR eta) $ Ioi 0 :=
  dilate_integrable hXR $ F.energy_integrable eta
open IntegrableOn ResetWitness
theorem renormalized :
    let f X := H F XR (X, eta) - powerH F XR X
    IntegrableOn f (Ioi 0) ∧ ∫ X in Ioi 0, f X = 0 := by
  let G X := F.H (X, eta) - F.powerH X
  have hc y : |exp y| • G (exp y) = sqrt 2 * (correctedWeight F F.reset eta y - powerWeight F y) := by
    unfold G Profile.H Profile.E Profile.logE Profile.powerH Profile.powerE correctedWeight powerWeight
    simp only [log_exp, ← exp_mul, abs_exp, smul_eq_mul]
    rw [show (1 - _) * y = 3 * y / 2 + y * -(1 / 2 + _) by ring, exp_add, ← mul_sub, ← mul_assoc _, exponential_radial_weight]
    ring
  simp_rw [H_scaling hXR, ← mul_sub]
  rw [integral_const_mul, integral_dilate_Ioi G XR 0 hXR, zero_div, (exp_subst_Ioi hc).1, integral_const_mul]
  rcases F with ⟨d, K, w⟩
  have ht : 0 ≤ tailEnd d := by grind [tailEnd, flattenEnd_pos d, releaseStart_gt_flattenEnd, tailStart_gt_release]
  have hh := (exponential_prefix_integral (correctedWeight_contDiff d w) _ _ (correctedWeight_ideal _ eta) ht).1
  have hq := (integrableOn_exp_mul_Iic d.one_sub_h_pos $ tailEnd d).const_mul $ powerConstant d
  have hz y (hy : y ∉ Iic (tailEnd d)) : correctedWeight d w eta y - powerWeight d y = 0 := by
    rw [correctedWeight, corrected_eq_release d eta $ by grind [tailEnd, tailStart_gt_release], ← releaseWeight, releaseWeight_eq_power _ $ le_of_not_ge hy, sub_self]
  use (dilate_integrable hXR $ (exp_subst_Ioi hc).2 $ integrable_of_forall_notMem_eq_zero ((hh.sub hq).const_mul _) fun y hy ↦ by simp_all).const_mul _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_sub hh hq,
    ← history_eq_integral w eta ht, history_tail w eta $ by simp [tailEnd], momentCandidate,
    releaseWeight_eq_power _ le_rfl, integral_const_mul, integral_exp_mul_Iic d.one_sub_h_pos]
  unfold tailEnd tailLag tailNumerator
  ring_nf
theorem canonicalKernel_integrable :
    IntegrableOn (canonicalKernel F XR eta) $ Ioi 0 :=
  funext (canonicalKernel_scaling F XR eta · hXR) ▸ (dilate_integrable hXR $ F.canonicalKernel_integrable eta).const_mul _
end
def clock XR X := log $ X / XR
section
variable (XR y)
def radius := XR * exp y
theorem radius_pos (hXR : 0 < XR) : 0 < radius XR y := mul_pos hXR $ exp_pos y
end
theorem clock_center (hXR : 0 < XR) (hX : 0 < X) :
    y + log (X / radius XR y) = clock XR X := by
  unfold clock radius
  rw [div_mul_eq_div_div, log_div (by positivity) $ by positivity, log_exp]
  ring
theorem radius_le_iff {XR X y} (hXR : 0 < XR) (hX : 0 < X) :
    radius XR y ≤ X ↔ y ≤ clock XR X := by
  rw [clock, le_log_iff_exp_le $ div_pos hX hXR, le_div_iff₀ hXR]
  grind [radius]
variable (XR)
def pulseEndRadius := radius XR F.endpoint
def switchRadius := radius XR $ switchStart F
def carrierAmplitude := outgoingAmplitude F
theorem switchRadius_eq :
    switchRadius F XR = XR * exp (tailStart F + 1 / 5) := rfl
theorem switchRadius_pos {XR} (hXR : 0 < XR) : 0 < switchRadius F XR :=
  radius_pos XR _ hXR
section
variable (XR eta X : ℝ) (hXR : 0 < XR)
include hXR
theorem after_pulse (hX : 0 < X)
    (hfar : pulseEndRadius F XR ≤ X) :
    U F XR (X, eta) = 0 ∧ M F XR eta X = 0 := by
  have hy := (radius_le_iff hXR hX).mp hfar
  have hM := (exp_subst (g := fun X ↦ F.U (X, eta)) (by simp [Profile.U, Profile.massWeight]) measurableSet_Iic).1.trans $ (F.massWeight_integral_Iic eta $ le_trans (endpoint_pos _).le hy).2.trans $ massMoment_after_pulse _ _ _ hy
  rw [image_exp_Iic, clock, exp_log $ div_pos hX hXR] at *
  use F.logU_after eta hy
  simpa [M, U, hM] using integral_dilate_Ioc (fun u ↦ F.U (u, eta)) XR X hXR
theorem E_eq_clean_switch_profile
    (hX : switchRadius F XR ≤ X) :
    E F XR (X, eta) = outgoingProfile F (switchRadius F XR) eta X := by
  have hp := lt_of_lt_of_le (switchRadius_pos F hXR) hX
  unfold E Profile.E Profile.logE outgoingProfile switchRadius
  rw [correctedAngular_unchanged _ _ eta $ by grind [clock, switchStart, tailStart_gt_release, (radius_le_iff hXR hp).mp hX], clock_center hXR hp]
  rfl
end
def patchClock := F.data.core.pulseStart - 20
def patchRadius := radius XR $ patchClock F
def shapedPatchAmplitude eta :=
  radialAmplitude F.P F.dropLength F.lam (patchClock F) * shape eta
def compensationPatch : Patch where
  left := 1
  right := exp 5
  left_pos := one_pos
  ordered := by simp
theorem patch_off (h : x ∉ Icc 1 (exp 5)) : correction compensationPatch c x = 0 :=
  notMem_support.1 fun h' ↦ h $ correction_support _ _ h'
theorem patchClock_after_hold : F.data.core.holdStart < patchClock F := by
  unfold patchClock pulseStart
  grind [wait_gt]
theorem patchRadius_pos {F XR} (hXR : 0 < XR) : 0 < patchRadius F XR :=
  radius_pos XR _ hXR
theorem shapedPatchAmplitude_contDiff : Sm $ shapedPatchAmplitude F :=
  contDiff_const.mul shape_contDiff
theorem patch_model {F XR} (hXR : 0 < XR) (hx : X / patchRadius F XR ∈ Icc 1 (exp 5)) :
    U F XR (X, eta) = 0 ∧ E F XR (X, eta) = cleanProfile F.lam
      (patchRadius F XR) (shapedPatchAmplitude F eta) X := by
  have hp := lt_of_lt_of_le one_pos hx.1
  have hc : log _ = patchClock F + log (X / patchRadius F XR) := (clock_center hXR $ (div_pos_iff_of_pos_right $ patchRadius_pos hXR).1 hp).symm
  have := log_nonneg hx.1
  have := (log_le_iff_le_exp hp).mpr hx.2
  have : patchClock F + 5 < F.pulseStart := by grind [patchClock]
  use axial_shaped_wait ?_ ?_
  unfold E Profile.E shapedPatchAmplitude cleanProfile baseProfile TerminalCompensation.slope
  rw [hc, F.logE_before eta $ by grind [pulseStart_le_endpoint],
    angular, radialAmplitude_hold F.data.dropLength_pos (patchClock_after_hold F).le $ by linarith, rpow_def_of_pos hp]
  ring_nf
  linarith [patchClock_after_hold F]
  linarith
end OutgoingDilation

-- === NavierStokes.HeatedOutgoing ===
open OutgoingDilation
namespace HeatedOutgoing
abbrev Coeff := TerminalCompensation.Coeff
def parameterDomain := uIcc1
def openBand := Ioo (-(3 / 2 : ℝ)) $ 3 / 2
theorem band : parameterDomain ⊆ enlargedBand := Icc_subset_Icc (by norm_num) $ by norm_num
variable (F : Profile)
section
variable (XR) (p : R2)
def heatE :=
  E F XR p * multiplier F.h
    (diffusion p.2) (switchRadius F XR) p.1
variable (c : ℝ → Coeff) (p : R2)
def patchIncrement :=
  shapedPatchAmplitude F p.2 * correction compensationPatch (c p.2)
    (p.1 / patchRadius F XR)
def E :=
  heatE F XR p + patchIncrement F XR c p
def U : R2 → ℝ := OutgoingDilation.U F XR
def H :=
  sqrt (2 * p.1) * E F XR c p
variable (eta X)
def canonicalKernel :=
  E F XR c (X, eta) ^ 2 / X
def Pi :=
  -(1 / 2) * ∫ X in Ioi p.1, canonicalKernel F XR c p.2 X
def axisDatum :=
  -(1 / 2) * ∫ X in Ioi 0, canonicalKernel F XR c eta X
def energyDensity :=
  U F XR (X, eta) ^ 2 - E F XR c (X, eta) ^ 2 / 2
end
theorem heatE_before {F XR} (hXR : 0 < XR) (hX : 0 < X)
    (hXK : X ≤ switchRadius F XR) : heatE F XR (X, eta) = OutgoingDilation.E F XR (X, eta) := by
  unfold heatE multiplier
  simp [switch_before (switchRadius_pos F hXR) hX hXK]
theorem patch_below_switch (hXR : 0 < XR) (hpatch : X / patchRadius F XR ≤ exp 5) :
    X < switchRadius F XR := lt_of_le_of_lt ((div_le_iff₀' $ patchRadius_pos hXR).mp hpatch) $ by
  unfold patchRadius switchRadius radius
  simp [mul_assoc, ← exp_add]
  gcongr
  grind [PulseAmplitude.pulseStart_le_endpoint, switchStart, flattenEnd_gt_core, releaseStart_gt_flattenEnd, tailStart_gt_release, patchClock]
structure CompensationWitness (F : Profile) (XR C : ℝ) where
  radius_pos : 0 < XR
  switch_large : 1 ≤ switchRadius F XR
  coefficients : ℝ → Coeff
  smooth : SmOn coefficients enlargedBand
  moments : ∀ eta ∈ enlargedBand,
    physicalMoments compensationPatch F.lam
      (patchRadius F XR) (shapedPatchAmplitude F eta) (coefficients eta) +
      physicalDebt F (switchRadius F XR) eta = 0
  coefficient_bound : ∀ eta ∈ enlargedBand, ‖coefficients eta‖ ≤ C / switchRadius F XR
  derivative_bound : ∀ eta ∈ enlargedBand,
    ‖derivWithin coefficients enlargedBand eta‖ ≤ C / switchRadius F XR
  patch_positive : ∀ eta ∈ enlargedBand, ∀ X, 0 < X →
    0 < physicalProfile compensationPatch F.lam
      (patchRadius F XR) (shapedPatchAmplitude F eta) (coefficients eta) X
section
variable (XR : ℝ) (c : ℝ → Coeff) (eta) (i : Fin 3) (X)
def changeRow :=
  let eX := E F XR c (X, eta)
  ![(eX ^ 2 - OutgoingDilation.E F XR (X, eta) ^ 2) / X,
    eX ^ 2 - OutgoingDilation.E F XR (X, eta) ^ 2,
    sqrt (2 * X) * (eX - OutgoingDilation.E F XR (X, eta))] i
theorem kernel_decomposition :
    canonicalKernel F XR c eta = OutgoingDilation.canonicalKernel F XR eta + changeRow F XR c eta 0 := by
  ext
  unfold canonicalKernel OutgoingDilation.canonicalKernel changeRow
  simp
  ring
theorem energy_decomposition :
    energyDensity F XR c eta X = OutgoingDilation.energyDensity F XR eta X - changeRow F XR c eta 1 X / 2 := by
  unfold energyDensity OutgoingDilation.energyDensity changeRow U
  simp
  ring
theorem renormalized_decomposition :
    H F XR c (X, eta) - powerH F XR X =
      OutgoingDilation.H F XR (X, eta) - powerH F XR X + changeRow F XR c eta 2 X := by
  unfold H OutgoingDilation.H changeRow
  simp
  ring
variable (hXR : 0 < XR)
include hXR
theorem E_after_switch (hXK : switchRadius F XR ≤ X) :
    E F XR c (X, eta) = physicalEdit F (switchRadius F XR) eta X := by
  unfold E patchIncrement heatE
  simp [patch_off fun h ↦ not_lt_of_ge hXK $ patch_below_switch F hXR h.2, E_eq_clean_switch_profile F XR eta X hXR hXK]
  rfl
theorem E_before_patch (hX : 0 < X) (hpatch : X ≤ patchRadius F XR) :
    E F XR c (X, eta) = OutgoingDilation.E F XR (X, eta) := by
  have h := (div_le_one $ patchRadius_pos hXR).mpr hpatch
  unfold E patchIncrement
  simp [heatE_before hXR hX (patch_below_switch F hXR $ le_trans h compensationPatch.ordered.le).le, notMem_support.1 fun hn ↦ not_lt_of_ge h (correction_tsupport compensationPatch _ $ subset_tsupport _ hn).1]
theorem U_after_switch (hK : switchRadius F XR ≤ X) : U F XR (X, eta) = 0 :=
  F.logU_after eta $ le_trans (by grind [switchStart, flattenEnd_gt_core, releaseStart_gt_flattenEnd, tailStart_gt_release]) $ (radius_le_iff hXR $ lt_of_lt_of_le (switchRadius_pos F hXR) hK).mp hK
theorem J_integrand_eq (hX : 0 < X) :
    H F XR c (X, eta) * U F XR (X, eta) = OutgoingDilation.H F XR (X, eta) * U F XR (X, eta) := by
  by_cases hU : U F XR (X, eta) = 0
  simp_all
  unfold H OutgoingDilation.H E patchIncrement
  simp [heatE_before hXR hX $ le_of_not_gt fun h ↦ hU $ U_after_switch F XR eta X hXR h.le, patch_off fun h ↦ hU (patch_model hXR h).1]
end
namespace CompensationWitness
variable {F XR C} (w : CompensationWitness F XR C) (eta)
theorem positive X (heta : eta ∈ parameterDomain) (hX : 0 < X) :
    0 < E F XR w.coefficients (X, eta) := by
  unfold E patchIncrement
  by_cases hp : X / patchRadius F XR ∈ Icc 1 (exp 5)
  convert patch_positive w eta (band heta) X hX using 1
  rw [heatE_before w.radius_pos hX (patch_below_switch F w.radius_pos hp.2).le, (patch_model w.radius_pos hp).2]
  unfold physicalProfile cleanProfile
  ring
  simp [patch_off hp]
  apply mul_pos $ F.E_pos _
  have hnu : 0 ≤ diffusion eta := by
    unfold diffusion
    nlinarith [heta.1, heta.2]
  have hz := div_nonneg (mul_nonneg zero_le_two hnu) hX.le
  have ha := lt_add_of_pos_right 1 F.h_pos
  rw [multiplier, HeatProfileExtension.scaledProfile_eq_profile  hX hnu]
  nlinarith [profile_pos ha hz, profile_le_one ha hz, switch_bounds (switchRadius F XR) X]
theorem changeRow_spec i (heta : eta ∈ parameterDomain) :
    IntegrableOn (changeRow F XR w.coefficients eta i) (Ioi 0) ∧
      ∫ X in Ioi 0, changeRow F XR w.coefficients eta i X = 0 := by
  have hXR := radius_pos w
  have hR := patchRadius_pos (F := F) hXR
  have hK := switchRadius_pos F hXR
  let hr := heatRow F (switchRadius F XR) eta i
  have hz X (hX : X ∈ Ioi 0 \ Ioi (switchRadius F XR)) : hr X = 0 := by
    fin_cases i
    all_goals simp [hr, edit, multiplier, switch_before hK hX.1 $ le_of_not_gt hX.2]
  have hh :=
    IntegrableOn.of_forall_sdiff_eq_zero ((integrableOn_congr_fun (physical_rows _ hK eta i) measurableSet_Ioi).2 $ (((weightedJet_chain $ tail_decay _ i).exists.choose_spec _ w.switch_large).1 _).mul_const _) measurableSet_Ioi hz
  let pr := momentRow compensationPatch F.lam (patchRadius F XR) (shapedPatchAmplitude F eta) $ w.coefficients eta
  have hp : Integrable (pr · i) := by
    apply (integrable_comp_mul_left_iff _ hR.ne').mp
    fin_cases i
    all_goals simp [pr, density_rescale _ hR, Integrable.const_mul, weightedChange_spec, weighted_correction_integrable]
  have hdec X (hX : 0 < X) : changeRow F XR w.coefficients eta i X = pr X i + hr X := by
    unfold changeRow E patchIncrement pr momentRow diffRow physicalProfile cleanProfile
    simp
    by_cases hle : X ≤ switchRadius F XR
    rw [hz X $ by grind, heatE_before hXR hX hle]
    by_cases hq : X / patchRadius F XR ∈ Icc 1 (exp 5)
    simp [(patch_model hXR hq).2, cleanProfile]
    grind
    simp [patch_off hq]
    fin_cases i
    all_goals simp [hr, heatE, E_eq_clean_switch_profile F XR eta X hXR $ le_of_not_ge hle, edit, patch_off fun h ↦ hle (patch_below_switch F hXR h.2).le]
  use (integrableOn_congr_fun hdec measurableSet_Ioi).2 $ hp.integrableOn.add hh
  have := congrFun (moments w eta $ band heta) i
  fin_cases i
  all_goals
    rwa [setIntegral_congr_fun measurableSet_Ioi hdec, integral_add hp.integrableOn hh,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hK.le) hz, setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX ↦ ?_]
    unfold pr momentRow physicalProfile cleanProfile
    simp [patch_off fun h ↦ hX $ (div_pos_iff_of_pos_right hR).1 $ lt_of_lt_of_le one_pos h.1]
variable (heta : eta ∈ parameterDomain)
theorem angular_integrable :
    IntegrableOn (fun X ↦ H F XR w.coefficients (X, eta) * U F XR (X, eta)) $ Ioi 0 :=
  (integrableOn_congr_fun (s := Ioi 0) (J_integrand_eq F XR _ eta · w.radius_pos ·) measurableSet_Ioi).2 $ by simpa [IntegrableOn, H_scaling w.radius_pos, U, OutgoingDilation.U, mul_assoc, div_eq_mul_inv] using (dilate_integrable w.radius_pos $ F.angular_integrable eta).const_mul _
include heta
theorem canonicalKernel_integrable :
    IntegrableOn (canonicalKernel F XR w.coefficients eta) $ Ioi 0 :=
  kernel_decomposition F XR _ eta ▸ (OutgoingDilation.canonicalKernel_integrable F XR eta w.radius_pos).add (changeRow_spec w eta 0 heta).1
theorem axisDatum_eq :
    axisDatum F XR w.coefficients eta = F.axisDatum eta := by
  choose h1 h2 using changeRow_spec w eta 0 heta
  have hXR := radius_pos w
  simp_rw [axisDatum, kernel_decomposition, Pi.add_apply, integral_add (OutgoingDilation.canonicalKernel_integrable F XR eta hXR) h1, h2, add_zero, canonicalKernel_scaling F XR eta _ hXR, integral_const_mul, integral_dilate_Ioi _ XR 0 hXR, inv_mul_cancel_left₀ hXR.ne', zero_div, (exp_subst_Ioi $ F.canonicalKernel_comp_exp eta).1]
  rfl
theorem energy_integrable :
    IntegrableOn (energyDensity F XR w.coefficients eta) $ Ioi 0 :=
  funext (energy_decomposition F XR _ eta) ▸ (OutgoingDilation.energy_integrable F XR eta w.radius_pos).sub ((changeRow_spec w eta 1 heta).1.div_const 2)
theorem renormalized_integrable :
    IntegrableOn (fun X ↦ H F XR w.coefficients (X, eta) - powerH F XR X) $ Ioi 0 :=
  funext (renormalized_decomposition F XR _ eta) ▸ (renormalized F XR eta w.radius_pos).1.add (changeRow_spec w eta 2 heta).1
theorem renormalized_zero :
    ∫ X in Ioi 0, H F XR w.coefficients (X, eta) - powerH F XR X = 0 := by
  choose h1 h2 using renormalized F XR eta w.radius_pos
  choose h3 h4 using changeRow_spec w eta 2 heta
  simp_rw [renormalized_decomposition, integral_add h1 h3, h4, add_zero, h2]
end CompensationWitness
variable (XR c)
theorem full_switch_above_radius {K X} (hK : 0 < K) (hX : 0 < X)
    (hfull : 1 / 2 ≤ log (X / K) + 1 / 5) : K ≤ X := (one_le_div hK).mp $ (log_nonneg_iff $ div_pos hX hK).mp $ by linarith
theorem E_full_switch eta X (hXR : 0 < XR) (hX : 0 < X) (heta : eta ∈ uIcc1)
    (hfull : 1 / 2 ≤ log (X / switchRadius F XR) + 1 / 5) :
    E F XR c (X, eta) =
      carrierAmplitude F * switchRadius F XR ^ exponent F.h *
        spatialProfile (1 + F.h) (diffusion eta) X *
          tailShape F (log (X / switchRadius F XR) + 1 / 5) := by
  have hK := switchRadius_pos F hXR
  rw [E_after_switch F XR c eta X hXR $ full_switch_above_radius hK hX hfull]
  simpa [carrierAmplitude] using physicalEdit_heat_carrier _ hK one_pos hX (div_one _).symm (by
    unfold diffusion
    nlinarith [heta.1, heta.2]) $ by grind
end HeatedOutgoing
open HeatedOutgoing

-- === NavierStokes.ExtendedHeatedOutgoing ===
theorem ExtendedHeatedOutgoing.exists_witness F :
    ∃ XR0 C, ∀ XR, XR0 ≤ XR → Nonempty (CompensationWitness F XR C) := by
  choose B hj this using ((eventually_all.2 (weightedJet_chain $ tail_decay _ ·)).and $ eventually_gt_atTop 0).exists
  choose β hbeta hinv using (linearEquiv compensationPatch _ F.lam_pos.le).symm.toContinuousLinearMap.bound
  choose g hg hgeq hglip using exists_smooth_solver_on_ball _ _ β _ _ hbeta (by positivity) hinv (le_add_of_nonneg_right zero_le_one) mul_inv_le_one
  choose J hJ hjet using correction_derivative_bound compensationPatch 0
  simp at hjet
  let q := exp $ patchClock F - switchStart F
  have hq : 0 < q := exp_pos _
  have hs η : 0 < shapedPatchAmplitude F η := mul_pos (mul_pos F.P_pos $ exp_pos _) $ shape_pos η
  let G η i := -1 / ![2, 2 * q, q * sqrt q] i / shapedPatchAmplitude F η ^ ![2, 2, 1] i
  have hG : Sm G := contDiff_pi.mpr fun i ↦ contDiff_const.div ((shapedPatchAmplitude_contDiff F).pow _) fun η ↦ ne_of_gt $ pow_pos (hs η) _
  choose D hD' hD using (isCompact_Icc.image $ hG.continuous.prodMk $ hG.continuous_deriv $ by simp).isBounded.exists_pos_norm_le
  let e0 := (4 * β * (‖quadraticCLM compensationPatch‖ + 1))⁻¹ / (4 * β) ⊓ exp 5 ^ TerminalCompensation.slope F.lam / (2 * β * (J + 1))
  use (1 ⊔ 2 * D * B / e0) / exp (switchStart F), 4 * β * D * B
  intro XR hlarge
  have hXR := lt_of_lt_of_le (by positivity) hlarge
  have hK := switchRadius_pos F hXR
  set K := switchRadius F XR
  choose hK1 hK2 using max_le_iff.1 $ show 1 ⊔ _ ≤ K from (div_le_iff₀ $ exp_pos _).mp hlarge
  let v η j := etaDebt F K (sqSel j) (qSel j) η
  have hv := contDiff_pi.mpr fun j ↦ (hj j _ hK1).2.1
  let df η := G η * v η
  have hdf := hG.mul hv
  have key η (h : η ∈ enlargedBand) :
      let ε := D * (B / K)
      ‖df η‖ ≤ ε ∧ ‖deriv df η‖ ≤ ε + ε := by
    intro ε
    choose hD1 hD2 using max_le_iff.1 $ hD _ ⟨η, h, rfl⟩
    choose hb1 hb2 using fun j ↦ (hj j _ hK1).2.2 η h
    have hw := (pi_norm_le_iff_of_nonempty $ v η).2 hb1
    rw [show deriv df η = _ from ((hG.diff η).hasDerivAt.mul (hv.diff η).hasDerivAt).deriv, deriv_pi $ differentiableAt_pi.1 $ hv.diff η]
    use norm_mul_le_of_le hD1 hw, norm_add_le_of_le (norm_mul_le_of_le hD2 hw) $ norm_mul_le_of_le hD1 $ (pi_norm_le_iff_of_nonempty _).2 hb2
  have hsmall : D * (B / K) < e0 := by
    field_simp
    nlinarith [(div_le_iff₀ $ by positivity).mp hK2]
  have hmap : MapsTo df enlargedBand $ ball 0 _ := fun η h ↦ mem_ball_zero_iff.mpr $ lt_of_le_of_lt (key η h).1 $ lt_of_lt_of_le hsmall $ min_le_left _ _
  use hXR, hK1, g ∘ df, hg.comp hdf.contDiffOn hmap
  all_goals
    intro η h
    have hm' := hmap h
    choose h1 h2 using key η h
    choose he1 hc using hgeq _ hm'
    have := hs η
  rotate_left
  grw [comp_apply, hc, h1]
  ring_nf
  gcongr
  norm_num
  rw [enlargedBand, ((hg.contDiffAt_open isOpen_ball hm').diffAt.hasFDerivAt.comp_hasDerivAt η (hdf.diff η).hasDerivAt).hasDerivWithinAt.derivWithin $ uniqueDiffOn_Icc (by norm_num) η h]
  grw [ContinuousLinearMap.le_opNorm, norm_fderiv_le_of_lip' ℝ (mul_pos two_pos hbeta).le $ by filter_upwards [isOpen_ball.mem_nhds hm'] with e he using hglip e he _ hm', h2]
  ring_nf
  rfl
  intro X hX
  apply mul_pos this
  rw [comp_apply]
  unfold baseProfile
  by_cases hc0 : X / patchRadius F XR ∈ Icc 1 (exp 5)
  nlinarith [rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos hc0.1) hc0.2 (show TerminalCompensation.slope F.lam ≤ 0 from sub_nonpos.2 $ by linarith [F.lam_pos]), neg_le_of_abs_le $ hjet (g $ df η) $ X / patchRadius F XR, norm_nonneg $ df η, (lt_div_iff₀ $ by positivity).mp $ lt_of_lt_of_le (lt_of_le_of_lt h1 hsmall) $ min_le_right _ _]
  simp [patch_off hc0, rpow_pos_of_pos, div_pos hX $ patchRadius_pos hXR]
  have hr i := (setIntegral_congr_fun (μ := volume) measurableSet_Ioi $ physical_rows F hK η i).trans $ integral_mul_const _ _
  rw [show patchRadius F XR = q * K by simp [patchRadius, K, switchRadius, radius, q, mul_left_comm, ← exp_add], physicalMoments_cancel _ (by positivity) F.lam_pos.le, comp_apply, he1, show physicalDebt _ K η = v η * ![1, K, K * sqrt _] by
    ext i
    fin_cases i
    exacts [hr 0, hr 1, hr 2]]
  ext i
  fin_cases i
  all_goals
    simp [df, G, sqrt_mul hq.le]
    field_simp
    ring

-- === NavierStokes.RenormalizedHeatMoment ===
namespace RenormalizedHeatMoment
variable {F : R2 → ℝ} {XR} {E : R2 → ℝ} (h : ℝ)
def A := 1 / 2 + h
def Q τ z := coordinateQ (2 * h) (τ, z)
def eta τ z := coordinateEta (2 * h) (τ, z)
abbrev referencePower (C r : ℝ) := C * (r ^ 2 / 2) ^ (-A h)
def velocity τ (F : R2 → ℝ) (p : R2) :=
  Q h τ p.1 ^ (-A h) * F (p.2 / sqrt (Q h τ p.1), eta h τ p.1)
theorem normalized_coordinates {h e} (hh : 0 < h) (hh1 : h < 1 / 2)
    (he : e ∈ uIoo1) :
    e ^ 2 < 1 ∧ Q h (1 - e ^ 2) e = 1 ∧ eta h (1 - e ^ 2) e = e := by
  choose h1 h2 using he
  refine ⟨by nlinarith, (fun hq ↦ ⟨hq, by
    unfold eta coordinateEta at *
    simp_all⟩) $ (eq_coordinateQ (by linarith) (by linarith) (by nlinarith) one_pos $ by simp [forwardScalar]).symm⟩
theorem weighted_referencePower {h} (hr : 0 < r) :
    r ^ 2 * referencePower h C r = C * 2 ^ A h * r ^ (1 - 2 * h) := by
  rw [referencePower, div_rpow (sq_nonneg r) zero_le_two, rpow_neg zero_le_two, ← rpow_natCast_mul hr.le,
    show 1 - 2 * h = 2 + 2 * -A h by
      unfold A
      grind, rpow_add hr]
  simp
  ring
section
variable (τ) (E : R2 → ℝ)
def profileVelocity (p : R2) :=
  Q h τ p.1 ^ (-A h) * E (p.2 ^ 2 / (2 * Q h τ p.1), eta h τ p.1)
def uTheta t r z :=
  profileVelocity h (1 - t) E (z, r)
end
open SimilarityProfile in
theorem uTheta_eq_similarity_pullback E t r z :
    uTheta h E t r z = pullback h (-A h) E (t, (r ^ 2 / 2, z)) := by
  unfold uTheta profileVelocity pullback SimilarityProfile.inner X q SimilarityProfile.eta Q RenormalizedHeatMoment.eta
  ring_nf
variable (P : Profile)
def outgoingPowerAmplitude XR :=
  powerConstant P * XR ^ A P.h
theorem outgoing_powerH {X} (hXR : 0 < XR) (hX : 0 < X) :
    powerH P XR X =
      sqrt (2 * X) * (outgoingPowerAmplitude P XR * X ^ (-A P.h)) := by
  unfold powerH powerE Profile.powerE outgoingPowerAmplitude A
  rw [div_rpow hX.le hXR.le, rpow_neg hXR.le, div_inv_eq_mul]
  ring
def heatThreshold XR :=
  switchRadius P XR * exp 3
theorem heated_exterior (hXR : 0 < XR)
    c eta {X} (heta : eta ∈ uIcc1) (hX : heatThreshold P XR ≤ X) :
    HeatedOutgoing.E P XR c (X, eta) =
      outgoingPowerAmplitude P XR * X ^ (-A P.h) *
        profile (1 + P.h) (2 * (1 - eta ^ 2) / X) := by
  have hK := switchRadius_pos P hXR
  have hX0 := lt_of_lt_of_le (mul_pos hK $ exp_pos 3) hX
  have := (le_log_iff_exp_le $ div_pos hX0 hK).2 $ (le_div_iff₀' hK).2 hX
  rw [E_full_switch P XR c eta X hXR hX0 heta $ by linarith, tailShape_late _ $ by linarith]
  unfold spatialProfile spatialExponent carrierAmplitude outgoingAmplitude outgoingPowerAmplitude switchRadius radius diffusion A exponent
  simp only [mul_rpow hXR.le (exp_pos _).le, ← exp_mul, neg_mul, exp_neg]
  field_simp
  ring_nf
theorem heated_nominal_axial_viscosity {cost t} (w : CompensationWitness P XR cost) (hh1 : P.h < 1 / 2) (ht : t < 1) L (hF : SmOn F $ univ ×ˢ uIoo1) (hFE : ∀ R, 0 < R → ∀ eta ∈ uIoo1,
      F (R, eta) = E (R ^ 2 / 2, eta)) (hmatch : ∀ eta ∈ uIoo1, ∀ X, L ≤ X →
      E (X, eta) = HeatedOutgoing.E P XR w.coefficients (X, eta)) (hreset : ∀ eta ∈ uIoo1,
      ∫ X in Ioi 0, sqrt (2 * X) * E (X, eta) - powerH P XR X =
      ∫ X in Ioi 0, H P XR w.coefficients (X, eta) -
        powerH P XR X) z :
    IntegrableOn (fun r ↦ r ^ 2 * deriv (deriv $ uTheta P.h E t r) z) (Ioi 0) ∧
      ∫ r in Ioi 0, r ^ 2 * deriv (deriv $ uTheta P.h E t r) z = 0 := by
  have ha : 0 < 2 * P.h := mul_pos two_pos P.h_pos
  have htau := sub_pos.mpr ht
  generalize hBd : L ⊔ heatThreshold P XR + 1 = B
  have hB : 0 < B := hBd ▸ by
    have := switchRadius_pos P w.radius_pos
    unfold heatThreshold
    positivity
  have hx := heated_exterior P w.radius_pos
  have hpow := @outgoing_powerH XR P
  unfold uTheta
  generalize P.h = h, 1 - t = τ, outgoingPowerAmplitude P XR = C at *
  have ha1 : 2 * h < 1 := by linarith
  have hQ z : 0 < Q h τ z := (coordinateQ_spec ha ha1 htau).1
  have hE z : eta h τ z ∈ uIoo1 := abs_lt.mp $ coordinateEta_abs_lt_one ha ha1 htau
  have Q_contDiff : ContDiff ℝ ∞ (Q h τ) := contDiff_iff_contDiffAt.mpr fun z ↦
    (coordinateQ_smooth ha ha1 htau).comp z $ by fun_prop
  have : ContDiff ℝ ∞ (eta h τ) := contDiff_iff_contDiffAt.mpr fun z ↦
    (coordinateEta_smooth ha ha1 htau).comp z $ by fun_prop
  have hu : Sm $ velocity h τ F := by
    refine .mul ?_ $ hF.comp_contDiff ?_ fun _ ↦ ⟨trivial, hE _⟩
    all_goals fun_prop (disch := grind)
  have hm y : ∫ r in Ioi 0, r ^ 2 * (velocity h τ F (y, r) - referencePower h C r) = 0 := by
    specialize hQ y
    specialize hE y
    simp [velocity]
    generalize Q h τ y = q, eta h τ y = e at *
    refine (setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_).trans $ (integral_const_mul (sqrt q * q ^ (-A h) / 2) _).trans $ by rw [(integral_comp_rpow_Ioi_of_pos two_pos).trans $ integral_comp_mul_right_Ioi (fun X ↦ sqrt (2 * X) * E (X, e) - powerH P XR X) 0 $ inv_pos.2 $ mul_pos hQ two_pos, zero_mul, hreset e hE, w.renormalized_zero e $ Ioo_subset_Icc_self hE, smul_zero, mul_zero]
    rw [rpow_two, ← div_eq_mul_inv, ← div_div, hpow w.radius_pos $ by positivity, hFE _ (by positivity) e hE, div_pow, sq_sqrt hQ.le, div_right_comm, div_rpow (by positivity) hQ.le]
    norm_num [sqrt_div', le_of_lt hx, le_of_lt hQ]
    field_simp
  generalize hv : velocity h τ F = u at *
  choose B hB hz using (⟨B * sqrt (Q h τ z) + 1, by positivity, ((Q_contDiff.continuous.sqrt.const_mul B).continuousAt.eventually_lt_const $ lt_add_one _).mono fun y hy r hr ↦ by
        specialize hQ y
        specialize hE y
        have hR := (le_div_iff₀ $ sqrt_pos.mpr hQ).mpr $ le_trans hy.le hr
        choose hL hT using max_le_iff.1 (by nlinarith : L ⊔ heatThreshold P XR ≤ (r / sqrt (Q h τ y)) ^ 2 / 2)
        rw [← hv, velocity, hFE _ (lt_of_lt_of_le hB hR) _ hE, hmatch _ hE _ hL, hx _ _ (Ioo_subset_Icc_self hE) hT, div_pow, sq_sqrt hQ.le, div_right_comm, show 1 - eta h τ y ^ 2 = τ / Q h τ y from eq_div_of_mul_eq hQ.ne' $ (mul_comm _ _).trans $ tau_coordinate_identity ha ha1 htau, div_rpow (by positivity) hQ.le]
        field_simp
        ring_nf⟩ : ∃ B > 0, ∀ᶠ y in 𝓝 z, ∀ r ≥ B, u (y, r) = referencePower h C r * profile (1 + h) (4 * τ / r ^ 2))
  have hi : ∀ᶠ y in 𝓝 z, IntegrableOn (fun r ↦ r ^ 2 * (u (y, r) - referencePower h C r)) $ Ioi 0 := hz.mono fun y hy ↦ by
    have hc : Continuous fun r ↦ r ^ 2 * u (y, r) - C * 2 ^ A h * r ^ (1 - 2 * h) := by
      fun_prop (disch := linarith)
    refine (integrableOn_congr_fun (fun r hr ↦ by simp [mul_sub, weighted_referencePower hr]) measurableSet_Ioi).2 $ Ioc_union_Ioi_eq_Ioi hB.le ▸ hc.integrableOn_Ioc.union ?_
    apply ((integrableOn_Ioi_rpow_of_lt (a := 1 - 2 * h - 2) (by linarith) hB).const_mul $ 4 * abs C * 2 ^ A h * h * (1 + h) * τ).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 := lt_trans hB hr
    rw [hy r hr.le, ← mul_assoc, weighted_referencePower hr0, ← mul_sub_one, rpow_sub hr0 _ 2, rpow_two]
    simp (disch := positivity) [abs_of_pos]
    grw [profile_h_sub_one_bound (by linarith) $ by positivity]
    ring_nf
    rfl
  let G y r := r ^ 2 * (u (y, r) - u (z, r))
  have hfg : ∀ r ∈ Ioi 0, iteratedDeriv 2 (G · r) z = r ^ 2 * deriv (deriv fun y ↦ profileVelocity h τ E (y, r)) z := fun r hr ↦ by
    simp [G, iteratedDeriv_succ, ← hv, velocity, hFE _ (div_pos hr $ sqrt_pos.mpr $ hQ _) _ $ hE _, div_pow, sq_sqrt (hQ _).le, profileVelocity, div_mul_eq_div_div_swap]
  rw [← integrableOn_congr_fun hfg measurableSet_Ioi, ← setIntegral_congr_fun measurableSet_Ioi hfg]
  have hG : Sm $ uncurry G := by
    unfold Sm at *
    fun_prop
  have hdiff r (hr : r ∈ Ioi 0 \ Ioc 0 B) : iteratedDeriv 2 (G · r) z = 0 := by
    simp [(show (G · r) =ᶠ[𝓝 z] 0 by
      filter_upwards [hz] with y hy
      simp [G, hy r $ by grind, hz.self_of_nhds r $ by grind]).iteratedDeriv_eq 2]
  use ((continuous_iff_continuousAt.2 fun p ↦ (contDiffAt_jet hG.contDiffAt 2).continuousAt.eval_const fun _ ↦ 1).comp $ .prodMk_right _).integrableOn_Ioc.of_forall_sdiff_eq_zero measurableSet_Ioi hdiff
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hdiff]
  convert (show (∫ r in Ioc 0 B, G · r) =ᶠ[𝓝 z] 0 by
    filter_upwards [hz, hi] with y hy hiy
    have := integral_sub hiy hi.self_of_nhds
    rw [hm y, hm z, sub_self, ← Ioc_union_Ioi_eq_Ioi hB.le, integral_union_eq_left_of_forall measurableSet_Ioi fun r hr ↦ by simp [hy r hr.le, hz.self_of_nhds r hr.le]] at this
    exact .trans (integral_congr_ae $ .of_forall fun r ↦ by grind) this).iteratedDeriv_eq 2 using 1
  rw [iteratedDeriv_eq_iteratedFDeriv, ← (hasFTaylorSeriesUpToOn_univ_iff.1 $ hasFTaylorSeriesUpToOn_setIntegral isOpen_univ isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self fun _ _ _ _ ↦ hG.contDiffAt).eq_iteratedFDeriv $ nat_le_infty 2]
  simp [jet, iteratedFDeriv_eq_equiv_comp, ← LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.integral_comp_comm,
    ContinuousMultilinearMap.piFieldEquiv]
  simp
  simp
end RenormalizedHeatMoment
