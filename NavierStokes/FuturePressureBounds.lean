import NavierStokes.NaturalEntrance
import Mathlib.Analysis.SumIntegralExpDecay

/-!
# Future pressure bounds

Angular-momentum reset bumps and uniform resets, outgoing pulse and tail energy bounds, pulse
amplitudes solving the energy equation, pulse lags, and future pressure envelopes of the
scheduled angular profile.
-/

noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Filter Function MeasureTheory Set Classical Metric OutgoingTail PressureDatum Real ParametricRephase
open Continuous (intervalIntegrable integrable_of_hasCompactSupport continuousOn integral_pos_of_hasCompactSupport_nonneg_nonzero integrableOn_Ioc measurable)
open HasCompactSupport (of_support_subset_isCompact)
open intervalIntegral (integral_congr integral_mono_on integral_nonneg_of_forall integral_Iic_add_Ioi integral_eq_sub_of_hasDerivAt integral_of_le integral_Iic_sub_Iic integral_add_adjacent_intervals integral_mono_interval norm_integral_le_of_norm_le_const integral_add integral_nonneg integral_Ioi_sub_Ioi' norm_integral_le_of_norm_le integral_Ioi_sub_Ioi integral_interval_add_Ioi integral_comp_sub_right integral_comp_mul_left integral_same hasDerivAt_integral_of_dominated_loc_of_deriv_le integral_comp_sub_left integral_comp_add_left smul_integral_comp_mul_left)
-- === NavierStokes.RadialSchedule ===
def RadialSchedule.pulseEnergyDebt := (1 - exp (-26)) / 4
-- === NavierStokes.AngularMomentReset ===
namespace AngularMomentReset
open LocalizedMomentRepair SmoothCutoffs
abbrev Coeff := Fin 2 → ℝ
def template := bump (-3 / 10) $ 3 / 10
theorem weighted_translate_integral (f : Rfn) :
    (∫ y, exp (s * y) * f (y - y0)) =
      exp (s * y0) * ∫ y, exp (s * y) * f y := by
  rw [← integral_add_right_eq_self _ y0, ← integral_const_mul]
  simp [mul_add, exp_add, mul_comm, mul_left_comm]
variable (j : Fin 2) (s lam : ℝ) (c : Coeff)
def bump y := template $ y - 2 * j.val
theorem template_contDiff : Sm template :=
  bump_contDiff _ _
theorem template_support : support template ⊆ Icc (-3 / 20) (3 / 20) :=
  subset_trans (bump_support_subset _ _ $ by norm_num) $ by
    unfold innerLower innerUpper
    norm_num
theorem bump_contDiff : Sm $ bump j :=
  template_contDiff.comp $ by fun_prop
theorem bump_support :
    support (bump j) ⊆ Icc (2 * j - 3 / 20) (2 * j + 3 / 20) :=
  fun y hy ↦ by grind [template_support hy]
theorem bump_hasCompactSupport : HasCompactSupport $ bump j :=
  of_support_subset_isCompact isCompact_Icc $ bump_support j
theorem weighted_integrable (hf : Sm f) (hs : HasCompactSupport f) :
    Integrable fun y ↦ exp (s * y) * f y :=
  integrable_of_hasCompactSupport (by fun_prop) hs.mul_left
def moment := ∫ y, exp (s * y) * template y
theorem moment_pos : 0 < moment s := by
  have := template_contDiff
  apply integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) (by fun_prop)
    (of_support_subset_isCompact isCompact_Icc template_support).mul_left
    fun y ↦ mul_nonneg (exp_nonneg _) cutoffBump.nonneg
  unfold template LocalizedMomentRepair.bump
  norm_num [cutoff_one_of_abs_le]
def angularSlope := 1 - lam
def pressureSlope := -1 - 2 * lam
def relative y := c 0 * bump 0 y + c 1 * bump 1 y
theorem relative_joint_contDiff :
    Sm $ uncurry relative := by
  have := bump_contDiff
  unfold relative Sm
  fun_prop
theorem relative_contDiff : Sm $ relative c :=
  relative_joint_contDiff.comp $ contDiff_const.prodMk contDiff_id
theorem relative_support : support (relative c) ⊆ Icc (-3 / 20) (43 / 20) := by
  have := @bump_support
  simp_all [relative]
  grind
abbrev quadraticMoment j :=
  ∫ y, exp (pressureSlope lam * y) * bump j y ^ 2
open LinearMap Finset in
def diagQuadraticCLM {ι α : Type*} [Fintype ι] [Fintype α] :
    (α → ι → ℝ) →ₗ[ℝ] (ι → ℝ) →L[ℝ] LinR (ι → ℝ) (α → ℝ) := by
  refine { toFun := fun W ↦ toContinuousLinearMap $
    (toContinuousLinearMap (𝕜 := ℝ)).toLinearMap.comp $
      LinearMap.mk₂ ℝ (fun c d i ↦ ∑ j, W i j * c j * d j) ?_ ?_ ?_ ?_, map_add' := ?_, map_smul' := ?_ }
  all_goals
    intros
    ext
    simp [add_mul, mul_add, sum_add_distrib, mul_sum, mul_assoc, mul_left_comm]
theorem relative_moment :
    (∫ y, exp (s * y) * relative c y) =
      moment s * c 0 + exp (2 * s) * moment s * c 1 := by
  have h j := (weighted_integrable s (bump_contDiff j) $ bump_hasCompactSupport j).const_mul $ c j
  simp_rw [relative, mul_add, mul_left_comm $ exp _, integral_add (h 0) $ h 1]
  unfold bump moment
  simp [integral_const_mul, weighted_translate_integral]
  ring_nf
theorem relative_abs_le_two_norm {c} : |relative c y| ≤ 2 * norm c := by
  have h j : |c j * bump j y| ≤ norm c := by
    rw [abs_mul]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) $ le_of_eq_of_le (abs_of_nonneg cutoffBump.nonneg) cutoffBump.le_one) $ norm_le_pi_norm c j
  unfold relative
  grind
theorem relative_first_jet_bound :
    ∃ D, 0 ≤ D ∧ ∀ c y,
      |relative c y| ≤ D * norm c ∧ |deriv (relative c) y| ≤ D * norm c := by
  choose D hD hb using fun j ↦ smooth_compact_derivative_bound (bump_contDiff j) (bump_hasCompactSupport j) 1
  have := hD 0
  have := hD 1
  use 2 + D 0 + D 1, by linarith
  intro c y
  use le_trans relative_abs_le_two_norm $ by nlinarith [norm_nonneg c]
  have h j := mul_le_mul (norm_le_pi_norm c j) (hb j y) (abs_nonneg _) $ norm_nonneg c
  have hd j := (bump_contDiff j).diff
  unfold relative
  rw [deriv_fun_add ?_ ?_, deriv_const_mul_field, deriv_const_mul_field]
  simp [← abs_mul] at h
  grw [abs_add_le]
  linarith [ norm_nonneg c]
  all_goals fun_prop
def baseE e0 y := e0 * exp ((-1 / 2 - lam) * y)
def modifiedE e0 y0 c y :=
  baseE lam e0 y * (1 + relative c (y - y0))
end AngularMomentReset
-- === NavierStokes.OutgoingPulseBounds ===
namespace OutgoingPulseBounds
open OutgoingSchedule LocalizedMomentRepair Parameters Fin
variable {P : ℝ} (c : Parameters) (hP : 0 < P) (m : ℝ) (k : ℕ) (a eta q A : ℝ) (j i : Fin 2)
theorem slope_bounds y :
    -lam c ≤ slope c.dropLength c.lam y ∧
      slope c.dropLength c.lam y ≤ 3 / 5 := by
  unfold OutgoingSchedule.slope
  constructor
  all_goals nlinarith [lam_pos c, sigma_nonneg y, sigma_le_one y, sigma_nonneg $ y - (dropLength c + 1), sigma_le_one $ y - (dropLength c + 1)]
theorem radialAmplitude_bounds {y} (hy : 0 ≤ y) :
    c.P * exp (-y) ≤ radialAmplitude c.P c.dropLength c.lam y ∧
      radialAmplitude c.P c.dropLength c.lam y ≤ c.P * exp y := by
  unfold radialAmplitude logAmplitude primitive
  simp [P_pos c, ← abs_le, ← norm_eq_abs]
  grw [norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦ abs_le.mpr $ by grind [slope_bounds, lam_lt]]
  simp [abs_of_nonneg hy]
theorem integral_stops {g : Rfn} (hg : Continuous g) {a b}
    (hab : a ≤ b) (hz : ∀ t, a ≤ t → g t = 0) :
    (∫ t in 0..b, g t) = ∫ t in 0..a, g t := by
  simpa [primitive] using primitive_increment hg a b 0 fun t ht ↦ hz t (uIcc_of_le hab ▸ ht).1
def beta := exponents c i + 1
theorem beta_bounds :
    0 ≤ beta c i ∧ beta c i ≤ 1 / 2 ∧ 3 / 10 ≤ beta c i := by
  unfold beta exponents
  grind [lam_pos, lam_lt]

theorem exp_log_inverse_nat {lam} (hlam : 0 < lam) (n : ℕ) :
    exp (-n * log (1 / lam)) = lam ^ n := by
  simp [exp_nat_mul, exp_log hlam]
section
variable (P)
def scaleFloor :=
  if i = 0 then P else
    sqrt 2 * P ^ 2 * exp (-(exp m + 12) / 2)
def prefixNumeratorBound :=
  if i = 0 then 4 + 4 * exp m * exp (exp m) else
    5 / 2 * sqrt 2 * P + 4 * sqrt 2 * P * exp m * exp (3 * exp m)
def prefixBound :=
  prefixNumeratorBound P m i / scaleFloor P m i
theorem pulseStart_ge : exp c.m ≤ pulseStart c := by
  unfold pulseStart holdStart dropLength
  grind [wait_gt]
theorem prefix_bounds :
    (if i = 0 then prefixM c else prefixJ c) ∈ Icc 0 (prefixNumeratorBound c.P c.m i) := by
  have key {A h K H} (hA : 0 ≤ A) (hh : Continuous h) (h0 : ∀ y, 0 ≤ h y) (hH : ∀ y ∈ Icc 0 $ exp c.m, h y * 4 ≤ H * K) :
      A + (∫ y in 0..pulseStart c, h y * dropCoefficient c.m y) ∈ Icc 0 (A + K * exp c.m * H) := by
    have hg := hh.fun_mul (dropCoefficient_contDiff c.m_pos).continuous
    choose hb hb' using dropCoefficient_bounds c.m
    rw [integral_stops hg (pulseStart_ge c) fun t ht ↦ by simp [dropCoefficient_late c.m_pos ht]]
    use add_nonneg hA $ integral_nonneg (exp_nonneg _) fun y _ ↦ mul_nonneg (h0 y) $ hb y
    grw [integral_mono_on (exp_nonneg c.m) (intervalIntegrable hg 0 _)
      intervalIntegrable_const fun y hy ↦ le_trans (mul_le_mul_of_nonneg_left (hb' y) $ h0 y) $ hH y hy]
    simp
    linarith
  have := P_pos c
  have := @radialAmplitude_contDiff
  unfold prefixNumeratorBound
  split_ifs
  all_goals refine key (by positivity) (by fun_prop) (fun y ↦ by
    unfold radialAmplitude at *
    positivity) fun y ⟨h0, h1⟩ ↦ ?_
  grw [h1]
  grw [(radialAmplitude_bounds c h0).2, mul_mul_mul_comm, ← exp_add, show 3 * y / 2 + y ≤ 3 * exp c.m by linarith]
  linarith
theorem prefixCoefficient_nonneg :
    0 ≤ prefixCoefficient c i := div_nonneg (prefix_bounds c i).1 $ le_of_lt $ momentScale_pos c i
theorem prefixCoefficient_decay :
    prefixCoefficient c i ≤ prefixBound c.P c.m i * exp (-(beta c i * wait c)) := by
  have := P_pos c
  unfold prefixCoefficient prefixBound prefixNumeratorBound scaleFloor
  rw [exp_neg, ← div_eq_mul_inv, div_div]
  gcongr
  exact (prefix_bounds c i).2
  fin_cases i
  all_goals
    unfold momentScale beta exponents pulseAmplitude
    norm_num
    grw [radialAmplitude_hold c.dropLength_pos (le_refl c.holdStart) c.pulseStart_ge_hold, ← (radialAmplitude_bounds c c.holdStart_pos.le).1]
    unfold pulseStart holdStart dropLength
    simp [mul_pow, ← exp_nat_mul, mul_assoc, mul_left_comm $ exp _, ← exp_add]
    ring_nf
    rfl
def parameterPolynomial := eta * (1 + eta ^ 2)
theorem parameterPolynomial_bound {eta} (heta : abs eta ≤ 1) :
    |parameterPolynomial eta| ≤ 2 := by
  rw [parameterPolynomial, abs_mul, abs_of_nonneg $ add_nonneg zero_le_one $ sq_nonneg eta]
  nlinarith [(sq_le_one_iff_abs_le_one eta).mpr heta]
theorem parameterPolynomial_hasDerivAt :
    HasDerivAt parameterPolynomial (1 + 3 * eta ^ 2) eta := by
  convert! (hasDerivAt_id eta).mul $ (hasDerivAt_pow 2 eta).const_add 1 using 1 
  dsimp 
  ring
theorem parameterPolynomial_derivative_bound {eta : ℝ} (heta : abs eta ≤ 1) :
    |1 + 3 * eta ^ 2| ≤ 4 := by
  rw [abs_of_nonneg $ by positivity]
  linarith [(sq_le_one_iff_abs_le_one eta).mpr heta]
def templateLower := exp $ -(3 / 20)
def templateUpper := exp $ 3 / 20
def radialTemplate : Rfn :=
  bump templateLower templateUpper
def logTemplate z := radialTemplate $ exp z
theorem templateLower_pos : 0 < templateLower := exp_pos _
theorem templateLower_lt_upper : templateLower < templateUpper :=
  exp_strictMono $ by norm_num
theorem radialTemplate_contDiff : Sm radialTemplate :=
  bump_contDiff _ _
theorem radialTemplate_hasCompactSupport : HasCompactSupport radialTemplate :=
  of_support_subset_isCompact isCompact_Icc $ bump_support_subset _ _ templateLower_lt_upper
theorem radialTemplate_support x (hx : radialTemplate x ≠ 0) :
    templateLower < x ∧ x < templateUpper :=
  bump_tsupport_subset_open templateLower_lt_upper $ subset_closure hx
theorem logTemplate_contDiff : Sm logTemplate :=
  radialTemplate_contDiff.comp contDiff_id.exp
def center :=
  pulseLength c - if j = 0 then 3 else 1
theorem lower_scale :
    bump (lower c j) (upper c j) t = radialTemplate (t / exp (center c j)) := by
  unfold radialTemplate
  rw [show bump templateLower templateUpper (t / exp (center c j)) = bump (exp (center c j) * templateLower) (exp (center c j) * templateUpper) t by
    unfold bump
    field_simp]
  unfold lower upper templateLower templateUpper center
  simp [← exp_add]
  split_ifs
  all_goals ring_nf
theorem bump_log_translate y :
    bump (lower c j) (upper c j) (exp y) =
      logTemplate (y - center c j) := by
  rw [lower_scale, ← exp_sub]
  rfl
abbrev rowMoment := ∫ x, x ^ a * radialTemplate x
def rowFloor := exp (-1) * ∫ x, radialTemplate x
theorem rowFloor_pos : 0 < rowFloor := mul_pos (exp_pos _) $ radialTemplate_contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero radialTemplate_hasCompactSupport bump_nonneg
      (x := (templateLower + templateUpper) / 2) $ by
        unfold radialTemplate
        simp [bump_at_center]
theorem power_bump_integral_scale {k} (hk : 0 < k) :
    (∫ t, t ^ a * radialTemplate (t / k)) =
      k * k ^ a * rowMoment a := by
  have := Measure.integral_comp_div (fun x ↦ x ^ a * radialTemplate x) k
  rw [abs_of_pos hk, smul_eq_mul] at this
  rw [mul_comm k, mul_assoc, ← this, ← integral_const_mul]
  congr with t
  by_cases hb : radialTemplate (t / k) = 0
  simp_all
  rw [← mul_assoc, ← mul_rpow hk.le $ le_of_lt $ lt_trans templateLower_pos (radialTemplate_support _ hb).1, mul_div_cancel₀ _ hk.ne']
def inverseBound := (1 + exp 1) / rowFloor
theorem inverseBound_pos : 0 < inverseBound := div_pos (by positivity) rowFloor_pos
def normalizedDebt (d : Fin 2 → ℝ) i :=
  exp (-(beta c i * center c 0)) * d i
theorem normalized_solution_bound x (h : (matrix c.exponents c.lower c.upper).mulVec x = d) :
    lam c * |x j| ≤ inverseBound * (|normalizedDebt c d 0| + |normalizedDebt c d 1|) := by
  have hk := rowFloor_pos
  have hp i : rowFloor * |x 0 + exp (2 * beta c i) * x 1| ≤ |normalizedDebt c d i| := by
    have : normalizedDebt c d i = rowMoment (exponents c i) * (x 0 + exp (2 * beta c i) * x 1) := by
      subst h
      unfold normalizedDebt LocalizedMomentRepair.matrix beta
      simp [Matrix.mulVec, lower_scale, power_bump_integral_scale _ $ exp_pos _, rpow_def_of_pos $ exp_pos _, center, ← exp_add, mul_add, ← mul_assoc]
      ring_nf
      simp
    rw [this, abs_mul]
    gcongr
    apply le_trans _ $ le_abs_self _
    simpa [integral_const_mul, rowFloor, rowMoment, radialTemplate] using integral_mono ((integrable_of_hasCompactSupport radialTemplate_contDiff.continuous radialTemplate_hasCompactSupport).const_mul $ exp $ -1) (integrable_power_mul_bump templateLower_pos templateLower_lt_upper)
      fun x ↦ by
        by_cases hx : radialTemplate x = 0
        simp_all [radialTemplate]
        apply mul_le_mul_of_nonneg_right _ $ bump_nonneg x
        have hs := radialTemplate_support x hx
        have hx := lt_trans templateLower_pos hs.1
        rw [rpow_def_of_pos hx, exp_le_exp]
        have := beta_bounds c i
        unfold beta at this
        nlinarith [(log_lt_iff_lt_exp hx).mpr hs.2]
  generalize normalizedDebt c d = d at *
  have := hp 0
  have := hp 1
  have : exp (2 * beta c 0) ≤ exp 1 := exp_le_exp_of_le $ by grind [beta_bounds]
  have hl := lam_pos c
  have : 2 * lam c ≤ exp (2 * beta c 0) - exp (2 * beta c 1) := by
    rw [show 2 * beta c 0 = 2 * beta c 1 + 2 * lam c by
        grind [beta, exponents], exp_add]
    nlinarith [add_one_le_exp $ 2 * lam c, one_le_exp $ mul_nonneg zero_le_two (beta_bounds c 1).1]
  have h := exp_pos $ 2 * beta c 0
  generalize exp (2 * beta c 0) = r0 at *
  generalize exp (2 * beta c 1) = r1 at *
  have e1 := abs_sub (x 0 + r0 * x 1) $ x 0 + r1 * x 1
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos $ by linarith] at e1
  have e2 := abs_sub (x 0 + r0 * x 1) $ r0 * x 1
  simp [abs_of_pos h] at e2
  have : 2 * lam c * (rowFloor * |x 1|) ≤ |d 0| + |d 1| := by
    nlinarith [mul_nonneg hk.le $ abs_nonneg $ x 1]
  rw [inverseBound, div_mul_eq_mul_div, le_div_iff₀ hk]
  fin_cases j
  all_goals
    dsimp
    nlinarith [abs_nonneg $ d 0, abs_nonneg $ d 1, mul_nonneg hl.le hk.le, lam_lt c]
theorem mainPulse_hasCompactSupport : HasCompactSupport mainPulse := of_support_subset_isCompact isCompact_Icc $ show support mainPulse ⊆ Icc 0 11 by
      grind [mainPulse_zero_left, mainPulse_zero_right, mem_support]
def mainBound := 1 + choose (iteratedDeriv_zero (f := mainPulse) ▸ smooth_compact_derivative_bound mainPulse_contDiff mainPulse_hasCompactSupport 0)
theorem mainBound_pos : 0 < mainBound := by
  unfold mainBound
  grind
theorem mainPulse_abs_le z : |mainPulse z| ≤ mainBound :=
  by
    unfold mainBound
    grind
def affineDebt :=
  -(q * prefixCoefficient c i + A * mainMoment c i)
def affineCoefficients :=
  coefficients c.exponents c.lower c.upper $ affineDebt c q A
def coefficientBound :=
  64 * inverseBound * (prefixBound P m 0 + prefixBound P m 1 + 22 * mainBound)
end
def affineProfile y :=
  ∑ j, affineCoefficients c q A j * logTemplate (y - center c j)
theorem affineProfile_contDiff : Sm $ affineProfile c q A := by
  have := logTemplate_contDiff
  unfold affineProfile Sm
  fun_prop
theorem correction_log_eq_affineProfile amp y :
    correction c amp eta (exp y) = affineProfile c (parameterPolynomial eta) (amp eta) y := by
  unfold correction repair affineProfile affineCoefficients affineDebt debt parameterPolynomial
  simp_rw [bump_log_translate]
  ring_nf
  simp [mul_comm]
theorem affineProfile_jet_formula y :
    iteratedDeriv k (affineProfile c q A) y =
      ∑ j, affineCoefficients c q A j * iteratedDeriv k logTemplate (y - center c j) := by
  unfold affineProfile
  rw [iteratedDeriv_fun_sum fun i _ ↦ contDiffAt_infty.1 (ContDiff.contDiffAt ?_) k]
  simp [iteratedDeriv_comp_sub_const]
  have := logTemplate_contDiff
  fun_prop
def templateJetBound := 1 + choose (smooth_compact_derivative_bound logTemplate_contDiff (of_support_subset_isCompact isCompact_Icc (show support logTemplate ⊆ uIcc1 by
      intro z hz
      grind [radialTemplate_support (exp z) hz, exp_lt_exp, templateLower, templateUpper])) k)
def correctionJetBound P m k :=
  2 * coefficientBound P m * templateJetBound k
section
include hP
theorem prefixBound_pos :
    0 < prefixBound P m i := by
  unfold prefixBound prefixNumeratorBound scaleFloor
  positivity
theorem coefficientBound_pos : 0 < coefficientBound P m := by
  unfold coefficientBound
  nlinarith [prefixBound_pos hP m 0, prefixBound_pos hP m 1, mainBound_pos, inverseBound_pos]
theorem correctionJetBound_pos :
    0 < correctionJetBound P m k :=
  mul_pos (mul_pos two_pos $ coefficientBound_pos hP m) $ by
    unfold templateJetBound
    grind
end
theorem affineProfile_jet_bound (hsmall : lam c ≤ 1 / 120)
    q A k y :
    |iteratedDeriv k (affineProfile c q A) y| ≤
      64 * correctionJetBound c.P c.m k * lam c ^ 2 * (abs q + abs A) := by
  rw [affineProfile_jet_formula, sum_univ_two]
  have hl := lam_pos c
  set S := abs q + abs A
  let E := (64 * lam c ^ 2) ^ 2
  have hE z (hz : z ≤ -(1 / (2 * lam c))) : exp z ≤ E := by
    grw [hz, exp_neg]
    refine inv_le_of_inv_le₀ (by positivity) $ le_trans' (pow_div_factorial_le_exp _ (by positivity) 4) ?_
    norm_num [E]
    field_simp
    nlinarith
  have hn i : lam c * |normalizedDebt c (affineDebt c q A) i| ≤ (prefixBound c.P c.m i + 11 * mainBound) * E * S := by
    let e1 := -(beta c i * center c 0)
    have hpB := prefixBound_pos c.P_pos c.m i
    have hlen : 0 ≤ 11 / lam c := by positivity
    have h2 : e1 + beta c i * (11 / lam c) ≤ -(1 / (2 * lam c)) := by
      have : 120 ≤ c.lam⁻¹ := le_inv_of_le_inv₀ hl $ by grind
      simp [e1, center, pulseLength, div_eq_mul_inv]
      nlinarith [beta_bounds c i]
    have := hE e1 $ by nlinarith [beta_bounds c i, hlen]
    set B := prefixBound c.P c.m i + 11 * mainBound
    have : lam c * (exp e1 * |prefixCoefficient c i|) ≤ B * E := by
      rw [abs_of_nonneg $ prefixCoefficient_nonneg c i, mul_left_comm, mul_comm]
      gcongr
      all_goals nlinarith [mainBound_pos, prefixCoefficient_decay c i, mul_le_of_le_one_right hpB.le $ exp_le_one_iff.mpr $ show -(beta c i * wait c) ≤ 0 by nlinarith [beta_bounds c i, wait_gt c]]
    have : lam c * (exp e1 * |mainMoment c i|) ≤ B * E := by
      rw [show mainMoment c i = ∫ y in 0..11 / lam c, exp (beta c i * y) * mainPulse (lam c * y) from .trans (by simpa [mainMoment, beta, pulseLength] using (exp_weight_substitution (fun x ↦ mainPulse $ lam c *log x) (exponents c i) 0 c.pulseLength).symm) $ integral_stops (by  fun_prop) (by
        gcongr
        norm_num) fun y hy ↦ by rw [mainPulse_zero_right $ (div_le_iff₀' hl).mp hy, mul_zero], ← norm_eq_abs]
      grw [norm_integral_le_of_norm_le_const fun y hy ↦ by
        rw [norm_eq_abs, abs_mul, abs_exp, mul_comm]
        exact mul_le_mul (mainPulse_abs_le _) (exp_le_exp_of_le $ mul_le_mul_of_nonneg_left (uIoc_of_le hlen ▸ hy).2 (beta_bounds c i).1) (exp_nonneg _) mainBound_pos.le]
      rw [sub_zero, abs_of_nonneg hlen]
      have := hE _ h2
      rw [exp_add] at this
      field_simp at this ⊢
      nlinarith [exp_nonneg e1, mainBound_pos]
    unfold normalizedDebt affineDebt
    simp only [abs_mul, abs_exp, abs_neg]
    grw [abs_add_le, abs_mul, abs_mul]
    nlinarith [abs_nonneg q, abs_nonneg A]
  have hb j : |affineCoefficients c q A j * iteratedDeriv k logTemplate (y - center c j)| ≤
      coefficientBound c.P c.m * (64 * lam c ^ 2) * S * templateJetBound k := by
    rw [abs_mul]
    have := coefficientBound_pos c.P_pos c.m
    gcongr
    unfold coefficientBound
    nlinarith [normalized_solution_bound c j (affineCoefficients c q A) $ MomentRepair.matrix_mul_coefficients _ (matrix_det_ne_zero _ _ _ c.exponents_injective c.lower_pos c.lower_lt_upper c.intervals_separated) _, hn 0, hn 1, inverseBound_pos, pow_pos hl 2]
    unfold templateJetBound
    grind
  grw [abs_add_le, hb, hb]
  unfold correctionJetBound
  linarith
end OutgoingPulseBounds
-- === NavierStokes.TailEnergyBounds ===
section
variable (d : TailData)
namespace UniformAngularReset
open OutgoingSchedule
variable (eta y : ℝ)
theorem logShape_deriv_bound : |2 * eta / (1 + eta ^ 2)| ≤ 1 := by
  rw [abs_le, le_div_iff₀ ?_, div_le_iff₀ ?_]
  constructor
  all_goals nlinarith [sq_nonneg $ eta + 1, sq_nonneg $ eta - 1]
def etaRate :=
  (sigma ((y - d.endpoint) / flattenLength) - 1) * (2 * eta / (1 + eta ^ 2))
theorem etaRate_bound : |etaRate d eta y| ≤ 1 := by
  rw [etaRate, abs_mul]
  exact mul_le_one₀ (by grind [sigma_nonneg, sigma_le_one]) (abs_nonneg _) $ logShape_deriv_bound eta
theorem flattened_hasDerivAt_eta : HasDerivAt (fun q ↦ flattened d (y, q)) (etaRate d eta y * flattened d (y, eta)) eta := by
  have hq := (hasDerivAt_pow 2 eta).const_add 1
  convert! ((hq.inv $ by positivity).const_mul $ radialAmplitude _ _ _ y).mul (((hq.log $ by positivity).sub_const $ log 2).const_mul $ sigma $ (y - d.endpoint) / flattenLength).exp using 1
  unfold flattened angular shape flattenFactor logShape etaRate
  dsimp
  field_simp
  ring
end UniformAngularReset
namespace TailEnergyBounds
open Eventually TailData OutgoingSchedule
variable {a : ℝ}
theorem hold_le_fe : d.holdStart ≤ flattenEnd d := by grind [coreEndpoint_ge_hold, flattenEnd_gt_core]
def energyDensity eta y :=
  exp y * finalAngular d (y, eta) ^ 2
theorem energyDensity_pos eta y :
    0 < energyDensity d eta y :=
  mul_pos (exp_pos _) $ sq_pos_of_pos $ finalAngular_pos d _
theorem energyDensity_continuous :
    Continuous $ energyDensity d eta := by
  unfold energyDensity
  fun_prop
def releasePrimitive :=
  primitive $ releaseSlope d
theorem releasePrimitive_increment_le (hab : a ≤ b) :
    releasePrimitive d b ≤ releasePrimitive d a - h d * (b - a) := by
  have hd := primitive_hasDerivAt (releaseSlope_contDiff d).continuous
  unfold releasePrimitive
  linarith [image_sub_le_mul_sub_of_deriv_le (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv ▸ (releaseSlope_bounds d t).2) hab]
theorem releasePrimitive_plateau_le (ht : 0 ≤ t) (ht' : t ≤ secondRampStart d) :
    2 * releasePrimitive d t ≤ 2 + -2 * t := by
  have : releasePrimitive d 0 = 0 := integral_same
  have := releasePrimitive_increment_le d ht
  have := releasePrimitive_increment_le d zero_le_one
  have := d.h_nonneg
  rcases le_total t 1 with h1 | h1
  nlinarith
  have := primitive_increment (releaseSlope_contDiff d).continuous 1 t (-1) fun v hv ↦ by grind [releaseSlope_plateau, mem_uIcc]
  unfold releasePrimitive at *
  linarith
theorem releasePrimitive_late_le
    (ht : secondRampStart d ≤ t) :
    releasePrimitive d t ≤ -longHold d - d.h * (t - secondRampStart d) := by
  grind [secondRampStart, releasePrimitive_plateau_le d (by grind [secondRampStart, longHold_pos]) le_rfl, releasePrimitive_increment_le d ht]
theorem finalAngular_release eta {y} (hy : releaseStart d ≤ y) :
    finalAngular d (y, eta) = finalAngular d (releaseStart d, eta) *
      exp (releasePrimitive d (y - releaseStart d) - (y - releaseStart d) / 2) *
      (tailShape d (y - tailStart d) / (1 - rho d)) := by
  have h := le_of_lt $ releaseStart_gt_flattenEnd d
  rw [finalAngular_uniform d eta $ le_trans h hy,
    finalAngular_uniform_wait d eta h le_rfl,
    carrier, radialAmplitude_hold d.dropLength_pos (le_trans (hold_le_fe d) h) hy, releaseAdjustment]
  unfold releasePrimitive primitive
  rw [integral_add (intervalIntegrable (releaseSlope_contDiff d).continuous _ _) intervalIntegrable_const]
  simp only [mul_div_right_comm, mul_assoc, ← exp_add, intervalIntegral.integral_const]
  ring_nf
def releaseEnvelope y :=
  exp 2 * exp (-2 * (y - releaseStart d)) +
    d.h ^ 8 * exp 8 * exp (-(2 * d.h) * (y - releaseStart d))
section
variable (ha : 0 < a) (R)
include ha
theorem integrableOn_shift_exp :
    IntegrableOn (fun y ↦ exp $ -a * (y - R)) $ Ioi R := by
  simp_rw [mul_sub, exp_sub]
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) R).div_const _
theorem integral_shift_exp :
    (∫ y in Ioi R, exp (-a * (y - R))) = 1 / a := by
  simp_rw [mul_sub, exp_sub, integral_div, integral_exp_mul_Ioi $ neg_neg_of_pos ha]
  field_simp
end
theorem hasDerivAt_param {F' : ℝ → ℝ → ℝ} (hF : Continuous $ uncurry F)
    (hd : ∀ q t, HasDerivAt (F · t) (F' q t) q) (hF' : Continuous $ uncurry F' := by
      unfold etaRate
      fun_prop (disch := intro
                         positivity)) :
    HasDerivAt (fun q ↦ ∫ t in a..b, F q t) (∫ t in a..b, F' eta t) eta := by
  choose C hC using ((isCompact_closedBall eta 1).prod $ isCompact_uIcc).exists_bound_of_continuousOn hF'.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds eta one_pos) (of_forall fun q ↦ by fun_prop)
    (intervalIntegrable (by fun_prop) a b) (by fun_prop)
    (of_forall fun t ht q hq ↦ hC (q, t) ⟨hq, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const $ of_forall fun t _ q _ ↦ hd q t).2
def releaseConstant := 2 * (exp 2 + exp 8)
theorem releaseConstant_pos : 0 < releaseConstant := by
  unfold releaseConstant
  positivity
variable (eta)
theorem energyDensity_integrable_release :
    IntegrableOn (energyDensity d eta) (Ioi d.releaseStart) ∧
      (∫ y in Ioi d.releaseStart, energyDensity d eta y) ≤ releaseConstant * energyDensity d eta d.releaseStart := by
  have := energyDensity_pos d eta d.releaseStart
  have hR y (hy : releaseStart d < y) : energyDensity d eta y ≤ 4 * energyDensity d eta d.releaseStart * releaseEnvelope d y := by
    let e0 := y - releaseStart d
    let e2 := tailShape d (y - tailStart d) / (1 - rho d)
    rw [show energyDensity d eta y = energyDensity d eta d.releaseStart * exp (2 * releasePrimitive d e0) * e2 ^ 2 by
        simp only [energyDensity, finalAngular_release d eta hy.le, mul_pow, ← exp_nat_mul, e0, e2]
        ring_nf
        simp [exp_add, exp_neg]
        field_simp]
    grw [show e2 ^ 2 ≤ 4 by
      rw [div_pow, div_le_iff₀ $ pow_pos (one_sub_rho_pos d) 2]
      nlinarith [tailShape_bounds d $ y - tailStart d, rho_lt_half d], show exp (2 * releasePrimitive d e0) ≤ releaseEnvelope d y by
      by_cases hb : e0 ≤ secondRampStart d
      grw [releasePrimitive_plateau_le d (by linarith) hb, exp_add]
      exact le_add_of_nonneg_right $ by positivity
      refine le_trans' (le_add_of_nonneg_left $ by positivity) ?_
      rw [← OutgoingPulseBounds.exp_log_inverse_nat d.h_pos, ← exp_add, ← exp_add, exp_le_exp]
      have := releasePrimitive_late_le d $ le_of_not_ge hb
      unfold secondRampStart longHold at *
      nlinarith [h_pos d, mul_one_div_cancel d.h_pos.ne', log_le_sub_one_of_pos $ one_div_pos.mpr d.h_pos]]
    linarith
  have h1 := (integrableOn_shift_exp two_pos d.releaseStart).const_mul $ exp 2
  have h2h := mul_pos two_pos d.h_pos
  have h2 := (integrableOn_shift_exp h2h d.releaseStart).const_mul $ h d ^ 8 * exp 8
  have hb := (h1.add h2).const_mul $ 4 * energyDensity d eta d.releaseStart
  have hi := hb.mono_nonneg (energyDensity_continuous d).aestronglyMeasurable (of_forall fun y ↦ le_of_lt $ energyDensity_pos d eta y) $ ae_restrict_of_forall_mem measurableSet_Ioi hR
  use hi
  apply le_trans $ setIntegral_mono_on hi hb measurableSet_Ioi hR
  simp only [integral_const_mul, integral_add' h1 h2, integral_shift_exp two_pos, integral_shift_exp h2h]
  unfold releaseConstant
  field_simp
  nlinarith [exp_pos 8, pow_le_one₀ (n := 7) d.h_nonneg $ by grind [h_lt_half]]
theorem shape_eq_exp : shape eta = exp (-logShape eta) := by
  unfold shape logShape
  rw [exp_neg, exp_log]
  positivity
theorem finalAngular_before_release {y}
    (hy : y ≤ releaseStart d) : finalAngular d (y, eta) = flattened d (y, eta) := by
  simp [finalAngular, releaseAdjustment_early, hy, tailShape_early d $ show y - tailStart d ≤ 1 by grind [tailStart_gt_release], (one_sub_rho_pos d).ne']
theorem exp_decay_le (h : b ≤ a) : exp a * exp (-(1 / 2 + d.lam) * (a - b)) ^ 2 ≤ exp b := by
  simp [← exp_nat_mul, ← exp_add]
  nlinarith [d.lam_pos]
theorem energyDensity_prefix_le {y} (heta : eta ^ 2 ≤ 1)
 (hy : d.endpoint ≤ y) (hy' : y ≤ releaseStart d) :
    energyDensity d eta y ≤ energyDensity d eta d.endpoint := by
  have : flattenFactor d (y, eta) ^ 2 ≤ 1 := pow_le_one₀ (exp_nonneg _) $ exp_le_one_iff.mpr $ mul_nonpos_of_nonneg_of_nonpos (sigma_nonneg _) $ sub_nonpos_of_le $ log_le_log (by positivity) $ by nlinarith
  simp [energyDensity, finalAngular_before_release, hy', finalAngular_before, flattened, angular]
  rw [radialAmplitude_hold d.dropLength_pos (coreEndpoint_ge_hold d) hy]
  nlinarith [mul_le_mul (exp_decay_le d hy) this (sq_nonneg _) $ exp_nonneg _]
theorem endpoint_le_releaseStart : d.endpoint ≤ releaseStart d := by
  grind [flattenEnd_gt_core, releaseStart_gt_flattenEnd]
theorem energyDensity_integrable_postPulse :
    IntegrableOn (energyDensity d eta) $ Ioi d.endpoint := by
  rw [← Ioc_union_Ioi_eq_Ioi $ endpoint_le_releaseStart d]
  exact (energyDensity_continuous d).integrableOn_Ioc.union (energyDensity_integrable_release d eta).1
def postPulseEnergy :=
  ∫ y in Ioi d.endpoint, energyDensity d eta y
theorem postPulseEnergy_le_length (heta : eta ^ 2 ≤ 1) :
    postPulseEnergy d eta ≤
      (releaseStart d - d.endpoint + releaseConstant) * energyDensity d eta d.endpoint := by
  have hle := endpoint_le_releaseStart d
  have hp := integral_mono_on (μ := volume) hle
    (intervalIntegrable (energyDensity_continuous d) _ _)
    intervalIntegrable_const
    fun y hy ↦ energyDensity_prefix_le d eta heta hy.1 hy.2
  simp [← integral_Ioi_sub_Ioi (energyDensity_integrable_postPulse d eta) hle] at hp
  unfold postPulseEnergy
  nlinarith [energyDensity_integrable_release d eta, energyDensity_prefix_le d eta heta hle le_rfl, releaseConstant_pos]
def tailConstant := flattenLength + 30 + releaseConstant
theorem energyDensity_contDiff :
    Sm $ uncurry $ energyDensity d := by
  unfold energyDensity Sm
  fun_prop
theorem postPulseEnergy_split_flattenEnd :
    postPulseEnergy d eta =
      (∫ y in d.endpoint..flattenEnd d, energyDensity d eta y) +
        ∫ y in Ioi d.flattenEnd, energyDensity d 0 y := by
  have hi := energyDensity_integrable_postPulse d eta
  rw [postPulseEnergy, ← integral_interval_add_Ioi hi $ hi.mono_set $ Ioi_subset_Ioi $ le_of_lt $ flattenEnd_gt_core d]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  unfold energyDensity
  rw [finalAngular_eta_independent d eta hy.le]
theorem postPulseEnergy_contDiff : Sm $ postPulseEnergy d :=
  (funext $ postPulseEnergy_split_flattenEnd d) ▸ (contDiffOn_univ.mp $ intervalIntegral_contDiffOn_of_joint isOpen_univ (energyDensity_contDiff d).contDiffOn $ le_of_lt $ flattenEnd_gt_core d).add contDiff_const
open UniformAngularReset
theorem finalAngular_hasDerivAt_eta y :
    HasDerivAt (fun q ↦ finalAngular d (y, q))
      (etaRate d eta y *
        finalAngular d (y, eta)) eta := by
  convert! ((flattened_hasDerivAt_eta d eta y).mul_const $ exp $ releaseAdjustment d $ y - releaseStart d).mul_const $ tailShape d (y - tailStart d) / (1 - rho d) using 1
  unfold finalAngular
  ring
end TailEnergyBounds
-- === NavierStokes.UniformAngularReset ===
namespace UniformAngularReset
open AngularMomentReset TailData LinearMap Matrix TailEnergyBounds OutgoingPulseBounds Eventually OutgoingSchedule
variable (eta : ℝ)
def linearCLM lam :=
  toContinuousLinearMap $ toLin' !![moment $ angularSlope lam, exp (2 * angularSlope lam) * moment (angularSlope lam);
      2 * moment (pressureSlope lam),
        2 * exp (2 * pressureSlope lam) * moment (pressureSlope lam)]
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : EquivR E E) (A : E →L[ℝ] LinR E E) (c)
def quadraticMap :=
  B c + A c c
open ContinuousLinearMap in
theorem exists_smooth_solver_on_ball [FiniteDimensional ℝ E] [CompleteSpace E] β K r (hbq : 0 < β) (hr : 0 < r) (hinv : ∀ x, ‖B.symm x‖ ≤ β * norm x) (hA : norm A ≤ K) (hsmall : 4 * β * K * r ≤ 1) :
    ∃ g, SmOn g (ball 0 $ r / (4 * β)) ∧
      (∀ d ∈ ball 0 $ r / (4 * β), quadraticMap B A (g d) = d ∧ ‖g d‖ ≤ 2 * β * norm d) ∧
      ∀ d ∈ ball 0 $ r / (4 * β), ∀ e ∈ ball 0 $ r / (4 * β),
        ‖g d - g e‖ ≤ 2 * β * ‖d - e‖ := by
  have hK := le_trans (norm_nonneg A) hA
  have quadratic_sub_le : ApproximatesLinearOn (quadraticMap B A) B.toContinuousLinearMap (ball 0 r) ⟨2 * K * r, by positivity⟩ := fun c hc e he ↦ by
    change _ ≤ 2 * K * r * _
    dsimp
    rw [show quadraticMap B A c - quadraticMap B A e - B (c - e) = A (c - e) c + A e (c - e) by
      unfold quadraticMap
      simp
      abel]
    linarith [norm_add_le (A (c - e) c) $ A e $ c - e, le_of_opNorm₂_le_of_le A (x := c - e) hA le_rfl $ le_of_lt $ mem_ball_zero_iff.1 hc, le_of_opNorm₂_le_of_le A (y := c - e) hA (mem_ball_zero_iff.1 he).le le_rfl]
  have key x w (hw : norm w ≤ 2 * K * r * norm x) : norm x ≤ 2 * β * ‖B x + w‖ := by
    nlinarith [B.symm_apply_apply x ▸ hinv (B x), norm_le_add_norm_add (B x) w, norm_nonneg x]
  have hdist c e d f : c ∈ ball 0 r ∧ quadraticMap B A c = d → e ∈ ball 0 r ∧ quadraticMap B A e = f →
      ‖c - e‖ ≤ 2 * β * ‖d - f‖ := by
    rintro ⟨hc, rfl⟩ ⟨he, rfl⟩
    simpa using key _ _ $ quadratic_sub_le c hc e he
  let h := quadratic_sub_le.toOpenPartialHomeomorph _ _ (B.subsingleton_or_norm_symm_pos.imp_right fun h ↦ NNReal.coe_lt_coe.1 $ lt_of_lt_of_le (show 2 * K * r < β⁻¹ by
    field_simp
    nlinarith) $ by simpa using inv_anti₀ h $ opNorm_le_bound _ hbq.le hinv) isOpen_ball
  have hT d (hd : d ∈ ball 0 (r / (4 * β))) : d ∈ h.target := image_mono (closedBall_subset_ball $ half_lt_self hr) $ quadratic_sub_le.surjOn_closedBall_of_nonlinearRightInverse ⟨B.symm, ⟨β, le_of_lt hbq⟩, hinv, B.apply_symm_apply⟩ (by positivity) (closedBall_subset_ball $ half_lt_self hr) $ by
    simp [quadraticMap] at hd ⊢
    change _ ≤ (β⁻¹ - 2 * K * r) * (r / 2)
    field_simp at hd ⊢
    nlinarith
  have hS d hd : h.symm d ∈ ball 0 r ∧ h (h.symm d) = d := ⟨h.map_target $ hT d hd, h.right_inv $ hT d hd⟩
  use h.symm, fun d hd ↦ ?_, fun d hd ↦ ⟨(hS d hd).2, by simpa using hdist _ _ _ 0 (hS d hd) ⟨mem_ball_self hr, by simp [quadraticMap]⟩⟩, fun d hd e he ↦ hdist _ _ _ _ (hS d hd) $ hS e he
  let c := h.symm d
  let D := (LinearEquiv.ofInjectiveEndo (↑B + A c + A.flip c).toLinearMap $ (injective_iff_map_eq_zero _).mpr fun x hx ↦ norm_le_zero_iff.mp $ by
    simp at hx
    simpa [← add_assoc, hx] using key x (A c x + A x c) $ by nlinarith [norm_add_le (A c x) $ A x c, le_opNorm₂ A c x, le_opNorm₂ A x c, mul_le_mul hA (mem_ball_zero_iff.1 (hS d hd).1).le (norm_nonneg c) hK, norm_nonneg x]).toContinuousLinearEquiv
  exact (h.contDiffAt_symm (f₀' := D) (hT d hd) (by
    convert! B.hasFDerivAt.add $ A.hasFDerivAt.clm_apply $ hasFDerivAt_id c using 1
    ext
    simp [D, add_assoc]) $ show SmAt (quadraticMap B A) c by
    unfold SmAt quadraticMap
    fun_prop).contDiffWithinAt
end
theorem actual_moment_map :
    linearCLM lam c + diagQuadraticCLM ![0, quadraticMoment lam] c c =
      ![∫ y, exp (angularSlope lam * y) * relative c y,
        ∫ y, exp (pressureSlope lam * y) * ((1 + relative c y) ^ 2 - 1)] := by
  have hb j := weighted_integrable (pressureSlope lam) ((bump_contDiff j).pow 2) $ (bump_hasCompactSupport j).comp_left $ zero_pow two_ne_zero
  rw [relative_moment, integral_congr_ae (g := fun y ↦ 2 * (exp (pressureSlope lam * y) * relative c y) + (exp (pressureSlope lam * y) * bump 0 y ^ 2 * c 0 ^ 2 + exp (pressureSlope lam * y) * bump 1 y ^ 2 * c 1 ^ 2)) $ of_forall fun y ↦ by
      have := @bump_support
      simp_all [relative]
      grind,
    integral_add ((weighted_integrable _ (relative_contDiff c) $ of_support_subset_isCompact isCompact_Icc $ relative_support c).const_mul 2) $ ((hb 0).mul_const _).fun_add $ (hb 1).mul_const _,
    integral_add ((hb 0).mul_const _) $ (hb 1).mul_const _, integral_const_mul, relative_moment]
  ext i
  fin_cases i
  all_goals simp [linearCLM, dotProduct, diagQuadraticCLM, integral_mul_const]
  ring
def baseWeight y :=
  exp (3 * y / 2) * radialAmplitude d.P d.dropLength d.lam y
theorem baseWeight_pos y : 0 < baseWeight d y :=
  mul_pos (exp_pos _) $ mul_pos d.P_pos $ exp_pos _
theorem baseWeight_hasDerivAt y :
    HasDerivAt (baseWeight d)
      (baseWeight d y * (1 + slope d.dropLength d.lam y)) y := by
  convert! (((hasDerivAt_id y).const_mul 3).div_const 2).exp.mul $ radialAmplitude_hasDerivAt _ _ _ y using 1
  unfold baseWeight
  dsimp
  ring
def flatWeight y :=
  exp (3 * y / 2) * flattened d (y, eta)
def flatHistory y :=
  5 / 8 * d.P * shape eta + primitive (flatWeight d eta) y
theorem shape_hasDerivAt :
    HasDerivAt shape (shape eta * (-(2 * eta / (1 + eta ^ 2)))) eta := by
  convert! ((hasDerivAt_pow 2 eta).const_add 1).inv (by positivity) using 1
  unfold shape
  simp
  field_simp
theorem shape_le_one : shape eta ≤ 1 :=
  inv_le_one_of_one_le₀ $ le_add_of_nonneg_right $ sq_nonneg eta
theorem flattenEnd_pos : 0 < flattenEnd d := lt_of_lt_of_le d.core.holdStart_pos $ hold_le_fe d
def flatRatio :=
  flatHistory d eta d.flattenEnd / (baseWeight d d.flattenEnd / 2)
def decayFactor :=
  exp $ -(1 - d.lam) * (uniformWait d - 3)
def normalizedDebt :=
  decayFactor d * (1 / (1 - d.lam) - flatRatio d eta)
structure ResetWitness (d : TailData) K where
  coefficients : ℝ → Coeff
  smooth : Sm coefficients
  angular : ∀ eta,
    (∫ u, exp (angularSlope d.lam * u) * relative (coefficients eta) u) = normalizedDebt d eta
  pressure : ∀ eta,
    (∫ u, exp (pressureSlope d.lam * u) * ((1 + relative (coefficients eta) u) ^ 2 - 1)) = 0
  coefficient_bound : ∀ eta, ‖coefficients eta‖ ≤ K * d.lam ^ 28
  eta_derivative_bound : ∀ eta, ‖deriv coefficients eta‖ ≤ K * d.lam ^ 28
  small_jets : ∀ eta u,
    |relative (coefficients eta) u| ≤ 1 / 2 ∧
      |deriv (relative $ coefficients eta) u| ≤ d.lam / 4
instance {d K} : CoeFun (ResetWitness d K) fun _ ↦ ℝ → Coeff := ⟨ResetWitness.coefficients⟩
open Parameters Pi in
theorem exists_scheduled_reset :
    ∃ lam0 K, 0 < lam0 ∧ 0 < K ∧ ∀ d, d.lam < lam0 →
      Nonempty (ResetWitness d K) := by
  have hinv lam (hlam : 0 ≤ lam) : (linearCLM lam).IsInvertible := by
    use (linearCLM lam).toContinuousLinearEquivOfDetNeZero $ ne_of_lt $ by
      unfold linearCLM
      simp
      nlinarith [mul_pos (moment_pos $ angularSlope lam) $ moment_pos $ pressureSlope lam, exp_strictMono $ show 2 * pressureSlope lam < 2 * angularSlope lam by
        unfold angularSlope pressureSlope
        linarith]
    rfl
  have := template_contDiff
  have : Continuous moment := continuousOn_univ.mp $ continuousOn_integral_of_compact_support (of_support_subset_isCompact isCompact_Icc template_support) (continuousOn $ by fun_prop) fun _ y _ hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
  choose b0 hb0 using isCompact_Icc.exists_bound_of_continuousOn fun p hp ↦ ((hinv p hp.1).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt $ (((toContinuousLinearMap (𝕜 := ℝ)).toLinearMap.comp toLin'.toLinearMap).continuous_of_finiteDimensional.comp $ continuous_matrix fun i j ↦ by
      unfold angularSlope pressureSlope
      fun_prop).continuousWithinAt
  choose K0 hK0 using isCompact_Icc.exists_bound_of_continuousOn (E := Coeff →L[ℝ] LinR Coeff Coeff) (diagQuadraticCLM.continuous_of_finiteDimensional.comp $ continuous_const.matrixVecCons $ .matrixVecCons (continuous_pi fun j ↦ show Continuous (quadraticMoment · j) from continuousOn_univ.mp $ continuousOn_integral_of_compact_support (bump_hasCompactSupport j) (continuousOn $ by
    have := bump_contDiff
    unfold pressureSlope
    fun_prop) fun _ y _ hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]) continuous_const).continuousOn
  let β := b0 ⊔ K0 ⊔ 1
  have hbq : 0 < β := by positivity
  choose D hD hjet using relative_first_jet_bound
  let r := 1 / (4 * β * β)
  let ε := r / (4 * β)
  let L := (1 + D) * (2 * β)
  have hLbase : 2 * β ≤ L := by nlinarith
  use 15⁻¹ ⊓ ε / (5 * exp 3) ⊓ 1 / (20 * L * exp 3), L * 5 * exp 3, by positivity, by positivity
  intro d hd
  simp (disch := positivity) only [lt_min_iff, lt_div_iff₀] at hd
  let X := 5 * exp 3 * lam d ^ 28
  have hS : Sm $ uncurry $ flatWeight d := by
    unfold flatWeight Sm
    fun_prop
  have hy := le_of_lt $ flattenEnd_pos d
  have hb eta : |normalizedDebt d eta| ≤ X ∧ |deriv (normalizedDebt d) eta| ≤ X := by
    have hP : 0 ≤ 5 / 8 * P d := by linarith [P_pos d]
    have hfw t : 0 < flatWeight d eta t := mul_pos (exp_pos _) $ flattened_pos d _
    have hr x (hx : abs x ≤ 5 / 8 * P d + primitive (flatWeight d eta) d.flattenEnd) : |x / (baseWeight d d.flattenEnd / 2)| ≤ 3 := by
      have := le_trans' (monotone_of_hasDerivAt_nonneg (fun y ↦ ((baseWeight_hasDerivAt d y).const_mul (3 / 2)).sub $ (primitive_hasDerivAt (hS.continuous.uncurry_left eta) y).const_add (5 / 8 * P d)) (fun y ↦ by
        have : flatWeight d eta y ≤ baseWeight d y := by
          have : 0 ≤ logShape eta := log_nonneg $ by nlinarith
          unfold flatWeight baseWeight flattened angular flattenFactor
          rw [shape_eq_exp, mul_assoc, ← exp_add]
          gcongr
          exact mul_le_of_le_one_right (mul_pos d.P_pos $ exp_pos _).le $ exp_le_one_iff.mpr $ by nlinarith [sigma_le_one $ (y - endpoint d) / flattenLength, sigma_nonneg $ (y - endpoint d) / flattenLength, log_nonneg one_le_two]
        dsimp
        nlinarith [baseWeight_pos d y, slope_bounds d y]) hy) $ show 0 ≤ _ by
        unfold baseWeight radialAmplitude logAmplitude primitive
        simp
        grind
      rw [abs_div, abs_of_pos $ half_pos $ baseWeight_pos d _, div_le_iff₀ $ half_pos $ baseWeight_pos d _]
      dsimp at this
      linarith
    have : |flatRatio d eta| ≤ 3 := by
      apply hr
      unfold flatHistory primitive
      rw [abs_of_nonneg $ add_nonneg (mul_nonneg hP $ le_of_lt $ shape_pos eta) $ integral_nonneg hy fun t _ ↦ le_of_lt $ hfw t]
      grw [mul_le_of_le_one_right hP $ shape_le_one eta]
    have : |deriv (flatRatio d) eta| ≤ 3 := by
      unfold flatRatio flatHistory primitive
      rw [deriv_div_const, (((shape_hasDerivAt eta).const_mul _).fun_add $ hasDerivAt_param hS.continuous fun q t ↦ (flattened_hasDerivAt_eta d q t).const_mul _).deriv]
      refine hr _ $ le_trans (abs_add_le _ _) $ add_le_add ?_ $ norm_integral_le_of_norm_le (E := ℝ) hy (of_forall fun t _ ↦ by
          rw [mul_left_comm, norm_mul]
          exact le_of_le_of_eq (mul_le_of_le_one_left (norm_nonneg _) $ etaRate_bound d eta t) $ norm_of_nonneg (hfw t).le) ?_
      grw [abs_mul, abs_of_nonneg hP, abs_mul, abs_of_pos $ shape_pos eta, abs_neg, shape_le_one, logShape_deriv_bound]
      simp
      apply intervalIntegrable
      fun_prop
    have : decayFactor d ≤ exp 3 * lam d ^ 28 := by
      unfold decayFactor uniformWait
      rw [← exp_log_inverse_nat d.lam_pos, ← exp_add, exp_le_exp]
      nlinarith [log_pos $ one_lt_one_div d.lam_pos $ by grind, lam_pos d]
    have he0 : 0 ≤ decayFactor d := exp_nonneg _
    have : 1 / (1 - lam d) ≤ 2 := by
      rw [div_le_iff₀ $ by grind]
      linarith
    unfold normalizedDebt
    simp only [deriv_const_mul_field, deriv_const_sub, abs_mul, abs_neg, abs_of_nonneg he0]
    constructor
    grw [abs_sub, abs_of_pos $ one_div_pos.mpr $ by grind]
    all_goals nlinarith
  choose hb hb' using hb
  have hlam : lam d ∈ Icc 0 1 := by
    use d.lam_nonneg
    grind
  have hp n (h : n ≤ 28 := by norm_num) := pow_le_pow_of_le_one d.lam_nonneg hlam.2 h
  have : L * X ≤ lam d / 4 := by nlinarith [hp 2, lam_pos d, show 0 < L * exp 3 by positivity]
  have hdq eta : normalizedDebt d eta ∈ ball 0 ε := mem_ball_zero_iff.2 $ lt_of_le_of_lt (hb eta) $ by nlinarith [hp 1, exp_pos 3]
  choose B hB using hinv _ hlam.1
  choose g hg hgeq hglip using exists_smooth_solver_on_ball B (diagQuadraticCLM ![0, quadraticMoment d.lam])
    β β r hbq (by positivity) (B.symm.toContinuousLinearMap.le_of_opNorm_le $ by simpa [← hB] using le_trans (hb0 _ hlam) $ by simp [β]) (le_trans (hK0 _ hlam) $ by simp [β]) $ le_of_eq $ mul_one_div_cancel $ by positivity
  let c δ := g $ single 0 δ
  have hd δ : δ ∈ ball 0 ε → (single 0 δ : Coeff) ∈ ball 0 ε := by
    simp [norm_single]
  have hc_norm δ (hdq : δ ∈ ball 0 ε) : ‖c δ‖ ≤ 2 * β * abs δ := by
    simpa [norm_single] using (hgeq _ $ hd δ hdq).2
  have hc : SmOn c (ball 0 ε) := hg.comp (contDiff_single ..).contDiffOn hd
  have heq eta := (hgeq _ $ hd _ $ hdq eta).1
  simp [quadraticMap, ← B.coe_coe, hB, actual_moment_map, funext_iff] at heq
  choose ha hpr using heq
  have hnD : Sm $ normalizedDebt d := by
    have := contDiffOn_univ.mp $ intervalIntegral_contDiffOn_of_joint isOpen_univ hS.contDiffOn hy
    have := shape_contDiff
    unfold normalizedDebt flatRatio flatHistory primitive Sm
    fun_prop
  use c ∘ normalizedDebt d, hc.comp_contDiff hnD hdq, ha, hpr
  all_goals
    intro eta
    try dsimp
  grw [hc_norm _ $ hdq eta, hb eta, hLbase]
  linarith
  have hn := isOpen_ball.mem_nhds $ hdq eta
  grw [deriv.scomp eta (hc.contDiffAt hn).diffAt $ hnD.diff eta, norm_smul, norm_eq_abs, hb' eta, le_trans (norm_deriv_le_of_lip' (by positivity) $ mem_of_superset hn fun η heta ↦ le_trans (hglip _ (hd η heta) _ $ hd _ $ hdq eta) $ by
    gcongr
    simp [← single_sub, norm_single]) hLbase]
  linarith
  intro u
  constructor
  all_goals nlinarith [hjet (c $ normalizedDebt d eta) u, hc_norm _ $ hdq eta, hb eta, abs_nonneg $ normalizedDebt d eta]
def correctionCenter := releaseStart d - 3
def referenceAmplitude :=
  radialAmplitude d.P d.dropLength d.lam d.flattenEnd / 2 *
    exp ((1 / 2 + d.lam) * flattenEnd d)
theorem reference_matches (hy : flattenEnd d ≤ y) :
    baseE d.lam (referenceAmplitude d) y =
      radialAmplitude d.P d.dropLength d.lam y / 2 := by
  rw [radialAmplitude_hold d.dropLength_pos (hold_le_fe d) hy, baseE, referenceAmplitude, mul_assoc, ← exp_add]
  ring
theorem last_four_after_flatten : flattenEnd d < releaseStart d - 4 := by
  grind [releaseStart, uniformWait_gt_twentyseven]
theorem original_matches_reference eta
    (hy : y ∈ Icc (releaseStart d - 4) d.releaseStart) :
    finalAngular d (y, eta) = baseE d.lam (referenceAmplitude d) y := by
  have hf := le_trans (last_four_after_flatten d).le hy.1
  rw [finalAngular_uniform_wait d eta hf hy.2, reference_matches d hf]
theorem weighted_baseE :
    exp (3 * y / 2) * baseE lam e0 y = e0 * exp (angularSlope lam * y) := by
  unfold baseE angularSlope
  rw [mul_left_comm, ← exp_add]
  ring_nf
theorem relative_zero_outside
    (hy : y ∉ Ioo (releaseStart d - 4) d.releaseStart) :
    relative c (y - correctionCenter d) = 0 := by
  by_contra hn
  grind [correctionCenter, relative_support c hn]
variable (c : ℝ → Coeff)
def correctedAngular p :=
  finalAngular d p * (1 + relative (c p.2) (p.1 - correctionCenter d))
theorem correctedAngular_contDiff {c} (hc : Sm c) :
    Sm $ correctedAngular d c :=
  by
    have := relative_joint_contDiff
    unfold correctedAngular Sm
    fun_prop
theorem correctedAngular_unchanged eta {y}
    (hy : y ∉ Ioo (releaseStart d - 4) d.releaseStart) :
    correctedAngular d c (y, eta) = finalAngular d (y, eta) := by
  simp [correctedAngular, relative_zero_outside d hy]
theorem corrected_map_reference eta y (g : Rfn) :
    g (correctedAngular d c (y, eta)) - g (finalAngular d (y, eta)) =
      g (modifiedE d.lam (referenceAmplitude d) (correctionCenter d) (c eta) y) -
        g (baseE d.lam (referenceAmplitude d) y) := by
  unfold correctedAngular modifiedE
  by_cases hy : y ∈ Ioo (releaseStart d - 4) d.releaseStart
  simp [original_matches_reference d eta $ Ioo_subset_Icc_self hy]
  simp [relative_zero_outside d hy]
namespace ResetWitness
variable {d} {K : ℝ} (w : ResetWitness d K)
theorem positive p : 0 < correctedAngular d w.coefficients p := by
  apply mul_pos $ finalAngular_pos d p
  grind [w.small_jets p.2 $ p.1 - correctionCenter d]
theorem pressure_neutral eta :
    (∫ y, correctedAngular d w.coefficients (y, eta) ^ 2 - finalAngular d (y, eta) ^ 2) = 0 := by
  have hb y : baseE d.lam (referenceAmplitude d) y ^ 2 = referenceAmplitude d ^ 2 * exp (pressureSlope d.lam * y) := by
    unfold baseE pressureSlope
    rw [mul_pow, ← exp_nat_mul]
    ring_nf
  simp_rw [fun y ↦ corrected_map_reference d w.coefficients eta y (· ^ 2), modifiedE, mul_pow, ← mul_sub_one, hb, mul_assoc]
  rw [integral_const_mul, weighted_translate_integral fun y ↦ (1 + relative (w.coefficients eta) y) ^ 2 - 1]
  simp [w.pressure]
end ResetWitness
end UniformAngularReset
-- === NavierStokes.PulseAmplitude ===
namespace PulseAmplitude
open OutgoingSchedule LocalizedMomentRepair OutgoingPulseBounds Parameters RadialSchedule TailEnergyBounds Eventually
theorem pulseRamp_nonneg (hz : 0 ≤ z) : 0 ≤ pulseRamp z :=
  integral_nonneg_of_forall hz fun _ ↦ sigma_nonneg _
theorem mainPulse_nonneg (hz : 0 ≤ z) : 0 ≤ mainPulse z :=
  mul_nonneg (pulseRamp_nonneg hz) $ sub_nonneg_of_le $ sigma_le_one _
theorem exp_neg_ten_le : exp (-10) ≤ 1 / 1024 := by
  rw [exp_neg, ← one_div]
  gcongr
  linarith [pow_div_factorial_le_exp 10 (by norm_num) 6]
variable (c : Parameters)
section
variable (eta y : ℝ)
def prefixRepair :=
  repair c.exponents c.lower c.upper
    (-prefixCoefficient c ·) $ exp y
def amplitudeRepair :=
  repair c.exponents c.lower c.upper
    (-mainMoment c ·) $ exp y
def amplitudeShape :=
  mainPulse (lam c * y) + amplitudeRepair c y
theorem correction_eq_affine amp :
    correction c amp eta (exp y) =
      parameterPolynomial eta * prefixRepair c y + amp eta * amplitudeRepair c y := by
  unfold prefixRepair amplitudeRepair correction repair coefficients debt parameterPolynomial
  simp [Matrix.mulVec]
  ring
theorem mainPulse_mul_correction :
    mainPulse (lam c * y) * prefixRepair c y = 0 ∧ mainPulse (lam c * y) * amplitudeRepair c y = 0 := by
  by_cases hy : y ≤ 11 / lam c
  have h amp eta := correction_zero_of_outside c amp eta (exp y) fun i hi ↦ by linarith [exp_le_exp_of_le hy, main_end_lt_lower c i, hi.1]
  have := h 0 1
  simp_all [correction_eq_affine, parameterPolynomial]
  rw [mainPulse_zero_right $ by linarith [(div_lt_iff₀ c.lam_pos).mp $ lt_of_not_ge hy]]
  simp
def pulseWeight := exp $ -2 * lam c * y
def quadraticCoefficient :=
  lam c * ∫ y in 0..pulseLength c, pulseWeight c y * amplitudeShape c y ^ 2
def linearCoefficient :=
  2 * lam c * ∫ y in 0..pulseLength c, pulseWeight c y * amplitudeShape c y * prefixRepair c y
def constantCorrection :=
  lam c * ∫ y in 0..pulseLength c, pulseWeight c y * prefixRepair c y ^ 2
theorem quadraticCoefficient_ge : 1 / 5 ≤ quadraticCoefficient c ∧ quadraticCoefficient c ≤ 1 / 4 + lam c * ∫ y in 0..pulseLength c, pulseWeight c y * amplitudeRepair c y ^ 2 := by
  have := @repair_contDiff 2
  let g z := exp (-2 * z) * mainPulse z ^ 2
  have hw : Continuous g := by fun_prop
  have := integral_mono_interval (μ := volume)
    (a := 1 / 50) (b := 5) ?_ ?_ ?_
    (of_forall fun z ↦ by positivity)
    $ intervalIntegrable hw 0 13
  have := integral_mono_on (μ := volume) ?_
    ?_ (intervalIntegrable hw (1 / 50) 5) fun z hz ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg_of_le hz.1)
        (by
            have := @pulseRamp_nonneg (1 / 50) $ by norm_num
            rw [mainPulse, sigma_zero $ by grind]
            unfold pulseRamp at *
            rw [primitive_increment (by fun_prop) (1 / 50) z 1 fun t ht ↦ sigma_one $ by linarith [(uIcc_of_le hz.1 ▸ ht).1]]
            linarith) 2) $ exp_nonneg _
  have := integral_mono_on (μ := volume) ?_ (intervalIntegrable hw 0 13)
      ?_ fun z hz ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mainPulse_nonneg hz.1) (by
          have : pulseRamp z ≤ z := by
            unfold pulseRamp primitive
            grw [integral_mono_on hz.1 (intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const fun t _ ↦ sigma_le_one $ 50 * t]
            simp
          unfold mainPulse
          nlinarith [pulseRamp_nonneg hz.1, sigma_nonneg $ z - 10]) 2) $ exp_nonneg _
  have hW a u := integral_eq_sub_of_hasDerivAt (f' := fun z ↦ exp (-2 * z) * (z - a) ^ 2) (fun z _ ↦ by
        have ht := (hasDerivAt_id z).sub_const a
        convert! ((hasDerivAt_id z).const_mul $ -2).exp.fun_neg.fun_mul $ ((ht.fun_pow 2).div_const 2 |>.fun_add (ht.div_const 2)).add_const 4⁻¹ using 1
        grind) $ intervalIntegrable (by fun_prop) a u
  have := hW 0 13
  have := smul_integral_comp_mul_left (a := 0) (b := pulseLength c) g (lam c)
  unfold quadraticCoefficient
  simp only [amplitudeShape, add_sq, mul_assoc, (mainPulse_mul_correction c _).2, mul_zero, add_zero, mul_add]
  rw [intervalIntegral.integral_add, mul_add]
  use le_add_of_le_of_nonneg ?_ $ mul_nonneg c.lam_pos.le $ integral_nonneg_of_forall c.pulseLength_pos.le fun y ↦ by
    unfold pulseWeight
    positivity, add_le_add_left ?_ _
  any_goals simp [pulseWeight, g, pulseLength, mul_div_cancel₀ _ c.lam_pos.ne'] at *
  any_goals grind [add_one_le_exp, exp_neg_ten_le, exp_nonneg]
  all_goals
    apply intervalIntegrable
    try simp [amplitudeRepair]
    fun_prop
def coreEnergyWeight y :=
  exp y * radialAmplitude c.P c.dropLength c.lam y ^ 2
def normalization := exp c.pulseStart * pulseAmplitude c ^ 2
theorem normalization_pos : 0 < normalization c :=
  mul_pos (exp_pos _) $ sq_pos_of_pos $ pulseAmplitude_pos c
theorem coreEnergyWeight_contDiff : Sm $ coreEnergyWeight c :=
  contDiff_exp.mul $ radialAmplitude_contDiff.pow 2
def prefixAxialEnergy :=
  16 + ∫ y in 0..pulseStart c, exp y * dropCoefficient c.m y ^ 2
def prefixAngularEnergy :=
  5 / 12 * P c ^ 2 + ∫ y in 0..pulseStart c, coreEnergyWeight c y / 2
def prefixEnergy eta :=
  prefixAxialEnergy c * eta ^ 2 - prefixAngularEnergy c * shape eta ^ 2
end
variable (A eta : ℝ)
def energyIntegrand y :=
  exp y * (axial d (fun _ ↦ A) (y, eta) ^ 2 -
    finalAngular d (y, eta) ^ 2 / 2)
def tailEnergy :=
  ∫ y in Ioi d.endpoint, exp y * finalAngular d (y, eta) ^ 2
theorem pulseStart_le_endpoint : pulseStart c ≤ endpoint c :=
  le_add_of_nonneg_right c.pulseLength_pos.le
theorem coreEndpoint_pos : 0 < endpoint c :=
  add_pos c.pulseStart_pos c.pulseLength_pos
theorem energyIntegrand_ideal :
    EqOn (energyIntegrand d A eta) (fun y ↦ 16 * eta ^ 2 * exp y -
      P d ^ 2 * shape eta ^ 2 / 2 * exp (6 / 5 * y)) (Iic 0) := by
  intro y hy
  beta_reduce
  unfold energyIntegrand
  rw [axial_ideal hy,
    finalAngular_before d eta $ le_trans hy $ le_of_lt $ coreEndpoint_pos _,
    angular_ideal d.dropLength_pos hy, show 6 / 5 * y = y + y / 5 by ring, exp_add]
  simp [mul_pow, ← exp_nat_mul]
  ring_nf
theorem energyIntegrand_integrable' :
    Integrable $ energyIntegrand d A eta := by
  have := axial_radial_contDiff d
  
  rw [← integrableOn_univ, ← Iic_union_Ioi, ← Iic_union_Ioc_eq_Iic $ le_of_lt $ coreEndpoint_pos _]
  exact ((IntegrableOn.congr_fun (((integrableOn_exp_Iic 0).const_mul _).sub $ (integrableOn_exp_mul_Iic (by norm_num) 0).const_mul _) (energyIntegrand_ideal d A eta).symm measurableSet_Iic).union $ integrableOn_Ioc $ by
    unfold energyIntegrand
    fun_prop).union $ IntegrableOn.congr_fun ((energyDensity_integrable_postPulse d eta).neg.div_const 2) (fun y hy ↦ by
      unfold energyIntegrand energyDensity
      simp [axial_after_pulse hy.le]
      ring) measurableSet_Ioi
theorem energyIntegrand_integral_prefix :
    (∫ y in Iic d.pulseStart, energyIntegrand d A eta y) = prefixEnergy d eta := by
  have := dropCoefficient_contDiff $ m_pos d
  have := coreEnergyWeight_contDiff
  have hI := energyIntegrand_integrable' d A eta
  have hs := integral_Iic_sub_Iic (a := 0) (b := pulseStart d) hI.integrableOn hI.integrableOn
  rw [setIntegral_congr_fun measurableSet_Iic $ energyIntegrand_ideal d A eta, integral_sub ((integrableOn_exp_Iic 0).const_mul _)
        $ (integrableOn_exp_mul_Iic (by norm_num) 0).const_mul _,
        integral_const_mul, integral_const_mul, integral_exp_Iic_zero,
        integral_exp_mul_Iic (by norm_num) 0, mul_zero, exp_zero, integral_congr (g := fun y ↦ eta ^ 2 * (exp y * dropCoefficient d.m y ^ 2) - shape eta ^ 2 * (coreEnergyWeight d y / 2)) fun y hy ↦ by
          let hy := (uIcc_of_le (pulseStart_pos d).le ▸ hy).2
          unfold energyIntegrand
          rw [axial_before_pulse hy,
            finalAngular_before d eta $ le_trans hy $ pulseStart_le_endpoint _]
          unfold angular coreEnergyWeight
          ring, intervalIntegral.integral_sub,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hs
  unfold prefixEnergy prefixAxialEnergy prefixAngularEnergy
  linarith
  all_goals
    apply intervalIntegrable
    fun_prop
def normalizedPrefixAxial := lam c * prefixAxialEnergy c / normalization c
def normalizedPrefixAngular := lam c * prefixAngularEnergy c / normalization c
def normalizedTail eta :=
  d.lam * (tailEnergy d eta / 2) / (normalization d * shape eta ^ 2)
def linearTerm eta := linearCoefficient c * parameterPolynomial eta
def constantTerm eta :=
  (constantCorrection d + normalizedPrefixAxial d) * parameterPolynomial eta ^ 2 -
    pulseEnergyDebt - normalizedPrefixAngular d - normalizedTail d eta
theorem normalizedTail_contDiff : Sm $ normalizedTail d :=
  (contDiff_const.mul $ (postPulseEnergy_contDiff d).div_const 2).div
    (contDiff_const.mul $ shape_contDiff.pow 2) fun eta ↦ by
      have := normalization_pos d
      have := shape_pos eta
      positivity
variable (x P m : ℝ)
def negativeClamp :=
  (1 - sigma (10 * (x + 1 / 5))) * x - sigma (10 * (x + 1 / 5)) / 10
theorem negativeClamp_neg : negativeClamp x < 0 := by
  unfold negativeClamp
  by_cases hx : x ≤ -10⁻¹
  nlinarith [sigma_le_one $ 10 * (x + 1 / 5)]
  rw [sigma_one $ by linarith]
  norm_num
def logarithmicRate lam := lam * (1 + log (1 / lam))
theorem log_inverse_nonneg : 0 ≤ log (1 / lam c) :=
  log_nonneg $ one_le_one_div c.lam_pos $ by linarith [lam_lt c]
theorem lambda_log_bound : lam c * (1 + log (1 / lam c)) ≤ 1 := by
  nlinarith [log_le_sub_one_of_pos $ one_div_pos.mpr c.lam_pos, lam_pos c, mul_one_div_cancel c.lam_pos.ne']
theorem prefixAxialEnergy_nonneg : 0 ≤ prefixAxialEnergy c :=
  add_nonneg (by norm_num) $ integral_nonneg_of_forall c.pulseStart_pos.le fun y ↦ by positivity
theorem prefixAngularEnergy_nonneg : 0 ≤ prefixAngularEnergy c :=
  add_nonneg (by positivity) $ integral_nonneg_of_forall c.pulseStart_pos.le fun y ↦ by
    unfold coreEnergyWeight
    positivity

def prefixBoundConstant :=
  exp ((exp m + 12) / 5 + 120) *
    (16 * exp (exp m) / P ^ 2 + 5 / 12 + (exp m + 12) / 2 + 30)
theorem prefixBoundConstant_pos : 0 < prefixBoundConstant P m := by
  unfold prefixBoundConstant
  positivity
theorem normalizedPrefix_bound (hwait : wait c = 60 * log (1 / lam c)) :
    normalizedPrefixAxial c + normalizedPrefixAngular c ≤
      prefixBoundConstant c.P c.m * logarithmicRate c.lam := by
  set R := exp c.m + 12
  have : pulseStart c = R + 60 * log (1 / lam c) := by
    unfold pulseStart holdStart dropLength
    simp [hwait]
    ring
  have hN := normalization_pos c
  set E := exp $ 2 * lam c * pulseStart c
  set Q := 16 * exp (exp c.m)
  have := P_pos c
  have hS := pulseStart_pos c
  have := log_inverse_nonneg c
  have hw y (hy : 0 ≤ y) (hy' : y ≤ pulseStart c) : coreEnergyWeight c y ≤ normalization c * E := by
    let e0 y := coreEnergyWeight c y * exp (2 * lam c * y)
    have hd y : HasDerivAt e0 (2 * (slope c.dropLength c.lam y + lam c) * e0 y) y := by
      convert! ((hasDerivAt_exp y).fun_mul $ (radialAmplitude_hasDerivAt _ _ _ y).fun_pow 2).mul ((hasDerivAt_id y).const_mul _).exp using 1
      simp [e0, coreEnergyWeight]
      ring
    exact le_trans (le_mul_of_one_le_right (by
      unfold coreEnergyWeight
      positivity) $ one_le_exp $ by nlinarith [lam_pos c]) $ monotone_of_hasDerivAt_nonneg hd (fun y ↦ mul_nonneg (by linarith [slope_bounds c y]) $ by
        simp [e0, coreEnergyWeight]
        positivity) hy'
  have : P c ^ 2 ≤ normalization c * E := by
    simpa [coreEnergyWeight, radialAmplitude, logAmplitude, primitive] using hw _ le_rfl hS.le
  have : prefixAxialEnergy c ≤ Q := by
    have := dropCoefficient_contDiff c.m_pos
    rw [prefixAxialEnergy, integral_stops (by fun_prop) (pulseStart_ge c) fun t ht ↦ by simp [dropCoefficient_late c.m_pos ht]]
    grw [integral_mono_on (g := fun y ↦ exp y * 16) (exp_nonneg c.m) ?_ ?_ fun y _ ↦ mul_le_mul_of_nonneg_left (by nlinarith [dropCoefficient_bounds c.m y]) $ exp_nonneg y]
    simp
    linarith
    all_goals
      apply intervalIntegrable
      fun_prop
  unfold normalizedPrefixAxial normalizedPrefixAngular prefixBoundConstant logarithmicRate
  rw [mul_div_assoc, mul_div_assoc]
  nlinarith [show prefixAxialEnergy c / normalization c ≤ E * (Q / P c ^ 2) by
    field_simp
    nlinarith [show 0 ≤ Q by positivity], show prefixAngularEnergy c / normalization c ≤ (5 / 12 + pulseStart c / 2) * E by
    rw [div_le_iff₀ hN]
    unfold prefixAngularEnergy
    have := coreEnergyWeight_contDiff c
    grw [integral_mono_on hS.le
      ?_
      intervalIntegrable_const
      fun y hy ↦ div_le_div_of_nonneg_right (hw _ hy.1 hy.2) $ by norm_num]
    simp
    nlinarith
    apply intervalIntegrable
    fun_prop, mul_le_mul (show E ≤ exp (R / 5 + 120) by
    apply exp_le_exp_of_le
    nlinarith [lam_pos c, lam_lt c, exp_pos c.m, lambda_log_bound c]) (show Q / P c ^ 2 + 5 / 12 + pulseStart c / 2 ≤
      (Q / P c ^ 2 + 5 / 12 + R / 2 + 30) * (1 + log (1 / lam c)) by
    nlinarith [show 0 ≤ Q / P c ^ 2 + 5 / 12 + R / 2 by positivity]) (by positivity) $ by positivity, lam_pos c]
theorem pulseWeight_le_one {y} (hy : 0 ≤ y) : pulseWeight c y ≤ 1 :=
  exp_le_one_iff.mpr $ by nlinarith [lam_pos c]
theorem weighted_bound {F : Rfn} (hB : ∀ y, |F y| ≤ B) :
    |lam c * ∫ y in 0..pulseLength c, pulseWeight c y * F y| ≤ 13 * B := by
  rw [abs_mul, abs_of_pos c.lam_pos, ← le_div_iff₀' c.lam_pos, ← norm_eq_abs]
  grw [norm_integral_le_of_norm_le_const fun y hy ↦ by
    rw [norm_eq_abs, abs_mul, pulseWeight, abs_of_pos $ exp_pos _]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) $ pulseWeight_le_one c (uIoc_of_le c.pulseLength_pos.le ▸ hy).1.le) $ hB y]
  rw [sub_zero, abs_of_nonneg c.pulseLength_pos.le, pulseLength]
  ring_nf
  rfl
def correctionEnergyConstant :=
  104 * correctionJetBound P m 0 ^ 2
theorem correctionEnergy_bounds (hsmall : lam c ≤ 1 / 120) (he : correctionEnergyConstant c.P c.m * lam c ≤ e) :
    0 ≤ constantCorrection c ∧ quadraticCoefficient c ≤ 1 / 4 + e ∧ |linearCoefficient c| ≤ e ∧
      constantCorrection c ≤ e := by
  have := correctionJetBound_pos c.P_pos c.m 0
  let M := 64 * correctionJetBound c.P c.m 0 * lam c ^ 2
  choose hP hA using fun y ↦ show |prefixRepair c y| ≤ M ∧ |amplitudeRepair c y| ≤ M by
    have h q A := affineProfile_jet_bound c hsmall q A 0 y
    unfold affineProfile affineCoefficients affineDebt at h
    unfold prefixRepair amplitudeRepair repair
    simp [← bump_log_translate] at h
    constructor
    simpa using h 1 0
    simpa using h 0 1
  have hsq {f : Rfn} (h : ∀ y, |f y| ≤ M) : lam c * (∫ y in 0..pulseLength c, pulseWeight c y * f y ^ 2) ≤ 13 * M ^ 2 :=
    le_trans (le_abs_self _) $ weighted_bound c fun y ↦ by simpa using pow_le_pow_left₀ (abs_nonneg _) (h y) 2
  have := weighted_bound c fun y ↦ show |amplitudeShape c y * prefixRepair c y| ≤ M * M by
    rw [amplitudeShape, add_mul, (mainPulse_mul_correction c y).1, zero_add, abs_mul]
    gcongr
    all_goals linarith [hP y, hA y]
  have : 26 * M ^ 2 ≤ correctionEnergyConstant c.P c.m * lam c := by
    unfold correctionEnergyConstant
    nlinarith [pow_le_pow_left₀ c.lam_pos.le hsmall 3, mul_nonneg (sq_nonneg $ correctionJetBound c.P c.m 0) c.lam_pos.le]
  use mul_nonneg c.lam_pos.le $ integral_nonneg_of_forall c.pulseLength_pos.le fun y ↦ by
    unfold pulseWeight
    positivity, by linarith [hsq hA, quadraticCoefficient_ge c, sq_nonneg M], by
    unfold linearCoefficient
    grind, le_trans (hsq hP) $ by grind
def errorConstant :=
  1 + prefixBoundConstant P m + correctionEnergyConstant P m +
    2 * flattenLength + 4 * tailConstant
theorem exists_rate_threshold C :
    ∃ delta, 0 < delta ∧ ∀ lam, 0 < lam → lam < delta →
      C * logarithmicRate lam ≤ 1 / 1000 := by
  choose delta hd h using Metric.eventually_nhds_iff.mp $ (((continuous_id.sub continuous_mul_log).tendsto 0).const_mul C).eventually $ gt_mem_nhds (a := 1 / 1000) $ by norm_num
  use delta, hd
  intro lam hl hu
  have := @h lam $ by simpa [abs_of_pos hl] using hu
  simp [logarithmicRate] at *
  linarith
theorem axial_eq_of_amplitude_eq amp eta y
     : axial c amp (y, eta) = axial c (fun _ ↦ amp eta) (y, eta) := by
  unfold axial pulseRatio correction debt
  simp
end PulseAmplitude
-- === NavierStokes.ResetEnergyBounds ===
namespace ResetEnergyBounds
open OutgoingSchedule AngularMomentReset UniformAngularReset TailEnergyBounds TailData PulseAmplitude Parameters
section
variable (c : ℝ → Coeff)
def resetDensity eta y :=
  exp y * (correctedAngular d c (y, eta) ^ 2 - finalAngular d (y, eta) ^ 2)
theorem resetDensity_reference :
    resetDensity d c = fun eta y ↦ exp y * baseE d.lam (referenceAmplitude d) y ^ 2 *
      ((1 + relative (c eta) (y - correctionCenter d)) ^ 2 - 1) := by
  funext eta y
  rw [resetDensity, corrected_map_reference d c eta y (· ^ 2), modifiedE]
  ring
theorem resetDensity_zero eta
    (hy : y ∉ Ioo (releaseStart d - 4) d.releaseStart) : resetDensity d c eta y = 0 := by
  simp [resetDensity, correctedAngular_unchanged d c eta hy]
theorem resetDensity_integrable eta :
    Integrable $ resetDensity d c eta :=
  integrable_of_hasCompactSupport (by
    rw [resetDensity_reference]
    unfold baseE
    have := relative_contDiff
    fun_prop)
    $ of_support_subset_isCompact isCompact_Icc fun y hy ↦ Ioo_subset_Icc_self $ by_contra (hy $ resetDensity_zero d c eta ·)
def resetEnergy eta :=
  ∫ y, resetDensity d c eta y
theorem resetEnergy_eq_interval :
    resetEnergy d c = fun eta ↦ ∫ y in (releaseStart d - 4)..releaseStart d, resetDensity d c eta y := by
  funext eta
  rw [integral_of_le $ by linarith]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ resetDensity_zero d c eta $ by grind).symm
variable {c} (hc : Sm c)
include hc
theorem relative_coeff_hasDerivAt eta u :
    HasDerivAt (fun q ↦ relative (c q) u) (relative (deriv c eta) u) eta :=
  let h := hasDerivAt_pi.mp (hc.diff eta).hasDerivAt
  ((h 0).mul_const _).add $ (h 1).mul_const _
theorem resetEnergy_contDiff :
    Sm $ resetEnergy d c :=
  resetEnergy_eq_interval d c ▸ contDiffOn_univ.mp (intervalIntegral_contDiffOn_of_joint isOpen_univ (by
    have := correctedAngular_contDiff d hc
    unfold resetDensity Sm
    fun_prop : Sm $ uncurry $ resetDensity d c).contDiffOn $ by linarith)
end
variable {K : ℝ}
section
variable {d : TailData} (w : ResetWitness d K)
include w in
theorem coefficient_scale_nonneg : 0 ≤ K * d.lam ^ 28 :=
  le_trans (norm_nonneg $ w 0) $ w.coefficient_bound 0
theorem relative_eta_bound eta y :
    |relative (deriv w eta) y| ≤ 2 * (K * d.lam ^ 28) :=
  le_trans relative_abs_le_two_norm $ by linarith [w.eta_derivative_bound eta]
variable (eta : ℝ) (heta : eta ^ 2 ≤ 1)
include heta
theorem interval_four_abs_le {f : Rfn}
    (hf : ∀ y ∈ Icc (releaseStart d - 4) d.releaseStart, ∃ u v, abs u ≤ 3 ∧ abs v ≤ 2 * (K * lam d ^ 28) ∧ f y = energyDensity d eta y * (u * v)) :
    ‖∫ y in (releaseStart d - 4)..releaseStart d, f y‖ ≤ 24 * (K * lam d ^ 28) * energyDensity d eta d.endpoint := by
  grw [norm_integral_le_of_norm_le_const fun y hy ↦ by
    have hy' := uIoc_of_le (sub_le_self d.releaseStart zero_le_four) ▸ hy
    choose u v hu hv e using hf y $ Ioc_subset_Icc_self hy'
    rw [e, norm_eq_abs, abs_mul, abs_mul, abs_of_pos $ energyDensity_pos d eta y, mul_comm]
    exact mul_le_mul (mul_le_mul hu hv (abs_nonneg _) zero_le_three) (energyDensity_prefix_le d eta heta
      (by grind [flattenEnd_gt_core, last_four_after_flatten]) hy'.2)
      (energyDensity_pos d eta y).le $ by grind]
  norm_num
  linarith
theorem resetEnergy_abs_le :
    |resetEnergy d w eta| ≤
      24 * (K * d.lam ^ 28) * energyDensity d eta d.endpoint := by
  rw [resetEnergy_eq_interval]
  apply interval_four_abs_le eta heta
  intro y _
  let r := relative (w eta) $ y - correctionCenter d
  use 2 + r, r, by grind [w.small_jets eta $ y - correctionCenter d], le_trans relative_abs_le_two_norm $ by linarith [w.coefficient_bound eta]
  unfold resetDensity correctedAngular energyDensity
  dsimp
  ring
end
theorem integral_corrected_energy c eta :
    (∫ y in Ioi d.endpoint, exp y * correctedAngular d c (y, eta) ^ 2) =
      postPulseEnergy d eta + resetEnergy d c eta := by
  unfold postPulseEnergy resetEnergy
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi d.endpoint) fun y hy ↦ resetDensity_zero d c eta $ by grind [flattenEnd_gt_core, last_four_after_flatten], ← integral_add (energyDensity_integrable_postPulse d eta) (resetDensity_integrable ..).integrableOn]
  congr with y
  unfold energyDensity resetDensity
  ring
def pulseNormalization :=
  exp d.pulseStart * pulseAmplitude d ^ 2
def normalizedResetEnergy c eta :=
  d.lam * resetEnergy d c eta / (pulseNormalization d * shape eta ^ 2)
theorem normalized_bounds eta a b (hX : Sm X)
    (h0 : |X eta| ≤ a * energyDensity d eta d.endpoint)
    (h1 : |deriv X eta| ≤ b * energyDensity d eta d.endpoint) :
    |lam d * X eta / (pulseNormalization d * shape eta ^ 2)| ≤ lam d * a ∧
      |deriv (fun q ↦ lam d * X q / (pulseNormalization d * shape q ^ 2)) eta| ≤
        lam d * (b + 2 * a) := by
  have : energyDensity d eta d.endpoint ≤ pulseNormalization d * shape eta ^ 2 := by
    unfold energyDensity pulseNormalization
    rw [finalAngular_before d eta le_rfl, angular_pulse _ eta $ pulseStart_le_endpoint d]
    nlinarith [exp_decay_le d $ pulseStart_le_endpoint d, sq_nonneg $ pulseAmplitude d * shape eta]
  set D := pulseNormalization d * shape eta ^ 2
  have hD : 0 < D := mul_pos (normalization_pos _) $ pow_pos (shape_pos eta) 2
  have key v w (hv : abs v ≤ w * energyDensity d eta d.endpoint) :
      |lam d * v / D| ≤ lam d * w := by
    rw [abs_div, abs_mul, abs_of_pos d.lam_pos, abs_of_pos hD, div_le_iff₀ hD]
    nlinarith [le_trans hv $ mul_le_mul_of_nonneg_left this $ by nlinarith [abs_nonneg v, energyDensity_pos d eta d.endpoint], d.lam_nonneg]
  use key _ _ h0
  rw [(show HasDerivAt _ (lam d * (deriv X eta + 2 * (2 * eta / (1 + eta ^ 2)) * X eta) / D) eta by
    convert! ((hX.diff eta).hasDerivAt.const_mul d.lam).div
      (((shape_hasDerivAt eta).fun_pow 2).const_mul _) hD.ne' using 1
    grind).deriv]
  exact key _ _ $ by
    grw [abs_add_le, abs_mul, abs_mul, abs_two, logShape_deriv_bound]
    linarith
end ResetEnergyBounds
-- === NavierStokes.CorrectedPulseAmplitude ===
namespace CorrectedPulseAmplitude
open OutgoingSchedule AngularMomentReset UniformAngularReset PulseAmplitude ResetEnergyBounds RadialSchedule TailEnergyBounds OutgoingPulseBounds Parameters TailData
variable {K : ℝ} (d : TailData) (c : ℝ → Coeff) (A eta : ℝ)
def energyIntegrand y :=
  exp y * (axial d (fun _ ↦ A) (y, eta) ^ 2 - correctedAngular d c (y, eta) ^ 2 / 2)
def totalEnergy :=
  ∫ y, energyIntegrand d c A eta y
theorem energyIntegrand_eq y :
    energyIntegrand d c A eta y = PulseAmplitude.energyIntegrand d A eta y -
      resetDensity d c eta y / 2 := by
  unfold energyIntegrand PulseAmplitude.energyIntegrand resetDensity
  ring
theorem energyIntegrand_integrable :
    Integrable $ energyIntegrand d c A eta :=
  funext (energyIntegrand_eq d c A eta) ▸ (energyIntegrand_integrable' ..).sub
    ((resetDensity_integrable ..).div_const 2)
def energyShift :=
  normalizedResetEnergy d c eta / 2
def constantTerm :=
  PulseAmplitude.constantTerm d eta - energyShift d c eta
def discriminant :=
  linearTerm d eta ^ 2 - 4 * quadraticCoefficient d *
    negativeClamp (constantTerm d c eta)
theorem discriminant_pos : linearTerm d eta ^ 2 < discriminant d c eta := by
  unfold discriminant
  nlinarith [quadraticCoefficient_ge d, negativeClamp_neg $ constantTerm d c eta]
def amplitude :=
  (-linearTerm d eta + sqrt (discriminant d c eta)) /
    (2 * quadraticCoefficient d)
section
variable {c} (hc : Sm c)
include hc
theorem energyShift_contDiff :
    Sm $ energyShift d c :=
  ((contDiff_const.mul $ resetEnergy_contDiff d hc).div (contDiff_const.mul $ shape_contDiff.pow 2)
    fun eta ↦ by
      have := normalization_pos d
      have := shape_pos eta
      positivity).div_const 2
theorem constantTerm_contDiff :
    Sm $ constantTerm d c := by
  have := normalizedTail_contDiff
  have := energyShift_contDiff d hc
  unfold constantTerm PulseAmplitude.constantTerm parameterPolynomial Sm
  fun_prop
theorem amplitude_contDiff :
    Sm $ amplitude d c := by
  have := constantTerm_contDiff d hc
  unfold Sm amplitude discriminant negativeClamp linearTerm parameterPolynomial
  fun_prop (disch := exact fun _ ↦ (lt_of_le_of_lt (sq_nonneg _) $ discriminant_pos d c _).ne')
end

section
variable (hc : constantTerm d c eta < -(1 / 5))
include hc
theorem amplitude_energy_equation : quadraticCoefficient d * amplitude d c eta ^ 2 + linearTerm d eta * amplitude d c eta + constantTerm d c eta = 0 := by
  have := quadraticCoefficient_ge d
  have := sq_sqrt $ le_of_lt $ lt_of_le_of_lt (sq_nonneg _) $ discriminant_pos d c eta
  unfold amplitude discriminant negativeClamp at *
  rw [sigma_zero $ by linarith] at *
  grind
theorem amplitude_totalEnergy_zero : totalEnergy d c (amplitude d c eta) eta = 0 := by
  rw [← mul_zero $ normalization d * shape eta ^ 2 / lam d, ← amplitude_energy_equation d c eta hc]
  generalize amplitude d c eta = A
  have hI := energyIntegrand_integrable' d A eta
  have e0 := hI.integrableOn (s := Iic d.endpoint)
  have hs := energyIntegrand_integral_prefix _ _ _ ▸ integral_Iic_sub_Iic hI.integrableOn e0
  have := @LocalizedMomentRepair.repair_contDiff 2
  have := lam_pos d
  have hn : (∫ y in 0..pulseLength d, pulseWeight d y) = 2 * pulseEnergyDebt / lam d := by
    unfold pulseWeight pulseEnergyDebt pulseLength
    rw [integral_comp_mul_left exp $ by positivity, integral_exp]
    simp
    field_simp
    ring_nf
  let G t := pulseWeight d t * (pulseRatio d (fun _ ↦ A) (t, eta) ^ 2 - 2⁻¹)
  unfold totalEnergy
  simp_rw [energyIntegrand_eq]
  rw [integral_sub hI $ (resetDensity_integrable ..).div_const 2, integral_div, ← resetEnergy, ← integral_Iic_add_Ioi e0 hI.integrableOn, setIntegral_congr_fun measurableSet_Ioi (g := fun y ↦ -energyDensity d eta y / 2) fun y hy ↦ by
    unfold PulseAmplitude.energyIntegrand energyDensity
    rw [axial_after_pulse hy.le]
    ring, integral_div, integral_neg, eq_add_of_sub_eq' hs, integral_congr (g := fun y ↦ normalization d * shape eta ^ 2 * G (y - pulseStart d)) fun y hy ↦ by
      choose hm hm' using uIcc_of_le (pulseStart_le_endpoint d) ▸ hy
      unfold PulseAmplitude.energyIntegrand
      rw [axial_pulse d hm, radialPulse_exp, finalAngular_before d eta hm', angular_pulse d eta hm]
      unfold normalization
      simp [G, pulseWeight, mul_pow, ← exp_nat_mul]
      ring_nf
      simp [exp_add, exp_sub, exp_neg]
      field_simp
      ring,
    intervalIntegral.integral_const_mul, integral_comp_sub_right G, integral_congr (g := fun y ↦ A ^ 2 * (pulseWeight d y * amplitudeShape d y ^ 2) + 2 * parameterPolynomial eta * A * (pulseWeight d y * amplitudeShape d y * prefixRepair d y) + parameterPolynomial eta ^ 2 * (pulseWeight d y * prefixRepair d y ^ 2) - 1 / 2 * pulseWeight d y) fun y _ ↦ by
      simp [G, pulseRatio, correction_eq_affine, amplitudeShape]
      ring, intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_add]
  unfold constantTerm energyShift normalizedResetEnergy pulseNormalization linearTerm PulseAmplitude.constantTerm normalizedTail tailEnergy energyDensity normalizedPrefixAxial normalizedPrefixAngular prefixEnergy normalization shape parameterPolynomial quadraticCoefficient linearCoefficient constantCorrection
  simp [endpoint, hn]
  have := pulseAmplitude_pos d
  field_simp
  ring
  all_goals
    apply intervalIntegrable
    simp [pulseWeight, amplitudeShape, prefixRepair, amplitudeRepair]
    fun_prop
end
def combinedConstant P m K := errorConstant P m + 36 * K + 1
def combinedScale K :=
  combinedConstant d.P d.m K * logarithmicRate d.lam
variable {d} (w : ResetWitness d K) (hK : 0 < K) (hsmall : d.lam ≤ 1 / 120) (hwait : d.wait = 60 * log (1 / d.lam)) (hscale : combinedScale d K ≤ 1 / 1000)
include hK hsmall hwait hscale
theorem numerical_coefficient_bounds eta (heta : eta ^ 2 ≤ 1) :
    1 / 5 ≤ quadraticCoefficient d ∧ quadraticCoefficient d ≤ 13 / 50 ∧
      |linearTerm d eta| ≤ 1 / 100 ∧ -(13 / 50) ≤ constantTerm d w eta ∧
      constantTerm d w eta ≤ -(23 / 100) ∧ 0 ≤ combinedScale d K ∧
      |deriv (linearTerm d) eta| ≤ 4 * combinedScale d K ∧
      |deriv (constantTerm d w) eta| ≤ 34 * combinedScale d K := by
  set e := combinedScale d K
  have hL := log_inverse_nonneg d
  have hr : lam d ≤ logarithmicRate d.lam := le_mul_of_one_le_right d.lam_nonneg $ by linarith
  have hle x (hx : x ≤ combinedConstant d.P d.m K := by
    unfold combinedConstant errorConstant tailConstant correctionEnergyConstant
    nlinarith [prefixBoundConstant_pos d.P d.m, flattenLength_pos, releaseConstant_pos]) : x * logarithmicRate d.lam ≤ e :=
    mul_le_mul_of_nonneg_right hx $ le_trans d.lam_nonneg hr
  choose hc0 hq using correctionEnergy_bounds _ hsmall $ le_trans (mul_le_mul_of_nonneg_left hr $ by
    unfold correctionEnergyConstant
    positivity) $ hle _
  have := le_trans (normalizedPrefix_bound _ hwait) $ hle _
  have hN := le_of_lt $ normalization_pos d
  have h1 : 0 ≤ normalizedPrefixAxial d := div_nonneg (mul_nonneg d.lam_nonneg $ prefixAxialEnergy_nonneg _) hN
  have : 0 ≤ normalizedPrefixAngular d := div_nonneg (mul_nonneg d.lam_nonneg $ prefixAngularEnergy_nonneg _) hN
  have hT : |normalizedTail d eta| ≤ e ∧ |deriv (normalizedTail d) eta| ≤ e := by
    choose h0 h1 using normalized_bounds d eta (tailConstant * (1 + log (1 / lam d)) / 2) flattenLength ((postPulseEnergy_contDiff d).div_const 2) (by
        have := postPulseEnergy_le_length d eta heta
        rw [abs_of_nonneg]
        unfold releaseStart flattenEnd uniformWait tailConstant at *
        nlinarith [mul_nonneg (add_nonneg flattenLength_pos.le releaseConstant_pos.le) hL, energyDensity_pos d eta d.endpoint]
        unfold postPulseEnergy energyDensity
        positivity) (by
        rw [deriv_div_const, abs_div, funext $ postPulseEnergy_split_flattenEnd d, ((hasDerivAt_param (energyDensity_contDiff d).continuous fun q t ↦ ((finalAngular_hasDerivAt_eta d q t).pow 2).const_mul _).add_const _).deriv, ← norm_eq_abs]
        grw [norm_integral_le_of_norm_le_const (C := 2 * energyDensity d eta d.endpoint) fun y hy ↦ by
          have hy' := uIoc_of_le (flattenEnd_gt_core d).le ▸ hy
          have := energyDensity_prefix_le d eta heta hy'.1.le $ le_trans hy'.2 $ le_of_lt $ releaseStart_gt_flattenEnd d
          unfold energyDensity at *
          simp [abs_of_pos $ finalAngular_pos d _]
          nlinarith [etaRate_bound d eta y, mul_nonneg (exp_nonneg y) $ sq_nonneg $ finalAngular d (y, eta)]]
        simp [flattenEnd, abs_of_pos flattenLength_pos]
        linarith)
    use le_trans h0 $ (hle $ tailConstant / 2).trans_eq' $ by
      unfold logarithmicRate
      ring
    exact le_trans h1 $ le_trans' (hle $ flattenLength + tailConstant) $ by
      unfold logarithmicRate
      nlinarith [mul_nonneg d.lam_nonneg hL, flattenLength_pos]
  have : 36 * K * lam d ^ 29 ≤ e := le_trans (mul_le_mul_of_nonneg_left (le_trans (pow_le_of_le_one d.lam_nonneg (by grind) $ by norm_num) hr) $ by positivity) $ hle _
  have hS : |energyShift d w eta| ≤ e ∧ |deriv (energyShift d w) eta| ≤ e := by
    unfold energyShift normalizedResetEnergy
    simp
    grind [normalized_bounds d eta _ _ (resetEnergy_contDiff d w.smooth) (resetEnergy_abs_le w eta heta) $ by
      have hc := w.smooth
      have := relative_joint_contDiff
      have := (contDiff_infty_iff_deriv.mp hc).2
      rw [resetEnergy_eq_interval, resetDensity_reference, (hasDerivAt_param (by
        unfold baseE
        fun_prop) (fun q y ↦ by
        exact ((((relative_coeff_hasDerivAt hc q $ y - correctionCenter d).const_add 1).pow 2).sub_const 1).const_mul _) ?_).deriv]
      apply interval_four_abs_le eta heta
      intro y hy
      exact ⟨2 * (1 + relative (w eta) (y - correctionCenter d)), _, by grind [w.small_jets eta $ y - correctionCenter d], relative_eta_bound w eta $ y - correctionCenter d, by simp [energyDensity, original_matches_reference d eta hy]⟩
      unfold baseE
      fun_prop]
  have ha := (sq_le_one_iff_abs_le_one _).mp heta
  have hq2 := parameterPolynomial_bound ha
  have hq4 := parameterPolynomial_derivative_bound ha
  unfold linearTerm
  use (quadraticCoefficient_ge _).1, by linarith, by
    grw [abs_mul, hq2]
    linarith, ?_, ?_, by grind, by
    grw [deriv_const_mul_field, (parameterPolynomial_hasDerivAt eta).deriv, abs_mul, hq4]
    linarith, by
    rw [HasDerivAt.deriv (f := constantTerm d _) $ ((((((parameterPolynomial_hasDerivAt eta).pow 2).const_mul _).sub_const _).sub_const _).sub ((normalizedTail_contDiff d).diff eta).hasDerivAt).sub ((energyShift_contDiff d w.smooth).diff eta).hasDerivAt]
    norm_num
    grw [abs_sub, abs_sub, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg $ add_nonneg hc0 h1, hq2, hq4]
    linarith
  all_goals
    unfold constantTerm PulseAmplitude.constantTerm pulseEnergyDebt
    linarith [abs_le.mp hS.1, abs_le.mp hT.1, mul_nonneg (add_nonneg hc0 h1) $ sq_nonneg $ parameterPolynomial eta, exp_pos $ -26, mul_le_mul_of_nonneg_left (sq_le_sq.2 $ hq2.trans_eq abs_two.symm) $ add_nonneg hc0 h1, exp_neg_ten_le, exp_monotone $ show (-26 : ℝ) ≤ -10 by norm_num]
theorem amplitude_spec :
    ∀ eta, eta ^ 2 ≤ 1 →
      9 / 10 < amplitude d w eta ∧ amplitude d w eta < 6 / 5 ∧
      totalEnergy d w (amplitude d w eta) eta = 0 ∧
      |deriv (amplitude d w) eta| ≤ 128 * combinedScale d K := by
  have hc := w.smooth
  intro eta heta
  have h := numerical_coefficient_bounds w hK hsmall hwait hscale eta heta
  simp [abs_le] at h
  have : 0 < amplitude d w eta := div_pos (by linarith [lt_sqrt_of_sq_lt $ discriminant_pos d w eta]) $ by linarith
  have hneg : constantTerm d w eta < -(1 / 5) := by linarith
  have := amplitude_energy_equation d w eta hneg
  have hr : amplitude d w eta < 6 / 5 := by nlinarith
  use by nlinarith, hr, amplitude_totalEnergy_zero d w eta hneg
  have : 3⁻¹ ≤ 2 * quadraticCoefficient d * amplitude d w eta + linearTerm d eta := by
    nlinarith
  have hA := ((amplitude_contDiff d hc).diff eta).hasDerivAt
  have := ((((hA.pow 2).const_mul _).add $ ((by
    unfold linearTerm parameterPolynomial
    fun_prop : Differentiable ℝ (linearTerm d)) eta).hasDerivAt.mul hA).add ((constantTerm_contDiff d hc).diff eta).hasDerivAt).unique $ (hasDerivAt_const eta 0).congr_of_eventuallyEq $ by
    filter_upwards [(isOpen_lt (constantTerm_contDiff d hc).continuous continuous_const).mem_nhds hneg] with t ht
    exact amplitude_energy_equation d w t ht
  norm_num at this
  rw [abs_le]
  constructor
  all_goals nlinarith
end CorrectedPulseAmplitude
-- === NavierStokes.PulseLag ===
namespace PulseLag
open Eventually LocalizedMomentRepair
variable {f : Rfn} (β y t : ℝ)
def kernel := exp $ -β * (y - t)
def convolution β (f : Rfn) y :=
  ∫ t in 0..y, kernel β y t * f t
def lag β m0 (f : Rfn) y :=
  m0 * exp (-β * y) + convolution β f y
section
variable {β M y : ℝ} (hbq : 0 < β) (hM : 0 ≤ M) (hy : 0 ≤ y)
include hbq hM hy
theorem convolution_abs_le (hbound : ∀ t ∈ Icc 0 y, |f t| ≤ M) :
    |convolution β f y| ≤ M / β := by
  have h2 := intervalIntegral_pow_mul_exp_neg_le (k := 0) hy hbq
  refine le_trans (norm_integral_le_of_norm_le (E := ℝ) hy (g := fun t ↦ M * exp (-(β * (y - t)))) (of_forall fun t ht ↦ by
      simp [kernel, mul_comm M]
      gcongr
      exact hbound t $ Ioc_subset_Icc_self ht) ?_) ?_
  apply intervalIntegrable
  fun_prop
  rw [intervalIntegral.integral_const_mul, integral_comp_sub_left $ fun s ↦ exp $ -(β * s)]
  simp at h2 ⊢
  rw [div_eq_mul_inv]
  nlinarith
theorem lag_second_order_error (hf : Sm f) (hz : ∀ t ≤ 0, f t = 0)
    (hbound : ∀ t ∈ Icc 0 y, |iteratedDeriv 2 f t| ≤ M) :
    |convolution β f y - (f y / β - deriv f y / β ^ 2)| ≤ M / β ^ 3 := by
  change ℝ → ℝ at f
  have := hf.continuous_iteratedDeriv 2 $ nat_le_infty 2
  suffices |convolution β (iteratedDeriv 2 f) y / β ^ 2| ≤ M / β ^ 3 by
    convert this using 2
    have he := integral_eq_sub_of_hasDerivAt (fun t _ ↦ show HasDerivAt _ (kernel β y t * f t - kernel β y t * iteratedDeriv 2 f t / β ^ 2) t by
      convert! (((hasDerivAt_id' t).const_sub y).const_mul $ -β).exp.fun_mul ((hf.diff t).hasDerivAt.div_const β |>.fun_sub
        (((contDiff_infty_iff_deriv.1 hf).2.diff t).hasDerivAt.div_const $ β ^ 2)) using 1
      unfold kernel
      simp [iteratedDeriv_succ]
      grind) $ intervalIntegrable (by
        unfold kernel
        fun_prop) 0 y
    rw [intervalIntegral.integral_sub ?_ ?_, intervalIntegral.integral_div] at he
    simp only [kernel, sub_self, mul_zero, exp_zero, hz 0 le_rfl, ((hasDerivWithinAt_const 0 (Iic 0) 0).congr hz $ hz 0 le_rfl).deriv_eq_zero $ uniqueDiffOn_Iic 0 0 self_mem_Iic, zero_div] at he
    unfold convolution kernel
    linarith
    all_goals
      apply intervalIntegrable
      unfold kernel
      fun_prop
  grw [abs_div, abs_sq, convolution_abs_le hbq hM hy hbound]
  field_simp
  rfl
end
open OutgoingSchedule OutgoingPulseBounds PulseAmplitude Parameters
variable (c : Parameters) (hwait : wait c = 60 * log (1 / lam c)) (hsmall : lam c ≤ 1 / 120)
def decay := 1 / 2 - lam c
theorem decay_pos : 0 < decay c := by grind [decay, lam_lt]
def mainSecondBound := 1 + choose
  (smooth_compact_derivative_bound mainPulse_contDiff mainPulse_hasCompactSupport 2)

def forcing q A y :=
  A * mainPulse (lam c * y) + affineProfile c q A y
theorem forcing_contDiff q A : Sm $ forcing c q A := by
  have := affineProfile_contDiff c
  unfold forcing Sm
  fun_prop
theorem forcing_eq_pulseRatio amp eta y :
    forcing c (parameterPolynomial eta) (amp eta) y = pulseRatio c amp (y, eta) := by
  rw [pulseRatio, correction_log_eq_affineProfile]
  rfl
theorem forcing_jet_formula q A k y :
    iteratedDeriv k (forcing c q A) y =
      A * lam c ^ k * iteratedDeriv k mainPulse (lam c * y) +
        iteratedDeriv k (affineProfile c q A) y := by
  have h := mainPulse_contDiff.of_le $ nat_le_infty k
  unfold forcing
  rw [iteratedDeriv_fun_add ?_ ((affineProfile_contDiff c q A).of_le $ nat_le_infty k).contDiffAt, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul h]
  ring
  fun_prop
def forcingBound P m := mainSecondBound + 64 * correctionJetBound P m 2
def affineLag q A y :=
  lag (decay c) (prefixCoefficient c 0 * q) (forcing c q A) y
def lagBound P m := 16 * forcingBound P m
variable (amp : Rfn) (eta : ℝ)
def normalizedLag eta y :=
  massMoment c amp eta (pulseStart c + y) /
    (exp (pulseStart c + y) *
      angular c.P c.dropLength c.lam (pulseStart c + y, eta))
theorem normalizedLag_eq_affineLag {y} (hy : 0 ≤ y) :
    normalizedLag c amp eta y = affineLag c (parameterPolynomial eta) (amp eta) y := by
  have := momentScale_pos c 0
  rw [normalizedLag, show massMoment c amp eta (pulseStart c + y) = massMoment c amp eta c.pulseStart +
      momentScale c 0 * shape eta *
        ∫ t in 0..y, exp (decay c * t) * forcing c (parameterPolynomial eta) (amp eta) t by
      have := (axial_radial_contDiff c amp eta).continuous
      have hshift := integral_comp_add_left (a := 0) (b := y) (fun t ↦ exp t * axial c amp (t, eta)) c.pulseStart
      simp at hshift
      unfold massMoment
      rw [← integral_add_adjacent_intervals (intervalIntegrable (by fun_prop) 0 c.pulseStart) ?_, ← add_assoc, ← hshift, ← intervalIntegral.integral_const_mul]
      congr 1
      apply integral_congr
      intro t ht
      have h := @mass_integrand_pulse (pulseStart c + t) c amp eta $ by simp_all
      rw [add_sub_cancel_left, radialPulse_exp, ← forcing_eq_pulseRatio, show exponents c 0 + 1 = decay c by
        unfold exponents decay
        norm_num
        ring] at h
      simpa
      apply intervalIntegrable
      fun_prop, show exp (pulseStart c + y) * angular c.P c.dropLength c.lam (pulseStart c + y, eta) = momentScale c 0 * shape eta * exp (decay c * y) by
        rw [angular_pulse c eta $ by linarith, exp_add, show decay c * y = y + -(1 / 2 + lam c) * y by
          unfold decay
          ring, exp_add]
        unfold momentScale
        simp
        ring, massMoment_at_pulseStart,
    affineLag, lag, convolution]
  unfold prefixCoefficient parameterPolynomial shape kernel
  simp [mul_sub, exp_neg, mul_assoc, exp_add]
  field_simp
theorem forcing_jet_decomposition q A k y :
    iteratedDeriv k (forcing c q A) y =
      q * iteratedDeriv k (forcing c 1 0) y + A * iteratedDeriv k (forcing c 0 1) y := by
  simp [forcing_jet_formula, affineProfile_jet_formula, affineCoefficients, coefficients, Matrix.mulVec, affineDebt]
  ring
theorem affineLag_decomposition y :
    affineLag c q A y = q * affineLag c 1 0 y + A * affineLag c 0 1 y := by
  have := forcing_contDiff c
  have h := forcing_jet_decomposition c q A 0
  simp at h
  unfold affineLag lag convolution
  simp [h, mul_add, mul_left_comm $ kernel ..]
  rw [intervalIntegral.integral_add ?_ ?_, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring
  all_goals
    apply intervalIntegrable
    unfold kernel
    fun_prop
def scaledPulse amp eta z :=
  pulseRatio c amp (z / lam c, eta)
theorem scaledPulse_deriv amp eta y :
    lam c * deriv (scaledPulse c amp eta) (lam c * y) =
      deriv (fun t ↦ pulseRatio c amp (t, eta)) y := by
  unfold scaledPulse
  simp [div_eq_inv_mul, deriv_comp_mul_left c.lam⁻¹ $ fun t ↦ pulseRatio c amp (t, eta), c.lam_pos.ne']
def fullError amp eta y :=
  normalizedLag c amp eta y - (pulseRatio c amp (y, eta) / decay c -
    lam c * deriv (scaledPulse c amp eta) (lam c * y) / decay c ^ 2)
def fullLagBound P m := 5 * lagBound P m + 4 * prefixBound P m 0
include hwait
theorem initial_memory_bound {y} q (hy : 0 ≤ y) :
    |prefixCoefficient c 0 * q * exp (-decay c * y)| ≤
      prefixBound c.P c.m 0 * abs q * lam c ^ 2 := by
  have := prefixBound_pos c.P_pos c.m 0
  have := prefixCoefficient_nonneg c 0
  grw [abs_mul, abs_mul, abs_of_nonneg this, abs_exp, exp_le_one_iff.mpr $ by nlinarith [decay_pos c], show prefixCoefficient c 0 ≤ prefixBound c.P c.m 0 * lam c ^ 2 by
    grw [prefixCoefficient_decay c 0, ← exp_log_inverse_nat c.lam_pos]
    gcongr
    nlinarith [beta_bounds c 0, log_inverse_nonneg c]]
  linarith
include hsmall
theorem fullError_bounds_of_amplitude_bounds {amp eta} (heta : abs eta ≤ 1) (hamp : |amp eta| ≤ 6 / 5) {y} (hy : 0 ≤ y) :
    |fullError c amp eta y| ≤ fullLagBound c.P c.m * lam c ^ 2 := by
  have hq := parameterPolynomial_bound heta
  set S := |parameterPolynomial eta| + |amp eta|
  have : 0 < forcingBound c.P c.m := by
    unfold forcingBound mainSecondBound
    grind [correctionJetBound_pos c.P_pos c.m 2]
  have hM : 0 ≤ forcingBound c.P c.m * S * lam c ^ 2 := by positivity
  have : _ ≤ lagBound c.P c.m * S * lam c ^ 2 := le_trans (lag_second_order_error (decay_pos c) hM hy (forcing_contDiff c _ _) (fun t ht ↦ by
    rw [forcing, mainPulse_zero_left $ mul_nonpos_of_nonneg_of_nonpos c.lam_pos.le ht, ← correction_log_eq_affineProfile c eta amp t, correction_zero_of_outside _ _ _ _ fun i hi ↦ by linarith [one_lt_lower c i, hi.1, exp_le_one_iff.mpr ht]]
    ring)
    (fun t _ ↦ by
        grw [forcing_jet_formula, abs_add_le, abs_mul, abs_mul, abs_sq, show |amp eta| ≤ S by simp [S], affineProfile_jet_bound c hsmall, show |iteratedDeriv 2 mainPulse (lam c * t)| ≤ mainSecondBound by grind [mainSecondBound]]
        unfold forcingBound
        linarith)) $ (div_le_iff₀ $ pow_pos (decay_pos c) 3).mpr $ by
    unfold lagBound
    nlinarith [pow_le_pow_left₀ (by norm_num) (show 2 / 5 ≤ decay c by grind [decay]) 3]
  unfold fullError fullLagBound
  rw [normalizedLag_eq_affineLag c amp eta hy, affineLag, lag, scaledPulse_deriv, ← funext (forcing_eq_pulseRatio c amp eta ·), ← forcing_eq_pulseRatio]
  grind [abs_le.mp $ initial_memory_bound c hwait (parameterPolynomial eta) hy, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hq hamp) $ show 0 ≤ lagBound c.P c.m by
    unfold lagBound
    positivity) $ sq_nonneg c.lam, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq $ le_of_lt $ prefixBound_pos c.P_pos c.m 0) $ sq_nonneg c.lam]
end PulseLag
-- === NavierStokes.SchedulePressure ===
namespace SchedulePressure
open OutgoingSchedule TailEnergyBounds
variable {y : ℝ} (hy : y ≤ 0)
def clockWeight y := finalAngular d (y, 0) ^ 2
def shapeExponent y :=
  1 - sigma ((y - d.endpoint) / flattenLength)
def axisPressure η :=
  -(1 / 2) * ∫ y, finalAngular d (y, η) ^ 2
theorem endpoint_pos : 0 < Parameters.endpoint d := PulseAmplitude.coreEndpoint_pos _
section
include hy
theorem clockWeight_ideal :
    clockWeight d y = d.P ^ 2 * exp (1 / 5 * y) := by
  rw [clockWeight, finalAngular_before d 0 $ le_trans hy $ le_of_lt $ endpoint_pos d, angular_ideal d.dropLength_pos hy, mul_pow, ← exp_nat_mul]
  unfold shape
  ring_nf
theorem shapeExponent_ideal :
    shapeExponent d y = 1 := by
        simp [shapeExponent, sigma_zero $ div_nonpos_of_nonpos_of_nonneg (sub_nonpos_of_le $ le_trans hy $ le_of_lt $ endpoint_pos d) flattenLength_pos.le]
end
theorem angular_square_factorization y η :
    finalAngular d (y, η) ^ 2 =
      clockWeight d y * kernel (shapeExponent d y) η := by
  unfold clockWeight kernel shapeExponent finalAngular flattened angular flattenFactor
  simp [shape_eq_exp, logShape, mul_pow, ← exp_nat_mul]
  ring_nf
  simp [exp_add, exp_sub, exp_neg]
  ring
theorem admissible :
    Admissible (clockWeight d) (shapeExponent d) 1 :=
  ⟨by
    have hc : Continuous $ clockWeight d := by
      unfold clockWeight
      fun_prop
    rw [← integrableOn_univ, ← Iic_union_Ioi, ← Iic_union_Ioc_eq_Iic $ le_of_lt $ endpoint_pos d]
    exact ((IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic (by norm_num) 0).const_mul _) (fun y hy ↦ (clockWeight_ideal d hy).symm) measurableSet_Iic).union hc.integrableOn_Ioc).union $ (energyDensity_integrable_postPulse d 0).mono' hc.aestronglyMeasurable $ ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ le_of_eq_of_le (abs_sq _) $ le_mul_of_one_le_left (sq_nonneg _) $ one_le_exp $ le_trans (endpoint_pos d).le hy.le, fun y ↦ sq_nonneg _, measurable $ by
    unfold shapeExponent
    fun_prop, fun y ↦ sub_nonneg_of_le $ sigma_le_one _, fun y ↦ sub_le_self _ $ sigma_nonneg _⟩
theorem axisPressure_eq :
    axisPressure d = pressure (clockWeight d) (shapeExponent d) := by
  funext η
  unfold axisPressure pressure
  simp_rw [angular_square_factorization]
theorem angular_square_integrable η :
    Integrable fun y ↦ finalAngular d (y, η) ^ 2 := by
  simp_rw [angular_square_factorization]
  exact integrable_kernel (admissible d) η
theorem axisPressure_contDiff : Sm $ axisPressure d :=
  axisPressure_eq d ▸ pressure_contDiff (admissible d)
end SchedulePressure
-- === NavierStokes.FuturePressureBounds ===
namespace FuturePressureBounds
open OutgoingSchedule SchedulePressure UniformAngularReset TailEnergyBounds Eventually TailData
variable (y eta : ℝ)
def envelopeConstant := 5 * exp (6 / 5)
theorem envelopeConstant_pos : 0 < envelopeConstant := by
  unfold envelopeConstant
  positivity
def Pi :=
  -(1 / 2) * ∫ t in Ioi y, finalAngular d (t, eta) ^ 2
theorem futureMass_eq (h : Rfn) :
    (∫ t in Ioi y, h t * finalAngular d (t, eta) ^ 2) =
      ∫ t, (Ioi y).indicator (clockWeight d) t * h t * kernel (shapeExponent d t) eta := by
  rw [← integral_indicator measurableSet_Ioi]
  congr 1 with t
  simp [indicator, angular_square_factorization]
  ring
section
variable {y eta} (hy : 0 ≤ y) (heta : abs eta ≤ 1)
include hy heta
theorem future_square_integral_le :
    (∫ t in Ioi y, finalAngular d (t, eta) ^ 2) ≤
      envelopeConstant * finalAngular d (y, eta) ^ 2 := by
  grw [setIntegral_mono_on (angular_square_integrable d eta).integrableOn ((integrableOn_shift_exp (a := 4 / 5) (by norm_num) y).const_mul $ finalAngular d (y, eta) ^ 2 * exp (6 / 5))
    measurableSet_Ioi fun t ht ↦ by
    let L y := logAmplitude d.dropLength d.lam y + sigma ((y - d.endpoint) / flattenLength) * (logShape eta - log 2) + releaseAdjustment d (y - releaseStart d) + log (tailShape d $ y - tailStart d)
    have hd y : HasDerivAt L _ y := (((primitive_hasDerivAt (slope_sub_continuous _ _) y).add $ ((sigma_contDiff.diff _).hasDerivAt.comp y $ ((hasDerivAt_id y).sub_const _).div_const _).mul_const _).add (primitive_hasDerivAt (releaseSlope_add_continuous d) _).comp_sub_const).add $ (HasDerivAt.comp_sub_const y _ $ tailShape_hasDerivAt d _).log (tailShape_pos d ).ne'
    have hb y : deriv L y ≤ 5⁻¹ ∧ (1 ≤ y → deriv L y ≤ -2 / 5) := by
      rw [(hd y).deriv]
      unfold OutgoingSchedule.slope
      grind [sigma_nonneg, sigma_one, d.lam_lt, flatteningSlope_bounds d y eta $ (sq_le_one_iff_abs_le_one eta).2 heta, flatteningSlope, releaseSlope_bounds d $ y - releaseStart d, tail_taper_log_derivative d $ y - tailStart d, mul_nonneg d.lam_nonneg $ sigma_nonneg $ y - (d.dropLength + 1)]
    choose hb hb' using hb
    have hD : Differentiable ℝ L := fun z ↦ (hd z).differentiableAt
    have h1 := image_sub_le_mul_sub_of_deriv_le hD hb
    have h2 := (convex_Ici 1).image_sub_le_mul_sub_of_deriv_le hD.continuous.continuousOn hD.differentiableOn fun z hz ↦ hb' z $ interior_subset hz
    have hc y : finalAngular d (y, eta) = d.P * shape eta / (1 - rho d) * exp (L y) := by
      unfold finalAngular flattened angular radialAmplitude flattenFactor
      simp [L, exp_add, exp_log $ tailShape_pos d]
      ring
    simp [hc, mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add]
    gcongr
    rcases le_total y 1 with hy1 | hy1
    rcases le_total t 1 with ht1 | ht1
    linarith [h1 ht.le]
    linarith [h1 hy1, h2 1 self_mem_Ici t ht1 ht1]
    linarith [h2 y hy1 t (le_trans hy1 ht.le) ht.le]]
  rw [integral_const_mul, integral_shift_exp $ by norm_num]
  unfold envelopeConstant
  ring_nf
  gcongr
  norm_num
theorem Pi_deriv_abs_le :
    |deriv (Pi d y) eta| ≤
      2 * envelopeConstant * abs eta * finalAngular d (y, eta) ^ 2 := by
  have hn t := mul_nonneg ((admissible d).exponent_nonneg t) $ sq_nonneg $ finalAngular d (t, eta)
  have h0 := setIntegral_nonneg (μ := volume) measurableSet_Ioi fun t (_ : t ∈ Ioi y) ↦ hn t
  grw [((hasDerivAt_pressure { admissible d with integrable := (admissible d).1.indicator measurableSet_Ioi, nonneg := indicator_nonneg fun _ _ ↦ sq_nonneg _ } eta).congr_of_eventuallyEq $ of_forall fun q ↦ by simpa [Pi, pressure] using futureMass_eq d y q 1).deriv, ← futureMass_eq d y eta $ shapeExponent d, abs_mul, abs_of_nonneg h0, show |2 * eta / (1 + eta ^ 2)| ≤ 2 * abs eta by
    rw [abs_div, abs_of_pos $ add_pos_of_pos_of_nonneg one_pos $ sq_nonneg eta]
    norm_num
    bound, integral_mono_of_nonneg (of_forall hn) (angular_square_integrable d eta).integrableOn $ of_forall fun t ↦ mul_le_of_le_one_left (sq_nonneg _) $ (admissible d).exponent_le t, future_square_integral_le d hy heta]
  linarith
end
theorem Pi_increment a y eta :
    Pi d y eta = Pi d a eta + 1 / 2 * ∫ t in a..y, finalAngular d (t, eta) ^ 2 := by
  have hi := angular_square_integrable d eta
  unfold Pi
  rw [← integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn]
  ring
theorem corrected_square_integrable {d K} (w : ResetWitness d K) eta :
    Integrable fun t ↦ correctedAngular d w (t, eta) ^ 2 := by
  apply ((angular_square_integrable d eta).const_mul $ 9 / 4).mono'
    $ by
      have := correctedAngular_contDiff d w.smooth
      fun_prop
  filter_upwards with t
  simp [correctedAngular, mul_pow]
  rw [mul_comm]
  gcongr
  nlinarith [abs_le.mp (w.small_jets eta $ t - correctionCenter d).1]
end FuturePressureBounds
end
end NavierStokes
end
