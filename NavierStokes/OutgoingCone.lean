import NavierStokes.OutgoingEntranceCone
import NavierStokes.RenormalizedHeatMoment

/-!
# The outgoing profile cone

Corrected pressure and energy slopes on the pulse schedule, shaped waits, pulse and tail cones,
and the assembly of an ordered outgoing profile cone.
-/

noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Filter MeasureTheory Set Real AngularMomentReset Classical ConeAlgebra Eventually OutgoingPulseBounds OutgoingSchedule Parameters OutgoingTail UniformAngularReset FuturePressureBounds ResetEnergyBounds SchedulePressure TailEnergyBounds TailData CorrectedPulseAmplitude ReleaseMoments EventuallyEq
open OutgoingEntranceCone hiding shape_hasDerivAt
open intervalIntegral hiding integral_const_mul
open OutgoingHistories hiding energyDensity angularSource
open PulseAmplitude hiding energyIntegrand
private abbrev ϰ (f : ℝ → ℝ → α) c := f (P c) (m c)
variable {d} (w : ResetWitness d K) {Amp : Rfn} (ha : Sm Amp) {eta : ℝ} (heta : abs eta ≤ 1) (hK28 : K * lam d ^ 28 ≤ 1 / 4)

theorem oc_nn (h : abs a ≤ (b : ℝ)) : 0 ≤ b := le_trans (abs_nonneg _) h
def Waits d := wait d = 60 * log (1 / lam d)
variable (hwt : Waits d) (hh1 : h d ≤ 1 / 100)
-- === NavierStokes.CorrectedPressureBounds ===
namespace CorrectedPressureBounds

def correctedConstant := 60 * envelopeConstant
theorem correctedConstant_pos : 0 < correctedConstant := by
  unfold correctedConstant envelopeConstant
  positivity
section
variable (eta y : ℝ)
abbrev resetFactor :=
  1 + relative (w eta) (y - correctionCenter d)
def correctedFlatSlope := flatteningSlope d y eta + deriv (relative $ w eta) (y - correctionCenter d) / resetFactor w eta y
def correctedEtaSlope := etaRate d eta y + relative (deriv w eta) (y - correctionCenter d) / resetFactor w eta y
theorem resetFactor_ge_half :
    1 / 2 ≤ resetFactor w eta y := by
  grind [(w.small_jets eta $ y - correctionCenter d).1]
theorem correctedEta_hasDerivAt :
    HasDerivAt (fun q ↦ E w (y, q))
      (E w (y, eta) * correctedEtaSlope w eta y) eta := by
  have := resetFactor_ge_half w eta y
  convert! ((finalAngular_hasDerivAt_eta d eta y).mul $ (relative_coeff_hasDerivAt w.smooth eta $ y - correctionCenter d).const_add 1) using 1
  unfold E correctedAngular correctedEtaSlope at *
  grind
def resetJetConstant := choose relative_first_jet_bound
theorem reset_ratio_bounds :
    |correctedFlatSlope w eta y - flatteningSlope d y eta| ≤ 2 * resetJetConstant * K * lam d ^ 28 ∧
      |correctedEtaSlope w eta y - etaRate d eta y| ≤ 4 * K * lam d ^ 28 := by
  unfold resetJetConstant
  choose h0 h1 using choose_spec relative_first_jet_bound
  have hr := resetFactor_ge_half w eta y
  have hs := coefficient_scale_nonneg w
  have := le_trans (h1 (w eta) $ y - correctionCenter d).2 $ mul_le_mul_of_nonneg_left (w.coefficient_bound eta) h0
  have hden := lt_of_lt_of_le one_half_pos hr
  unfold correctedFlatSlope correctedEtaSlope
  simp [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  constructor
  all_goals nlinarith [mul_nonneg h0 hs, relative_eta_bound w eta $ y - correctionCenter d]

end
theorem corrected_square_comparison p :
    finalAngular d p ^ 2 ≤ 4 * correctedAngular d w p ^ 2 ∧
      correctedAngular d w p ^ 2 ≤ 9 / 4 * finalAngular d p ^ 2 := by
  let e0 := resetFactor w p.2 p.1
  have : 1 / 4 ≤ e0 ^ 2 ∧
      e0 ^ 2 ≤ 9 / 4 := by
    constructor
    all_goals nlinarith [abs_le.mp (w.small_jets p.2 $ p.1 - correctionCenter d).1]
  unfold correctedAngular
  constructor
  all_goals nlinarith
include heta hK28 in
theorem corrected_bounds_of_small (hy : 0 ≤ y) (hy' : y ≤ releaseStart d) :
    let p := (y, eta); |Pi w p / E w p ^ 2| ≤ correctedConstant ∧
    |dEta (Pi w) p / E w p ^ 2| ≤ correctedConstant := by
  simp [abs_div, div_le_iff₀ $ sq_pos_of_pos $ E_pos w (y, eta)]
  rw [Pi_eq_future_integral, E, correctedConstant]
  have := envelopeConstant_pos
  have := future_square_integral_le d hy heta
  have := (corrected_square_comparison w (y, eta)).1
  constructor
  rw [abs_mul, abs_of_nonneg $ integral_nonneg fun _ ↦ sq_nonneg _]
  nlinarith [le_of_le_of_eq (setIntegral_mono (s := Ioi y) (corrected_square_integrable w eta).integrableOn ((angular_square_integrable d eta).const_mul $ 9 / 4).integrableOn fun t ↦ (corrected_square_comparison w _).2) $ integral_const_mul _ _]
  have hG := pressureWeight_smooth w
  have hpt t : ‖dEta (pressureWeight w) (t, eta)‖ ≤ 5 * finalAngular d (t, eta) ^ 2 := by
    have := (corrected_square_comparison w (t, eta)).2
    have := etaRate_bound d eta t
    have := (reset_ratio_bounds w eta t).2
    rw [norm_eq_abs, (dEta_hasDerivAt hG (t, eta)).unique $ ((correctedEta_hasDerivAt w eta t).pow 2).div_const 2]
    unfold E
    rw [abs_le] at *
    constructor
    all_goals nlinarith
  have hI := integral_eq_sub_of_hasDerivAt (f := fun t ↦ dEta (Pi w) (t, eta)) (fun t _ ↦ dEta_prefix_hasDerivAt ((axisPressure_contDiff d).add $ contDiff_const.mul $ shape_contDiff.pow 2) hG (t, eta)) $ (by fun_prop : Continuous _).intervalIntegrable y d.releaseStart
  rw [dEta_eq_deriv $ Pi_smooth w, funext fun q ↦ (Pi_eq_future_integral w _ q).trans $ congrArg _ $ setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [E, corrected_eq_release d q ht.le], deriv_const, zero_sub] at hI
  have : |dEta (Pi w) (y, eta)| ≤ 5 * ∫ t in Ioi y, finalAngular d (t, eta) ^ 2 := by
    rw [← abs_neg, ← hI]
    apply le_trans $ norm_integral_le_of_norm_le hy' (ae_of_all _ fun t _ ↦ hpt t) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, integral_of_le hy']
    gcongr
    exact ae_of_all _ fun _ ↦ sq_nonneg _
    exact (angular_square_integrable d eta).integrableOn
    exact Ioc_subset_Ioi_self
  nlinarith
end CorrectedPressureBounds
open CorrectedPressureBounds

-- === NavierStokes.PulseEnergyHistory ===

-- === NavierStokes.ShapedWaitBounds ===
namespace PulseCone
section
open NaturalAxisData
variable {t : ℝ} (c : Parameters)
section
variable (h η : ℝ) (ht : 0 ≤ t)
abbrev equilibrium :=
  (lam c - h + D h * η * shapeGradient η) / (1 - lam c)
def holdCoefficient :=
  L h η * averagedDrop c c.holdStart
abbrev holdSource t :=
  lam c - h + D h * η * shapeGradient η - lam c * holdCoefficient c h η * exp (-t)
abbrev holdFormula t :=
  equilibrium c h η +
    (angularLag c h η c.holdStart - equilibrium c h η - holdCoefficient c h η) *
      exp (-(1 - lam c) * t) + holdCoefficient c h η * exp (-t)
variable {c h η}
theorem holdFormula_eq_linearLag t :
    holdFormula c h η t =
      linearLag (fun _ ↦ 1 - lam c) (holdSource c h η) (angularLag c h η c.holdStart) t := by
  apply linearLag_eq_of_solution _ continuous_const $ by fun_prop
  simp [holdFormula]
  ring
  intro u _
  convert! ((((hasDerivAt_const_mul _).exp.const_mul _).const_add _).fun_add $ (hasDerivAt_id u).fun_neg.exp.const_mul _) using 1
  grind [lam_lt c]
include ht
theorem dropCoefficient_hold :
    dropCoefficient c.m (holdStart c + t) = 0 := by
  apply dropCoefficient_late c.m_pos
  unfold holdStart dropLength
  linarith
theorem dropCoefficient_deriv_hold : deriv (dropCoefficient c.m) (holdStart c + t) = 0 :=
  dropCoefficient_deriv_late c.m_pos $ by unfold holdStart dropLength
                                          linarith
theorem angularSource_hold :
    angularSource c h η (holdStart c + t) = holdSource c h η t := by
  unfold angularSource transportW holdSource holdCoefficient
  rw [dropCoefficient_hold ht, show averagedDrop c _ = exp _ * averagedDrop c _ by
      have := historyAverage_late (dropCoefficient_contDiff c.m_pos).continuous
        (b0 := 4) (y := holdStart c + t) (by linarith)
        $ fun u hu ↦ by
          apply dropCoefficient_late c.m_pos
          unfold holdStart dropLength at hu
          linarith
      aesop,
    slope_hold c.dropLength_pos $ by bound]
  ring
theorem angularLag_hold_formula :
    angularLag c h η (holdStart c + t) = holdFormula c h η t := by
  rw [holdFormula_eq_linearLag]
  apply linearLag_eq_of_solution (angularLag c h η $ holdStart c + ·) continuous_const $ by fun_prop
  simp
  intro u hu
  have hu0 := (uIcc_of_le ht ▸ hu).1
  have hd := (linearLag_hasDerivAt (angularRate_contDiff c)
    (angularSource_contDiff c h η) (idealAngularLag h η) $ holdStart c + u).comp_const_add _ _
  simp [angularSource_hold hu0, show angularRate c (holdStart c + u) = 1 - _ by
      unfold angularRate
      rw [slope_hold c.dropLength_pos $ by bound]
      ring] at hd
  simpa
end
def holdFloor m := coneFloor * exp (-entranceTime m)
theorem holdFloor_bounds : let f := holdFloor c.m; 0 < f ∧ f ≤ coneFloor ∧ f ≤ 1 / 4 ∧ f = coneFloor * exp (-holdStart c) := by
  have := exp_le_one_iff.mpr $ neg_nonpos_of_nonneg c.holdStart_pos.le
  rw [holdStart_eq_entranceTime] at this ⊢
  have : exp (-3 / 5) ≤ 1 := by norm_num
  have := exp_pos $ -3 / 5
  unfold holdFloor coneFloor
  and_intros
  positivity
  nlinarith
  nlinarith
  ring
def initialAxialBound P m :=
  64 + (3 + 4 * pressureBound) * energyEnvelope P (entranceTime m)
def axialWaitConstant P m :=
  initialAxialBound P m / (P * exp (-entranceTime m) / 2) + pressureSourceBound * (P * exp (entranceTime m))
include ha hh1 heta
include hwt in
theorem canonical_Qs_pulseStart_power_error :
    |Qs w Amp (pulseStart d, eta) - equilibrium d d.h eta| ≤ 15 * lam d ^ 2 + 4 * lam d ^ 2 := by
  have := lam_lt d
  have hr : 0 < 1 - lam d := by linarith
  have ht : 0 ≤ wait d := by linarith [wait_gt d]
  have hH := le_of_lt $ holdStart_pos d
  have : |angularLag d d.h eta (holdStart d)| ≤ 10 := by
    have hS y (hy : 0 ≤ y) : |angularSource d d.h eta y| ≤ 8 := by
      have hr := angularRate_bounds d y
      have hk := dropCoefficient_bounds d.m y
      unfold angularRate at hr
      unfold angularSource D NaturalAxisData.d
      rw [abs_le]
      constructor
      all_goals nlinarith [d.h_nonneg, mul_nonneg hk.1 $ sq_nonneg eta, transportW_bounds d d.h_nonneg hh1 hy heta, eta_shapeGradient_bounds heta]
    have := angularSource_ideal d d.h eta le_rfl ▸ hS 0 le_rfl
    have := angularRate_bounds d
    have hb := angularSource_contDiff d d.h eta
    have hl := linearLag_lower_barrier (angularRate_contDiff d) hb.fun_neg (-idealAngularLag d.h eta) (-10) 0 hH (by grind [idealAngularLag]) $ by grind
    have    := linearLag_lower_barrier (angularRate_contDiff d) hb (idealAngularLag d.h eta) (-10) 0 hH (by grind [idealAngularLag]) $ by grind
    unfold angularLag linearLag primitive at *
    simp at hl
    grind
  rw [Qs_eq_lag w ha le_rfl, pulseStart, angularLag_hold_formula ht, holdFormula, add_assoc, add_sub_cancel_left]
  have : |holdCoefficient d d.h eta| ≤ 4 := by
    unfold holdCoefficient
    rw [abs_le]
    constructor
    all_goals nlinarith [natural_L_bounds d.h_nonneg hh1 heta, averagedDrop_bounds d hH]
  set q := equilibrium _ _ eta
  have : abs q ≤ 1 := by
    refine abs_le.mpr ⟨(le_div_iff₀ hr).mpr ?_, (div_le_iff₀ hr).mpr ?_⟩
    all_goals unfold D
              nlinarith [h_pos d, eta_shapeGradient_bounds heta]
  have : exp (-(1 - lam d) * wait d) ≤ lam d ^ 2 := by
    rw [← exp_log_inverse_nat d.lam_pos 2, hwt, exp_le_exp]
    nlinarith [log_inverse_nonneg d]
  grw [abs_add_le]
  simp only [abs_mul, abs_exp]
  gcongr
  grind
  exact le_trans (exp_le_exp_of_le $ by nlinarith [mul_nonneg d.lam_nonneg ht]) this
theorem canonical_Ns_hold_ratio_bound (ht : 0 ≤ t) (hpulse : holdStart d + t ≤ pulseStart d) :
    |Ns w Amp (holdStart d + t, eta) /
      E w (holdStart d + t, eta)| ≤
      ϰ axialWaitConstant d * abs eta * (1 + t) * (exp (lam d * t / 2) * exp (-(1 - lam d) * t / 2)) := by
  have hpe := le_trans hpulse $ pulseStart_le_endpoint _
  have hH := le_of_lt $ holdStart_pos d
  have hP := P_pos d
  rw [canonical_Ns_before w ha hpulse, E_before w eta hpe, abs_div, abs_of_pos $ angular_pos hP, div_le_iff₀ $ angular_pos hP]
  have hC := pressureSourceBound_pos
  let E0 := angular d.P d.dropLength d.lam (holdStart d, eta)
  have hE0 : 0 < E0 := angular_pos hP
  have hag u (hu : 0 ≤ u) : angular d.P d.dropLength d.lam (holdStart d + u, eta) = E0 * exp (-(1 / 2 + lam d) * u) := by
    unfold E0 angular
    rw [radialAmplitude_hold d.dropLength_pos (a := holdStart d) le_rfl $ by linarith]
    ring
  have hG := le_trans (abs_sub_abs_le_abs_sub _ _) $ norm_image_sub_le_of_norm_deriv_le_segment' (C := pressureSourceBound * abs eta * E0 ^ 2) (fun u hu ↦ ((hasDerivAt_exp u).mul $ (axialLag_hasDerivAt d _ eta).comp_const_add (holdStart d) u).hasDerivWithinAt) (fun u hu ↦ by
    have : |pressureAxialSource d (holdStart d + u) eta| ≤ pressureSourceBound * abs eta * (E0 * exp (-(1 / 2 + lam d) * u)) ^ 2 := by
      rw [abs_le, pressureAxialSource, pressureSourceBound, ← hag _ hu.1]
      constructor
      all_goals nlinarith [le_abs_self eta, neg_abs_le eta, abs_le.mp (actual_pressure_bounds d hh1 (y := holdStart d + u) (by grind) (by grind) heta).1]
    have : exp u * exp (-(1 / 2 + lam d) * u) ^ 2 ≤ 1 := by
      simp [← exp_nat_mul, ← exp_add]
      nlinarith [mul_nonneg d.lam_nonneg hu.1]
    rw [norm_eq_abs, show exp u * _ + _ = exp u * pressureAxialSource d (holdStart d + u) eta by simp [axialSource, geometricAxialSource, dropCoefficient_hold hu.1, dropCoefficient_deriv_hold hu.1]; ring, abs_mul, abs_exp]
    nlinarith [exp_pos u, show 0 ≤ pressureSourceBound * abs eta * E0 ^ 2 by positivity]) t ⟨ht, le_rfl⟩
  have : |axialLag d d.holdStart eta| ≤ ϰ initialAxialBound d * abs eta := by
      convert! le_trans (abs_add_le _ _) $ add_le_add (geometricAxialLag_bound _ d.h_nonneg hh1 hH heta) $ pressureAxialLag_le_envelope d hh1 hH le_rfl (by linarith) heta using 1
      unfold initialAxialBound
      rw [holdStart_eq_entranceTime]
      ring
  simp [abs_mul] at hG
  have hE : P d * exp (-entranceTime d.m) / 2 ≤ E0 ∧ E0 ≤ P d * exp (entranceTime d.m) := by
      constructor
      simpa [E0, holdStart_eq_entranceTime] using angular_lower_envelope _ hH le_rfl heta
      simpa [E0, angular, holdStart_eq_entranceTime] using mul_le_mul (radialAmplitude_bounds _ hH).2 (shape_interval heta).2 (shape_pos eta).le $ by positivity
  have hEmin : 0 < P d * exp (-entranceTime d.m) / 2 := by positivity
  have hA : 0 < ϰ initialAxialBound d := by
    unfold ϰ initialAxialBound energyEnvelope pressureBound envelopeConstant
    positivity
  have hinside : ϰ initialAxialBound d + t * (pressureSourceBound * E0 ^ 2) ≤
      ϰ axialWaitConstant d * (1 + t) * E0 := by
    unfold axialWaitConstant
    nlinarith [mul_le_mul_of_nonneg_right hE.2 $ le_of_lt $ mul_pos hC hE0, le_of_eq_of_le (div_mul_cancel₀ _ hEmin.ne').symm $ mul_le_mul_of_nonneg_left hE.1 $ le_of_lt $ div_pos hA hEmin]
  rw [hag _ ht, mul_mul_mul_comm, ← exp_add, ← exp_add, show _ + _ + _ = -t by ring, exp_neg, ← div_eq_mul_inv, le_div_iff₀ $ exp_pos t]
  linarith [mul_le_mul_of_nonneg_left hinside $ abs_nonneg eta]
end

-- === NavierStokes.PulseCone ===
open PulseLag LocalizedMomentRepair StressAlgebra

variable {y M l F B : ℝ} {g : Rfn}
variable {c} (hwait : Waits c) (hsmall : lam c ≤ 1 / 120) (hamp : |Amp eta| ≤ 6 / 5) (hamp' : |deriv Amp eta| ≤ 1) (hy : 0 ≤ y)
theorem abs_mul_le_of_le (ha : abs a ≤ M) (hb : abs b ≤ F) : |a * b| ≤ M * F := norm_mul_le_of_le (α := ℝ) ha hb
theorem source_factor_bounds Reta (hR : abs R ≤ B) (hReta : abs Reta ≤ B) (hrate : abs rate ≤ 2) :
    |R ^ 2 - 1 / 2| ≤ 6 * B ^ 2 + 2 ∧
      |2 * R * Reta - 2 * rate * (R ^ 2 - 1 / 2)| ≤ 6 * B ^ 2 + 2 := by
  have := abs_mul_le_of_le hR hR
  have : |R ^ 2 - 1 / 2| ≤ B ^ 2 + 1 / 2 := by grind [sq_abs R, sq_nonneg R]
  constructor
  nlinarith
  rw [abs_le] at *
  constructor
  all_goals nlinarith
abbrev forceConstant P m :=
  mainBound + correctionJetBound P m 0
theorem cjb_pos c k : 0 < ϰ correctionJetBound c k := correctionJetBound_pos c.P_pos c.m k
theorem forceConstant_pos c : 0 < ϰ forceConstant c :=
  add_pos mainBound_pos $ cjb_pos c 0
abbrev historyConstant P m :=
  (16 * prefixBoundConstant P m + 13 * (6 * (6 * forceConstant P m) ^ 2 + 2)) * exp 26
theorem decay_div_le_three (hM : 0 ≤ M) :
    M / decay c ≤ 3 * M :=
  (div_le_iff₀ $ decay_pos c).mpr $ by unfold decay
                                       nlinarith [lam_lt c]
abbrev parameterLagConstant P m :=
  4 * prefixBound P m 0 + 1000 * correctionJetBound P m 0
theorem parameterLagConstant_pos c : 0 < ϰ parameterLagConstant c := by
  linarith [prefixBound_pos c.P_pos c.m 0, cjb_pos c 0]
abbrev averageConstant P m := 4 * mainBound + parameterLagConstant P m
def energyConstant P m := P * exp (exp m + 12)
section
include hwait hy
theorem pulse_angular_small eta :
    angular c.P c.dropLength c.lam (pulseStart c + y, eta) ≤
      ϰ energyConstant c * lam c ^ 30 := by
  rw [angular, radialAmplitude_hold c.dropLength_pos (a := holdStart c) le_rfl $ by linarith [pulseStart_ge_hold c]]
  have := P_pos c
  have := (radialAmplitude_bounds c c.holdStart_pos.le).2
  have := shape_le_one eta
  have := shape_pos eta
  apply le_of_le_of_eq (b := P c * exp _ * lam c ^ 30 * 1)
  gcongr
  rw [← exp_log_inverse_nat c.lam_pos 30, exp_le_exp, pulseStart]
  unfold Waits at hwait
  linarith [mul_nonneg c.lam_pos.le hy, mul_nonneg c.lam_pos.le $ show 0 ≤ wait c by linarith [wait_gt c]]
  unfold energyConstant holdStart dropLength
  ring
include hsmall
theorem affineLag_abs_le (hq : abs q ≤ 4) (hA : abs A ≤ 6 / 5) :
    |affineLag c q A y| ≤ 3 * mainBound * abs A + ϰ parameterLagConstant c * lam c ^ 2 := by
  have hc0 := cjb_pos c 0
  have hB : 0 ≤ abs A * mainBound + 64 * ϰ correctionJetBound c 0 * lam c ^ 2 * (abs q + abs A) := by
    have := mainBound_pos
    positivity
  have : |affineLag c q A y| ≤ _ := abs_add_le _ _
  nlinarith [le_trans (convolution_abs_le (f := forcing c q A) (decay_pos c) hB hy fun t _ ↦ le_trans (abs_add_le _ _) $ by
    rw [abs_mul]
    gcongr
    exact mainPulse_abs_le _
    simpa using affineProfile_jet_bound c hsmall q A 0 t) $ decay_div_le_three hB, initial_memory_bound c hwait q hy, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq $ le_of_lt $ prefixBound_pos c.P_pos c.m 0) $ sq_nonneg c.lam, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show abs q + abs A ≤ 26 / 5 by linarith) hc0.le) $ sq_nonneg c.lam]
include heta hamp hamp'
theorem pulse_data_bounds :
      |normalizedLag c Amp eta y| ≤ ϰ averageConstant c ∧
      |affineLag c (1 + 3 * eta ^ 2) (deriv Amp eta) y| ≤ ϰ averageConstant c := by
  rw [normalizedLag_eq_affineLag c Amp eta hy]
  constructor
  all_goals refine le_trans (affineLag_abs_le hwait hsmall hy ?_ ?_) ?_
  all_goals nlinarith [parameterLagConstant_pos c, mainBound_pos, show c.lam ^ 2 ≤ 1 by nlinarith [lam_pos c], parameterPolynomial_bound heta, parameterPolynomial_derivative_bound heta]
end
abbrev sourceConstant P m :=
  energyConstant P m * (4 * averageConstant P m + 18 * forceConstant P m)
theorem ode_equilibrium_error Q (hr : 0 < r) (hL : 0 ≤ L)
    (hQ : ∀ t ∈ Icc 0 L, HasDerivAt Q (g t - r * Q t) t)
    (hS : ∀ t ∈ Icc 0 L, |g t - s| ≤ δ) :
    |Q L - s / r| ≤ |Q 0 - s / r| + δ * L := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := exp (r * L) * δ) (fun t ht ↦ ((hasDerivAt_const_mul r).exp.mul $ (hQ t ht).sub_const $ s / r).hasDerivWithinAt) (fun t ht ↦ by
    rw [norm_eq_abs, show _ * r * _ + _ = exp (r * t) * (g t - s) by grind, abs_mul, abs_exp]
    gcongr
    exact le_of_lt ht.2
    exact hS t $ Ico_subset_Icc_self ht) L ⟨hL, le_rfl⟩
  simp [abs_le] at h ⊢
  constructor
  all_goals nlinarith [one_le_exp $ mul_nonneg hr.le hL, le_abs_self $ Q 0 - s / r, neg_abs_le $ Q 0 - s / r]
theorem mainPulse_deriv_le_one (hz : 0 ≤ z) : deriv mainPulse z ≤ 1 := by
  have h := (show HasDerivAt pulseRamp (sigma $ 50 * z) z from primitive_hasDerivAt (by fun_prop) z).fun_mul $ (hasDerivAt_const z 1).fun_sub $ (sigma_contDiff.diff $ z - 10).hasDerivAt.comp_sub_const _ _
  change HasDerivAt mainPulse _ z at h
  rw [h.deriv]
  nlinarith [sigma_le_one $ 50 * z, sigma_nonneg $ 50 * z, sigma_nonneg $ z - 10, pulseRamp_nonneg hz, sigma_derivative_nonneg $ z - 10]
def mainFirstBound := 1 + choose
  (smooth_compact_derivative_bound mainPulse_contDiff mainPulse_hasCompactSupport 1)
theorem main_first_le z : |deriv mainPulse z| ≤ mainFirstBound := by
  rw [← iteratedDeriv_one]
  grind [mainFirstBound]
abbrev derivativeConstant P m :=
  2 * mainFirstBound + 384 * correctionJetBound P m 1
section
include hsmall
theorem forcing_abs_le :
    |forcing c q A y| ≤ ϰ forceConstant c * (abs q + abs A) := by
  have hc := affineProfile_jet_bound c hsmall q A 0 y
  simp at hc
  apply le_trans $ abs_add_le _ _
  nlinarith [abs_mul_le_of_le (le_refl $ abs A) (mainPulse_abs_le $ lam c * y), mul_nonneg mainBound_pos.le $ abs_nonneg q, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show 64 * lam c ^ 2 ≤ 1 by nlinarith [lam_pos c]) $ le_of_lt $ cjb_pos c 0) $ show 0 ≤ abs q + abs A by positivity]
include heta hamp
theorem scaledPulse_correction_bounds y (hz : z = lam c * y := by rfl) :
    |pulseRatio c Amp (y, eta)| ≤ 6 * ϰ forceConstant c ∧ |pulseRatio c Amp (y, eta) - Amp eta * mainPulse z| ≤
        64 * ϰ correctionJetBound c 0 * lam c ^ 2 * 6 ∧
      |deriv (scaledPulse c Amp eta) z - Amp eta * deriv mainPulse z| ≤
        384 * ϰ correctionJetBound c 1 * lam c ∧ |deriv (scaledPulse c Amp eta) z| ≤ ϰ derivativeConstant c := by
  subst hz
  have := parameterPolynomial_bound heta
  constructor
  exact le_trans (forcing_eq_pulseRatio c Amp eta y ▸ forcing_abs_le hsmall) $ by nlinarith [forceConstant_pos c]
  have hb k : |iteratedDeriv k (affineProfile c (parameterPolynomial eta) $ Amp eta) y| ≤
      64 * ϰ correctionJetBound c k * lam c ^ 2 * 6 := by
    grw [affineProfile_jet_bound c hsmall _ _ k y]
    have := cjb_pos c k
    gcongr
    linarith
  constructor
  rw [← forcing_eq_pulseRatio c Amp eta y]
  simpa [forcing] using hb 0
  have hs := scaledPulse_deriv c Amp eta y
  rw [funext fun t ↦ (forcing_eq_pulseRatio c Amp eta t).symm] at hs
  have hf := forcing_jet_formula c (parameterPolynomial eta) (Amp eta) 1 y
  have := hb 1
  simp at hf this
  have := main_first_le $ lam c * y
  refine (fun h ↦ ⟨h, ?_⟩) ?_
  all_goals rw [abs_le] at *
            constructor
  all_goals nlinarith [lam_pos c, cjb_pos c 1]
end
section
variable (d)
section
variable (eta : ℝ)
def geometricSource :=
  (1 / 2 - h d) * eta * shapeGradient eta
abbrev equilibriumNumerator :=
  lam d - h d + geometricSource d eta
def derivativeCoefficient :=
  lam d * (1 / 2 - h d + geometricSource d eta) * (1 - lam d) /
    (decay d ^ 2 * equilibriumNumerator d eta)
theorem geometricSource_nonneg : 0 ≤ geometricSource d eta :=
  le_of_le_of_eq (mul_nonneg (sub_nonneg_of_le d.h_lt_half.le) $ show 0 ≤ 2 * eta ^ 2 / (1 + eta ^ 2) by positivity) $ by unfold geometricSource shapeGradient
                                                                                                                          ring
theorem equilibriumNumerator_pos : 0 < equilibriumNumerator d eta := by
  grind [geometricSource_nonneg, h_small d, lam_pos d]
end
include heta in
theorem pulse_geometric_bounds :
    let s := (1 - eta ^ 2) * shapeGradient eta; |2 * (1 / 2 - h d) * eta - s| ≤ 3 ∧
      |1 - eta ^ 2| ≤ 1 ∧ |2 * h d * eta + s| ≤ 3 ∧ |1 / 2 - h d + geometricSource d eta| ≤ 1 ∧
      lam d / 2 + 2 / 5 * eta ^ 2 ≤ equilibriumNumerator d eta := by
  have := le_trans (abs_shapeGradient_le eta) $ show 2 * abs eta ≤ 2 by linarith
  have := eta_shapeGradient_bounds heta
  unfold equilibriumNumerator geometricSource
  simp [abs_le] at *
  and_intros
  all_goals nlinarith [h_pos d, h_small d, lam_lt d]
include heta in
theorem normalized_axial_bound (hS : abs Sz ≤ Ks ∧ abs Seta ≤ Ks) (hP : abs Pz ≤ Kp ∧ abs Peta ≤ Kp) :
    |4 * h d * eta * Sz - coordinateFactor eta * Seta + 4 * velocityExponent d.h * eta * Pz - coordinateFactor eta * Peta| ≤ 3 * Ks + 5 * Kp := by
  have := h_pos d
  have := h_lt_half d
  unfold coordinateFactor velocityExponent
  have : |4 * h d * eta| ≤ 2 ∧ |1 - eta ^ 2| ≤ 1 ∧ |4 * (1 / 2 + h d) * eta| ≤ 4 := by
    simp only [abs_le] at heta ⊢
    and_intros
    all_goals nlinarith
  simp only [abs_le] at *
  constructor
  all_goals nlinarith
end
variable (hl5 : lam d < 1 / 100000) (hh : h d ≤ lam d / 100000)
include hl5 hh in
theorem derivativeCoefficient_le eta :
    0 ≤ derivativeCoefficient d eta ∧ derivativeCoefficient d eta ≤ 2001 / 1000 := by
  use div_nonneg (mul_nonneg (mul_nonneg d.lam_nonneg $ by linarith [geometricSource_nonneg d eta]) $ by linarith [lam_lt d]) $ mul_nonneg (sq_nonneg _) $ le_of_lt $ equilibriumNumerator_pos d eta
  have     := pow_le_pow_left₀ (by norm_num) (show 49999 / 100000 ≤ decay d by grind [decay]) 2
  have := geometricSource_nonneg d eta
  let e1 := lam d
  have : (99999 / 100000) * e1 + geometricSource d eta ≤ equilibriumNumerator d eta := by
    grind
  let e2 := d.lam_nonneg
  have : e1 * (1 / 2 - h d + geometricSource d eta) * (1 - e1) ≤
      e1 * (1 / 2 + geometricSource d eta) := by
    nlinarith [d.h_nonneg, mul_nonneg (mul_nonneg e2 e2) $ by linarith]
  apply (div_le_iff₀ $ mul_pos (sq_pos_of_pos $ decay_pos _) $ equilibriumNumerator_pos d eta).mpr
  nlinarith
def coneErrorBudget (F G : ℝ) := 2 * (2 * F + 3 * G + 1) ^ 2 + 3 * F + 3
theorem perturbed_cone_margins (hlam : 0 ≤ l) (hR : 0 ≤ R) (hR' : abs R ≤ F) (hC : 0 ≤ C ∧ C ≤ 2001 / 1000) (hZ : Z ≤ 6 / 5) (hZ' : abs Z ≤ G) (hb : |b + R| ≤ eps) (hv : |v - (2 * R - C * Z)| ≤ eps) (hbudget : (eps + l) * coneErrorBudget F G < 1 / 100) :
    b * v ≤ 1 ∧
      2 * b * v + b ^ 2 / (2 - 2 * -l) + 2 * l * v ^ 2 < 2 := by
  choose hC hC' using hC
  have hmain : |2 * R - C * Z| ≤ 2 * F + 3 * G := by
    rw [abs_le] at *
    constructor
    all_goals nlinarith
  unfold coneErrorBudget at hbudget
  generalize 2 * F + 3 * G = M at hmain hbudget
  have heps := oc_nn hb
  have hF := oc_nn hR'
  have := mul_nonneg heps hF
  have := mul_nonneg hlam $ sq_nonneg $ M + 1
  have := mul_nonneg hlam hF
  have := mul_nonneg heps $ oc_nn hmain
  have := mul_nonneg heps $ sq_nonneg M
  have hv1 : abs v ≤ M + 1 := by grind
  have    : (b + R) * (b - R) ≤ eps * (2 * F + 1) := le_of_abs_le $ abs_mul_le_of_le hb $ by grind
  have      : b ^ 2 / (2 - 2 * -l) ≤ b ^ 2 / 2 := div_le_div_of_nonneg_left (sq_nonneg b) two_pos $ by linarith
  grind [sq_nonneg $ R - 241 / 350, mul_le_mul_of_nonneg_left hC' hR, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ hC) hR, le_of_abs_le $ abs_mul_le_of_le hb hv1, le_trans (neg_le_abs _) $ abs_mul_le_of_le hR' hv, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg v) hv1 2) hlam, sq_abs v]
def axialErrorConstant P m := energyConstant P m *
  (24 * averageConstant P m * forceConstant P m +
    3 * historyConstant P m + 5 * correctedConstant)
def mainDirectionBound P m :=
  18 * forceConstant P m + 3 * derivativeConstant P m
def shearErrorConstant P m :=
  384 * correctionJetBound P m 0 + 2 * derivativeConstant P m + 12 * forceConstant P m
def directionMainErrorConstant P m :=
  18 * forceConstant P m + 2 * (384 * correctionJetBound P m 0) + 3 * (384 * correctionJetBound P m 1)
def angularErrorConstant P m := 19 + 13 * sourceConstant P m
def coneRate l :=
  sqrt l * (1 + log (1 / l))
theorem coneRate_tendsto_zero : Tendsto coneRate (𝓝[>] 0) $ 𝓝 0 := by
  convert! ((continuous_sqrt.tendsto 0).mono_left inf_le_left).sub $ show Tendsto (fun x ↦ log x * sqrt x) (𝓝[>] 0) _ by
          simpa [sqrt_eq_rpow] using
            tendsto_log_mul_rpow_nhdsGT_zero $ by norm_num using 1
  funext x
  simp [coneRate]
  ring
  simp
section
variable (hlam : 0 < l) (hl1 : l ≤ 1)
include hlam
theorem abs_le_pow_nonneg (h : abs a ≤ b * l ^ n) : 0 ≤ b := nonneg_of_mul_nonneg_left (oc_nn h) $ pow_pos hlam _
include hy in
theorem normalized_history_bound (hN : 0 < N) (hC : 0 ≤ C) (hM : 0 ≤ M) (hy' : y ≤ 13 / l) (hd : ∀ t ∈ Icc 0 y, HasDerivAt f (g t) t) (hsource : ∀ t ∈ Icc 0 y, |g t| ≤ N * M) (hinit : |f 0| ≤ N * C / l) :
    |f y / (N * exp (-2 * l * y))| ≤ (C + 13 * M) * exp 26 / l := by
  rw [le_div_iff₀ hlam] at hy' hinit
  have he : 1 ≤ exp 26 * exp (-2 * l * y) := by
    rw [← exp_add]
    apply one_le_exp
    linarith
  rw [abs_div, abs_of_pos $ mul_pos hN $ exp_pos _, div_le_div_iff₀ (by positivity) hlam]
  nlinarith [mul_le_mul_of_nonneg_right (le_trans (abs_sub_abs_le_abs_sub _ _) $ norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht ↦ (hd t ht).hasDerivWithinAt) (fun t ht ↦ hsource t $ Ico_subset_Icc_self ht) y ⟨hy, le_rfl⟩) hlam.le, mul_le_mul_of_nonneg_left hy' $ mul_nonneg hN.le hM, mul_le_mul_of_nonneg_left he $ show 0 ≤ N * (C + 13 * M) by positivity]
include hl1
theorem source_remainder_bound (ha : abs a ≤ 3) (hb : abs b ≤ 1) (hc : abs k ≤ 3) (hm : abs μ ≤ M) (hmp : abs ν ≤ M) (hR : abs R ≤ F) :
    |-l * (a * μ + b * ν) + k * R| ≤ 1 * (3 * M + 1 * M) + 3 * F := by
  grw [abs_add_le, abs_mul, abs_mul, abs_neg, abs_of_pos hlam, abs_add_le, abs_mul, abs_mul]
  gcongr
theorem quotient_rate_bound (hQ : l / 4 + eta ^ 2 / 5 ≤ Q) (hid : N = q * B + C * e - D * eta * mz + Hz) (hC : abs C ≤ 1) (hD : abs D ≤ 1) (hq : |Q - q| ≤ Qc * l ^ 2) (he : abs e ≤ M * l ^ 2) (hm : abs mz ≤ 3 * F * abs v + Pz * l ^ 2) (hH : abs Hz ≤ Hc * l ^ 29) (hB : abs B ≤ Bc) (hP : 0 ≤ Pz) (hF : 0 ≤ F) (hv : abs v ≤ A * l * (1 + log (1 / l))) :
    |N / Q - B| ≤ (4 * (Qc * Bc + M + Hc + Pz) + 12 * F * A) * coneRate l := by
  unfold coneRate
  set e0 := 1 + log (1 / l)
  have := abs_le_pow_nonneg hlam hq
  have := abs_le_pow_nonneg hlam he
  have hHc := abs_le_pow_nonneg hlam hH
  have hs := sqrt_pos_of_pos hlam
  have h0 : 1 ≤ e0 := le_add_of_nonneg_right $ log_nonneg $ one_le_one_div hlam hl1
  have hr : l ≤ sqrt l * e0 := by nlinarith only [sq_sqrt hlam.le, sqrt_le_one.mpr hl1, hs, h0]
  have := sq_nonneg eta
  have hQ0 : 0 < Q := by linarith
  have := abs_mul_le_of_le (le_of_eq_of_le (abs_sub_comm q Q) hq) hB
  have := abs_mul_le_of_le hC he
  have := abs_mul_le_of_le (le_of_le_of_eq (abs_mul_le_of_le hD $ le_refl $ abs eta) $ one_mul _) hm
  rw [show N / Q - B = ((q - Q) * B + C * e + Hz - D * eta * mz) / Q by
      grind, abs_div, abs_of_pos hQ0, div_le_iff₀ hQ0]
  have hm2 : 3 * F * abs v + Pz * l ^ 2 ≤ sqrt l * (sqrt l * ((3 * F * A + Pz) * e0)) := by
    rw [← mul_assoc, mul_self_sqrt hlam.le]
    linarith [mul_le_mul_of_nonneg_left hv hF, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans hl1 h0) hlam.le) hP]
  have := oc_nn hB
  grind [mul_le_mul_of_nonneg_left hm2 $ abs_nonneg eta,
    mul_le_mul_of_nonneg_right (show abs eta * sqrt l ≤ 4 * Q by linarith [sq_sqrt hlam.le, sq_abs eta, sq_nonneg $ sqrt l - abs eta / 2]) $ nonneg_of_mul_nonneg_right (le_trans (oc_nn hm) hm2) hs,
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hlam.le hl1 $ by norm_num : l ^ 29 ≤ l ^ 2) hHc, mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : l ≤ 4 * Q) hr hlam.le $ by linarith) $ show 0 ≤ Qc * Bc + M + Hc by positivity]
end
def directionErrorConstant P m K :=
  4 * (angularErrorConstant P m * mainDirectionBound P m + fullLagBound P m +
    axialErrorConstant P m + parameterLagConstant P m) + 12 * mainBound * (128 * combinedConstant P m K)
variable (hy' : pulseStart d + y ≤ endpoint d) (hsm : lam d ≤ 1 / 120) (hp : p = (pulseStart d + y, eta) := by rfl)
include hy' hp
theorem Ubar_pulse :
    Ubar d Amp p =
      E w p * normalizedLag d Amp eta y := by
  subst hp
  rw [Ubar, M_eq_massMoment,
    E_before w eta hy']
  unfold PulseLag.normalizedLag X
  field_simp [ne_of_gt $ angular_pos d.P_pos]
include hy
theorem E_pulse :
    dY (E w) p = E w p * (-lam d - 1 / 2) ∧
      dEta (E w) p = E w p * -shapeGradient eta := by
  subst hp
  rw [E_before w eta hy']
  use    ((uniqueDiffOn_Iic d.endpoint _ hy').eq_deriv _ (dY_hasDerivAt (E_smooth w) _).hasDerivWithinAt $ ((radialAmplitude_hasDerivAt _ _ _ _).mul_const _).hasDerivWithinAt.congr (fun _ ↦ E_before w eta) $ E_before w eta hy').trans $       by rw [slope_hold d.dropLength_pos $ le_add_of_le_of_nonneg (pulseStart_ge_hold d) hy]
                                                                                                                                                                                                                                                     unfold angular
                                                                                                                                                                                                                                                     ring, ((dEta_hasDerivAt (E_smooth w) (pulseStart d + y, eta)).unique $ ((shape_hasDerivAt eta).const_mul $ radialAmplitude d.P d.dropLength d.lam $ pulseStart d + y).congr_of_eventuallyEq $ of_forall (E_before w · hy')).trans $ by unfold angular shapeGradient
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            ring
theorem pulse_weight :
    X p * E w p ^ 2 =
      normalization d * shape eta ^ 2 * pulseWeight d y := by
  subst hp
  rw [E_before w eta hy',
    angular_pulse _ eta $ by linarith]
  unfold X normalization pulseWeight
  simp [mul_pow, ← exp_nat_mul]
  simp only [mul_assoc, mul_left_comm, ← exp_add]
  ring_nf
theorem U_pulse :
    U d Amp p =
      E w p * pulseRatio d Amp (y, eta) := by
  subst hp
  rw [U, axial_pulse _ $ by linarith, radialPulse_exp,
    E_before w eta hy']
  simp
theorem H_radial_ratio_pulse :
    dY (H w) p / H w p = -lam d := by
  subst hp
  rw [(dY_hasDerivAt (H_smooth w) _).unique $ ((hasDerivAt_id _).div_const 2).exp.fun_mul $ dY_hasDerivAt (E_smooth w) _, (E_pulse w hy hy').1]
  unfold H
  field_simp [ne_of_gt $ E_pos w _]
  ring
include ha
theorem Ubar_parameter_pulse :
    dEta (Ubar d Amp) p =
      E w p *
        (affineLag d (1 + 3 * eta ^ 2) (deriv Amp eta) y -
          shapeGradient eta * normalizedLag d Amp eta y) := by
  subst hp
  rw [(dEta_hasDerivAt (Ubar_smooth d ha) _).unique $ ((dEta_hasDerivAt (E_smooth w) _).mul $ (((((parameterPolynomial_hasDerivAt eta).mul_const _).add $ (ha.diff eta).hasDerivAt.mul_const _).congr_of_eventuallyEq $ of_forall fun t ↦ (normalizedLag_eq_affineLag d Amp t hy).trans $ affineLag_decomposition d y).congr_deriv (affineLag_decomposition d y).symm)).congr_of_eventuallyEq $ of_forall fun t ↦ Ubar_pulse w hy', (E_pulse w hy hy').2]
  ring
include heta hamp hsm
theorem shearB_main_error :
    |coneB w Amp p + Amp eta * mainPulse (lam d * y)| ≤
      ϰ shearErrorConstant d * lam d := by
  subst hp
  let p := (pulseStart d + y, eta)
  choose h0 he _ h3 using scaledPulse_correction_bounds heta hsm hamp y
  have hU := (uniqueDiffOn_Icc d.pulseLength_pos y ⟨hy, le_of_add_le_add_left hy'⟩).eq_deriv _
    ((dY_hasDerivAt (U_smooth d ha) p).comp_const_add _ _).hasDerivWithinAt $ (((dY_hasDerivAt (E_smooth w) p).comp_const_add _ _).mul $ (((pulseRatio_contDiff _ ha).comp $ contDiff_id.prodMk contDiff_const).diff y).hasDerivAt).hasDerivWithinAt.congr (fun t ht ↦ U_pulse w ht.1 $ add_le_add_right ht.2 _) $ U_pulse w hy hy'
  simp at hU
  change dY _ p = dY _ p * pulseRatio _ Amp _ + E w p * deriv (fun t ↦ pulseRatio _ Amp _) y at hU
  rw [show coneB w Amp p = 2 * lam d * deriv _ (lam d * y) - (2 * lam d + 1) * pulseRatio _ Amp _ by
      rw [coneB, hU, (E_pulse w hy hy').1, ← scaledPulse_deriv _ Amp eta y]
      field_simp [ne_of_gt $ E_pos w _]
      ring]
  unfold shearErrorConstant
  rw [abs_le] at *
  constructor
  all_goals nlinarith [lam_pos d]
include hamp' hwt
theorem Sq_pulse_error :
    |Sq w Amp p - equilibriumNumerator d eta| ≤
      ϰ sourceConstant d * lam d ^ 30 := by
  choose hm hmp using pulse_data_bounds heta hwt hsm hamp hamp' hy
  have hR := (scaledPulse_correction_bounds heta hsm hamp y).1
  choose hc1 hc2 hc3 _ using pulse_geometric_bounds d heta
  refine le_of_eq_of_le (congrArg abs (?_ : _ = _)) $ le_trans (abs_mul_le_of_le (abs_of_pos $ E_pos w p).le $ source_remainder_bound d.lam_pos (by linarith) hc1 hc2 hc3 hm hmp hR) ?_
  all_goals subst hp
  rw [Sq_formula, H_radial_ratio_pulse w hy hy',
    (E_pulse w hy hy').2, mul_div_cancel_left₀ _ $ ne_of_gt $ E_pos w _,
    W_formula d ha, Ubar_pulse w hy', Ubar_parameter_pulse w ha hy hy',
    U_pulse w hy hy']
  unfold axialExponent coordinateFactor equilibriumNumerator geometricSource
  ring
  apply le_of_le_of_eq $ mul_le_mul_of_nonneg_right (E_before w eta hy' ▸ pulse_angular_small hwt hy eta) $ by grind
  ring
theorem spec_history :
    |S w Amp p / (X p * E w p ^ 2)| ≤ ϰ historyConstant d / lam d ∧ |dEta (S w Amp) p / (X p * E w p ^ 2)| ≤ ϰ historyConstant d / lam d := by
  subst hp
  have hN := mul_pos (normalization_pos d) $ pow_pos (shape_pos eta) 2
  have hs : |shapeGradient eta| ≤ 2 ∧ 1 / 4 ≤ shape eta ^ 2 ∧ shape eta ^ 2 ≤ 1 := by
    and_intros
    all_goals nlinarith [abs_shapeGradient_le eta, shape_interval heta]
  have := forceConstant_pos d
  have hK := le_of_lt $ prefixBoundConstant_pos d.P d.m
  let A := prefixAxialEnergy d
  let G := prefixAngularEnergy d
  have := prefixAxialEnergy_nonneg d
  have hG := prefixAngularEnergy_nonneg d
  have := parameter_square_le_one heta
  have hAG : 4 * (A + G) ≤ normalization d * shape eta ^ 2 * (16 * ϰ prefixBoundConstant d) / lam d := by
    have hb := normalizedPrefix_bound _ hwt
    have h1 := normalization_pos d
    unfold normalizedPrefixAxial normalizedPrefixAngular logarithmicRate at hb
    rw [← add_div, div_le_iff₀ h1] at hb
    rw [le_div_iff₀ d.lam_pos]
    nlinarith [mul_nonneg h1.le hK, lambda_log_bound d]
  have h0 e : S w Amp (pulseStart d, e) = prefixEnergy d e := by
    rw [S_eq_integral w ha, ← energyIntegrand_integral_prefix d _ e]
    refine setIntegral_congr_fun measurableSet_Iic fun t ht ↦ ?_
    have htend := le_trans ht $ pulseStart_le_endpoint _
    unfold PulseAmplitude.energyIntegrand U
    rw [E_before w e htend, finalAngular_before d e htend, axial_eq_of_amplitude_eq _ Amp e t]
  let Nb := normalization d * shape eta ^ 2 * (6 * (6 * ϰ forceConstant d) ^ 2 + 2)
  have hsrc t (ht : t ∈ Icc 0 y) : |energyWeight w Amp (pulseStart d + t, eta)| ≤ Nb ∧
      |dEta (energyWeight w Amp) (pulseStart d + t, eta)| ≤ Nb := by
    have ht' := le_trans (add_le_add_right ht.2 _) hy'
    let Rd := forcing d (1 + 3 * eta ^ 2) (deriv Amp eta) t
    have hr : HasDerivAt (fun e ↦ pulseRatio d Amp (t, e)) Rd eta :=
      ((((parameterPolynomial_hasDerivAt eta).mul_const _).fun_add $ (ha.diff eta).hasDerivAt.mul_const _).congr_of_eventuallyEq $ of_forall fun e ↦ (forcing_eq_pulseRatio _ Amp e t).symm.trans $ forcing_jet_decomposition _ _ _ 0 t).congr_deriv (forcing_jet_decomposition _ _ _ 0 t).symm
    have := parameterPolynomial_derivative_bound heta
    have         := source_factor_bounds Rd (scaledPulse_correction_bounds heta hsm hamp t).1 (le_trans (forcing_abs_le hsm) $ by nlinarith) hs.1
    have hw : 0 < pulseWeight d t := exp_pos _
    have := mul_le_of_le_one_right hN.le $ pulseWeight_le_one d ht.1
    have hW e : energyWeight w Amp (pulseStart d + t, e) = normalization d * shape e ^ 2 * pulseWeight d t * (pulseRatio d Amp (t, e) ^ 2 - 1 / 2) := by
      unfold energyWeight OutgoingHistories.energyDensity
      rw [U_pulse w ht.1 ht', ← pulse_weight w ht.1 ht']
      ring
    rw [hW, show dEta _ _ = normalization _ * shape eta ^ 2 * pulseWeight _ t *
        (2 * pulseRatio _ Amp _ * Rd - 2 * shapeGradient eta * (pulseRatio _ Amp _ ^ 2 - 1 / 2)) by
        have hact := dEta_hasDerivAt (energyWeight_smooth w ha) (pulseStart d + t, eta)
        rw [funext hW] at hact
        rw [hact.unique $ ((((shape_hasDerivAt eta).fun_pow 2).const_mul _).mul_const _).fun_mul $ (hr.fun_pow 2).sub_const _]
        unfold shapeGradient
        ring]
    constructor
    all_goals rw [abs_mul, abs_of_pos $ mul_pos hN hw]
              bound
  rw [pulse_weight w hy hy']
  constructor
  all_goals apply normalized_history_bound hy d.lam_pos hN (by positivity) (by positivity) $ le_of_add_le_add_left hy'
  exact fun t _ ↦ (S_hasDerivAt w ha (pulseStart d + t, eta)).comp_const_add _ _
  exact (hsrc · · |>.1)
  apply le_trans' hAG
  rw [add_zero, h0, prefixEnergy, abs_le]
  constructor <;> nlinarith
  exact fun t _ ↦ (dEta_prefix_hasDerivAt (initialS_smooth d) (energyWeight_smooth w ha) (pulseStart d + t, eta)).comp_const_add _ _
  exact (hsrc · · |>.2)
  apply le_trans' hAG
  rw [add_zero, dEta_eq_deriv $ S_smooth w ha, funext h0, (show HasDerivAt _ (2 * A * eta + 2 * G * shape eta ^ 2 * shapeGradient eta) eta by
      convert! ((hasDerivAt_pow 2 eta).const_mul A).sub (((shape_hasDerivAt eta).fun_pow 2).const_mul G) using 1
      unfold shapeGradient
      grind).deriv]
  rw [abs_le] at heta hs ⊢
  constructor
  all_goals nlinarith [mul_nonneg hG $ sq_nonneg $ shape eta]
include hK28 hl5 hh in
theorem actual_component_errors (hnum : ϰ angularErrorConstant d * lam d ^ 1 ≤ 1 / 4) (hamprate : |deriv Amp eta| ≤ 128 * combinedScale d K) :
    let I := 2 * (Amp eta * mainPulse (lam d * y)) - derivativeCoefficient d eta * (Amp eta * deriv mainPulse (lam d * y)); lam d / 4 ≤ Qs w Amp p ∧
      |coneRatio w Amp p - I| ≤
        ϰ directionErrorConstant d K * coneRate d.lam + ϰ directionMainErrorConstant d * lam d := by
  intro I
  subst hp
  have hC3 : |derivativeCoefficient d eta| ≤ 3 := by grind [derivativeCoefficient_le hl5 hh eta]
  have hlam_le : lam d ≤ 1 := by linarith
  have hd0 := decay_pos d
  choose hR hc0 hc1 hc2 using scaledPulse_correction_bounds heta hsm hamp y
  let p := (pulseStart d + y, eta)
  let md := (1 - lam d) / decay d * pulseRatio d Amp (y, eta) - derivativeCoefficient d eta * deriv (scaledPulse d Amp eta) (lam d * y)
  let aE := equilibriumNumerator d eta / (1 - lam d)
  choose hg1 hg2 _ hA1 hA2 using pulse_geometric_bounds d heta
  have hE := E_pos w p
  choose hd1 hd2 using pulse_data_bounds heta hwt hsm hamp hamp' hy
  have hP := corrected_bounds_of_small w heta hK28 (by linarith [pulseStart_pos d]) $ le_trans hy' $ endpoint_le_releaseStart d
  have hX := le_trans (abs_mul_le_of_le (abs_of_pos hE).le $ le_trans (abs_add_le _ _) $ add_le_add (abs_mul_le_of_le (le_trans (abs_add_le _ _) $ add_le_add (abs_mul_le_of_le hg1 hd1) $ abs_mul_le_of_le hg2 hd2) hR) $ normalized_axial_bound d heta (spec_history w ha heta hwt hamp hamp' hy hy' hsm) hP) (show _ ≤ ϰ axialErrorConstant d * lam d ^ 29 by
    have h2 : E w p / lam d ≤ ϰ energyConstant d * lam d ^ 29 := (div_le_iff₀ d.lam_pos).mpr $ le_of_le_of_eq (E_before w eta hy' ▸ pulse_angular_small hwt hy eta) $ by ring
    have h1 := le_trans (le_div_self hE.le d.lam_pos hlam_le) h2
    have hH : 0 ≤ ϰ historyConstant d := by
      have := prefixBoundConstant_pos d.P d.m
      positivity
    unfold axialErrorConstant
    grind [mul_le_mul_of_nonneg_right h1 $ mul_nonneg (oc_nn hd1) $ le_of_lt $ forceConstant_pos d, mul_le_mul_of_nonneg_right h1 correctedConstant_pos.le, mul_le_mul_of_nonneg_right h2 hH])
  clear hP hd1 hd2
  have hQe : |Qs w Amp p - aE| ≤ ϰ angularErrorConstant d * lam d ^ 2 := by
    have hr : 0 < 1 - lam d := by linarith
    have hs := abs_le_pow_nonneg d.lam_pos $ Sq_pulse_error w ha heta hwt hamp hamp' hy hy' hsm
    have hb := ode_equilibrium_error (fun t ↦ Qs w Amp (pulseStart d + t, eta)) hr hy (fun t ht ↦ by
      have hd := (Qs_hasDerivAt w ha (pulseStart d + t, eta)).comp_const_add _ _
      rw [H_radial_ratio_pulse w ht.1 $ le_trans (add_le_add_right ht.2 _) hy'] at hd
      exact hd.congr_deriv $ by ring) fun t ht ↦ Sq_pulse_error w ha heta hwt hamp hamp' ht.1 (le_trans (add_le_add_right ht.2 _) hy') hsm
    simp at hb
    refine le_trans hb $ le_of_le_of_eq (add_le_add (canonical_Qs_pulseStart_power_error w ha heta hwt $ by linarith) $ show _ ≤ 13 * ϰ sourceConstant d * lam d ^ 2 by linarith [mul_le_mul_of_nonneg_left ((le_div_iff₀' d.lam_pos).mp $ le_of_add_le_add_left hy') $ mul_nonneg hs $ pow_nonneg d.lam_nonneg 29, mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one d.lam_nonneg hlam_le $ show 2 ≤ 29 by norm_num) hs]) $ by unfold angularErrorConstant; ring
  have := sq_nonneg eta
  have : lam d / 4 + eta ^ 2 / 5 ≤ Qs w Amp p := by
    have     : equilibriumNumerator d eta ≤ aE := le_div_self (equilibriumNumerator_pos d eta).le (by linarith) $ by linarith [lam_pos d]
    linarith [abs_le.mp hQe, mul_le_mul_of_nonneg_right hnum d.lam_nonneg]
  have hMD : abs md ≤ ϰ mainDirectionBound d := by
    have hr : (1 - lam d) / decay d ≤ 3 := (div_le_iff₀ hd0).mpr $ by unfold decay
                                                                      linarith
    grw [ϰ, mainDirectionBound, abs_sub, abs_mul, abs_mul, abs_of_nonneg $ div_nonneg (by linarith) hd0.le, hr, hR, hC3, hc2]
    linarith
  rw [coneRatio, ← div_div]
  constructor
  linarith
  refine le_trans (abs_sub_le _ _ _) $ add_le_add (quotient_rate_bound d.lam_pos hlam_le this (show Ns w Amp p / E w p = _ * _ + _ * _ - (1 / 2 - h d) * eta * _ + _ by
      rw [Ns_integrated, (div_eq_iff $ X_pos p).mp $ Ubar_pulse w hy', (div_eq_iff $ X_pos p).mp $ (Ubar_parameter d ha p).symm.trans $ Ubar_parameter_pulse w ha hy hy', W_formula d ha, U_pulse w hy hy', Ubar_pulse w hy', Ubar_parameter_pulse w ha hy hy']
      unfold axialExponent velocityExponent coordinateFactor md aE derivativeCoefficient fullError
      field_simp [(E_pos w _).ne', X_pos _, (equilibriumNumerator_pos d eta).ne', show 1 - lam d ≠ 0 by linarith]
      unfold decay geometricSource
      ring) hA1 (by grind [h_pos d]) hQe (fullError_bounds_of_amplitude_bounds _ hwt hsm heta hamp hy) (affineLag_abs_le hwt hsm hy (parameterPolynomial_derivative_bound heta) $ by linarith) hX hMD (parameterLagConstant_pos d).le mainBound_pos.le $ le_of_le_of_eq hamprate $ by unfold combinedScale logarithmicRate; ring) ?_
  rw [show md - I = _ / decay _ * pulseRatio _ Amp _ + 2 * (pulseRatio _ Amp _ - Amp eta * mainPulse _) - derivativeCoefficient d eta * (deriv _ _ - Amp eta * deriv mainPulse _) by
      unfold md I
      field_simp
      unfold decay
      ring]
  grw [abs_sub, abs_add_le]
  simp [abs_mul]
  unfold directionMainErrorConstant
  linarith [mul_le_mul (show |_ / decay _| ≤ 3 * _ by
      rw [abs_of_pos $ div_pos d.lam_pos hd0]
      exact decay_div_le_three d.lam_nonneg) hR (abs_nonneg _) $ by linarith [lam_pos d], mul_le_mul hC3 hc1 (abs_nonneg _) zero_le_three, mul_le_mul_of_nonneg_left (pow_le_of_le_one d.lam_nonneg hlam_le two_ne_zero) $ le_of_lt $ cjb_pos d 0]
end PulseCone
open PulseCone CoordinateAlgebra

namespace OutgoingCone

variable (Amp)
def normalV p :=
  coneA w p * (1 + (coneB w Amp p / coneA w p) ^ 2)
variable (XR : ℝ) (p : R2)
def sourceC :=
  1 - coneB w Amp p * coneRatio w Amp p / coneA w p
def sourceJ :=
  coneRatio w Amp p + coneB w Amp p / coneA w p
def normalP :=
  p1 XR w Amp p * sourceC w Amp p
def normalJ :=
  p1 XR w Amp p * sourceJ w Amp p
abbrev RelaxedAt :=
  0 < Qs w Amp p ∧ 0 < coneA w p ∧ 2 < normalP w Amp XR p ∧ normalV w Amp p < coneBound (normalP w Amp XR p) (normalJ w Amp XR p)
def leadingGap :=
  2 * sourceC w Amp p ^ 2 - (normalV w Amp p - 2) * sourceJ w Amp p ^ 2
abbrev ConeMargins :=
  0 < Qs w Amp p ∧ 0 < firstMargin w Amp p ∧ secondMargin w Amp p < 2
end OutgoingCone

-- === NavierStokes.TailCone ===
namespace TailCone
open ReleaseMoments.ResetWitness OutgoingCone StressAlgebra
def releaseLowerConstant := exp (-2) ⊓ exp (-1) * tailCoefficient
theorem releaseLowerConstant_pos : 0 < releaseLowerConstant := by
  have := tailCoefficient_pos
  unfold releaseLowerConstant
  positivity
theorem finalAngular_suppressed d y
    (hy : releaseStart d + secondRampStart d ≤ y) :
    finalAngular d (y, 0) ≤ 2 * finalAngular d (releaseStart d, 0) * h d ^ 4 := by
  have ht : secondRampStart d ≤ y - releaseStart d := by linarith
  have h0 : releaseStart d ≤ y := by grind [secondRampStart, longHold_pos]
  have := releasePrimitive_late_le d ht
  have := rho_lt_half d
  rw [finalAngular_release d 0 h0]
  nlinarith [mul_le_mul (show exp (releasePrimitive d (y - releaseStart d) - (y - releaseStart d) / 2) ≤ h d ^ 4 by
      rw [← show exp (-longHold d) = h d ^ 4 by simpa [longHold] using exp_log_inverse_nat d.h_pos 4, exp_le_exp]
      nlinarith [mul_nonneg d.h_nonneg $ sub_nonneg_of_le ht]) (show tailShape d (y - tailStart d) / (1 - rho d) ≤ 2 from (div_le_iff₀ $ by linarith).mpr $ by linarith [tailShape_bounds d $ y - tailStart d]) (div_nonneg (tailShape_pos d).le $ by linarith) $ pow_nonneg d.h_nonneg 4, finalAngular_pos d (releaseStart d, 0)]
variable (hy' : y ≤ tailStart d + 1 / 2)
section
variable (eta) (hy : releaseStart d ≤ y)
include hy
theorem finalAngular_release_decay (hyt : y ≤ t) :
    finalAngular d (t, 0) ≤ finalAngular d (y, 0) *
      exp (-(1 / 2 + 3 * h d / 4) * (t - y)) := by
  let e0 := fun s ↦ log $ finalAngular d (s, 0)
  have hf : DifferentiableOn ℝ e0 (Ici d.releaseStart) := fun z hz ↦ (finalAngular_log_hasDerivAt_on_release d 0 hz).differentiableAt.differentiableWithinAt
  have he := exp_le_exp_of_le $ (convex_Ici d.releaseStart).image_sub_le_mul_sub_of_deriv_le
    hf.continuousOn (hf.mono interior_subset)
    (fun z hz ↦ show deriv e0 z ≤
        -(1 / 2 + 3 * h d / 4) by
      rw [(finalAngular_log_hasDerivAt_on_release d 0 $ interior_subset hz).deriv]
      unfold profileSlope
      linarith [releaseSlope_bounds d $ z - releaseStart d, tail_taper_log_derivative d $ z - tailStart d]) y hy t (le_trans hy hyt) hyt
  rw [exp_sub, exp_log $ finalAngular_pos d _, exp_log $ finalAngular_pos d _, div_le_iff₀ $ finalAngular_pos d _] at he
  linarith
include hy' hwt in
theorem normalizedLag_lower :
    0 < normalizedLag d w eta y ∧ finalAngular d (y, 0) * releaseLowerConstant ≤ 2 * (ϰ energyConstant d * lam d ^ 29) * normalizedLag d w eta y := by
  have hk : finalAngular d (releaseStart d, 0) ≤ ϰ energyConstant d * lam d ^ 29 * lam d := by
    have h := pulse_angular_small hwt (sub_nonneg_of_le $ le_trans (pulseStart_le_endpoint _) $ endpoint_le_releaseStart d) 0
    have h0 := finalAngular_pos d (releaseStart d, 0)
    rw [finalAngular_uniform_wait d 0 (releaseStart_gt_flattenEnd d).le le_rfl] at h0 ⊢
    simp [angular, shape] at h
    linarith
  have hl := releaseLowerConstant_pos
  have := lam_lt d
  have hh := d.h_nonneg
  have := lam_pos d
  have := h_pos d
  have := h_small d
  have hk0 := nonneg_of_mul_nonneg_left (le_trans (finalAngular_pos d _).le hk) $ lam_pos d
  by_cases h1 : y ≤ releaseStart d + rampEnd d
  have hL : releaseLowerConstant * (lam d / 2) ≤ normalizedLag d w eta y := by
    rw [normalizedLag_eq_of_history w eta $ history_release w eta hy h1]
    have ht : 0 ≤ y - releaseStart d := by linarith
    refine le_trans (mul_le_mul (show releaseLowerConstant ≤ _ from min_le_left _ _) (show lam d / 2 ≤ initialLag d by
        apply (le_div_iff₀ $ by linarith).mpr
        nlinarith [sq_nonneg d.lam]) (by linarith) $ exp_nonneg $ -2) ?_
    unfold releaseLag linearLag
    gcongr
    linarith [initialLag_gt_h d]
    exact le_trans (integral_mono_interval le_rfl ht (by linarith) (ae_of_all _ fun s ↦ (release_rate_bounds d s).1) $ (releaseRate_contDiff d).continuous.intervalIntegrable _ _) $ release_rate_integral_bound d
    exact le_add_of_nonneg_right $ integral_nonneg ht fun s _ ↦ mul_nonneg (exp_nonneg _) $ release_source_nonneg d s
  use by nlinarith
  linarith [mul_le_mul_of_nonneg_left hL hk0, mul_le_mul_of_nonneg_right (le_trans (le_trans (finalAngular_release_decay le_rfl hy) $ mul_le_of_le_one_right (finalAngular_pos _ _).le $ exp_le_one_iff.mpr $ by nlinarith) hk) hl.le]
  have hL : releaseLowerConstant * h d ≤ normalizedLag d w eta y := by
    apply le_trans $ mul_le_mul_of_nonneg_right (min_le_right _ _) hh
    rw [mul_assoc]
    grw [show tailCoefficient * h d ≤ tailDebt d from le_trans (le_div_self d.rho_pos.le d.one_sub_rho_pos $ by linarith [rho_pos d]) (tailDebt_bounds d).1]
    by_cases h2 : y ≤ tailStart d
    rw [normalizedLag_eq_of_history w eta $ history_hold w eta (le_of_not_ge h1) h2]
    unfold tailStart at h2
    exact le_trans (mul_le_of_le_one_left (tailDebt_pos d).le $ exp_le_one_iff.mpr $ by norm_num) $ le_trans (ge_of_eq $ decayHold_hits_target d) $ mul_le_mul_of_nonneg_left (exp_le_exp_of_le $ by nlinarith [one_sub_h_pos d]) $ le_of_lt $ lt_trans (tailDebt_pos d) $ releaseLag_gt_tailDebt d
    rw [normalizedLag_eq_of_history w eta $ history_tail w eta $ le_of_not_ge h2]
    let t := y - tailStart d
    have ht : 0 ≤ t := by linarith
    let e1 := -(1 - h d) * t
    rw [show tailLag d t = tailDebt d * exp e1 by
        unfold tailLag tailNumerator
        rw [show primitive (weightedTailDerivative d) t = 0 by
            rw [primitive, integral_congr (g := 0) fun s hs ↦ by simp [weightedTailDerivative, tailShapeDeriv, sigma_derivative_zero_left $ show (s - 1) / 2 < 0 by linarith [(uIcc_of_le ht ▸ hs).2]]]
            simp, sub_zero, tailShape_early d $ show t ≤ 1 by linarith]
        unfold tailDebt primitive weightedTailDerivative
        ring]
    nlinarith [tailDebt_pos d, exp_le_exp_of_le $ show -1 ≤ e1 by nlinarith]
  use by nlinarith
  linarith [mul_le_mul_of_nonneg_right (finalAngular_suppressed d y $ by unfold rampEnd at h1
                                                                         linarith) hl.le, mul_le_mul_of_nonneg_right hk $ mul_nonneg (pow_nonneg hh 4) hl.le, mul_le_mul_of_nonneg_left (mul_le_one₀ (by linarith : lam d ≤ 1) (pow_nonneg hh 3) $ pow_le_one₀ hh $ by linarith) $ mul_nonneg (mul_nonneg hk0 hh) hl.le, mul_le_mul_of_nonneg_left hL hk0]
end
def numeratorConstant := 2 * (1 + envelopeConstant)
def releaseConeConstant P m :=
  2 * numeratorConstant / releaseLowerConstant * energyConstant P m
variable (hy : endpoint d ≤ y)
include hy in
theorem correctedFlat_dY_H (hy' : y < releaseStart d) :
    dY (H w) (y, eta) / H w (y, eta) = correctedFlatSlope w eta y := by
      rw [div_eq_iff $ ne_of_gt $ H_pos w _]
      apply (dY_hasDerivAt (H_smooth w) _).unique
      have := resetFactor_ge_half w eta y
      convert! ((hasDerivAt_id y).div_const 2).exp.mul (((((radialAmplitude_hasDerivAt _ _ _ y).mul_const $ shape eta).mul $ (((sigma_contDiff.diff _).hasDerivAt.comp y $ ((hasDerivAt_id y).sub_const d.endpoint).div_const flattenLength).mul_const $ logShape eta - log 2).exp).congr_of_eventuallyEq $ (eventually_lt_nhds hy').mono fun t ht ↦ finalAngular_before_release d eta ht.le).mul $ (((relative_contDiff $ w eta).diff $ y - correctionCenter d).hasDerivAt.comp_sub_const _ _).const_add 1) using 1
      unfold H E correctedAngular correctedFlatSlope resetFactor at *
      simp [finalAngular_before_release d eta hy'.le, flattened, angular, flattenFactor, flatteningSlope, slope_hold d.dropLength_pos $ le_trans (coreEndpoint_ge_hold d) hy] at *
      grind
abbrev finiteNumeratorConstant :=
  100 * (flattenLength + releaseConstant + correctedConstant + 20)
abbrev finiteAmplitudeConstant := exp (-(3 / 5) * flattenLength) / 4
def finiteConeConstant P m :=
  4 * finiteNumeratorConstant / finiteAmplitudeConstant * energyConstant P m
def holdRatioConstant P m :=
  axialWaitConstant P m / (2 * holdFloor m)
include ha heta hwt hh1 in
theorem hold_source_criterion (hhT : h d ≤ exp (-(holdStart d + 3 / 5)) / 8) (hsmall : 60 * exp 30 * ϰ holdRatioConstant d * coneRate d.lam < 1) (hy : holdStart d ≤ y) (hy' : y < pulseStart d) :
    let p := (y, eta); 0 < Qs w Amp p ∧ coneB w Amp p = 0 ∧ coneA w p = 2 + 2 * lam d ∧ lam d * coneRatio w Amp p ^ 2 < 1 := by
  rcases exists_nonneg_add_of_le hy with ⟨t, ht, rfl⟩
  intro p
  have hl := d.lam_nonneg
  have htw := le_of_add_le_add_left hy'.le
  choose hc hb using holdFloor_bounds d
  have hlo : holdFloor d.m * (eta ^ 2 + exp (-(1 - lam d) * t)) ≤ Qs w Amp p := by
    rw [Qs_eq_lag w ha hy'.le]
    have := angularLag_lower d d.h_nonneg hh1 (holdStart_pos d).le le_rfl heta hhT
    have hsource u (hu : u ∈ Icc 0 t) :
        (1 - lam d) * (holdFloor d.m * eta ^ 2) ≤ holdSource d d.h eta u := by
      have ht := hu.1
      have hy : dropLength d + 2 ≤ holdStart d + u := le_add_of_nonneg_right ht
      have hD : 49 / 100 ≤ NaturalAxisData.D d.h := by unfold NaturalAxisData.D
                                                       linarith
      rw [← angularSource_hold ht, OutgoingEntranceCone.angularSource,
        slope_hold d.dropLength_pos hy, dropCoefficient_hold ht]
      nlinarith [h_small d, mul_le_mul_of_nonneg_left (transportW_second_ramp _ d.h_nonneg hh1 (y := holdStart d + u) (by linarith) heta) hl, mul_le_mul hD (eta_shapeGradient_bounds heta).1 (sq_nonneg eta) $ by linarith, mul_nonneg hl $ mul_nonneg hc.le $ sq_nonneg eta]
    have hlo := linearLag_lower_barrier continuous_const
      (by fun_prop)
      (angularLag d d.h eta d.holdStart) _ (holdFloor d.m) ht (by nlinarith) hsource
    rw [angularLag_hold_formula ht, holdFormula_eq_linearLag]
    simp [primitive] at hlo
    grind
  have hQ := hlo.trans_lt' $ by positivity
  have := log_inverse_nonneg d
  have harg : lam d * t / 2 ≤ 30 := by nlinarith [lambda_log_bound d, mul_le_mul_of_nonneg_left (le_of_le_of_eq htw hwt) hl]
  have : 0 ≤ ϰ holdRatioConstant d := by
    have := P_pos d
    unfold ϰ holdRatioConstant axialWaitConstant initialAxialBound energyEnvelope pressureSourceBound pressureBound envelopeConstant
    positivity
  have hr1 : |coneRatio w Amp p| ≤ ϰ holdRatioConstant d * (1 + t) * exp (lam d * t / 2) := by
    let s := exp $ -(1 - lam d) * t / 2
    have : s ^ 2 = exp (-(1 - lam d) * t) := by
      rw [pow_two, ← exp_add]
      ring_nf
    have hqeta : 2 * holdFloor d.m * abs eta * s ≤ Qs w Amp p := by
      linarith [mul_le_mul_of_nonneg_left (show 2 * abs eta * s ≤ eta ^ 2 + exp (-(1 - lam d) * t) by nlinarith [sq_abs eta, sq_nonneg $ abs eta - s]) hc.le]
    unfold coneRatio
    rw [← div_div, abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
    grw [← hqeta]
    apply le_of_le_of_eq $ canonical_Ns_hold_ratio_bound w ha heta hh1 ht hy'.le
    unfold holdRatioConstant s
    field_simp
  let r := coneRatio w Amp p
  unfold coneRate at hsmall
  have : sqrt d.lam * abs r < 1 := by
    grw [hr1, show 1 + t ≤ 60 * (1 + log (1 / lam d)) by linarith only [le_of_le_of_eq htw hwt], harg]
    linarith only [hsmall]
  use hQ, by simp [p, coneB_before w ha hy', dropCoefficient_deriv_hold ht], by
    rw [coneA_before w $ lt_of_lt_of_le hy' $ pulseStart_le_endpoint _, radialA, slope_hold d.dropLength_pos hy]
    ring
  nlinarith only [this, sq_sqrt hl, sq_abs r, mul_nonneg (sqrt_nonneg d.lam) $ abs_nonneg r]
variable (hz : ∀ᶠ q in 𝓝 eta, totalEnergy d w (Amp q) q = 0)
include ha hy
theorem actualS_backward
    (hz : totalEnergy d w (Amp eta) eta = 0) :
    S w Amp (y, eta) =
      1 / 2 * ∫ t in Ioi y, exp t * E w (t, eta) ^ 2 := by
  let e1 := Amp eta
  have hsplit := integral_add_compl measurableSet_Iic
    (energyIntegrand_integrable d w e1 eta)
    (s := Iic y)
  rw [compl_Iic, ← show S w Amp (y, eta) = ∫ t in Iic y, energyIntegrand d w e1 eta t by
      rw [S_eq_integral w ha]
      refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
      unfold U E energyIntegrand
      rw [axial_eq_of_amplitude_eq _ Amp eta t], show (∫ t in Ioi y, energyIntegrand d w e1 eta t) = -(1 / 2) * ∫ t in Ioi y, exp t * E w (t, eta) ^ 2 by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          unfold energyIntegrand E
          rw [axial_after_pulse $ le_trans hy ht.le]
          ring] at hsplit
  linarith [hsplit.trans hz]
include heta hwt hz
theorem releaseVelocityRatio_abs_le (hr : releaseStart d ≤ y) :
    |Ns w Amp (y, eta)| ≤ numeratorConstant * finalAngular d (y, 0) ^ 2 := by
  set FE := ∫ t in Ioi y, exp (t - y) * finalAngular d (t, 0) ^ 2
  set FM := ∫ t in Ioi y, finalAngular d (t, 0) ^ 2
  have actualS_uniform eta (hz : totalEnergy d w (Amp eta) eta = 0) : S w Amp (y, eta) =
      exp y / 2 * FE := by
    rw [actualS_backward w ha hy hz, ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [E, corrected_eq_release d eta $ le_trans hr ht.le, exp_sub]
      field_simp
  have hPi q : Pi w (y, q) = -(1 / 2) * FM := by
    rw [Pi_eq_future_integral]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp [E, corrected_eq_release d q $ le_trans hr ht.le]
  have     : 0 ≤ FE := integral_nonneg fun t ↦ by positivity
  have : 0 ≤ FM := integral_nonneg fun t ↦ sq_nonneg _
  have : h d * FE ≤ finalAngular d (y, 0) ^ 2 := by
      have ha := div_pos (mul_pos three_pos $ h_pos d) two_pos
      have hi := setIntegral_mono_of_nonneg (fun t _ ↦ by positivity) (fun t ht ↦ le_of_le_of_eq (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (finalAngular_pos d _).le (finalAngular_release_decay hr ht.le) 2) $ exp_nonneg $ t - y) $ by rw [mul_pow, ← exp_nat_mul, mul_left_comm, ← exp_add]
                                                                                                                                                                                                                                            ring_nf) $ (integrableOn_shift_exp ha y).const_mul $ finalAngular d (y, 0) ^ 2
      rw [integral_const_mul, integral_shift_exp ha, mul_one_div, le_div_iff₀ ha] at hi
      nlinarith
  rw [show Ns w Amp _ = 2 * eta * (h d * FE - (1 / 2 + h d) * FM) by
      rw [Ns_after_endpoint w ha eta hy,
        actualS_uniform eta hz.self_of_nhds, dEta_eq_deriv $ S_smooth w ha, deriv_eq $ hz.mono actualS_uniform, deriv_const,
        hPi eta, dEta_eq_deriv $ Pi_smooth w, funext hPi, deriv_const]
      unfold velocityExponent
      field_simp
      ring, abs_mul, abs_mul, abs_two, numeratorConstant, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans (mul_le_of_le_one_left (abs_nonneg _) heta) $ abs_sub_le_iff.2 $ by
    constructor
    all_goals nlinarith [d.h_nonneg, h_lt_half d, future_square_integral_le d (le_trans (endpoint_pos d).le hy) $ le_of_eq_of_le abs_zero zero_le_one]) zero_le_two
include hK28
theorem actual_finite_ratio_bound (hy' : y ≤ releaseStart d) :
    let x := (y, eta); lam d / 4 ≤ Qs w Amp x → |coneRatio w Amp x| ≤
      ϰ finiteConeConstant d * lam d ^ 10 := by
  intro x hQ
  let e0 := (endpoint d, eta)
  let B := releaseConstant + 12 + 12 * (releaseStart d - endpoint d)
  have hnum : |Ns w Amp x| ≤
      (3 * B + 45 / 4 * correctedConstant) * finalAngular d e0 ^ 2 := by
    have heta2 := parameter_square_le_one heta
    have hD := energyDensity_pos d eta d.endpoint
    let e1 := energyDensity d eta d.endpoint
    have hcd t (hy : endpoint d ≤ t) (hy' : t ≤ releaseStart d) : exp t * E w (t, eta) ^ 2 ≤ 9 / 4 * e1 := by
      have := energyDensity_prefix_le d eta heta2 hy hy'
      dsimp [e1, energyDensity, E] at this ⊢
      nlinarith [(corrected_square_comparison w (t, eta)).2, exp_pos t]
    have hS : |S w Amp x| ≤ B * e1 ∧ |dEta (S w Amp) x| ≤ B * e1 := by
      have h0 : dEta (S w Amp) (releaseStart d, eta) = 0 := by
        rw [dEta_eq_deriv $ S_smooth w ha, deriv_eq $ hz.mono fun q hq ↦ (actualS_backward w ha (endpoint_le_releaseStart d) hq).trans $ congrArg _ $ setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [E, corrected_eq_release d q ht.le], deriv_const]
      have : |S w Amp x| ≤ ((releaseStart d - endpoint d + releaseConstant) / 2 + 12) * e1 := by
        rw [actualS_backward w ha hy hz.self_of_nhds, abs_of_nonneg $ by positivity]
        refine le_trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set ?_ (ae_of_all _ fun t ↦ by positivity) (Ioi_subset_Ioi hy).eventuallyLE) $ by norm_num) ?_
        refine IntegrableOn.congr_fun ((energyIntegrand_integrable d w (Amp eta) eta).integrableOn.const_mul $ -2) (fun t ht ↦ ?_) measurableSet_Ioi
        unfold energyIntegrand E
        rw [axial_after_pulse ht.le]
        ring
        rw [E, integral_corrected_energy]
        grind [resetEnergy_abs_le w eta heta2, postPulseEnergy_le_length d eta heta2, mul_le_mul_of_nonneg_right hK28 hD.le]
      have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t ↦ dEta (S w Amp) (t, eta)) (fun t ht ↦ (dEta_X_history (initialS_smooth d) (energyDensity_smooth w ha) (t, eta)).hasDerivWithinAt)
        (C := 12 * e1) (fun t ht ↦ by
          rw [(dEta_hasDerivAt (energyDensity_smooth w ha) (t, eta)).unique $ ((dEta_hasDerivAt (U_smooth d ha) (t, eta)).pow 2).sub $ ((correctedEta_hasDerivAt w eta t).pow 2).div_const 2, U_after_endpoint Amp eta $ le_trans hy ht.1]
          simp [X, abs_of_pos $ E_pos w _]
          nlinarith [hcd t (le_trans hy ht.1) ht.2.le, mul_le_mul_of_nonneg_left (show |correctedEtaSlope w eta t| ≤ 5 by grind [(reset_ratio_bounds w eta t).2, etaRate_bound d eta t])
            $ mul_nonneg (exp_nonneg t) $ sq_nonneg $ E w (t, eta)]) _ ⟨hy', le_rfl⟩
      simp [h0] at this
      constructor
      all_goals nlinarith [releaseConstant_pos]
    have hdiv z (hz : abs z ≤ B * e1) :
        |z / exp y| ≤ B * finalAngular d e0 ^ 2 := by
      rw [abs_div, abs_exp, div_le_iff₀ $ exp_pos y]
      unfold e1 energyDensity at hz
      nlinarith [exp_le_exp_of_le hy, mul_nonneg (nonneg_of_mul_nonneg_left (oc_nn hS.1) hD) $ sq_nonneg $ finalAngular d e0]
    have hP := corrected_bounds_of_small w heta hK28
      (by linarith [endpoint_pos d]) hy'
    simp [abs_div, div_le_iff₀ $ sq_pos_of_pos $ E_pos w (y, eta)] at hP
    have := mul_le_mul_of_nonneg_left (show E w x ^ 2 ≤ 9 / 4 * finalAngular d e0 ^ 2 by
      have hd := hcd y hy hy'
      unfold e1 energyDensity at hd
      nlinarith [exp_pos d.endpoint, exp_le_exp_of_le hy])
      correctedConstant_pos.le
    refine le_of_eq_of_le ?_ $ le_trans (normalized_axial_bound d heta ⟨hdiv _ hS.1, hdiv _ hS.2⟩ hP) ?_
    rw [Ns_after_endpoint w ha eta hy]
    dsimp only [x]
    ring_nf
    linarith
  have hend := finalAngular_before d eta le_rfl ▸ pulse_angular_small hwt d.pulseLength_pos.le eta
  have := finalAngular_pos d e0
  have q1 := E_pos w x
  have hl0 := lam_pos d
  have : 0 < finiteNumeratorConstant := by linarith [flattenLength_pos, releaseConstant_pos, correctedConstant_pos]
  rw [coneRatio, abs_div, abs_of_pos $ mul_pos q1 $ lt_of_lt_of_le (by linarith) hQ]
  calc
    _ ≤ finiteNumeratorConstant / lam d * finalAngular d e0 ^ 2 /
        (finiteAmplitudeConstant * finalAngular d e0 * lam d ^ 18 * (lam d / 4)) := by
      gcongr
      grw [hnum]
      gcongr
      rw [le_div_iff₀' hl0]
      unfold B releaseStart flattenEnd uniformWait
      nlinarith [flattenLength_pos, releaseConstant_pos, correctedConstant_pos, lambda_log_bound d, lam_lt d]
      let e2 := y - endpoint d
      have he : exp (-(3 / 5) * flattenLength) * lam d ^ 18 ≤ exp (-(1 / 2 + lam d) * e2) := by
        rw [← exp_log_inverse_nat hl0 18, ← exp_add, exp_le_exp]
        unfold releaseStart flattenEnd uniformWait at hy'
        linarith [mul_le_mul_of_nonneg_right (show 1 / 2 + lam d ≤ 3 / 5 by linarith [lam_lt d]) $ sub_nonneg_of_le hy]
      have hflat : 2⁻¹ ≤ flattenFactor d x := by
        have hJ : 0 ≤ logShape eta := log_nonneg $ by nlinarith
        let e1 := e2 / flattenLength
        have he := exp_le_exp_of_le $ show -log 2 ≤ sigma e1 * (logShape eta - log 2) by linarith [mul_le_mul_of_nonneg_right (sigma_le_one e1) $ le_of_lt $ log_pos one_lt_two, mul_nonneg (sigma_nonneg e1) hJ]
        rwa [exp_neg, exp_log two_pos] at he
      change _ ≤ finalAngular d x * resetFactor w eta y
      rw [finalAngular_before_release d eta hy']
      unfold flattened
      rw [show angular _ _ _ x = finalAngular d (endpoint d, eta) * exp (-(1 / 2 + lam d) * e2) by
          rw [finalAngular_before d eta le_rfl]
          unfold angular
          rw [radialAmplitude_hold d.dropLength_pos (coreEndpoint_ge_hold d) hy]
          ring]
      have := resetFactor_ge_half w eta y
      grw [← he, ← hflat, ← this]
      unfold finiteAmplitudeConstant
      linarith
    _ = 4 * finiteNumeratorConstant / finiteAmplitudeConstant *
        (finalAngular d e0 / lam d ^ 20) := by
      field_simp
    _ ≤ _ := by
      grw [hend]
      unfold finiteConeConstant
      apply le_of_eq
      grind
omit hy in
include hy' in
theorem corrected_tail_cone (hreset : (2 * resetJetConstant + 2) * K * lam d ^ 27 ≤ 1 / 4) (hfinite : ϰ finiteConeConstant d * lam d ^ 10 ≤ 1 / 4) (hrelease : ϰ releaseConeConstant d * lam d ^ 29 ≤ 1 / 4) (hy : endpoint d < y) (hinit : lam d / 4 ≤ Qs w Amp (endpoint d, eta)) :
    let x := (y, eta); 2 < coneA w x ∧ ConeMargins w Amp x := by
  intro x
  have := lam_lt d
  have hl0 := lam_pos d
  have hB : coneB w Amp x = 0 := by
    simp [x, coneB, dY_eq_deriv $ U_smooth d ha, deriv_eq $ (eventually_gt_nhds hy).mono fun t ht ↦ U_after_endpoint Amp eta ht.le]
  replace hy := hy.le
  have heta2 := parameter_square_le_one heta
  have := mul_le_mul_of_nonneg_left hreset d.lam_nonneg
  have hgeo t : -1 ≤ correctedFlatSlope w eta t ∧ correctedFlatSlope w eta t < 0 := by
    grind [(reset_ratio_bounds w eta t).1, flatteningSlope_bounds d t eta heta2, coefficient_scale_nonneg w]
  obtain ⟨hQ, hA, hratio⟩ : 0 < Qs w Amp x ∧ (2 < coneA w x ∧ coneA w x ≤ 4) ∧
      |coneRatio w Amp x| ≤ 1 / 4 := by
    by_cases hyr : y < releaseStart d
    have hQ : lam d / 4 ≤ Qs w Amp x := by
      refine image_le_of_deriv_right_lt_deriv_boundary (B := fun t ↦ Qs w Amp (t, eta)) continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const _ _ _) hinit (fun t ↦ Qs_hasDerivAt w ha (t, eta)) (fun t ht hq ↦ ?_) ⟨hy, hyr.le⟩
      rw [← hq, Sq_formula, W_after_endpoint d ha eta ht.1, U_after_endpoint Amp eta ht.1, correctedFlat_dY_H w ht.1 ht.2, (dEta_hasDerivAt (E_smooth w) (t, eta)).unique $ correctedEta_hasDerivAt w eta t, mul_div_cancel_left₀ _ (E_pos w _).ne']
      choose hr1 hr2 using reset_ratio_bounds w eta t
      have hD : 0 ≤ axialExponent d.h := by
        unfold axialExponent
        linarith [h_lt_half d]
      linarith [mul_nonpos_of_nonneg_of_nonpos hD $ le_of_eq_of_le (by unfold etaRate
                                                                       ring : eta * etaRate d eta t = _) $ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos_of_le $ sigma_le_one $ (t - endpoint d) / flattenLength) $ show 0 ≤ 2 * eta ^ 2 / (1 + eta ^ 2) by positivity, le_trans (le_abs_self _) $ abs_mul_le_of_le (show |axialExponent d.h * eta| ≤ 1 / 2 by
          rw [abs_mul, abs_of_nonneg hD, axialExponent]
          nlinarith [h_pos d, abs_nonneg eta]) hr2, flatteningSlope_bounds d t eta heta2, abs_le.mp hr1, h_small d, mul_neg_of_neg_of_pos (hgeo t).2 hl0]
    use by linarith, by
      rw [coneA, correctedFlat_dY_H w hy hyr]
      grind, le_trans (actual_finite_ratio_bound w ha heta hK28 hwt hy hz hyr.le hQ) hfinite
    push_neg at hyr
    choose hL0 hkey using normalizedLag_lower w eta hwt hy' hyr
    have hq : Qs w Amp x = normalizedLag d w eta y := by
      have hI q : I w (y, q) = history d w q y := by
        rw [I_eq_integral, history_eq_integral w q $ le_trans (endpoint_pos d).le hy]
        rfl
      have hH q : history d w q y = (∫ t in d.releaseStart..y, releaseWeight d t) + releaseWeight d d.releaseStart / (1 - lam d) := by
        rw [integral_eq_sub_of_hasDerivAt (fun _ ht ↦ history_hasDerivAt_release w q $ (uIcc_of_le hyr ▸ ht).1) $ (releaseWeight_contDiff d).continuous.intervalIntegrable _ _, history_at_release, sub_add_cancel]
      rw [Qs_integrated, W_after_endpoint d ha eta hy, J_after_endpoint w Amp eta hy, dEta_J_after_endpoint w ha eta hy, dEta_eq_deriv $ I_smooth w, funext fun q ↦ (hI q).trans $ hH q, deriv_const, show X x * H w x = _ from angularWeight_eq w x, hI]
      simp only [x, E, corrected_eq_release d eta hyr, normalizedLag, releaseWeight]
      ring
    use hq ▸ hL0
    constructor
    rw [coneA_eq_E_derivative, (uniqueDiffWithinAt_Ici y).eq_deriv _ (dY_hasDerivAt (E_smooth w) x).hasDerivWithinAt $ (finalAngular_hasDerivAt_on_release d 0 hyr).hasDerivWithinAt.congr_of_mem (fun t ht ↦ by rw [E, corrected_eq_release d eta $ le_trans hyr ht]) self_mem_Ici, E, corrected_eq_release d eta hyr, mul_div_assoc, mul_div_cancel_left₀ _ (finalAngular_pos d _).ne']
    grind [profileSlope, releaseSlope_bounds d $ y - releaseStart d, tail_taper_log_derivative d $ y - tailStart d]
    rw [coneRatio, hq, E, corrected_eq_release d eta hyr]
    have hden := mul_pos (finalAngular_pos d (y, 0)) hL0
    apply le_trans' hrelease
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    apply le_trans $ releaseVelocityRatio_abs_le w ha heta hwt hy hz hyr
    unfold releaseConeConstant
    field_simp
    rw [le_div_iff₀ releaseLowerConstant_pos]
    linarith [mul_le_mul_of_nonneg_left hkey $ mul_nonneg (by unfold numeratorConstant envelopeConstant
                                                              positivity : 0 ≤ numeratorConstant) (finalAngular_pos d (y, 0)).le]
  unfold ConeMargins firstMargin secondMargin
  simp [hB]
  use hA.1, hQ, by linarith
  nlinarith [abs_le.mp hratio]
end TailCone

-- === NavierStokes.OutgoingCone ===
namespace OutgoingCone
open TailCone UniformCone
variable (d)
def cleanEnd := tailStart d + 1 / 2
def trueWindow :=
  Icc (holdStart d) (cleanEnd d) ×ˢ uIcc1
abbrev CleanOutgoingCone {d} (w : ResetWitness d K) XR left :=
  (∀ p ∈ Icc left (cleanEnd d) ×ˢ uIcc1,
    RelaxedAt w (amplitude d w.coefficients) XR p) ∧ ∀ p ∈ trueWindow d,
    RelaxedAt w (amplitude d w.coefficients) XR p ∧ 2 < normalV w (amplitude d w.coefficients) p
def heightThreshold m lam :=
  OutgoingEntranceCone.heightThreshold m lam ⊓ lam / 100000
theorem exists_ordered_profile_cone :
    ∃ M : ℝ, 0 < M ∧ ∀ m, M ≤ m → ∀ P,
      amplitudeThreshold m ≤ P → ∀ K, 0 < K →
      ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ F : OutgoingProfile.Profile,
        F.data.core.P = P → F.data.core.m = m → F.coefficientBound = K →
        F.data.core.wait = 60 * log (1 / F.data.core.lam) →
        F.data.core.lam < lam0 → F.data.h ≤ heightThreshold m F.data.core.lam →
          ∃ XR0 : ℝ, 0 < XR0 ∧ ∀ XR, XR0 < XR → CleanOutgoingCone F.reset XR (-5) := by
  have h0 : 0 < 4 * stepBound / dropThreshold := div_pos (by linarith [stepBound_ge_one]) dropThreshold_pos
  refine ⟨_, h0, ?_⟩
  intro m hm P hP K hK
  choose rate hrate Hrate using exists_rate_threshold $ combinedConstant P m K
  have hpow (C : ℝ) k : ∀ᶠ lam in 𝓝 0, C * lam ^ (k + 1) ≤ 1 / 4 :=
    (Continuous.tendsto' (by fun_prop) 0 0 $ by simp).eventually_le_const $ by norm_num
  choose lam0 hlam0 Hlam using mem_nhdsGT_iff_exists_Ioo_subset.mp $ ((coneRate_tendsto_zero.const_mul $ 60 * exp 30 * holdRatioConstant P m).eventually_lt_const $ lt_of_eq_of_lt (mul_zero _) one_pos).and $ ((((((coneRate_tendsto_zero.const_mul $ directionErrorConstant P m K).add $ continuousWithinAt_id.const_mul $ directionMainErrorConstant P m).add $ continuousWithinAt_id.const_mul $ shearErrorConstant P m).add continuousWithinAt_id).mul_const $ coneErrorBudget (6 / 5 * mainBound) (6 / 5 * mainFirstBound)).eventually $ gt_mem_nhds $ show _ < 1 / 100 by norm_num).and $ eventually_nhdsWithin_of_eventually_nhds $ (hpow (finiteConeConstant P m) 9).and $ (hpow (releaseConeConstant P m) 28).and $ (hpow ((2 * resetJetConstant + 2) * K) 26).and $ (hpow K 27).and $ (hpow (entranceRatioBound P m ^ 2) 0).and $ (hpow (angularErrorConstant P m) 0).and $ (eventually_lt_nhds hrate).and $ eventually_lt_nhds $ show 0 < 1 / 100000 by norm_num
  use lam0, hlam0
  rintro ⟨d, K, w⟩ rfl rfl rfl hwait hlam hh
  have hl0 := lam_pos d
  choose hhold hb hfinite hrelease hreset hK28 hentrance hnum hrate' hsmall using Hlam ⟨hl0, hlam⟩
  simp only [heightThreshold, OutgoingEntranceCone.heightThreshold, le_min_iff, ← holdStart_eq_entranceTime, and_assoc] at hh
  choose hh1 hh4 hhT hhTiny using hh
  have h120 : lam d ≤ 1 / 120 := by linarith
  let Amp := amplitude d w
  have ha := amplitude_contDiff d w.smooth
  have hsc : combinedScale d K ≤ 1 / 1000 := Hrate _ hl0 hrate'
  have Hmid : ∀ {y eta}, holdStart d ≤ y → y ≤ endpoint d → abs eta ≤ 1 → let p := (y, eta); (pulseStart d < y → lam d / 4 ≤ Qs w Amp p) ∧ 2 < coneA w p ∧ ConeMargins w Amp p := by
    intro y eta hyH hy' heta
    simp only [ConeMargins, firstMargin, secondMargin]
    by_cases hyB : y < pulseStart d
    choose hQ hB hA hr using hold_source_criterion w ha heta hwait hh1 hhT hhold hyH hyB
    rw [hB, hA]
    grind
    rcases exists_nonneg_add_of_le $ le_of_not_gt hyB with ⟨y, hy, rfl⟩
    choose h1 h2 _ h3 using amplitude_spec w hK h120 hwait hsc eta $ parameter_square_le_one heta
    have hamp := abs_le.mpr ⟨by linarith, le_of_lt h2⟩
    choose hq he using actual_component_errors w ha heta hK28 hwait hamp (by linarith) hy hsmall hhTiny hy' h120 rfl hnum h3
    have e0 := mul_nonneg d.lam_nonneg hy
    have hs := shearB_main_error w ha heta hamp hy hy' h120
    have := perturbed_cone_margins d.lam_nonneg (mul_nonneg (by linarith) $ mainPulse_nonneg e0) (abs_mul_le_of_le hamp $ mainPulse_abs_le $ lam d * y) (derivativeCoefficient_le hsmall hhTiny eta) (by linarith [mul_le_mul_of_nonneg_left (mainPulse_deriv_le_one e0) $ show 0 ≤ Amp eta by linarith]) (abs_mul_le_of_le hamp $ main_first_le $ lam d * y) (le_add_of_nonneg_of_le (oc_nn he) hs) (le_add_of_le_of_nonneg he $ oc_nn hs) hb
    rw [coneA, H_radial_ratio_pulse w hy hy']
    grind
  have Hlate {y eta} (h1 : holdStart d ≤ y) hy' heta := if hy : y ≤ endpoint d then (Hmid h1 hy heta).2 else corrected_tail_cone w ha heta hK28 hwait hy' (((constantTerm_contDiff d w.smooth).continuous.continuousAt.eventually_lt_const $ (numerical_coefficient_bounds w hK h120 hwait hsc eta $ parameter_square_le_one heta).2.2.2.2.1.trans_lt $ by norm_num).mono $ amplitude_totalEnergy_zero d w) hreset hfinite hrelease (lt_of_not_ge hy) $ (Hmid (coreEndpoint_ge_hold d) le_rfl heta).1 $ lt_add_of_pos_right _ d.pulseLength_pos
  have hsrc : ∀ p ∈ Icc (-5) (cleanEnd d) ×ˢ uIcc1, 0 < coneA w p ∧ ConeMargins w Amp p := by
    rintro ⟨y, eta⟩ hp
    have heta := abs_le.mpr hp.2
    by_cases hy0 : y ≤ 0
    unfold ConeMargins firstMargin secondMargin
    rw [coneA_before w $ lt_of_le_of_lt hy0 $ endpoint_pos d, coneB_before w ha $ lt_of_le_of_lt hy0 $ pulseStart_pos _, dropCoefficient_deriv_early $ by linarith, canonical_Qs_ideal w ha hy0]
    norm_num [radialA, slope_ideal d.dropLength_pos hy0]
    use lt_of_lt_of_le one_pos $ idealAngularLag_lower d.h_nonneg hh1 heta, lt_of_le_of_lt (neg_nonpos_of_nonneg $ by positivity) two_pos
    have hy0' := le_of_not_ge hy0
    by_cases hyH : y ≤ holdStart d
    swap
    exact (Hlate (le_of_not_ge hyH) hp.1.2 heta).imp_left two_pos.trans
    have := actual_preliminary_margins w ha hh1 (by
      unfold amplitudeThreshold at hP
      norm_num [dropLength, add_assoc]
      nlinarith only [hP]) hhT ((div_le_comm₀ (lt_of_lt_of_le h0 hm) dropThreshold_pos).2 hm) (by simpa [mul_comm] using hentrance) ⟨⟨hy0', hyH⟩, hp.2⟩
    and_intros
    rw [coneA_before w $ lt_of_le_of_lt (le_trans hyH $ pulseStart_ge_hold d) $ lt_add_of_pos_right _ d.pulseLength_pos, radialA]
    linarith only [(slope_bounds d y).2]
    rw [Qs_eq_lag w ha $ le_trans hyH $ pulseStart_ge_hold d]
    have := coneFloor_pos
    exact (angularLag_lower _ d.h_nonneg hh1 hy0' hyH heta hhT).trans_lt' $ by positivity
    linarith
    linarith
  have := compact_normalized_cone_gap (isCompact_Icc.prod isCompact_Icc) (c := normalP w Amp 1) (j := normalJ w Amp 1) (v := normalV w Amp) ?_ ?_ ?_
    fun p hp ↦ have ⟨ha0, hq, hf, hs⟩ := hsrc p hp
      have h1 : 0 < p1 1 w Amp p := div_pos (mul_pos (mul_pos one_pos $ exp_pos _) hq) $ L_pos d.h_nonneg d.h_lt_half $ parameter_square_le_one $ abs_le.mpr hp.2
      ⟨mul_pos h1 $ sub_pos_of_lt $ (div_lt_one ha0).mpr $ lt_of_sub_pos hf, lt_of_lt_of_eq (mul_pos (pow_pos h1 2) $ mul_pos (add_pos_of_pos_of_nonneg one_pos $ sq_nonneg $ coneB w Amp p / coneA w p) $ sub_pos_of_lt hs) $ by
        have := ha0.ne'
        unfold secondMargin normalP normalJ sourceC sourceJ normalV
        field_simp
        ring⟩
  choose gap p0 hgap hp0 Hcone using this
  use p0 + 1, by linarith
  intro XR hXR
  refine (fun H ↦ ⟨H, ?_⟩) ?_
  intro p hp
  have := Hcone XR (by linarith) _ hp
  simp only [normalP, normalJ, ← mul_assoc, ← p1_dilation] at this
  grind [hsrc _ hp, normalP, normalJ]
  rintro p ⟨⟨h1, h2⟩, h3⟩
  use H p ⟨⟨by linarith [holdStart_pos d], h2⟩, h3⟩
  have h := (Hlate h1 h2 $ abs_le.mpr h3).1
  exact lt_of_lt_of_le h $ le_mul_of_one_le_right (by linarith) $ le_add_of_nonneg_right $ sq_nonneg _
  all_goals have := (Qs_smooth w ha).continuous
            have := (Ns_smooth w ha).continuous
            have := (E_smooth w).continuous
            have := (H_smooth w).continuous
            have := (dY_smooth $ H_smooth w).continuous
            have := (dY_smooth $ U_smooth d ha).continuous
            delta normalP normalJ sourceC sourceJ normalV p1 physicalX X coneRatio coneA coneB
            fun_prop (disch := intro p hp; apply LT.lt.ne'; first | exact (hsrc p hp).1 | exact L_pos d.h_nonneg d.h_lt_half $ parameter_square_le_one $ abs_le.mpr hp.2 | exact mul_pos (E_pos w p) (hsrc p hp).2.1 | exact H_pos w p | exact E_pos w p)
end OutgoingCone

end NavierStokes
end
