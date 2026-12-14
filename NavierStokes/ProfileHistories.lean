import NavierStokes.SimilarityAnsatz
import PDE.JetAlgebra.FlatCutoff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Outgoing schedules and profile histories

Similarity stress exponents and source formulas, the outgoing pulse schedule with its moment
correction, tail schedules with release and flattening, and the profile history fields
`M, I, J, S, W` together with their lags.
-/

noncomputable section
namespace NavierStokes
open scoped ContDiff
open Filter Function MeasureTheory Set Polynomial Real Topology
-- === NavierStokes.StressAlgebra ===
namespace StressAlgebra
variable (h : ℝ)
def axialExponent := 1 / 2 - h
def velocityExponent := 1 / 2 + h
def coordinateFactor (η : ℝ) := 1 - η ^ 2
def angularSource h η x W U H Hx Heta :=
  -W * x * Hx - h * (1 - 2 * η * U) * H -
    (axialExponent h * η + coordinateFactor η * U) * Heta
def axialSource h η x W U Ux Ueta P Px Peta :=
  -W * x * Ux - velocityExponent h * (1 - 2 * η * U) * U -
    (axialExponent h * η + coordinateFactor η * U) * Ueta -
    coordinateFactor η * Peta + 4 * velocityExponent h * η * P + 2 * η * x * Px
end StressAlgebra
-- === NavierStokes.OutgoingSchedule ===
namespace OutgoingSchedule
open FlatCutoff LocalizedMomentRepair intervalIntegral
attribute [local grind] mem_uIcc
variable {y m : ℝ}
section
variable (x)
def sigma :=
  edge 1 x / (edge 1 x + edge 1 (1 - x))
theorem sigma_denom_pos :
    0 < edge 1 x + edge 1 (1 - x) := by
  grind [edge, exp_pos]
theorem sigma_nonneg : 0 ≤ sigma x := by
  unfold sigma edge
  positivity
theorem sigma_le_one : sigma x ≤ 1 :=
  (div_le_one $ sigma_denom_pos x).mpr $ le_add_of_nonneg_right $ edge_nonneg 1 _
end
@[fun_prop] theorem sigma_contDiff : ContDiff ℝ ∞ sigma := by
  have := edge_contDiff (n := ⊤) one_pos
  have h x := ne_of_gt $ sigma_denom_pos x
  unfold sigma
  fun_prop
theorem sigma_zero (hx : x ≤ 0) : sigma x = 0 := by
  grind [sigma, edge_of_nonpos]
theorem sigma_one (hx : 1 ≤ x) : sigma x = 1 := by
  grind [sigma, edge_of_nonpos, edge_pos]
attribute [local grind] sigma_zero sigma_one
def primitive (g : Rfn) y := ∫ t in 0..y, g t
variable {g : Rfn}
theorem primitive_hasDerivAt (hg : Continuous g) y :
    HasDerivAt (primitive g) (g y) y :=
  (hg.integral_hasStrictDerivAt 0 y).hasDerivAt
@[fun_prop] theorem primitive_contDiff (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (primitive g) :=
  contDiff_infty_iff_deriv.2 ⟨fun y ↦ (primitive_hasDerivAt hg.continuous y).differentiableAt, by rwa [funext fun y ↦ (primitive_hasDerivAt hg.continuous y).deriv]⟩
theorem primitive_increment (hg : Continuous g) a b c
    (hc : ∀ t ∈ uIcc a b, g t = c) :
    primitive g b = primitive g a + (b - a) * c := by
  unfold primitive
  rw [← integral_add_adjacent_intervals (hg.intervalIntegrable 0 a) $ hg.intervalIntegrable a b, integral_congr hc]
  simp
def slope dropLength lam y :=
  3 / 5 * (1 - sigma y) - lam * sigma (y - (dropLength + 1))
theorem slope_sub_continuous dropLength lam : Continuous (slope dropLength lam · - 1 / 2) :=
  by unfold slope
     fun_prop
theorem slope_drop (hy : 1 ≤ y) (hy' : y ≤ dropLength + 1) :
    slope dropLength lam y = 0 := by
  unfold slope
  grind
theorem slope_ideal (hd : 0 < dropLength) (hy : y ≤ 0) :
    slope dropLength lam y = 3 / 5 := by
  unfold slope
  grind
theorem slope_hold (hd : 0 < dropLength)
    (hy : dropLength + 2 ≤ y) : slope dropLength lam y = -lam := by
  unfold slope
  grind
def logAmplitude dropLength lam :=
  primitive (slope dropLength lam · - 1 / 2)
def radialAmplitude P dropLength lam y :=
  P * exp (logAmplitude dropLength lam y)
def shape (eta : ℝ) := (1 + eta ^ 2)⁻¹
theorem radialAmplitude_contDiff :
    Sm $ radialAmplitude P dropLength lam := by
  unfold Sm radialAmplitude logAmplitude slope
  fun_prop
section
variable (P dropLength lam)
def angular (p : R2) :=
  radialAmplitude P dropLength lam p.1 * shape p.2
theorem shape_pos eta : 0 < shape eta := by
  unfold shape
  positivity
theorem shape_contDiff : Sm shape := by
  unfold Sm shape
  fun_prop (disch := intro
                     positivity)
@[fun_prop] theorem angular_contDiff :
    ContDiff ℝ ∞ (angular P dropLength lam) :=
  (radialAmplitude_contDiff.comp contDiff_fst).mul
    $ shape_contDiff.comp contDiff_snd
theorem radialAmplitude_hasDerivAt y :
    HasDerivAt (radialAmplitude P dropLength lam)
      (radialAmplitude P dropLength lam y * (slope dropLength lam y - 1 / 2)) y := by
  unfold radialAmplitude logAmplitude
  simpa [mul_assoc] using (primitive_hasDerivAt (slope_sub_continuous dropLength lam) y).exp.const_mul P
end
theorem angular_pos (hP : 0 < P) {dropLength lam p} :
    0 < angular P dropLength lam p := by
  unfold angular radialAmplitude shape
  positivity
theorem angular_ideal {dropLength lam eta P} (hd : 0 < dropLength) (hy : y ≤ 0) :
    angular P dropLength lam (y, eta) = P * shape eta * exp (y / 10) := by
  unfold angular radialAmplitude logAmplitude
  rw [primitive_increment (slope_sub_continuous dropLength lam) 0 y $ 1 / 10]
  unfold primitive
  simp
  ring_nf
  grind [slope_ideal]
theorem radialAmplitude_hold {dropLength lam a P} (hd : 0 < dropLength) (ha : dropLength + 2 ≤ a) (hay : a ≤ y) :
    radialAmplitude P dropLength lam y =
      radialAmplitude P dropLength lam a * exp (-(1 / 2 + lam) * (y - a)) := by
  unfold radialAmplitude logAmplitude
  rw [primitive_increment (slope_sub_continuous dropLength lam) a y $ -(1 / 2 + lam), exp_add]
  ring
  grind [slope_hold]
def dropCoefficient m y :=
  if y ≤ 1 then 4 else 4 * (1 - sigma (log y / m))
theorem dropCoefficient_early m (hy : y ≤ 1) :
    dropCoefficient m y = 4 := if_pos hy
section
variable (hm : 0 < m)
include hm
theorem dropCoefficient_eq (hy : 0 < y) :
    dropCoefficient m y = 4 * (1 - sigma (log y / m)) := by
  grind [dropCoefficient, mul_nonpos_of_nonpos_of_nonneg, log_nonpos, inv_nonneg]
theorem dropCoefficient_contDiff :
    ContDiff ℝ ∞ (dropCoefficient m) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge y 1 with hy | hy
  exact contDiffAt_const.congr_of_eventuallyEq $ (gt_mem_nhds hy).mono fun t ht ↦ dropCoefficient_early m ht.le
  exact ContDiffAt.congr_of_eventuallyEq (by fun_prop (disch := positivity)) $ (lt_mem_nhds $ lt_of_lt_of_le one_pos hy).mono fun t ↦ dropCoefficient_eq hm
theorem dropCoefficient_late (hy : exp m ≤ y) :
    dropCoefficient m y = 0 := by
  have hy0 := lt_of_lt_of_le (exp_pos m) hy
  simp [dropCoefficient_eq hm hy0, sigma_one $ (one_le_div₀ hm).mpr $ (le_log_iff_exp_le hy0).mpr hy]
end
theorem dropCoefficient_bounds m y :
    0 ≤ dropCoefficient m y ∧ dropCoefficient m y ≤ 4 := by
  grind [dropCoefficient, sigma_nonneg, sigma_le_one]
def initialAxial m (p : R2) := dropCoefficient m p.1 * p.2
def pulseRamp := primitive (sigma $ 50 * ·)
def mainPulse z := pulseRamp z * (1 - sigma (z - 10))
@[fun_prop] theorem mainPulse_contDiff : ContDiff ℝ ∞ mainPulse := by
  unfold mainPulse pulseRamp
  fun_prop
theorem mainPulse_zero_left (hz : z ≤ 0) : mainPulse z = 0 :=
  mul_eq_zero_of_left (integral_zero_ae $ ae_of_all _ fun t ht ↦ by grind) _
theorem mainPulse_zero_right (hz : 11 ≤ z) : mainPulse z = 0 := by
  unfold mainPulse
  grind
structure Parameters where
  P : ℝ
  m : ℝ
  lam : ℝ
  wait : ℝ
  P_pos : 0 < P
  m_pos : 0 < m
  lam_pos : 0 < lam
  lam_lt : lam < 1 / 10
  wait_gt : 25 < wait
namespace Parameters
variable (c : Parameters)
def dropLength := exp c.m + 10
def holdStart := dropLength c + 2
def pulseStart := holdStart c + wait c
def pulseLength := 13 / lam c
def endpoint := pulseStart c + pulseLength c
theorem dropLength_pos : 0 < dropLength c := by
  unfold dropLength
  positivity
theorem holdStart_pos : 0 < holdStart c :=
  add_pos c.dropLength_pos two_pos
theorem pulseStart_ge_hold : holdStart c ≤ pulseStart c := by
  grind [pulseStart, wait_gt]
theorem pulseStart_pos : 0 < pulseStart c :=
  lt_of_lt_of_le c.holdStart_pos c.pulseStart_ge_hold
theorem pulseLength_pos : 0 < pulseLength c :=
  div_pos (by norm_num) c.lam_pos
variable (i : Fin 2)
def exponents :=
  if i = 0 then -(1 / 2 + lam c) else -(1 / 2 + 2 * lam c)
def lower :=
  exp $ pulseLength c - if i = 0 then 63 / 20 else 23 / 20
def upper :=
  exp $ pulseLength c - if i = 0 then 57 / 20 else 17 / 20
theorem exponents_injective : Injective c.exponents :=
  by grind [exponents, lam_pos, Injective]
theorem lower_pos : 0 < lower c i := exp_pos _
theorem lower_lt_upper : lower c i < upper c i :=
  exp_strictMono $ by grind
theorem intervals_separated j (hij : i < j) :
    upper c i ≤ lower c j :=
  exp_le_exp_of_le $ by grind
theorem main_end_lt_lower :
    exp (11 / lam c) < lower c i := exp_strictMono $ by
  have := (inv_lt_inv₀ (by norm_num) c.lam_pos).2 $ lam_lt c
  unfold pulseLength
  grind
theorem one_lt_lower : 1 < lower c i :=
  lt_trans (one_lt_exp_iff.2 $ div_pos (by norm_num) c.lam_pos) $ main_end_lt_lower c i
end Parameters
def paperParameters (P m lam : ℝ) (hP : 0 < P) (hm : 0 < m)
    (hlam : 0 < lam) (hlam' : lam < 1 / 10) : Parameters :=
  ⟨P, m, lam, 60 * log (1 / lam), hP, hm, hlam, hlam', by
    simp
    linarith [log_le_sub_one_of_pos hlam]⟩
open Parameters
variable (c : Parameters)
def prefixM :=
  4 + ∫ y in 0..pulseStart c, exp y * dropCoefficient c.m y
def prefixJ :=
  5 / 2 * sqrt 2 * P c +
    ∫ y in 0..pulseStart c,
      sqrt 2 * exp (3 * y / 2) *
        radialAmplitude c.P c.dropLength c.lam y * dropCoefficient c.m y
def pulseAmplitude :=
  radialAmplitude c.P c.dropLength c.lam c.pulseStart
def momentScale (i : Fin 2) :=
  if i = 0 then exp c.pulseStart * pulseAmplitude c
  else sqrt 2 * exp (3 * pulseStart c / 2) * pulseAmplitude c ^ 2
theorem pulseAmplitude_pos : 0 < pulseAmplitude c :=
  mul_pos c.P_pos $ exp_pos _
variable (i)
theorem momentScale_pos : 0 < momentScale c i := by
  have := pulseAmplitude_pos c
  unfold momentScale
  positivity
def prefixCoefficient :=
  (if i = 0 then prefixM c else prefixJ c) / momentScale c i
def mainMoment :=
  ∫ x in 1..exp c.pulseLength,
    x ^ exponents c i * mainPulse (lam c * log x)
def debt (amp : Rfn) eta i :=
  -(prefixCoefficient c i * eta * (1 + eta ^ 2) + amp eta * mainMoment c i)
variable (amp : Rfn) (eta x)
def correction :=
  repair c.exponents c.lower c.upper (debt c amp eta) x
theorem correction_zero_of_outside 
    (hx : ∀ i, x ∉ Ioo (lower c i) (upper c i)) :
    correction c amp eta x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ (mem_iUnion.mp $ repair_tsupport_subset_open c.lower_lt_upper h).elim hx
def pulseRatio (p : R2) :=
  amp p.2 * mainPulse (lam c * p.1) + correction c amp p.2 (exp p.1)
theorem pulseRatio_contDiff {amp}
    (ha : Sm amp) : Sm $ pulseRatio c amp := by
  have h i := repair_contDiff c.exponents c.lower c.upper $ Pi.single i 1
  unfold Sm pulseRatio correction at *
  simp_rw [repair_eq_sum_coordinate _ _ _ $ debt c amp _, debt]
  fun_prop
def axial (p : R2) :=
  initialAxial c.m p + angular c.P c.dropLength c.lam p *
    pulseRatio c amp (p.1 - pulseStart c, p.2)
theorem axial_contDiff {amp}
    (ha : Sm amp) : Sm $ axial c amp := by
  have := dropCoefficient_contDiff c.m_pos
  have := pulseRatio_contDiff c ha
  unfold Sm axial initialAxial
  fun_prop
section
variable {c amp eta}
theorem axial_before_pulse
    (hy : y ≤ pulseStart c) : axial c amp (y, eta) = dropCoefficient c.m y * eta := by
  unfold axial initialAxial pulseRatio
  simp (disch := grind [one_lt_lower, exp_le_one_iff]) [mainPulse_zero_left $ mul_nonpos_of_nonneg_of_nonpos c.lam_pos.le $ sub_nonpos_of_le hy, correction_zero_of_outside]
theorem axial_shaped_wait
    (hy : holdStart c ≤ y) (hy' : y ≤ pulseStart c) : axial c amp (y, eta) = 0 := by
  grind [axial_before_pulse, dropCoefficient_late, holdStart, dropLength, m_pos]
theorem axial_ideal (hy : y ≤ 0) :
    axial c amp (y, eta) = 4 * eta := by
  grind [axial_before_pulse, dropCoefficient_early, pulseStart_pos]
end
def radialPulse :=
  amp eta * mainPulse (lam c * log x) + correction c amp eta x
theorem radialPulse_exp y :
    radialPulse c amp eta (exp y) = pulseRatio c amp (y, eta) := by
  unfold radialPulse pulseRatio
  simp
theorem exp_weight_substitution (R : Rfn)
    a B L :
    (∫ y in B..B + L, exp ((a + 1) * (y - B)) * R (exp $ y - B)) =
      ∫ x in 1..exp L, x ^ a * R x := by
  convert integral_deriv_smul_comp_of_deriv_nonneg (g := fun x ↦ x ^ a * R x) (by fun_prop) (fun y _ ↦ (hasDerivAt_exp _).comp_sub_const y B) fun _ _ ↦ by positivity using 1
  apply integral_congr
  intro y _
  simp [add_one_mul, exp_add, ← exp_mul]
  ring
  simp
theorem axial_radial_contDiff :
    Sm fun y ↦ axial c amp (y, eta) := by
  have := dropCoefficient_contDiff c.m_pos
  have := repair_contDiff c.exponents c.lower c.upper $ debt c amp eta
  unfold Sm axial initialAxial pulseRatio correction
  dsimp
  fun_prop
section
variable (hy : pulseStart c ≤ y)
include hy
theorem angular_pulse :
    angular c.P c.dropLength c.lam (y, eta) =
      pulseAmplitude c * shape eta * exp (-(1 / 2 + lam c) * (y - pulseStart c)) := by
  unfold angular pulseAmplitude
  rw [radialAmplitude_hold c.dropLength_pos c.pulseStart_ge_hold hy]
  ring
variable {amp eta} in
theorem axial_pulse :
    axial c amp (y, eta) = angular c.P c.dropLength c.lam (y, eta) *
      radialPulse c amp eta (exp $ y - pulseStart c) := by
  unfold axial initialAxial
  simp (disch := grind [pulseStart_ge_hold c, holdStart, dropLength]) [dropCoefficient_late c.m_pos, radialPulse_exp]
theorem mass_integrand_pulse :
    exp y * axial c amp (y, eta) =
      momentScale c 0 * shape eta *
        (exp ((exponents c 0 + 1) * (y - pulseStart c)) *
          radialPulse c amp eta (exp $ y - pulseStart c)) := by
  unfold momentScale exponents
  simp [axial_pulse c hy, angular_pulse c eta hy, add_one_mul, exp_add, exp_sub]
  field_simp
end
section
variable (y : ℝ)
def massMoment :=
  4 * eta + ∫ t in 0..y, exp t * axial c amp (t, eta)
def angularMoment :=
  5 / 2 * sqrt 2 * P c * eta * shape eta +
    ∫ t in 0..y,
      sqrt 2 * exp (3 * t / 2) * angular c.P c.dropLength c.lam (t, eta) *
        axial c amp (t, eta)
end
theorem massMoment_at_pulseStart :
    massMoment c amp eta c.pulseStart = prefixM c * eta := by
  unfold massMoment prefixM
  rw [integral_congr fun t ht ↦ by rw [axial_before_pulse $ by grind [pulseStart_pos], ← mul_assoc], intervalIntegral.integral_mul_const]
  ring
variable (hy : endpoint c ≤ y)
include hy
variable {c amp eta} in
theorem axial_after_pulse : axial c amp (y, eta) = 0 := by
  have hp : pulseLength c ≤ y - pulseStart c := by grind [endpoint]
  have := (div_le_iff₀ c.lam_pos).mp hp
  simp (disch := grind [pulseLength_pos, upper, exp_lt_exp]) [axial_pulse c, radialPulse, mainPulse_zero_right, correction_zero_of_outside]
theorem weightedMoment_after_pulse (hW : Continuous W) k S :
    let F t := W t * axial c amp (t, eta)
    (∀ {t}, pulseStart c ≤ t → F t =
      S * (exp ((exponents c k + 1) * (t - pulseStart c)) * radialPulse c amp eta (exp $ t - pulseStart c))) →
    init + ∫ t in 0..pulseStart c, F t = S * (prefixCoefficient c k * eta * (1 + eta ^ 2)) →
    init + ∫ t in 0..y, F t = 0 := by
  intro F hpulse hcloses
  have := (axial_radial_contDiff c amp eta).continuous
  have := mainPulse_contDiff.continuous
  have := (repair_contDiff c.exponents c.lower c.upper $ debt c amp eta).continuous
  rw [← integral_add_adjacent_intervals (b := endpoint c) ?_ ?_,
    ← integral_add_adjacent_intervals (b := pulseStart c) ?_ ?_,
    integral_zero_ae (a := endpoint c) $ ae_of_all _ fun t ht ↦ by grind [axial_after_pulse], add_zero, integral_congr (a := pulseStart c) fun t ht ↦ hpulse $ by grind [endpoint, pulseLength_pos],
        intervalIntegral.integral_const_mul, endpoint, exp_weight_substitution _, ← add_assoc, hcloses]
  unfold radialPulse correction
  simp [mul_add]
  rw [intervalIntegral.integral_add, (integral_eq_integral_of_support_subset ?_).trans $ repair_exact c.exponents_injective c.lower_pos c.lower_lt_upper c.intervals_separated k]
  unfold debt mainMoment
  grind [intervalIntegral.integral_const_mul]
  exact support_subset_iff'.2 fun x hx ↦ mul_eq_zero_of_right _ $ correction_zero_of_outside c amp eta x fun i hi ↦ hx ⟨by grind [one_lt_lower], le_trans hi.2.le $ exp_le_exp.2 $ by grind⟩
  all_goals apply ContinuousOn.intervalIntegrable
            fun_prop (disch := grind [exp_pos])
theorem massMoment_after_pulse : massMoment c amp eta y = 0 :=
  weightedMoment_after_pulse c amp eta hy continuous_exp _ _ (mass_integrand_pulse c amp eta) $ by
      rw [← massMoment, massMoment_at_pulseStart]
      unfold prefixCoefficient shape
      simp
      have := momentScale_pos c 0
      field_simp
theorem angularMoment_after_pulse : angularMoment c amp eta y = 0 :=
  weightedMoment_after_pulse c amp eta hy (by fun_prop)
    1 (momentScale c 1 * shape eta ^ 2) (fun {t} ht ↦ by
      have : exp (3 * t / 2) * exp (exponents c 0 * (t - pulseStart c)) ^ 2 = exp (3 * pulseStart c / 2) * exp ((exponents c 1 + 1) * (t - pulseStart c)) := by
        norm_num [exponents, ← exp_add, sq]
        ring
      grind [momentScale, exponents, axial_pulse c ht, angular_pulse c eta ht]) $ by
      unfold angular
      rw [integral_congr fun t ht ↦ by rw [axial_before_pulse $ by grind [pulseStart_pos], ← mul_assoc, ← mul_assoc, mul_right_comm _ $ shape _, mul_assoc]]
      unfold prefixCoefficient prefixJ shape
      simp
      have := momentScale_pos c 1
      field_simp
end OutgoingSchedule
-- === NavierStokes.OutgoingTail ===
namespace OutgoingTail
open OutgoingSchedule Classical FlatCutoff Parameters intervalIntegral
attribute [local grind] sigma_zero sigma_one mem_uIcc
variable {y} {b : Rfn}
theorem sigma_derivative_nonneg x : 0 ≤ deriv sigma x := by
  have he : Monotone (edge 1) := by
    intro u v huv
    unfold edge
    split_ifs
    all_goals try positivity
    linarith
    simp [neg_div]
    bound
  apply Monotone.deriv_nonneg
  intro u v huv
  unfold sigma
  rw [div_le_div_iff₀ (sigma_denom_pos u) $ sigma_denom_pos v]
  nlinarith [he huv, he $ sub_le_sub_left huv 1, edge_nonneg 1 u, edge_nonneg 1 $ 1 - v]
theorem sigma_derivative_zero_left (hx : x < 0) : deriv sigma x = 0 := by
  simpa using EventuallyEq.deriv_eq $ (gt_mem_nhds hx).mono fun y hy ↦ sigma_zero hy.le
def stepBound := choose (by
  choose x0 hx0 using (sigma_contDiff.continuous_deriv $ by simp).exists_forall_ge_of_hasCompactSupport $ HasCompactSupport.intro isCompact_Icc fun x hx ↦ by
    simp at hx
    rcases lt_or_ge x 0 with h | h
    exact sigma_derivative_zero_left h
    simpa using EventuallyEq.deriv_eq $ (lt_mem_nhds $ hx h).mono fun y hy ↦ sigma_one hy.le
  exact ⟨_, le_sup_right, fun x ↦ le_trans (hx0 x) le_sup_left⟩ : ∃ S, 1 ≤ S ∧ ∀ x, deriv sigma x ≤ S)
theorem stepBound_ge_one : 1 ≤ stepBound := by
  unfold stepBound
  grind
theorem sigma_derivative_le x : deriv sigma x ≤ stepBound := by
  unfold stepBound
  grind
def flattenLength := 10 * (stepBound + 1) * log 2 + 1
theorem flattenLength_pos : 0 < flattenLength := by
  unfold flattenLength
  have := stepBound_ge_one
  positivity
def tailCoefficient := exp (-5) / (16 * (stepBound + 1))
theorem tailCoefficient_pos : 0 < tailCoefficient := by
  unfold tailCoefficient
  have := stepBound_ge_one
  positivity
theorem tailCoefficient_le : tailCoefficient ≤ exp (-5) / 16 := by
  unfold tailCoefficient
  gcongr
  linarith [stepBound_ge_one]
structure TailData where
  core : Parameters
  h : ℝ
  h_pos : 0 < h
  h_small : 2 * h < core.lam
instance : Coe TailData Parameters := ⟨TailData.core⟩
namespace TailData
variable (d : TailData)
protected abbrev lam := lam d
protected abbrev endpoint := endpoint d
protected abbrev m := m d
protected abbrev pulseStart := pulseStart d
protected abbrev lam_pos := lam_pos d
protected abbrev dropLength := dropLength d
protected abbrev holdStart := holdStart d
protected abbrev h_nonneg := le_of_lt d.h_pos
protected abbrev lam_nonneg := le_of_lt $ lam_pos d
protected abbrev lam_lt := lam_lt d
protected abbrev wait := wait d
protected abbrev pulseLength_pos := pulseLength_pos d
protected abbrev dropLength_pos := dropLength_pos d
protected abbrev P := P d
protected abbrev P_pos := P_pos d
theorem h_lt_half : h d < 1 / 2 := by
  grind [h_small, lam_lt]
theorem one_sub_h_pos : 0 < 1 - h d := by
  grind [h_lt_half]
def flattenEnd := d.endpoint + flattenLength
def uniformWait := 30 * log (1 / d.lam)
def releaseStart := flattenEnd d + uniformWait d
def longHold := 4 * log (1 / h d)
def secondRampStart := 1 + longHold d
def rampEnd := secondRampStart d + 1
theorem longHold_pos : 0 < longHold d :=
  mul_pos four_pos $ log_pos $ one_lt_one_div d.h_pos $ by grind [h_lt_half]
theorem rampEnd_pos : 0 < rampEnd d := by
  unfold rampEnd secondRampStart
  grind [longHold_pos]
def rho := tailCoefficient * h d
theorem rho_pos : 0 < rho d := mul_pos tailCoefficient_pos d.h_pos
theorem rho_lt_half : rho d < 1 / 2 := lt_trans (mul_lt_of_lt_one_left d.h_pos $ by grind [tailCoefficient_le, exp_le_one_iff]) $ h_lt_half d
theorem one_sub_rho_pos : 0 < 1 - rho d := by grind [rho_lt_half]
end TailData
open TailData
variable (d : TailData) (t)
def tailShape :=
  1 - rho d + rho d * sigma ((t - 1) / 2)
def tailShapeDeriv :=
  rho d / 2 * deriv sigma ((t - 1) / 2)
@[fun_prop] theorem tailShape_contDiff : ContDiff ℝ ∞ (tailShape d) := by
  unfold tailShape
  fun_prop
theorem tailShapeDeriv_contDiff : Sm $ tailShapeDeriv d := by
  unfold Sm tailShapeDeriv
  fun_prop
theorem tailShape_hasDerivAt :
    HasDerivAt (tailShape d) (tailShapeDeriv d t) t := by
  convert! (((sigma_contDiff.diff _).hasDerivAt.comp t $ ((hasDerivAt_id t).sub_const 1).div_const 2).const_mul _).const_add _ using 1
  unfold tailShapeDeriv
  grind
theorem tailShape_bounds :
    1 - rho d ≤ tailShape d t ∧ tailShape d t ≤ 1 := by
  unfold tailShape
  constructor
  all_goals nlinarith [rho_pos d, sigma_nonneg $ (t - 1) / 2, sigma_le_one $ (t - 1) / 2]
def releaseSlope :=
  -d.lam - (1 - d.lam) * sigma t +
    (1 - h d) * sigma (t - secondRampStart d)
theorem releaseSlope_contDiff : Sm $ releaseSlope d := by
  unfold Sm releaseSlope
  fun_prop
theorem releaseSlope_add_continuous : Continuous (releaseSlope d · + d.lam) :=
  by unfold releaseSlope
     fun_prop
section
variable {t}
theorem releaseSlope_plateau (ht : 1 ≤ t)
    (ht' : t ≤ secondRampStart d) : releaseSlope d t = -1 := by
  unfold releaseSlope
  grind
theorem releaseSlope_late (ht : rampEnd d ≤ t) :
    releaseSlope d t = -h d := by
  grind [releaseSlope, rampEnd, secondRampStart, longHold_pos]
theorem tailShape_early (ht : t ≤ 1) :
    tailShape d t = 1 - rho d := by
  unfold tailShape
  grind
theorem tailShape_late (ht : 3 ≤ t) : tailShape d t = 1 := by
  unfold tailShape
  grind
theorem tailShape_pos : 0 < tailShape d t :=
  lt_of_lt_of_le d.one_sub_rho_pos (tailShape_bounds d t).1
def releaseAdjustment :=
  primitive (releaseSlope d · + d.lam)
theorem releaseAdjustment_early (ht : t ≤ 0) :
    releaseAdjustment d t = 0 :=
  integral_zero_ae $ ae_of_all _ fun v hv ↦ by
    unfold releaseSlope secondRampStart
    grind [longHold_pos]
end
theorem tailShapeDeriv_nonneg : 0 ≤ tailShapeDeriv d t :=
  mul_nonneg (div_nonneg d.rho_pos.le zero_le_two) $ sigma_derivative_nonneg _
def tailLogSlope := -h d + tailShapeDeriv d t / tailShape d t
def tailDebt :=
  (∫ t in 0..3, exp ((1 - h d) * t) * tailShapeDeriv d t) / (1 - rho d)
theorem tailDebt_bounds :
    rho d / (1 - rho d) ≤ tailDebt d ∧
      tailDebt d ≤ exp 3 * rho d / (1 - rho d) := by
  have := (tailShapeDeriv_contDiff d).continuous
  simp_rw [tailDebt, div_le_div_iff_of_pos_right $ one_sub_rho_pos d, show rho d = ∫ t in 0..3, tailShapeDeriv d t by rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ tailShape_hasDerivAt d t) $ this.intervalIntegrable 0 3, tailShape_late d le_rfl, tailShape_early d zero_le_one]
                                                                                                                      ring, ← intervalIntegral.integral_const_mul]
  constructor
  all_goals apply integral_mono_on zero_le_three
  any_goals apply Continuous.intervalIntegrable
            fun_prop
  all_goals intro t ht
            have := tailShapeDeriv_nonneg d t
  nlinarith [one_le_exp $ mul_nonneg d.one_sub_h_pos.le ht.1]
  gcongr
  nlinarith [h_pos d, ht.1, ht.2]
theorem tailDebt_pos : 0 < tailDebt d :=
  lt_of_lt_of_le (div_pos d.rho_pos $ one_sub_rho_pos d) (tailDebt_bounds d).1
theorem tail_taper_log_derivative :
    0 ≤ tailShapeDeriv d t / tailShape d t ∧
      tailShapeDeriv d t / tailShape d t < h d / 4 := by
  have : rho d * stepBound ≤ h d / 16 := by
    have := stepBound_ge_one
    unfold rho tailCoefficient
    field_simp
    nlinarith [(by norm_num : exp (-5) ≤ 1), h_pos d, mul_le_mul_of_nonneg_left this (h_pos d).le]
  use div_nonneg (tailShapeDeriv_nonneg d t) $ le_of_lt $ tailShape_pos d,
    (div_lt_iff₀ $ tailShape_pos d ).2 $ by
      unfold tailShapeDeriv
      nlinarith [(tailShape_bounds d t).1, rho_lt_half d, h_pos d, sigma_derivative_le $ (t - 1) / 2, rho_pos d]
theorem releaseSlope_bounds :
    -1 ≤ releaseSlope d t ∧ releaseSlope d t ≤ -h d := by
  have : sigma (t - secondRampStart d) ≤ sigma t := monotone_of_deriv_nonneg sigma_contDiff.diff sigma_derivative_nonneg $ by grind [secondRampStart, longHold_pos]
  unfold releaseSlope
  constructor
  all_goals nlinarith [sigma_le_one t, sigma_nonneg $ t - secondRampStart d, h_small d, h_pos d, lam_lt d]
def releaseRate := 1 + releaseSlope d t
def releaseSource := -releaseSlope d t - h d
def initialLag := (d.lam - h d) / (1 - d.lam)
theorem initialLag_gt_h : h d < initialLag d :=
  (lt_div_iff₀ $ by linarith [lam_lt d]).mpr $ by nlinarith [h_small d, mul_pos d.h_pos d.lam_pos]
theorem releaseRate_contDiff : Sm $ releaseRate d :=
  contDiff_const.add $ releaseSlope_contDiff d
def linearLag (a b : Rfn) q t :=
  exp (-primitive a t) *
    (q + primitive (fun v ↦ exp (primitive a v) * b v) t)
theorem linearLag_hasDerivAt (ha : Continuous a) (hb : Continuous b) q t : HasDerivAt (linearLag a b q) (b t - a t * linearLag a b q t) t := by
  convert! (primitive_hasDerivAt ha t).neg.exp.mul $ (primitive_hasDerivAt ((continuous_exp.comp $ continuous_primitive (μ := volume) ha.intervalIntegrable 0).mul hb) t).const_add q using 1
  unfold linearLag primitive
  simp [exp_neg]
  ring
def releaseLag :=
  linearLag (releaseRate d) (releaseSource d) $ initialLag d
theorem release_source_nonneg : 0 ≤ releaseSource d t := by
  grind [releaseSource, releaseSlope_bounds]
theorem release_rate_bounds :
    0 ≤ releaseRate d t ∧ releaseRate d t ≤ 1 := by
  grind [releaseRate, releaseSlope_bounds, h_pos]
theorem release_rate_integral_bound :
    primitive (releaseRate d) d.rampEnd ≤ 2 := by
  have hc := (releaseRate_contDiff d).continuous
  have hi := hc.intervalIntegrable (μ := volume)
  have hI a b (hab : a ≤ b) : ∫ t in a..b, releaseRate d t ≤ b - a := by
    simpa using integral_mono_on hab (hi a b) intervalIntegrable_const fun t _ ↦ (release_rate_bounds d t).2
  have := primitive_increment hc 1 (secondRampStart d) 0 fun t ht ↦ by grind [releaseRate, releaseSlope_plateau, secondRampStart, longHold_pos]
  unfold primitive rampEnd at *
  linarith [hI 0 1 zero_le_one, hI (secondRampStart d) _ (le_add_of_nonneg_right zero_le_one), integral_add_adjacent_intervals (hi 0 (secondRampStart d)) (hi _ (secondRampStart d + 1))]
theorem releaseLag_gt_tailDebt : tailDebt d < releaseLag d d.rampEnd := lt_trans (by
    apply lt_of_le_of_lt (tailDebt_bounds d).2
    rw [div_lt_iff₀ $ one_sub_rho_pos d]
    have := rho_lt_half d
    unfold rho at *
    nlinarith [congrArg (· * h d) $ show exp 3 * exp (-5) = exp (-2) by norm_num [← exp_add], mul_pos (exp_pos $ -2) d.h_pos, exp_pos 3, mul_le_mul_of_nonneg_right tailCoefficient_le d.h_nonneg]) $ lt_of_lt_of_le (mul_lt_mul_of_pos_left (initialLag_gt_h d) $ exp_pos $ -2) $ by
  unfold releaseLag linearLag
  gcongr
  linarith [initialLag_gt_h d, h_pos d]
  linarith [release_rate_integral_bound d]
  exact le_add_of_nonneg_right $ integral_nonneg d.rampEnd_pos.le fun t _ ↦ mul_nonneg (exp_nonneg _) $ release_source_nonneg d t
def decayHold :=
  log (releaseLag d d.rampEnd / tailDebt d) / (1 - h d)
theorem decayHold_pos : 0 < decayHold d :=
  div_pos (log_pos $ (one_lt_div $ tailDebt_pos d).mpr $ releaseLag_gt_tailDebt d) d.one_sub_h_pos
theorem decayHold_hits_target :
    releaseLag d d.rampEnd * exp (-(1 - h d) * decayHold d) = tailDebt d := by
  have hq := lt_trans (tailDebt_pos d) $ releaseLag_gt_tailDebt d
  rw [decayHold, neg_mul, mul_div_cancel₀ _ d.one_sub_h_pos.ne', exp_neg, exp_log $ div_pos hq $ tailDebt_pos d]
  field_simp
def logShape eta := log $ 1 + eta ^ 2
variable (p : R2)
def flattenFactor :=
  exp $ sigma ((p.1 - d.endpoint) / flattenLength) * (logShape p.2 - log 2)
def flattened :=
  angular d.P d.dropLength d.lam p * flattenFactor d p
@[fun_prop] theorem flattened_contDiff : ContDiff ℝ ∞ (flattened d) := by
  unfold flattened flattenFactor logShape
  fun_prop (disch := intro
                     positivity)
theorem flattened_pos : 0 < flattened d p :=
  mul_pos (angular_pos d.P_pos ) $ exp_pos _
variable (eta)
def tailStart := releaseStart d + rampEnd d + decayHold d
def tailEnd := tailStart d + 3
theorem uniformWait_gt_twentyseven : 27 < uniformWait d := by
  unfold uniformWait
  simp
  linarith [log_le_sub_one_of_pos d.lam_pos, lam_lt d]
theorem releaseStart_gt_flattenEnd : flattenEnd d < releaseStart d := by
  grind [releaseStart, uniformWait_gt_twentyseven]
theorem flattenEnd_gt_core : d.endpoint < flattenEnd d :=
  lt_add_of_pos_right _ flattenLength_pos
theorem tailStart_gt_release : releaseStart d < tailStart d := by
  grind [tailStart, rampEnd_pos, decayHold_pos]
def finalAngular :=
  flattened d p * exp (releaseAdjustment d $ p.1 - releaseStart d) *
    (tailShape d (p.1 - tailStart d) / (1 - rho d))
@[fun_prop] theorem finalAngular_contDiff : ContDiff ℝ ∞ (finalAngular d) := by
  unfold finalAngular releaseAdjustment releaseSlope
  fun_prop
theorem finalAngular_pos : 0 < finalAngular d p :=
  mul_pos (mul_pos (flattened_pos d p) $ exp_pos _)
    $ div_pos (tailShape_pos d ) $ one_sub_rho_pos d
theorem finalAngular_before
    (hy : y ≤ d.endpoint) :
    finalAngular d (y, eta) = angular d.P d.dropLength d.lam (y, eta) := by
  unfold finalAngular flattened flattenFactor
  simp (disch := grind [flattenEnd_gt_core, releaseStart_gt_flattenEnd, tailStart_gt_release]) [sigma_zero $ div_nonpos_of_nonpos_of_nonneg (sub_nonpos_of_le hy) flattenLength_pos.le, releaseAdjustment_early, tailShape_early, div_self $ ne_of_gt $ one_sub_rho_pos d]
def carrier y :=
  radialAmplitude d.P d.dropLength d.lam y / 2 *
    exp (releaseAdjustment d $ y - releaseStart d)
section
variable (hy : flattenEnd d ≤ y)
include hy
theorem finalAngular_uniform :
    finalAngular d (y, eta) = carrier d y * (tailShape d (y - tailStart d) / (1 - rho d)) := by
  unfold finalAngular carrier flattened angular flattenFactor logShape shape
  simp (disch := positivity) [sigma_one $ (one_le_div flattenLength_pos (a := y - endpoint d)).2 $ by grind [flattenEnd], exp_sub, exp_log]
  field_simp
  simp
theorem finalAngular_uniform_wait (hy' : y ≤ releaseStart d) :
    finalAngular d (y, eta) = radialAmplitude d.P d.dropLength d.lam y / 2 := by
  simp (disch := grind [tailStart_gt_release]) [finalAngular_uniform d eta hy, carrier, releaseAdjustment_early, tailShape_early, div_self $ ne_of_gt $ one_sub_rho_pos d]
theorem finalAngular_eta_independent : finalAngular d (y, eta) = finalAngular d (y, 0) := by
  grind [finalAngular_uniform]
end
theorem coreEndpoint_ge_hold : holdStart d ≤ endpoint d :=
  by grind [pulseStart_ge_hold, pulseLength_pos, endpoint]
def powerConstant :=
  carrier d (tailStart d) * exp ((1 / 2 + h d) * tailStart d) / (1 - rho d)
theorem finalAngular_tail (hy : tailStart d ≤ y) :
    finalAngular d (y, eta) =
      powerConstant d * exp (-(1 / 2 + h d) * y) * tailShape d (y - tailStart d) := by
  rw [finalAngular_uniform d eta ?_]
  unfold powerConstant carrier releaseAdjustment
  rw [primitive_increment (releaseSlope_add_continuous d) (tailStart d - releaseStart d) _ $ lam d - h d, radialAmplitude_hold d.dropLength_pos ?_ hy]
  ring_nf
  simp [exp_add, exp_sub, exp_neg]
  field_simp
  all_goals grind [releaseSlope_late, tailStart, decayHold_pos, holdStart, coreEndpoint_ge_hold, flattenEnd_gt_core, releaseStart_gt_flattenEnd, tailStart_gt_release]
def weightedTailDerivative :=
  exp ((1 - h d) * t) * tailShapeDeriv d t
def tailNumerator :=
  exp (-(1 - h d) * t) *
    (primitive (weightedTailDerivative d) 3 - primitive (weightedTailDerivative d) t)
def tailLag := tailNumerator d t / tailShape d t
def holdLag :=
  releaseLag d d.rampEnd * exp (-(1 - h d) * t)
theorem holdLag_matches :
    holdLag d 0 = releaseLag d d.rampEnd ∧ holdLag d (decayHold d) = tailLag d 0 :=
  ⟨by simp [holdLag], (decayHold_hits_target d).trans $ by
    unfold tailLag tailNumerator weightedTailDerivative primitive tailDebt
    simp [tailShape_early d zero_le_one]⟩
section
variable (y eta : ℝ)
def flatteningSlope :=
  -d.lam + deriv sigma ((y - d.endpoint) / flattenLength) / flattenLength *
    (logShape eta - log 2)
theorem flatteningSlope_bounds (heta : eta ^ 2 ≤ 1) :
    -d.lam - 1 / 10 ≤ flatteningSlope d y eta ∧
      flatteningSlope d y eta ≤ -d.lam := by
  have : 0 ≤ logShape eta := log_nonneg $ by nlinarith
  have hJ1 : logShape eta ≤ log 2 := log_le_log (by positivity) $ by nlinarith
  let e0 := (y - endpoint d) / flattenLength
  have : deriv sigma e0 * (log 2 - logShape eta) / flattenLength ≤ 1 / 10 := by
    rw [div_le_iff₀ flattenLength_pos]
    unfold flattenLength
    nlinarith [sigma_derivative_le e0, stepBound_ge_one]
  have := mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (sigma_derivative_nonneg e0) flattenLength_pos.le) $ sub_nonpos_of_le hJ1
  unfold flatteningSlope
  grind
end
def profileSlope y :=
  releaseSlope d (y - releaseStart d) + tailShapeDeriv d (y - tailStart d) / tailShape d (y - tailStart d)
variable (hy : releaseStart d ≤ y)
include hy
theorem finalAngular_hasDerivAt_on_release :
    HasDerivAt (fun t ↦ finalAngular d (t, eta))
      (finalAngular d (y, eta) * (profileSlope d y - 1 / 2)) y := by
  have hflat := lt_of_lt_of_le (releaseStart_gt_flattenEnd d) hy
  convert! ((((radialAmplitude_hasDerivAt _ _ _ y).div_const 2).mul ((primitive_hasDerivAt (releaseSlope_add_continuous d) _).comp_sub_const y _).exp).mul $ ((tailShape_hasDerivAt d _).comp_sub_const y _).div_const _).congr_of_eventuallyEq $ (lt_mem_nhds hflat).mono fun t ht ↦ finalAngular_uniform d eta ht.le using 1
  rw [finalAngular_uniform d eta hflat.le, slope_hold d.dropLength_pos $ by grind [coreEndpoint_ge_hold, flattenEnd_gt_core, holdStart]]
  dsimp [profileSlope, carrier, releaseAdjustment]
  field_simp [ne_of_gt $ tailShape_pos d]
  ring
theorem finalAngular_log_hasDerivAt_on_release :
    HasDerivAt (fun t ↦ log $ finalAngular d (t, eta))
      (profileSlope d y - 1 / 2) y := by
  have hp := ne_of_gt $ finalAngular_pos d (y, eta)
  convert (finalAngular_hasDerivAt_on_release d eta hy).log hp using 1
  field_simp
end OutgoingTail
-- === NavierStokes.ProfileHistories ===
namespace ProfileHistories
open SmoothParameterIntegral intervalIntegral
abbrev Field := Point → ℝ
structure RadialDomain where
  carrier : Set Point
  isOpen : IsOpen carrier
  scale_mem : ∀ p ∈ carrier, ∀ t ∈ Icc 0 1, (t * p.1, p.2) ∈ carrier
open RadialDomain
local instance instPHCarrier : Coe RadialDomain (Set Point) := ⟨carrier⟩
section
variable (F : Field) (p : Point)
def radialPartial := fderiv ℝ F p (1, 0)
def parameterPartial := fderiv ℝ F p (0, 1)
variable (η)
def average := ∫ t in 0..1, F (t * p.1, p.2)
def primitive := ∫ x in 0..p.1, F (x, p.2)
attribute [local simp] primitive average
theorem primitive_eq_mul_average :
    primitive F p = p.1 * average F p := by
  simpa using
    (smul_integral_comp_mul_right (fun x ↦ F (x, p.2)) p.1
      (a := 0) (b := 1)).symm
theorem average_at_axis : average F (0, η) = F (0, η) := by
  simp
theorem primitive_at_axis : primitive F (0, η) = 0 := by
  simp
variable {F p} (hF : SmAt F p)
include hF
theorem radial_deriv :
    HasDerivAt (fun X ↦ F (X, p.2)) (radialPartial F p) p.1 :=
  hF.diffAt.hasFDerivAt.comp_hasDerivAt _ $ (hasDerivAt_id _).prodMk $ hasDerivAt_const _ _
theorem parameter_deriv :
    HasDerivAt (fun η ↦ F (p.1, η)) (parameterPartial F p) p.2 :=
  hF.diffAt.hasFDerivAt.comp_hasDerivAt _ $ (hasDerivAt_const _ _).prodMk $ hasDerivAt_id _
end
section
variable (D : RadialDomain) {F : Field} (hF : ContDiffOn ℝ ∞ F D) {p : Point}
theorem RadialDomain.segment_mem
    (hp : p ∈ carrier D) {x} (hx : x ∈ uIcc 0 p.1) : (x, p.2) ∈ carrier D := by
  rw [← segment_eq_uIcc, segment_eq_image] at hx
  rcases hx with ⟨θ, hT, rfl⟩
  simpa using scale_mem D p hp θ hT
variable {D}
include hF
theorem radialPartial_smooth : SmOn (radialPartial F) D := (hF.fderiv_of_isOpen D.isOpen $ by simp).clm_apply contDiffOn_const
theorem parameterPartial_smooth : SmOn (parameterPartial F) D := (hF.fderiv_of_isOpen D.isOpen $ by simp).clm_apply contDiffOn_const
theorem average_smooth : SmOn (average F) D :=
  contDiffOn_intervalIntegral_of_smoothAt D.isOpen zero_le_one fun p hp t ht ↦ (hF.contDiffAt_open D.isOpen $ scale_mem D p hp t ht).comp (p, t) $ by fun_prop
theorem primitive_smooth : SmOn (primitive F) D :=
  (funext $ primitive_eq_mul_average F) ▸ contDiffOn_fst.mul (average_smooth hF)
theorem radial_slice_continuous η :
    ContinuousOn (fun x ↦ F (x, η)) {x | (x, η) ∈ carrier D} :=
  hF.continuousOn.comp (by fun_prop) fun _ ↦ id
variable (hp : p ∈ carrier D)
include hp
theorem radialPartial_hasDerivAt :
    HasDerivAt (fun x ↦ F (x, p.2)) (radialPartial F p) p.1 :=
  radial_deriv $ hF.contDiffAt_open D.isOpen hp
theorem parameterPartial_hasDerivAt :
    HasDerivAt (fun η ↦ F (p.1, η)) (parameterPartial F p) p.2 :=
  parameter_deriv $ hF.contDiffAt_open D.isOpen hp
theorem radial_slice_intervalIntegrable :
    IntervalIntegrable (fun x ↦ F (x, p.2)) volume 0 p.1 :=
  ((radial_slice_continuous hF _).mono $ @segment_mem D _ hp).intervalIntegrable
theorem primitive_hasDerivAt :
    HasDerivAt (fun x ↦ primitive F (x, p.2)) (F p) p.1 :=
  have hs := D.isOpen.preimage $ Continuous.prodMk_left p.2
  have hc := radial_slice_continuous hF p.2
  integral_hasDerivAt_right
    (radial_slice_intervalIntegrable hF hp)
    (hc.stronglyMeasurableAtFilter hs _ hp)
    $ hc.continuousAt_open hs hp
theorem radialPartial_primitive :
    radialPartial (primitive F) p = F p :=
  (radialPartial_hasDerivAt (primitive_smooth hF) hp).unique $ primitive_hasDerivAt hF hp
theorem parameterPartial_average :
    parameterPartial (average F) p = average (parameterPartial F) p := by
  apply (parameterPartial_hasDerivAt (average_smooth hF) hp).unique
  simp [average, integral_of_le, ← integral_Icc_eq_integral_Ioc]
  refine hasDerivAt_setIntegral (D.isOpen.preimage $ Continuous.prodMk_right p.1) isCompact_Icc measurableSet_Icc le_rfl ?_ hp fun t ht ↦ parameterPartial_hasDerivAt hF $ scale_mem D p hp t ht
  exact fun η hη t ht ↦ (hF.contDiffAt_open D.isOpen $ scale_mem D _ hη t ht).comp (η, t) $ by fun_prop
theorem parameterPartial_primitive :
    parameterPartial (primitive F) p = primitive (parameterPartial F) p :=
  (parameterPartial_hasDerivAt (primitive_smooth hF) hp).unique $ by
      simpa [primitive_eq_mul_average, parameterPartial_average hF hp] using (parameterPartial_hasDerivAt (average_smooth hF) hp).const_mul p.1
end
structure Profiles (D : RadialDomain) where
  f : Field
  U : Field
  f_smooth : SmOn f D
  U_smooth : SmOn U D
  pressure0 : Rfn
  pressure0_smooth : ∀ p ∈ carrier D, SmAt pressure0 p.2
namespace Profiles
open StressAlgebra
variable (P : Profiles D)
local instance instPHProfileU : CoeFun (Profiles D) fun _ ↦ Field := ⟨U⟩
def H := fun p ↦ 2 * p.1 * f P p
def E := fun p ↦ sqrt (2 * p.1) * f P p
def transportDensity := fun p ↦ P p * H P p
def energyDensity := fun p ↦ P p ^ 2 - p.1 * f P p ^ 2
def M := primitive P
def I := primitive P.H
def J := primitive P.transportDensity
def S := primitive P.energyDensity
def Ubar := average P
def pressure := fun p ↦ pressure0 P p.2 + primitive (f P · ^ 2) p
variable {p : Point} (h)
def W := fun p ↦
  1 - 2 * axialExponent h * p.2 * Ubar P p -
    coordinateFactor p.2 * average (parameterPartial P) p
theorem H_smooth : SmOn P.H D :=
  (contDiffOn_const.mul contDiffOn_fst).mul P.f_smooth
theorem transportDensity_smooth : SmOn P.transportDensity D :=
  P.U_smooth.mul P.H_smooth
theorem energyDensity_smooth : SmOn P.energyDensity D :=
  (P.U_smooth.pow 2).sub $ contDiffOn_fst.mul $ P.f_smooth.pow 2
theorem M_smooth : SmOn P.M D := primitive_smooth P.U_smooth
theorem I_smooth : SmOn P.I D := primitive_smooth P.H_smooth
theorem J_smooth : SmOn P.J D := primitive_smooth P.transportDensity_smooth
theorem S_smooth : SmOn P.S D := primitive_smooth P.energyDensity_smooth
theorem pressure_smooth : SmOn P.pressure D :=
  .add (fun p hp ↦ ((pressure0_smooth P p hp).comp p contDiffAt_snd).contDiffWithinAt) $ primitive_smooth $ P.f_smooth.pow 2
@[fun_prop] theorem W_smooth : ContDiffOn ℝ ∞ (W P h) D := by
  have := average_smooth P.U_smooth
  have := average_smooth $ parameterPartial_smooth P.U_smooth
  unfold W Ubar coordinateFactor
  fun_prop
theorem W_formula {p} (hp : p ∈ carrier D) :
    W P h p = 1 - 2 * axialExponent h * p.2 * Ubar P p -
      coordinateFactor p.2 * parameterPartial P.Ubar p := by
  rw [Ubar, parameterPartial_average P.U_smooth hp]
  rfl
theorem XW_eq_histories p :
    p.1 * W P h p = p.1 - 2 * axialExponent h * p.2 * M P p -
      coordinateFactor p.2 * primitive (parameterPartial P) p := by
  unfold W M Ubar
  simp [primitive_eq_mul_average]
  ring
theorem primitive_eq
    (hF : SmOn F D) x (hp : (x, η) ∈ carrier D) (hg0 : g 0 = 0 := by simp [primitive_at_axis])
    (hd : ∀ x, (x, η) ∈ carrier D → HasDerivAt g (F (x, η)) x) :
    primitive F (x, η) = g x := by
  simpa [primitive, hg0] using
    integral_eq_sub_of_hasDerivAt (fun y hy ↦ hd y $ segment_mem D hp hy) $ radial_slice_intervalIntegrable hF hp
def angularSource := fun p ↦
  StressAlgebra.angularSource h p.2 p.1 (W P h p) (P p) (H P p)
    (radialPartial P.H p) $ parameterPartial P.H p
def axialSource := fun p ↦
  StressAlgebra.axialSource h p.2 p.1 (W P h p) (P p)
    (radialPartial P p) (parameterPartial P p) (pressure P p)
      (f P p ^ 2) $ parameterPartial P.pressure p
theorem angularSource_smooth : SmOn (angularSource P h) D := by
  have := radialPartial_smooth P.H_smooth
  have := U_smooth P
  have := H_smooth P
  have := parameterPartial_smooth P.H_smooth
  unfold angularSource StressAlgebra.angularSource coordinateFactor SmOn
  set U : R2 → ℝ := U P
  fun_prop
theorem axialSource_smooth : SmOn (axialSource P h) D := by
  have := radialPartial_smooth P.U_smooth
  have := U_smooth P
  have := parameterPartial_smooth P.U_smooth
  have := parameterPartial_smooth P.pressure_smooth
  have := pressure_smooth P
  have := f_smooth P
  unfold axialSource StressAlgebra.axialSource coordinateFactor SmOn
  set U : R2 → ℝ := U P
  set f : R2 → ℝ := f P
  fun_prop
def angularLag := fun p ↦ primitive (angularSource P h) p / (p.1 * H P p)
def axialLag := fun p ↦ primitive (axialSource P h) p / p.1
variable (hp : p ∈ carrier D)
include hp
theorem W_balance :
    HasDerivAt (fun x ↦ W P h (x, p.2) * x)
      (1 - 2 * axialExponent h * p.2 * P p -
        coordinateFactor p.2 * parameterPartial P p) p.1 := by
  convert! ((hasDerivAt_id _).sub $ (primitive_hasDerivAt P.U_smooth hp).const_mul _).sub $ (primitive_hasDerivAt (parameterPartial_smooth P.U_smooth) hp).const_mul _ using 2
  rw [mul_comm]
  exact XW_eq_histories P h (_, p.2)
theorem parameterPartial_H :
    parameterPartial P.H p = 2 * p.1 * parameterPartial P.f p := (parameterPartial_hasDerivAt P.H_smooth hp).unique $ (parameterPartial_hasDerivAt P.f_smooth hp).const_mul $ 2 * p.1
theorem parameterPartial_transportDensity :
    parameterPartial P.transportDensity p =
      parameterPartial P p * H P p + P p * parameterPartial P.H p :=
  (parameterPartial_hasDerivAt P.transportDensity_smooth hp).unique
    $ (parameterPartial_hasDerivAt P.U_smooth hp).mul
      $ parameterPartial_hasDerivAt P.H_smooth hp
theorem parameterPartial_energyDensity :
    parameterPartial P.energyDensity p = 2 * P p * parameterPartial P p -
      2 * p.1 * f P p * parameterPartial P.f p := by
  rw [(parameterPartial_hasDerivAt P.energyDensity_smooth hp).unique $ ((parameterPartial_hasDerivAt P.U_smooth hp).pow 2).sub $ ((parameterPartial_hasDerivAt P.f_smooth hp).fun_pow 2).const_mul _]
  ring
theorem radialPartial_pressure :
    radialPartial P.pressure p = f P p ^ 2 :=
  (radialPartial_hasDerivAt P.pressure_smooth hp).unique $ (primitive_hasDerivAt (P.f_smooth.pow 2) hp).const_add $ pressure0 P p.2
theorem parameterPartial_pressure :
    parameterPartial P.pressure p = deriv P.pressure0 p.2 +
      parameterPartial (primitive (f P · ^ 2)) p := (parameterPartial_hasDerivAt P.pressure_smooth hp).unique
    $ (pressure0_smooth P p hp).diffAt.hasDerivAt.add
      $ parameterPartial_hasDerivAt (primitive_smooth $ P.f_smooth.pow 2) hp
theorem axialLag_integrated (hX : 0 < p.1) :
    axialLag P h p = -W P h p * P p +
      axialExponent h * (M P p - p.2 * parameterPartial P.M p) / p.1 +
        (4 * h * p.2 * S P p - coordinateFactor p.2 * parameterPartial P.S p) / p.1 +
          4 * velocityExponent h * p.2 * pressure P p - coordinateFactor p.2 * parameterPartial P.pressure p := by
  have hf2 := P.f_smooth.pow 2
  rw [parameterPartial_pressure P hp, parameterPartial_primitive hf2 hp, M, S, parameterPartial_primitive P.U_smooth hp, parameterPartial_primitive P.energyDensity_smooth hp]
  rcases p with ⟨x0, η⟩
  unfold axialLag
  simp only [div_eq_iff hX.ne', add_mul, sub_mul, div_mul_cancel₀ _ hX.ne', neg_mul, mul_right_comm _ (P _)]
  apply primitive_eq (axialSource_smooth P h) _ hp
  intro x hx'
  apply ((((W_balance P h hx').mul $ radialPartial_hasDerivAt P.U_smooth hx').neg.add $
        ((primitive_hasDerivAt P.U_smooth hx').sub $ (primitive_hasDerivAt (parameterPartial_smooth P.U_smooth) hx').const_mul η).const_mul _).add $
        ((primitive_hasDerivAt P.energyDensity_smooth hx').const_mul _).sub $
        (primitive_hasDerivAt (parameterPartial_smooth P.energyDensity_smooth) hx').const_mul _).add
        ((((primitive_hasDerivAt hf2 hx').const_add $ pressure0 P η).const_mul _).mul $ hasDerivAt_id x) |>.sub
        ((((primitive_hasDerivAt (parameterPartial_smooth hf2) hx').const_add _).const_mul _).mul $ hasDerivAt_id x) |>.congr_deriv
  simp [axialSource, StressAlgebra.axialSource, energyDensity, velocityExponent, pressure, parameterPartial_pressure, parameterPartial_primitive hf2, parameterPartial_energyDensity, hx', (parameterPartial_hasDerivAt hf2 hx').unique $ by simpa using (parameterPartial_hasDerivAt P.f_smooth hx').fun_pow 2]
  unfold axialExponent
  grind
variable (hX : p.1 ≠ 0)
include hX
theorem axialLag_smoothAt : SmAt (axialLag P h) p :=
  ((primitive_smooth $ axialSource_smooth P h).contDiffAt_open D.isOpen hp).div
    contDiffAt_fst hX
variable (hH : f P p ≠ 0)
include hH
theorem angularLag_smoothAt : SmAt (angularLag P h) p :=
  ((primitive_smooth $ angularSource_smooth P h).contDiffAt_open D.isOpen hp).div
    (contDiffAt_fst.mul $ P.H_smooth.contDiffAt_open D.isOpen hp) $ by
      unfold H
      grind
theorem angularLag_integrated :
    angularLag P h p = -W P h p +
      ((1 - h) * I P p - axialExponent h * p.2 * parameterPartial P.I p -
        coordinateFactor p.2 * parameterPartial P.J p +
          2 * (h - axialExponent h) * p.2 * J P p) / (p.1 * H P p) := by
  rw [I, J, parameterPartial_primitive  P.H_smooth hp, parameterPartial_primitive  P.transportDensity_smooth hp]
  cases p
  unfold angularLag
  rw [add_div' _ _ _ ?_, div_left_inj' ?_, neg_mul, ← mul_assoc]
  dsimp
  apply primitive_eq (angularSource_smooth P h) _ hp
  intro x hx'
  apply (((W_balance P h hx').mul $ radialPartial_hasDerivAt P.H_smooth hx').neg.add $ ((((primitive_hasDerivAt P.H_smooth hx').const_mul _).sub $
        (primitive_hasDerivAt (parameterPartial_smooth P.H_smooth) hx').const_mul _).sub $
        (primitive_hasDerivAt (parameterPartial_smooth P.transportDensity_smooth) hx').const_mul _).add $
        (primitive_hasDerivAt P.transportDensity_smooth hx').const_mul _).congr_deriv
  simp [angularSource, StressAlgebra.angularSource, transportDensity, parameterPartial_transportDensity P hx']
  grind
  all_goals simp_all [H]
theorem angularLag_hasDerivAt :
    HasDerivAt (fun x ↦ angularLag P h (x, p.2))
      ((angularSource P h p * (p.1 * H P p) -
        primitive (angularSource P h) p * (H P p + p.1 * radialPartial P.H p)) /
          (p.1 * H P p) ^ 2) p.1 := by
  unfold angularLag
  simpa using
    (primitive_hasDerivAt (angularSource_smooth P h) hp).fun_div
      ((hasDerivAt_id _).fun_mul $ radialPartial_hasDerivAt P.H_smooth hp)
        $ by
          unfold H
          grind
end Profiles
end ProfileHistories
end NavierStokes
end
