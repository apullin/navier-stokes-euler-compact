import NavierStokes.SimilarityAnsatz
import PDE.Evolution.ParametricODE
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The primary amplitude ODE

Carrier frequencies, covariance weights and the pressure-projected polarization dynamics of the
wave packets, slot colorings of dyadic boxes, pulse covariance bounds, growing modes, the viscous
propagator, chart scales, the moving wave-normal frame, phase estimates, and the primary
amplitude ODE with its cone and positivity bounds.
-/

noncomputable section
namespace NavierStokes
open scoped ContDiff Topology InnerProductSpace
open Filter Function MeasureTheory Set LinearMap PiLp Real
attribute [local simp] norm_smul real_inner_smul_left inner_add_right inner_sub_right real_inner_smul_right
-- === NavierStokes.Scaling ===
namespace Scaling
def carrierFrequency (ε : ℝ) := ⌈ε ^ (-(1 / 2 : ℝ))⌉₊
variable {ε : ℝ} (he : 0 < ε)
include he
theorem carrier_frequency_sqrt_bounds :
    1 ≤ ↑(carrierFrequency ε) * sqrt ε ∧
      ↑(carrierFrequency ε) * sqrt ε ≤ 1 + sqrt ε := by
  unfold carrierFrequency
  rw [rpow_neg he.le, ← sqrt_eq_rpow]
  have := sqrt_pos.2 he
  constructor
  all_goals nlinarith [Nat.le_ceil (sqrt ε)⁻¹, Nat.ceil_lt_add_one $ inv_nonneg.2 this.le, mul_inv_cancel₀ this.ne']
theorem carrier_frequency_pos :
    0 < (carrierFrequency ε : ℝ) := by
  unfold carrierFrequency
  positivity
theorem reciprocal_frequency_bounds :
    1 / ↑(carrierFrequency ε) ≤ sqrt ε := by
  have := carrier_frequency_pos he
  field_simp
  nlinarith [carrier_frequency_sqrt_bounds he]
end Scaling
-- === NavierStokes.SmoothCovariance ===
namespace SmoothCovariance
open Matrix
variable (H : Mat2) (T : Vec2)
def cramerNumerator : Vec2 :=
  ![T 0 * H 1 1 - H 0 1 * T 1, H 0 0 * T 1 - T 0 * H 1 0]
def weights :=
  fun i ↦ cramerNumerator H T i / H.det
def StrictCone :=
  0 < cramerNumerator H T 0 * H.det ∧
  0 < cramerNumerator H T 1 * H.det
def amplitudes :=
  fun i ↦ sqrt $ weights H T i
theorem weights_pos_iff :
    (∀ i, 0 < weights H T i) ↔ StrictCone H T := by
  unfold weights StrictCone
  simp [div_pos_iff, mul_pos_iff]
theorem inverse_formula :
    H⁻¹.mulVec T = weights H T := by
  unfold weights cramerNumerator
  ext i
  fin_cases i
  all_goals
    simp [inv_def, adjugate_fin_two, mulVec]
    ring
namespace StrictCone
variable {H T} (h : StrictCone H T)
include h
theorem det_ne_zero :
    H.det ≠ 0 :=
  right_ne_zero_of_mul h.1.ne'
theorem weights_pos i :
    0 < weights H T i :=
  (weights_pos_iff H T).mpr h i
theorem amplitudes_pos i : 0 < amplitudes H T i :=
  sqrt_pos.mpr $ weights_pos h i
end StrictCone
end SmoothCovariance
-- === NavierStokes.TangentProjection ===
namespace TangentProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n n' t Kt f : E)
def pressureCoefficient :=
  (inner ℝ n Kt - inner ℝ n' t + inner ℝ n f) / inner ℝ n n

def projectedRhs (δ : ℝ) :=
  pressureCoefficient n n' t Kt f • n - (Kt + δ • t + f)
variable (n nDot u Ku f : E) {s : ℝ}

theorem pressureCoefficient_rescale rate amp (hs : s ≠ 0) :
    pressureCoefficient (s • n) ((s * rate) • nDot) (amp • u)
      ((rate * amp) • Ku) ((rate * amp) • f) =
        rate * amp / s * pressureCoefficient n nDot u Ku f := by
  simp only [pressureCoefficient, real_inner_smul_left, inner_smul_right]
  field_simp

theorem projectedRhs_rescale rate amp δ (hs : s ≠ 0) :
    projectedRhs (s • n) ((s * rate) • nDot) (amp • u)
      ((rate * amp) • Ku) ((rate * amp) • f) (rate * δ) =
        (rate * amp) • projectedRhs n nDot u Ku f δ := by
  simp [projectedRhs, pressureCoefficient_rescale, hs]
  match_scalars
  all_goals field_simp
end TangentProjection
-- === NavierStokes.SlotColoring ===
namespace SlotColoring
open Fintype
variable {n : ℕ} (a D q : ℝ) (x : SlowPoint) (j : Fin 3)
abbrev Grid := Fin 3 → ℤ
/-- Grid coordinates follow the slow point order: radius, time, axial. -/
abbrev slowCoord := ![x.1, x.2.1, x.2.2] j

def gridReadout : LinR SlowPoint R3 :=
  toContinuousLinearMap ⟨⟨slowCoord, by simp⟩, by simp⟩

@[simp] theorem gridReadout_apply :
    gridReadout x j = slowCoord x j := rfl

section
variable (q : ℝ) (x : SlowPoint)
abbrev scaleSlow : SlowPoint :=
  (sqrt q * x.1, (q * x.2.1, q ^ D * x.2.2))

abbrev unscaleSlow : SlowPoint :=
  (x.1 / sqrt q, (x.2.1 / q, x.2.2 / q ^ D))

end
theorem unscaleSlow_scaleSlow {q} (hq : 0 < q) x :
    unscaleSlow D q (scaleSlow D q x) = x := by
  simp [unscaleSlow, ne_of_gt hq, ne_of_gt (sqrt_pos.2 hq), ne_of_gt (rpow_pos_of_pos hq D)]

abbrev Label := ℕ × Grid × Bool
def axisExponent : R3 := ![1 / 2, 1, D]

theorem slowCoord_scale :
    slowCoord (scaleSlow D q x) j = q ^ axisExponent D j * slowCoord x j := by
  fin_cases j
  all_goals simp [axisExponent, sqrt_eq_rpow]

theorem slowCoord_unscale :
    slowCoord (unscaleSlow D q x) j = slowCoord x j / q ^ axisExponent D j := by
  fin_cases j
  all_goals simp [axisExponent, sqrt_eq_rpow]

section
variable (n : ℕ)
def dyadicQ : ℝ := 2 ^ (-(n : ℝ))
def spacing := 2 ^ (-↑n * a) / (n : ℝ) ^ 6
theorem spacing_eq_scaled_mesh :
    spacing a n = dyadicQ n ^ a * (1 / (↑n ^ 2) ^ 3) := by
  unfold spacing dyadicQ
  rw [← rpow_mul zero_le_two]
  field_simp
def width := spacing (axisExponent D j) n
end
theorem width_pos (hn : 1 ≤ n) : 0 < width D j n := by
  unfold width spacing
  positivity
variable (L M : Label)
def physicalBox : Set SlowPoint :=
  {x | ∀ j, |slowCoord x j - width D j L.1 * ↑(L.2.1 j)| ≤ 2 * width D j L.1}
theorem physicalBox_closed L : IsClosed (physicalBox D L) := by
  simp [physicalBox, setOf_forall, ← gridReadout_apply]
  exact isClosed_iInter fun j ↦ isClosed_le (by fun_prop) $ by fun_prop
structure Adj (L M : Label) : Prop where
  left_positive : 1 ≤ L.1
  right_positive : 1 ≤ M.1
  distinct : L ≠ M
  left_level_le : L.1 ≤ M.1 + 4
  right_level_le : M.1 ≤ L.1 + 4
  overlap : (physicalBox D L ∩ physicalBox D M).Nonempty
abbrev Palette := Fin 9 × (Fin 3 → Fin 5) × Bool
def colorData : Palette :=
  (⟨L.1 % 9, by omega⟩, (fun j ↦ (⟨(L.2.1 j % 5).toNat, by omega⟩ : Fin 5), L.2.2))
def color : Fin $ card Palette := equivFin Palette $ colorData L
variable {L M}
theorem colorData_proper (h : Adj D L M) : colorData L ≠ colorData M := by
  rcases h with ⟨h0, -, hd, h4, h5, x, hx, hy⟩
  simp [colorData, funext_iff]
  intro h9 hj hb
  have hl : L.1 = M.1 := by omega
  refine hd $ Prod.ext hl $ Prod.ext (funext fun j ↦ ?_) hb
  have := width_pos D j h0
  specialize hj j
  have := abs_le.1 $ hx j
  have := abs_le.1 $ hl ▸ hy j
  obtain : (L.2.1 j : ℝ) - M.2.1 j ≤ 4
  nlinarith
  obtain : (M.2.1 j : ℝ) - L.2.1 j ≤ 4
  nlinarith
  norm_cast at *
  omega
def coverGrowth := 4 + sqrt 2
theorem one_lt_coverGrowth : 1 < coverGrowth := by
  unfold coverGrowth
  linarith [sqrt_nonneg 2]
variable (h : ℝ)
section
variable (n : ℕ)
def nativeArgument :=
  log (dyadicQ n ^ (-1 - h) / ↑n ^ 2) / log coverGrowth
def nativeIndex := ⌊nativeArgument h n⌋₊
end
def nativeGapBudget :=
  (4 * (1 + h) * log 2 + 2 * log 5) / log coverGrowth
def nativeGap := ⌈nativeGapBudget h⌉₊ + 1
theorem nativeIndex_gap (hh : 0 ≤ h) {m} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) :
    nativeIndex h n ≤ nativeIndex h m + nativeGap h ∧
      nativeIndex h m ≤ nativeIndex h n + nativeGap h := by
  have e n : 1 ≤ n → nativeArgument h n = (n * (1 + h) * log 2 - 2 * log n) / log coverGrowth := by
    intro
    unfold nativeArgument dyadicQ
    rw [← rpow_mul zero_le_two, log_div, log_rpow two_pos, log_pow]
    grind
    all_goals positivity
  have key n m : 1 ≤ n → 1 ≤ m → n ≤ m + 4 → m ≤ n + 4 → nativeIndex h n ≤ nativeIndex h m + nativeGap h := by
    intro hn hm _ _
    rcases log_le_log (by positivity) (show (m : ℝ) ≤ 5 * n by
      norm_cast
      omega) with hl
    rw [log_mul] at hl
    apply Nat.floor_le_of_le
    unfold nativeGap nativeIndex
    push_cast
    linarith [Nat.lt_floor_add_one $ nativeArgument h m, Nat.le_ceil $ nativeGapBudget h, show nativeArgument h n - nativeArgument h m ≤ nativeGapBudget h by
      rw [e n hn, e m hm, ← sub_div]
      exact div_le_div_of_nonneg_right (by nlinarith [show (n : ℝ) ≤ m + 4 by norm_cast, show 0 ≤ (1 + h) * log 2 by positivity]) (log_pos one_lt_coverGrowth).le]
    all_goals positivity
  grind
end SlotColoring
-- === NavierStokes.PulseCovariance ===
namespace PulseCovariance
variable {q : Rfn} {a A B : ℝ} (ψ x : Rfn)
section
variable (b m r v : ℝ)
def gaussian :=
  exp $ -b * ((v - m) / r) ^ 2
def firstGaussianMoment :=
  ∫ v, abs v * exp (-b * v ^ 2)
theorem gaussian_eq_length :
    gaussian b m r v = exp (-b * (v - m) ^ 2 / r ^ 2) := by
  unfold gaussian
  field_simp
theorem integrable_gaussian {b r} (hb : 0 < b) (hr : 0 < r) {m} :
    Integrable $ gaussian b m r := ((integrable_exp_neg_mul_sq hb).comp_div hr.ne').comp_sub_right m
theorem integral_gaussian_scaled (hr : 0 < r) :
    (∫ v, gaussian b m r v) = r * sqrt (π / b) := by
  unfold gaussian
  rw [integral_sub_right_eq_self (fun v ↦ exp $ -b * (v / r) ^ 2) m, Measure.integral_comp_div (exp $ -b * · ^ 2) r,
    integral_gaussian, abs_of_pos hr, smul_eq_mul]
end
theorem first_gaussian_scaled : 0 < b → 0 < r →
    let φ v := |v - m| * gaussian b m r v; Integrable φ ∧ ∫ v, φ v = r ^ 2 * firstGaussianMoment b := by
  intro hb hr φ
  let g u := abs u * exp (-b * u ^ 2)
  rw [show φ = fun v ↦ r * g ((v - m) / r) by
    ext v
    simp [φ, g, gaussian, abs_div, abs_of_pos hr]
    field_simp, integral_const_mul, integral_sub_right_eq_self (g $ · / r) m, Measure.integral_comp_div g r, abs_of_pos hr, smul_eq_mul, firstGaussianMoment]
  use (((by simpa [g] using (integrable_mul_exp_neg_mul_sq hb).norm : Integrable g).comp_div hr.ne').comp_sub_right m).const_mul r
  ring
def weight v := ψ v ^ 2 * x v ^ 2
def mass := ∫ v, weight ψ x v
structure PulseBounds (r a A b B : ℝ) (ψ x : Rfn) : Prop where
  radius_one_le : 1 ≤ r
  lower_pos : 0 < a
  decay_pos : 0 < b
  lower_decay_pos : 0 < B
  cutoff_continuous : Continuous ψ
  component_continuous : Continuous x
  cutoff_abs_le : ∀ v, |ψ v| ≤ 1
  cutoff_zero : ∀ v ∉ Icc (r ^ 2 / 6) $ 5 * r ^ 2 / 6, ψ v = 0
  cutoff_one : ∀ v ∈ Icc (r ^ 2 / 3) $ 2 * r ^ 2 / 3, ψ v = 1
  component_lower : ∀ v ∈ Icc 0 $ r ^ 2, a * gaussian B (r ^ 2 / 2) r v ≤ x v
  component_upper : ∀ v ∈ Icc 0 $ r ^ 2, x v ≤ A * gaussian b (r ^ 2 / 2) r v
variable {r b : ℝ} {ψ x : Rfn} (h : PulseBounds r a A b B ψ x)
theorem weight_nonneg v : 0 ≤ weight ψ x v := by
  unfold weight
  positivity
def averagedDirection (ψ x q : Rfn) :=
  (∫ v, weight ψ x v * q v) / mass ψ x
def PulseBounds.lowerMassConstant a B := a ^ 2 * exp (-B / 18) / 3
def concentrationConstant a A b B :=
  A ^ 2 * firstGaussianMoment (2 * b) / PulseBounds.lowerMassConstant a B
variable {t : ℝ → Vec2}
section
variable (ci : ℝ) (ψ x : Rfn) (t : ℝ → Vec2)
def actualColumn :=
  fun i ↦ ci * ∫ v, ψ v ^ 2 * x v * t v i
def normalizedColumn :=
  fun i ↦ averagedDirection ψ x fun v ↦ t v i / x v
end
namespace PulseBounds
include h
theorem radius_pos : 0 < r := lt_of_lt_of_le zero_lt_one h.radius_one_le
theorem weight_continuous : Continuous $ weight ψ x :=
  (h.cutoff_continuous.pow 2).mul $ h.component_continuous.pow 2
theorem weight_gaussian_upper v :
    weight ψ x v ≤ A ^ 2 * gaussian (2 * b) (r ^ 2 / 2) r v := by
  rw [show gaussian _ _ r v = gaussian b (r ^ 2 / 2) r v ^ 2 by
    simp [gaussian, sq, ← exp_add]
    ring_nf]
  by_cases hv : v ∈ Icc 0 (r ^ 2)
  unfold weight
  nlinarith [component_upper h v hv, (lt_of_lt_of_le (mul_pos h.lower_pos $ exp_pos _) $ component_lower h v hv).le, (sq_le_one_iff_abs_le_one _).2 $ cutoff_abs_le h v]
  simp [weight, cutoff_zero h v $ by grind]
  positivity
theorem weight_integrable : Integrable $ weight ψ x :=
  ((integrable_gaussian (mul_pos two_pos h.decay_pos) h.radius_pos).const_mul _).mono' h.weight_continuous.aestronglyMeasurable $ ae_of_all _ fun v ↦ by simpa [abs_of_nonneg $ weight_nonneg v] using weight_gaussian_upper h v
theorem lowerMassConstant_pos : 0 < lowerMassConstant a B := by
  unfold lowerMassConstant
  have := lower_pos h
  positivity
theorem mass_lower : lowerMassConstant a B * r ≤ mass ψ x := by
  have := radius_one_le h
  have hi := setIntegral_ge_of_const_le (s := Icc (r ^ 2 / 2 - r / 6) $ r ^ 2 / 2 + r / 6) (c := a ^ 2 * exp (-B / 18)) measurableSet_Icc measure_Icc_lt_top.ne (fun v hv ↦ ?_) h.weight_integrable.integrableOn
  rw [volume_real_Icc_of_le $ by linarith, smul_eq_mul] at hi
  unfold lowerMassConstant mass
  linarith [le_trans hi $ setIntegral_le_integral h.weight_integrable $ ae_of_all _ weight_nonneg]
  cases hv
  have hmid : v ∈ Icc (r ^ 2 / 3) (2 * r ^ 2 / 3) := by
    constructor
    all_goals nlinarith
  rw [weight, cutoff_one h v hmid, one_pow, one_mul, show exp (-B / 18) = exp (-B / 36) ^ 2 by rw [← exp_nat_mul]; ring_nf, ← mul_pow]
  have := lower_pos h
  gcongr
  apply le_trans' (component_lower h v $ Icc_subset_Icc (by positivity) (by nlinarith) hmid)
  unfold gaussian
  gcongr
  obtain : ((v - r ^ 2 / 2) / r) ^ 2 ≤ 1 / 36
  rw [div_pow, div_le_iff₀ $ by positivity]
  nlinarith
  nlinarith [lower_decay_pos h]
theorem averagedDirection_error (hq : ContinuousOn q $ Icc 0 $ r ^ 2)
    {q0q E K} (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hqbound : ∀ v ∈ Icc 0 $ r ^ 2,
      |q v - q0q| ≤ E / r ^ 2 + K * |v - r ^ 2 / 2| / r ^ 2) :
    |averagedDirection ψ x q - q0q| ≤
      (E + K * concentrationConstant a A b B) / r := by
  rcases radius_pos h with hr
  rcases lowerMassConstant_pos h with hl
  rcases lt_of_lt_of_le (mul_pos hl hr) h.mass_lower with hm
  choose hg hg2 using first_gaussian_scaled (mul_pos two_pos h.decay_pos) hr
  rw [averagedDirection, div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm, mass, ← integral_mul_const, ← integral_sub ((h.weight_continuous.continuousOn.fun_mul hq).integrableOn_Icc.integrable_of_forall_notMem_eq_zero fun v hv ↦ by simp [weight, cutoff_zero h v $ by grind]) $ h.weight_integrable.mul_const _]
  simp_rw [← mul_sub]
  refine le_trans (norm_integral_le_of_norm_le (G := ℝ) ((h.weight_integrable.const_mul $ E / r ^ 2).add $ (hg.const_mul $ A ^ 2).const_mul $ K / r ^ 2) $ ae_of_all _ fun v ↦ ?_) ?_
  have := mul_le_mul_of_nonneg_left (weight_gaussian_upper h v) $ show 0 ≤ K / r ^ 2 * |v - r ^ 2 / 2| by positivity
  simp [norm_of_nonneg $ weight_nonneg v]
  by_cases hv : v ∈ Icc 0 (r ^ 2)
  linear_combination mul_le_mul_of_nonneg_left (hqbound v hv) (@weight_nonneg ψ x v) + this
  simp [weight, cutoff_zero h v $ by grind] at this ⊢
  linarith
  simp [integral_add (h.weight_integrable.const_mul _) $ (hg.const_mul _).const_mul _, integral_const_mul, hg2]
  have := mass_lower h
  unfold concentrationConstant mass at *
  field_simp
  nlinarith [show 0 ≤ K * A ^ 2 * firstGaussianMoment (2 * b) * r by unfold firstGaussianMoment; positivity, radius_one_le h, mul_nonneg (mul_nonneg hE hm.le) hl.le]
theorem actualColumn_factorization ci t :
    actualColumn ci ψ x t = fun i ↦ ci * mass ψ x * normalizedColumn ψ x t i := by
  have := lt_of_lt_of_le (mul_pos h.lowerMassConstant_pos h.radius_pos) h.mass_lower
  unfold actualColumn normalizedColumn averagedDirection weight
  field_simp
theorem ratio_continuousOn (ht : ∀ i, ContinuousOn (t · i) $ Icc 0 $ r ^ 2) i :
    ContinuousOn (fun v ↦ t v i / x v) $ Icc 0 $ r ^ 2 :=
  (ht i).div h.component_continuous.continuousOn fun v hv ↦ (lt_of_lt_of_le (mul_pos h.lower_pos $ exp_pos _) $ component_lower h v hv).ne'
end PulseBounds
end PulseCovariance
-- === NavierStokes.GrowingMode ===
namespace GrowingMode
abbrev State := EuclideanSpace ℝ $ Fin 2
variable (lam damping e11 e12 e21 e22 : ℝ) (z : State)
def modalOperator : LinR State State :=
  toContinuousLinearMap ⟨⟨fun z ↦ !₂[(lam - damping + e11) * z 0 + e12 * z 1,
      e21 * z 0 + (-lam - damping + e22) * z 1], by
    intros
    ext i
    fin_cases i
    all_goals
      simp
      ring⟩, by
    intros
    ext i
    fin_cases i
    all_goals
      simp
      ring⟩
@[simp] theorem modalOperator_one :
    modalOperator lam damping e11 e12 e21 e22 z 1 =
      e21 * z 0 + (-lam - damping + e22) * z 1 := rfl
@[simp] theorem modalOperator_zero :
    modalOperator lam damping e11 e12 e21 e22 z 0 =
      (lam - damping + e11) * z 0 + e12 * z 1 := rfl
theorem hasDerivWithinAt_coordinate {z : ℝ → State}
    (hz : HasDerivWithinAt z z' I t) i :
    HasDerivWithinAt (z · i) (z' i) I t :=
  (proj 2 (fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hz
def coneConstant (lamMin C : ℝ) := 4 * (C + 1) / lamMin
end GrowingMode
-- === NavierStokes.ViscousPropagator ===
namespace ViscousPropagator
open GaussianEnvelope
theorem plane_norm_sq (x : E2) : norm x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]
theorem hasDerivAt_envelope {rate : Rfn} (hrate : Continuous rate)
    midpoint t :
    HasDerivAt (envelope rate midpoint)
      (rate t * envelope rate midpoint t) t := by
  unfold envelope
  simpa [mul_comm] using (hrate.integral_hasStrictDerivAt midpoint t).hasDerivAt.exp
section
open PulseGrowth
variable (lam u ell t : ℝ)
def referenceEigenvalue :=
  lam / sqrt (1 + slotMagnitude u ell t ^ 2)
def referenceViscosity :=
  lam * (1 + slotMagnitude u ell t ^ 2) /
    ((1 + u ^ 2) * sqrt (1 + u ^ 2))
end
theorem referenceEigenvalue_nonneg (hlam : 0 ≤ lam) u ell t :
    0 ≤ referenceEigenvalue lam u ell t := by
  unfold referenceEigenvalue
  positivity
end ViscousPropagator
-- === NavierStokes.ChartScales ===
namespace ChartScales
open Scaling SlotColoring
open Nat (floor_le le_induction lt_floor_add_one one_le_of_lt cast_nonneg)
abbrev Tg := coverGrowth
def Lambda := 4 - sqrt 2
def rho := log Lambda / log Tg
def kappa : ℝ := 1 / 100000
variable (h : ℝ) (n : ℕ)
def radialExponent := 2 * ((1 + h) * rho - h * kappa)
abbrev Q := dyadicQ n
def S := (n : ℝ) ^ 2
def epsilon := Q n ^ h
abbrev nativeIndex := SlotColoring.nativeIndex h n
def timeCoefficient := Tg ^ nativeIndex h n * Q n ^ (1 + h)
def radialCoefficient :=
  Lambda ^ nativeIndex h n * Q n ^ (radialExponent h / 2)
theorem Tg_one_lt : 1 < Tg := one_lt_coverGrowth
theorem Tg_pos : 0 < Tg := lt_trans zero_lt_one Tg_one_lt
theorem Lambda_two_lt : 2 < Lambda := by
  unfold Lambda
  linarith [sqrt_two_lt_three_halves]
theorem Lambda_pos : 0 < Lambda := lt_trans two_pos Lambda_two_lt
theorem rho_lower : 1 / 3 ≤ rho := by
  have htlog := log_le_log Tg_pos $ show Tg ≤ 2 ^ 3 by
      unfold Tg coverGrowth
      linarith [sqrt_two_lt_three_halves]
  simp at htlog
  apply (le_div_iff₀ $ log_pos one_lt_coverGrowth).mpr
  linarith [log_le_log two_pos Lambda_two_lt.le]
theorem rho_pos : 0 < rho := by linarith [rho_lower]
theorem Q_pos : 0 < Q n := rpow_pos_of_pos two_pos _
theorem Q_le_one : Q n ≤ 1 := rpow_le_one_of_one_le_of_nonpos one_le_two $ by simp
theorem S_pos {n} (hn : 1 ≤ n) : 0 < S n := by
  unfold S
  positivity
theorem epsilon_pos : 0 < epsilon h n := rpow_pos_of_pos (Q_pos n) _
theorem timeCoefficient_pos : 0 < timeCoefficient h n :=
  mul_pos (pow_pos Tg_pos _) $ rpow_pos_of_pos (Q_pos n) _
theorem Tg_rpow_rho : Tg ^ rho = Lambda := rpow_logb Tg_pos Tg_one_lt.ne' Lambda_pos
def carrier := carrierFrequency $ epsilon h n
theorem carrier_inv_bounds :
      1 / ↑(carrier h n) ≤ sqrt (epsilon h n) :=
  reciprocal_frequency_bounds $ epsilon_pos h n
section
variable (hh : 0 ≤ h)
include hh
section
variable {h}
theorem radialExponent_pos : 0 < radialExponent h := by
  unfold radialExponent kappa
  nlinarith [rho_lower]
theorem epsilon_le_one n : epsilon h n ≤ 1 :=
  rpow_le_one (Q_pos n).le (Q_le_one n) hh
end
theorem carrier_viscosity_bounds n :
    1 ≤ epsilon h n * ↑(carrier h n) ^ 2 ∧
      epsilon h n * ↑(carrier h n) ^ 2 ≤ 4 := by
  rw [← sq_sqrt (epsilon_pos h n).le]
  unfold carrier
  constructor
  all_goals nlinarith [carrier_frequency_sqrt_bounds $ epsilon_pos h n, sqrt_le_one.mpr $ epsilon_le_one hh n]
variable {n : ℕ} (hn : 4 ≤ n)
include hn
theorem native_power_bounds :
    Tg ^ nativeIndex h n ≤ Q n ^ (-1 - h) / S n ∧
      Q n ^ (-1 - h) / S n ≤ Tg * Tg ^ nativeIndex h n := by
  rcases rpow_le_rpow_of_exponent_le Tg_one_lt.le (floor_le $ show 0 ≤ nativeArgument h n from logb_nonneg Tg_one_lt $ (le_div_iff₀ $ by positivity).2 $ by
      rw [one_mul, dyadicQ, ← rpow_mul zero_le_two]
      exact le_trans (mod_cast (le_induction le_rfl (fun n _ ih ↦ by nlinarith [pow_succ 2 n]) n hn : n ^ 2 ≤ 2 ^ n) : (n : ℝ) ^ 2 ≤ 2 ^ (n : ℝ)) $ rpow_le_rpow_of_exponent_le one_le_two $ by nlinarith) with lo
  rcases rpow_le_rpow_of_exponent_le Tg_one_lt.le $ le_of_lt (lt_floor_add_one $ nativeArgument h n) with hi
  simp [show Tg ^ nativeArgument h n = Q n ^ (-1 - h) / S n from rpow_logb Tg_pos Tg_one_lt.ne' $ div_pos (rpow_pos_of_pos (Q_pos n) _) $ S_pos $ by omega, rpow_natCast, rpow_add Tg_pos] at lo hi
  use lo
  simpa [SlotColoring.nativeIndex, mul_comm] using hi
theorem timeCoefficient_bounds :
    1 / (Tg * S n) ≤ timeCoefficient h n ∧ timeCoefficient h n ≤ 1 / S n := by
  rcases native_power_bounds h hh hn with hl
  have := rpow_add (Q_pos n) (-1 - h) (1 + h)
  norm_num at this
  have := S_pos $ one_le_of_lt hn
  have := Tg_pos
  unfold timeCoefficient
  field_simp at hl ⊢
  constructor
  all_goals nlinarith [le_of_lt (rpow_pos_of_pos (Q_pos n) $ 1 + h)]
theorem radialCoefficient_bounds :
    epsilon h n ^ (-kappa) * S n ^ (-rho) / Lambda ≤ radialCoefficient h n ∧
      radialCoefficient h n ≤ epsilon h n ^ (-kappa) * S n ^ (-rho) := by
  choose hcL hcU using timeCoefficient_bounds h hh hn
  rcases S_pos $ one_le_of_lt hn with hS
  have := le_of_lt (rpow_pos_of_pos (epsilon_pos h n) $ -kappa)
  rcases mul_pos Tg_pos hS with hT
  rcases rpow_le_rpow (one_div_pos.2 hT).le hcL rho_pos.le with hl
  rcases rpow_le_rpow (timeCoefficient_pos h n).le hcU rho_pos.le with hu
  simp only [div_rpow zero_le_one hT.le, div_rpow zero_le_one hS.le, one_rpow, mul_rpow Tg_pos.le hS.le, Tg_rpow_rho] at hl hu
  rw [show radialCoefficient h n = epsilon h n ^ (-kappa) * timeCoefficient h n ^ rho by
    unfold radialCoefficient epsilon timeCoefficient
    rw [mul_rpow (pow_pos Tg_pos _).le (rpow_pos_of_pos (Q_pos n) _).le, ← Tg_rpow_rho]
    simp [← rpow_natCast, ← rpow_mul (Q_pos n).le, ← rpow_mul Tg_pos.le]
    rw [mul_left_comm, ← rpow_add $ Q_pos n, radialExponent]
    ring_nf, rpow_neg hS.le, mul_div_assoc]
  constructor
  all_goals gcongr
  aesop
  grind
theorem timeCoefficient_inv_upper :
    (timeCoefficient h n)⁻¹ ≤ Tg * S n :=
  inv_le_of_inv_le₀ (mul_pos Tg_pos $ S_pos $ by omega) $ by simpa using (timeCoefficient_bounds h hh hn).1
end
def slotLength r0 h n := 2 * r0 / timeCoefficient h n
theorem slotLength_bounds {h} (hr : 0 < r0) (hh : 0 ≤ h) {n} (hn : 4 ≤ n) :
    2 * r0 * S n ≤ slotLength r0 h n ∧ slotLength r0 h n ≤ 2 * r0 * Tg * S n := by
  rcases timeCoefficient_bounds h hh hn with h1
  have := timeCoefficient_pos h n
  have := S_pos $ one_le_of_lt hn
  have := Tg_pos
  unfold slotLength
  field_simp at h1 ⊢
  grind
theorem slow_power_epsilon_tendsto_zero (hh : 0 < h) (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun n ↦ S n ^ a * epsilon h n ^ b) atTop $ 𝓝 0 := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * a) (h * b * log 2) $ by positivity).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  unfold S epsilon Q dyadicQ
  rw [comp_apply, ← rpow_natCast, ← rpow_mul $ cast_nonneg n, ← rpow_mul zero_le_two, ← rpow_mul zero_le_two, rpow_def_of_pos two_pos]
  ring_nf
end ChartScales
-- === NavierStokes.MovingFrameODE ===
namespace MovingFrameODE
open ViscousPropagator
abbrev Frame := OrthonormalBasis (Fin 2) ℝ E2
variable (r : ℝ) (w : E2) {B B0 : Frame} (a b c h rate : ℝ)
def pack : Space := !₂[r, w 0, w 1]
def tail (w : Space) : E2 := !₂[w 1, w 2]
def unitTheta : E2 := !₂[1, 0]
@[simp] theorem pack_two : pack r w 2 = w 1 := rfl
@[simp] theorem pack_one : pack r w 1 = w 0 := rfl
@[simp] theorem pack_zero : pack r w 0 = r := rfl
@[simp] theorem tail_pack : tail (pack r w) = w := by
  ext i
  fin_cases i
  all_goals rfl
section
variable (u v : Space)
@[simp] theorem tail_add : tail (u + v) = tail u + tail v := by
  ext i
  fin_cases i
  all_goals rfl
@[simp] theorem tail_sub : tail (u - v) = tail u - tail v := by
  ext i
  fin_cases i
  all_goals rfl
@[simp] theorem tail_smul : tail (c • u) = c • tail u := by
  ext i
  fin_cases i
  all_goals rfl
end
theorem inner_pack :
    inner ℝ (pack a u) y = a * y 0 + inner ℝ u (tail y) := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, tail]
  ring
@[simp] theorem inner_unitTheta : inner ℝ w unitTheta = w 0 := by
  simp [unitTheta, PiLp.inner_apply]
theorem frame_ext (B : Frame) : u 0 = v 0 →
    ⟪B 0, tail u⟫_ℝ = ⟪B 0, tail v⟫_ℝ →
    ⟪B 1, tail u⟫_ℝ = ⟪B 1, tail v⟫_ℝ → u = v := by
  intros
  obtain : tail u = tail v
  exact B.repr.injective $ by
    ext i
    fin_cases i
    all_goals simpa [B.repr_apply_apply]
  ext i
  fin_cases i
  all_goals simp_all [tail]
section
variable (F Nth gN β b' ρ rho' gK rot : ℝ) (B : Frame)
def normal :=
  pack (β * ρ) $ β • B 0
def tangent (x y : ℝ) :=
  pack x $ (-ρ * x) • B 0 + y • B 1
def normalMotion :=
  pack (b' * ρ + β * rho') $ b' • B 0 + (β * rot) • B 1
def baseAction g t :=
  pack (-2 * F * tail t 0) $ t 0 • ((2 * F) • unitTheta + g)
def coeff11 := ρ * (gK - rho') / (1 + ρ ^ 2)
def coeff12 := (2 * F * Nth - ρ * rot) / (1 + ρ ^ 2)
def coeff21 := -(2 * F * Nth + gN) + ρ * rot
end
def packCLM : LinR (ℝ × E2) Space :=
  toContinuousLinearMap ⟨⟨fun p ↦ pack p.1 p.2, by
    intros
    ext i
    fin_cases i
    all_goals rfl⟩, by
    intros
    ext i
    fin_cases i
    all_goals rfl⟩
def tailCLM :=
  toContinuousLinearMap ⟨⟨tail, tail_add⟩, tail_smul⟩
def quarterTurn : LinR E2 E2 :=
  toContinuousLinearMap ⟨⟨fun w ↦ !₂[-w 1, w 0], by
    intros
    ext i
    fin_cases i
    all_goals simp
    ring⟩, by
    intros
    ext i
    fin_cases i
    all_goals simp⟩
theorem quarterTurn_square : quarterTurn (quarterTurn w) = -w := by
  unfold quarterTurn
  ext i
  fin_cases i
  all_goals simp
theorem inner_quarterTurn_self : inner ℝ w (quarterTurn w) = 0 := by
  simp [quarterTurn, PiLp.inner_apply]
  ring
theorem quarterTurn_norm u : ‖quarterTurn u‖ = norm u := by
  simp [quarterTurn, EuclideanSpace.norm_eq, add_comm]
section
variable (K : E2) (hK : norm K = 1)
include hK
theorem unit_pair_orthonormal :
    Orthonormal ℝ ![K, quarterTurn K] := by
  apply orthonormal_iff_ite.mpr
  intro i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp_all [inner_quarterTurn_self, real_inner_comm K, quarterTurn_norm]
def frameOfUnit : Frame :=
  (basisOfOrthonormalOfCardEqFinrank (unit_pair_orthonormal K hK) $ by simp).toOrthonormalBasis
    $ by simpa using unit_pair_orthonormal K hK
@[simp] theorem frameOfUnit_zero : frameOfUnit K hK 0 = K := by
  unfold frameOfUnit
  simp
@[simp] theorem frameOfUnit_one :
    frameOfUnit K hK 1 = quarterTurn K := by
  unfold frameOfUnit
  simp
end
variable (n : Space)
def normalScale := ‖tail n‖
def radialSlope := n 0 / normalScale n
def normalDirection := (normalScale n)⁻¹ • tail n
section
variable {n} (hn : tail n ≠ 0)
include hn
theorem normalScale_pos : 0 < normalScale n :=
  norm_pos_iff.mpr hn
theorem normalDirection_unit : ‖normalDirection n‖ = 1 := by
  unfold normalDirection normalScale
  simp_all
end
variable {n} (hn : tail n ≠ 0)
def normalFrame :=
  frameOfUnit (normalDirection n) $ normalDirection_unit hn
@[simp] theorem normalFrame_zero :
    normalFrame hn 0 = normalDirection n := frameOfUnit_zero _ _
@[simp] theorem normalFrame_one :
    normalFrame hn 1 = quarterTurn (normalDirection n) := frameOfUnit_one _ _
theorem frame_coefficients_close {g g0}
    {F F0 ρ s rho' rot M η}
    (hM : 1 ≤ M) (heta : 0 ≤ η) (hrho : abs ρ ≤ M) (hs : abs s ≤ M)
    (hF0 : abs F0 ≤ M) (hg0 : norm g0 ≤ M) (horth : inner ℝ (B0 0) g0 = 0)
    (hF : |F - F0| ≤ η) (hg : ‖g - g0‖ ≤ η)
    (hK : ‖B 0 - B0 0‖ ≤ η) (hN : ‖B 1 - B0 1‖ ≤ η)
    (hrhod : |ρ - s| ≤ η) (hrho' : abs rho' ≤ η) (hrot : abs rot ≤ η) :
    |coeff11 ρ rho' $ inner ℝ (B 0) g| ≤ 16 * M ^ 2 * (1 + M) * η ∧
    |coeff12 F (B 1 0) ρ rot - 2 * F0 * B0 1 0 / (1 + s ^ 2)| ≤
      16 * M ^ 2 * (1 + M) * η ∧
    |coeff21 F (B 1 0) ⟪B 1, g⟫_ℝ ρ rot - (-(2 * F0 * B0 1 0 + inner ℝ (B0 1) g0))| ≤
      16 * M ^ 2 * (1 + M) * η := by
  have hip {K K0} : norm K = 1 → ‖K - K0‖ ≤ η → |inner ℝ K g - inner ℝ K0 g0| ≤ (1 + M) * η := by
    intro hK1 hKd
    apply le_trans (abs_sub_le ..)
    rw [← inner_sub_right, ← inner_sub_left]
    nlinarith [abs_real_inner_le_norm (K - K0) g0, norm_nonneg g0, hK1 ▸ abs_real_inner_le_norm K (g - g0)]
  rcases hip (B.norm_eq_one 0) hK with h1
  simp [horth] at h1
  have hu (C : Frame) := le_of_le_of_eq (norm_apply_le (C 1) 0) $ C.norm_eq_one 1
  have hNd : |B 1 0 - B0 1 0| ≤ η := (norm_apply_le _ 0).trans hN
  cases abs_le.1 $ norm_mul_le_of_le (α := ℝ) hF $ hu B
  cases abs_le.1 $ norm_mul_le_of_le (α := ℝ) hF0 hNd
  cases abs_le.1 $ norm_mul_le_of_le (α := ℝ) hrho hrot
  cases abs_le.1 $ hip (B.norm_eq_one 1) hN
  have he : |2 * F * B 1 0 - ρ * rot - 2 * F0 * B0 1 0| ≤ (2 + 3 * M) * η := by grind
  have hc : (3 + 4 * M + 4 * M ^ 2) * η ≤ 16 * M ^ 2 * (1 + M) * η := by nlinarith
  have := mul_nonneg (sq_nonneg M) heta
  unfold coeff11 coeff12 coeff21
  and_intros
  rw [abs_div, abs_mul]
  apply (div_le_self (by positivity) $ le_trans (le_add_of_nonneg_right $ sq_nonneg ρ) $ le_abs_self _).trans
  linarith [mul_le_mul hrho (le_trans (abs_sub _ _) $ add_le_add h1 hrho') (abs_nonneg _) $ by linarith]
  swap
  grind
  rw [div_sub_div, abs_le, le_div_iff₀, div_le_iff₀]
  any_goals positivity
  have : |F0 * B0 1 0 * (ρ - s) * (ρ + s)| ≤ M * 1 * η * (M + M) := by
    simp only [abs_mul]
    gcongr
    exact hu B0
    grind
  rw [abs_le] at he this
  constructor
  all_goals nlinarith only [mul_nonneg (sq_nonneg ρ) (sq_nonneg s), he, this, hc, heta]
def modal11 := (a + h * b + c / h - rate) / 2
def modal12 := (a - h * b + c / h + rate) / 2
def modal21 := (a + h * b - c / h + rate) / 2
def modal22 := (a - h * b - c / h - rate) / 2
def pairCLM : LinR R2 E2 :=
  toContinuousLinearMap ⟨⟨fun z ↦ !₂[z.1, z.2], by
    intros
    ext i
    fin_cases i
    all_goals rfl⟩, by
    intros
    ext i
    fin_cases i
    all_goals rfl⟩
theorem modal_errors_le {a b c h rate H δ κ}
    (hH : 0 ≤ H)
    (ha : abs a ≤ δ) (hb : abs b ≤ δ) (hc : abs c ≤ δ)
    (hh : abs h ≤ H) (hhi : |1 / h| ≤ H) (hrate : abs rate ≤ κ) :
    |modal11 a b c h rate| ≤ (1 + 2 * H) * δ + κ ∧
    |modal12 a b c h rate| ≤ (1 + 2 * H) * δ + κ ∧
    |modal21 a b c h rate| ≤ (1 + 2 * H) * δ + κ ∧
    |modal22 a b c h rate| ≤ (1 + 2 * H) * δ + κ := by
  obtain : |h * b| ≤ H * δ
  rw [abs_mul]
  bound
  obtain : |c / h| ≤ H * δ
  rw [div_eq_mul_one_div, abs_mul, mul_comm]
  bound
  unfold modal11 modal12 modal21 modal22
  simp only [abs_le] at *
  grind
theorem plane_norm_le_coordinate_sum {z : E2} : norm z ≤ |z 0| + |z 1| := by
  nlinarith [plane_norm_sq z, sq_abs $ z 0, sq_abs $ z 1, abs_nonneg $ z 0, abs_nonneg $ z 1]
end MovingFrameODE
open ParametricODE SmoothPathFamily CompactSmoothFamily
-- === NavierStokes.PhaseEstimates ===
namespace PhaseEstimates
open ChartScales MovingFrameODE PhaseCalculus Int ContinuousLinearMap JetBounds Scaling
variable (x B sigma u L v : ℝ) (K g : E2)
def nonzeroRound := if floor x = 0 then 1 else floor x
theorem nonzeroRound_ne_zero : nonzeroRound x ≠ 0 := by
  unfold nonzeroRound
  omega
def roundedFrequency k target := (nonzeroRound $ k * target : ℝ) / k
theorem roundedFrequency_error (hk : 0 < k) target :
    |roundedFrequency k target - target| ≤ 1 / k := by
  rw [roundedFrequency, div_sub' hk.ne', abs_div, abs_of_pos hk]
  gcongr
  rcases floor_le $ k * target with hlo
  rcases lt_floor_add_one $ k * target with hhi
  unfold nonzeroRound
  split_ifs with h
  rw [h] at hlo hhi
  grind
  grind
def representativeFrequency :=
  B • (K - (sigma * u / (L * norm g ^ 2)) • g)
def signedSlot := sigma * (u / 2 + u * v / L)
section
variable {S : ℝ}
theorem vec3_norm_le_sum (w : Space) : norm w ≤ |w 0| + |w 1| + |w 2| := by
  nlinarith [vec3_norm_sq w, sq_abs $ w 0, sq_abs $ w 1, sq_abs $ w 2, abs_nonneg $ w 0, abs_nonneg $ w 1, abs_nonneg $ w 2]
def phaseError (S ε k : ℝ) := 1 / S + S * ε ^ 2 + S / k + ε * S
def phaseConstant (M : ℝ) := 8 * M ^ 3 + 2 * M ^ 4
theorem inverse_cube_bounds (hS : 1 ≤ S) :
    1 / S ^ 3 ≤ 1 / S ∧ S * (1 / S ^ 3) ≤ 1 / S := by
  field_simp
  bound
theorem phaseError_le_four_div (hS : 0 < S)
    (he2q : S ^ 2 * ε ^ 2 ≤ 1) (hk2 : S ^ 2 / k ≤ 1) (he1q : ε * S ^ 2 ≤ 1) :
    phaseError S ε k ≤ 4 / S := by
  rw [phaseError, le_div_iff₀ hS]
  grind
end
section
variable {B sigma u L M S R0 target pz : ℝ} {K g : E2} (hR0 : R0 ≠ 0) (hM : 0 ≤ M) (hS : 1 ≤ S) (hB : abs B ≤ M) (hsigma : abs sigma = 1) (hu : abs u ≤ M) (hg : 1 / norm g ≤ M) (hL : 1 / abs L ≤ M / S)
include hM hB hsigma hu hg hL
theorem representative_tilt_scaled :
    ‖representativeFrequency B sigma u L K g - B • K‖ ≤ M ^ 4 / S := by
  simp [representativeFrequency, smul_sub]
  apply le_of_eq_of_le (b := abs B * abs u * (1 / norm g) * (1 / abs L))
  swap
  rw [pow_succ, pow_succ, sq, mul_div_assoc]
  bound
  simp [hsigma]
  field_simp
include hR0 hS
theorem representative_uniform_frequency_bounds (hK : norm K = 1)
    (hRbound : abs R0 ≤ M)
    (hfreq : (!₂[target / R0, pz] : E2) = representativeFrequency B sigma u L K g) :
    abs target ≤ M * (M + M ^ 4) ∧ abs pz ≤ M + M ^ 4 := by
  have hf : ‖representativeFrequency B sigma u L K g‖ ≤ M + M ^ 4 := by
    apply le_trans (norm_le_norm_add_norm_sub' _ $ B • K)
    simp [hK]
    gcongr
    exact le_trans (representative_tilt_scaled hM hB hsigma hu hg hL) $ div_le_self (by positivity) hS
  rcases le_trans (norm_apply_le _ 0) $ hfreq ▸ hf with h0
  rcases le_trans (norm_apply_le _ 1) $ hfreq ▸ hf with h1
  use le_of_eq_of_le (by grind : abs target = abs R0 * |target / R0|) $ by bound
  simp_all
end
section
variable (n n' : Space)
theorem tail_norm_le : ‖tail n‖ ≤ norm n := by
  nlinarith [show ‖tail n‖ ^ 2 = n 1 ^ 2 + n 2 ^ 2 from ViscousPropagator.plane_norm_sq _, vec3_norm_sq n, norm_nonneg n]
def scaleDerivative :=
  ⟪tail n, tail n'⟫_ℝ / normalScale n
def slopeDerivative :=
  (n' 0 - radialSlope n * scaleDerivative n n') / normalScale n
def directionDerivative :=
  (normalScale n)⁻¹ •
    (tail n' - scaleDerivative n n' • normalDirection n)
def angularVelocity :=
  ⟪quarterTurn $ normalDirection n, directionDerivative n n'⟫_ℝ
end
variable {n n' : Space} {K : E2} {B s δ η : ℝ}
section
variable (hB : 0 < B) (hK : norm K = 1) (hdq : δ ≤ B / 2) (hclose : ‖n - pack (B * s) (B • K)‖ ≤ δ)
include hB hK hclose
theorem normalScale_close : |normalScale n - B| ≤ δ := by
  simpa [normalScale, abs_of_pos hB, hK] using le_trans (abs_norm_sub_norm_le _ $ B • K) $ by simpa using le_trans (tail_norm_le _) hclose
include hdq
theorem normal_lower_bounds :
    B / 2 ≤ normalScale n ∧
      tail n ≠ 0 := by
  refine (fun hlow ↦ ⟨hlow, norm_pos_iff.mp $ lt_of_lt_of_le (half_pos hB) hlow⟩) ?_
  grind [normalScale_close hB hK hclose]
theorem radialSlope_close :
    |radialSlope n - s| ≤ 2 * (1 + abs s) * δ / B := by
  have := le_trans (norm_nonneg _) hclose
  choose hlow hne using normal_lower_bounds hB hK hdq hclose
  rw [radialSlope, div_sub' (normalScale_pos hne).ne', abs_div, abs_of_pos $ normalScale_pos hne]
  apply le_of_le_of_eq (b := (δ + δ * abs s) / (B / 2))
  gcongr
  apply le_trans (abs_sub_le _ (B * s) _)
  rw [← sub_mul, abs_mul, abs_sub_comm B]
  gcongr
  exact (norm_apply_le _ 0).trans hclose
  exact normalScale_close hB hK hclose
  ring
theorem normalDirection_close :
    ‖normalDirection n - K‖ ≤ 4 * δ / B := by
  have := le_trans (norm_nonneg _) hclose
  choose hlow hne using normal_lower_bounds hB hK hdq hclose
  rcases le_trans (tail_norm_le _) hclose with ht
  simp at ht
  rw [show normalDirection n - K = (normalScale n)⁻¹ • (tail n - B • K) + ((B - normalScale n) / normalScale n) • K by
      unfold normalDirection
      ext i
      simp
      grind]
  apply le_trans (norm_add_le _ _)
  simp [hK, abs_of_pos $ normalScale_pos hne, abs_sub_comm B, inv_mul_eq_div]
  apply le_of_le_of_eq (b := δ / (B / 2) + δ / (B / 2))
  gcongr
  exact normalScale_close hB hK hclose
  ring
end
section
variable (hB : 0 < B) (hlow : B / 2 ≤ normalScale n) (hn' : norm n' ≤ η)
include hB hlow hn'
theorem scaleDerivative_bound :
    |scaleDerivative n n'| ≤ η := by
  rcases lt_of_lt_of_le (half_pos hB) hlow with hbq
  rw [scaleDerivative, abs_div, abs_of_pos hbq, div_le_iff₀' hbq]
  exact le_trans (abs_real_inner_le_norm _ _) $ mul_le_mul_of_nonneg_left (le_trans (tail_norm_le n') hn') $ norm_nonneg _
theorem slopeDerivative_bound :
    |slopeDerivative n n'| ≤ 2 * (1 + |radialSlope n|) * η / B := by
  have := le_trans (norm_nonneg _) hn'
  rw [slopeDerivative, abs_div, abs_of_pos $ lt_of_lt_of_le (half_pos hB) hlow]
  apply le_of_le_of_eq (b := (η + |radialSlope n| * η) / (B / 2))
  gcongr
  apply le_trans (abs_sub _ _)
  rw [abs_mul]
  gcongr
  simpa using le_trans (norm_apply_le n' 0) hn'
  exact scaleDerivative_bound hB hlow hn'
  ring
theorem angularVelocity_bound :
    |angularVelocity n n'| ≤ 4 * η / B := by
  rcases lt_of_lt_of_le (half_pos hB) hlow with hbq
  rcases norm_pos_iff.mp hbq with hne
  have := le_trans (norm_nonneg _) hn'
  apply le_trans (abs_real_inner_le_norm _ _)
  simp [quarterTurn_norm, normalDirection_unit hne, directionDerivative, abs_of_pos hbq, inv_mul_eq_div]
  apply le_of_le_of_eq (b := 2 * η / (B / 2))
  gcongr
  apply le_trans (norm_sub_le _ _)
  simp [normalDirection_unit hne]
  linarith [scaleDerivative_bound hB hlow hn', le_trans (tail_norm_le n') hn']
  ring
end
/-- A pair of phase coefficients, controlled through the orders used by the
phase normal and its comparison with the reference frame. -/
structure LocalBaseBounds (f g : SlowPoint → R2) (U : Set SlowPoint) (M ε : ℝ) : Prop where
  convex : Convex ℝ U
  actual : ∀ x ∈ U, SmAt f x
  reference : ∀ x ∈ U, SmAt g x
  actual_jets : FiniteJetBound 1 f U M
  reference_jets : FiniteJetBound 2 g U M
  error_jets : FiniteJetBound 1 (f - g) U (M * ε ^ 2)

theorem LocalBaseBounds.mono {f g U M T ε}
    (h : LocalBaseBounds f g U M ε) (hm : M ≤ T) : LocalBaseBounds f g U T ε :=
  ⟨convex h, actual h, reference h, (actual_jets h · · · · |>.trans hm),
    (reference_jets h · · · · |>.trans hm),
    (error_jets h · · · · |>.trans $ by beta_reduce; gcongr)⟩
open LocalBaseBounds
variable {F G F0 G0 : SlowPoint → ℝ} {U : Set SlowPoint}
section
variable {M ε d : ℝ} {x y : SlowPoint}
  (h : LocalBaseBounds (fun x ↦ (F x, G x)) (fun x ↦ (F0 x, G0 x)) U M ε) (hM : 0 ≤ M) (hx : x ∈ U) (hy : y ∈ U) (hd : ‖x-y‖ ≤ d)
include h hM hx hy hd
theorem localBase_bounds :
    |x.1 - y.1| ≤ d ∧ |slowR F x - slowR F0 y| ≤ M * (d + ε ^ 2) ∧ |slowR G x - slowR G0 y| ≤ M * (d + ε ^ 2) ∧
    |slowR F x| ≤ M ∧ |slowZ F x| ≤ M ∧ |slowZ G x| ≤ M := by
  rcases (actual h x hx).diffAt with ha
  rcases (reference h y hy).diffAt with hr
  rcases error_jets h x hx 1 le_rfl with he
  simp [norm_iteratedFDeriv_one, fderiv_sub ha $ (reference h x hx).diffAt] at he
  have H v (hv : norm v ≤ 1) := le_of_opNorm_le_of_le _ (le_of_eq_of_le (norm_iteratedFDeriv_one _).symm $ actual_jets h x hx 1 le_rfl) hv
  have := le_of_opNorm_le _ ((norm_sub_le_norm_sub_add_norm_sub ..).trans $ add_le_add he $ (h.convex.norm_image_sub_le_of_norm_fderiv_le (reference h · · |>.fderiv_right (by simp) |>.diffAt) ((norm_iteratedFDeriv_one _).symm.trans_le $ norm_iteratedFDeriv_fderiv.trans_le $ reference_jets h · · 2 le_rfl) hy hx).trans $ mul_le_mul_of_nonneg_left hd hM) (1, 0, 0)
  simp_all [mul_add, add_comm, ha.fst.fderiv_prodMk ha.snd, hr.fst.fderiv_prodMk hr.snd, slowR, slowZ, Prod.norm_def]
theorem localBase_value_error :
    |F x - F0 y| ≤ M * (d + ε ^ 2) := by
  rw [mul_add]
  exact (norm_fst_le _).trans $ (norm_sub_le_norm_sub_add_norm_sub ..).trans $ add_le_add ((h.convex.norm_image_sub_le_of_norm_fderiv_le (actual h · · |>.diffAt) ((norm_iteratedFDeriv_one _).symm.trans_le $ actual_jets h · · 1 le_rfl) hy hx).trans $ by gcongr) $ h.error_jets.norm_le hy
end
variable {q q0 : SlowPoint}
def shearVector (F G : SlowPoint → ℝ) (q : SlowPoint) : E2 :=
  !₂[q.1 * slowR F q, slowR G q]
theorem localBase_shear_error
    (h : LocalBaseBounds (fun x ↦ (F x, G x)) (fun x ↦ (F0 x, G0 x)) U M ε)
    (hM : 1 ≤ M) (hq : q ∈ U) (hq0 : q0 ∈ U) (hd : ‖q - q0‖ ≤ diameter)
    (hR0 : abs q0.1 ≤ M) :
    ‖shearVector F G q - shearVector F0 G0 q0‖ ≤ 4 * M ^ 2 * (diameter + ε ^ 2) := by
  rcases le_trans zero_le_one hM with hM0
  rcases le_trans (norm_nonneg _) hd with hd0
  choose hRd hF hG hR _ using localBase_bounds h hM0 hq hq0 hd
  apply le_trans plane_norm_le_coordinate_sum
  have := abs_sub_le (q.1 * slowR F q) (q0.1 * slowR F q) $ q0.1 * slowR F0 q0
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul] at this
  unfold shearVector
  simp
  nlinarith [le_self_pow₀ hM two_ne_zero, mul_le_mul hRd hR (abs_nonneg _) hd0, mul_le_mul hR0 hF (abs_nonneg _) hM0]
theorem actual_phase_estimates
    {ε target pz v B sigma u L M S k K}
    (hbase : LocalBaseBounds (fun x ↦ (F x, G x)) (fun x ↦ (F0 x, G0 x)) U M ε)
    (hq : q ∈ U) (hq0 : q0 ∈ U) (hdiameter : ‖q - q0‖ ≤ 1 / S ^ 3)
    (hR : q.1 ≠ 0) (hR0 : q0.1 ≠ 0)
    (hg : shearVector F0 G0 q0 ≠ 0) (horth : inner ℝ K (shearVector F0 G0 q0) = 0)
    (hfreq : (!₂[target / q0.1, pz] : E2) =
      representativeFrequency B sigma u L K (shearVector F0 G0 q0))
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hk : 1 ≤ k) (heq2 : 0 < ε)
    (htarget : abs target ≤ M) (hpz : abs pz ≤ M) (hB : abs B ≤ M)
    (hsigma : abs sigma = 1) (hu : abs u ≤ M) (hgi : 1 / ‖shearVector F0 G0 q0‖ ≤ M)
    (hL : 1 / abs L ≤ M / S) (hv : abs v ≤ M * S)
    (hRi : |1 / q.1| ≤ M) (hR0i : |1 / q0.1| ≤ M) :
    ‖phaseNormal ε (roundedFrequency k target) pz (sigma * B * u / 2) F G (q, v) -
      pack (B * signedSlot sigma u L v) (B • K)‖ ≤ phaseConstant M * phaseError S ε k ∧
    ‖normalSlotDerivative ε (roundedFrequency k target) pz F G q‖ ≤
      phaseConstant M * phaseError S ε k := by
  rcases le_trans zero_le_one hM with hM0
  rcases lt_of_lt_of_le zero_lt_one hS with hS0
  rcases lt_of_lt_of_le zero_lt_one hk with hk0
  choose hRd hFR0 hGR0 hFR hz1 hz2 using localBase_bounds hbase hM0 hq hq0 hdiameter
  unfold phaseNormal
  have := roundedFrequency_error hk0 target
  let Y := -sigma * B * u / L
  have hslope : target * slowR F0 q0 + pz * slowR G0 q0 = Y := by
    rcases congrArg (inner ℝ · $ shearVector F0 G0 q0) hfreq with h
    simp [representativeFrequency, inner_sub_left, horth] at h
    field_simp at h
    simp [shearVector, PiLp.inner_apply] at h
    grind
  have h i := le_trans (norm_apply_le _ i) $ hfreq ▸ representative_tilt_scaled hM0 hB hsigma hu hgi hL
  obtain : abs Y ≤ M ^ 3 / S
  rw [abs_div, abs_mul, abs_mul, abs_neg, hsigma, div_eq_mul_one_div, pow_succ, sq, mul_div_assoc]
  bound
  let E := phaseError S ε k
  choose hE1 hE2 hE3 hE hPE using show 1 / S + S * ε ^ 2 ≤ E ∧ S / k ≤ E ∧ ε * S ≤ E ∧ 1 / S ≤ E ∧ 0 ≤ E by
    unfold E phaseError
    and_intros
    all_goals linarith [div_pos hS0 hk0, mul_pos hS0 heq2, one_div_pos.2 hS0, mul_pos hS0 $ pow_pos heq2 2]
  have := mul_le_mul_of_nonneg_left (le_trans (div_le_div_of_nonneg_right hS hk0.le) hE2) hM0
  choose hc1 hc2 using inverse_cube_bounds hS
  rcases pow_nonneg hM0 3 with h3
  rcases pow_nonneg hM0 4 with h4
  have := mul_le_mul_of_nonneg_right (le_self_pow₀ hM two_ne_zero) hPE
  have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM $ Nat.le_succ 2) hPE
  unfold normalSlotDerivative
  generalize roundedFrequency k target = p, slowR F q = FR, slowR G q = GR, q.1 = R, q0.1 = R0 at *
  let Z := M * (1 / S ^ 3 + ε ^ 2)
  let X := 1 / k * M + M * Z + M * Z
  have hrad : |p * FR + pz * GR - Y| ≤ X := by
    apply le_of_eq_of_le (congrArg abs $ show _ = (p - target) * FR + target * (FR - slowR F0 q0) + pz * (GR - slowR G0 q0) by linear_combination hslope)
    apply le_trans (abs_add_three ..)
    simp only [abs_mul, X]
    gcongr
  let T := 2 * M * M + M * M
  have hax : |p * slowZ F q + pz * slowZ G q| ≤ T := by
    obtain : abs p ≤ 2 * M
    linarith [abs_sub_abs_le_abs_sub p target, (div_le_one hk0).2 hk]
    apply le_trans (abs_add_le _ _)
    simp [T]
    gcongr
  have h32 : 0 ≤ T := by positivity
  unfold phaseConstant
  constructor
  all_goals
    apply le_trans (vec3_norm_le_sum _)
    dsimp [signedSlot]
  refine (add_le_add (add_le_add (le_of_eq_of_le (abs_eq_abs.2 $ .inr $ by ring) $ norm_mul_le_of_le (α := ℝ) le_rfl hrad : _ ≤ abs v * X) $ le_trans (abs_sub_le _ (target / R0) _) $ add_le_add (?_ : _ ≤ 1 / k * M + M * M * M * (1 / S ^ 3)) $ h 0) (le_trans (abs_sub_le _ pz _) $ add_le_add (?_ : _ ≤ ε * abs v * T) $ h 1)).trans ?_
  rw [show p / R - target / R0 = (p - target) * (1 / R) + target * (1 / R) * (1 / R0) * (R0 - R) by grind]
  apply le_trans (abs_add_le _ _)
  simp only [abs_mul]
  rw [abs_sub_comm R0]
  gcongr
  simp [abs_of_pos heq2]
  gcongr
  linarith [mul_le_mul_of_nonneg_right hv $ show 0 ≤ X by positivity, mul_le_mul_of_nonneg_left (div_eq_mul_one_div S k ▸ hE2) $ sq_nonneg M, mul_le_mul_of_nonneg_left (le_trans hc1 hE) h3, mul_one_div (M ^ 4) S ▸ mul_le_mul_of_nonneg_left hE h4, mul_le_mul_of_nonneg_left hc2 h3, mul_le_mul_of_nonneg_left hE1 h3, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv heq2.le) h32, mul_le_mul_of_nonneg_left hE3 h3]
  simp only [abs_neg, abs_zero, abs_mul, abs_of_pos heq2]
  linarith [abs_sub_abs_le_abs_sub (p * FR + pz * GR) Y, mul_le_mul_of_nonneg_left hax heq2.le, mul_one_div (M ^ 3) S ▸ mul_le_mul_of_nonneg_left hE h3, mul_le_mul_of_nonneg_left (le_mul_of_one_le_right heq2.le hS |>.trans hE3) h32, mul_le_mul_of_nonneg_left (add_le_add hc1 (le_mul_of_one_le_left (sq_nonneg ε) hS) |>.trans hE1) $ sq_nonneg M, mul_nonneg h3 hPE, mul_nonneg h4 hPE]
theorem chart_carrier_ge_one h n : 1 ≤ (carrier h n : ℝ) :=
  mod_cast carrier_frequency_pos $ epsilon_pos h n
theorem chart_S_tendsto_atTop : Tendsto S atTop atTop := (tendsto_pow_atTop two_ne_zero).comp
    $ tendsto_natCast_atTop_atTop
end PhaseEstimates
-- === NavierStokes.PrimaryODE ===
namespace PrimaryODE
open GrowingMode MovingFrameODE PulseGrowth ContinuousLinearMap JointODE TangentProjection PhaseEstimates
variable {Q : Type} {v : ℝ} {U : Set Q}
abbrev State := E2
abbrev Frame := MovingFrameODE.Frame
structure FrameData (Q : Type) where
  (beta betaDot rho rhoDot rotation F : Q × ℝ → ℝ)
  shear : Q × ℝ → State
  frame : Q × ℝ → Frame
  (eigenvalue eigenvector eigenRate viscosity : Q × ℝ → ℝ)
namespace FrameData
variable (d : FrameData Q) (a : ℝ) (j : ℤ) (x0q : Q → State) (f : Q × ℝ → Space) (z)
def errorA :=
  coeff11 (rho d z) (rhoDot d z) ⟪frame d z 0, shear d z⟫_ℝ
def errorB :=
  coeff12 (F d z) (frame d z 1 0) (rho d z) (rotation d z) -
    eigenvalue d z / eigenvector d z
def errorC :=
  coeff21 (F d z) (frame d z 1 0) ⟪frame d z 1, shear d z⟫_ℝ
    (rho d z) (rotation d z) - eigenvalue d z * eigenvector d z
def error11 :=
  modal11 (errorA d z) (errorB d z) (errorC d z)
    (eigenvector d z) $ eigenRate d z
def error12 :=
  modal12 (errorA d z) (errorB d z) (errorC d z)
    (eigenvector d z) $ eigenRate d z
def error21 :=
  modal21 (errorA d z) (errorB d z) (errorC d z)
    (eigenvector d z) $ eigenRate d z
def error22 :=
  modal22 (errorA d z) (errorB d z) (errorC d z)
    (eigenvector d z) $ eigenRate d z
def damping := ↑j ^ 2 * viscosity d z
def coefficient :=
  modalOperator (eigenvalue d z) (damping d j z)
    (error11 d z) (error12 d z) (error21 d z) $ error22 d z

def forcingTail : LinR State $ LinR Space ℝ :=
  ((compL ℝ Space State ℝ).flip tailCLM).comp (innerSL ℝ)

def forcingRows : LinR (LinR Space ℝ × LinR Space ℝ) $ LinR Space State :=
  let S := smulRightL ℝ Space State
  (S.flip !₂[1 / 2, 1 / 2]).comp (fst ℝ _ _) +
    (S.flip !₂[1 / 2, -(1 / 2)]).comp (snd ℝ _ _)

/-- Evaluate the forcing in the two modal coordinates. -/
def forcingMap :=
  forcingRows ((1 + rho d z ^ 2)⁻¹ • (rho d z • forcingTail (frame d z 0) - EuclideanSpace.proj 0),
    (-(eigenvector d z)⁻¹) • forcingTail (frame d z 1))

def forcing := forcingMap d z $ f z

/-- Read the two modal coordinates in the ambient frame. -/
def ambientColumns : LinR (Space × Space) $ LinR State Space :=
  let p := EuclideanSpace.proj 0
  let q := EuclideanSpace.proj 1
  (smulRightL ℝ State Space (p + q)).comp (fst ℝ Space Space) +
    (smulRightL ℝ State Space (p - q)).comp (snd ℝ Space Space)

def ambient :=
  ambientColumns (pack 1 ((-rho d z) • frame d z 0), pack 0 (eigenvector d z • frame d z 1))

theorem ambient_apply w :
    ambient d z w = tangent (rho d z) (frame d z) (w 0 + w 1)
      (eigenvector d z * (w 0 - w 1)) := by
  unfold ambient ambientColumns tangent
  ext i
  fin_cases i
  all_goals simp
  all_goals ring

def normal :=
  MovingFrameODE.normal (beta d z) (rho d z) $ frame d z
def normalMotion :=
  MovingFrameODE.normalMotion (beta d z) (betaDot d z) (rho d z) (rhoDot d z)
    (rotation d z) $ frame d z
@[simp] theorem forcing_zero : forcing d (fun _ ↦ 0) z = 0 :=
  (forcingMap d z).map_zero
@[simp] theorem forcing_zero_function : forcing d (fun _ ↦ 0) = fun _ ↦ 0 :=
  funext d.forcing_zero
@[simp] theorem damping_one : damping d 1 z = viscosity d z := by
  unfold damping
  simp
theorem ambient_tangent w :
    ⟪normal d z, ambient d z w⟫_ℝ = 0 := by
  unfold normal MovingFrameODE.normal
  simp [ambient_apply, tangent, inner_pack]
  ring
structure Kinematics (p : Q) (I : Set ℝ) : Prop where
  beta_ne_zero : ∀ v ∈ I, beta d (p, v) ≠ 0
  eigenvector_ne_zero : ∀ v ∈ I, eigenvector d (p, v) ≠ 0
  rho_deriv : ∀ v ∈ I,
    HasDerivAt (fun t ↦ rho d (p, t)) (rhoDot d (p, v)) v
  eigenvector_deriv : ∀ v ∈ I,
    HasDerivAt (fun t ↦ eigenvector d (p, t))
      (eigenRate d (p, v) * eigenvector d (p, v)) v
  frameK_deriv : ∀ v ∈ I,
    HasDerivAt (fun t ↦ frame d (p, t) 0)
      (rotation d (p, v) • frame d (p, v) 1) v
  frameN_deriv : ∀ v ∈ I,
    HasDerivAt (fun t ↦ frame d (p, t) 1)
      (-rotation d (p, v) • frame d (p, v) 0) v
theorem energy_bound
    {j} (hj : j ≠ 0) {referenceDamping C D S}
    (hlam : 0 ≤ eigenvalue d z) (hnu : 0 ≤ viscosity d z)
    (hnuerr : referenceDamping - D / S ≤ viscosity d z)
    (herr : |error11 d z| ≤ C / S ∧ |error12 d z| ≤ C / S ∧
      |error21 d z| ≤ C / S ∧ |error22 d z| ≤ C / S) (w : State) :
    inner ℝ w (coefficient d j z w) ≤
      (eigenvalue d z - referenceDamping + (D + 4 * C) / S) * norm w ^ 2 := by
  obtain : referenceDamping - D / S ≤ damping d j z
  unfold damping
  nlinarith [show 1 ≤ (j : ℝ) ^ 2 by exact_mod_cast sq_pos_of_ne_zero hj]
  simp [abs_le, coefficient, ViscousPropagator.plane_norm_sq, PiLp.inner_apply, add_div, mul_div_assoc] at herr ⊢
  nlinarith [sq_nonneg $ w 0 + w 1, sq_nonneg $ w 0 - w 1]
/-- Solve for the two moving-frame coordinates up to the time in the argument. -/
def solve :=
  reparamSolution a (coefficient d j) x0q (forcing d f) z

/-- Read the modal solution in the ambient tangent plane. -/
def ambientSolve :=
  ambient d z (solve d a j x0q f z)
end FrameData
variable [NormedAddCommGroup Q] {a b : ℝ}
namespace FrameData
attribute [local simp] packCLM projectedRhs pressureCoefficient normal normalMotion MovingFrameODE.normal MovingFrameODE.normalMotion tangent baseAction coeff11 coeff12 coeff21 inner_pack inner_add_left OrthonormalBasis.inner_eq_one forcing forcingMap forcingRows forcingTail tailCLM coefficient error11 error12 error21 error22 modal11 modal12 modal21 modal22 errorA errorB errorC solve
open Kinematics in
theorem ambientSolve_hasDerivWithinAt d (hab : a < b) j
    x0q f
    (hA : ContinuousOn (coefficient d j) $ U ×ˢ Icc a b)
    (hf : ContinuousOn (forcing d f) $ U ×ˢ Icc a b) {p} (hp : p ∈ U)
    (hk : Kinematics d p $ Icc a b) (hv : v ∈ Icc a b) :
    let u := ambientSolve d a j x0q f
    HasDerivWithinAt (fun t ↦ u (p,t))
      (projectedRhs (normal d (p,v)) (normalMotion d (p,v)) (u (p,v))
        (baseAction (F d (p,v)) (shear d (p,v)) (u (p,v))) (f (p,v)) (damping d j (p,v)))
      (Icc a b) v := by
  rcases hasDerivWithinAt_coordinate $ (reparamSolution_hasDerivWithinAt hab.le x0q _ hA hf hp _ rfl).2 v hv with hz
  rcases (hz 0).fun_add $ hz 1 with hx
  simp only [ambientSolve, ambient_apply]
  convert! packCLM.hasFDerivAt.comp_hasDerivWithinAt v (hx.prodMk $ (((rho_deriv hk v hv).hasDerivWithinAt.neg.mul hx).smul (frameK_deriv hk v hv).hasDerivWithinAt).add $ ((eigenvector_deriv hk v hv).hasDerivWithinAt.fun_mul $ (hz 0).fun_sub $ hz 1).smul (frameN_deriv hk v hv).hasDerivWithinAt) using 1
  apply frame_ext $ frame d (p, v)
  all_goals
    simp [-inner_self_eq_norm_sq_to_K]
    field_simp [eigenvector_ne_zero hk v hv, beta_ne_zero hk v hv]
    ring
end FrameData
section
variable (a : ℝ) (d : FrameData Q) (P : Q × ℝ → ℝ) (p : Q) (v : ℝ)
def primarySeed : State := !₂[P (p, a), 0]
def primary :=
  d.solve a 1 (primarySeed a P) 0 (p,v)
def radialPrimary := primary a d P p v 0 + primary a d P p v 1
def transversePrimary :=
  d.eigenvector (p, v) * (primary a d P p v 0 - primary a d P p v 1)
end
open HasDerivWithinAt FrameData AddMonoidHomClass Continuous in
theorem primary_bounds (hab : a ≤ b) {d} P (hA : ContinuousOn (coefficient d 1) $ U ×ˢ Icc a b) {p} (hp : p ∈ U) {S C D L lammin} {referenceDamping : Rfn}
    (hlammin : 0 < lammin) (hC : 0 ≤ C) (hD : 0 ≤ D) (hS : 0 < S)
    (hlarge : 2 * coneConstant lammin C ≤ S) (hslot : b - a ≤ L * S)
    (hlam : ∀ v ∈ Icc a b, lammin ≤ eigenvalue d (p, v))
    (herr : ∀ v ∈ Icc a b,
      |error11 d (p, v)| ≤ C / S ∧ |error12 d (p, v)| ≤ C / S ∧
      |error21 d (p, v)| ≤ C / S ∧ |error22 d (p, v)| ≤ C / S)
    (hnu : ∀ v ∈ Icc a b, |viscosity d (p, v) - referenceDamping v| ≤ D / S)
    (hPpos : ∀ v ∈ Icc a b, 0 < P (p, v))
    (hP : ∀ v ∈ Icc a b, HasDerivAt (fun t ↦ P (p, t))
      ((eigenvalue d (p, v) - referenceDamping v) * P (p, v)) v) :
    ∀ v ∈ Icc a b,
      0 < radialPrimary a d P p v ∧
      exp (-(D + 2 * C) * L) / 2 * P (p, v) ≤ radialPrimary a d P p v ∧
      radialPrimary a d P p v ≤ 3 * exp ((D + 2 * C) * L) / 2 * P (p, v) ∧
      |transversePrimary a d P p v / radialPrimary a d P p v - eigenvector d (p, v)| ≤
        4 * |eigenvector d (p, v)| * (coneConstant lammin C / S) := by
  choose hi hode using reparamSolution_hasDerivWithinAt hab _ _ hA (by simp [Pi.zero_def, continuousOn_const]) hp (primary a d P p) rfl
  simp only [primarySeed, Pi.zero_def, forcing_zero, add_zero, abs_le] at hi hode herr hnu
  generalize e : coneConstant lammin C / S = r at *
  choose hl hr hrhalf using show lammin * r = 4 * (C / S) + 4 / S ∧ 0 < r ∧ r ≤ 1 / 2 by
    subst e
    unfold coneConstant at *
    and_intros
    field_simp
    positivity
    rw [div_le_iff₀ hS]
    linarith
  unfold radialPrimary transversePrimary
  generalize primary a d P p = z at *
  have hplus : 0 < z a 0 := hi ▸ hPpos a ⟨le_rfl, hab⟩
  choose K hK using isCompact_Icc.exists_bound_of_continuousOn $ hA.comp (prodMk_right p).continuousOn fun _ ↦ mk_mem_prod hp
  have hz t : t ∈ Icc a b → z t 0 = 0 → z t 1 = 0 → False := fun ht h0 h1 ↦ by
    rcases Icc_subset_Icc_right ht.2 with hI
    obtain : EqOn z (fun _ ↦ 0) $ Icc a t
    exact ODE_solution_unique_of_mem_Icc_left
      (fun s hs ↦ (lipschitz_of_bound _ K $ le_of_opNorm_le _ $ hK s $ hI $ Ioc_subset_Icc_self hs).lipschitzOnWith)
      ((continuousOn hode).mono hI)
      (fun s hs ↦ (hode s $ hI $ Ioc_subset_Icc_self hs).mono_of_mem_nhdsWithin $ Icc_mem_nhdsLE_of_mem $ Ioc_subset_Ioc_right ht.2 hs) (fun _ _ ↦ mem_univ _)
      continuousOn_const (fun s _ ↦ by simp [hasDerivWithinAt_const]) (fun _ _ ↦ trivial) $ by
        ext i
        fin_cases i
        all_goals simpa
    grind
  simp only [coefficient, damping_one] at hode
  have hp t ht := hasDerivWithinAt_coordinate (hode t ht) 0
  have hd t ht := ((hasDerivWithinAt_coordinate (hode t ht) 1).pow 2).sub $ ((hp t ht).pow 2).const_mul $ r ^ 2
  have hbar := image_le_of_deriv_right_lt_deriv_boundary (continuousOn hd) (fun t ht ↦ (hd t $ Ico_subset_Icc_self ht).mono_of_mem_nhdsWithin $ Icc_mem_nhdsGE_of_mem ht) (by
    simp [hi]
    positivity) (fun _ ↦ hasDerivAt_const _ 0) fun t ht heq ↦ by
    rcases Ico_subset_Icc_self ht with ht
    choose h11 h12 h21 h22 using herr t ht
    have hp := mul_pos hr $ sq_pos_of_ne_zero fun h0 ↦ hz t ht h0 $ by simp_all
    simp at heq ⊢
    rcases eq_or_eq_neg_of_sq_eq_sq (z t 1) (r * z t 0) (by linarith) with h | h
    all_goals
      rw [h]
      nlinarith only [hp, h21, mul_le_mul_of_nonneg_left h22.2 hr.le, mul_le_mul_of_nonneg_left h11.1 hr.le, mul_le_mul_of_nonneg_left h12.1 $ sq_nonneg r, mul_le_mul_of_nonneg_left h12.2 $ sq_nonneg r, mul_le_mul_of_nonneg_left (hlam t ht) hr.le, mul_le_mul_of_nonneg_left (show (1 + r) ^ 2 ≤ 4 by nlinarith only [hr, hrhalf]) $ div_nonneg hC hS.le, div_pos four_pos hS, hl]
  have hpos t : t ∈ Icc a b → 0 < z t 0 := by
    intro ht
    by_contra! hn
    choose s hs hs0 using isPreconnected_Icc.intermediate_value ht ⟨le_rfl, hab⟩ (continuousOn hp) ⟨hn, le_of_lt hplus⟩
    exact hz s hs hs0 $ by simpa [hs0] using hbar hs
  have hcone t ht : |z t 1| ≤ r * z t 0 :=
    abs_le_of_sq_le_sq (by simpa [mul_pow] using hbar ht) (mul_pos hr $ hpos t ht).le
  intro t ht
  rcases hpos t ht with h0
  have := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht ↦ ((hp t ht).log (hpos t ht).ne').sub $ (hP t ht).hasDerivWithinAt.log (hPpos t ht).ne') (C := (D + 2 * C) / S) (fun t ht ↦ by
    rcases Ico_subset_Icc_self ht with ht
    rcases hpos t ht with h0
    choose h1 h2 _ using herr t ht
    rw [mul_div_cancel_right₀ _ (hPpos t ht).ne', norm_eq_abs, modalOperator_zero, div_sub' h0.ne', abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le, add_div, mul_div_assoc]
    constructor
    all_goals nlinarith only [mul_nonneg (mul_nonneg (div_nonneg hC hS.le) (by linarith : 0 ≤ 1 - r)) h0.le, h0, abs_le.1 $ hcone t ht, hnu t ht, h1, h2]) t ht
  simp [hi] at this
  let G := D + 2 * C
  obtain : G / S * (t - a) ≤ G * L
  rw [div_mul_eq_mul_div, div_le_iff₀ hS]
  nlinarith [ht.2]
  obtain : exp (-G * L) * P (p, t) ≤ z t 0 ∧ z t 0 ≤ exp (G * L) * P (p, t)
  rw [← exp_log h0, ← exp_log $ hPpos t ht, ← exp_add, ← exp_add, exp_le_exp, exp_le_exp]
  grind
  have := abs_le.1 $ hcone t ht
  have := mul_le_mul_of_nonneg_right hrhalf h0.le
  have hx : 0 < z t 0 + z t 1 := by linarith
  and_intros
  any_goals linarith
  rw [mul_div_assoc, ← mul_sub_one, abs_mul, mul_comm 4, mul_assoc]
  gcongr
  rw [div_sub_one hx.ne', abs_le, le_div_iff₀ hx, div_le_iff₀ hx]
  constructor
  all_goals nlinarith
def localFrame (n : Space) : Frame := by
  classical
  exact if hn : tail n ≠ 0 then normalFrame hn
    else EuclideanSpace.basisFun (Fin 2) ℝ
theorem localFrame_eq {n : Space} (hn : tail n ≠ 0) :
    localFrame n = normalFrame hn :=
  dif_pos hn
attribute [local simp] normalScale scaleDerivative
namespace FrameData
variable (n nDot : Q × ℝ → Space) (F : Q × ℝ → ℝ) (g : Q × ℝ → State) (lam h hRate viscosityScale : Q × ℝ → ℝ)
def ofNormalLocal : FrameData Q :=
  ⟨fun z ↦ normalScale $ n z, fun z ↦ scaleDerivative (n z) $ nDot z, fun z ↦ radialSlope $ n z, fun z ↦ slopeDerivative (n z) $ nDot z, fun z ↦ angularVelocity (n z) $ nDot z, F, g, fun z ↦ localFrame $ n z, lam, h, hRate, fun z ↦ viscosityScale z * ‖n z‖ ^ 2⟩
variable {n nDot F g lam h hRate viscosityScale}
theorem ofNormalLocal_kinematics p I
    (hn : ∀ v ∈ I, HasDerivAt (fun t ↦ n (p, t)) (nDot (p, v)) v)
    (hne : ∀ v ∈ I, tail (n (p, v)) ≠ 0)
    (hh : ∀ v ∈ I, h (p, v) ≠ 0)
    (hdh : ∀ v ∈ I, HasDerivAt (fun t ↦ h (p, t)) (hRate (p, v) * h (p, v)) v) :
    (ofNormalLocal n nDot F g lam h hRate viscosityScale).Kinematics p I := by
  use fun v hv ↦ norm_ne_zero_iff.2 $ hne v hv, hh, ?_, hdh
  all_goals
    intro v hv
    specialize hne v hv
    specialize hn v hv
    simp only [ofNormalLocal, localFrame_eq hne, normalFrame_one]
    generalize nDot (p, v) = n' at *
    have : HasDerivAt (fun t ↦ tail (n (p, t))) (tail n') v := tailCLM.hasFDerivAt.comp_hasDerivAt v hn
    rcases norm_ne_zero_iff.2 hne with h0
    have hs : HasDerivAt (fun t ↦ normalScale (n (p, t))) (scaleDerivative (n (p, v)) n') v := by
      simpa [mul_div_mul_left _ _ $ two_ne_zero' ℝ] using this.norm_sq.sqrt $ pow_ne_zero 2 h0
    have hk := (show directionDerivative _ n' = angularVelocity _ n' • quarterTurn _ by
      simpa [angularVelocity, show ⟪normalDirection (n (p, v)), directionDerivative (n (p, v)) n'⟫_ℝ = 0 by
        unfold directionDerivative normalDirection
        simp [hne]
        ring] using ((normalFrame hne).sum_repr' $ directionDerivative (n (p, v)) n').symm) ▸ show HasDerivAt (fun t ↦ normalDirection (n (p, t))) (directionDerivative (n (p, v)) n') v by
      convert! (hs.fun_inv h0).smul this using 1
      unfold directionDerivative normalDirection
      module
  apply hk.congr_of_eventuallyEq
  rotate_left
  apply HasDerivAt.congr_of_eventuallyEq $ by simpa [quarterTurn_square] using quarterTurn.hasFDerivAt.comp_hasDerivAt v hk
  any_goals exact this.continuousAt.eventually_ne hne |>.mono fun t ht ↦ by simp [localFrame_eq ht]
  convert! ((proj _ _ 0).hasFDerivAt.comp_hasDerivAt v hn).div hs h0 using 1
  unfold slopeDerivative radialSlope
  simp
  field_simp
attribute [local simp] normal normalMotion ofNormalLocal MovingFrameODE.normal MovingFrameODE.normalMotion normalDirection radialSlope slopeDerivative angularVelocity directionDerivative inner_quarterTurn_self quarterTurn_norm
theorem ofNormalLocal_normal
    (hn : tail (n z) ≠ 0) :
    (ofNormalLocal n nDot F g lam h hRate viscosityScale).normal z = n z := by
  apply frame_ext $ normalFrame hn
  all_goals
    simp [localFrame_eq hn]
    field_simp
theorem ofNormalLocal_normalMotion {v}
    (hne : tail (n (p, v)) ≠ 0) :
    (ofNormalLocal n nDot F g lam h hRate viscosityScale).normalMotion (p, v) = nDot (p, v) := by
  apply frame_ext $ normalFrame hne
  all_goals
    simp [localFrame_eq hne]
    field_simp
  all_goals ring
end FrameData
variable (c0_2 u ell v : ℝ)
def referenceProfile :=
  c0_2 * sqrt (1 + slotMagnitude u ell v ^ 2)
def referenceProfileRate :=
  slotMagnitude u ell v * (u / ell) /
    (1 + slotMagnitude u ell v ^ 2)
theorem hasDerivAt_referenceProfile :
    HasDerivAt (referenceProfile c0_2 u ell)
      (referenceProfileRate u ell v * referenceProfile c0_2 u ell v) v := by
  unfold referenceProfileRate referenceProfile slotMagnitude
  convert! (((((((hasDerivAt_id v).const_mul u).div_const ell).const_add _).fun_pow 2).const_add 1).sqrt $ by positivity).const_mul c0_2 using 1
  grind
end PrimaryODE
end NavierStokes
end
