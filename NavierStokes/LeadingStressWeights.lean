import NavierStokes.HeatSwitchCone
import NavierStokes.AssembledSlowBase
import PDE.JetAlgebra.EdgeWeights

/-!
# Leading stress weights

Heat-coordinate identities and tail kernels, terminal edge factors and cones, heat-switch
history derivatives, radial and parametric modulations of the profile, true-cone loops,
modulated histories and cones, repair cones, nominal and modulated profile assemblies, and the
leading stress in the logarithmic chart.
-/

noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Filter Function MeasureTheory Set Real FlatCutoff HeatProfileExtension OutgoingProfile OutgoingTail ConeAlgebra JetBounds

-- === NavierStokes.PhysicalHeatCoordinates ===
namespace PhysicalHeatCoordinates
open SimilarityProfile HeatTailEdit ParametricHeatTail SimilarityCoordinates
theorem diffusion_eq_ratio (hh : 0 < h) (hh1 : h < 1 / 2) {p} (ht : p.1 < 1) :
    diffusion (eta h p) = (1 - p.1) / q h p := by
  rw [eq_div_iff, mul_comm]
  apply tau_coordinate_identity
  all_goals grind [q_pos]
def normalization d K :=
  outgoingAmplitude d * K ^ exponent d.h
theorem normalized_section (d : TailData) (he : e ^ 2 < 1) x :
    let p := (e ^ 2, x, e); q d.h p = 1 ∧ X d.h p = x ∧ eta d.h p = e := by
  simp [q, X, eta, coordinateEta]
  rw [← eq_coordinateQ _ _ _ one_pos $ by simp [forwardScalar]]
  simp
  all_goals linarith [d.h_lt_half, d.h_pos]
end PhysicalHeatCoordinates

-- === NavierStokes.HeatTailHistoryLimits ===
local instance instLSWBh : Coe Profile ℝ := ⟨Profile.h⟩
namespace HeatTailHistoryLimits
open ExtendedHeatDebts HeatedOutgoing RenormalizedHeatMoment ParametricHeatTail HeatTailEdit
open intervalIntegral (integral_of_le intervalIntegrable_rpow' integral_interval_add_Ioi)
open OutgoingDilation (powerH switchRadius_pos energy_integrable integral_dilate_Ioi)
variable {X k C : ℝ} {f : Rfn} {F : Profile}
def tailKernel square h (k : ℝ) n ν u :=
  u ^ (-k) * editJet square h 1 n ν u
def tailJet square h k n X ν :=
  ∫ u in Ioi X, tailKernel square h k n ν u
def powerTail (k X : ℝ) := X ^ (-(k - 1)) / (k - 1)
section
variable {h : ℝ} (hh : 0 < h)
include hh
theorem tailKernel_bound (hu : 1 ≤ u) (hnu : abs ν ≤ L) square n :
    ‖tailKernel square h k n ν u‖ ≤ editBound square h L n * u ^ (-k - 1) := by
  rw [tailKernel, norm_mul, norm_of_nonneg, rpow_sub_one, mul_div_left_comm]
  gcongr
  apply editJet_bound hh hu hnu
  all_goals positivity
variable (hX : 1 ≤ X)
include hX
theorem tailKernel_measurable n ν :
    AEStronglyMeasurable (tailKernel square h k n ν) $ volume.restrict $ Ioi X :=
  (((continuousOn_id.rpow_const $ by grind).mul
    $ editJet_continuousOn_X hh zero_lt_one _ n ν).mono
    $ Ioi_subset_Ioi $ by grind).aestronglyMeasurable measurableSet_Ioi
theorem tailKernel_dominated (hk : 0 < k := by grind) :
    ChainDominated (tailKernel square h k) $ volume.restrict $ Ioi X := by
  intro n L _
  refine ⟨_, (integrableOn_Ioi_rpow_of_lt ?_ ?_).const_mul _,
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu _ hnu ↦ tailKernel_bound hh ?_ hnu _ n⟩
  all_goals grind
theorem tail_integral (hk : 1 < k := by linarith [F.h_pos]) :
    powerTail k X + tailJet true h k 0 X ν = ∫ u in Ioi X, u ^ (-k) + tailKernel true h k 0 ν u := by
  rw [integral_add (integrableOn_Ioi_rpow_of_lt ..) $ chain_integrable (tailKernel_measurable hh hX) (tailKernel_dominated hh hX) 0 ν,
    integral_Ioi_rpow_of_lt, neg_add_eq_sub, ← neg_sub, neg_div_neg_eq]
  rfl
  all_goals linarith
end
theorem pow_powerTail_tendsto {m : ℕ} (hk : m + 1 < k := by push_cast; linarith) :
    Tendsto (fun X ↦ X ^ m * powerTail k X) atTop $ 𝓝 0 := by
  simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < k - 1 - m)).div_const $ k - 1).congr' (by
    filter_upwards [Ioi_mem_atTop 0] with X hX
    rw [powerTail, ← rpow_natCast, mul_div_assoc', ← rpow_add hX]
    ring_nf)

def angularAmplitude F XR := sqrt 2 * outgoingPowerAmplitude F XR
def tailStart F XR := heatThreshold F XR ⊔ exp 1
theorem powerH_eq (hXR : 0 < XR) (hX : 0 < X) :
    powerH F XR X = angularAmplitude F XR * X ^ (-F.h) := by
  rw [outgoing_powerH F hXR, sqrt_mul, sqrt_eq_rpow X, mul_mul_mul_comm, ← rpow_add]
  unfold angularAmplitude A
  ring_nf
  all_goals positivity
section
variable (hXR : 0 < XR) (hetaq : η ∈ uIcc1) (hX : tailStart F XR ≤ X)
include hX
theorem tailStart_ge_one : 1 ≤ X := by
  grind [tailStart, one_le_exp]
theorem tailStart_pos : 0 < X := lt_of_lt_of_le one_pos $ tailStart_ge_one hX
theorem helper_switch_one : switch 1 X = 1 :=
  switch_one $ by grw [← le_of_max_le_right hX]
                  norm_num
variable (hXp : 0 < X := tailStart_pos hX)
include hXR hetaq hXp
theorem heated_H_eq : H F XR c (X, η) = angularAmplitude F XR * X ^ (-F.h) * physicalProfile (1 + F) X η := by
  rw [H, heated_exterior F hXR c η hetaq, ← powerH_eq hXR, outgoing_powerH F hXR, ← scaledProfile_eq_profile, ← mul_assoc]
  rfl
  all_goals simp_all [abs_le, tailStart]
theorem heated_square_eq : E F XR c (X, η) ^ 2 = outgoingPowerAmplitude F XR ^ 2 * X ^ (-(1 + 2 * F.h)) * (1 + editJet true F 1 0 (diffusion η) X) := by
  unfold editJet diffusion
  simp [heated_exterior F hXR c η hetaq $ le_of_max_le_left hX, squareCorrectionJet_zero, multiplier, helper_switch_one hX, mul_pow]
  rw [scaledProfile_eq_profile hXp, ← rpow_mul_natCast]
  unfold A
  ring_nf
  positivity
  simp_all [abs_le]
theorem heated_difference_eq_kernel :
    H F XR c (X, η) - powerH F XR X = angularAmplitude F XR * tailKernel false F F 0 (diffusion η) X := by
  unfold tailKernel editJet diffusion correctionJet correction
  simp [heated_H_eq hXR hetaq hX, powerH_eq hXR hXp, helper_switch_one hX, physicalProfile]
  ring
end
def angularHistory F XR c η X := ∫ u in Ioc 0 X, H F XR c (u, η)
def energyHistory F XR c η X := ∫ u in Ioc 0 X, energyDensity F XR c η u
theorem split_positive_integral (hf : IntegrableOn f $ Ioi 0) (hX : 0 < X) :
    (∫ u in Ioc 0 X, f u) + (∫ u in Ioi X, f u) = ∫ u in Ioi 0, f u := by
  simpa [integral_of_le hX.le] using integral_interval_add_Ioi hf $ hf.mono_set $ Ioi_subset_Ioi hX.le
theorem tail_tendsto (m : ℕ) {P : Rfn} (hP : Tendsto (fun X ↦ X ^ m * P X) atTop $ 𝓝 0)
    {G : ℝ → ℝ → ℝ} (hetaq : η ∈ uIoo1)
    (hform : ∀ X, tailStart F XR ≤ X → ∀ t ∈ parameterDomain, G X t = c0 * (P X + tailJet two F k 0 X (diffusion t))) a b (hk : m < k := by push_cast; linarith) :
    Tendsto (fun X ↦ a * (X ^ m * G X η) - b * (X ^ m * deriv (G X) η)) atTop $ 𝓝 0 := by
  have hh := F.h_pos
  have key n : Tendsto (fun X ↦ X ^ m * tailJet two _ k n X _) atTop $ 𝓝 0 := squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop 1] with X hX
    rw [tailJet, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt (a := m + (-k - 1)) (by linarith) $ by linarith).const_mul $ editBound two F |diffusion η| n) $ ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro u hu
    have hu0 := hX.trans_lt hu
    rw [rpow_add, rpow_natCast, mul_left_comm, norm_mul, norm_pow, norm_of_nonneg]
    gcongr
    exact hu.le
    exact tailKernel_bound hh hu0.le le_rfl two n
    all_goals positivity) $ tendsto_integral_Ioi_zero tendsto_id
  simpa using (((hP.add $ key 0).const_mul $ a * c0).sub $ (key 1).const_mul $ b * c0 * -2 * η).congr' (by
    filter_upwards [eventually_ge_atTop $ tailStart F XR, eventually_ge_atTop 1] with X hX hX1

    erw [(((((integral_chain_hasDerivAt (.of_forall fun u n ν ↦ (editJet_hasDerivAt hh 1 u two n ν).const_mul $ u ^ _) (tailKernel_measurable hh hX1) (tailKernel_dominated hh hX1) 0 _).comp η $ diffusion_hasDerivAt η).const_add _).const_mul _).congr_of_eventuallyEq $ eventually_of_mem (hetaq.elim Icc_mem_nhds) $ hform X hX).deriv, hform X hX η $ Ioo_subset_Icc_self hetaq]
    unfold tailJet tailKernel
    ring)
variable (hF : Specification F) (w : CompensationWitness F XR C) (X) (hX : tailStart F XR ≤ X) (η) (hetaq : η ∈ parameterDomain)
include hX hetaq
theorem angularHistory_formula :
    angularHistory F XR w.coefficients η X - X * powerH F XR X / (1 - F) = -angularAmplitude F XR * (0 + tailJet false F F 0 X (diffusion η)) := by
  have hX0 := tailStart_pos hX
  have hK := w.radius_pos
  have hr := w.renormalized_integrable η hetaq
  have hn := neg_lt_neg $ lt_trans F.h_lt_half one_half_lt_one
  have hi := integral_add (((intervalIntegrable_rpow' (b := X) hn).const_mul _).1.congr_fun (fun u hu ↦ (powerH_eq hK hu.1).symm) measurableSet_Ioc) $ hr.mono_set Ioc_subset_Ioi_self

  simp at hi
  have hs := split_positive_integral hr hX0
  rw [w.renormalized_zero η hetaq, setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
    heated_difference_eq_kernel hK hetaq $ by grind, integral_const_mul] at hs
  unfold angularHistory tailJet
  rw [hi, setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ powerH_eq hK hu.1, integral_const_mul, powerH_eq hK, ← integral_of_le, integral_rpow, zero_rpow, rpow_add_one]
  all_goals grind
include hF in
theorem energyHistory_formula :
    energyHistory F XR w.coefficients η X =
      outgoingPowerAmplitude F XR ^ 2 / 2 * (powerTail (1 + 2 * F) X + tailJet true F (1 + 2 * F) 0 X (diffusion η)) := by
  have hK := w.radius_pos
  unfold energyHistory
  rw [eq_neg_of_add_eq_zero_left $ (split_positive_integral (w.energy_integrable η hetaq) $ tailStart_pos hX).trans _, tail_integral F.h_pos $ tailStart_ge_one hX, ← integral_const_mul, ← integral_neg]
  rotate_left
  choose h1 h2 using w.changeRow_spec η 1 hetaq
  simp [energy_decomposition, integral_sub (energy_integrable F XR η hK) $ h1.div_const 2, integral_div, h2]
  exact (integral_dilate_Ioi (F.energyDensity η) XR 0 hK).trans $ by simpa using .inr $ hF η $ by simp_all [abs_le, parameterDomain]

  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  beta_reduce
  rw [energyDensity, U_after_switch, heated_square_eq hK hetaq, tailKernel]
  all_goals grind [tailStart, heatThreshold, le_mul_of_one_le_right (switchRadius_pos F hK).le $ one_le_exp zero_le_three]
theorem pressure_formula :
    Pi F XR w.coefficients (X, η) = -(outgoingPowerAmplitude F XR ^ 2 / 2) * (powerTail (2 + 2 * F) X + tailJet true F (2 + 2 * F) 0 X (diffusion η)) := by
  rw [Pi, tail_integral F.h_pos $ tailStart_ge_one hX, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  beta_reduce
  unfold canonicalKernel tailKernel
  rw [heated_square_eq w.radius_pos hetaq, mul_div_right_comm, mul_div_assoc, ← rpow_sub_one]
  all_goals grind [tailStart_pos hX]
end HeatTailHistoryLimits

-- === NavierStokes.TerminalEdgeFactor ===
section
open TerminalStress TerminalPressure RadialHeatProfile ParametricFlatFactor CoordinateAlgebra FlatPrimitive OutgoingSchedule
section
open TailData
local instance instLSWAd : Coe TailData ℝ := ⟨h⟩
namespace TerminalEdgeFactor
def edgeCoordinate R r := -2 * log (r / R)
theorem flat_integral
    (hx : φ r = x) (ha : Continuous a) (g : Rfn) (hg : ∀ u > 0, k / u * integrand 4 j a (φ u) = g u) (hq : φ = fun u ↦ -k * log (u / R) := by rfl) (hR : 0 < R ∧ 0 < r ∧ 0 < k := by grind [profileRadius_pos, profileS_pos]) :
    ∫ u in Ioi r, g u = primitive 4 j a x := by
  subst hq hx
  have hn : ∀ᶠ u in atTop, -k * log _ ≤ 0 := (eventually_ge_atTop R).mono fun u hu ↦ by nlinarith [log_nonneg $ (one_le_div hR.1).2 hu]
  have := integrand_continuous four_pos j ha
  rw [← setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ hg u $ by grind, integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0)
    fun u hu ↦ ((primitive_hasDerivAt four_pos j ha _).comp u $ (((hasDerivAt_id u).div_const R).log $ by grind).const_mul $ -k).neg.congr_deriv $ by grind (integrableOn_Ioi_of_eventually_zero hR.2.1
      (by fun_prop (disch := grind))
      $ hn.mono $ by grind [integrand, edge_of_nonpos])
    $ tendsto_nhds_of_eventually_eq $ hn.mono $ by simp +contextual [primitive_of_nonpos]]
  simp
section
variable (C) (d : TailData)
def positiveExtension m x :=
  m / 2 + (x - m / 2) * sigma ((x - m / 2) / (m / 2))
theorem positiveExtension_contDiff m :
    ContDiff ℝ ∞ $ positiveExtension m := by
  unfold positiveExtension
  fun_prop
theorem positiveExtension_pos (hm : 0 < m) x :
    0 < positiveExtension m x := by
  unfold positiveExtension
  by_cases hx : x ≤ m / 2
  rw [sigma_zero $ div_nonpos_of_nonpos_of_nonneg ?_ ?_]
  all_goals nlinarith [sigma_nonneg $ (x - m / 2) / (m / 2)]
theorem positiveExtension_eq (hm : 0 < m) (hx : m ≤ x) :
    positiveExtension m x = x := by
  rw [positiveExtension, sigma_one]
  ring
  field_simp
  linarith
theorem one_lt_h1 : 1 < 1 + h d := lt_add_of_pos_right 1 d.h_pos
def profileL η :=
  positiveExtension (1 - 2 * d) $ L d η
theorem profileL_contDiff : ContDiff ℝ ∞ $ profileL d := by
  unfold profileL L positiveExtension
  fun_prop
theorem profileL_pos η : 0 < profileL d η :=
  positiveExtension_pos (by linarith [h_lt_half d]) _
theorem profileL_eq (hetaq2 : η ^ 2 < 1) :
    profileL d η = L d η := by
  apply positiveExtension_eq
  rotate_left
  unfold L
  all_goals nlinarith [h_pos d, h_lt_half d]
theorem eta_sq_le_one {η : ℝ} (hetaq2 : η ∈ Icc (-1) 1) : η ^ 2 ≤ 1 := by
  simp_all [abs_le]
variable (y0 x)
def profileS := exp $ y0 + 3 - x
def profileRadius :=
  sqrt (2 * exp (y0 + 3)) * exp (-x / 2)
def profileZ (y : R2) :=
  2 * (1 - y.1 ^ 2) / profileS y0 y.2
theorem profileS_pos : 0 < profileS y0 x := exp_pos _
theorem profileRadius_pos : 0 < profileRadius y0 x := by
  unfold profileRadius
  positivity
theorem profileRadius_contDiff : ContDiff ℝ ∞ $ profileRadius y0 := by
  unfold profileRadius
  fun_prop
theorem profileRadius_square :
    profileRadius y0 x ^ 2 = 2 * profileS y0 x := by
  unfold profileRadius profileS
  rw [mul_pow, sq_sqrt, ← exp_nat_mul, mul_assoc, ← exp_add]
  ring
  positivity
theorem profileZ_nonneg (hetaq2 : η ^ 2 ≤ 1) :
    0 ≤ profileZ y0 (η, x) := by
  unfold profileZ profileS
  bound
theorem profileRadius_edgeCoordinate (hR : 0 < R) :
    profileRadius y0 (edgeCoordinate (profileRadius y0 0) R) = R := by
  unfold profileRadius edgeCoordinate
  simp
  rw [exp_log]
  field_simp
  positivity
theorem edgeCoordinate_profileRadius :
    edgeCoordinate (profileRadius y0 0) (profileRadius y0 x) = x := by
  unfold profileRadius edgeCoordinate
  field_simp
  simp
  ring
variable (y : R2)
def profileCarrier :=
  C * profileS y0 y.2 ^ spatialExponent (1 + d) *
    extension (1 + d) (profileZ y0 y)
def profileCarrierRadial :=
  C * profileS y0 y.2 ^ (spatialExponent (1 + d) - 1) *
    (spatialExponent (1 + d) *
        extension (1 + d) (profileZ y0 y) -
      profileZ y0 y * deriv (extension $ 1 + d) (profileZ y0 y)) *
    profileRadius y0 y.2
theorem profileCarrier_contDiff :
    ContDiff ℝ ∞ $ profileCarrier C d y0 := by
  have := extension_contDiff $ one_lt_h1 d
  unfold profileCarrier profileZ profileS
  fun_prop (disch := simp)
theorem profileCarrierRadial_contDiff :
    ContDiff ℝ ∞ $ profileCarrierRadial C d y0 := by
  have := extension_contDiff $ one_lt_h1 d
  unfold profileCarrierRadial profileZ profileS profileRadius
  fun_prop (disch := simp)
end
theorem profileCarrier_pos (hC : 0 < C) d y0 x
    (hetaq2 : η ∈ uIcc1) : 0 < profileCarrier C d y0 (η, x) :=
  have h := profileZ_nonneg y0 x $ eta_sq_le_one hetaq2
  mul_pos (by unfold profileS
              positivity) $ extension_eq_profile _ h ▸ profile_pos (one_lt_h1 d) h
def profileChi d η := 2 * η / profileL d η
theorem profileChi_contDiff d : ContDiff ℝ ∞ $ profileChi d :=
  (contDiff_const.mul contDiff_id).div (profileL_contDiff d) $ by grind [profileL_pos]
theorem factor4_contDiff j {b : R2 → ℝ} : ContDiff ℝ ∞ b → ContDiff ℝ ∞ (factor 4 j b) := factor_contDiff four_pos j
attribute [scoped fun_prop] profileCarrier_contDiff profileCarrierRadial_contDiff profileRadius_contDiff profileL_contDiff profileChi_contDiff factor4_contDiff
section
variable (C d y0) (y : R2)
def profileBoundaryCoefficient :=
  2 * profileCarrier C d y0 y / profileRadius y0 y.2 * taperSlopeFactor d y.2
def profileTimeCoefficient :=
  profileRadius y0 y.2 ^ 3 * profileCarrier C d y0 y / (2 * profileL d y.1) *
    taperSlopeFactor d y.2
def profileCorrectionCoefficient :=
  (profileRadius y0 y.2 * profileCarrier C d y0 y -
    profileRadius y0 y.2 ^ 2 * profileCarrierRadial C d y0 y) * taperSlopeFactor d y.2
def profileAngularFactor :=
  profileBoundaryCoefficient C d y0 y + y.2 ^ 3 / profileRadius y0 y.2 ^ 2 *
    (factor 4 3 (profileTimeCoefficient C d y0) y +
      factor 4 3 (profileCorrectionCoefficient C d y0) y)
def profileAngularStress :=
  edge 4 y.2 / y.2 ^ 3 * profileBoundaryCoefficient C d y0 y +
    (primitive 4 3 (profileTimeCoefficient C d y0) y +
      primitive 4 3 (profileCorrectionCoefficient C d y0) y) /
      profileRadius y0 y.2 ^ 2
def profilePressureCoefficient :=
  profileCarrier C d y0 y ^ 2 * tailShape d (3 - y.2) * taperSlopeFactor d y.2
def profilePressureFactor :=
  profileChi d y.1 * factor 4 3 (profilePressureCoefficient C d y0) y
def profileAxialCoefficient := profileS y0 y.2 * profilePressureFactor C d y0 y
def profileAxialStress :=
  primitive 4 0 (profileAxialCoefficient C d y0) y / profileRadius y0 y.2
def profileStress :=
  (profileAngularStress C d y0 y, profileAxialStress C d y0 y)
def profileStressFactor :=
  (profileAngularFactor C d y0 y, y.2 ^ 6 * (factor 4 0 (profileAxialCoefficient C d y0) y / profileRadius y0 y.2))
theorem profileStressFactor_contDiff :
    ContDiff ℝ ∞ $ profileStressFactor C d y0 := by
  unfold profileStressFactor profileAngularFactor profileBoundaryCoefficient profileAxialCoefficient profileS profilePressureFactor profileTimeCoefficient profileCorrectionCoefficient profilePressureCoefficient
  fun_prop (disch := grind [profileRadius_pos, profileL_pos, pow_pos])
theorem profileStress_factorization :
    profileStress C d y0 y =
      (edge 4 y.2 / y.2 ^ 3) • profileStressFactor C d y0 y := by
  unfold profileStress profileStressFactor profileAxialStress profileAngularStress profileAngularFactor
  simp [primitive_eq_scale_mul_factor, scale]
  grind
theorem profileStress_contDiff :
    Sm $ profileStress C d y0 :=
  (funext $ profileStress_factorization C d y0) ▸ ((edge_div_pow_contDiff four_pos 3).comp
    contDiff_snd).smul (profileStressFactor_contDiff ..)
def profileSpeed (y : ℝ × ℝ) :=
  1 - profileRadius y0 y.2 * profileCarrierRadial C d y0 y / profileCarrier C d y0 y -
    2 * tailShapeDeriv d (3 - y.2) / tailShape d (3 - y.2)
theorem profileAngularVelocity_hasDerivAt_edge :
    HasDerivAt (fun u ↦ profileCarrier C d y0 (η, u) * tailShape d (3 - u))
      (-(profileRadius y0 x * profileCarrierRadial C d y0 (η, x)) / 2 * tailShape d (3 - x) -
        profileCarrier C d y0 (η, x) * tailShapeDeriv d (3 - x)) x := by
  have hs := profileS_pos y0 x
  have hS := (hasDerivAt_exp _).comp_const_sub (y0 + 3) x
  convert! (((hS.rpow_const $ .inl hs.ne').const_mul C).fun_mul $ ((extension_contDiff $ one_lt_h1 d).diff _).hasDerivAt.comp x $ (hS.inv hs.ne').const_mul $ 2 * (1 - η ^ 2)).mul $ (tailShape_hasDerivAt d _).comp_const_sub 3 x using 1
  unfold profileCarrierRadial profileCarrier profileZ
  simp [rpow_sub hs, ← profileS.eq_1]

  grind [profileRadius_square]
end
theorem profileAngularFactor_zero_pos (hC : 0 < C) d y0
    (hetaq2 : η ∈ uIcc1) : 0 < profileAngularFactor C d y0 (η, 0) := by
  unfold profileAngularFactor profileBoundaryCoefficient taperSlopeFactor
  simp
  bound [profileCarrier_pos hC d y0 0 hetaq2, profileRadius_pos, taperFactor_pos, rho_pos d]
def heatSlope d z :=
  -z * profileJet (1 + h d) 1 z /
    profile (1 + h d) z
variable {C : ℝ} (hC : 0 < C) (d : TailData) (y0)
include hC
theorem profileSpeed_contDiffOn :
    ContDiffOn ℝ ∞ (profileSpeed C d y0) $ uIcc1 ×ˢ univ := by
  have := tailShapeDeriv_contDiff d
  unfold profileSpeed
  fun_prop (disch := grind [profileCarrier_pos, tailShape_pos])
theorem profileSpeed_eq (heta : eta ^ 2 ≤ 1) :
    profileSpeed C d y0 (eta, δ) =
      2 + 2 * d - 2 * heatSlope d (profileZ y0 (eta, δ)) -
        2 * tailShapeDeriv d (3 - δ) / tailShape d (3 - δ) := by
  have hs := profileS_pos y0 δ
  have hz := profileZ_nonneg y0 δ heta
  have ha := one_lt_h1 d
  unfold profileSpeed profileCarrierRadial
    profileCarrier heatSlope
  rw [rpow_sub, rpow_one, extension_eq_profile _, ← iteratedDeriv_one, iteratedDeriv_extension_eq_profileJet ha 1]
  have := profile_pos ha hz
  field_simp
  all_goals grind [spatialExponent, profileRadius_square]
theorem profileSpeed_zero_gt_two
    (hetaq2 : η ∈ Icc (-1) 1) : 2 < profileSpeed C d y0 (η, 0) := by
  have ha := one_lt_h1 d
  simp only [profileSpeed_eq hC d y0 $ eta_sq_le_one hetaq2, heatSlope, tailShapeDeriv_factorization, edge_zero, zero_div, zero_mul, mul_zero]
  have hp := profileZ_nonneg y0 0 $ eta_sq_le_one hetaq2
  have := profile_pos ha hp
  field_simp
  linarith [profile_logSlope_lt ha hp]
end TerminalEdgeFactor

-- === NavierStokes.HeatSwitchHistoryDerivatives ===
namespace HeatSwitchHistoryDerivatives
open HeatSwitchCone Continuous StressActivation OutgoingHistories ProfileHistories
open HeatedOutgoing (CompensationWitness parameterDomain band)
def interiorDomain := logDomain (J := uIoo1) isOpen_Ioo
variable {H G : Point → ℝ} (w : CompensationWitness F XR C) (p : Point)
theorem realize_contDiffOn (hf : Sm f) (hg : ∀ p, g p = realize f delta w.coefficients p) :
    SmOn g interiorDomain.carrier := funext hg ▸ hf.comp_contDiffOn ((contDiffOn_const.prodMk $ w.smooth.comp contDiffOn_snd fun _ hp ↦ band $ Ioo_subset_Icc_self hp.2).prodMk contDiffOn_id)
@[local fun_prop] theorem logE_slice : Continuous fun y ↦ logE F XR w.coefficients (y, e) := logE_continuous_radial F w.radius_pos _
theorem logI_hasDerivAt :
    HasDerivAt (fun y ↦ logI F XR w.coefficients (y, p.2))
      (exp (3 * p.1 / 2) * logE F XR w.coefficients p) p.1 := by
  simp only [logI, realize, freeI, angularPatchHistory, finitePrefixAt, freeE_at_radius F w.radius_pos (c := w.coefficients)]
  apply ((I_hasDerivAt _ p).add (Continuous.integral_hasStrictDerivAt ?_ _ _).hasDerivAt).congr_deriv
  rw [← angularWeight, angularWeight_eq]
  unfold E Profile.logE
  ring
  fun_prop
theorem logS_hasDerivAt :
    HasDerivAt (fun y ↦ logS F XR w.coefficients (y, p.2))
      (exp p.1 * (F.logU p ^ 2 - logE F XR w.coefficients p ^ 2 / 2)) p.1 := by
  simp only [logS, realize, freeS, energyPatchHistory, finitePrefixAt, freeE_at_radius F w.radius_pos (c := w.coefficients)]
  apply ((S_hasDerivAt _ F.amp_contDiff p).sub ((Continuous.integral_hasStrictDerivAt ?_ _ _).hasDerivAt.const_mul _)).congr_deriv
  unfold X energyDensity U E Profile.logU Profile.logE
  ring
  fun_prop
theorem logPi_hasDerivAt :
    HasDerivAt (fun y ↦ logPi F XR w.coefficients (y, p.2))
      (logE F XR w.coefficients p ^ 2 / 2) p.1 := by
  simp only [logPi, realize, freePi, pressurePatchHistory, finitePrefixAt, freeE_at_radius F w.radius_pos (c := w.coefficients)]
  apply ((prefix_hasDerivAt $ pressureWeight_smooth _).add ((Continuous.integral_hasStrictDerivAt ?_ _ _).hasDerivAt.const_mul _)).congr_deriv
  unfold OutgoingHistories.pressureWeight E Profile.logE
  ring
  fun_prop
variable {p} (hH : SmOn H interiorDomain.carrier) (hp : p ∈ interiorDomain.carrier)
include hH hp
theorem within_parameter_eq :
    derivWithin (fun eta ↦ H (p.1, eta)) parameterDomain p.2 =
      parameterPartial H p :=
  (parameterPartial_hasDerivAt hH hp).hasDerivWithinAt.derivWithin
    $ uniqueDiffOn_Icc (by norm_num) _ $ Ioo_subset_Icc_self hp.2
theorem history_parameter_mixed_within (hODE : ∀ p,
      HasDerivAt (fun y ↦ H (y, p.2)) (G p) p.1) (hg : HasDerivAt (fun eta ↦ G (p.1, eta)) g p.2) :
    HasDerivAt (fun y ↦ derivWithin (fun eta ↦ H (y, eta)) parameterDomain p.2) g p.1 := by
  have hd := hH.contDiffAt_open interiorDomain.isOpen hp
  rw [funext fun y ↦ within_parameter_eq hH (p := (y, _)) ⟨trivial, hp.2⟩, hg.unique $ (parameterPartial_hasDerivAt (radialPartial_smooth hH) hp).congr_of_eventuallyEq $ eventually_of_mem (isOpen_Ioo.mem_nhds hp.2) fun e he ↦ (hODE _).unique $ radialPartial_hasDerivAt hH ⟨trivial, he⟩]
  convert radialPartial_hasDerivAt (parameterPartial_smooth hH) hp
  unfold radialPartial parameterPartial
  simpa [fderiv_clm_apply (hd.fderiv_right $ by simp).diffAt $ differentiableAt_const _] using hd.isSymmSndFDerivAt (by simp) _ _
end HeatSwitchHistoryDerivatives

-- === NavierStokes.SlowFirstOrderEdge ===
namespace SlowFirstOrderEdge
open TerminalEdgeFactor EdgeWeightJets PhysicalHeatCoordinates ParametricHeatTail
variable {w : R2} (C) (d : TailData) (x y0 η R) (y : R2)
def beta :=
  (2 * D d * η * profileChi d η -
    (1 - η ^ 2) * deriv (profileChi d) η) / profileL d η
def taperSecondFactor :=
  -8 * taperSlopeFactor d x + 3 * x ^ 2 * taperSlopeFactor d x -
    x ^ 3 * deriv (taperSlopeFactor d) x
theorem taperSecond_factorization :
    deriv (tailShapeDeriv d) (3 - x) =
      edge 4 x / x ^ 6 * taperSecondFactor d x := by
  have hh := (funext (tailShapeDeriv_factorization d) ▸ ((tailShapeDeriv_contDiff d).diff _).hasDerivAt.comp_const_sub 3 x).unique $ (edge_div_pow_eq_polynomial ▸ polynomialEdge_hasDerivAt four_pos _ x).mul ((taperSlopeFactor_contDiff d).diff x).hasDerivAt
  unfold polynomialEdge derivativePolynomial taperSecondFactor at *
  simp_all
  field_simp at *
  grind
def profileSource :=
  -profileCarrier C d y0 y *
    (profileChi d y.1 ^ 2 * deriv (tailShapeDeriv d) (3 - y.2) +
      beta d y.1 * tailShapeDeriv d (3 - y.2))
def sourceFactor :=
  -profileCarrier C d y0 y *
    (profileChi d y.1 ^ 2 * taperSecondFactor d y.2 +
      beta d y.1 * y.2 ^ 3 * taperSlopeFactor d y.2)
def primitiveCoefficient :=
  profileRadius y0 y.2 ^ 3 / 2 * sourceFactor C d y0 y
@[local fun_prop] theorem primitiveCoefficient_contDiff :
    ContDiff ℝ ∞ $ primitiveCoefficient C d y0 := by
  unfold primitiveCoefficient sourceFactor taperSecondFactor beta
  fun_prop (disch := grind [profileL_pos])
def radialSource :=
  profileSource C d y0 (η, edgeCoordinate (profileRadius y0 0) R)
def radialStress :=
  backwardStress (radialSource C d y0 η) R
def profileStress :=
  radialStress C d y0 y.1 $ profileRadius y0 y.2
def stressFactor :=
  factor 4 6 (primitiveCoefficient C d y0) y / profileRadius y0 y.2 ^ 2
theorem stressFactor_contDiff :
    Sm $ stressFactor C d y0 := by
  unfold Sm stressFactor
  fun_prop (disch := grind [profileRadius_pos, pow_pos])
theorem profileStress_factorization :
    profileStress C d y0 y = edge 4 y.2 / y.2 ^ 3 * stressFactor C d y0 y := by
  trans primitive 4 6 (primitiveCoefficient C d y0) y / profileRadius y0 y.2 ^ 2
  unfold profileStress radialStress backwardStress
  congr 1
  apply flat_integral (edgeCoordinate_profileRadius ..) $ by fun_prop
  intro u h
  unfold radialSource profileSource integrand primitiveCoefficient sourceFactor
  simp [taperSecond_factorization, tailShapeDeriv_factorization, profileRadius_edgeCoordinate y0 h]
  field_simp
  rw [primitive_eq_scale_mul_factor]
  unfold scale stressFactor
  field_simp
theorem profileStress_contDiff :
    Sm $ profileStress C d y0 :=
  (funext $ profileStress_factorization C d y0) ▸ ((edge_div_pow_contDiff four_pos 3).comp contDiff_snd).mul $ stressFactor_contDiff ..
def xChart (w : R2) :=
  (w.2, y0 + 3 - log w.1)
def stressX w :=
  profileStress C d y0 $ xChart y0 w
theorem xChart_contDiffOn {y0} :
    SmOn (xChart y0) {w : R2 | 0 < w.1} := by
  unfold SmOn xChart
  fun_prop (disch := grind)
theorem stressX_contDiffOn :
    SmOn (stressX C d y0) {w : R2 | 0 < w.1} :=
  (profileStress_contDiff ..).comp_contDiffOn xChart_contDiffOn
open SimilarityProfile hiding D
variable {p : PhysicalPoint}
theorem physicalChi_eq_logScale (ht : p.1 < 1) :
    logScaleDerivative d p = q d p ^ (-D d) * profileChi d (eta d p) := by
  rw [logScaleDerivative_eq, profileChi, profileL_eq d, rpow_neg]
  ring
  all_goals linarith [q_pos d.h_pos d.h_lt_half ht, eta_sq_lt_one d.h_pos d.h_lt_half ht]
def physicalTaper (p : PhysicalPoint) :=
  tailShape d $ log (X d p) - y0
variable (p)
def physicalAngular :=
  physicalHeat C (1 + d) p * physicalTaper d y0 p
def physicalSource :=
  -deriv (deriv fun z ↦ physicalAngular C d y0 (p.1, (p.2.1, z))) p.2.2
theorem stressX_eq_radialStress (hX : 0 < w.1) :
    stressX C d y0 w = radialStress C d y0 w.2 (sqrt $ 2 * w.1) := by
  unfold stressX profileStress xChart
  rw [← sqrt_sq (profileRadius_pos y0 _).le, profileRadius_square]
  simp [profileS, exp_log hX]
theorem physicalSource_radial_scaled (ht : t < 1) (hr : 0 < r) (hq : q d (radiusPoint t r z) = 1) (he : eta d (radiusPoint t r z) = z) :
    physicalSource C d y0 (radiusPoint t r z) = radialSource C d y0 z r := by
  have h0 := h_pos d
  have h1 := h_lt_half d
  rw [← profileRadius_edgeCoordinate y0 hr] at hq he ⊢
  set e := edgeCoordinate (profileRadius y0 0) r
  set p := radiusPoint t _ z
  have hS : p.2.1 = profileS y0 e := by simp [p, radiusPoint, profileRadius_square]
  have ht : p.1 < 1 := ht
  have hs := hS ▸ profileS_pos y0 e
  have hd := ((tailShapeDeriv_contDiff d).diff _).hasDerivAt.comp _ (
    (logX_hasDerivAt_z h0 h1 ht hs).sub_const y0) |>.fun_mul ((((q_hasDerivAt_z h0 h1 ht).rpow_const $ .inl $ hq ▸ one_ne_zero).mul $
    ((profileChi_contDiff d).diff _).hasDerivAt.comp _ $ eta_hasDerivAt_z h0 h1 ht).congr_of_eventuallyEq $ .of_forall fun z ↦ physicalChi_eq_logScale d ht).fun_neg
  unfold physicalSource physicalAngular physicalHeat
  dsimp only [comp_def] at *
  rw [deriv_const_mul_field', deriv_const_mul_field, show deriv (fun z ↦ physicalTaper d y0 (p.1, p.2.1, z)) = _ from
    funext fun z ↦ ((tailShape_hasDerivAt d _).comp z $ (logX_hasDerivAt_z h0 h1 (p := (_, _, z)) ht hs).sub_const y0).deriv, hd.deriv, physicalChi_eq_logScale d ht]
  have hdf := diffusion_eq_ratio h0 h1 ht
  have hz := he ▸ eta_sq_lt_one h0 h1 ht
  unfold radialSource profileSource profileCarrier spatialProfile X
  simp [hq, he] at hdf ⊢
  rw [hS, edgeCoordinate_profileRadius, ← hdf, extension_eq_profile _]
  unfold profileZ profileS diffusion beta qAxial etaAxial CoordinateAlgebra.d
  simp [profileL_eq d hz]
  ring_nf
  grind [profileZ_nonneg]
end SlowFirstOrderEdge

-- === NavierStokes.TerminalCone ===
namespace TerminalCone
open PhysicalHeatCoordinates SimilarityProfile TerminalEdgeFactor OutgoingDilation SlowFirstOrderEdge
def terminalStart d := tailStart d + 1 / 2
variable {eta XR y : ℝ} (F : Profile) (hXR : 0 < XR)
def normalization XR :=
  releasedNormalization F $ switchRadius F XR
def shift XR :=
  log (switchRadius F XR) - 1 / 5
def edgeDistance y :=
  tailEnd F - y
def profilePoint y (eta : ℝ) :=
  (eta, edgeDistance F y)
def releaseAmplitude (c : Parameters) :=
  radialAmplitude c.P c.dropLength c.lam (c.endpoint + flattenLength + 30 * log (1 / c.lam)) / 2
def releaseBudget c :=
  16 * exp 3 * (exp 3 - 1) * releaseAmplitude c
theorem eta_sq_lt_one (heta : eta ∈ uIoo1) : eta ^ 2 < 1 := by
  cases heta
  nlinarith
section
variable {d : TailData} {C y0 δ} (heta : eta ^ 2 < 1)
include heta
theorem normalized_carrier :
    heatAmplitude C (1 + d) (eta ^ 2) (profileRadius y0 δ) = profileCarrier C d y0 (eta, δ) ∧
    deriv (heatAmplitude C (1 + d) $ eta ^ 2) (profileRadius y0 δ) = profileCarrierRadial C d y0 (eta, δ) := by
  have hz := profileZ_nonneg y0 δ heta.le
  have ha := one_lt_h1 d
  have hder := iteratedDeriv_extension_eq_profileJet ha 1 hz
  unfold heatAmplitude
  rw [deriv_const_mul_field, radialProfile_first_derivative ha (by linarith) $ profileRadius_pos y0 δ]
  unfold radialProfile spatialProfile profileCarrier radialFirst spatialFirst profileCarrierRadial profileZ at *
  simp at hder
  rw [profileRadius_square, mul_div_cancel_left₀ _ two_ne_zero, ← extension_eq_profile _ hz]
  grind
theorem normalized_denominator :
    timeDenominator d (eta ^ 2) eta = profileL d eta := by
  simp [timeDenominator, normalized_section d heta, profileL_eq d heta]
theorem normalized_X :
    X d (radiusPoint (eta ^ 2)
      (profileRadius y0 δ) eta) = profileS y0 δ := by
  simp [radiusPoint, normalized_section d heta, profileRadius_square]

theorem normalized_angularStress :
    terminalStress C d (outgoingTaper d y0) (eta ^ 2) eta (profileRadius y0 δ) =
      profileAngularStress C d y0 (eta, δ) := by
  have hr0 := profileRadius_pos y0 δ
  have htap_der u (hu : 0 < u) :
      deriv (outgoingTaper d y0) (log $ X d $ radiusPoint (eta ^ 2) u eta) =
        tailShapeDeriv d (3 - edgeCoordinate (profileRadius y0 0) u) := by
    rw [← profileRadius_edgeCoordinate y0 hu]
    simp [normalized_X heta, profileS, outgoingTaper_deriv, edgeCoordinate_profileRadius]
    ring_nf
  have ht := outgoingTaper_contDiff d y0
  have hrad_der u (hu : 0 < u) := (flattening_radial_hasDerivAt eta d.h_pos d.h_lt_half heta hu $ ht.diff _).deriv
  simp [terminalStress_formula d.h_pos d.h_lt_half heta hr0 ht $ outgoingTaper_plateau d y0,
    hrad_der _ hr0, htap_der _ hr0, tailShapeDeriv_factorization, normalized_carrier heta, edgeCoordinate_profileRadius]
  unfold profileAngularStress profileBoundaryCoefficient profileTimeCoefficient profileCorrectionCoefficient timeResidual TerminalStress.correction
  congr 1
  ring
  congr 2
  all_goals
    apply flat_integral (edgeCoordinate_profileRadius y0 δ) $ by simp
                                                                 fun_prop
    intro u h
    simp [integrand, hrad_der, htap_der, tailShapeDeriv_factorization, normalized_denominator heta, ← normalized_carrier heta, profileRadius_edgeCoordinate y0, h]
    field_simp

theorem normalized_axialStress :
    axialBackwardStress C d (outgoingTaper d y0) (eta ^ 2) eta (profileRadius y0 δ) =
      profileAxialStress C d y0 (eta, δ) := by
  let φ s := -1 * log (s / profileS y0 0)
  have hlog_s s (hs : 0 < s) : profileS y0 (φ s) = s := by
    simp [profileS, φ, log_div hs.ne', exp_log hs]
  unfold axialBackwardStress profileAxialStress profileAxialCoefficient profilePressureFactor
  rw [profileRadius_square, mul_div_cancel_left₀ _ two_ne_zero]
  congr 1
  apply flat_integral (show φ _ = _ by simp [profileS, φ, ← exp_sub]) $ by
    unfold profileS profilePressureCoefficient
    fun_prop
  intro s hsp
  trans profileChi d eta * primitive 4 3 (profilePressureCoefficient C d y0) (eta, φ s)
  simp [primitive_eq_scale_mul_factor, integrand, scale]
  grind [edge_zero]
  rw [canonicalPressure_partialZ C d.h_pos d.h_lt_half heta hsp
    (outgoingTaper_contDiff d y0) (outgoingTaper_bounds d y0) $ outgoingTaper_plateau d y0, physicalChi_eq_logScale d heta]
  simp [axialPressureIntegral, outgoingTaper_deriv, outgoingTaper, normalized_section d heta]
  left
  symm
  apply flat_integral rfl $ by unfold profilePressureCoefficient
                               fun_prop
  intro u hup
  unfold integrand profilePressureCoefficient profileCarrier profileZ physicalHeat spatialProfile
  dsimp only
  rw [hlog_s _ hup, extension_eq_profile _ $ div_nonneg (by nlinarith) hup.le, show log u - y0 = 3 - φ u by
    grind [profileS, log_exp], tailShapeDeriv_factorization]
  ring
end
theorem releaseBudget_nonneg c : 0 ≤ releaseBudget c := by
  unfold releaseBudget releaseAmplitude radialAmplitude
  bound [c.P_pos]
theorem spec_exp32 t : exp (3*t/2) = exp t * exp (t/2) := by rw [← exp_add]
                                                             ring_nf
include hXR
theorem normalization_pos :
    0 < normalization F XR := releasedNormalization_pos F
      $ switchRadius_pos F hXR
theorem profileS_clock :
    profileS (shift F XR) (edgeDistance F y) = XR * exp y := by
  unfold profileS edgeDistance tailEnd shift
  simp [switchRadius_eq, log_mul hXR.ne']
  ring_nf
  rw [exp_add, exp_log hXR]
theorem tailTime_clock y :
    log (XR * exp y / switchRadius F XR) + 1 / 5 =
      y - tailStart F := by
  simp [switchRadius_eq, mul_div_mul_left _ _ hXR.ne', ← exp_sub]
  ring
end TerminalCone
end

-- === NavierStokes.TerminalHistoryBridge ===
namespace TerminalHistoryBridge
open HeatSwitchHistoryDerivatives LeadingStress TerminalEdgeFactor HeatedOutgoing HeatTailHistoryLimits ProfileHistories TerminalCone StressAlgebra
open SimilarityProfile hiding L D
open HeatSwitchCone hiding Coeff
open OutgoingDilation (integral_dilate_Ioc integral_dilate_Ioi switchRadius_pos powerH switchRadius patchClock carrierAmplitude)
open OutgoingHistories (dEta_hasDerivAt dEta_J_after_endpoint J_after_endpoint M_after_endpoint W_after_endpoint dEta_M_after_endpoint dY_hasDerivAt I_eq_integral S_eq_integral angular_past energy_past angularWeight_eq)
export HeatTailHistoryLimits (split_positive_integral)
export TerminalCone (normalization shift)
variable (F : Profile)
section
variable (XR : ℝ) (c : ℝ → Coeff) (p : R2)
def physicalAngular :=
  pullback F (-amplitudeExponent F)
    $ E F XR c
open HeatTailEdit ParametricHeatTail PhysicalHeatCoordinates in
theorem physicalAngular_eq_terminal {XR} (hXR : 0 < XR)
    c {p}
    (ht : p.1 < 1) (hs : 0 < p.2.1)
    (hfull : 1/2 ≤ log (X F p /
      switchRadius F XR) + 1/5) :
    physicalAngular F XR c p =
      physicalHeat (normalization F XR) (1+F) p *
        outgoingTaper F (shift F XR) (log $ X F p) := by
  have hK := switchRadius_pos F hXR
  have hq := q_pos F.h_pos F.h_lt_half ht
  have hx := div_pos hs hq
  unfold physicalAngular pullback SimilarityProfile.inner
  rw [E_after_switch F XR c _ (X F p) hXR $ full_switch_above_radius hK hx hfull]
  simpa only [log_div hx.ne' hK.ne', sub_add, X, physicalHeat, normalization, shift, releasedNormalization, outgoingTaper, exponent, amplitudeExponent] using physicalEdit_heat_carrier F hK hq hs (diffusion_eq_ratio F.h_pos F.h_lt_half ht) (by linarith) hfull
def forwardTheta :=
  logE F XR c p / sqrt (2 * XR * exp p.1) *
    (XR * exp p.1 * Qs F XR c p /
      L F p.2 - radialA F XR c p)
def forwardAxial :=
  XR * exp p.1 * Ns F XR c p /
    (L F p.2 * sqrt (2 * XR * exp p.1))
variable (G : R2 → ℝ)
def etaDerivative (p : R2) :=
  derivWithin (fun η ↦ G (p.1,η)) parameterDomain p.2
def thetaWeight η y :=
  let p := (y,η)
  XR*sqrt (2*XR)*((1-F)*logI F XR c p - axialExponent F*η*
    etaDerivative (logI F XR c) p - exp (3*y/2)*logE F XR c p) / L F η +
    sqrt (2*XR)*exp (y/2)*
      (2*radialPartial (logE F XR c) p-logE F XR c p)
def axialWeight η y :=
  let p := (y,η)
  (XR*(4*F*η*logS F XR c p - coordinateFactor η*
    etaDerivative (logS F XR c) p) + XR*exp y*
    (4*velocityExponent F*η*logPi F XR c p -
      coordinateFactor η*etaDerivative (logPi F XR c) p)) /
        L F η
def angularResidual :=
  let E := logE F XR c
  (velocityExponent F*E p +
    axialExponent F*p.2*parameterPartial E p +
    radialPartial E p) / L F p.2 -
      (2*radialPartial (radialPartial E) p-E p/2) / (XR*exp p.1)
def axialResidual :=
  (-4*velocityExponent F*p.2*logPi F XR c p +
    coordinateFactor p.2*etaDerivative (logPi F XR c) p -
    p.2*logE F XR c p^2) / L F p.2
def logPoint := (log $ p.1/XR,p.2)
def radialLift p := G $ logPoint XR p
end
theorem terminalStart_after_endpoint :
    F.endpoint < terminalStart F := by
  unfold terminalStart
  linarith [releaseStart_gt_flattenEnd F, tailStart_gt_release F, flattenEnd_gt_core F]
theorem radialB_after_endpoint XR c {p} (hp : F.endpoint < p.1) :
    radialB F XR c p = 0 := by
  simp [radialB, (dY_hasDerivAt F.logU_contDiff p).unique $ (hasDerivAt_const p.1 0).congr_of_eventuallyEq $ (eventually_gt_nhds hp).mono fun t ht ↦ F.logU_after p.2 ht.le]
section
variable {XR : ℝ}
theorem integral_log_radius {f : Rfn} (hXR : 0 < XR) y :
    (∫ u in Ioc 0 $ XR*exp y, f u) =
      XR * ∫ t in Iic y, exp t * f (XR*exp t) := by
  trans XR * ∫ v in Ioc 0 $ exp y, f (XR*v)
  simpa [mul_div_cancel₀ _ hXR.ne', mul_div_cancel_left₀ _ hXR.ne'] using
    integral_dilate_Ioc (f $ XR*·) XR (XR*exp y) hXR
  rw [← image_exp_Iic,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
      (fun t _ ↦ (hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn]
  simp
open intervalIntegral in
theorem past_update a f {g : Rfn} (hb : IntegrableOn f $ Iic b) (he : ∀ t ≤ a, f t = g t) (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    (∫ t in Iic y, g t) = (∫ t in Iic y, f t) + ∫ t in a..y, g t - f t := by
  have hI z : IntegrableOn f (Iic z) := (hb.union hf.integrableOn_Icc).mono_set Iic_subset_Iic_union_Icc
  have hga := (hI a).congr_fun he measurableSet_Iic
  rw [integral_sub (hg.intervalIntegrable a y) $ hf.intervalIntegrable a y]
  linarith [integral_Iic_sub_Iic (hI a) $ hI y, integral_Iic_sub_Iic hga $ (hga.union hg.integrableOn_Icc).mono_set $ Iic_subset_Iic_union_Icc (b := y), setIntegral_congr_fun (μ := volume) measurableSet_Iic he]
variable (hXR : 0 < XR)
include hXR
theorem sqrt_radius_exp y :
    sqrt (2*(XR*exp y)) = sqrt (2*XR)*exp (y/2) := by
  rw [← mul_assoc,sqrt_mul $ by positivity, exp_half]
variable (c) {η} (y)
theorem angularHistory_eq_logI :
    angularHistory F XR c η (XR*exp y) =
      XR*sqrt (2*XR)*logI F XR c (y,η) := by
  have := logE_continuous_radial F hXR c (eta := η)
  unfold angularHistory
  rw [integral_log_radius hXR, show logI F XR c (y, η) = ∫ t in Iic y, exp (3 * t / 2) * logE F XR c (t, η) by
      simp only [logI, realize, freeI, angularPatchHistory, finitePrefixAt, freeE_at_radius F hXR (c := c)]
      rw [past_update (patchClock F) (fun t ↦ exp (3 * t / 2) * F.logE (t, η)) ((angular_past F.reset η).1.congr_fun (fun t _ ↦ angularWeight_eq F.reset (t, η)) measurableSet_Iic) fun t ht ↦ by simp [logE_before_patch F hXR c (t, η) ht], I_eq_integral]
      congr 1
      grind]
  simp only [← integral_const_mul]
  congr 1
  ext
  unfold H logE
  simp [sqrt_radius_exp hXR, spec_exp32]
  ring
theorem energyHistory_eq_logS :
    energyHistory F XR c η (XR*exp y) = XR*logS F XR c (y,η) := by
  have := logE_continuous_radial F hXR c (eta := η)
  unfold energyHistory
  rw [integral_log_radius hXR, show logS F XR c (y, η) = ∫ t in Iic y, exp t * (F.logU (t, η) ^ 2 - logE F XR c (t, η) ^ 2 / 2) by
      simp only [logS, realize, freeS, energyPatchHistory, finitePrefixAt, freeE_at_radius F hXR (c := c)]
      rw [past_update (patchClock F) (fun t ↦ exp t * (F.logU (t, η) ^ 2 - F.logE (t, η) ^ 2 / 2)) (energy_past F.reset F.amp η).1 fun t ht ↦ by simp [logE_before_patch F hXR c (t, η) ht], S_eq_integral F.reset F.amp_contDiff, sub_eq_add_neg, ← neg_mul, ← intervalIntegral.integral_const_mul]
      congr 1
      grind]
  congr 2
  unfold energyDensity logE U OutgoingDilation.U Profile.U
  simp [hXR.ne']
theorem log_radius_hasDerivAt (hX : 0 < u) :
    HasDerivAt (log $ ·/XR) (1/u) u := by
  convert! ((hasDerivAt_id u).div_const XR).log (div_pos hX hXR).ne' using 1
  grind
variable {G : R2 → ℝ} (hG : SmOn G interiorDomain.carrier) {p : R2} (hp : 0 < p.1) (hm : logPoint XR p ∈ interiorDomain.carrier)
include hG hp hm
theorem radialLift_contDiffAt :
    SmAt (radialLift XR G) p :=
  (hG.contDiffAt_open interiorDomain.isOpen hm).comp p $ ((contDiffAt_fst.div_const XR).log (div_pos hp hXR).ne').prodMk contDiffAt_snd
theorem radialLift_partialX :
    partialX (radialLift XR G) p = radialPartial G (logPoint XR p)/p.1 :=
  ((partialX_hasDerivAt $ (radialLift_contDiffAt hXR hG hp hm).diffAt).unique $ (radialPartial_hasDerivAt hG hm).comp_of_eq _ (log_radius_hasDerivAt hXR hp) rfl).trans $ mul_one_div _ _
theorem radialLift_partialXX :
    partialEta (radialLift XR G) p = parameterPartial G (logPoint XR p) ∧ partialX (partialX $ radialLift XR G) p =
      (radialPartial (radialPartial G) (logPoint XR p)-radialPartial G (logPoint XR p))/p.1^2 :=
  ⟨((radialLift_contDiffAt hXR hG hp hm).diffAt.hasFDerivAt.comp_hasDerivAt p.2 $ (hasDerivAt_const p.2 p.1).prodMk $ hasDerivAt_id p.2 :).unique $ parameterPartial_hasDerivAt hG hm, ((partialX_hasDerivAt $ (partialX_smoothAt (radialLift_contDiffAt hXR hG hp hm) $ by simp).diffAt).unique $ ((partialX_hasDerivAt
    $ (radialLift_contDiffAt hXR (radialPartial_smooth hG) hp hm).diffAt).div
      (hasDerivAt_id _) hp.ne').congr_of_eventuallyEq $ eventually_of_mem (Ioi_mem_nhds hp) fun x hx ↦ radialLift_partialX hXR hG hx ⟨trivial, hm.2⟩).trans $ by
    simp [radialLift, radialLift_partialX hXR (radialPartial_smooth hG) hp hm]
    field_simp⟩
end
def amplitudeOperator V
    p :=
  partialT V p - 2*p.2.1*partialS (partialS V) p -
    2*partialS V p + V p/(2*p.2.1)
theorem eta_mem_interior {h} (hh : 0 < h) (hh' : h < 1/2)
    {p} (ht : p.1 < 1) :
    eta h p ∈ uIoo1 := abs_lt.mp $ (sq_lt_one_iff_abs_lt_one _).mp $ eta_sq_lt_one hh hh' ht
theorem amplitudeOperator_congr V (he : GermEq p V W) :
    amplitudeOperator W p = amplitudeOperator V p := by
  have h := he.fderiv (𝕜 := ℝ)
  simp [amplitudeOperator, partialT, partialS, h.self_of_nhds, he.self_of_nhds, (show partialS V =ᶠ[𝓝 p] partialS W from h.mono fun z hz ↦ DFunLike.congr_fun hz _).fderiv_eq]
variable {XR C y η} (hF : Specification F) (w : CompensationWitness F XR C)
include hF
theorem forward_stresses_eq_profile
    (hy : terminalStart F ≤ y) (hetaq : η ∈ parameterDomain) :
    forwardTheta F XR w.coefficients (y,η) =
      profileAngularStress (normalization F XR) F (shift F XR) (profilePoint F y η) ∧
    forwardAxial F XR w.coefficients (y,η) =
      profileAxialStress (normalization F XR) F (shift F XR) (profilePoint F y η) ∧
    radialA F XR w.coefficients (y,η) =
      profileSpeed (normalization F XR) F (shift F XR) (profilePoint F y η) := by
  have h0 := F.h_pos
  have h1 := F.h_lt_half
  have hK := w.radius_pos
  have hKs := switchRadius_pos F hK
  have hEs := realize_contDiffOn w (freeE_contDiff F) $ logE_eq_realize F hK
  have hPs := realize_contDiffOn (g := logPi F XR w.coefficients) w (freePi_contDiff F) fun _ ↦ rfl
  have hIs := realize_contDiffOn (g := logI F XR w.coefficients) w (freeI_contDiff F) fun _ ↦ rfl
  have hSs := realize_contDiffOn (g := logS F XR w.coefficients) w (freeS_contDiff F) fun _ ↦ rfl
  set c := w.coefficients
  let e0 := outgoingTaper F $ shift F XR
  let n0 := normalization F XR
  let a0 p := physicalHeat n0 (1+F) p * flattening F e0 p
  have hgerm p (hfull : 1/2 < log (X F p / switchRadius F XR) + 1/5) (ht : p.1 < 1) (hs : 0 < p.2.1) : let k := q F p^(-amplitudeExponent F-1)
      let z := logPoint XR $ inner F p
      amplitudeOperator a0 p = k * angularResidual F XR c z ∧ partialZ (canonicalPressure $ swirlCoefficient n0 F e0) p = k * axialResidual F XR c z := by
    have hq := q_pos h0 h1 ht
    have hx : 0 < (inner F p).1 := div_pos hs hq
    have hm : logPoint XR (inner F p) ∈ interiorDomain.carrier := ⟨trivial, eta_mem_interior h0 h1 ht⟩
    have hev := (continuousAt_fst.eventually_lt continuousAt_const ht).and $ (continuousAt_snd.fst.eventually_const_lt hs).and $ ((((inner_smoothAt h0 h1 ht).continuousAt.fst.div_const _).log (div_pos hx hKs).ne').add_const _).eventually_const_lt hfull
    constructor
    have hd := radialLift_contDiffAt hK hEs hx hm
    rw [amplitudeOperator_congr (pullback _ (-amplitudeExponent F) _), amplitudeOperator, partialT_pullback h0 h1 ht hd.diffAt,
      partialS_partialS_pullback h0 h1 ht $ hd.of_le $ by simp,
      partialS_pullback h0 h1 ht hd.diffAt]
    unfold angularResidual amplitudeExponent velocityExponent axialExponent pullback T timeCoeff
    simp [radialLift_partialX hK hEs hx hm,
      radialLift_partialXX hK hEs hx hm, radialLift, rpow_sub hq, ← SlowExpansionResidual.q_mul_X h0 h1 ht, logPoint, exp_log $ div_pos hx hK, D]
    grind
    filter_upwards [hev] with q ⟨ht, hs, hf⟩
    unfold pullback radialLift logPoint logE
    rw [exp_log, mul_div_cancel₀ _ hK.ne']
    exact physicalAngular_eq_terminal F hK _ ht hs hf.le
    exact div_pos (div_pos hs $ q_pos h0 h1 ht) hK
    unfold partialZ rDeriv
    rw [← EventuallyEq.fderiv_eq (f₁ := pullback _ (-2*amplitudeExponent F) _)]
    refine (partialZ_pullback h0 h1 ht $ (radialLift_contDiffAt hK hPs hx hm).diffAt).trans ?_
    unfold pullback Z axialCoeff axialResidual etaDerivative
    simp only [radialLift_partialX hK hPs hx hm,radialLift_partialXX hK hPs hx hm,(radialPartial_hasDerivAt hPs hm).unique $ logPi_hasDerivAt w _, within_parameter_eq hPs hm]
    unfold radialLift logPoint SimilarityProfile.inner coordinateFactor velocityExponent amplitudeExponent CoordinateAlgebra.d SimilarityProfile.D D
    unfold SimilarityProfile.inner at hx
    field_simp
    grind
    filter_upwards [hev] with p ⟨ht, hs, hf⟩
    have hq := q_pos h0 h1 ht
    set q := q F p
    unfold pullback radialLift logPoint
    rw [logPi_eq_canonical F w _ $ Ioo_subset_Icc_self $ eta_mem_interior h0 h1 ht, exp_log]
    unfold Pi canonicalPressure
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ show swirlCoefficient n0 F e0 _ ^ 2 = q^(-amplitudeExponent F*2)/2/q * canonicalKernel F XR _ (eta F p) _ by
        unfold swirlCoefficient flattening
        rw [← show q^(-amplitudeExponent F) * E F XR _ (u/q,eta F p) = _ from physicalAngular_eq_terminal F hK c (p := (_,u,p.2.2)) ht (lt_trans hs hu) $ le_trans hf.le $ by
          gcongr
          exact div_pos (div_pos hs hq) hKs
          exact div_le_div_of_nonneg_right hu.le hq.le,div_pow,mul_pow,sq_sqrt $ by grind,← rpow_two,← rpow_mul hq.le]
        unfold canonicalKernel
        field_simp),integral_const_mul,integral_dilate_Ioi
      _ q p.2.1 hq]
    field_simp
    rfl
    exact div_pos (div_pos hs hq) hK
  have hC := normalization_pos F hK
  have hm : Continuous (uncurry $ profilePoint F) := by unfold profilePoint edgeDistance
                                                        fun_prop
  have := EqOn.of_subset_closure (f := fun p ↦ ((forwardTheta F XR c p, forwardAxial F XR c p), radialA F XR c p)) ?_ (by
      let D := Ici (terminalStart F) ×ˢ parameterDomain
      let G := fun p : R2 ↦ (controls F w p.2,p)
      have hc : ContinuousOn G D :=
        (((continuousOn_const.prodMk w.smooth.continuousOn).prodMk $ continuousOn_const.prodMk $
          w.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc $ by norm_num) $ by simp).comp
          continuousOn_snd fun _ hp ↦ band hp.2).prodMk continuousOn_id
      have he :=
        (value_contDiff $ freeE_contDiff F).continuous.comp_continuousOn hc
      have hen p (hp : p ∈ D) : value (freeE F) (G p) ≠ 0 :=
        ne_of_gt $ (w.positive p.2 _ hp.2 $ by positivity).trans_eq $ logE_eq_realize F hK p
      have hq := (((angularNumerator_continuous F).comp_continuousOn hc).div ?_ fun p hp ↦ mul_ne_zero (exp_ne_zero _) $ hen p hp).congr fun p hp ↦ Qs_eq_family F w hp.2
      have hn := ((familyN_continuous F).comp_continuousOn hc).congr fun p hp ↦ Ns_eq_family F w hp.2
      have ha := (((radialNumerator_continuous F).comp_continuousOn hc).div he hen).congr fun p hp ↦ radialA_eq_family F w hp.2
      replace he := he.congr fun p _ ↦ logE_eq_realize F hK p
      unfold forwardTheta forwardAxial L
      fun_prop (disch := intro p hp
                         have := L_pos F.h_nonneg h1 $ eta_sq_le_one hp.2
                         unfold L at this
                         positivity)
      fun_prop) (((profileStress_contDiff n0 F $ shift F XR).continuous.comp hm).continuousOn.prodMk $ (profileSpeed_contDiffOn hC F $ shift F XR).continuousOn.comp hm.continuousOn fun p hp ↦ ⟨hp.2, trivial⟩) (prod_mono Ioi_subset_Ici_self Ioo_subset_Icc_self) (by norm_num [closure_prod_eq]) $ mk_mem_prod hy hetaq
  simpa [profileStress, and_assoc] using this
  rintro ⟨y, η⟩ ⟨hy, hetaq⟩
  have hm y : (y, η) ∈ interiorDomain.carrier := ⟨trivial, hetaq⟩
  have hde {G} (hg : SmOn G interiorDomain.carrier) {H a v} (hH : ∀ t ∈ uIoo1, H t = a * G (v, t)) : deriv H η = a * etaDerivative G (v, η) := by
    rw [etaDerivative, within_parameter_eq hg $ hm v]
    exact (((parameterPartial_hasDerivAt hg $ hm v).const_mul a).congr_of_eventuallyEq $ eventually_of_mem (isOpen_Ioo.mem_nhds hetaq) hH).deriv
  have he2 := eta_sq_lt_one hetaq
  have hb := Ioo_subset_Icc_self hetaq
  have hy_end := le_of_lt $ lt_trans (terminalStart_after_endpoint F) hy
  have hex y := exp_nat_mul (y/2) 2
  have hni := PhysicalHeatCoordinates.normalized_section F he2
  let r := profileRadius (shift F XR) $ edgeDistance F y
  have hr : 0 < r := profileRadius_pos _ _
  have hr2 : r ^ 2 / 2 = XR * exp y := by simp [r, profileRadius_square, profileS_clock F hK]
  have hlog_y : log (r ^ 2 / 2 / XR) = y := by simp [hr2, ne_of_gt hK]
  have hfull {u} (hu : r ^ 2 / 2 ≤ u) : 1 / 2 < log (X F (η ^ 2, u, η) / switchRadius F XR) + 1 / 5 := by
    grw [(hni u).2.1, ← hu, hr2]
    simp [terminalStart] at hy
    linarith [tailTime_clock F hK y]
  ext
  refine .trans ?_ $ normalized_angularStress he2
  choose hv _ hti using terminal_forcing_integrable η n0 (f := e0) h0 h1 he2 hr
      (outgoingTaper_contDiff ..) $ outgoingTaper_plateau _ _
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u (hu : r ≤ u) ↦ ?_) (hti.add hv).neg $ (show Tendsto (thetaWeight F XR c η) atTop $ 𝓝 0 by
        have ht := (((tail_tendsto 0 ?_ hetaq (angularHistory_formula · w) (1-F) $ axialExponent F*η).sub (show Tendsto (fun X ↦ X * (H F XR c (X, η) - powerH F XR X)) atTop $ 𝓝 0 by
              apply squeeze_zero_norm' _ $ by simpa using (tendsto_rpow_neg_atTop h0).const_mul $ ‖angularAmplitude F XR‖ * ExtendedHeatDebts.editBound false F |ParametricHeatTail.diffusion η| 0
              filter_upwards [eventually_ge_atTop $ tailStart F XR] with X hX
              have hXp := tailStart_pos hX
              rw [heated_difference_eq_kernel hK hb hX, norm_mul, norm_mul, norm_of_nonneg hXp.le]
              grw [tailKernel_bound h0 (tailStart_ge_one hX) le_rfl false 0, rpow_sub_one hXp.ne']
              field_simp
              simp [mul_comm])).div_const $ L F η).add (show Tendsto (fun X ↦ 2 * (X * deriv (fun u ↦ H F XR c (u, η)) X) - 2 * H F XR c (X, η)) atTop $ 𝓝 0 by
              have hc := extension_contDiff $ one_lt_h1 F
              have hz : Tendsto (2 * (1 - η ^ 2) / ·) atTop _ := tendsto_const_nhds.div_atTop tendsto_id
              apply ((((tendsto_rpow_neg_atTop h0).const_mul $ angularAmplitude F XR).mul $ (((hc.continuous.tendsto 0).comp hz).const_mul $ -2 * (1 + F.h)).sub $ (hz.mul $ ((hc.continuous_deriv $ by simp).tendsto 0).comp hz).const_mul 2).mono_right $ by simp).congr'
              filter_upwards [eventually_gt_atTop $ tailStart F XR] with X hX
              have hXp := tailStart_pos hX.le
              rw [heated_H_eq hK hb hX.le, ((((hasDerivAt_rpow_const $ .inl hXp.ne').const_mul _).fun_mul $ (hc.diff _).hasDerivAt.comp X $ (hasDerivAt_inv hXp.ne').const_mul _).congr_of_eventuallyEq $ (eventually_gt_nhds hX).mono fun _ hu ↦ heated_H_eq hK hb hu.le).deriv]
              unfold physicalProfile scaledProfile
              simp [rpow_sub_one hXp.ne']
              grind)
        simp at ht
        apply (ht.comp $ tendsto_exp_atTop.const_mul_atTop hK).congr
        intro y
        have hX := mul_pos hK $ exp_pos y
        rw [comp_apply, angularHistory_eq_logI F hK _,
          hde hIs fun t ht ↦ angularHistory_eq_logI F hK _ y,
          ((((hasDerivAt_const_mul 2).sqrt $ by positivity).fun_mul $ (radialPartial_hasDerivAt  hEs $ hm y).comp_of_eq _ (log_radius_hasDerivAt hK hX) $ by simp [mul_div_cancel_left₀ _ hK.ne']).congr_of_eventuallyEq $ by
            filter_upwards [Ioi_mem_nhds hX] with u hu
            unfold H logE
            simp [exp_log $ div_pos hu hK, mul_div_cancel₀ _ hK.ne']).deriv]
        unfold H thetaWeight logE
        simp [spec_exp32, sqrt_radius_exp hK, mul_div_cancel_left₀ _ hK.ne']
        field_simp
        grind
        simp).comp $ tendsto_log_atTop.comp $ ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos).atTop_div_const hK
  simp only [Pi.neg_apply, Pi.add_apply, ← mul_add, ← leadingResidual_eq_time_add, integral_neg, comp_apply, hlog_y,
    ← hr2, show thetaWeight F XR c η y = 2*(XR*exp y)*forwardTheta F XR c (y, η) by
    have : logE F XR _ (y, η) ≠ 0 := ne_of_gt $ w.positive η _ hb $ by positivity
    unfold thetaWeight forwardTheta radialA etaDerivative Qs angularPatchSource
    simp only [W_after_endpoint _ F.amp_contDiff η hy_end, J_after_endpoint F.reset F.amp η hy_end, dEta_J_after_endpoint F.reset F.amp_contDiff η hy_end, (radialPartial_hasDerivAt hEs $ hm y).deriv,
      mul_assoc 2 XR,sqrt_radius_exp hK, spec_exp32]
    field_simp
    grind] at hh
  unfold terminalStress backwardStress
  rw [eq_div_iff $ by positivity]
  linear_combination hh
  have hu' := lt_of_lt_of_le hr hu
  have hs := div_pos (pow_pos hu' 2) two_pos
  have hTd y : HasDerivAt (thetaWeight F XR c η) (-(XR*exp y)*sqrt (2*(XR*exp y))*angularResidual F XR c (y, η)) y := by
    have he := radialPartial_hasDerivAt hEs $ hm y
    convert! ((((((logI_hasDerivAt w (y, η)).const_mul _).sub
          $ (history_parameter_mixed_within hIs (hm y) (logI_hasDerivAt w) $ (parameterPartial_hasDerivAt hEs $ hm y).const_mul $ exp $ 3 * y / 2).const_mul _).sub $ (((hasDerivAt_id y).const_mul 3).div_const 2).exp.mul he).const_mul _).div_const _).fun_add
        $ (((hasDerivAt_id y).div_const 2).exp.const_mul _).fun_mul $ ((radialPartial_hasDerivAt (radialPartial_smooth hEs) $ hm y).const_mul 2).fun_sub he using 1
    unfold angularResidual velocityExponent
    simp [sqrt_radius_exp hK, spec_exp32]
    grind
  apply ((hTd _).comp u $ (log_radius_hasDerivAt hK hs).comp u $ radiusSquared_hasDerivAt u).congr_deriv
  let pt := radiusPoint (η ^ 2) u η
  have hf : ContDiffAt ℝ 2 e0 $ log $ X F pt := (outgoingTaper_contDiff ..).contDiffAt.of_le $ by simp
  have hA : ContDiffAt ℝ 2 a0 pt :=
    ((physicalHeat_contDiffAt n0 ?_ he2 hs).of_le $ by simp).mul $
      flattening_contDiffAt h0 h1 he2 hs hf
  simp only [Pi.neg_apply, Pi.add_apply, ← mul_add, ← leadingResidual_eq_time_add, (hgerm pt (hfull $ by gcongr) he2 hs).1, ← show amplitudeOperator a0 pt = leadingResidual n0 F e0 (η ^ 2) u η by
    refine .trans ?_ $ terminal_radial_residual n0 h0 h1 he2 hu' hf
    erw [(SimilarityProfile.partialT_hasDerivAt _ _ $ hA.differentiableAt two_ne_zero).deriv, radialSlice_second hA, (radialSlice_hasDerivAt $ hA.differentiableAt two_ne_zero).deriv]
    dsimp [amplitudeOperator, pt, radiusPoint, a0, heatAmplitude, radialFlattening,
      radialSlice, radialProfile, physicalHeat]
    field_simp
    ring]
  unfold SimilarityProfile.inner logPoint
  simp [pt, radiusPoint, hni, exp_log $ div_pos hs hK, mul_div_cancel₀ _ hK.ne', sqrt_sq hu'.le]
  field_simp
  linarith
  refine .trans ?_ $ normalized_axialStress he2
  have hh := ((tail_tendsto 0 pow_powerTail_tendsto hetaq (energyHistory_formula · hF w) (4 * F * η) $ coordinateFactor η).add $
    tail_tendsto 1 pow_powerTail_tendsto hetaq (pressure_formula · w) (4 * velocityExponent F * η) $ coordinateFactor η).div_const $ L F η
  simp at hh
  choose R hY hR using (((logX_radial_tendsto h0 h1 he2).eventually $
    eventually_ge_atTop $ shift F XR + 3).and $ eventually_ge_atTop r).exists
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u (hu : r ^ 2 / 2 ≤ u) ↦ ?_)
    (axialBackwardStress_bound hC h0 h1 he2 hr hR (outgoingTaper_contDiff _ _)
      (outgoingTaper_bounds _ _) (outgoingTaper_deriv_nonneg _ _) (outgoingTaper_plateau F _) hY).1.neg $ (show Tendsto (axialWeight F XR c η) atTop $ 𝓝 0 by
        apply (hh.comp $ tendsto_exp_atTop.const_mul_atTop hK).congr
        intro v
        rw [comp_apply, energyHistory_eq_logS F hK _,
          hde hSs fun t ht ↦ energyHistory_eq_logS F hK _ v,
          hde hPs fun t ht ↦ by rw [one_mul, logPi_eq_canonical F w _ $ Ioo_subset_Icc_self ht],
          ← logPi_eq_canonical F w (v, η) hb]
        unfold axialWeight
        ring).comp $ tendsto_log_atTop.comp $ tendsto_id.atTop_div_const hK
  simp [integral_neg, hlog_y] at hh
  rw [axialBackwardStress, eq_div_iff hr.ne']
  linarith [show axialWeight F XR c η y = r * forwardAxial F XR c (y, η) by
    unfold axialWeight forwardAxial etaDerivative Ns axialPatchSource
    simp [M_after_endpoint F.amp η hy_end, dEta_M_after_endpoint _ F.amp_contDiff η hy_end, F.logU_after η hy_end, show sqrt (2 * XR * exp y) = r by
        rw [← sqrt_sq hr.le]
        grind]
    field_simp
    ring]
  have hsu := lt_of_lt_of_le (by positivity) hu
  have hAd y : HasDerivAt (axialWeight F XR c η) _ y := (((((logS_hasDerivAt w (y, η)).const_mul _).fun_sub $ (history_parameter_mixed_within hSs
          (hm y) (logS_hasDerivAt w) $ (((dEta_hasDerivAt F.logU_contDiff (y, η)).pow 2).sub $ ((parameterPartial_hasDerivAt hEs $ hm y).pow 2).div_const 2).const_mul $ exp y).const_mul _).const_mul XR).fun_add $ ((hasDerivAt_exp y).const_mul XR).fun_mul $ ((logPi_hasDerivAt w (y, η)).const_mul _).fun_sub $ (history_parameter_mixed_within hPs
          (hm y) (logPi_hasDerivAt w) $ ((parameterPartial_hasDerivAt hEs $ hm y).pow 2).div_const 2).const_mul _).div_const _
  apply ((hAd _).comp u $ log_radius_hasDerivAt hK hsu).congr_deriv
  rw [F.logU_after η $ le_trans hy_end $ by grw [← hu, hlog_y]]
  simp
  erw [(hgerm (_, u, η) (hfull hu) he2 hsu).2]
  unfold axialResidual etaDerivative velocityExponent SimilarityProfile.inner logPoint
  simp [hni, exp_log $ div_pos hsu hK]
  field_simp
  ring
  have hE v (hv : terminalStart F < v) : logE F XR c (v, η) = profileCarrier (normalization F XR) F (shift F XR) (profilePoint F v η) * tailShape F (3 - edgeDistance F v) := by
    have hX := mul_pos hK $ exp_pos v
    unfold logE profileCarrier profileZ profilePoint
    rw [E_full_switch F XR c η _ hK hX hb $ by grind [terminalStart, tailTime_clock F hK v], tailTime_clock F hK v]
    simp [profileS_clock F hK]
    rw [extension_eq_profile _ $ div_nonneg ?_ hX.le]
    unfold edgeDistance tailEnd normalization releasedNormalization carrierAmplitude amplitudeExponent HeatTailEdit.exponent spatialProfile ParametricHeatTail.diffusion
    ring_nf
    linarith
  dsimp [radialA]
  rw [(((profileAngularVelocity_hasDerivAt_edge ..).comp_const_sub _ y).congr_of_eventuallyEq $ eventually_of_mem (Ioi_mem_nhds hy) hE).deriv, hE y hy]
  unfold profileSpeed profilePoint edgeDistance
  field_simp [ne_of_gt $ profileCarrier_pos hC _ _ _ hb, ne_of_gt $ tailShape_pos _]
  ring
open TailData in
theorem terminal_forward_cone
    (h4 : h F ≤ 1 / 4) (h5 : h F ≤ 1 / (1 + releaseBudget (core F))) (hK32 : 32 ≤ switchRadius F XR)
    (hy : terminalStart F ≤ y) (hy' : y < tailEnd F)
    (hetaq : η ∈ parameterDomain) :
    TrueAt F XR w.coefficients (y,η) := by
  have hK := w.radius_pos
  have hn := eta_sq_le_one hetaq
  have hL := L_pos F.h_nonneg F.h_lt_half hn
  have hX := mul_pos hK $ exp_pos y
  have hE : 0 < logE F XR _ (y,η) := w.positive η _ hetaq hX
  have hR : 0 < sqrt (2*XR*exp y) := by positivity
  have hd0 : 0 < edgeDistance F y ∧ edgeDistance F y ≤ 5 / 2 := by
    unfold terminalStart edgeDistance tailEnd at *
    grind
  choose h1 h2 h3 using forward_stresses_eq_profile F hF w hy hetaq
  unfold TrueAt normalV normalP normalJ sourceC sourceJ stressScale ratio forwardTheta forwardAxial profilePoint normalization shift at *
  rw [radialB_after_endpoint F XR _ $ lt_of_lt_of_le (terminalStart_after_endpoint F) hy]
  rw [h3] at h1 ⊢
  norm_num
  generalize Qs F XR _ _ = Q, Ns F XR _ _ = N, logE F XR _ _ = e, sqrt _ = r, XR * exp y = X, L F η = l, edgeDistance F y = δ, switchRadius F XR = K at *
  have hKp : 0 < K := by linarith
  have hC := releasedNormalization_pos F hKp
  generalize hy0 : log K - 1 / 5 = y0 at *
  have hS : K ≤ profileS y0 δ := (log_le_iff_le_exp hKp).1 $ by linarith
  have hro : profileRadius y0 δ ≤ profileRadius y0 0 := by unfold profileRadius
                                                           bound
  set C' := releasedNormalization F K
  have hc := (profileStress_contDiff C' F y0).continuous.comp $ .prodMk_left δ
  set T := profileAngularStress C' F y0 (η, δ)
  set A := profileAxialStress C' F y0 (η, δ)
  have hT : abs A ⊔ profileRadius y0 δ * profileCarrier C' F y0 (η, 0) / (2 * profileL F η) * (1 - tailShape F (3 - δ)) ≤ T := by
    apply le_on_closure _ (hc.snd.abs.max $ by fun_prop (disch := simp [ne_of_gt $ profileL_pos F _])).continuousOn hc.fst.continuousOn $ ge_of_eq (closure_Ioo $ by norm_num) hetaq
    intro e he
    have he2 := eta_sq_lt_one he
    apply max_le
    have hb := released_terminal_tilt F (y0 := y0) hKp h4 he2 (profileRadius_pos y0 δ) hro (one_le_exp three_pos.le) ?_ (by rwa [normalized_X he2]) ?_ ?_
    rw [normalized_angularStress he2, normalized_axialStress he2, (finalAngular_uniform_wait F 0 (releaseStart_gt_flattenEnd F).le le_rfl).trans (rfl : _ = releaseAmplitude F.core)] at hb
    apply (div_le_one hb.1).mp $ le_trans hb.2 _
    have := releaseBudget_nonneg F.core
    field_simp at h5
    unfold releaseBudget at *
    nlinarith [F.h_pos, pow_le_of_le_one F.h_nonneg (by linarith) four_ne_zero]
    simp only [profileRadius_square, profileS, mul_left_comm, ← exp_add]
    gcongr
    linarith
    iterate 2 simp [normalized_X he2, profileS, hd0.1]
    have hm := terminalStress_ge_mass hC F.h_pos F.h_lt_half he2 (profileRadius_pos y0 δ) hro (outgoingTaper_contDiff F y0) (outgoingTaper_deriv_nonneg F y0) (outgoingTaper_plateau F y0) $ by rw [normalized_X he2, profileS]
                                                                                                                                                                                                simp
    rwa [(normalized_carrier he2).1, normalized_denominator he2, normalized_angularStress he2, outgoingTaper, normalized_X he2, profileS, log_exp, sub_right_comm, add_sub_cancel_left] at hm
  choose ht2 hT using max_le_iff.1 hT
  replace hT := lt_of_lt_of_le (mul_pos (div_pos (mul_pos (profileRadius_pos y0 δ) $ profileCarrier_pos hC F y0 _ hetaq) $ mul_pos two_pos $ profileL_pos F η) $ sub_pos.mpr $ by simpa [outgoingTaper] using outgoingTaper_lt_one F $ by linarith) hT
  set V := profileSpeed C' F y0 (η, δ)
  have hs : 2 < V ∧ V ≤ 5/2 := by
    clear * - hC hn hS hK32 h4
    simp only [V, profileSpeed_eq hC F _ hn]
    have hz := profileZ_nonneg y0 δ hn
    have hz1 : profileZ y0 (η, δ) ≤ 1 / 16 := by unfold profileZ profileS at *
                                                 field_simp
                                                 nlinarith
    generalize profileZ y0 _ = z at *
    have ha := one_lt_h1 F
    have hder := profile_first_derivative_bound ha hz
    have hneg := profile_derivWithin_neg ha hz
    rw [← iteratedDerivWithin_one, iteratedDerivWithin_profile ha 1 hz] at hder hneg
    have hf := tail_taper_log_derivative F $ 3 - δ
    have hp : h F * (1 + h F) * z ≤ h F / 8 := by nlinarith [mul_le_mul_of_nonneg_left hz1 $ sq_nonneg $ h F]
    have hH : 1 / 2 ≤ profile (1 + h F) z := by linarith [abs_le.mp $ profile_h_sub_one_bound F.h_pos hz]
    have : heatSlope F z ≤ h F / 4 := by
      unfold heatSlope
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hder).1 hz]
    have : 0 ≤ heatSlope F z := by
      unfold heatSlope
      field_simp
      nlinarith
    grind
  have hP := sub_pos.1 $ pos_of_mul_pos_right (h1 ▸ hT) $ by positivity
  have hQ := pos_of_mul_pos_right ((div_pos_iff_of_pos_right hL).mp $ by linarith) hX.le
  refine ⟨hQ, by linarith, by linarith, (true_cone_iff $ by linarith).2 ⟨hP, ?_⟩⟩
  rw [show X * Q / l * (N / (e * Q)) = A * (r / e) by grind, show X * Q / l - V = T * (r / e) by grind]
  linarith [mul_le_mul_of_nonneg_right hs.2 $ sq_nonneg $ A * (r / e), mul_le_mul_of_nonneg_right (sq_le_sq.2 $ le_trans ht2 $ le_abs_self _) $ sq_nonneg $ r / e, pow_pos (mul_pos hT $ div_pos hR hE) 2]
end TerminalHistoryBridge
end

open ActivationStocks SmoothLoop UniformCone
open StressActivation hiding shearSize
-- === NavierStokes.RadialModulation ===
namespace RadialModulation
abbrev PhasePoint := ℝ × ℝ × ℝ
abbrev BaseProfile := ℝ → ℝ → ℝ
abbrev PrimitiveProfile := PhasePoint → ℝ
def phasePoint (n X η : ℝ) : PhasePoint := (X, η, n * log X)
variable (A : PrimitiveProfile) (z : PhasePoint) (n : ℝ) (q : Rfn)
def partialX := fderiv ℝ A z (1, 0, 0)
def modulatedE (E : BaseProfile) (A : PrimitiveProfile) X η :=
  E X η * exp (A (phasePoint n X η) / n)
def modulatedU (U : BaseProfile) (B : PrimitiveProfile) X η :=
  U X η + B (phasePoint n X η) / n
end RadialModulation
-- === NavierStokes.TrueConeLoop ===
namespace TrueConeLoop
def kernel u θ := (√(2 + u ^ 2) * cos θ - u) / (1 + u ^ 2 - u * √(2 + u ^ 2) * cos θ)
theorem kernel_den_pos u θ : √(2 + u ^ 2) - u * cos θ ≠ 0 ∧ 1 + u ^ 2 - u * √(2 + u ^ 2) * cos θ ≠ 0 ∧ 0 < u * kernel u θ + 1 := by
  have := sq_sqrt $ add_nonneg zero_le_two $ sq_nonneg u
  refine (fun h ↦ ⟨ne_of_gt h, (fun h2 ↦ ⟨ne_of_gt h2, ?_⟩) $ by nlinarith [sin_sq_add_cos_sq θ]⟩) $ by nlinarith [sqrt_nonneg $ 2 + u ^ 2, cos_sq_le_one θ]
  unfold kernel
  field_simp
  linarith
open intervalIntegral in
theorem kernel_moments : Sm (kernel ν) ∧ angularMean (kernel ν) = 0 ∧ angularMean (kernel ν · ^ 2) = 1 := by
  have hk : Sm $ kernel ν := by
    unfold Sm kernel
    fun_prop (disch := simp [kernel_den_pos])
  use hk
  rcases eq_or_ne ν 0 with rfl | hu
  unfold kernel angularMean
  simp [mul_pow]
  have hs := sq_sqrt $ add_nonneg zero_le_two $ sq_nonneg ν
  have hK := kernel_den_pos ν
  set a := √(2 + ν ^ 2) with ha
  have key θ := by
    choose hM hD _ using hK θ
    have hp := ((((hasDerivAt_sin θ).const_mul ν).fun_div (((hasDerivAt_cos θ).const_mul ν).const_sub a) hM).arctan.const_mul $ 2 / ν).congr_deriv (g' := kernel ν θ) ?_
    refine And.intro hp $ ((hasDerivAt_id θ).add $ ((hp.const_mul $ ν ^ 2 - 1).add $ ((hasDerivAt_sin θ).const_mul a).fun_div (((hasDerivAt_cos θ).const_mul $ ν * a).const_sub $ 1 + ν ^ 2) hD).div_const ν).congr_deriv (g' := kernel ν θ ^ 2) ?_
    all_goals
      simp [kernel, ← ha]
      field_simp
    linear_combination -(ν * hs) - ν * a ^ 2 * sin_sq_add_cos_sq θ
    linear_combination (ν - a * cos θ) * hs + ν * (cos θ * a * ν - ν ^ 2 - 2) * sin_sq_add_cos_sq θ
  choose k1 k2 using key
  simp [angularMean, integral_eq_sub_of_hasDerivAt (fun θ _ ↦ k1 θ) $ hk.continuous.intervalIntegrable _ _, integral_eq_sub_of_hasDerivAt (fun θ _ ↦ k2 θ) $ (hk.continuous.pow 2).intervalIntegrable _ _]
def solvedTilt m d p r θ := m + r * kernel (2 * r / d * p) θ
variable (m d p r)
theorem solvedTilt_moments : angularMean (solvedTilt m d p r ·) = m ∧ angularMean (fun θ ↦ (solvedTilt m d p r θ - m) ^ 2) = r ^ 2 := by
  simp [solvedTilt, mul_pow, angularMean_const_mul, kernel_moments, angularMean_add _ _ continuous_const $ kernel_moments.1.continuous.const_mul r, angularMean_const]
theorem solvedTilt_periodic : Periodic (solvedTilt m d p r) $ 2 * π := by
  unfold Periodic solvedTilt kernel
  simp
theorem solvedTilt_contDiff : Sm $ solvedTilt m d p r := contDiff_const.add $ contDiff_const.mul kernel_moments.1
theorem solvedTilt_projection {p1 p2 m d r} (hd : 0 < d) (hmargin : 2 ≤ p1 + p2 * m - d) θ :
    2 < p1 + p2 * solvedTilt m d p2 r θ := by
  choose _ _ h using kernel_den_pos (2 * r / d * p2) θ
  unfold solvedTilt
  generalize kernel _ θ = k at *
  field_simp at h
  nlinarith
open ParametricRephase
section
variable (a δ v : ℝ)
abbrev lowSpeed := 2 + δ / 8
def highSpeed := 2 + δ / 4
abbrev targetSpeed := 2 + δ / 2
def speedCutoff :=
  1 - smoothTransition ((v - lowSpeed δ) / (δ / 8))
def correctionRoot := speedCutoff δ v * sqrt (targetSpeed δ - v)
def correction := correctionRoot δ v ^ 2
def correctedSpeed := v + correction δ v
def varianceRoot := correctionRoot δ v / sqrt a
theorem varianceRoot_sq (ha : 0 < a) :
    varianceRoot a δ v ^ 2 = correction δ v / a := by
  unfold varianceRoot correction
  grind
variable {δ v} (hdq : 0 < δ)
include hdq
theorem speedCutoff_zero (hv : highSpeed δ < v) : speedCutoff δ v = 0 := by
  rw [speedCutoff, smoothTransition.one_of_one_le, sub_self]
  field_simp
  unfold highSpeed at *
  linarith
theorem correction_formula :
    correction δ v = speedCutoff δ v ^ 2 * (targetSpeed δ - v) := by
  unfold correction correctionRoot
  by_cases hv : highSpeed δ < v
  simp [speedCutoff_zero hdq hv]
  grind [highSpeed]
end
variable (a m d p δ : ℝ) (ha : 0 < a) (hdq : 0 < δ)
def nominalSpeed := a * (1 + m ^ 2)
def seedRho := correction δ $ nominalSpeed a m
def seedSpeed := correctedSpeed δ $ nominalSpeed a m
def seedTilt θ :=
  solvedTilt m d p (varianceRoot a δ $ nominalSpeed a m) θ
include hdq in
theorem seedSpeed_gt_two : 2 < seedSpeed a m δ := by
  unfold seedSpeed correctedSpeed
  by_cases hv : nominalSpeed a m ≤ lowSpeed δ
  rw [correction_formula hdq, speedCutoff, smoothTransition.zero_of_nonpos $ by grind [div_nonpos_iff], targetSpeed]
  linarith
  grind [correction, sq_nonneg]
def seedDensity :=
  densityOfTilt (seedTilt a m d p δ) a m (seedRho a m δ) (seedSpeed a m δ) ha
    (lt_trans two_pos $ seedSpeed_gt_two a m δ hdq)
    (solvedTilt_contDiff ..) (solvedTilt_periodic _ _ _ _)
    (solvedTilt_moments ..).1 ((solvedTilt_moments ..).2.trans $ varianceRoot_sq a δ _ ha) rfl
def InTrueCone p1 p2 A C :=
  0 < A ∧ 2 < A * (1 + (C / A) ^ 2) ∧ 2 < p1 + p2 * (C / A) ∧
    A * (1 + (C / A) ^ 2) < coneBound (p1 + p2 * (C / A)) (p2 - p1 * (C / A))
structure FamilyChoices (a m p1 p2 : X → ℝ) (K B : Set X) where
  (aMin d delta : ℝ)
  aMin_pos : 0 < aMin
  d_pos : 0 < d
  delta_pos : 0 < delta
  delta_le_one : delta ≤ 1
  aMin_le : ∀ x ∈ K, aMin ≤ a x
  projection_margin : ∀ x ∈ K, 2 ≤ p1 x + p2 x * m x - d
  cone_margin : ∀ x ∈ K, ∀ r ∈ Icc 0 (sqrt $ 3 / aMin), ∀ θ,
    2 + delta ≤ coneBound (p1 x + p2 x * solvedTilt (m x) d (p2 x) r θ)
      (p2 x - p1 x * solvedTilt (m x) d (p2 x) r θ)
  boundary_inactive : ∀ x ∈ B, highSpeed delta < nominalSpeed (a x) (m x)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a m p : E → ℝ) (d δ : ℝ) (hdq : 0 < δ)
def familyDensity :=
  fun x ↦ if hx : 0 < a x then seedDensity (a x) (m x) d (p x) δ hx hdq else seedDensity 1 0 d 0 δ one_pos hdq
def loopFamily (g : ℝ → ℝ → ℝ) :=
  rephaseFamily (familyDensity a m p d δ hdq) fun z ↦ g (seedSpeed (a z.1) (m z.1) δ) $ seedTilt (a z.1) (m z.1) d (p z.1) δ z.2
theorem loopFamily_eq {a m p d δ hdq} (hx : 0 < a x) φ :
    loopFamily a m p d δ hdq g (x, φ) = rephase (seedDensity (a x) (m x) d (p x) δ hx hdq) (fun θ ↦ g (seedSpeed (a x) (m x) δ) $ seedTilt (a x) (m x) d (p x) δ θ) φ := by
  unfold loopFamily rephaseFamily inverseMap familyDensity
  simp [hx]
  rfl
end TrueConeLoop
-- === NavierStokes.ParametricModulation ===
namespace ParametricModulation
open LoopMoments RadialModulation TrueConeLoop ParametricRephase
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (q : P × ℝ → ℝ) {K U : Set P}
attribute [local simp] extendedPrimitive zeroMeanPrimitive centeredSource periodicPrimitive
structure TrueConeRealization (a m p1 p2 : P → ℝ) (K B : Set P) where
  choices : FamilyChoices a m p1 p2 K B
  cutoff : CompactCutoff K {p | 0 < a p}
namespace TrueConeRealization
variable {a m p1 p2} {K B : Set P} (r : TrueConeRealization a m p1 p2 K B)
def angularLoop :=
  loopFamily a m p2 r.choices.d r.choices.delta
    r.choices.delta_pos loopA
def signedAxialLoop :=
  loopFamily a m p2 r.choices.d r.choices.delta
    r.choices.delta_pos loopC
attribute [local simp] angularLoop signedAxialLoop solvedTilt varianceRoot correctionRoot correction inverseMap familyPhase
def angularPrimitive :=
  extendedPrimitive r.cutoff r.angularLoop a fun _ ↦ -1 / 2
def axialPrimitive (E : P → ℝ) :=
  extendedPrimitive r.cutoff r.signedAxialLoop (fun p ↦ a p * m p) (-E · / 2)
theorem loop_periods_means
    p (hp : 0 < a p) :
    let A := fun θ ↦ angularLoop r (p, θ)
    let C := fun θ ↦ signedAxialLoop r (p, θ)
    Periodic A 1 ∧ Periodic C 1 ∧ intervalIntegral A 0 1 volume = a p ∧ intervalIntegral C 0 1 volume = a p * m p := by
  rcases r with ⟨⟨_, d, δ, _, _, hdq⟩⟩
  simp [loopFamily_eq hp]
  generalize m p = m, a p = a, p2 p = p at *
  have ht : Continuous $ seedTilt a m d p δ := (solvedTilt_contDiff ..).continuous
  choose _ hA hC using angular_rephasing_moments _ _ _ _
    _ hp.ne' (ne_of_gt $ lt_trans two_pos $ seedSpeed_gt_two a m δ hdq) ht
    (solvedTilt_moments ..).1 ((solvedTilt_moments ..).2.trans $ varianceRoot_sq a δ _ hp) rfl
  use rephase_periodic _ _ ?_, rephase_periodic _ _ ?_, .trans ?_ hA, .trans ?_ hC
  iterate 2 simp [Periodic, seedTilt, kernel]
  all_goals rw [integral_rephase, angularMean, ← intervalIntegral.integral_div]
  all_goals first
    | simp [seedDensity, densityOfTilt, mul_div_assoc', mul_comm]
    | simp [loopA, loopC]
      fun_prop (disch := intro
                         positivity)
theorem constructed_trueCone (hx : x ∈ K)
    (hrelaxed : nominalSpeed (a x) (m x) < coneBound (p1 x + p2 x * m x) (p2 x - p1 x * m x)) φ :
    InTrueCone (p1 x) (p2 x) (angularLoop r (x, φ)) (signedAxialLoop r (x, φ)) := by
  rcases r with ⟨⟨amin, d, δ, hamin, hd, hdq, hd1, hle, hmargin, hU⟩⟩
  specialize hle x hx
  have ha := lt_of_lt_of_le hamin hle
  specialize hmargin x hx
  specialize hU x hx
  simp [loopFamily_eq ha, rephase]
  generalize m x = m, p1 x = p1, p2 x = p2, a x = a at *
  have hv := seedSpeed_gt_two a m δ hdq
  generalize (phaseHomeomorph _).symm φ = θ
  unfold InTrueCone seedTilt seedSpeed correctedSpeed at *
  rw [loop_slope _ _ (ne_of_gt $ lt_trans two_pos hv), loopA, div_mul_cancel₀ _ (one_add_sq_pos _).ne']
  use by positivity, hv, solvedTilt_projection hd hmargin θ
  by_cases hv : highSpeed δ < nominalSpeed a m
  simpa [speedCutoff_zero hdq hv]
  choose hz0 hz1 using show speedCutoff δ (nominalSpeed a m) ∈ Icc 0 1 by simp [speedCutoff, smoothTransition.nonneg, smoothTransition.le_one]
  have : correction δ (nominalSpeed a m) ≤ 2 + δ / 2 - nominalSpeed a m := by
    rw [correction_formula hdq]
    unfold highSpeed targetSpeed at *
    nlinarith [mul_le_one₀ hz1 hz0 hz1]
  linarith [hU (varianceRoot a δ _) ⟨by
    unfold varianceRoot correctionRoot
    positivity, le_sqrt_of_sq_le $ by
    rw [varianceRoot_sq a δ _ ha]
    gcongr
    unfold nominalSpeed at *
    nlinarith⟩ θ]
variable (E) (ha : Sm a) (hm : Sm m) (hp2 : Sm p2)
include ha hm hp2
theorem loop_smooth :
    let S := {p | 0 < a p} ×ˢ univ
    SmOn r.angularLoop S ∧ SmOn r.signedAxialLoop S := by
  intro S
  let c := choices r
  have : Sm $ correctionRoot c.delta := contDiff_iff_contDiffAt.mpr fun v ↦ by
    by_cases hv : highSpeed c.delta < v
    exact contDiffAt_const.congr_of_eventuallyEq $ (lt_mem_nhds hv).mono fun w hw ↦ by
      simp [speedCutoff_zero c.delta_pos hw]
      rfl
    unfold correctionRoot speedCutoff
    fun_prop (disch := grind [highSpeed, c.delta_pos])
  choose ht hv using show SmOn (uncurry fun x ↦ seedTilt (a x) (m x) c.d (p2 x) c.delta) S ∧ SmOn (uncurry fun x _ ↦ seedSpeed (a x) (m x) c.delta) S by
    unfold seedTilt varianceRoot solvedTilt kernel seedSpeed correctedSpeed correction nominalSpeed SmOn uncurry
    constructor
    all_goals fun_prop (disch := intro z hz
                                 first | positivity | grind [kernel_den_pos])
  have hden := (contDiffOn_const (c := 1)).add $ ht.pow 2
  let d := familyDensity a m p2 c.d c.delta c.delta_pos
  have hinv : SmOn (inverseMap d) S := by
    have hphase : SmOn (familyPhase d) S := primitive_smoothOn (fun z ↦ (d z.1).rate z.2) (isOpen_lt continuous_const ha.continuous) $ (((ha.fst'.contDiffOn.mul hden).div hv fun z _ ↦ ne_of_gt $ lt_trans two_pos $ seedSpeed_gt_two _ _ _ c.delta_pos).div_const $ 2 * π).congr fun z hz ↦ by
      simp [d, familyDensity, hz.1.out]
      rfl
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    let a' := inverseMap d z
    replace hphase := hphase.contDiffAt $ ((isOpen_lt continuous_const ha.continuous).prod isOpen_univ).mem_nhds (x := a') hz
    have hforward := contDiffAt_fst.prodMk hphase
    have hd := hphase.diffAt.hasFDerivAt
    let e0 := ne_of_gt $ (d a'.1).positive a'.2
    let B := ContinuousLinearEquiv.unitsEquivAut ℝ $ Units.mk0 _ e0
    let D := rDeriv (familyPhase d) a'
    let L := (ContinuousLinearEquiv.refl ℝ P).skewProd B $ D.comp $ .inl ℝ P ℝ
    have hL : HasFDerivAt _ ↑L a' := (hasFDerivAt_fst.prodMk hd).congr_fderiv $ ContinuousLinearMap.ext fun y ↦ Prod.ext rfl $ by
      have hv : D (0, y.2) = B y.2 := congrArg (· y.2) $ (hd.comp a'.2 $ hasFDerivAt_prodMk_right _ _).unique $ (phaseMap_hasDerivAt _ _).hasFDerivAt_equiv e0
      simp [L, ← hv, ← map_add]
      rfl
    simpa [a', ← phaseHomeomorph_apply] using (hforward.to_localInverse hL $ by simp).congr_of_eventuallyEq $ (hforward.hasStrictFDerivAt' hL $ by simp).localInverse_unique $ .of_forall fun z ↦ by simp [← phaseHomeomorph_apply]
  have hc {f} (h : SmOn f S) := (h.div hden fun z _ ↦ by positivity).comp hinv fun _ ↦ id
  use hc hv, hc $ hv.mul ht
theorem primitives_smooth
    (hE : Sm E) :
    Sm r.angularPrimitive ∧ Sm (axialPrimitive r E) := by
  choose hs1 hs2 using loop_smooth r ha hm hp2
  refine ⟨extendedPrimitive_contDiff hs1 ?_ ha contDiff_const, extendedPrimitive_contDiff hs2 ?_ (ha.mul hm) $ hE.neg.div_const 2⟩
  all_goals exact isOpen_lt continuous_const ha.continuous
theorem primitives_periodic
    p :
    Periodic (fun θ ↦ angularPrimitive r (p, θ)) 1 ∧
      Periodic (fun θ ↦ axialPrimitive r E (p, θ)) 1 := by
  choose hs1 hs2 using loop_smooth r ha hm hp2
  choose h1 h2 h3 h4 using loop_periods_means r
  use extendedPrimitive_periodic hs1 h1 h3 p, extendedPrimitive_periodic hs2 h2 h4 p
omit hp2 in
theorem boundary_vanishing :
    ∃ N, IsOpen N ∧ B ⊆ N ∧ ∀ p ∈ N, ∀ θ,
      angularPrimitive r (p, θ) = 0 ∧ axialPrimitive r E (p, θ) = 0 := by
  use {x | highSpeed r.choices.delta < nominalSpeed (a x) (m x)}, isOpen_lt continuous_const (by
    unfold nominalSpeed
    fun_prop), r.choices.boundary_inactive
  intro x hx θ
  unfold angularPrimitive axialPrimitive extendedPrimitive zeroMeanPrimitive periodicPrimitive
  simp [loopFamily_eq (show 0 < a x by
    unfold highSpeed nominalSpeed at hx
    nlinarith [hx.out, r.choices.delta_pos]), rephase, seedTilt, speedCutoff_zero r.choices.delta_pos hx, seedSpeed, correctedSpeed, loopA, loopC]
  simp [nominalSpeed, mul_assoc, mul_div_assoc, ne_of_gt $ one_add_sq_pos _]
end TrueConeRealization
abbrev RadialParameter := R2
variable (Q : RadialParameter × ℝ → ℝ) {a m p1 p2} {K B : Set RadialParameter} (r : TrueConeRealization a m p1 p2 K B)
def asRadialPrimitive : PrimitiveProfile :=
  fun z ↦ Q ((z.1, z.2.1), z.2.2)
theorem asRadialPrimitive_contDiff
 (hQ : Sm Q) :
    Sm $ asRadialPrimitive Q :=
  hQ.comp $ by fun_prop
def realizedE (E : RadialParameter → ℝ)
    n X η :=
  modulatedE n (fun X η ↦ E (X, η))
    (asRadialPrimitive r.angularPrimitive) X η
def realizedU (E U : RadialParameter → ℝ)
    n X η :=
  modulatedU n (fun X η ↦ U (X, η))
    (asRadialPrimitive $ r.axialPrimitive E) X η
end ParametricModulation
open RadialModulation ParametricModulation Metric ProfileHistories ActivationContinuation
-- === NavierStokes.ModulatedHistories ===
namespace ModulatedHistories
open FiveProfileMoments ShapeTransition ProfileHistories.Profiles ContinuousLinearMap SmoothParameterIntegral intervalIntegral
abbrev Field := Point → ℝ
abbrev Debt := FiveProfileMoments.Debt
abbrev Coeff := FiveProfileMoments.Coeff
structure Window where
  (left right : ℝ)
  left_pos : 0 < left
  ordered : left < right
def Window.clamp (W : Window) X :=
  projIcc W.left W.right W.ordered.le X
open Window
def densityAt (X f U : ℝ) : Debt :=
  ![U, 2 * X * f, U * (2 * X * f), U ^ 2 - X * f ^ 2, f ^ 2]
def density (f U : Field) (p : Point) := densityAt p.1 (f p) $ U p
theorem density_contDiff {f U} (hf : Sm f) (hU : Sm U) i : Sm (density f U · i) := by
  unfold Sm density densityAt
  fin_cases i
  all_goals
    simp
    fun_prop
variable {a m p1 p2} {K B : Set Point} (W : Window) (r : TrueConeRealization a m p1 p2 K B)
def rawF
    (f : Field) N (p : Point) :=
  realizedE r f N p.1 p.2
def rawU
    (E U : Field) N (p : Point) :=
  realizedU r E U N p.1 p.2
def densityDifference (f E U : R2 → ℝ) N p :=
  density (rawF r f N) (rawU r E U N) p - density f U p
def historyDifference f E U N X eta :=
  fun i ↦ ∫ s in W.left..clamp W X, densityDifference r f E U N (s, eta) i
theorem spec_smooth_extension [NormedAddCommGroup α] [NormedSpace ℝ α] [FiniteDimensional ℝ α] [NormedAddCommGroup V] [NormedSpace ℝ V] {K} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) {f : α → V} (hf : SmOn f O) :
    ∃ g, Sm g ∧ EqOn g f K := by
  rcases exists_compactCutoff K O hK hO hKO with ⟨chi⟩
  use chi.value • f, contDiff_iff_contDiffAt.mpr fun p ↦ ?_, fun p hp ↦ by simp [chi.one_on, chi.contains hp]
  by_cases hp : p ∈ O
  exact chi.smooth.contDiffAt.smul $ hf.contDiffAt_open hO hp
  exact contDiff_zero_fun.contDiffAt.congr_of_eventuallyEq $ (chi.zero_near p hp).mono fun q hq ↦ by simp [hq]
theorem debt_jet_le {v : ℝ → Debt} (hv : Sm v) {M} (h : ∀ i, |iteratedDeriv j (v · i) eta| ≤ M) : ‖jDeriv j v eta‖ ≤ M := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, pi_norm_le_iff_of_nonempty]
  exact fun i ↦ le_of_eq_of_le (congrArg (fun T ↦ |T fun _ ↦ 1|) ((proj i).iteratedFDeriv_comp_left hv.contDiffAt $ nat_le_infty j).symm) $ h i
def splice (base actual : Field) p :=
  if p.1 ∈ Ioc W.left W.right then actual p else base p
section
variable {base actual p}
attribute [local grind] splice
theorem splice_eq_after 
    (hp : right W < p.1) : splice W base actual p = base p := by
  grind
theorem splice_germ :
    (p.1 ∉ Icc W.left W.right → splice W base actual =ᶠ[𝓝 p] base) ∧
      (actual =ᶠ[𝓝 (left W, p.2)] base → actual =ᶠ[𝓝 (right W, p.2)] base →
        p.1 ∈ Icc W.left W.right → splice W base actual =ᶠ[𝓝 p] actual) := by
  constructor
  intro hp
  filter_upwards [continuousAt_fst.eventually $ isClosed_Icc.compl_mem_nhds hp] with q hq
  grind
  intro hl hr hp
  by_cases h : p.1 ∈ Ioo W.left W.right
  filter_upwards [continuousAt_fst.eventually $ isOpen_Ioo.mem_nhds h] with q hq
  grind
  filter_upwards [show actual =ᶠ[𝓝 p] base by grind] with q hq
  grind
end
def localizedF
    (f : Field) (N : ℝ) : Field := splice W f $ rawF r f N
def localizedU
    (E U : Field) (N : ℝ) : Field := splice W U $ rawU r E U N
theorem localized_density_difference
    f E U :
    density (localizedF W r f N) (localizedU W r E U N) (X, eta) i -
      density f U (X, eta) i =
      (Ioc W.left W.right).indicator (fun s ↦ densityDifference r f E U N (s, eta) i) X := by
  unfold localizedF localizedU densityDifference density splice indicator
  split_ifs
  all_goals simp
def axisHistory f U (p : Point) :=
  fun i ↦ ∫ s in 0..p.1, density f U (s, p.2) i
section
variable {D} (P : Profiles D) (p : Point)
def profileRows : Debt :=
  ![M P p, I P p, J P p, S P p, pressure P p]
theorem profileRows_eq_axisHistory :
    profileRows P p = axisHistory P.f P.U p + Pi.single 4 (pressure0 P p.2) := by
  unfold profileRows axisHistory density densityAt M I J S pressure transportDensity energyDensity H primitive
  ext i
  fin_cases i
  all_goals simp [add_comm]
end
section
variable (P : Patch)
open TerminalCompensation.Patch
section
variable (A : Rfn) (c : ℝ → Coeff) (p : Point)
def editU := A p.2 * u P (c p.2) p.1
def editE := A p.2 * e P (c p.2) p.1
def editF := editE P A c p / sqrt (2 * p.1)
def applyRepairF (f : Field) p := f p + editF P A c p
def applyRepairU (U : Field) p := U p + editU P A c p
end
attribute [local simp] editU editE editF applyRepairF applyRepairU u_zero_outside e_zero_outside physicalDensity_zero_outside axisHistory densityAt
theorem repair_preserves_outside A c f U {p} (hp : p.1 ∉ Ioo P.left P.right) :
    applyRepairF P A c f p = f p ∧ applyRepairU P A c U p = U p := by
  simp [hp]
section
variable {A : Rfn} {c : ℝ → Coeff} (hA : Sm A) (hc : Sm c)
include hA hc
theorem editU_contDiff : Sm $ editU P A c := by
  unfold Sm editU u correction Rfn at *
  fun_prop
theorem editE_contDiff : Sm $ editE P A c := by
  unfold Sm editE e correction Rfn at *
  fun_prop
theorem editF_contDiff : Sm $ editF P A c := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.1 < left P
  apply contDiffAt_const.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually $ gt_mem_nhds hp] with q hq
  simp [hq.asymm]
  rfl
  have := editE_contDiff P hA hc
  unfold editF Rfn at *
  fun_prop (disch := grind [left_pos P])
end
theorem physical_mixed_edits_bound S
    (hS : IsCompact S) A (hA : Sm A) q :
    ∃ K, 0 < K ∧ ∀ c, Sm c → ∀ eps, 0 ≤ eps →
      FiniteJetBound q c S eps → ∀ eta ∈ S, ∀ k ≤ q, ∀ j ≤ q, ∀ X,
        ‖jDeriv j (fun e ↦ iteratedDeriv k (fun x ↦ editU P A c (x, e)) X) eta‖ ≤ K * eps ∧
        ‖jDeriv j (fun e ↦ iteratedDeriv k (fun x ↦ editE P A c (x, e)) X) eta‖ ≤ K * eps := by
  choose B0 hB0 hAb using compact_jet_bound isOpen_univ hA.contDiffOn hS (subset_univ _) q
  choose Cj hCj0 hCj using spatial_jet_bound P
  choose J hJ hJC using finite_prefix_ub Cj 1 q
  use J * 2 ^ q * B0, by positivity
  intro c hc eps heps hcb eta heta k hk j hj X
  have fin {L : LinR Coeff ℝ} hL := le_trans (L.norm_iteratedFDeriv_comp_left (hA.smul hc).contDiffAt $ nat_le_infty j) $ mul_le_mul (le_trans (opNorm_le_bound _ (hCj0 k).le hL) $ hJC k hk) (smul_jet_bound_at hA.contDiffAt hc.contDiffAt hj (hAb eta heta) (hcb eta heta)) (norm_nonneg _) $ by linarith
  constructor
  all_goals simpa [← uJetEval_apply, ← eJetEval_apply, comp_def, mul_assoc] using fin fun c ↦ by simp [uJetEval_apply, eJetEval_apply, hCj k c X]
theorem axisHistory_repair_sub b A c f U eta X (hX : right P ≤ X)
    (hU : ∀ x ∈ Ioo P.left P.right, U (x, eta) = 0)
    (hE : ∀ x ∈ Ioo P.left P.right, sqrt (2 * x) * f (x, eta) = A eta * x ^ b)
    (hi : ∀ i, IntervalIntegrable (fun x ↦ density f U (x, eta) i) volume 0 X) :
    axisHistory (applyRepairF P A c f) (applyRepairU P A c U) (X, eta) -
      axisHistory f U (X, eta) = physicalMoments P b (A eta) 0 (c eta) := by
  ext i
  simp [fun x ↦ show density (applyRepairF P A c f) (applyRepairU P A c U) (x, eta) = density f U (x, eta) + physicalDensity P b (A eta) 0 (c eta) x by
    unfold density
    by_cases hX : x ∉ Ioo P.left P.right
    simp [hX]
    rw [← local_profile_change _ hU hE x]
    ext i
    fin_cases i
    all_goals simp [profileChangeDensity]
    all_goals grind [left_pos P]]
  rw [integral_add (hi i) (physicalDensity_integrable ..).intervalIntegrable, add_sub_cancel_left, integral_eq_integral_of_support_subset $ support_subset_iff'.2 fun x hx ↦ by simp [physicalDensity_zero_outside _ _ _ _ _ fun hp ↦ hx $ Ioc_subset_Ioc P.left_pos.le hX $ Ioo_subset_Ioc_self hp]]
  rfl
theorem normalized_edits_eta_bound S
    (hS : IsCompact S) A (hA : Sm A) q :
    ∃ K, 0 < K ∧ ∀ c, Sm c → ∀ eps, 0 ≤ eps →
      FiniteJetBound q c S eps → ∀ eta ∈ S, ∀ j ≤ q, ∀ X,
        |iteratedDeriv j (fun e ↦ editF P A c (X, e)) eta| ≤ K * eps ∧
        |iteratedDeriv j (fun e ↦ editU P A c (X, e)) eta| ≤ K * eps := by
  choose J hJ hj using physical_mixed_edits_bound P S hS A hA q
  use J / sqrt (2 * left P) + J, by positivity
  intro c hc eps heps hcb eta heta j hjq X
  have h := hj c hc eps heps hcb eta heta 0 bot_le j hjq X
  simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv, -editU, -editE] at h
  have := left_pos P
  constructor
  by_cases hX : X ∈ Ioo P.left P.right
  simp only [editF, div_eq_inv_mul, iteratedDeriv_const_mul_field, abs_mul]
  grw [h.2, abs_of_nonneg $ by positivity, inv_anti₀ (by positivity) $ sqrt_le_sqrt (by grind : 2 * left P ≤ 2 * X)]
  nlinarith
  simp [hX]
  positivity
  grw [h.1]
  bound
end
variable {f E U : Field} (ha : Sm a) (hm : Sm m) (hp2 : Sm p2) (hf : Sm f) (hE : Sm E) (hU : Sm U)
include ha hm hp2 hf hE hU
attribute [local simp] rawF rawU realizedE realizedU modulatedE modulatedU asRadialPrimitive axisHistory densityAt applyRepairF applyRepairU
theorem densityDifference_contDiffAt N i {Y} X (hX : X ∈ Icc W.left Y) eta :
    SmAt (densityDifference r f E U N · i) (X, eta) := by
  choose hA hB using r.primitives_smooth E ha hm hp2 hE
  unfold SmAt Field densityDifference density at *
  fin_cases i
  all_goals
    simp
    fun_prop (disch := grind [left_pos W])
theorem density_close S (hS : IsCompact S) q :
    ∃ C, 0 < C ∧ ∀ j ≤ q, ∀ i N, 1 ≤ N → ∀ X ∈ Icc W.left W.right, ∀ eta ∈ S,
        |iteratedDeriv j (fun e ↦ densityDifference r f E U N (X, e) i) eta| ≤ C / N := by
  choose hA hB using r.primitives_smooth E ha hm hp2 hE
  choose h1 h2 using r.primitives_periodic E ha hm hp2
  let G := fun (w : PhasePoint) e ↦ let q := (w.2.1, e)
    densityAt q.1 (f q * exp (r.angularPrimitive (q, w.2.2) * w.1)) $ U q + r.axialPrimitive E (q, w.2.2) * w.1
  have hF i : Sm (uncurry G · i) := by
    unfold Sm Field uncurry at *
    fin_cases i
    all_goals
      simp [G]
      fun_prop
  choose L hL using fun j i ↦ (contDiff_iff_contDiffAt.2 fun z ↦ contDiffAt_partial_iteratedFDeriv (G · · i) j _ _ (hF i).contDiffAt).of_le (by simp) |>.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact $ (isCompact_Icc.prod $ isCompact_Icc.prod isCompact_Icc).prod hS
  refine ((eventually_gt_atTop 0).and $ (eventually_all_finite $ finite_Iic q).2 fun j _ ↦ eventually_all.2 fun i ↦ (eventually_ge_atTop ↑(L j i)).mono fun D hD N hN X hX η hb ↦ le_trans ?_ $ div_le_div_of_nonneg_right hD $ le_trans zero_le_one hN).exists
  choose φ hI h using (show Periodic (fun θ ↦ G (N⁻¹, X, θ)) 1 by
      intro θ
      simp [G, h1 _ θ, h2 _ θ]).exists_mem_Ico₀ one_pos $ N * log X
  have hs ε : ContDiffAt ℝ j (G (ε, X, φ) · i) η := contDiffAt_infty.1 ((hF i).comp $ contDiff_const.prodMk contDiff_id).contDiffAt j
  rw [show (fun e ↦ densityDifference r f E U N (X, e) i) = fun e ↦ G (N⁻¹, X, N * log X) e i - G (0, X, φ) e i by
      ext
      unfold densityDifference density
      simp [G, phasePoint, div_eq_mul_inv], h, ← norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, fun_iteratedFDeriv_sub_apply (hs _) $ hs _, ← dist_eq_norm]
  simpa [abs_of_pos (lt_of_lt_of_le zero_lt_one hN), div_eq_mul_inv] using (hL j i).dist_le_mul ((N⁻¹, X, φ), η) ⟨⟨⟨by positivity, inv_le_one_of_one_le₀ hN⟩, hX, Ico_subset_Icc_self hI⟩, hb⟩ ((0, X, φ), η) $ by grind
theorem localized_density_integrable
    N X eta i :
    IntervalIntegrable (fun s ↦ density (localizedF W r f N) (localizedU W r E U N) (s, eta) i) volume 0 X := by
  apply ((((density_contDiff hf hU i).continuous.comp $ .prodMk_left eta).intervalIntegrable 0 X).add (((continuousOn_of_forall_continuousAt (s := Icc _ W.right) fun s hs ↦ (densityDifference_contDiffAt W r ha hm hp2 hf hE hU N i s hs eta).continuousAt.comp₂ continuousAt_id continuousAt_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc).intervalIntegrable).congr_ae
  filter_upwards with s
  simp [← localized_density_difference]
theorem axisHistory_localized_sub N X eta (hX : 0 ≤ X) :
    axisHistory (localizedF W r f N) (localizedU W r E U N) (X, eta) -
      axisHistory f U (X, eta) = historyDifference W r f E U N X eta := by
  ext i
  simp
  rw [← integral_sub (localized_density_integrable W r ha hm hp2 hf hE hU ..) ?_]
  simp_rw [localized_density_difference]
  rw [integral_of_le hX, setIntegral_indicator measurableSet_Ioc, show Ioc 0 X ∩ Ioc W.left W.right = Ioc W.left (clamp W X) by
        ext
        grind [clamp, projIcc, left_pos W],
    ← integral_of_le (clamp W X).2.1]
  rfl
  exact ((density_contDiff hf hU i).continuous.comp $ by fun_prop).intervalIntegrable 0 X
theorem actual_repair_family P b (hb : GoodExponent b) (hWP : right W < P.left) S (hS : IsCompact S) A (hA : Sm A) (hApos : ∀ eta, 0 < A eta) q :
    (∃ delta C1 C2 : ℝ, 0 < delta ∧ 0 < C1 ∧ 0 < C2 ∧ ∀ N, 1 ≤ N →
      ∀ c, Sm c → ∀ eps, 0 ≤ eps → eps ≤ delta →
        FiniteJetBound q c S eps → ∀ X ∈ Icc 0 P.right,
        FiniteJetBound q (fun eta ↦
          axisHistory (applyRepairF P A c $ localizedF W r f N)
            (applyRepairU P A c $ localizedU W r E U N) (X, eta) - axisHistory f U (X, eta))
          S $ C1 / N + C2 * eps) ∧
    ∃ N0 C, 1 ≤ N0 ∧ 0 < C ∧ ∀ N, N0 ≤ N →
      ∃ c, Sm c ∧ (∀ eta ∈ S, physicalMoments P b (A eta) 0 (c eta) =
            -historyDifference W r f E U N W.right eta) ∧ FiniteJetBound q c S (C / N) := by
  have hd := densityDifference_contDiffAt W r ha hm hp2 hf hE hU
  have hHS N X : Sm $ historyDifference W r f E U N X := contDiff_pi' fun i ↦ (smooth_parameter_interval (clamp W X).2.1 $ hd N i).1
  choose D hD hdb using show ∃ C > 0, ∀ N ≥ 1, ∀ X,
      FiniteJetBound q (historyDifference W r f E U N X) S $ C / N by
    choose C hC hbound using density_close W r ha hm hp2 hf hE hU S hS q
    exists _, mul_pos hC $ sub_pos_of_lt W.ordered
    intro N hN X eta heta j hj
    choose h1 h2 using (clamp W X).2
    exact debt_jet_le (hHS N X) fun i ↦ le_trans (integral_jet_bound_on h1 (hd N i) j eta _ fun s hs ↦ hbound j hj i N hN s (by grind) eta heta) $ by grw [h2, div_mul_eq_mul_div]
  constructor
  choose Bj hBj using fun j ↦ (isCompact_Icc.prod hS).exists_bound_of_continuousOn fun p _ ↦ ((contDiffAt_partial_iteratedFDeriv (curry f) j _ _ hf.contDiffAt).prodMk $ contDiffAt_partial_iteratedFDeriv (curry U) j _ _ hU.contDiffAt).continuousAt.continuousWithinAt
  choose B0 hB0 hM using finite_prefix_ub Bj 0 q
  choose J hJ hj using normalized_edits_eta_bound P S hS A hA q
  let K0 := (1 + 2 * P.right) * (1 + 2 ^ q * (2 * B0 + J)) * J
  have := lt_trans P.left_pos P.ordered
  use 1, D, K0 * P.right, one_pos, hD, by positivity
  rintro N hN c hc eps heps hepsJ hcb X ⟨hX1, hX2⟩
  let R := fun F G p ↦ density (applyRepairF P A c F) (applyRepairU P A c G) p - density F G p
  have hRs i : Sm (R f U · i) := (density_contDiff (hf.add $ editF_contDiff P hA hc) (hU.add $ editU_contDiff P hA hc) i).sub $ density_contDiff hf hU i
  have hRH := contDiff_pi' fun i ↦ (smooth_parameter_interval hX1 fun _ _ _ ↦ (hRs i).contDiffAt).1
  convert (?_ : FiniteJetBound q (fun eta ↦ historyDifference W r f E U N X eta + fun i ↦ ∫ s in 0..X, R f U (s, eta) i) S _) using 1
  ext eta i
  rw [← axisHistory_localized_sub W r ha hm hp2 hf hE hU N X eta hX1]
  simp [fun p ↦ eq_add_of_sub_eq' $ congrFun (
      show R (localizedF W r f N) (localizedU W r E U N) p = R f U p by
      simp [R, density]
      unfold editU editF editE localizedF localizedU
      by_cases hp : p.1 ∈ Ioo P.left P.right
      simp [splice_eq_after W $ lt_trans hWP hp.1]
      simp [u_zero_outside, e_zero_outside, hp]) i]
  rw [integral_add (localized_density_integrable W r ha hm hp2 hf hE hU ..) ?_]
  ring
  exact ((hRs i).continuous.comp $ by fun_prop).intervalIntegrable 0 X
  intro eta heta j hjq
  refine le_trans (add_jet_le (hHS N X).contDiffAt hRH.contDiffAt) $ add_le_add (hdb N hN X eta heta j hjq) $ debt_jet_le hRH fun i ↦ ?_
  refine le_trans (integral_jet_bound_on hX1 (fun _ _ _ ↦ (hRs i).contDiffAt) j eta (K0 * eps) fun s hs ↦ ?_) $ by
    grw [hX2]
    linarith
  have sl {F : Field} (hF : Sm F) : SmAt (fun e ↦ F (s, e)) eta := hF.contDiffAt.comp eta $ by fun_prop
  have := mul_le_of_le_one_right hJ.le hepsJ
  have hF := sl $ editF_contDiff P hA hc
  have hG := sl $ editU_contDiff P hA hc
  choose hfb hUb using fun k hk ↦ max_le_iff.1 $ le_trans (hBj k (s, eta) ⟨Icc_subset_Icc_right hX2 $ Ioc_subset_Icc_self hs, heta⟩) $ hM k hk
  choose hdfb hdUb using fun k hk ↦ hj c hc eps heps hcb eta heta k hk s
  simp [← norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hdfb hdUb ⊢
  have hmul {g} (hg : SmAt g eta) c n :
      ‖jDeriv n (c * g ·) eta‖ = norm c * ‖jDeriv n g eta‖ := norm_const_smul_jet hg c n
  let Q := fun x y z : ℝ ↦ (2 * x + y) * z
  have key {g dg h : ℝ → ℝ} (hg : SmAt g eta) hdg hh (hgb : ∀ k ≤ q, ‖jDeriv k g eta‖ ≤ B0) (hd : ∀ k ≤ q, ‖jDeriv k dg eta‖ ≤ J * eps) hhb : let F := fun e ↦ Q (g e) (dg e) (h e)
      SmAt F eta ∧ ‖jDeriv j F eta‖ ≤ 2 ^ q * (2 * B0 + J) * (J * eps) :=
    have H := (contDiffAt_const.mul hg).add hdg
    ⟨H.mul hh, smul_jet_bound_at H hh hjq (fun k hk ↦ le_trans (add_jet_le (contDiffAt_const.mul hg) hdg) $ by
      simp [hmul hg]
      grind) hhb⟩
  choose hP hP' using key (sl hf) hF hF hfb hdfb hdfb
  choose k1 k1' using key (sl hU) hG hF hUb hdUb hdfb
  choose k2 k2' using key (sl hf) hF hG hfb hdfb hdUb
  choose k3 k3' using key (sl hU) hG hG hUb hdUb hdUb
  simp only [R, density, applyRepairF, applyRepairU, show ∀ a b c d : ℝ, densityAt s (a + c) (b + d) - densityAt s a b = ![d, 2 * s * c, s * (Q b d c + Q a c d), Q b d d + -s * Q a c c, Q a c c] by
      intros
      ext j
      fin_cases j
      all_goals
        dsimp
        ring]
  have hE := mul_nonneg hJ.le heps
  have hK := le_trans (norm_nonneg _) hP'
  have := abs_of_pos hs.1 ▸ le_trans hs.2 hX2
  clear hWP hD hB0 hJ hN heps hepsJ
  fin_cases i
  simp
  nlinarith [hdUb j hjq]
  simp [hmul hF]
  grw [hdfb j hjq]
  nlinarith
  simp [hmul $ k1.add k2]
  grw [add_jet_le k1 k2, k1', k2']
  nlinarith
  refine le_trans (add_jet_le k3 $ contDiffAt_const.mul hP) ?_
  rw [hmul hP]
  grw [k3', hP']
  simp
  nlinarith
  simp
  nlinarith
  choose g ρ C0 hr hC0 hg hbranch using exists_normalized_repair P b hb
  choose gext hgext hext using spec_smooth_extension (isCompact_closedBall _ _) isOpen_ball (closedBall_subset_ball $ half_lt_self hr) hg
  choose D' hD' hgb using smooth_solver_jet_bound hr hgext.contDiffOn q
  have e0 eta := ne_of_gt $ hApos eta
  choose B0 hB0 hnormal using compact_normalizedDebt_jets S hS hA contDiff_const e0 q
  use 1 ⊔ B0 * D / (1 ⊓ ρ / 2), q.factorial * (C0 + D') * (B0 * D), le_sup_left, by positivity
  intro N hN
  choose hN1 hN2 using max_le_iff.1 hN
  have hsmall := (div_le_comm₀ (lt_of_lt_of_le zero_lt_one hN1) $ by positivity).2 hN2
  have hv := contDiffOn_univ.mp $ normalizedDebt_contDiffOn hA.contDiffOn (contDiffOn_const (c := 0)) (hHS N W.right).neg.contDiffOn fun p _ ↦ e0 p
  have hvb := mul_div_assoc B0 D N ▸ hnormal _ (hHS N W.right).neg (D / N) (by positivity) fun eta heta j hj ↦ by simpa [← Pi.neg_def, iteratedFDeriv_neg_apply] using hdb N hN1 W.right eta heta j hj
  have hz eta (heta : eta ∈ S) := mem_closedBall_zero_iff.2 $ le_trans (hvb.norm_le heta) $ le_trans hsmall inf_le_right
  choose bz1 bz2 _ using fun eta heta ↦ hbranch _ $ closedBall_subset_ball (half_lt_self hr) $ hz eta heta
  exists _, hgext.comp hv
  constructor
  intro eta heta
  rw [comp_apply, hext $ hz eta heta]
  funext i
  delta physicalMoments
  rw [(physicalDensity_eq ..).2, bz1 eta heta, physical_normalized_debt _ 0 $ e0 eta]
  intro eta heta j hj
  rw [mul_div_assoc]
  set δ := B0 * D / N
  have hd : 0 < δ := by positivity
  have hchain := comp_prefix_bound_at (hv.const_smul δ⁻¹).contDiffAt (hgext.comp $ contDiff_const_smul δ).contDiffAt (x := eta) (A := (C0 + D') * δ) (by positivity) le_rfl (fun k hk ↦ ?_) (fun k _ hk ↦ ?_) hj
  simpa [comp_def, smul_inv_smul₀ hd.ne', mul_assoc] using hchain
  rw [jDeriv, comp_def, iteratedFDeriv_comp_const_smul _ $ hgext.of_le $ nat_le_infty k, norm_smul, smul_inv_smul₀ hd.ne', norm_pow, norm_of_nonneg hd.le]
  rcases k with _ | k
  simp [hext $ hz eta heta]
  nlinarith [bz2 eta heta, hvb.norm_le heta]
  grw [pow_le_of_le_one hd.le (le_trans hsmall inf_le_left) k.succ_ne_zero, hgb _ hk _ $ hz eta heta]
  nlinarith
  simpa [norm_const_smul_jet hv.contDiffAt, abs_of_pos hd, inv_mul_le_one₀ hd] using hvb eta heta k hk
end ModulatedHistories
-- === NavierStokes.ModulatedStockBounds ===
namespace ModulatedCone
open TrueConeLoop NaturalAxisData ModulatedHistories
open OutgoingHistories (dY_eq_deriv dY_hasDerivAt dY_smooth)
theorem stockMap_smooth h : SmOn (fun q : Point × StockJet ↦ (stockOneMap h q.1 q.2, stockTwoMap h q.1 q.2)) {q | 0 < q.1.1 ∧ L h q.1.2 ≠ 0 ∧ 0 < q.2 0} := by
  rintro q ⟨h1, h2, h3⟩
  unfold stockOneMap stockTwoMap stockOne stockTwo massFlux angularRemainder L d at *
  fun_prop (disch := positivity)
theorem uniform_near_compact [PseudoMetricSpace α] [ProperSpace α] [PseudoMetricSpace β] {Z U} {F : α → β} (hZ : IsCompact Z) (hU : IsOpen U) (hZU : Z ⊆ U) (hF : ContinuousOn F U) (he : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ Z, ∀ w, dist w z ≤ δ → w ∈ U ∧ dist (F w) (F z) ≤ ε := by
  choose r hr hrU using hZ.exists_cthickening_subset_open hU hZU
  choose δ hd hu using uniformContinuousOn_iff_le.mp (hZ.cthickening.uniformContinuousOn_of_continuous $ hF.mono hrU) ε he
  use min r δ, by positivity
  intro z hz w hw
  have := mem_cthickening_of_dist_le w z r Z hz $ by grind
  use hrU this
  exact hu w this z (self_subset_cthickening Z hz) $ by grind
-- === NavierStokes.ModulatedCone ===
variable {D : RadialDomain}
section
variable (E U : RadialParameter → ℝ) (p : RadialParameter)
def angularShear :=
  1 - 2 * p.1 * deriv (fun X ↦ E (X, p.2)) p.1 / E p
def signedAxialShear :=
  -(2 * p.1 * deriv (fun X ↦ U (X, p.2)) p.1 / E p)
end
theorem compact_periodic_bound [TopologicalSpace X] (hK : IsCompact K) (F : X × ℝ → ℝ) (hF : ContinuousOn F $ K ×ˢ Icc 0 1) (hperiod : ∀ x ∈ K, Periodic (F ⟨x, ·⟩) 1) :
    ∃ M, ∀ x ∈ K, ∀ θ, |F (x, θ)| ≤ M := by
  choose M hM using (hK.prod isCompact_Icc).exists_bound_of_continuousOn hF
  use M
  intro x hx θ
  choose φ hphi heq using (hperiod x hx).exists_mem_Ico₀ one_pos θ
  exact heq ▸ hM _ ⟨hx, Ico_subset_Icc_self hphi⟩
variable (Q : RadialParameter × ℝ → ℝ)
def slowRadial
    (z : RadialParameter × ℝ) :=
  partialX (asRadialPrimitive Q) (z.1.1, z.1.2, z.2)
theorem slowRadial_smooth (hQ : Sm Q) :
    Sm $ slowRadial Q := by
  unfold Sm slowRadial partialX asRadialPrimitive at *
  fun_prop
theorem slowRadial_periodic
    (hperiod : ∀ p, Periodic (Q ⟨p, ·⟩) 1) p :
    Periodic (slowRadial Q ⟨p, ·⟩) 1 := fun θ ↦ by
  unfold slowRadial partialX
  simp
  rw [show (p.1, p.2, θ + 1) = (p.1, p.2, θ) + (0, 0, 1) by simp, ← fderiv_comp_add_right]
  congr 2
  funext x
  simpa [asRadialPrimitive] using hperiod _ x.2.2
variable {a m p1 p2} {K B : Set RadialParameter} (r : TrueConeRealization a m p1 p2 K B)
def angularErrorFactor z :=
  slowRadial r.angularPrimitive z * -2 * z.1.1
def axialErrorFactor
    E (z : (ℝ × RadialParameter) × ℝ) :=
  let q := (z.1.2, z.2); -r.signedAxialLoop q * r.angularPrimitive q *
      meanExp (-z.1.1 * r.angularPrimitive q) -
    (2 * z.1.2.1 * slowRadial (r.axialPrimitive E) q / E z.1.2) *
      exp (-z.1.1 * r.angularPrimitive q)
theorem shear_errors {U} (ha : Sm a) (hm : Sm m) (hp2 : Sm p2) (hE : Sm E) (hU : Sm U) (hN : 0 < N) (hx : p.1 ≠ 0) (hEp : E p ≠ 0) (hpK : p ∈ K)
    (h : a p = angularShear E p ∧ a p * m p = signedAxialShear E U p) :
    let t := N * log p.1
    angularShear (rawF r E N) p - r.angularLoop (p, t) = angularErrorFactor r (p, t) / N ∧
      signedAxialShear (rawF r E N) (rawU r E U N) p - r.signedAxialLoop (p, t) = axialErrorFactor r E ((1 / N, p), t) / N := by
  rcases p with ⟨x, η⟩
  choose hpA hpB using r.primitives_smooth E ha hm hp2 hE
  choose hL1 hL2 using r.loop_smooth ha hm hp2
  have hdf F (hF : Sm F) := dY_eq_deriv hF _ ▸ dY_hasDerivAt hF (x, η)
  have key A (hA : Sm A) t (ht : HasDerivAt (fun s ↦ A (x, η, s)) t $ N * log x) : HasDerivAt (A $ phasePoint N · η) (partialX A (phasePoint N x η) + N / x * t) x := by
    have hd := (hA.diff $ phasePoint N x η).hasFDerivAt
    apply (hd.comp_hasDerivAt x $ (hasDerivAt_id _).prodMk $ (hasDerivAt_const _ η).prodMk $ (hasDerivAt_log hx).const_mul N).congr_deriv
    rw [← (hd.comp_hasDerivAt (N * log x) $ (hasDerivAt_const _ x).prodMk $ (hasDerivAt_const _ η).prodMk $ hasDerivAt_id _).unique ht, partialX, ← smul_eq_mul $ N / x, ← map_smul, ← map_add]
    simp [div_eq_mul_inv]
  unfold angularShear signedAxialShear rawF rawU realizedE realizedU modulatedE modulatedU at *
  rw [((hdf E hE).fun_mul $ ((key _ (asRadialPrimitive_contDiff _ hpA) _ $ extendedPrimitive_hasDerivAt hL1 hpK).div_const N).exp).deriv, ((hdf U hU).fun_add $ (key _ (asRadialPrimitive_contDiff _ hpB) _ $ extendedPrimitive_hasDerivAt hL2 hpK).div_const N).deriv]
  unfold axialErrorFactor angularErrorFactor slowRadial phasePoint asRadialPrimitive
  have hm := exp_neg _ ▸ exp_sub_one (-(1 / N * r.angularPrimitive ((x, η), N * log x)))
  field_simp at *
  grind [exp_neg]
theorem compact_periodic_stockShear_stable {A C : RadialParameter × ℝ → ℝ} (hK : IsCompact K) (hp1 : Continuous p1) (hp2 : Continuous p2) (hAC : ContinuousOn (fun z ↦ (A z, C z)) $ K ×ˢ Icc 0 1) (hp : ∀ x ∈ K, Periodic (fun θ ↦ (A (x, θ), C (x, θ))) 1) (hcone : ∀ x ∈ K, ∀ θ, InTrueCone (p1 x) (p2 x) (A (x, θ)) $ C (x, θ)) :
    ∃ ρ, 0 < ρ ∧ ∀ x ∈ K, ∀ θ q1 q2 A' C',
      |q1 - p1 x| ≤ ρ → |q2 - p2 x| ≤ ρ →
      |A' - A (x, θ)| ≤ ρ → |C' - C (x, θ)| ≤ ρ →
      InTrueCone q1 q2 A' C' := by
  choose ρ hrho hU using ((hK.prod isCompact_Icc).image_of_continuousOn $ (hp1.fst'.prodMk hp2.fst').continuousOn.prodMk hAC).exists_cthickening_subset_open (ContinuousOn.isOpen_inter_preimage (f := fun z ↦ let t := z.2.2 / z.2.1; (z.1.1 + z.1.2 * t, z.1.2 - z.1.1 * t, z.2.1 * (1 + t ^ 2))) (by fun_prop (disch := exact fun _ h ↦ ne_of_gt h)) (isOpen_lt continuous_const continuous_snd.fst) $ (isOpen_lt continuous_const continuous_snd.snd).inter $ (isOpen_lt continuous_const continuous_fst).inter $ isOpen_lt continuous_snd.snd continuous_coneBound) $ by
      rintro z ⟨w, hw, rfl⟩
      exact hcone _ hw.1 _
  use ρ, hrho
  intro x hx θ q1 q2 A' C' hq1 hq2 hA' hC'
  choose φ hphi heq using (hp x hx).exists_mem_Ico₀ one_pos θ
  exact hU $ mem_cthickening_of_dist_le ((q1, q2), A', C') _ _ _ ⟨(x, φ), ⟨hx, Ico_subset_Icc_self hphi⟩, rfl⟩ $ by simp [Prod.dist_eq, dist_eq, ← heq, hq1, hq2, hA', hC']
variable (E : RadialParameter → ℝ)
def radialDerivative (p : RadialParameter) :=
  deriv (fun X ↦ E (X, p.2)) p.1
theorem radialDerivative_smooth (hE : Sm E) :
    Sm $ radialDerivative E :=
  (funext (dY_eq_deriv hE) : _ = radialDerivative E) ▸ dY_smooth hE
theorem shears_eq_of_radial_eventuallyEq
    {E U F V p}
    (hE : GermEq p.1 (fun X ↦ E (X, p.2)) fun X ↦ F (X, p.2))
    (hU : GermEq p.1 (fun X ↦ U (X, p.2)) fun X ↦ V (X, p.2)) :
    angularShear E p = angularShear F p ∧
      signedAxialShear E U p = signedAxialShear F V p := by
  unfold angularShear signedAxialShear
  simp [hE.deriv_eq, hU.deriv_eq, hE.eq_of_nhds]
variable (P : Profiles D)
def rowsEta p :=
  ![parameterPartial P.M p, parameterPartial P.I p, parameterPartial P.J p,
    parameterPartial P.S p, parameterPartial P.pressure p]
theorem rows_hasDerivAt (hp : p ∈ D.carrier) :
    HasDerivAt (fun η ↦ profileRows P (p.1, η)) (rowsEta P p) p.2 := by
  unfold profileRows rowsEta
  simp [hasDerivAt_pi, Fin.forall_fin_succ, parameterPartial_hasDerivAt _ hp, P.M_smooth, P.I_smooth, P.J_smooth, P.S_smooth, P.pressure_smooth]
theorem profileData_error_bound (Q : Profiles D') p (hf : |P.f p - Q.f p| ≤ ε) (hU : |P.U p - Q.U p| ≤ ε)
    (hr : ‖profileRows P p - profileRows Q p‖ ≤ ε) (hd : ‖rowsEta P p - rowsEta Q p‖ ≤ ε) :
    ‖stockJet P p - stockJet Q p‖ ≤ ε := by
  simp_all [pi_norm_le_iff_of_nonempty, Fin.forall_fin_succ, stockJet, profileRows, rowsEta]
theorem radialDerivative_add F G (hF : Sm F) (hG : Sm G)
    p : radialDerivative (fun q ↦ F q + G q) p = radialDerivative F p + radialDerivative G p := by
  have := hF.differentiable $ by simp
  have := hG.differentiable $ by simp
  apply deriv_fun_add
  all_goals fun_prop
theorem radialDerivative_congr {F G p} (h : F =ᶠ[𝓝 p] G) : radialDerivative F p = radialDerivative G p := (h.comp_tendsto $ continuousAt_id.prodMk continuousAt_const).deriv_eq
end ModulatedCone

-- === NavierStokes.RepairConeBounds ===
def NominalConeAssembly.chart (XR : ℝ) (p : Point) : Point := (XR * exp p.1, p.2)
theorem NominalConeAssembly.chart_positive (hXR : 0 < XR) p : 0 < (chart XR p).1 :=
  mul_pos hXR $ exp_pos _
open TerminalCone TerminalHistoryBridge NominalConeAssembly ActivationCone ActivationStocks.FromReference ModulatedCone ReferenceBounds ReferencePath TerminalEdgeFactor
theorem shear_dilation_cancel {r z f X df : ℝ} (hf : f ≠ 0) (hr : r ≠ 0 := by positivity) (hz : z ≠ 0 := by positivity) :
    -2 * X * df / f = 1 - 2 * (r * (z * (1 / 2)) * f + r * z * (df * X)) / (r * z * f) := by
  grind
namespace RepairConeBounds
open FiveProfileMoments NominalProfile OutgoingEntranceCone StressAlgebra intervalIntegral MatchingConeBounds
open NaturalAxisData hiding U
open OutgoingHistories hiding E U p1
open OutgoingProfile.Profile (E U)
open HeatSwitchCone hiding Qs
attribute [local simp] value rawPoint finitePrefixAt chart projection stockOne massFlux angularRemainder axialExponent coordinateFactor D d
abbrev Parameter := ℝ × FiveProfileMoments.Coeff
def window : Set R2 := Icc (-8) (-5) ×ˢ uIcc1
abbrev finitePrefix := finitePrefixAt (P := Parameter) $ -5
@[local fun_prop] theorem finitePrefix_contDiff (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (finitePrefix f) := finitePrefixAt_contDiff hf
section
variable (F : Profile) (z : Parameter × R2)
def freeU :=
  4 * z.2.2 + (1 - OutgoingSchedule.sigma (z.2.1 + 8)) * z.1.1 +
    idealAmplitude F z.2.2 *
      u resetPatch z.1.2 (exp z.2.1)
def freeE :=
  idealAmplitude F z.2.2 * (exp (z.2.1 / 10) +
    e resetPatch z.1.2 (exp z.2.1))
@[simp] theorem freeU_zero p : freeU F (0, p) = 4 * p.2 := by
  unfold freeU u correction
  simp
@[simp] theorem freeE_zero p :
    freeE F (0, p) = idealAmplitude F p.2 * exp (p.1 / 10) := by
  unfold freeE e correction
  simp
def freeRow (B H : _ → ℝ) := B z.2 + finitePrefix (fun q ↦ H q - H (0, q.2)) z
abbrev freeM := freeRow z (M F.data F.amp) fun q ↦ exp q.2.1 * freeU F q
abbrev freeI := freeRow z (I F.reset) fun q ↦ exp (3 * q.2.1 / 2) * freeE F q
abbrev freeJ := freeRow z (J F.reset F.amp) fun q ↦ exp (3 * q.2.1 / 2) * (freeE F q * freeU F q)
abbrev freeS := freeRow z (S F.reset F.amp) fun q ↦ exp q.2.1 * (freeU F q ^ 2 - freeE F q ^ 2 / 2)
abbrev freePi := freeRow z (Pi F.reset) (freeE F · ^ 2 / 2)
theorem prefix_difference (ha : 0 ≤ a) (hab : a ≤ b) (hf : IntegrableOn f $ Ioc 0 b) (hg : IntegrableOn g $ Ioc 0 b) :
    let I (h : Rfn) c := ∫ x in Ioc 0 c, h x
    I f b = I g b → I f a - I g a = -(∫ x in Ioc a b, f x - g x) := by
  intro _ _
  rw [integral_sub (hf.mono_set $ Ioc_subset_Ioc_left ha) $ hg.mono_set $ Ioc_subset_Ioc_left ha]
  linarith [prefix_integral_split ha hab hf, prefix_integral_split ha hab hg]
variable (z : (Parameter × Parameter) × R2)
def familyA :=
  1 - 2 * radialJet (freeE F) z / value (freeE F) z
abbrev familyB :=
  -2 * radialJet (freeU F) z / value (freeE F) z
abbrev familySpeed :=
  shearSize (familyA F z) $ familyB F z
def familyProjection :=
  let X := exp z.2.1
  let v f := value (f F) z
  let j f := parameterJet (f F) z
  projection (stockOne F X z.2.2 (v freeE * exp (z.2.1 / 2) / (2 * X)) (v freeM) (j freeM) (v freeI) (j freeI) (v freeJ) $ j freeJ) (stockTwo F X z.2.2 (v freeE / sqrt (2 * X)) (v freeU) (v freeM) (j freeM) (v freeS) (j freeS) (v freePi) $ j freePi) (familyA F z) $ familyB F z
variable {F} {A : AxisStage F} (c : Controls A) (eta)
abbrev endpointError := c.initialAxial eta - 4 * eta
abbrev dataParameter :=
  (endpointError c eta, resetCoefficients F c.debt eta)
abbrev controls :=
  (dataParameter c eta,
    (deriv (endpointError c) eta, deriv (resetCoefficients F c.debt) eta))
variable {c} (hsep : c.separation ≤ exp (-8)) (hy : y ∈ Icc (-8 : ℝ) (-5)) (heta : η ∈ parameterInterval)
include hsep hy heta
theorem actual_fields :
    let x := (exp y, η)
    let d := (dataParameter c η, y, η)
    c.normalizedU x = freeU F d ∧ c.normalizedE x = freeE F d := by
  unfold freeU freeE
  constructor
  all_goals
    change _ + _ = _
    simp [c.base_restore_segment (le_trans hsep $ exp_le_exp.mpr hy.1) (exp_le_exp.mpr hy.2) heta, ShapeTransition.restore, idealE, rpow_def_of_pos, exp_pos, Controls.debt]
    ring
theorem physical_stock_values (hs : SmallDebt F c.debt η) :
    let P := c.profiles hsep
    let q := chart c.radius (y, η)
    let v f := value (f F) (controls c η, y, η)
    let s := c.radius * sqrt c.radius * sqrt 2
    P.U q = v freeU ∧ P.E q = v freeE ∧
    P.M q = c.radius * v freeM ∧
    P.I q = s * v freeI ∧
    P.J q = s * v freeJ ∧
    P.S q = c.radius * v freeS ∧
    P.pressure q = 1 * v freePi := by
  intro P q
  have := c.radius_pos
  let V := ![freeM F, (sqrt 2 * freeI F ·), (sqrt 2 * freeJ F ·), freeS F, (freePi F · - F.axisDatum η)]
  have hX := chart_positive this (y, η)
  have h i : primitive (regularDensity P · i) q = dilationFactor c.radius i * V i (dataParameter c η, y, η) := by
    rw [primitive, integral_of_le hX.le, ← setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ congrFun (c.physical_density_eq hsep hx.1 _) i]
    refine (congrFun (moments_dilate this _ _ (c.radius * exp y) η) i).trans ?_
    rw [mul_div_cancel_left₀ _ this.ne']
    congr 1
    have hd : moments _ _ (exp y) η i -
      moments _ _ _ η i = _ := prefix_difference (by positivity) (exp_le_exp.mpr hy.2)
      (c.normalized_density_integrable hsep heta i)
      (outgoing_density_integrable F η matchFraction i)
      $ congrFun (c.moments_at_match hsep heta hs) i
    rw [show moments F.U F.E (exp y) η i = V i (0, y, η) by
        unfold moments density U E
        fin_cases i
        all_goals
          simp [V, freeRow, ← image_exp_Iic, integral_image_eq_integral_abs_deriv_smul measurableSet_Iic (fun t _ ↦ (hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn, M_eq_integral, I_eq_integral, J_eq_integral, S_eq_integral, F.amp_contDiff, Pi_eq_past_integral, F.axisDatum_eq, ← MeasureTheory.integral_const_mul]
          apply setIntegral_congr_fun measurableSet_Iic
          intro t _
          simp only [← exp_half, spec_exp32]
          field_simp
          try ring_nf
          first | rfl | apply mul_comm, ← image_exp_Ioc, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc (fun t _ ↦ (hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn, ← integral_of_le hy.2, ← integral_symm] at hd
    rw [← sub_left_inj, hd, eq_comm]
    unfold density U E
    fin_cases i
    all_goals
      simp [V, freeRow, ← intervalIntegral.integral_const_mul, mul_add]
      apply integral_congr
      rintro t ⟨⟩
      choose h1 h2 using actual_fields hsep (y := t) (by grind) heta
      simp [← h1, ← h2, exp_half, spec_exp32 t, show F.logE (t, η) = _ from E_ideal F.reset _ $ by grind, show F.logU (t, η) = _ from U_ideal F.data F.amp _ $ by grind, idealAmplitude]
      field_simp
  rw [c.profiles_E hsep hX]
  refine (show _ ∧ _ by simpa +zetaDelta [this.ne', Controls.profiles, Controls.U, Controls.E] using actual_fields hsep hy heta).imp_right (⟨·, ?_⟩)
  use h 0, (h 1).trans ?_, (h 2).trans ?_, h 3, (congrArg (F.axisDatum η + ·) $ h 4).trans ?_
  all_goals simp [V, dilationFactor]
  all_goals ring
end
theorem exists_repair_cone F (hh : F.h ≤ 1 / 100) :
    ∃ delta R0, 0 < delta ∧
      ∀ {A : AxisStage F} {c : Controls A} {rho floor} (hB : PreparedBounds c 1 rho delta floor),
        R0 ≤ c.radius → ∀ p ∈ window, IsRelaxed (c.profiles hB.matching.separation.le) F $ chart c.radius p := by
  have hM := M_smooth F.data F.amp_contDiff
  have hI := I_smooth F.reset
  have hJ := J_smooth F.reset F.amp_contDiff
  choose hfU hfE hfM hfI hfJ hfS hfP using show let S f := Sm $ f F
      S freeU ∧ S freeE ∧ S freeM ∧ S freeI ∧ S freeJ ∧ S freeS ∧ S freePi by
    have := idealAmplitude_smooth F
    have := S_smooth F.reset F.amp_contDiff
    have := Pi_smooth F.reset
    unfold freeM freeI freeJ freeS freePi freeRow freeU freeE u e correction Sm at *
    and_intros
    all_goals
      beta_reduce
      fun_prop
  choose delta hdelta hm using nhds_basis_closedBall.eventually_iff.1 $ (isCompact_Icc.prod isCompact_Icc : IsCompact window).eventually_forall_of_forall_eventually (P := fun v p ↦ familySpeed F (v, p) ∈ Ioo 0 2 ∧ exp (-8) / 2 < familyProjection F (v, p)) fun p ⟨⟨h1, h2⟩, h3⟩ ↦ by
    have hE := (idealAmplitude_pos F p.2).ne'
    have h3 := abs_le.mpr h3
    have hL := natural_L_bounds F.h_nonneg hh h3
    have : L F p.2 ≠ 0 := by grind
    unfold L at this
    have hA0 : familyA F (0, p) = 4 / 5 := by
      simp [familyA, (radialJet_hasDerivAt hfE 0 p).unique $ by simpa using ((hasDerivAt_id' p.1).div_const 10).exp.const_mul $ idealAmplitude F p.2]
      field_simp
      ring
    have hB0 : familyB F (0, p) = 0 := by
      simp [radialJet_zero hfU (contDiff_const.mul contDiff_snd) $ freeU_zero F, dY_eq_deriv $ contDiff_const.mul contDiff_snd]
    have := sqrt_ne_zero'.2 $ exp_pos p.1
    have hA : ContDiffAt ℝ ∞ (familyA F) (0, p) := by
      unfold familyA value radialJet rawPoint
      fun_prop (disch := simp [*])
    have hc : ContDiffAt ℝ ∞ (fun z ↦ (familySpeed F z, familyProjection F z)) (0, p) := by
      unfold familySpeed familyProjection stockOne stockTwo massFlux angularRemainder shearSize projection familyB value radialJet parameterJet rawPoint d L
      dsimp only
      fun_prop (disch := simp [*])
    refine hc.continuousAt.eventually $ prod_mem_nhds (Ioo_mem_nhds ?_ ?_) $ Ioi_mem_nhds ?_
    iterate 2 norm_num [shearSize, hA0, hB0]
    have hy : p.1 ≤ 0 := by linarith
    have hE : OutgoingHistories.E F.reset p = idealAmplitude F p.2 * _ := E_ideal F.reset _ hy
    have hQ := canonical_Qs_ideal F.reset F.amp_contDiff hy _ ▸ idealAngularLag_lower F.h_nonneg hh h3
    rw [show familyProjection F (0, p) = exp p.1 * Qs F.reset F.amp p / L F p.2 by
        unfold familyProjection Qs angularStock XW X OutgoingHistories.H
        simp [hB0, hE, freeRow,
          parameterJet_zero hfM hM $ by simp [freeRow], parameterJet_zero hfI hI $ by simp [freeRow], parameterJet_zero hfJ hJ $ by simp [freeRow]]
        field_simp
        ring, lt_div_iff₀ $ by linarith]
    nlinarith [ exp_le_exp.mpr h1, exp_pos $ -8]
  use delta, 6 / exp (-8), hdelta
  rintro A c _ _ hB hR ⟨y, η⟩ ⟨hy, h2⟩
  have := c.radius_pos
  set q := chart c.radius (y, η) with hq
  have hsep := hB.matching.separation.le
  set P := c.profiles hsep
  have hs := hB.matching.smallDebt hB.debt_radius h2
  have heta := physical_band_in_parameterInterval h2
  have hb := @hm (controls c η) (by
      simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using max_le (max_le (hB.endpoint η h2 0 zero_le_one) $ hB.coefficients.norm_le h2) $ max_le (hB.endpoint η h2 1 le_rfl) $ hB.coefficients η h2 1 le_rfl) _ ⟨hy, h2⟩
  have hX := chart_positive this (y, η)
  have hpc := c.admissible_nonnegative _ hX.le heta hs
  have hpos := right_ne_zero_of_mul (c.profiles_E hsep hX ▸ c.E_positive hsep hX heta hs).ne'
  set z := (controls c η, y, η)
  have hc := (hasDerivAt_exp y).const_mul c.radius
  have rkey {g d f} (hg : HasDerivAt g d y) (hf : Sm f) he :=
    (uniqueDiffOn_Icc (by norm_num) y hy).eq_deriv _ hg.hasDerivWithinAt $ (radialJet_hasDerivAt hf (controls c η) (y, η)).hasDerivWithinAt.congr he $ he _ hy
  have hud := (radialPartial_hasDerivAt P.U_smooth hpc).comp y hc
  have hfd := (((hasDerivAt_id _).div_const 2).exp.const_mul $ sqrt $ 2 * c.radius).mul $ (radialPartial_hasDerivAt P.f_smooth hpc).comp y hc
  have hv := ((continuousAt_const.prodMk continuousAt_id).eventually_mem $ c.admissibleDomain.isOpen.mem_nhds hpc).mono fun e he ↦ physical_stock_values hsep (η := e) hy he.1.2 he.2
  simp only [eventually_and] at hv
  choose hU hE hM hI hJ hS hPi using hv
  have hEy y hy := (congrArg (· * _) $ sqrt_radius_exp this y).symm.trans (physical_stock_values hsep hy heta hs).2.1
  beta_reduce at hEy
  rw [IsRelaxed, show shearA P q = familyA F z by
    rw [familyA, ← rkey hfd hfE hEy, ← hEy y hy]
    exact shear_dilation_cancel hpos, show shearB P q = familyB F z by
    rw [familyB, ← rkey hud hfU fun _ hy ↦ (physical_stock_values hsep hy heta hs).1, ← hE.self_of_nhds, hq]
    unfold shearB chart
    ring]
  refine ⟨pos_of_mul_pos_left hb.1.1 $ by positivity, ?pj, lt_trans hb.1.2 $ coneBound_gt_two ?pj⟩
  have key {H} hH {f} hf {s} he :
      parameterPartial H q = s * parameterJet f z := (parameterPartial_hasDerivAt hH hpc).unique
    $ ((hasDerivWithinAt_univ.mp $ parameterJet_hasDerivWithinAt hf (((c.initialAxial_smooth.contDiffAt_open parameterInterval_open heta).sub $ contDiffAt_const.mul contDiffAt_id).diffAt.hasDerivAt.prodMk
          (c.coefficients_smoothAt heta hs).diffAt.hasDerivAt).hasDerivWithinAt y).const_mul s).congr_of_eventuallyEq he
  have hH : P.H q = sqrt (2 * q.1) * P.E q := by
    unfold Profiles.H Profiles.E
    rw [← mul_assoc, mul_self_sqrt $ by positivity]
  rw [p1, p2, ns, P.angularLag_integrated _ hpc hX.ne' hpos, P.axialLag_integrated _ hpc hX,
    eq_div_of_mul_eq hX.ne' $ (mul_comm _ _).trans $ profile_massFlux _ _ hpc, hH, hU.self_of_nhds, hE.self_of_nhds, hM.self_of_nhds, hI.self_of_nhds, hJ.self_of_nhds, hS.self_of_nhds, hPi.self_of_nhds, key P.M_smooth hfM hM, key P.I_smooth hfI hI, key P.J_smooth hfJ hJ, key P.S_smooth hfS hS, key P.pressure_smooth hfP hPi]
  refine lt_of_lt_of_eq ?_ $ show c.radius * familyProjection F z = _ by
    unfold familyProjection stockTwo velocityExponent NaturalAxisData.A
    simp [q, sqrt_radius_exp this]
    field_simp
    ring
  nlinarith [(div_le_iff₀ $ exp_pos $ -8).mp hR]
end RepairConeBounds
-- === NavierStokes.ScheduledProfileChoice ===
local instance instLSWDr : CoeOut (NominalProfile.Witness F) ℝ := ⟨NominalProfile.Witness.radius⟩
theorem LeadingStressWeights.shearSize_eq a b : shearSize a b = a + b ^ 2 / a := by
  unfold shearSize
  grind
-- === NavierStokes.NominalConeAssembly ===
namespace NominalConeAssembly
open NominalProfile hiding Field
open Witness hiding U
open Controls hiding U radius
open RadialDomain HeatSwitchCone
open HeatedOutgoing hiding H
open NaturalAxisData (L d)
open OutgoingDilation (H patchClock_after_hold patchClock)
open OutgoingHistories hiding Field H Ns p1 Qs U
open StressActivation.FromReference hiding U
section
variable (P : Profiles D)
def IsTrue h p :=
  IsRelaxed P h p ∧
    2 < shearSize
      (shearA P p) (shearB P p)
section
variable {p} (hp : p ∈ carrier D) (hX : 0 < p.1) (hf : P.f p ≠ 0)
include hp hX hf
theorem shears_smoothAt :
    SmAt (shearA P) p ∧ SmAt (shearB P) p := by
  have := (radialPartial_smooth P.f_smooth).contDiffAt_open D.isOpen hp
  have := (radialPartial_smooth P.U_smooth).contDiffAt_open D.isOpen hp
  have := P.f_smooth.contDiffAt_open D.isOpen hp
  unfold shearA shearB Profiles.E SmAt at *
  set g : Point → ℝ := P.f
  constructor
  all_goals fun_prop (disch := grind)
variable {P}
theorem modulated_shears_eq :
    angularShear P.E p = shearA P p ∧
      signedAxialShear P.E P.U p = shearB P p := by
  have hd := ((hasDerivAt_sqrt $ by positivity).comp _
    $ hasDerivAt_const_mul 2).fun_mul $ radialPartial_hasDerivAt P.f_smooth hp
  unfold angularShear shearA signedAxialShear shearB Profiles.E
  dsimp at hd
  rw [hd.deriv, (radialPartial_hasDerivAt P.U_smooth hp).deriv]
  grind
end
theorem smooth_parameterWithin_eq_dEta (hg : Sm g)
    (heta : p.2 ∈ parameterDomain) :
    derivWithin (g ⟨p.1, ·⟩) parameterDomain p.2 =
      dEta g p :=
  (dEta_hasDerivAt hg p).hasDerivWithinAt.derivWithin
    $ uniqueDiffOn_Icc (by norm_num) _ heta
variable (h p)
theorem p1_eq_stock :
    p1 P h p = profileStockOne P h p := rfl
theorem p2_eq_stock :
    p2 P h p = profileStockTwo P h p := by
  unfold p2 ns profileStockTwo
  ring
def regularDomain :=
  {p ∈ carrier D | 0 < p.1 ∧ 0 < P.f p ∧
    0 < shearA P p ∧ L h p.2 ≠ 0}
theorem cone_coordinates_smoothAt (hq : p ∈ regularDomain P h) :
    SmAt (shearA P) p ∧
      SmAt (fun q ↦ shearB P q / shearA P q) p ∧
      SmAt (p1 P h) p ∧
      SmAt (p2 P h) p := by
  choose hp hX hf ha hL using hq
  cases shears_smoothAt P hp hX hf.ne'
  have := P.angularLag_smoothAt h hp hX.ne'  hf.ne'
  have := P.axialLag_smoothAt h hp hX.ne'
  have := P.f_smooth.contDiffAt_open D.isOpen hp
  unfold p1 p2 ns SmAt L Profiles.E at *
  set g : Point → ℝ := P.f
  and_intros
  all_goals fun_prop (disch := positivity)
end
theorem coordinates_of_prefix (P : Profiles D) (Q : Profiles D') h
    (hf : ∀ p, p.2 ∈ parameterInterval → p.1 ≤ R → P.f p = Q.f p ∧ P.U p = Q.U p)
    (hp : p ∈ carrier D) (hq : p ∈ carrier D')
    (hX : 0 < p.1) (hR : p.1 ≤ R) (heta : p.2 ∈ parameterInterval) (hfne : 0 < Q.f p) (h0 : P.pressure0 = Q.pressure0 := by rfl) :
    shearA P p = shearA Q p ∧
      shearB P p = shearB Q p ∧
      p1 P h p = p1 Q h p ∧
      p2 P h p = p2 Q h p := by
  have radialPartial_of_left {F G} (hF : SmOn F _) (hG : SmOn G _) he := (uniqueDiffOn_Iic R _ hR).eq_deriv _
      (radialPartial_hasDerivAt  hF hp).hasDerivWithinAt
      $ (radialPartial_hasDerivAt  hG hq).hasDerivWithinAt.congr_of_mem he hR
  choose hfv hU using hf p heta hR
  choose h1 h2 using fun x hx ↦ hf (x, _) heta hx
  cases profiles_stocks_congr P Q h parameterInterval_open heta hp hq hX hfv hfne hU
    fun r eta he ↦ by
        apply profileHistory_congr_across P Q hX
        simp_all [profileInitial]
        grind
        grind
  and_intros
  grind [shearA, radialPartial_of_left P.f_smooth Q.f_smooth h1]
  unfold shearB Profiles.E
  grind [radialPartial_of_left P.U_smooth Q.U_smooth h2]
  assumption
  grind [p2_eq_stock]
section
variable (W : Witness F) {p : Point}
def activeLeft := 4 / W.scale
def activeRight :=
  W * exp (tailEnd F)
theorem activeLeft_pos : 0 < activeLeft W :=
  div_pos four_pos W.scale_pos
theorem activeLeft_lt_Xi :
    activeLeft W < Xi :=
  lt_of_lt_of_le (lt_mul_of_one_lt_right (activeLeft_pos W) $ one_lt_exp_iff.mpr W.referenceWidth_pos) W.controls.activation_collar_le_Xi
theorem chart_after_match (hp : 0 ≤ p.1) :
    heatJoin W.controls < (chart W p).1 := lt_of_lt_of_le W.controls.heatJoin_lt_radius
    $ le_mul_of_one_le_right W.radius_pos.le $ one_le_exp hp
theorem f_positive (hX : 0 < p.1) (heta : p.2 ∈ parameterDomain) :
    0 < W.profiles.f p := by
  have := E_eq_sqrt_f W hX ▸ E_positive W hX heta
  aesop
variable {W} (hp : heatJoin W.controls < (chart W p).1) (heta : p.2 ∈ parameterDomain)
include hp heta
theorem log_histories :
    let P := W.profiles
    let q := chart W p
    let s := W * sqrt (2 * W)
    P.M q = W * M F F.amp p ∧
    P.I q = s * logI F W W.heatCoeff p ∧
    P.J q = s * J F.reset F.amp p ∧
    P.S q = W * logS F W W.heatCoeff p ∧ P.pressure q = 1 * logPi F W W.heatCoeff p := by
  intro P
  have h0 := le_of_lt W.controls.heatJoin_pos
  have hd := debt_small W _ heta
  have hA i : primitive (regularDensity P · i) (chart W p) = moments (U F W) (E F W W.heatCoeff) (chart W p).1 p.2 i := by
    rw [← moments_propagate h0 hp.le (fun i ↦ by
      rw [← Ioc_union_Ioc_eq_Ioc h0 hp.le]
      refine (heated_density_integrable_at_match _ _ W.separated heta hd i).union $ ((heated_outgoing_density_integrable W.heat heta _ i).mono_set $ Ioc_subset_Ioc_left h0).congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
      simp [density, heated_fields_after W.controls W.heatCoeff (x, _) hx.1])
      (heated_outgoing_density_integrable _ heta _) (heated_moments_at_match _ _ W.separated heta hd)
      fun _ hx ↦ heated_fields_after _ _ _ hx, primitive, intervalIntegral.integral_of_le $ le_trans h0 hp.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp [← regularDensity_eq P hx.1, density, show P.E (x, p.2) = _ from (E_eq_sqrt_f W hx.1).symm, chart]
    rfl
  let e1 := W.radius_pos
  use (hA 0).trans $ (integral_log_radius e1 _).trans $ by
      rw [M_eq_integral _ F.amp_contDiff]
      unfold density U OutgoingDilation.U Profile.U
      simp [mul_div_cancel_left₀ _ e1.ne']
      left
      rfl, (hA 1).trans $ angularHistory_eq_logI F e1 _ _, (hA 2).trans $ by
      refine (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ Eq.trans ?_ $ J_integrand_eq F _ W.heatCoeff p.2 u e1 hu.1).trans ?_
      unfold density HeatedOutgoing.H
      simp
      ring
      unfold chart
      rw [integral_log_radius e1, J_eq_integral _ F.amp_contDiff]
      simp only [← integral_const_mul]
      congr 1
      ext t
      unfold H U OutgoingDilation.U Profile.U OutgoingDilation.E Profile.E Profile.logE Profile.logU OutgoingHistories.E OutgoingHistories.U
      simp [mul_div_cancel_left₀ _ e1.ne', sqrt_radius_exp e1, spec_exp32]
      ring, (hA 3).trans $ energyHistory_eq_logS F e1 _ _, (heat_agreement W hp heta).2.2.trans $ (logPi_eq_canonical F _ p heta).symm.trans (one_mul _).symm
theorem log_fields :
    let e0 := chart W p
    let l := logE F W W.heatCoeff p
    W.profiles.U e0 = F.logU p ∧ W.profiles.E e0 = l ∧ W.profiles.H e0 = sqrt (2 * W) * exp (p.1 / 2) * l := by
  intro e0 l
  have hx := chart_positive W.radius_pos p
  have he : W.profiles.E e0 = l :=
    (E_eq_sqrt_f W hx).symm.trans (heat_agreement W hp heta).2.1
  use (physical_after_match W.controls hp).1.trans $ by unfold chart OutgoingDilation.U Profile.U
                                                        simp [mul_div_cancel_left₀ _ W.radius_pos.ne'], he
  grind [chart, Profiles.H, Profiles.E, sqrt_radius_exp W.radius_pos]
theorem log_shears :
    let P := W.profiles
    let R := W.radius
    let c := W.heatCoeff
    let q := chart R p
    shearA P q = radialA F R c p ∧ shearB P q = -radialB F R c p ∧
    p1 P F q = stressScale F R c p ∧ p2 P F q = R * exp p.1 * Ns F R c p / (L F p.2 * logE F R c p) := by
  intro P R c
  have hR0 := W.radius_pos
  have hx := chart_positive hR0 p
  have hmem := domain_contains W hx.le heta
  have hf0 := (f_positive W hx heta).ne'
  have key {f g : Field} {k} (hf : SmOn f _) (he : ∀ xi ∈ parameterDomain, f (R * exp p.1, xi) = k * g (p.1, xi)) :=
    ((parameterPartial_hasDerivAt hf hmem).hasDerivWithinAt.derivWithin $ uniqueDiffOn_Icc (by norm_num) _ heta).symm.trans $ (derivWithin_congr he $ he _ heta).trans $ derivWithin_const_mul_field _
  choose k1 k2 k3 k4 k5 using fun eta he ↦ log_histories (p := (_, eta)) hp he
  have hm := key P.M_smooth k1
  have hj := key P.J_smooth k3
  simp only [smooth_parameterWithin_eq_dEta, M_smooth, J_smooth, F.amp_contDiff, heta] at hm hj
  have := log_fields hp heta
  have : P.W F (chart R p) = OutgoingHistories.W F F.amp p := by
    grind [OutgoingHistories.W, XW, X, chart, massFlux, NaturalAxisData.D, d, StressAlgebra.axialExponent, StressAlgebra.coordinateFactor, profile_massFlux P F hmem]
  have hev := (continuousAt_const.eventually_lt (continuous_const.mul continuous_exp).continuousAt hp).mono fun y hy ↦ log_fields (p := (y, _)) hy heta
  have hchart := (hasDerivAt_exp p.1).const_mul R
  have hd := ((hasDerivAt_sqrt $ by positivity).comp _ $ hasDerivAt_const_mul 2).fun_mul $ radialPartial_hasDerivAt P.f_smooth hmem
  unfold p1 stressScale Qs angularPatchSource p2 ns Ns axialPatchSource radialA radialB shearB
  and_intros
  refine (modulated_shears_eq hmem hx hf0).1.symm.trans ?_
  unfold angularShear Profiles.E
  grind [Profiles.E, chart, hd.deriv, ((hd.comp p.1 hchart).congr_of_eventuallyEq $ hev.mono fun y h ↦ h.2.1.symm).deriv]
  grind [chart, dY_eq_deriv F.logU_contDiff, (((radialPartial_hasDerivAt  P.U_smooth hmem).comp p.1 hchart).congr_of_eventuallyEq $ hev.mono fun y h ↦ h.1.symm).deriv]
  congr 2
  grind [chart, key P.I_smooth k2, spec_exp32, P.angularLag_integrated _ hmem hx.ne' hf0]
  rw [P.axialLag_integrated _ hmem hx, key P.S_smooth k4]
  field_simp
  grind [chart, key P.pressure_smooth k5]
theorem heat_relaxed (hc : TrueAt F W W.heatCoeff p Z) :
    IsRelaxed W.profiles F (chart W p) := by
  unfold IsRelaxed
  simp only [log_shears hp heta]
  have := hc.1.ne'
  use hc.2.1
  convert hc.2.2.2.1 using 1
  swap
  convert hc.2.2.2.2 using 2
  all_goals grind [shearSize, projection, transverse, normalV, normalP, normalJ, sourceC, sourceJ, stressScale, ratio, L, CoordinateAlgebra.L]
end
theorem activation_shears N (hT : 0 < T) (hd : 0 < delta) hdlim kappa hP0 y (hetaq : eta ∈ parameterInterval) :
    let P := histories N hT hd hdlim kappa P0 hP0
    shearA P (radius N.endpoint y, eta) = actualP1 T kappa (refLog N delta) (y, eta) ∧
    shearB P (radius N.endpoint y, eta) = actualP2 T kappa N.endpoint (refLog N delta) (refAxial N delta) (y, eta) := by
  intro P
  have hp := log_radius_mem N y hetaq
  have hchart := (hasDerivAt_exp y).const_mul N.endpoint
  have hdu := (radialPartial_hasDerivAt P.U_smooth hp).comp y hchart
  have hdf := (radialPartial_hasDerivAt P.f_smooth hp).comp y hchart
  have hlog := hdf.log $ (f_pos _ _ _ _ hp (N.rpos _).le).ne'
  dsimp at hlog hdu
  unfold actualP1 shearA actualP2 shearB velocity Profiles.E
  simp only [← f_logPullback, ← U_logPullback, *]
  erw [hlog.deriv, hdu.deriv]
  unfold radius
  constructor
  ring
  ring_nf
  rfl
section
variable (hR : (0:ℝ) < R)
include hR
theorem heated_relaxed_before_patch (hp : p.1 < patchClock F)
    (heta : p.2 ∈ parameterDomain)
    (hc : OutgoingCone.RelaxedAt F.reset F.amp R p) : TrueAt F R coef p True := by
  have hE := logE_before_patch F hR coef p hp.le
  have H q (hq : q.1 ≤ patchClock F) : logI F R coef q = I F.reset q ∧ logS F R coef q = S F.reset F.amp q ∧ logPi F R coef q = Pi F.reset q := by
    simp only [logI, logS, logPi, realize, freeI, freeS, freePi, angularPatchHistory,
      energyPatchHistory, pressurePatchHistory, finitePrefixAt, freeE_at_radius F hR (c := coef)]
    and_intros
    all_goals
      rw [intervalIntegral.integral_zero_ae $ .of_forall fun t ht ↦ by simp [logE_before_patch F hR coef (t, _) $ le_trans ht.2 $ max_le le_rfl hq]]
      simp
  unfold TrueAt normalP normalJ normalV sourceC sourceJ stressScale ratio radialB
  simpa only [show Qs F R coef p = OutgoingHistories.Qs F.reset F.amp p ∧ Ns F R coef p = OutgoingHistories.Ns F.reset F.amp p ∧ radialA F R coef p = OutgoingEntranceCone.coneA F.reset p by
    simp only [Qs, Qs_integrated, Ns, Ns_integrated, fun eta ↦ H (_, eta) hp.le, smooth_parameterWithin_eq_dEta, I_smooth, S_smooth _ F.amp_contDiff, Pi_smooth, heta, hE, radialA, EventuallyEq.deriv_eq $ (gt_mem_nhds hp).mono fun y hy ↦ logE_before_patch F hR coef (y, _) hy.le, OutgoingEntranceCone.coneA_eq_E_derivative, dY_eq_deriv $ E_smooth _]
    rw [← angularWeight, angularWeight_eq]
    trivial, hE, true_and]
theorem chart_log (hp : 0 < p.1) :
    chart R (log $ p.1 / R, p.2) = p := by
  simp [chart, exp_log $ div_pos hp hR, mul_div_cancel₀ _ hR.ne']
theorem log_chart_lt (hX : 0 < Y) (hy : Y < R * exp y) : log (Y / R) < y := by
  rwa [log_lt_iff_lt_exp $ div_pos hX hR, div_lt_iff₀' hR]
theorem lt_log_chart (hy : R * exp y < Y) : y < log (Y / R) := by
  simpa using log_lt_log (exp_pos y) $ (lt_div_iff₀' hR).2 hy
end
structure Certificate (W : Witness F) : Prop where
  relaxed : ∀ p, activeLeft W < p.1 → p.1 < activeRight W →
    p.2 ∈ parameterDomain → IsRelaxed W.profiles F p
  initial : ∃ t, 0 < t ∧ t ≤ W.activationTime ∧
    ∀ y eta, 0 < y → y ≤ t → eta ∈ parameterDomain →
      IsTrue W.profiles F (chart (activeLeft W) (y, eta))
  outgoing : ∀ y eta, F.holdStart ≤ y → y < tailEnd F →
    eta ∈ parameterDomain → IsTrue W.profiles F (chart W (y, eta))
open OutgoingCone ExtendedHeatedOutgoing CorrectedPulseAmplitude OutgoingSchedule LeadingStressWeights UniformAngularReset RepairConeBounds ReferenceJetBounds PulseAmplitude HeatTailEdit MatchingConeBounds RampParameters ContinuationWitness PreparedBounds in
theorem exists_nominal_cone :
    ∃ F, ∃ W : Witness F, Certificate W := by
  choose Mc hMc hcone0 using exists_ordered_profile_cone
  let Pc := 2 ⊔ OutgoingEntranceCone.amplitudeThreshold Mc
  choose resetLam K hresetLam hK hreset using exists_scheduled_reset
  choose cap hcap hclean0 using hcone0 Mc le_rfl Pc le_sup_right K hK
  choose del0 hdel0 hrate using exists_rate_threshold $ combinedConstant Pc Mc K
  have hlam0 : 0 < min cap (min resetLam $ min del0 $ 1 / 120) := by positivity
  have hlam := half_pos hlam0
  choose hc1 hc2 hc3 hc4 using by simpa only [lt_min_iff] using half_lt_self hlam0
  let core := paperParameters Pc Mc _ (lt_max_of_lt_left two_pos) hMc hlam $ by linarith
  have := releaseBudget_nonneg core
  let H := 1 / 1000 ⊓ (heightThreshold Mc core.lam ⊓ 1 / (1 + releaseBudget core))
  rcases hreset ⟨core, H, (by unfold H heightThreshold OutgoingEntranceCone.heightThreshold
                              positivity), by linarith [core.lam_pos, (le_trans inf_le_right $ le_trans inf_le_left inf_le_right : H ≤ _)]⟩ hc2 with ⟨r⟩
  let F := Profile.mk _ K r
  choose cleanFloor hcleanFloor hclean using hclean0 F rfl rfl rfl rfl hc1 $ le_trans inf_le_right inf_le_left
  choose R0 B hbranches using exists_witness F
  choose R1 hcone using preserves_true_cone F (hclean _ $ lt_add_one _) (by linarith) B
  choose delta repairFloor hdelta hrepair using exists_repair_cone F $ le_trans inf_le_left $ by norm_num
  rcases preparedWitness_exists F le_sup_left inf_le_left
    1 le_rfl hdelta $ max R0 $ max R1 $ max (cleanFloor + 1) $ max repairFloor $ 32 / exp (switchStart F) with ⟨M⟩
  have hB := M.bounds
  choose hR0' hR1' hcf hM hterm using by simpa using radius_large hB
  let W := mk M.axis _ (fun eta heta ↦ F.totalS_eq eta ▸ (amplitude_spec F.reset hK hc4.le rfl (hrate _ hlam hc3) eta heta).2.2.1) B (hbranches _ hR0').some hB.matching.separation.le fun _ ↦ hB.matching.smallDebt hB.debt_radius
  use F, W
  let e1 := activeLeft_pos W
  let r := parameters M.continuation
  have hA := actTime_pos r
  have hr1 := refTime_pos r
  have hr2 := refTime_bound r
  let N := M.axis.referenceInput
  choose s hs hs1 hcert using initial_activation M.continuation
  let Q := histories N hA hr1 hr2 (kappa r) _ F.axisDatum_contDiff
  have hb {y eta} (hy : y ∈ Ioc 0 r.actTime) (heta : eta ∈ uIcc1) : let q := (radius N.endpoint y, eta)
                                                                  IsRelaxed W.profiles F q ∧ (y ≤ s * actTime r → IsTrue W.profiles F q) := by
    choose h2 h4 h5 using hcert y hy eta heta
    have hy := le_trans hy.2 r.actTime_le
    have hJ := physical_band_in_parameterInterval heta
    have hz := log_radius_mem N y hJ
    have hX := N.rpos y
    unfold IsTrue IsRelaxed
    simp only [coordinates_of_prefix W.profiles Q F (fun q hq hqr ↦ let h := seed_activation _ hq hqr
                                                                    (extended_seed_fields _ _ W.separated $ le_trans hqr W.controls.activation_collar_le_Xi).imp (·.trans h.1) (·.trans h.2)) (by exact domain_contains W hX.le heta) hz hX (mul_le_mul_of_nonneg_left (exp_le_exp_of_le hy) N.endpoint_pos.le) hJ $ f_pos _ _ _ _ hz hX.le, activation_shears N hA hr1 hr2 _ _ y hJ, p1_eq_stock, p2_eq_stock, stocks_logView_of_pullback N hr1 hr2 _ F.axisDatum_contDiff Q _ y hJ (exp_pos _) rfl (fun h ↦ ⟨ite_eq_left h, ite_eq_left h⟩) (f_logPullback N hA hr1 hr2 _) $ U_logPullback N hA hr1 hr2 _, shearSize_eq, Q]
    have hR := Relaxed.mk (actualP1_eq _ _ (refLog_smooth N hr1 hr2) y hJ ▸ mul_pos (damping_pos _ _ y ⟨kappa_pos r, r.kappa_lt_one.le⟩) (referenceP1_natural N hr1 hr2 hy hJ ▸ M.axis.natural.slope_positive _ (logtime_entrance N hX heta $ by simp [Input.fromLog, logTime_radius]
                                                                                                                                                                                                                                                 linarith) hX)) h2 $ lt_of_eq_of_lt (shearSize_eq _ _) h4
    use hR, (⟨hR, h5 ·⟩)
  have htT := mul_le_of_le_one_left hA.le hs1
  refine (fun hlate ↦ ⟨fun p hl hr heta ↦ ?_, ⟨_, mul_pos hs hA, htT, fun y eta hy0 hy heta ↦ (hb ⟨hy0, le_trans hy htT⟩ heta).2 hy⟩, hlate⟩) fun y eta hp hend heta ↦ ?_
  have hc := if hy : y ≤ cleanEnd F then hcone _ hR1' W.heat (y, eta) ⟨⟨hp, hy⟩, heta⟩ else
    terminal_forward_cone F W.outgoing_specification W.heat (le_trans inf_le_left $ by norm_num) (le_trans inf_le_right inf_le_right) ((div_le_iff₀ $ exp_pos _).mp hterm) (le_of_not_ge hy) hend heta
  have hp := chart_after_match W (p := (y, eta)) $ le_trans F.core.holdStart_pos.le hp
  use heat_relaxed hp heta hc
  simp [log_shears hp heta, shearSize, neg_div]
  exact hc.2.2.1
  have hx := lt_trans e1 hl
  have hp := domain_contains W hx.le heta
  have hJ := physical_band_in_parameterInterval heta
  by_cases hXi : p.1 ≤ Xi
  by_cases hy : log (p.1 / activeLeft W) ≤ W.activationTime
  exact chart_log e1 hx ▸ (hb ⟨lt_log_chart e1 $ by simpa using hl, hy⟩ heta).1
  simp only [IsRelaxed, coordinates_of_prefix W.profiles _ F (fun _ _ ↦ extended_seed_fields _ _ W.separated) hp hp.1.1 hx hXi hJ $ seedF_positive _ hJ hx.le]
  exact relaxed M.continuation p heta ⟨le_of_not_gt $ hy ∘ le_of_lt ∘ log_chart_lt e1 hx, hXi⟩
  have hR := W.radius_pos
  let e4 := log $ p.1 / W
  by_cases hrep : e4 ≤ -5
  simp only [IsRelaxed, ← coordinates_of_prefix (profiles _ W.separated) W.profiles F (fun _ _ (hq : _ ≤ heatJoin W.controls) ↦ ⟨by unfold Witness.profiles extendedProfiles Controls.profiles extendedf Controls.f
                                                                                                                                    simp +contextual [heatedE_before, hq], rfl⟩) hp.1 hp hx (le_of_not_gt $ hrep.not_gt ∘ lt_log_chart hR) hJ $ f_positive W hx heta]
  by_cases hshape : e4 ≤ -8
  have hA := admissible_nonnegative _ (Xi, _) Xi_pos.le hJ $ debt_small W _ heta
  exact shape_relaxed hB (le_of_not_ge hXi) (le_of_not_gt $ hshape.not_gt ∘ lt_log_chart hR) heta $ (coordinates_of_prefix (profiles _ W.separated) W.controls.seedProfiles F (fun q _ hq ↦ ⟨ite_eq_left hq, (physical_before_Xi _ W.separated hq).1⟩) hA hA.1 Xi_pos le_rfl hJ $ seedF_positive _ hJ Xi_pos.le).2.2.1 ▸ final_first M.continuation 110 ⟨hold_lt_final r, le_rfl⟩ _ heta
  exact chart_log hR hx ▸ hrepair hB hM _ ⟨⟨le_of_not_ge hshape, hrep⟩, heta⟩
  refine chart_log hR hx ▸ ?_
  by_cases hy : e4 ≤ F.holdStart
  exact heat_relaxed (mul_lt_mul_of_pos_left (exp_strictMono $ lt_of_not_ge hrep) hR) heta $ heated_relaxed_before_patch hR (lt_of_le_of_lt hy $ patchClock_after_hold F) heta $ (hclean _ $ lt_of_lt_of_le (lt_add_one _) hcf).1 _ ⟨⟨le_of_not_ge hrep, le_trans hy $ le_trans (coreEndpoint_ge_hold F) (terminalStart_after_endpoint F).le⟩, heta⟩
  exact (hlate e4 _ (le_of_not_ge hy) (log_chart_lt hR hx hr) heta).1
end NominalConeAssembly
-- === NavierStokes.ModulatedProfileAssembly ===
namespace ModulatedProfileAssembly
open AnnularAuxiliary AssembledSlowBase ParametricRadialExtension TrueConeLoop ReservedPatches TransportPrimitive
open ModulatedHistories hiding Field
open NaturalAxisData (L_pos L)
open And (intro)
variable {p : Point} {P : Profiles D} (v : Window) (a : ℝ)
def restrictDomain (D : RadialDomain) {S : Set ℝ} (hS : IsOpen S) :
    RadialDomain where
  carrier := D.carrier ∩ univ ×ˢ S
  isOpen := D.isOpen.inter $ isOpen_univ.prod hS
  scale_mem := fun p hp t ht ↦ ⟨D.scale_mem p hp.1 t ht, hp.2⟩
theorem rows_eq_of_nonnegative (hX : 0 ≤ X) (hf : ∀ x ∈ Icc 0 X, P.f (x, eta) = f (x, eta) ∧ P.U (x, eta) = U (x, eta)) :
    profileRows P (X, eta) = axisHistory f U (X, eta) + Pi.single 4 (P.pressure0 eta) := by
  rw [profileRows_eq_axisHistory]
  congr 1
  funext i
  apply intervalIntegral.integral_congr
  intro x hx
  simp_all [density]
variable {F} (W : NominalProfile.Witness F)
structure ParameterData where
  parameters : Set ℝ
  isOpen : IsOpen parameters
  contains : uIcc1 ⊆ parameters
  nonnegative : ∀ X, 0 ≤ X → ∀ eta ∈ parameters, (X, eta) ∈ W.domain.carrier
namespace ParameterData
variable {W} (d : ParameterData W)
def window :=
  parameterWindow d.isOpen d.contains
def target := Ioo (-d.window.inner) d.window.inner
def parameterized (f : Field) (p : Point) :=
  f (p.1, d.window.parameterMap p.2)
theorem parameterized_smooth {f} (hf : SmOn f W.domain.carrier) :
    SmOn (parameterized d f) $ Ici 0 ×ˢ univ :=
  hf.comp (contDiff_fst.prodMk
    $ d.window.parameterMap_contDiff.comp contDiff_snd).contDiffOn fun p hp ↦ nonnegative d _ hp.1 _ $ d.window.parameterMap_mem _
def extended (f : Field) (hf : SmOn f W.domain.carrier) :=
  halfPlaneExtension $ parameterized_smooth d hf
def f := extended d _ W.profiles.f_smooth
def U := extended d _ W.profiles.U_smooth
theorem f_smooth : Sm d.f := halfPlaneExtension_contDiff $ parameterized_smooth d W.profiles.f_smooth
theorem U_smooth : Sm d.U := halfPlaneExtension_contDiff $ parameterized_smooth d W.profiles.U_smooth
def E a (p : Point) :=
  sqrt (2 * positiveMap a p.1) *
    f d (positiveMap a p.1, p.2)
theorem E_smooth {a} (ha : 0 < a) : Sm $ E d a := by
  have := f_smooth d
  have := cutoff_contDiff (a / 2) a
  have hc p : 0 < 2 * positiveMap a p := by
    choose h1 h2 using show cutoff (a / 2) a p ∈ Icc 0 1 from ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    unfold positiveMap
    by_cases hX : p ≤ a / 2
    simp [cutoff_zero, hX, ha]
    nlinarith
  unfold E positiveMap Sm at *
  fun_prop (disch := grind)
end ParameterData
def repairPatch :=
  momentPatch F W W.radius_pos .modulation
theorem repairPatch_before_positive :
    (repairPatch W).right < left F W .positive := lt_trans (support_margins F _ W.radius_pos .modulation).2.2 $ radius_strictMono W.radius_pos $ by grind [rightClock, leftClock, rightOffset, leftOffset]
def band := Icc (-a) a
def modulationRegion :=
  Icc v.left v.right ×ˢ band a
def boundaryRegion :=
  ({v.left, v.right} : Set ℝ) ×ˢ band a
structure LoopData where
  parameter : ParameterData W
  etaRadius : ℝ
  one_lt_etaRadius : 1 < etaRadius
  etaRadius_lt_target : etaRadius < parameter.window.inner
  modulation : Window
  after_initial : 4 / W.scale < modulation.left
  before_repair : modulation.right < (repairPatch W).left
  (a m p₁ p₂ : Field)
namespace LoopData
variable {W} (d : LoopData W)
def parameters := Ioo (-d.etaRadius) d.etaRadius
theorem parameters_open : IsOpen d.parameters := isOpen_Ioo
theorem parameters_contains : uIcc1 ⊆ d.parameters :=
  Icc_subset_Ioo (neg_lt_neg d.one_lt_etaRadius) d.one_lt_etaRadius
theorem band_target : band d.etaRadius ⊆ d.parameter.target :=
  Icc_subset_Ioo (neg_lt_neg d.etaRadius_lt_target) d.etaRadius_lt_target
abbrev Realization := TrueConeRealization d.a d.m d.p₁ d.p₂
  (modulationRegion d.modulation d.etaRadius) $ boundaryRegion d.modulation d.etaRadius
def angularAux := d.parameter.E $ d.modulation.left / 2
def domain := restrictDomain W.domain d.parameters_open
theorem domain_nonnegative (hX : 0 ≤ p.1) (heta : p.2 ∈ d.parameters) :
    p ∈ d.domain.carrier :=
  ⟨d.parameter.nonnegative _ hX _ $ d.parameter.window.target_subset $ band_target d $ Ioo_subset_Icc_self heta,
    trivial, heta⟩
variable (r : d.Realization) (N : ℕ) (c : ℝ → Coeff)
def outputF :=
  transplant W.profiles.f d.parameter.f
    $ applyRepairF (repairPatch W)
      (xAmplitude F W) c
      $ localizedF d.modulation r d.parameter.f N
def outputU :=
  transplant W.profiles.U d.parameter.U
    $ applyRepairU (repairPatch W)
      (xAmplitude F W) c
      $ localizedU d.modulation r d.angularAux d.parameter.U N
end LoopData
variable {W} in
structure Witness (d : LoopData W) where
  realization : d.Realization
  frequency : ℕ
  coefficients : ℝ → Coeff
  profiles : Profiles d.domain
  f_formula : profiles.f = d.outputF realization frequency coefficients
  U_formula : profiles.U = d.outputU realization frequency coefficients
  pressure0 : profiles.pressure0 = W.profiles.pressure0
  restored : ∀ eta ∈ d.parameters, ∀ X, (repairPatch W).right ≤ X →
    profileRows profiles (X, eta) = profileRows W.profiles (X, eta)
  true_cone : ∀ p ∈ Icc d.modulation.left (repairPatch W).right ×ˢ d.parameters,
    0 < profiles.f p ∧ InTrueCone
      (profileStockOne profiles F p)
      (profileStockTwo profiles F p)
      (angularShear profiles.E p) (signedAxialShear profiles.E profiles.U p)
theorem relaxedDomain_open t :
    IsOpen {p | p ∈ regularDomain P h ∧ IsRelaxed P h p ∧ t < shearSize (shearA P p) (shearB P p)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p ⟨hq@⟨hD, hx, hf, ha0, hL⟩, hr, ht⟩
  choose ha hm h1 h2 using cone_coordinates_smoothAt P h _ hq
  have hproj := h1.continuousAt.add $ h2.continuousAt.mul hm.continuousAt
  have hsz := ha.continuousAt.mul $ (hm.continuousAt.pow 2).const_add 1
  filter_upwards [D.isOpen.mem_nhds hD, continuousAt_const.eventually_lt continuousAt_fst hx, continuousAt_const.eventually_lt (P.f_smooth.contDiffAt_open D.isOpen hD).continuousAt hf, continuousAt_const.eventually_lt ha.continuousAt ha0, continuousAt_snd.eventually $ (isOpen_ne.preimage (by unfold L
                                                                                                                                                                                                                                                                                                     fun_prop)).mem_nhds hL,
    continuousAt_const.eventually_lt hproj hr.projection_positive,
    hsz.eventually_lt (continuous_coneBound.continuousAt.comp $ hproj.prodMk $ (h2.continuousAt.sub $ h1.continuousAt.mul hm.continuousAt).prodMk hproj) hr.cone, continuousAt_const.eventually_lt hsz ht] with q hD hx hf ha hL hqpr hqsp hqt
  use ⟨hD, hx, hf, ha, hL⟩, ⟨ha, hqpr, hqsp⟩, hqt
namespace Witness
variable {W} {d : LoopData W} (v : Witness d)
theorem fields_outside p (hp : p.1 ∉ Ioo d.modulation.left (repairPatch W).right) :
    v.profiles.f p = W.profiles.f p ∧ v.profiles.U p = W.profiles.U p := by
  rw [f_formula v, U_formula v]
  unfold LoopData.outputF LoopData.outputU transplant localizedF localizedU splice
  simp [fun A c f ↦ repair_preserves_outside (repairPatch W) A c f f fun h' ↦ hp ⟨lt_trans (lt_trans d.modulation.ordered d.before_repair) h'.1, h'.2⟩]
  grind [d.before_repair, (repairPatch W).ordered]
def slowParameters (_v : Witness d) :=
  d.parameters ∩ nominalParameters W
def _root_.NavierStokes.LeadingStressWeights.FullTrueCone := ∀ p,
    activeLeft W < p.1 → p.1 < activeRight W →
    p.2 ∈ uIcc1 →
    InTrueCone
      (profileStockOne v.profiles F p)
      (profileStockTwo v.profiles F p)
      (angularShear v.profiles.E p)
      (signedAxialShear v.profiles.E v.profiles.U p)
theorem finiteModification : FiniteModification W v.profiles v.slowParameters
    d.modulation.left (repairPatch W).right := ⟨d.parameters_open.inter $ nominalParameters_open W,
  subset_inter d.parameters_contains $ nominalParameters_contains W,
  inter_subset_right,
  fun _ hX _ he ↦ d.domain_nonnegative hX he.1,
  le_trans (div_le_self (activeLeft_pos W).le $ by norm_num) d.after_initial.le,
  le_of_lt $ repairPatch_before_positive W,
  pressure0 v,
  fun p _ _ hp ↦ fields_outside v _ fun hi ↦ by grind,
  fun eta he ↦ congrFun (restored v eta he.1 _ $ le_of_lt $ lt_trans (repairPatch_before_positive W) $ lt_trans (left_lt_right _ _ W.radius_pos _) $ nominalOuterX_gt_patch W) 0⟩
variable (hX : 0 < p.1) (heta : p.2 ∈ uIcc1)
include hX heta
theorem stocks_outside (hout : p.1 < d.modulation.left ∨ (repairPatch W).right < p.1) :
    let P := v.profiles
    let Q := W.profiles
    (profileStockOne P F p = profileStockOne Q F p ∧ profileStockTwo P F p = profileStockTwo Q F p) ∧
    angularShear P.E p = shearA Q p ∧ signedAxialShear P.E P.U p = shearB Q p := by
  choose he1 he2 using fields_outside v p $ by grind
  have hf := f_positive W hX heta
  have h := d.parameters_contains heta
  let e0 := d.domain_nonnegative hX.le h
  refine ⟨profiles_stocks_congr _ _ _
    d.parameters_open h e0
    e0.1 hX he1 hf he2 fun row eta he ↦ ?_, ?_⟩
  have := congrFun (if hl : p.1 ≤ d.modulation.left then (rows_eq_of_nonnegative hX.le fun x hx ↦ fields_outside v _ fun hc ↦ by grind).trans $ pressure0 v ▸ (profileRows_eq_axisHistory _ _).symm
    else restored v eta he _ $ by grind) $ .ofNat _ row.ctorIdx
  cases row
  iterate 5 exact this
  simp [← modulated_shears_eq e0.1 hX hf.ne']
  apply shears_eq_of_radial_eventuallyEq
  all_goals
    filter_upwards [(isOpen_Iio.union isOpen_Ioi).mem_nhds hout] with X hX
    simp [Profiles.E, fields_outside v (X, p.2) $ by grind]
theorem positive_f :
    0 < v.profiles.f p :=
  if hp : p.1 ∈ Icc d.modulation.left (repairPatch W).right then (true_cone v p ⟨hp, d.parameters_contains heta⟩).1
  else (fields_outside v _ fun hx ↦ hp $ Ioo_subset_Icc_self hx).1 ▸ f_positive W hX heta
end Witness
theorem repairPatch_before_activeRight :
    (repairPatch W).right < activeRight W := lt_trans (support_margins F _ W.radius_pos .modulation).2.2
    $ radius_strictMono W.radius_pos $ by
        grind [flattenEnd_gt_core F, OutgoingSchedule.Parameters.endpoint, tailEnd, F.pulseLength_pos, clock_inside_wait F .modulation, releaseStart_gt_flattenEnd F, tailStart_gt_release F]
theorem exists_of_certificate (hW : Certificate W) :
    ∃ (d : LoopData W) (v : Witness d), LeadingStressWeights.FullTrueCone v := by
  have hR0 := W.radius_pos
  let P := W.profiles
  let RP := repairPatch W
  let A := xAmplitude F W
  let C := W.controls
  choose hm1 _ hm3 using support_margins F _ hR0 .modulation
  choose t ht htact hinit using hW.initial
  have hx0 := activeLeft_pos W
  have hlo := lt_mul_of_one_lt_right hx0 $ one_lt_exp_iff.mpr ht
  have hH := lt_mul_of_one_lt_right hR0 $ one_lt_exp_iff.mpr F.core.holdStart_pos
  let v : Window := ⟨_, _, lt_trans hx0 hlo, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_monotone $ le_trans htact C.activationTime_le) hx0.le) $ lt_trans (lt_of_le_of_lt C.activation_collar_le_Xi $ C.Xi_lt_heatJoin W.separated) $ lt_trans C.heatJoin_lt_radius hH⟩
  have hv0 := v.left_pos
  have hgap := lt_trans (radius_strictMono hR0
    (clock_inside_wait F .modulation).1) hm1
  have htrue_after (p : Point) (hp : v.right ≤ p.1) hr heta :=
    have hx := lt_of_lt_of_le (lt_trans hR0 hH) hp
    chart_log hR0 hx ▸ hW.outgoing _ _ ((le_log_iff_exp_le $ div_pos hx hR0).2 $ (le_div_iff₀' hR0).2 hp) (log_chart_lt hR0 hx hr) heta
  let pd : ParameterData W := ⟨_, nominalParameters_open W, nominalParameters_contains W, nominalParameters_domain W⟩
  let f := pd.f
  let U := pd.U
  have hfe p (hX : 0 ≤ p.1) (heta : p.2 ∈ pd.target) : P.f p = f p ∧ P.U p = U p := by
    open ParameterData in simp +zetaDelta [ParameterData.f, ParameterData.U, extended, halfPlaneExtension_eq _ hX, parameterized, pd.window.parameterMap_eq (abs_lt.mpr heta).le]
  choose _ V1 _ hV1 hI1 hJ1 hprod1 using generalized_tube_lemma isCompact_Icc isCompact_Icc
    ((relaxedDomain_open 0).inter $ (relaxedDomain_open 2).union $ ((finite_singleton v.left).isClosed.union isClosed_Ici).isOpen_compl.preimage continuous_fst) fun p (⟨⟨h1, h2⟩, h3⟩ : p ∈ Icc v.left RP.right ×ˢ uIcc1) ↦ by
      have hx := lt_of_lt_of_le hv0 h1
      have hr := lt_of_le_of_lt h2 $ repairPatch_before_activeRight W
      have hc := hW.relaxed p (lt_of_lt_of_le hlo h1) hr h3
      have hR : p ∈ regularDomain P _ := ⟨W.domain_contains hx.le h3, hx, f_positive W hx h3, hc.first_positive, ne_of_gt $ L_pos W.axis.small h3⟩
      refine ⟨⟨hR, hc, mul_pos hc.1 $ by positivity⟩, (em _).imp_left fun h ↦ ⟨hR, (?_ : IsTrue _ _ p)⟩⟩
      rcases h with h | h
      convert! hinit t _ ht le_rfl h3 using 1
      exact Prod.ext h rfl
      exact htrue_after p h hr h3
  rcases exists_parameterWindow (hV1.inter isOpen_Ioo) $ subset_inter hJ1 $ Icc_subset_Ioo (neg_lt_neg pd.window.one_lt_inner) pd.window.one_lt_inner with ⟨b, o, hb1, hbo, hw⟩
  let e3 := Icc v.left RP.right ×ˢ band b
  choose hR htrue using fun p (hp : p ∈ e3) ↦ hprod1 ⟨hI1 hp.1, (hw $ Icc_subset_Ioo (neg_lt_neg hbo) hbo hp.2).1⟩
  have hcompact : IsCompact e3 := isCompact_Icc.prod isCompact_Icc
  choose sa sm s1 s2 using cone_coordinates_smoothAt P F
  have ext {f : Point → ℝ} (h : ∀ p ∈ regularDomain P _, SmAt f p) := spec_smooth_extension hcompact (relaxedDomain_open 0) hR fun p hp ↦ (h p hp.1).contDiffWithinAt
  choose hTO hrel _ using hR
  choose hD hX0 hf0 _ hL0 using hTO
  choose a ha hea using ext sa
  choose m hm hem using ext sm
  choose p1 h1 he1 using ext s1
  choose p2 h2 he2 using ext s2
  have hKT : modulationRegion v b ⊆ e3 := prod_mono_left $ Icc_subset_Icc_right $ le_of_lt $ lt_trans hgap RP.ordered
  have ham p (hp : p ∈ e3) : a p * m p = shearB P p := hea hp ▸ hem hp ▸ mul_div_cancel₀ _ (hrel p hp).first_positive.ne'
  let d : LoopData W := ⟨pd, b, hb1, (hw ⟨by linarith, hbo⟩).2.2, v, hlo, hgap, a, m, p1, p2⟩
  have wit : Witness d := by
    have hK : IsCompact (modulationRegion v b) := isCompact_Icc.prod isCompact_Icc
    have haK p hp := hea (hKT hp) ▸ (hrel p $ hKT hp).first_positive
    have ca := ha.continuous
    have := hm.continuous
    have c1 := h1.continuous
    have c2 := h2.continuous
    have r : d.Realization := by
      choose amin hamin haminle using hK.exists_forall_le' ca.continuousOn haK
      choose ep hep heple using hK.exists_forall_le' (by fun_prop) fun p hp ↦ sub_pos.mpr $ show 2 < p1 p + p2 p * m p by have h := hKT hp
                                                                                                                          exact he1 h ▸ he2 h ▸ hem h ▸ (hrel _ h).projection_positive
      choose eu heu hb using (hK.prod $ isCompact_Icc.prod isCompact_Icc).exists_forall_le'
        (Continuous.continuousOn $ by unfold coneBound solvedTilt kernel
                                      fun_prop (disch := simp [kernel_den_pos])) fun z hz ↦ sub_pos.mpr $ coneBound_gt_two (J := p2 z.1 - p1 z.1 * solvedTilt (m z.1) ep (p2 z.1) z.2.1 z.2.2) $ solvedTilt_projection (r := z.2.1) hep (le_sub_comm.2 $ heple z.1 hz.1) z.2.2
      choose eb heb heble using ((isCompact_singleton.insert _).prod isCompact_Icc).exists_forall_le' (by unfold nominalSpeed
                                                                                                          fun_prop) fun p (hp : p ∈ boundaryRegion v b) ↦ sub_pos.mpr (show 2 < nominalSpeed (a p) (m p) by have h := hKT $ prod_mono_left (by simp [insert_subset_iff, v.ordered.le]) hp
                                                                                                                                                                                                            exact hea h ▸ hem h ▸ ((htrue p h).neg_resolve_right $ hp.1.imp_right (·.ge)).2.2)
      exact ⟨⟨amin, ep, min 1 $ min eu eb, hamin, hep, by positivity, inf_le_left, haminle, (le_sub_comm.2 $ heple · ·), fun x hx r hr θ ↦ by
        choose th0 hth0 heq using (solvedTilt_periodic (m x) ep (p2 x) r).exists_mem_Ico₀ two_pi_pos θ
        rw [heq]
        linarith [hb (x, r, th0) ⟨hx, hr, Ico_subset_Icc_self hth0⟩, min_le_right 1 $ min eu eb, min_le_left eu eb], fun x hx ↦ by unfold highSpeed
                                                                                                                                   linarith [heble x hx, min_le_right 1 $ min eu eb, min_le_right eu eb]⟩, (exists_compactCutoff _ _ hK (isOpen_lt continuous_const ca) haK).some⟩
    choose hL1 hL2 using r.loop_smooth ha hm h2
    let E := d.angularAux
    have hf : Sm f := pd.f_smooth
    have hU : Sm U := pd.U_smooth
    have hA := xAmplitude_contDiff F W
    have hE : Sm E := pd.E_smooth $ half_pos hv0
    choose V hV hBV hz using r.boundary_vanishing E ha hm
    choose hpA hpB using r.primitives_smooth E ha hm h2 hE
    have hS : IsCompact (band b) := isCompact_Icc
    choose hfam N0q Cc hN0q hCc hbranch using actual_repair_family v r ha hm h2 hf hE hU RP (-1 / 2 - F.lam) (by have := F.lam_pos
                                                                                                                 constructor
                                                                                                                 linarith
                                                                                                                 bound) hgap _ hS A hA (xAmplitude_pos _ _) 1
    choose δ CH1 CH2 hdl hCH1 hCH2 hhistory using hfam
    have hphys p (hp : p ∈ e3) : GermEq p E fun q ↦ sqrt (2 * q.1) * f q := by
      filter_upwards [continuousAt_fst.eventually $ lt_mem_nhds $ lt_of_lt_of_le (half_lt_self hv0) hp.1.1] with q hq
      simp +zetaDelta [LoopData.angularAux, ParameterData.E, positiveMap, cutoff_one, le_of_lt hq, hv0]
    have hEp p (hp : p ∈ e3) : E p ≠ 0 := by
      have := hX0 _ hp
      have := (hfe p this.le $ d.band_target hp.2).1 ▸ hf0 _ hp
      rw [(hphys p hp).eq_of_nhds]
      positivity
    choose Cd hCd hd using density_close v r ha hm h2 hf hE hU _ hS 0
    choose Ce hCe hedit using normalized_edits_eta_bound RP _ hS A hA 1
    choose Cm hCm hbm using physical_mixed_edits_bound RP _ hS A hA 1
    choose pa pb using r.primitives_periodic E ha hm h2
    choose CA hba using compact_periodic_bound hK (angularErrorFactor r)
      (by
        have := (slowRadial_smooth _ hpA).continuous
        unfold angularErrorFactor
        fun_prop) fun p _ θ ↦ by simp [angularErrorFactor, slowRadial_periodic _ pa p θ]
    choose CC hbc using compact_periodic_bound ((isCompact_Icc : IsCompact unitInterval).prod hK)
      (axialErrorFactor r E) (fun z hz ↦ by
        have := hEp z.1.2 $ hKT hz.1.2
        have := hpA.continuous
        have := (slowRadial_smooth _ hpB).continuous
        have := hL2.continuousOn.continuousAt (x := (z.1.2, z.2)) $ ((isOpen_lt continuous_const ca).prod isOpen_univ).mem_nhds ⟨haK _ hz.1.2, trivial⟩
        have := meanExp_smooth.continuous
        have := hE.continuous
        unfold axialErrorFactor
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := assumption))
      fun z hz θ ↦ by
        simp [axialErrorFactor, (r.loop_periods_means z.2 $ haK z.2 hz.2).2.1 θ,
          pa z.2 θ, slowRadial_periodic _ pb z.2 θ]
    choose rhoK hrhoK hstableK using compact_periodic_stockShear_stable hK
      c1 c2
      ((hL1.continuousOn.prodMk hL2.continuousOn).mono $ prod_mono haK $ subset_univ _)
      (fun p hp θ ↦ let h := r.loop_periods_means p $ haK p hp
        Prod.ext (h.1 θ) $ h.2.1 θ)
      fun x hx ↦ r.constructed_trueCone hx $ by have h := hKT hx
                                                simp [d, hea h, he1 h, he2 h, hem h]
                                                exact (hrel _ h).cone
    choose rhoS hrhoS hstableS using compact_periodic_stockShear_stable (isCompact_Icc.prod isCompact_Icc) c1 c2
      (A := fun z ↦ a z.1) (C := fun z ↦ a z.1 * m z.1) (by fun_prop) (fun _ _ _ ↦ rfl) fun p hp _ ↦ by
        have h := prod_mono_left (Icc_subset_Icc_left v.ordered.le) hp
        choose _ hrl a4 using (htrue p h).neg_resolve_right $ .inr hp.1.1
        rw [he1 h, he2 h, ham p h, hea h]
        use hrl.1, a4, hrl.2, hrl.3
    choose ds hds hstock using uniform_near_compact (hcompact.image_of_continuousOn $ continuousOn_id.prodMk $ (show SmOn (stockJet P) _ from contDiffOn_pi.2 fun i ↦ by
        fin_cases i
        all_goals open Profiles in apply_rules only [parameterPartial_smooth, f_smooth, U_smooth, M_smooth, I_smooth, J_smooth, S_smooth, pressure_smooth]).continuousOn.mono hD) ((isOpen_lt continuous_const continuous_fst.fst).and $ (isOpen_ne_fun (by unfold L
                                                                                                                                                                                                                                                            fun_prop) continuous_const).and $ isOpen_lt continuous_const $ by fun_prop) (image_subset_iff.2 fun p hp ↦ ⟨hX0 p hp, hL0 p hp, hf0 p hp⟩) (stockMap_smooth F).continuousOn $ lt_min hrhoK hrhoS
    choose dq hdq hC1 using uniform_near_compact (hcompact.image_of_continuousOn (contDiff_fst.prodMk $ hE.prodMk $ (radialDerivative_smooth E hE).prodMk $ radialDerivative_smooth U hU).continuous.continuousOn) (isOpen_ne_fun continuous_snd.fst continuous_const) (image_subset_iff.2 hEp) (F := fun ⟨x, e, d, u⟩ ↦ (1 - 2 * x * d / e, -(2 * x * u / e))) (by fun_prop (disch := simp)) hrhoS
    have ev (X : ℝ) {Y} (hY : 0 < Y) := (tendsto_const_div_atTop_nhds_zero_nat X).eventually $ ge_mem_nhds hY
    choose N hN0 g1 g2 g3 g6 g4 g7 g5 using ((tendsto_natCast_atTop_atTop.eventually_ge_atTop N0q).and $ (ev Cc hdl).and $ (ev (Cd / v.left + Ce * Cc) hds).and $ (ev (Cd + Ce * Cc) hds).and $ (ev (CH1 + CH2 * Cc) hds).and $ (ev CA hrhoK).and $ (ev CC hrhoK).and $ ev (Cm * Cc) hdq).exists
    have hN1 := le_trans hN0q hN0
    choose c hc hsolve hjet using hbranch N hN0
    have hN := lt_of_lt_of_le zero_lt_one hN1
    let LF := localizedF v r f N
    let LU := localizedU v r E U N
    choose sg1 sg2 using @splice_germ v
    have hloc (p : Point) (hO : p.2 ∈ band b) hp :=
      have hg x (hx : (x, p.2) ∈ V) := eventually_and.1 $ eventually_of_mem (hV.mem_nhds hx) fun p hp ↦ (by unfold rawF rawU realizedE realizedU modulatedE modulatedU phasePoint asRadialPrimitive
                                                                                                            simp [hz p hp $ N * log p.1] : rawF r f N p = f p ∧ rawU r E U N p = U p)
      have hl := hg _ $ hBV ⟨.inl rfl, hO⟩
      have hr := hg _ $ hBV ⟨.inr rfl, hO⟩
      intro (sg2 hl.1 hr.1 hp) $ sg2 hl.2 hr.2 hp
    have hsm p (hp : p ∈ d.domain.carrier) : SmAt LF p ∧ SmAt LU p := by
      by_cases h : p.1 ∈ Icc v.left v.right
      swap
      use hf.contDiffAt.congr_of_eventuallyEq $ sg1 h, hU.contDiffAt.congr_of_eventuallyEq $ sg1 h
      choose l1 l2 using hloc p (Ioo_subset_Icc_self hp.2.2) h
      refine ⟨.congr_of_eventuallyEq ?_ l1, .congr_of_eventuallyEq ?_ l2⟩
      all_goals
        unfold rawF rawU realizedE realizedU modulatedE modulatedU asRadialPrimitive at *
        fun_prop (disch := exact ne_of_gt $ lt_of_lt_of_le hv0 h.1)
    let Q' : Profiles d.domain := ⟨_, _, (P.f_smooth.mono inter_subset_left).add fun q h ↦ (((hsm q h).1.add (editF_contDiff RP hA hc).contDiffAt).sub hf.contDiffAt).contDiffWithinAt, (P.U_smooth.mono inter_subset_left).add fun q h ↦ (((hsm q h).2.add (editU_contDiff RP hA hc).contDiffAt).sub hU.contDiffAt).contDiffWithinAt, P.pressure0, fun _ hp ↦ P.pressure0_smooth _ hp.1⟩
    have hQR p (hx : 0 ≤ p.1) (he : p.2 ∈ pd.target) : Q'.f p = applyRepairF RP A c LF p ∧ Q'.U p = applyRepairU RP A c LU p := by
      simp +zetaDelta [applyRepairF, applyRepairU, hfe p hx he]
    have hsub X eta (hX : 0 ≤ X) (he : eta ∈ pd.target) := (congrArg₂ (· - ·) (rows_eq_of_nonnegative hX fun x hx ↦ hQR _ hx.1 he) $ rows_eq_of_nonnegative hX fun x hx ↦ hfe _ hx.1 he).trans $ add_sub_add_right_eq_sub ..
    use r, N, c, Q', rfl, rfl
    swap
    rintro p ⟨hp1, hp2⟩
    have hq2 := Ioo_subset_Icc_self hp2
    have hp' : p ∈ e3 := ⟨hp1, hq2⟩
    have hx := hX0 _ hp'
    have ht := d.band_target hq2
    have hd2 := d.domain_nonnegative hx.le hp2
    have hfP := ne_of_gt $ hf0 _ hp'
    rcases hstock _ ⟨p, hp', rfl⟩ (p, stockJet Q' p) (by
      simp [dist_eq_norm]
      rw [add_div, mul_div_assoc] at g2 g3 g6
      have hrows := hhistory N hN1 _ hc _ (by positivity) g1 hjet _ ⟨le_of_lt hx, hp'.1.2⟩
      have he := hedit _ hc _ (by positivity) hjet _ hq2 _ zero_le_one p.1
      simp at he
      choose hlF hlU using show |LF p - f p| ≤ Cd / v.left / N ∧ |LU p - U p| ≤ Cd / N by
        unfold LF LU localizedF localizedU splice
        split_ifs with hI
        have hk k := hd 0 le_rfl k N hN1 _ (Ioc_subset_Icc_self hI) _ hq2
        have h0 := hk 0
        have h1 := hk 1
        simp [densityDifference, density, densityAt, ← mul_sub] at h0 h1
        constructor
        rw [abs_of_pos $ lt_trans hv0 hI.1] at h1
        rw [div_right_comm, le_div_iff₀ hv0]
        nlinarith [abs_nonneg $ rawF r f N p - f p, hI.1]
        exact h0
        simp
        constructor
        all_goals positivity
      apply profileData_error_bound
      iterate 2 exact le_of_eq_of_le (congrArg abs $ (add_sub_cancel_left _ _).trans $ add_sub_right_comm ..) $ le_trans (abs_add_le _ _) $ by linarith
      rw [hsub _ _ hx.le ht]
      linarith [hrows.norm_le hq2]
      simpa [LF, LU, norm_iteratedFDeriv_eq_norm_iteratedDeriv, (((rows_hasDerivAt Q' hd2).fun_sub $ rows_hasDerivAt P hd2.1).congr_of_eventuallyEq $ eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun η he ↦ (hsub _ _ hx.le he).symm).deriv] using le_trans (hrows _ hq2 1 le_rfl) g6) with ⟨⟨-, -, h0⟩, h1⟩
    simp only [id, stockJet_coordinates Q' _ hd2 hx h0.ne', stockJet_coordinates P _ hd2.1 hx hfP, Prod.dist_eq, max_le_iff, ← p1_eq_stock, ← he1 hp', ← (he2 hp').trans $ p2_eq_stock ..] at h1
    choose h1 h6 using h1
    use h0
    have hT' := continuousAt_snd.eventually $ isOpen_Ioo.mem_nhds ht
    have hNom :=
      let g := (lt_mem_nhds hx).mono fun X hX ↦ hfe (X, p.2) hX.le ht
      let h := modulated_shears_eq hd2.1 hx hfP
      let h' := shears_eq_of_radial_eventuallyEq (E := P.E) (EventuallyEq.trans (g.mono fun X h ↦ congrArg (sqrt (2 * X) * ·) h.1) ((hphys p hp').comp_tendsto $ continuousAt_id.prodMk continuousAt_const).symm) $ g.mono fun _ h ↦ h.2
      intro ((hea hp').trans $ h.1 ▸ h'.1) $ (ham p hp').trans $ h.2 ▸ h'.2
    rcases le_or_gt p.1 v.right with hr | hr
    have hpK := intro (intro hp1.1 hr) hq2
    choose l1 l2 using hloc p hq2 hpK.1
    have hg : Q'.E =ᶠ[𝓝 p] rawF r E N ∧ Q'.U =ᶠ[𝓝 p] rawU r E U N := by
      constructor
      all_goals
        filter_upwards [l1, l2, hphys p hp', continuousAt_fst.eventually $ Ioo_mem_nhds hx $ lt_of_le_of_lt hr hgap, hT'] with q h1 h2 h3 h4 h6
        simp [Profiles.E, hQR q h4.1.le h6, repair_preserves_outside RP A c LF LU fun h ↦ lt_asymm h4.2 h.1]
        simp [LF, LU, localizedF, localizedU, h1, h2, rawF, realizedE, modulatedE, h3]
      ring
    choose hs1 hs2 using shear_errors r ha hm h2 hE hU hN hx.ne' (hEp p hp') hpK hNom
    simp [shears_eq_of_radial_eventuallyEq (hg.1.comp_tendsto $ continuousAt_id.prodMk continuousAt_const) $ hg.2.comp_tendsto $ continuousAt_id.prodMk continuousAt_const]
    apply hstableK p hpK _ _ _ _ _ (le_trans h1 inf_le_left) $ le_trans h6 inf_le_left
    erw [hs1, abs_div, abs_of_pos hN]
    grw [hba _ hpK]
    exact g4
    erw [hs2, abs_div, abs_of_pos hN]
    grw [hbc (1 / N, p) ⟨⟨by positivity, div_le_one_of_le₀ hN1 hN.le⟩, hpK⟩]
    exact g7
    have hW := continuousAt_fst.eventually $ lt_mem_nhds hr
    have hEg : Q'.E =ᶠ[𝓝 p] fun q ↦ E q + editE RP A c q := by
      filter_upwards [hW, hT', hphys p hp', continuousAt_fst.eventually $ lt_mem_nhds hx] with q hq hq' hEq h0
      simp [Profiles.E, (hQR q h0.le hq').1, applyRepairF, LF, localizedF, splice_eq_after v hq, hEq, editF]
      field_simp
    have hb' k hk := hbm _ hc _ (by positivity) hjet _ hq2 k hk _ zero_le_one p.1
    have hd := hb' 1 le_rfl
    have hd0 := hb' 0 zero_le_one
    choose h3 h4 using max_le_iff.1 (hC1 _ ⟨p, hp', rfl⟩ (p.1, Q'.E p, radialDerivative Q'.E p, radialDerivative Q'.U p) $ by
      rw [hEg.eq_of_nhds, radialDerivative_congr hEg, radialDerivative_congr $ (hW.and hT').mono fun q hq ↦ (hQR q (by linarith) hq.2).2.trans $ congrArg (· + _) $ splice_eq_after v hq.1, radialDerivative_add E _ hE $ editE_contDiff RP hA hc, radialDerivative_add U _ hU $ editU_contDiff RP hA hc]
      simp [Prod.dist_eq, mul_div_assoc] at hd hd0 g5 ⊢
      use le_trans hd0.2 g5, le_trans hd.2 g5, le_trans hd.1 g5).2
    exact hstableS p ⟨⟨le_of_lt hr, hp1.2⟩, hq2⟩ 0 _ _ _ _ (le_trans h1 inf_le_right) (le_trans h6 inf_le_right) (hNom.1 ▸ h3) $ hNom.2 ▸ h4
    intro eta he X hx
    have e0 := le_trans RP.ordered.le hx
    have hXp := le_trans RP.left_pos.le e0
    have ht := d.band_target $ Ioo_subset_Icc_self he
    have hrep := axisHistory_repair_sub RP (-1 / 2 - F.lam) A c LF LU eta X hx ?_ ?_ $ localized_density_integrable v r ha hm h2 hf hE hU N X eta
    have hl := axisHistory_localized_sub v r ha hm h2 hf hE hU N X eta hXp
    unfold historyDifference Window.clamp at hl hsolve
    simp [hsolve eta $ Ioo_subset_Icc_self he, projIcc_of_right_le, show v.right ≤ X from le_trans hgap.le e0] at hrep hl
    linear_combination hsub X eta hXp ht + hrep + hl
    all_goals
      intro x hx
      have hw := Icc_subset_Ioo hm1 hm3 $ Ioo_subset_Icc_self hx
      have hrX := matching_before_window W .modulation hw
      choose hu he using heated_fields F _ hR0 W.heatCoeff eta hw
      simp only [LF, LU, localizedF, localizedU, splice_eq_after (p := (x, eta)) v $ lt_trans hgap hx.1, ← hfe (x, eta) (lt_trans RP.left_pos hx.1).le ht]
    exact (C.physical_after_match $ lt_trans C.heatJoin_lt_radius hrX).1.trans hu
    apply (W.E_eq_sqrt_f (p := (x, eta)) $ lt_trans hR0 hrX).symm.trans
    rw [W.E_extended_after_radius hrX, he]
    congr 2
    ring
  use d, wit
  intro p hl hr heta
  have hx := lt_trans hx0 hl
  by_cases hp : p.1 < v.left ∨ RP.right < p.1
  simp [wit.stocks_outside hx heta hp, ← p2_eq_stock]
  choose hrl a4 using show IsTrue P _ p by
    rcases hp with hleft | hright
    exact chart_log hx0 hx ▸ hinit _ _ (lt_log_chart hx0 $ by simpa using hl) (log_chart_lt hx0 hx hleft).le heta
    exact htrue_after p (lt_trans hgap $ lt_trans RP.ordered hright).le hr heta
  use hrl.1, a4, hrl.2, hrl.3
  push_neg at hp
  exact (wit.true_cone p ⟨hp, d.parameters_contains heta⟩).2
end ModulatedProfileAssembly
-- === NavierStokes.LeadingStressWeights ===
namespace LeadingStressWeights
open ActiveAnnulusWeight LeadingStress ModulatedProfileAssembly NaturalAxisCoefficients StressActivation.FromReference SchedulePressure WeightedRadialPrimitive
open NaturalAxisData (L L_pos)
variable {eta F x y} (P : Profiles D) {W : NominalProfile.Witness F} {d : LoopData W} (v : Witness d)
section
variable (h)
def stress (p : Point) :=
  (theta P h p, axial P h p)
variable {p : Point}
theorem stress_eq
    (hf : P.f p ≠ 0) :
    stress P h p = P.f p •
      (p1 P h p - shearA P p,
        p2 P h p - shearB P p) := by
  unfold stress theta axial p1 p2 ns shearA shearB Profiles.E SimilarityProfile.partialX radialPartial CoordinateAlgebra.L L
  simp
  grind
theorem stress_contDiffAt
    (hp : p ∈ D.carrier) (hX : 0 < p.1) (hf : P.f p ≠ 0)
    (hL : L h p.2 ≠ 0) : SmAt (stress P h) p := by
  have e := D.isOpen.mem_nhds hp
  have := P.angularLag_smoothAt h hp hX.ne' hf
  have := P.axialLag_smoothAt h hp hX.ne'
  have := (radialPartial_smooth P.U_smooth).contDiffAt e
  have := P.f_smooth.contDiffAt e
  unfold stress theta axial SmAt SimilarityProfile.partialX radialPartial CoordinateAlgebra.L L at *
  set g : Point → ℝ := P.f
  fun_prop (disch := grind)
def stressDomain :=
  {p | p ∈ D.carrier ∧ 0 < p.1 ∧ P.f p ≠ 0 ∧ L h p.2 ≠ 0}
def logPoint (p : R2) := (exp p.2, p.1)
def logStress :=
  stress P h ∘ logPoint
def logStressDomain :=
  logPoint ⁻¹' stressDomain P h
theorem logStressDomain_open :
    IsOpen $ logStressDomain P h := IsOpen.preimage (by unfold logPoint
                                                        fun_prop) $ ContinuousOn.isOpen_inter_preimage (continuousOn_fst.prodMk $ P.f_smooth.continuousOn.prodMk $ by fun_prop) D.isOpen $ isOpen_Ioi.prod $ isOpen_compl_singleton.prod isOpen_compl_singleton
theorem logStress_smooth :
    SmOn (logStress P h) $ logStressDomain P h :=
  fun q ⟨a, b, c, e⟩ ↦ ((stress_contDiffAt P h a b c e).comp q $ by unfold logPoint
                                                                    fun_prop).contDiffWithinAt
end
attribute [local simp] logStress logPoint referenceAngular p1_eq_stock p2_eq_stock stress_eq leftChart rightChart profileStress_factorization
theorem stress_outside (hX : 0 < p.1) (hetaq : p.2 ∈ uIcc1)
    (hout : p.1 < d.modulation.left ∨ (repairPatch W).right < p.1) :
    stress v.profiles F p = stress W.profiles F p ∧ shearA v.profiles p = shearA W.profiles p ∧
    shearB v.profiles p = shearB W.profiles p := by
  have hf := (v.fields_outside p $ by grind).1
  have hW := ne_of_gt $ f_positive W hX hetaq
  have := modulated_shears_eq (d.domain_nonnegative hX.le $ d.parameters_contains hetaq) hX $ hf ▸ hW
  have := v.stocks_outside hX hetaq hout
  simp_all
theorem logStress_mem {p} (hetaq : p.1 ∈ uIcc1) :
    p ∈ logStressDomain v.profiles F :=
  have hx := exp_pos p.2
  ⟨d.domain_nonnegative hx.le $ d.parameters_contains hetaq, hx,
    ne_of_gt $ v.positive_f hx hetaq, ne_of_gt $ L_pos W.axis.small hetaq⟩
def innerWidth (_v : Witness d) :=
  min W.referenceWidth $ log $ d.modulation.left / activeLeft W
theorem innerWidth_pos : 0 < innerWidth v := lt_min W.referenceWidth_pos $ log_pos $ (one_lt_div $ activeLeft_pos W).mpr d.after_initial
variable (W)
def leftEdge := log $ activeLeft W
def rightEdge := log $ activeRight W
theorem edges_ordered : leftEdge W < rightEdge W :=
  log_lt_log (activeLeft_pos W) $ lt_trans (activeLeft_lt_Xi W)
    $ lt_trans (W.controls.Xi_lt_heatJoin W.separated) $ chart_after_match W (p := (_, 0)) $ by
      grind [terminalStart_after_endpoint F, terminalStart, endpoint_pos F]
theorem activeRight_pos : 0 < activeRight W :=
  mul_pos W.radius_pos $ exp_pos _
def actualDirection := exists_actual_stress_direction W.scale_pos F.axisDatum_contDiff W.axis.small W.referenceWidth_pos W.referenceWidth_small W.referenceInput rfl
variable {W}
def outerWidth (_v : Witness d) :=
  min 1 $ rightEdge W - log (repairPatch W).right
theorem outerWidth_pos : 0 < outerWidth v := lt_min one_pos $ sub_pos.2 $ log_lt_log (lt_trans (repairPatch W).left_pos (repairPatch W).ordered) $ repairPatch_before_activeRight W
section
variable (p)
def logShearA :=
  shearA P $ logPoint p
def logShearB :=
  shearB P $ logPoint p
variable (hetaq : eta ∈ uIcc1)
include hetaq
theorem act_coordinates (hx : x < innerWidth v) :
    let N := W.referenceInput
    let L := refLog N W.referenceWidth
    let U := refAxial N W.referenceWidth
    let q := (eta, leftEdge W + x)
    let z := (x, eta)
    logStress v.profiles F q = activatedStress F N.endpoint (initial N W.referenceWidth_pos W.referenceWidth_small _ F.axisDatum_contDiff) L U W.activationTime W.kappa z ∧
    logShearA v.profiles q = actualP1 W.activationTime W.kappa L z ∧
    logShearB v.profiles q = actualP2 W.activationTime W.kappa N.endpoint L U z := by
  intro N
  let Q := AssembledSlowBase.nominalACT W
  have h0 := activeLeft_pos W
  have hw := W.referenceWidth_pos
  have hs := W.referenceWidth_small
  have hetaJ := original_interval_interior hetaq
  have hX := chart_positive h0 (x, eta)
  have hR := mul_le_mul_of_nonneg_left (exp_monotone $ le_trans hx.le inf_le_left) h0.le
  have hd := W.domain_contains hX.le hetaq
  have hfu q hq hqr : W.profiles.f q = Q.f q ∧ W.profiles.U q = Q.U q :=
    let h := W.controls.seed_activation hq hqr
    (W.controls.extended_seed_fields _ W.separated $ le_trans hqr W.controls.activation_collar_le_Xi).imp (·.trans h.1) (·.trans h.2)
  choose o1 o2 o3 using stress_outside v hX hetaq $ .inl $ (lt_div_iff₀' h0).mp $ (lt_log_iff_exp_lt $ div_pos (lt_trans h0 d.after_initial) h0).mp $ lt_of_lt_of_le hx inf_le_right
  have h1 := (hfu (_, eta) hetaJ hR).1
  have hW := f_positive W hX hetaq
  choose e1 e2 e3 e4 using coordinates_of_prefix _ _ F hfu hd hd.1.1 hX hR hetaJ $ h1 ▸ hW
  choose a1 a2 using activation_shears N W.activationTime_pos hw hs W.kappa F.axisDatum_contDiff x hetaJ
  have hf := f_logPullback N W.activationTime_pos hw hs W.kappa
  choose l1 l2 using stocks_logView_of_pullback N hw hs _ F.axisDatum_contDiff Q F x hetaJ (exp_pos _) rfl (fun h ↦ ⟨ite_eq_left h, ite_eq_left h⟩) hf $ U_logPullback N W.activationTime_pos hw hs _
  unfold logShearA logShearB
  dsimp
  erw [exp_add, exp_log h0, o1, o2, o3, stress_eq _ _ hW.ne', h1.trans $ hf x hetaJ, e1, e2, e3, e4, p1_eq_stock, p2_eq_stock, l1, l2, a1, a2]
  trivial
theorem modulated_terminal_stress (hx : x < outerWidth v) :
    let q := (eta, rightEdge W - x)
    logStress v.profiles F q =
      profileStress (normalization F W) F (shift F W) (eta, x) ∧
    logShearA v.profiles q = profileSpeed (normalization F W) F (shift F W) (eta, x) ∧ logShearB v.profiles q = 0 := by
  have hX := chart_positive W.radius_pos (tailEnd F - x, eta)
  choose _ h2 using lt_min_iff.1 hx
  have hr : exp (rightEdge W - x) = W * exp (tailEnd F - x) := by
    rw [rightEdge, exp_sub, exp_log $ activeRight_pos W, exp_sub, activeRight, mul_div_assoc]
  have hout := hr ▸ exp_log (lt_trans (repairPatch W).left_pos (repairPatch W).ordered) ▸ exp_strictMono (lt_sub_comm.1 h2)
  have hy : terminalStart F ≤ tailEnd F - x := by unfold terminalStart tailEnd
                                                  linarith
  have hend := lt_of_lt_of_le (terminalStart_after_endpoint F) hy
  have hp := chart_after_match W (p := (_, eta)) $ le_of_lt $ lt_trans (endpoint_pos F) hend
  have := ne_of_gt $ f_positive W hX hetaq
  have ht := forward_stresses_eq_profile F W.outgoing_specification W.heat hy hetaq
  simp [profilePoint, TerminalCone.edgeDistance] at ht
  choose t1 t2 t3 using ht
  choose o1 o2 o3 using stress_outside v hX hetaq $ .inr hout
  unfold logShearA logShearB
  dsimp
  erw [hr, o1, o2, o3, stress_eq _ _ this]
  simp only [log_shears hp hetaq, t3]
  rw [radialB_after_endpoint F _ _ hend, profileStress, ← t1, ← t2]
  simp only [forwardTheta, forwardAxial, HeatSwitchCone.stressScale, ← (log_fields hp hetaq).2.1, Profiles.E, chart, Prod.smul_mk, smul_eq_mul, CoordinateAlgebra.L, L] at *
  grind
theorem left_shears :
    let N := W.referenceInput
    let L := refLog N W.referenceWidth
    logShearA v.profiles (eta, leftEdge W) = referenceP1 L (0, eta) ∧
    logShearB v.profiles (eta, leftEdge W) = referenceP2 N.endpoint L (refAxial N W.referenceWidth) (0, eta) := by
  simpa [actualP1_eq _ _ (refLog_smooth _ W.referenceWidth_pos W.referenceWidth_small) 0 $ original_interval_interior hetaq, actualP2_eq _ _ (refAxial_smooth _ W.referenceWidth_pos W.referenceWidth_small) 0 $ original_interval_interior hetaq, damping, activation_zero W.activationTime_pos, activatedAngular, controlled, primitive] using (act_coordinates v hetaq $ innerWidth_pos v).2
theorem right_shears :
    logShearA v.profiles (eta, rightEdge W) = profileSpeed (normalization F W) F (shift F W) (eta, 0) ∧
    logShearB v.profiles (eta, rightEdge W) = 0 := by
  simpa using (modulated_terminal_stress v hetaq $ outerWidth_pos v).2
end
theorem stress_zero_after {p} (hX : activeRight W ≤ p.1)
    (hetaq : p.2 ∈ uIcc1) : stress v.profiles F p = 0 := by
  have hl := sub_nonpos.mpr $ log_le_log (activeRight_pos W) hX
  convert (modulated_terminal_stress v hetaq $ lt_of_le_of_lt hl $ outerWidth_pos v).1 using 1
  simp [rightEdge, exp_log $ lt_of_lt_of_le (activeRight_pos W) hX]
  simp [edge_of_nonpos 4 hl]
theorem logStress_zero_before (hy : y ≤ leftEdge W) (hetaq : eta ∈ uIcc1) : logStress v.profiles F (eta, y) = 0 := by
  have hx := sub_nonpos.mpr hy
  choose _ _ _ _ hz using actualDirection W
  convert (act_coordinates v hetaq $ lt_of_le_of_lt hx $ innerWidth_pos v).1.trans $ hz _ W.activationTime_pos _ _ _ hx hetaq using 3
  ring
open Prod
theorem outer_direction_positive :
    ∃ G : EdgeFactor uIcc1 4
        $ rightChart (rightEdge W) $ logStress v.profiles F,
      (∀ eta ∈ uIcc1, G.coefficient (eta, 0) ≠ 0) ∧
      ∀ eta ∈ uIcc1, ∃ k > (0:ℝ), G.coefficient (eta, 0) = k • (logShearA v.profiles (eta, rightEdge W), logShearB v.profiles (eta, rightEdge W)) := by
  have hC := normalization_pos F W.radius_pos
  refine ⟨⟨_, 3, _, outerWidth_pos v, univ, isOpen_univ, subset_univ _,
    (profileStressFactor_contDiff ..).contDiffOn,
    fun eta heta x _ hx ↦ (modulated_terminal_stress v heta hx).1.trans $ profileStress_factorization ..⟩,
    fun _ h he ↦ ne_of_gt (profileAngularFactor_zero_pos hC _ _ h) $ congrArg fst he, ?_⟩
  intro eta heta
  have := profileSpeed_zero_gt_two hC F (shift F W) heta
  refine ⟨_, div_pos (profileAngularFactor_zero_pos hC F (shift F W) heta) $ by linarith, ?_⟩
  ext
  all_goals simp [profileStressFactor, right_shears v heta]
  field_simp
variable (hcone : FullTrueCone v)
include hcone
theorem logStress_ne_zero (hetaq : eta ∈ uIcc1) (hy : y ∈ Ioo (leftEdge W) (rightEdge W)) :
    logStress v.profiles F (eta, y) ≠ 0 := by
  have hl : activeLeft W < (exp y, eta).1 := (log_lt_iff_lt_exp $ activeLeft_pos W).mp hy.1
  have hx := lt_trans (activeLeft_pos W) hl
  have hf := ne_of_gt $ v.positive_f hx hetaq
  have hs := modulated_shears_eq (d.domain_nonnegative hx.le $ d.parameters_contains hetaq) hx hf
  choose c1 c2 c3 using hcone _ hl ((lt_log_iff_exp_lt $ activeRight_pos W).mp hy.2) hetaq
  intro hz
  simp [← hs.1, ← hs.2, hf, sub_eq_zero] at hz
  have hlt := ((true_cone_iff c2).mp c3).1
  simp [hz] at hlt
  field_simp at hlt
  linarith
theorem inner_direction_positive :
    ∃ G : EdgeFactor uIcc1 (W.activationTime ^ 2)
        $ leftChart (leftEdge W) $ logStress v.profiles F,
      (∀ eta ∈ uIcc1, G.coefficient (eta, 0) ≠ 0) ∧
      ∀ eta ∈ uIcc1, ∃ k > (0:ℝ), G.coefficient (eta, 0) = k • (logShearA v.profiles (eta, leftEdge W), logShearB v.profiles (eta, leftEdge W)) := by
  choose D hD hedge hfactor _ using actualDirection W
  choose τ α M ht _ ha2 _ hb using natural_reference_bounds W.scale_pos W.axis.natural W.referenceWidth_pos W.referenceWidth_small
  set T := W.activationTime
  have hT := W.activationTime_pos
  have key x η (hx : 0 < x) hxd h := let e := mul_div_cancel₀ x hT.ne'
    (act_coordinates v h hxd).1.trans $ e ▸ hfactor _ hT _ (x / T) η (e.symm ▸ ⟨le_of_lt hx, le_of_lt $ lt_of_lt_of_le hxd inf_le_left⟩) h
  have hk := div_pos (sub_pos.2 $ W.controls.kappa_le_one.lt_of_ne fun hnot ↦ by
    choose x hx h using exists_between $ lt_min (innerWidth_pos v) $ sub_pos.mpr $ edges_ordered W
    choose hxi h2 using lt_min_iff.1 h
    have := key x 0 hx hxi $ by norm_num
    simp [hnot, activation] at this
    exact logStress_ne_zero v hcone (by norm_num) ⟨by linarith, by linarith⟩ this) $ stepDenominator_pos T 0
  refine ⟨⟨fun q ↦ ((1-W.kappa) / stepDenominator T q.2) • D ((W.kappa,T),(q.2/T,q.1)), 0, _, innerWidth_pos v, _, parameterInterval_open.preimage continuous_fst, fun q hq ↦ original_interval_interior hq.1,
    (contDiffOn_const.div ((stepDenominator_smooth _).comp_contDiffOn contDiffOn_snd)
      fun _ _ ↦ ne_of_gt $ stepDenominator_pos _ _).smul $ hD.comp (by fun_prop) fun q hq ↦ ⟨trivial,trivial,hq⟩,
    fun η hetaq2 x hx hxd ↦ (key x η hx hxd hetaq2).trans $ by
      rw [show activation 1 W.kappa (x/T) = activation T W.kappa x by simp [activation], activation_flat_form hT]
      ext
      all_goals
        simp
        ring⟩, ?_, ?_⟩
  · intro η heta
    simp [hedge, hk.ne']
    exact fun h ↦ absurd h $ ne_of_gt $ lt_of_lt_of_le ha2 (hb 0 ⟨le_rfl,ht.le⟩ η heta).1
  intro η heta
  refine ⟨_, mul_pos hk $ exp_pos $ refLog W.referenceInput W.referenceWidth (0,η), ?_⟩
  simp [left_shears v heta, hedge, mul_smul]
theorem weighted_bounds :
    (∃ m > 0, ∀ p ∈ uIcc1, ∀ y ∈ Ioo (leftEdge W) (rightEdge W),
      m * weight (W.activationTime ^ 2) (leftEdge W) (rightEdge W) y ≤
        ‖logStress v.profiles F (p,y)‖) ∧
    RadialJets uIcc1 (W.activationTime ^ 2) (leftEdge W) (rightEdge W) (stress v.profiles F) := by
  obtain ⟨FL, hFL, -⟩ := inner_direction_positive v hcone
  obtain ⟨FR, hFR, -⟩ := outer_direction_positive v
  have hc := sq_pos_of_pos W.activationTime_pos
  have hT := logStress_smooth v.profiles F
  refine ⟨?_,
    radialPullback_jets isCompact_Icc (uniqueDiffOn_Icc $ by norm_num) (edges_ordered W) hc (logStressDomain_open _ _) hT (fun _ hp ↦ logStress_mem v hp.1) FL FR⟩
  choose dl ml hdl _ hml _ hl using FL.collar isCompact_Icc hFL
  choose dr mr hdr _ hmr _ hr using FR.collar isCompact_Icc hFR
  choose mm hmm hmb using (isCompact_Icc.prod (isCompact_Icc : IsCompact $ Icc (leftEdge W+dl) $ rightEdge W-dr)).exists_forall_le'
    (hT.continuousOn.mono fun _ hp ↦ logStress_mem v hp.1).norm fun ⟨p,y⟩ ⟨hp,hy⟩ ↦ norm_pos_iff.mpr $ logStress_ne_zero v hcone hp ⟨by grind,by grind⟩
  use ml ⊓ mr ⊓ mm, by positivity
  intro p hp y hy
  have h1 := mul_le_of_le_one_right (edge_nonneg (W.activationTime ^ 2) $ y-leftEdge W) $ edge_le_one four_pos.le $ rightEdge W-y
  by_cases hleft : y-leftEdge W ≤ dl
  exact le_trans (mul_le_mul_of_nonneg (le_trans inf_le_left inf_le_left) h1 (by positivity) $ edge_nonneg ..) $ by simpa using hl p hp _ (sub_pos.mpr hy.1) hleft
  by_cases hright : rightEdge W-y ≤ dr
  exact le_trans (mul_le_mul_of_nonneg (le_trans inf_le_left inf_le_right) (mul_le_of_le_one_left (edge_nonneg _ _) $ edge_le_one hc.le _) (by positivity) $ edge_nonneg ..) $ by simpa using hr p hp _ (sub_pos.mpr hy.2) hright
  exact le_trans (mul_le_of_le_one_right (by positivity) $ le_trans h1 $ edge_le_one hc.le _)
      $ le_trans inf_le_right $ hmb _ ⟨hp, by grind⟩
end LeadingStressWeights
end NavierStokes
end
