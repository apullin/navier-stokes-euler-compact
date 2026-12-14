import NavierStokes.FuturePressureBounds

/-!
# The outgoing entrance cone

Entrance-cone algebra and its uniform gap, the history fields of the outgoing profile, and the
angular/axial lag margins and thresholds that place the outgoing profile inside the cone.
-/

noncomputable section
namespace NavierStokes
open scoped ContDiff
open MeasureTheory Set Real OutgoingSchedule OutgoingTail SchedulePressure StressAlgebra UniformAngularReset TailData Parameters
-- === NavierStokes.ConeAlgebra ===
namespace ConeAlgebra
variable {P J v : ℝ}
def coneBound P J :=
  P + J ^ 2 / 4 - abs J * sqrt ((P - 2) / 2 + J ^ 2 / 16)
section
variable (hP : 2 < P)
include hP
theorem coneBound_root J :
    ∃ r ≥ 0, r ^ 2 = J ^ 2 * ((P - 2) / 2 + J ^ 2 / 16) ∧ coneBound P J = P + J ^ 2 / 4 - r :=
  ⟨_, by positivity, by rw [mul_pow, sq_abs, sq_sqrt $ by positivity], rfl⟩
theorem coneBound_gt_two : 2 < coneBound P J := by
  choose r h using coneBound_root hP J
  nlinarith
end
theorem true_cone_iff (hv : 2 < v) :
    (2 < P ∧ v < coneBound P J) ↔
      (v < P ∧ (v - 2) * J ^ 2 < 2 * (P - v) ^ 2) := by
  constructor
  all_goals intro h
            choose r h' using coneBound_root (by linarith : 2 < P) J
            constructor
            all_goals nlinarith

theorem finite_amplitude_cone {c j v p} (hp : 0 < p)
    (hP : 2 < p * c) (hvP : v < p * c)
    (hscale : 4 * c * v < p * (2 * c ^ 2 - (v - 2) * j ^ 2)) :
    v < coneBound (p * c) (p * j) :=
  if hv : 2 < v then ((true_cone_iff hv).mpr ⟨hvP, by nlinarith⟩).2 else lt_of_le_of_lt (le_of_not_gt hv) $ coneBound_gt_two hP
end ConeAlgebra
-- === NavierStokes.UniformCone ===
namespace UniformCone
open ConeAlgebra
theorem continuous_coneBound : Continuous (fun z : ℝ × ℝ × ℝ ↦ coneBound z.1 z.2.1) := by
  unfold coneBound
  fun_prop
variable {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
include hK
theorem compact_normalized_cone_gap (hc : ContinuousOn c K) (hj : ContinuousOn j K) (hv : ContinuousOn v K) (hcpos : ∀ x ∈ K, 0 < c x ∧ 0 < 2 * c x ^ 2 - (v x - 2) * j x ^ 2) :
    ∃ η p0, 0 < η ∧ 0 ≤ p0 ∧ ∀ p, p0 < p → ∀ x ∈ K,
      2 + η < p * c x ∧ v x + η < coneBound (p * c x) (p * j x) := by
  choose η heta he using hK.exists_forall_le' (by fun_prop (disch := intros
                                                                     positivity)) fun x hx ↦ div_pos (hcpos x hx).2 $ add_pos_of_nonneg_of_pos (sq_nonneg $ j x) one_pos
  choose T hT using hK.bddAbove_image $ show ContinuousOn (fun x ↦ (2 ⊔ v x + η) / c x ⊔ 4 * c x * (v x + η) / η) K by fun_prop (disch := grind)
  use η, abs T, heta, abs_nonneg T
  intro p hp x hx
  have := lt_of_le_of_lt (hT $ mem_image_of_mem _ hx) $ lt_of_le_of_lt (le_abs_self T) hp
  simp [div_lt_iff₀, (hcpos x hx).1, heta, ← max_add_add_right] at this
  use by linarith
  have := lt_of_le_of_lt (abs_nonneg T) hp
  apply finite_amplitude_cone this
  all_goals nlinarith [(le_div_iff₀ $ by positivity).mp $ he x hx]
end UniformCone
-- === NavierStokes.OutgoingHistories ===
namespace OutgoingHistories
open ProfileHistories SlowBorelBase
variable {y : ℝ} {initial : Rfn} {d : TailData} {K : ℝ}
abbrev Field := Point → ℝ
abbrev dY := radialPartial
abbrev dEta := parameterPartial
section
variable {f : Field} (hf : ContDiff ℝ ∞ f) (p : Point)
include hf
theorem dY_hasDerivAt :
    HasDerivAt (fun y ↦ f (y, p.2)) (dY f p) p.1 :=
  radial_deriv hf.contDiffAt
theorem dEta_hasDerivAt :
    HasDerivAt (fun eta ↦ f (p.1, eta)) (dEta f p) p.2 :=
  parameter_deriv hf.contDiffAt
theorem dY_eq_deriv :
    dY f p = deriv (fun y ↦ f (y, p.2)) p.1 := (dY_hasDerivAt hf p).deriv.symm
theorem dEta_eq_deriv :
    dEta f p = deriv (fun eta ↦ f (p.1, eta)) p.2 := (dEta_hasDerivAt hf p).deriv.symm
theorem dY_smooth : Sm $ dY f :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const
@[fun_prop] theorem dEta_smooth : ContDiff ℝ ∞ (dEta f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const
end
def history (initial : Rfn) (f : Field) (p : Point) :=
  initial p.2 + primitive f p
theorem prefix_hasDerivAt (hf : Sm f) :
    HasDerivAt (fun y ↦ history initial f (y, p.2)) (f p) p.1 := (primitive_hasDerivAt hf.continuous.curry_left p.1).const_add
      $ initial p.2
section
variable {f : Field} (hi : Sm initial) (hf : Sm f) (p : Point)
include hi hf
theorem prefix_smooth :
    Sm $ history initial f :=
  (hi.comp contDiff_snd).add $ primitive_smooth hf
theorem dEta_prefix_hasDerivAt :
    HasDerivAt (fun y ↦ dEta (history initial f) (y, p.2)) (dEta f p) p.1 := by
  convert! (primitive_hasDerivAt (D := globalRadialDomain) (dEta_smooth hf).contDiffOn $ mem_univ p).const_add $ deriv initial p.2 using 2
  rw [← parameterPartial_primitive (D := globalRadialDomain) hf.contDiffOn $ mem_univ _]
  exact (dEta_hasDerivAt (prefix_smooth hi hf) _).unique $ (hi.diff p.2).hasDerivAt.add $ dEta_hasDerivAt (primitive_smooth hf) _
end
def X (p : Point) := exp p.1
theorem X_pos p : X p ≠ 0 := exp_ne_zero _
theorem X_smooth : Sm X := contDiff_fst.exp
theorem dEta_X_history (hi : Sm initial) (hg : Sm g) p :
    HasDerivAt (fun y ↦ dEta (history initial fun q ↦ X q * g q) (y, p.2)) (X p * dEta g p) p.1 := by
  simpa [dEta_eq_deriv, hg, contDiff_fst.exp.mul hg, X] using dEta_prefix_hasDerivAt hi (X_smooth.mul hg) p
variable (XR : ℝ) (w : ResetWitness d K) (Amp : Rfn) (eta : ℝ) (p : Point)
def E := correctedAngular d w.coefficients
def initialM := 4 * eta
theorem initialM_smooth : Sm initialM := contDiff_const.mul contDiff_id
theorem history_eq (hf : Sm f) (h : IntegrableOn (f ⟨·, z⟩) (Iic 0) ∧ (∫ y in Iic 0, f (y, z)) = initial z) y :
    history initial f (y, z) = ∫ t in Iic y, f (t, z) := by
  rw [eq_add_of_sub_eq' $ intervalIntegral.integral_Iic_sub_Iic h.1 $ (h.1.union hf.continuous.curry_left.integrableOn_Ioc).mono_set Iic_subset_Iic_union_Ioc, h.2]
  rfl
section
variable (d)
def U := axial d Amp
def massWeight := X p * U d Amp p
def initialI := 5 / 8 * d.P * shape eta
def initialJ := 5 / 2 * d.P * eta * shape eta
def initialS :=
  16 * eta ^ 2 - 5 / 12 * d.P ^ 2 * shape eta ^ 2
def initialPi :=
  axisPressure d eta + 5 / 2 * d.P ^ 2 * shape eta ^ 2
theorem exponential_past a b a' b' (he : ∀ y ≤ 0, a * exp (b * y) - a' * exp (b' * y) = f y)
    (hc : a / b - a' / b' = c := by simp [initialI, initialJ, initialS, initialPi]; all_goals ring) (hb : 0 < b ∧ 0 < b' := by norm_num) :
    IntegrableOn f (Iic 0) ∧ (∫ t in Iic 0, f t) = c := by
  have h := (integrableOn_exp_mul_Iic hb.1 0).const_mul a
  have h' := (integrableOn_exp_mul_Iic hb.2 0).const_mul a'
  use IntegrableOn.congr_fun (h.sub h') he measurableSet_Iic
  simp [← hc, ← setIntegral_congr_fun measurableSet_Iic he, integral_sub h h', integral_const_mul, integral_exp_mul_Iic, hb]
  ring
def M := history initialM $ massWeight d Amp
def XW :=
  X p - 2 * axialExponent d.h * p.2 * M d Amp p - coordinateFactor p.2 * dEta (M d Amp) p
def W := XW d Amp p / X p
def Ubar := M d Amp p / X p
theorem initialJ_smooth : Sm $ initialJ d :=
  (contDiff_const.mul contDiff_id).mul shape_contDiff
theorem initialS_smooth : Sm $ initialS d := by
  have := shape_contDiff
  unfold initialS Sm at *
  fun_prop
theorem U_ideal (hy : y ≤ 0) :
    U d Amp (y, eta) = 4 * eta := axial_ideal hy
theorem M_eq_massMoment y eta :
    M d Amp (y, eta) = massMoment d Amp eta y := rfl
variable {Amp : ℝ → ℝ} (ha : Sm Amp)
include ha
theorem U_smooth : Sm $ U d Amp := axial_contDiff _ ha
theorem M_smooth :
    Sm $ M d Amp := prefix_smooth initialM_smooth $ X_smooth.mul $ U_smooth d ha
theorem M_eq_integral y eta :
    M d Amp (y, eta) = ∫ t in Iic y, exp t * U d Amp (t, eta) :=
  history_eq (X_smooth.mul $ U_smooth d ha) (exponential_past (initialM eta) 1 0 1 fun y hy ↦ by grind [U_ideal, X, initialM]) y
end
def H := exp (p.1 / 2) * E w p
def angularWeight := X p * H w p
def transportWeight :=
  X p * (U d Amp p * H w p)
def energyDensity :=
  U d Amp p ^ 2 - E w p ^ 2 / 2
def energyWeight :=
  X p * energyDensity w Amp p
def pressureWeight := E w p ^ 2 / 2
def I := history (initialI d) $ angularWeight w
def J := history (initialJ d) $ transportWeight w Amp
def S := history (initialS d) $ energyWeight w Amp
def Pi := history (initialPi d) $ pressureWeight w
section
theorem E_smooth : Sm $ E w :=
  correctedAngular_contDiff _ w.smooth
theorem E_pos : 0 < E w p := w.positive p
theorem H_smooth : Sm $ H w :=
  (contDiff_fst.div_const 2).exp.mul $ E_smooth w
theorem H_pos : 0 < H w p :=
  mul_pos (exp_pos _) $ E_pos w p
theorem angularWeight_eq :
    angularWeight w p = exp (3 * p.1 / 2) * E w p := by
  unfold angularWeight X H
  rw [← mul_assoc, ← exp_add]
  ring_nf
theorem angularWeight_smooth : Sm $ angularWeight w :=
  X_smooth.mul $ H_smooth w
theorem pressureWeight_smooth : Sm $ pressureWeight w :=
  ((E_smooth w).pow 2).div_const 2
theorem I_smooth : Sm $ I w :=
  prefix_smooth (contDiff_const.mul shape_contDiff) $ angularWeight_smooth w
theorem Pi_smooth : Sm $ Pi w :=
  prefix_smooth ((axisPressure_contDiff d).add $ contDiff_const.mul $ shape_contDiff.pow 2) $ pressureWeight_smooth w
theorem I_hasDerivAt :
    HasDerivAt (fun y ↦ I w (y, p.2)) (X p * H w p) p.1 :=
  prefix_hasDerivAt $ angularWeight_smooth w
def angularSource :=
  -W d Amp p * dY (H w) p - h d * (1 - 2 * p.2 * U d Amp p) * H w p -
    (axialExponent d.h * p.2 + coordinateFactor p.2 * U d Amp p) * dEta (H w) p
def Sq := angularSource w Amp p / H w p
def angularStock :=
  -(XW d Amp p * H w p) + (1 - h d) * I w p - axialExponent d.h * p.2 * dEta (I w) p -
    coordinateFactor p.2 * dEta (J w Amp) p + 2 * (h d - axialExponent d.h) * p.2 * J w Amp p
def axialStock :=
  -(XW d Amp p * U d Amp p) + axialExponent d.h * (M d Amp p - p.2 * dEta (M d Amp) p) +
    4 * h d * p.2 * S w Amp p - coordinateFactor p.2 * dEta (S w Amp) p +
      X p * (4 * velocityExponent d.h * p.2 * Pi w p - coordinateFactor p.2 * dEta (Pi w) p)
def Qs :=
  angularStock w Amp p / (X p * H w p)
def Ns := axialStock w Amp p / X p
theorem E_before (hy : y ≤ d.endpoint) :
    E w (y, eta) = angular d.P d.dropLength d.lam (y, eta) := by
  unfold E
  grind [correctedAngular_unchanged, last_four_after_flatten, flattenEnd_gt_core, finalAngular_before]
theorem E_ideal (hy : y ≤ 0) :
    E w (y, eta) = d.P * shape eta * exp (y / 10) := by
  grind [E_before, angular_ideal, endpoint_pos, dropLength_pos]
theorem angular_past :
    IntegrableOn (fun y ↦ angularWeight w (y, eta)) (Iic 0) ∧
      (∫ y in Iic 0, angularWeight w (y, eta)) = initialI d eta :=
  exponential_past (P d * shape eta) (8 / 5) 0 1 fun y hy ↦ by
    rw [angularWeight_eq, E_ideal w eta hy, mul_left_comm, ← exp_add]
    ring_nf
theorem energy_past :
    IntegrableOn (fun y ↦ energyWeight w Amp (y, eta)) (Iic 0) ∧
      (∫ y in Iic 0, energyWeight w Amp (y, eta)) = initialS d eta :=
  exponential_past (16 * eta ^ 2) 1 (P d ^ 2 * shape eta ^ 2 / 2) (1 + 1 / 10 + 1 / 10) fun y hy ↦ by
    unfold energyWeight energyDensity X
    simp [U_ideal, E_ideal, hy, add_mul, exp_add]
    ring_nf
variable {Amp : Rfn} (ha : Sm Amp) (p : Point)
include ha
theorem transportWeight_smooth : Sm $ transportWeight w Amp :=
  X_smooth.mul $ (U_smooth d ha).mul $ H_smooth w
theorem energyDensity_smooth : Sm $ energyDensity w Amp :=
  ((U_smooth d ha).pow 2).sub $ ((E_smooth w).pow 2).div_const 2
theorem energyWeight_smooth : Sm $ energyWeight w Amp :=
  X_smooth.mul $ energyDensity_smooth w ha
theorem J_smooth :
    Sm $ J w Amp := prefix_smooth (initialJ_smooth d) $ transportWeight_smooth w ha
theorem S_smooth :
    Sm $ S w Amp := prefix_smooth (initialS_smooth d) $ energyWeight_smooth w ha
theorem S_hasDerivAt :
    HasDerivAt (fun y ↦ S w Amp (y, p.2)) (X p * energyDensity w Amp p) p.1 :=
  prefix_hasDerivAt $ energyWeight_smooth w ha
theorem Qs_smooth :
    Sm $ Qs w Amp := by
  have := M_smooth d ha
  have := H_smooth w
  have := I_smooth w
  have := J_smooth w ha
  clear ha
  unfold Qs angularStock XW X coordinateFactor Sm at *
  fun_prop (disch := simp [ne_of_gt, H_pos])
theorem Ns_smooth :
    Sm $ Ns w Amp := by
  have := U_smooth d ha
  have := M_smooth d ha
  have := S_smooth w ha
  have := Pi_smooth w
  clear ha
  unfold Ns axialStock XW X coordinateFactor Sm at *
  fun_prop (disch := simp)
theorem J_eq_integral y eta :
    J w Amp (y, eta) = ∫ t in Iic y, exp (3 * t / 2) * E w (t, eta) * U d Amp (t, eta) := by
  rw [J, history_eq (transportWeight_smooth w ha) (exponential_past (4 * eta * P d * shape eta) (1 + 1 / 2 + 1 / 10) 0 1 fun y hy ↦ by
    unfold transportWeight X H
    simp [U_ideal, E_ideal, hy, add_mul, exp_add]
    ring_nf) y]
  congr 1
  ext t
  rw [← angularWeight_eq w (t, eta)]
  unfold transportWeight angularWeight
  ring
theorem S_eq_integral y eta :
    S w Amp (y, eta) = ∫ t in Iic y, exp t * (U d Amp (t, eta) ^ 2 - E w (t, eta) ^ 2 / 2) :=
  history_eq (energyWeight_smooth w ha) (energy_past w Amp eta) y
variable (d)
theorem Ubar_smooth :
    Sm $ Ubar d Amp := (M_smooth d ha).div X_smooth X_pos
theorem Ubar_parameter :
    dEta (Ubar d Amp) p = dEta (M d Amp) p / X p := by simp [dEta_eq_deriv, Ubar_smooth, M_smooth, ha, Ubar, X]
theorem W_formula :
    W d Amp p = 1 - 2 * axialExponent d.h * p.2 * Ubar d Amp p -
      coordinateFactor p.2 * dEta (Ubar d Amp) p := by
  rw [Ubar_parameter d ha]
  unfold W XW Ubar X
  field_simp
end
theorem Qs_integrated :
    Qs w Amp p = -W d Amp p +
      ((1 - h d) * I w p - axialExponent d.h * p.2 * dEta (I w) p -
        coordinateFactor p.2 * dEta (J w Amp) p +
          2 * (h d - axialExponent d.h) * p.2 * J w Amp p) / (X p * H w p) := by
  unfold Qs angularStock W
  grind [H_pos]
theorem Ns_integrated :
    Ns w Amp p = -W d Amp p * U d Amp p +
      axialExponent d.h * (M d Amp p - p.2 * dEta (M d Amp) p) / X p +
        (4 * h d * p.2 * S w Amp p - coordinateFactor p.2 * dEta (S w Amp) p) / X p +
          4 * velocityExponent d.h * p.2 * Pi w p - coordinateFactor p.2 * dEta (Pi w) p := by
  unfold Ns axialStock W X
  field_simp
  ring
theorem Qs_hasDerivAt {Amp}
    (ha : Sm Amp) p :
    HasDerivAt (fun y ↦ Qs w Amp (y, p.2))
      (Sq w Amp p - (1 + dY (H w) p / H w p) * Qs w Amp p) p.1 := by
  have hU := U_smooth d ha
  have hH := H_smooth w
  have := H_pos w p
  apply (((((((((hasDerivAt_exp _).fun_sub $ (prefix_hasDerivAt $ X_smooth.mul hU).const_mul $ _ * p.2).fun_sub $ (dEta_X_history initialM_smooth hU p).const_mul $ coordinateFactor p.2).fun_mul $ dY_hasDerivAt hH p).fun_neg.fun_add $ (I_hasDerivAt w p).const_mul _).fun_sub $ (dEta_X_history (contDiff_const.mul shape_contDiff) hH p).const_mul $ _ * p.2).fun_sub $ (dEta_X_history (initialJ_smooth d) (hU.mul hH) p).const_mul $ coordinateFactor p.2).fun_add $ (prefix_hasDerivAt $ transportWeight_smooth w ha).const_mul $ _ * p.2).fun_div ((hasDerivAt_exp _).fun_mul $ dY_hasDerivAt hH p) $ by positivity).congr_deriv
  rw [(dEta_hasDerivAt (hU.mul hH) p).unique $ (dEta_hasDerivAt hU p).mul $ dEta_hasDerivAt hH p]
  unfold Sq Qs angularSource angularStock W XW M I J massWeight angularWeight transportWeight X initialI
  field_simp
  ring
theorem Sq_formula :
    Sq w Amp p = -W d Amp p * (dY (H w) p / H w p) - h d * (1 - 2 * p.2 * U d Amp p) -
      (axialExponent d.h * p.2 + coordinateFactor p.2 * U d Amp p) * (dEta (E w) p / E w p) := by
  unfold Sq angularSource
  simp [dEta_eq_deriv, H_smooth, E_smooth, H]
  field_simp [ne_of_gt, E_pos]
@[simp] theorem history_zero initial f eta :
    history initial f (0, eta) = initial eta := by simp [history, primitive_at_axis]
@[simp] theorem M_zero d Amp eta :
    M d Amp (0, eta) = initialM eta := history_zero _ _ _
@[simp] theorem I_zero :
    I w (0, eta) = initialI d eta := history_zero _ _ _
@[simp] theorem J_zero :
    J w Amp (0, eta) = initialJ d eta := history_zero _ _ _
@[simp] theorem X_zero : X (0, eta) = 1 := exp_zero
@[simp] theorem H_zero : H w (0, eta) = d.P * shape eta := by
  simp [H, E_ideal]
section
variable (hy : d.endpoint ≤ y)
include hy
theorem U_after_endpoint : U d Amp (y, eta) = 0 :=
  axial_after_pulse hy
theorem M_after_endpoint : M d Amp (y, eta) = 0 :=
  massMoment_after_pulse _ _ _ hy
theorem J_after_endpoint : J w Amp (y, eta) = 0 := by
  rw [← mul_right_inj' $ sqrt_ne_zero'.2 two_pos, mul_zero, ← angularMoment_after_pulse _ Amp eta hy]
  unfold J history ProfileHistories.primitive
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  unfold initialJ
  ring
  congr 1
  ext t
  unfold transportWeight X H U
  grind [E_before, axial_after_pulse, exp_add t $ t / 2]
end
section
variable (d) {Amp : ℝ → ℝ} (ha : Sm Amp) (eta : ℝ) (hy : d.endpoint ≤ y)
include ha hy
theorem dEta_M_after_endpoint : dEta (M d Amp) (y, eta) = 0 := by
  simp [dEta_eq_deriv, M_smooth, ha, M_after_endpoint, hy]
theorem W_after_endpoint : W d Amp (y, eta) = 1 := by
  unfold W XW
  grind [M_after_endpoint, dEta_M_after_endpoint, X_pos]
variable {d}
theorem dEta_J_after_endpoint :
    dEta (J w Amp) (y, eta) = 0 := by
  simp [dEta_eq_deriv, J_smooth, ha, J_after_endpoint, hy]
theorem Ns_after_endpoint :
    Ns w Amp (y, eta) =
      (4 * h d * eta * S w Amp (y, eta) - coordinateFactor eta * dEta (S w Amp) (y, eta)) /
        exp y + 4 * velocityExponent d.h * eta * Pi w (y, eta) -
          coordinateFactor eta * dEta (Pi w) (y, eta) := by
  grind [Ns_integrated, U_after_endpoint, M_after_endpoint, dEta_M_after_endpoint, X]
end
theorem I_eq_integral y eta :
    I w (y, eta) = ∫ t in Iic y, exp (3 * t / 2) * E w (t, eta) := by
  simp [I, history_eq (angularWeight_smooth w) (angular_past w eta) y, angularWeight_eq]
theorem Pi_eq_past_integral y eta :
    Pi w (y, eta) = axisPressure d eta +
      ∫ t in Iic y, E w (t, eta) ^ 2 / 2 := by
  have := history_eq (initial := initialPi d - axisPressure d) (pressureWeight_smooth w) (exponential_past (P d ^ 2 * shape eta ^ 2 / 2) (1 / 5) 0 1 fun y hy ↦ by rw [pressureWeight, E_ideal w eta hy, mul_pow, ← exp_nat_mul]
                                                                                                                                                                   ring_nf) y
  simp [Pi, history, pressureWeight] at *
  linarith
theorem Pi_eq_future_integral y eta :
    Pi w (y, eta) = -(1 / 2) * ∫ t in Ioi y, E w (t, eta) ^ 2 := by
  have hi := FuturePressureBounds.corrected_square_integrable w eta
  rw [Pi_eq_past_integral, integral_div]
  unfold axisPressure E
  linarith [intervalIntegral.integral_Iic_add_Ioi (b := y) hi.integrableOn hi.integrableOn, integral_sub hi $ angular_square_integrable d eta, w.pressure_neutral eta]
def physicalX p := XR * X p
def p1 :=
  physicalX XR p * Qs w Amp p / (1 - 2 * h d * p.2 ^ 2)
theorem p1_dilation :
    p1 XR w Amp p = XR * p1 1 w Amp p := by
  unfold p1 physicalX
  ring
end OutgoingHistories
-- === NavierStokes.OutgoingEntranceCone ===
namespace OutgoingEntranceCone
open NaturalAxisData (D A d L)
open Filter intervalIntegral OutgoingHistories OutgoingPulseBounds FuturePressureBounds PulseAmplitude PressureDatum
variable {r b : Rfn} {K m : ℝ} (c : Parameters) (v : TailData)
def historyAverage b b0 y :=
  linearLag (fun _ ↦ 1) b b0 y
theorem historyAverage_formula :
    historyAverage b b0 y = (b0 + ∫ t in 0..y, exp t * b t) / exp y := by
  unfold historyAverage linearLag primitive
  simp [exp_neg]
  ring
theorem historyAverage_nonneg
    (hy : 0 ≤ y) (hb : ∀ t, 0 ≤ b t := by intro; apply sq_nonneg) (h0q2 : 0 ≤ b0 := by positivity) :
    0 ≤ historyAverage b b0 y :=
  mul_nonneg (exp_nonneg _) $ add_nonneg h0q2 $ integral_nonneg hy fun t _ ↦ by bound
section
variable (hbc : Continuous b)
include hbc
theorem historyAverage_le
    (h0q2 : b0 ≤ K) (hy : 0 ≤ y) (hb : ∀ t ∈ Icc 0 y, b t ≤ K) :
    historyAverage b b0 y ≤ K := by
  rw [historyAverage_formula]
  field_simp
  grw [integral_mono_on hy ((continuous_exp.fun_mul hbc).intervalIntegrable 0 y) (intervalIntegrable_exp.mul_const K) fun t ht ↦ by bound]
  simp
  linarith
theorem historyAverage_late {b0 a y}
    (hay : a ≤ y) (hb : ∀ t, a ≤ t → b t = 0) :
    historyAverage b b0 y = exp (-(y - a)) * historyAverage b b0 a := by
  rw [historyAverage_formula, integral_stops (continuous_exp.fun_mul hbc) hay fun t ht ↦ by simp_all, historyAverage_formula, exp_neg, exp_sub]
  field_simp
end
section
variable (h y η : ℝ)
def averagedDrop :=
  historyAverage (dropCoefficient c.m) 4
def averagedDropSquare :=
  historyAverage (dropCoefficient c.m · ^ 2) 16
theorem averagedDrop_early (hy : y ≤ 1) :
    averagedDrop c y = 4 := by
  rw [averagedDrop, historyAverage_formula, integral_congr fun t ht ↦ by rw [dropCoefficient_early _ $ by grind [mem_uIcc]]]
  simp
  field_simp
  ring
theorem averagedDrop_bounds {y} (hy : 0 ≤ y) :
    0 ≤ averagedDrop c y ∧ averagedDrop c y ≤ 4 := ⟨historyAverage_nonneg hy fun t ↦ (dropCoefficient_bounds _ t).1,
    historyAverage_le (dropCoefficient_contDiff c.m_pos).continuous le_rfl hy
      fun t _ ↦ (dropCoefficient_bounds _ t).2⟩
def shapeGradient := 2 * η / (1 + η ^ 2)
theorem abs_shapeGradient_le : |shapeGradient η| ≤ 2 * abs η := by
  rw [shapeGradient, abs_div, abs_mul, abs_of_pos $ add_pos_of_pos_of_nonneg one_pos $ sq_nonneg η]
  norm_num
  bound
def dropSpeed m := 4 * stepBound / m
def transportW :=
  1 - L h η * averagedDrop c y
def angularRate :=
  1 + slope c.dropLength c.lam y
def angularSource h η y :=
  -slope c.dropLength c.lam y * transportW c h y η -
    h * (1 - 2 * dropCoefficient c.m y * η ^ 2) +
      (D h + d η * dropCoefficient c.m y) * η * shapeGradient η
def idealAngularSource :=
  3 / 5 * (4 * L h η - 1) - h * (1 - 8 * η ^ 2) +
    (D h + 4 * d η) * η * shapeGradient η
def idealAngularLag := idealAngularSource h η / (8 / 5)
def angularLag :=
  linearLag (angularRate c) (angularSource c h η) $ idealAngularLag h η
theorem angularRate_contDiff : Continuous $ angularRate c := by
  unfold angularRate OutgoingSchedule.slope
  fun_prop
theorem angularSource_contDiff :
    Continuous $ angularSource c h η := by
  have := dropCoefficient_contDiff c.m_pos
  unfold angularSource transportW OutgoingSchedule.slope averagedDrop historyAverage linearLag
  fun_prop
theorem angularSource_ideal {y} (hy : y ≤ 0) :
    angularSource c h η y = idealAngularSource h η := by
  unfold angularSource transportW idealAngularSource
  grind [slope_ideal, averagedDrop_early, dropCoefficient_early, dropLength_pos]
theorem angularRate_bounds :
    9 / 10 ≤ angularRate c y ∧ angularRate c y ≤ 8 / 5 := by
  grind [angularRate, slope_bounds, lam_lt]
theorem slope_nonneg_before_dropEnd
    (hy : y ≤ dropLength c + 1 := by grind [dropLength_pos, interior_Icc]) : 0 ≤ slope c.dropLength c.lam y := by
  simp [OutgoingSchedule.slope, sigma_zero, hy, sigma_le_one]
theorem slope_nonpos_after_first_ramp
    (hy : 1 ≤ y := by grind) : 1 + slope c.dropLength c.lam y ≤ 1 := by
  simp [OutgoingSchedule.slope, sigma_one hy, lam_pos c, sigma_nonneg]
def geometricAxialLag :=
  -transportW c h y η * dropCoefficient c.m y * η +
    (4 * h * η ^ 3 - 2 * d η * η) * averagedDropSquare c y
section
variable {h y η} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 100) (hy : 0 ≤ y) (hetaq2 : abs η ≤ 1)
include hetaq2
theorem parameter_square_le_one : η ^ 2 ≤ 1 := by simp_all
theorem eta_shapeGradient_bounds :
    η ^ 2 ≤ η * shapeGradient η ∧ η * shapeGradient η ≤ 1 := by
  unfold shapeGradient
  constructor
  all_goals field_simp
            nlinarith [parameter_square_le_one hetaq2]
theorem d_mem_Icc : 0 ≤ d η ∧ d η ≤ 1 := by
  simp [d, parameter_square_le_one hetaq2, sq_nonneg]
theorem shape_interval : 1 / 2 ≤ shape η ∧ shape η ≤ 1 :=
  ⟨by unfold shape
      field_simp
      linarith [parameter_square_le_one hetaq2], shape_le_one η⟩
include hh hh1
theorem natural_L_bounds :
    49 / 50 ≤ L h η ∧ L h η ≤ 1 := by
  unfold L
  constructor
  all_goals nlinarith [parameter_square_le_one hetaq2]
theorem idealAngularLag_lower : 1 ≤ idealAngularLag h η := by
  unfold idealAngularLag idealAngularSource D
  nlinarith [natural_L_bounds hh hh1 hetaq2, eta_shapeGradient_bounds hetaq2, d_mem_Icc hetaq2]
omit hetaq2 in
theorem transportW_second_ramp (hy : dropLength c + 1 ≤ y) (hetaq2 : abs η ≤ 1) :
    1 / 2 ≤ transportW c h y η := by
  unfold transportW
  nlinarith [natural_L_bounds hh hh1 hetaq2, show averagedDrop c y ≤ 1 / 2 by
    unfold dropLength at hy
    rw [averagedDrop, historyAverage_late (dropCoefficient_contDiff c.m_pos).continuous (by linarith) fun _ ↦ dropCoefficient_late c.m_pos, ← averagedDrop, exp_neg]
    field_simp
    linarith [add_one_le_exp $ y - exp c.m, averagedDrop_bounds c $ exp_nonneg c.m]]
include hy
theorem transportW_bounds : -3 ≤ transportW c h y η ∧ transportW c h y η ≤ 1 := by
  unfold transportW
  constructor
  all_goals nlinarith [natural_L_bounds hh hh1 hetaq2, averagedDrop_bounds c hy]
theorem geometricAxialLag_bound :
    |geometricAxialLag c h y η| ≤ 64 * abs η := by
  set Z := 4 * h * η ^ 2 - 2 * d η
  rw [show geometricAxialLag c h y η = (-transportW c h y η * dropCoefficient c.m y + Z * averagedDropSquare c y) * η by
    unfold geometricAxialLag
    ring, abs_mul]
  gcongr
  rw [abs_le]
  constructor
  all_goals nlinarith [dropCoefficient_bounds c.m y, transportW_bounds c hh hh1 hy hetaq2, show 0 ≤ averagedDropSquare c y ∧ averagedDropSquare c y ≤ 16 from ⟨historyAverage_nonneg hy, historyAverage_le ((dropCoefficient_contDiff c.m_pos).continuous.fun_pow 2) le_rfl hy fun t _ ↦ by nlinarith [dropCoefficient_bounds c.m t]⟩, show -3 ≤ Z ∧ Z ≤ 3 by
              constructor
              all_goals nlinarith [parameter_square_le_one hetaq2, d_mem_Icc hetaq2]]
end
section
variable (hr : Continuous r)
include hr
theorem primitive_continuous_of_continuous :
    Continuous $ primitive r :=
  continuous_primitive hr.intervalIntegrable 0
theorem linearLag_lower_barrier (hb : Continuous b)
    (q0q β κ) {y} (hy : 0 ≤ y) (hq : β + κ ≤ q0q)
    (hsource : ∀ t ∈ Icc 0 y, r t * β ≤ b t) :
    β + κ * exp (-primitive r y) ≤ linearLag r b q0q y := by
  have hE := (primitive_continuous_of_continuous hr).rexp
  have hI := (hE.fun_mul $ hr.mul_const β).intervalIntegrable (μ := volume) 0 y
  have := integral_eq_sub_of_hasDerivAt (fun t _ ↦ by simpa [mul_assoc] using (primitive_hasDerivAt hr t).exp.mul_const β) hI ▸ integral_mono_on hy hI ((hE.fun_mul hb).intervalIntegrable 0 y) fun t ht ↦ by bound
  simp [primitive, linearLag, exp_neg] at *
  field_simp
  nlinarith
end
def coneFloor := exp (-3 / 5) / 4
theorem coneFloor_pos : 0 < coneFloor := by
  unfold coneFloor
  positivity
theorem angularLag_lower {h η y T} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 100) (hy : 0 ≤ y) (hyT : y ≤ T) (hetaq2 : abs η ≤ 1) (hhT : h ≤ exp (-(T + 3 / 5)) / 8) :
    coneFloor * (η ^ 2 + exp (-y)) ≤ angularLag c h η y := by
  have hc := angularRate_contDiff c
  have hi := hc.intervalIntegrable (μ := volume)
  have h1 := integral_mono_on_of_le_Ioo (le_min hy zero_le_one) (hi _ _) intervalIntegrable_const fun t _ ↦ (angularRate_bounds c t).2
  have h2 := integral_mono_on_of_le_Ioo (min_le_left y 1) (hi _ _) intervalIntegrable_const fun t ht ↦ slope_nonpos_after_first_ramp c t
  simp at h1 h2
  set q := exp (-3 / 5) * exp (-y) with hq
  unfold coneFloor angularLag
  nlinarith [show exp (-3 / 5) ≤ 1 by norm_num, show q ≤ exp (-primitive (angularRate c) y) ∧ exp (-(T + 3 / 5)) ≤ q by
    rw [hq, ← exp_add, primitive, ← integral_add_adjacent_intervals (hi _ $ min y 1) $ hi _ _]
    constructor
    all_goals gcongr
              grind, linearLag_lower_barrier hc
    (angularSource_contDiff c h η) _ _ _ hy (show η ^ 2 / 4 - 2 * h + 1 / 2 ≤ idealAngularLag h η by
        linarith [idealAngularLag_lower hh hh1 hetaq2, parameter_square_le_one hetaq2])
    fun y _ ↦ by
        choose hk hk' using dropCoefficient_bounds c.m y
        choose hs hs' using eta_shapeGradient_bounds hetaq2
        unfold angularSource D
        nlinarith [mul_nonneg hk $ sq_nonneg η, angularRate_bounds c y, mul_nonneg (mul_nonneg (d_mem_Icc hetaq2).1 hk) $ le_trans (sq_nonneg η) hs, show 0 ≤ -slope c.dropLength c.lam y * transportW c h y η by
          by_cases hy1 : y ≤ 1
          rw [transportW, averagedDrop_early c y hy1]
          nlinarith [natural_L_bounds hh hh1 hetaq2, slope_nonneg_before_dropEnd c y]
          by_cases hy2 : y ≤ dropLength c + 1
          simp [slope_drop (by linarith) hy2]
          nlinarith [slope_nonpos_after_first_ramp c y, transportW_second_ramp c hh hh1 (le_of_not_ge hy2) hetaq2]]]
def clockEnergy :=
  radialAmplitude c.P c.dropLength c.lam y ^ 2
def averagedClockEnergy :=
  historyAverage (clockEnergy c) $ 5 / 6 * P c ^ 2
def averagedEnergy :=
  shape η ^ 2 * averagedClockEnergy c y
theorem clockEnergy_contDiff : Continuous $ clockEnergy c :=
  radialAmplitude_contDiff.continuous.pow 2
def pressureClock :=
  5 / 2 * P c ^ 2 + 1 / 2 * primitive (clockEnergy c) y
theorem shape_hasDerivAt :
    HasDerivAt shape (-shapeGradient η * shape η) η :=
  (UniformAngularReset.shape_hasDerivAt η).congr_deriv $ by
    unfold shapeGradient
    ring
def geometricAxialSource :=
  -transportW c h y η * deriv (dropCoefficient c.m) y * η -
    A h * (1 - 2 * dropCoefficient c.m y * η ^ 2) * (dropCoefficient c.m y * η) -
      (D h + d η * dropCoefficient c.m y) * η * dropCoefficient c.m y
def entrancePressure :=
  axisPressure v η + shape η ^ 2 * pressureClock v y
def pressureGradient :=
  deriv (axisPressure v) η -
    2 * shapeGradient η * shape η ^ 2 * pressureClock v y
theorem entrancePressure_hasDerivAt_eta :
    deriv (entrancePressure v y) η = pressureGradient v y η :=
  (((axisPressure_contDiff v).diff η).hasDerivAt.add $ ((shape_hasDerivAt η).pow 2).mul_const _).deriv.trans $ by
    unfold pressureGradient
    ring
def pressureAxialLag :=
  -(2 * v.h * η + d η * shapeGradient η) * averagedEnergy v y η +
    4 * A v.h * η * entrancePressure v y η - d η * pressureGradient v y η
def axialLag :=
  geometricAxialLag v v.h y η + pressureAxialLag v y η
def pressureAxialSource :=
  -d η * pressureGradient v y η + 4 * A v.h * η * entrancePressure v y η +
    η * angular v.P v.dropLength v.lam (y, η) ^ 2
def axialSource :=
  geometricAxialSource v v.h y η + pressureAxialSource v y η
theorem axialLag_hasDerivAt :
    HasDerivAt (axialLag v · η) (axialSource v y η - axialLag v y η) y := by
  have hk := dropCoefficient_contDiff $ m_pos v
  have hc := clockEnergy_contDiff v
  have hp : HasDerivAt (pressureClock v) _ y := ((primitive_hasDerivAt hc y).const_mul _).const_add _
  convert! ((((((linearLag_hasDerivAt continuous_const hk.continuous _ y).const_mul _).const_sub 1).fun_neg.fun_mul (hk.diff y).hasDerivAt).mul_const _).fun_add $ (linearLag_hasDerivAt continuous_const (hk.pow 2).continuous _ y).const_mul _).add (((((linearLag_hasDerivAt continuous_const hc _ y).const_mul _).const_mul _).add $ ((hp.const_mul _).const_add _).const_mul _).sub $ ((hp.const_mul _).const_sub _).const_mul _) using 1
  unfold axialSource axialLag pressureAxialSource pressureAxialLag averagedEnergy angular clockEnergy geometricAxialSource geometricAxialLag transportW A D L d
  ring!
def pressureBound := 10 * envelopeConstant
theorem pressureBound_pos : 0 < pressureBound := by
  unfold pressureBound envelopeConstant
  positivity
def axialBound := 259 + 4 * pressureBound
def dropThreshold := 1 / 8 ⊓ coneFloor / (16 * axialBound)
end
def radialA y :=
  2 - 2 * slope c.dropLength c.lam y
def entranceTime m := exp m + 12
theorem holdStart_eq_entranceTime : holdStart c = entranceTime c.m := by
  unfold holdStart dropLength entranceTime
  ring
def energyEnvelope P T := P ^ 2 * exp (2 * T)
section
variable {y T η : ℝ} (hh1 : h v ≤ 1 / 100) (hy : 0 ≤ y) (hyT : y ≤ T) (hyend : y ≤ v.endpoint) (hetaq2 : abs η ≤ 1)
include hy
include hh1 hyend hetaq2 in
theorem actual_pressure_bounds :
    |4 * A v.h * η * entrancePressure v y η - d η * pressureGradient v y η| ≤ 4 * pressureBound * abs η * angular v.P v.dropLength v.lam (y, η) ^ 2 ∧ |pressureAxialLag v y η| ≤ 3 * abs η * averagedEnergy v y η + 4 * pressureBound * abs η * angular v.P v.dropLength v.lam (y, η) ^ 2 := by
  choose hd hd' using d_mem_Icc hetaq2
  have := h_pos v
  refine (fun h ↦ ⟨h, ?_⟩) ?_
  rw [← entrancePressure_hasDerivAt_eta, show entrancePressure v y = Pi v y from funext fun η ↦ by
    have hi := angular_square_integrable v η
    rw [Pi_increment v 0, integral_congr fun t ht ↦ show _ = clockEnergy v t * shape η ^ 2 by grind [finalAngular_before, angular, clockEnergy, mem_uIcc], intervalIntegral.integral_mul_const]
    unfold entrancePressure pressureClock primitive FuturePressureBounds.Pi axisPressure
    rw [← integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn, setIntegral_congr_fun measurableSet_Iic fun t ht ↦ show _ = P v ^ 2 * exp (1 / 5 * t) * shape η ^ 2 by
          grind [angular_square_factorization, clockWeight_ideal, shapeExponent_ideal, kernel_one, shape], MeasureTheory.integral_mul_const, ideal_prefix_mass]
    linarith, ← finalAngular_before v η hyend]
  unfold A
  grw [abs_sub, abs_mul, abs_mul, abs_mul $ d η, Pi_deriv_abs_le v hy hetaq2, abs_of_nonneg $ by positivity, FuturePressureBounds.Pi, abs_mul, abs_of_nonneg $ integral_nonneg fun _ ↦ sq_nonneg _, future_square_integral_le v hy hetaq2, abs_of_nonneg hd]
  norm_num
  unfold pressureBound
  nlinarith [mul_nonneg (mul_nonneg (abs_nonneg η) $ sq_nonneg $ finalAngular v (y, η)) envelopeConstant_pos.le]
  have hB0 : 0 ≤ averagedEnergy v y η := mul_nonneg (sq_nonneg _) $ historyAverage_nonneg hy
  grw [pressureAxialLag, add_sub_assoc, abs_add_le, abs_mul, abs_neg, abs_of_nonneg hB0]
  gcongr
  grw [abs_add_le, abs_mul, abs_mul, abs_mul, abs_shapeGradient_le, abs_of_pos this, abs_of_nonneg hd]
  norm_num
  nlinarith [abs_nonneg η]
include hyT
theorem clockEnergy_le_envelope :
    clockEnergy c y ≤ energyEnvelope c.P T := by
  have := P_pos c
  unfold clockEnergy energyEnvelope
  grw [(radialAmplitude_bounds c hy).2, hyT, mul_pow, ← exp_nat_mul]
  norm_num
  unfold radialAmplitude
  positivity
include hetaq2
theorem angular_lower_envelope :
    P c * exp (-T) / 2 ≤ angular c.P c.dropLength c.lam (y, η) := by
  have := P_pos c
  grw [angular, ← (shape_interval hetaq2).1, ← (radialAmplitude_bounds c hy).1, hyT]
  linarith
  unfold radialAmplitude
  positivity
include hh1 hyend in
theorem pressureAxialLag_le_envelope :
    |pressureAxialLag v y η| ≤ (3 + 4 * pressureBound) * abs η * energyEnvelope v.P T := by
  have h1 : shape η ^ 2 ≤ 1 := by nlinarith [shape_interval hetaq2]
  have := pressureBound_pos
  grw [(actual_pressure_bounds v hh1 hy hyend hetaq2).2, add_mul, add_mul]
  gcongr
  exact le_trans (mul_le_of_le_one_left (historyAverage_nonneg hy) h1) $ historyAverage_le (clockEnergy_contDiff _) (by unfold energyEnvelope
                                                                                                                        nlinarith [add_one_le_exp $ 2 * T]) hy fun t ht ↦ clockEnergy_le_envelope _ ht.1 $ le_trans ht.2 hyT
  grw [angular, mul_pow, h1, mul_one]
  exact clockEnergy_le_envelope v hy hyT
end
def entranceRatioBound P m :=
  (64 + (3 + 4 * pressureBound) * energyEnvelope P (entranceTime m)) /
    (P * exp (-entranceTime m) / 2 * (coneFloor * exp (-entranceTime m)))
theorem linearLag_eq_of_solution f {b} (hr : Continuous r) (hb : Continuous b) {q0q y} (hf0 : f 0 = q0q) (hf : ∀ t ∈ uIcc 0 y, HasDerivAt f (b t - r t * f t) t) :
    f y = linearLag r b q0q y := by
  have := integral_eq_sub_of_hasDerivAt (fun t ht ↦ ((primitive_hasDerivAt hr t).exp.mul $ hf t ht).congr_deriv $ by ring)
    $ ((primitive_continuous_of_continuous hr).rexp.fun_mul hb).intervalIntegrable 0 y
  simp [primitive, linearLag, exp_neg] at *
  field_simp
  linarith
section
variable {y : ℝ} {v : TailData} (w : ResetWitness v K) {Amp : ℝ → ℝ} (ha : Sm Amp) (hy : y ≤ v.pulseStart)
include ha hy
theorem canonical_Ubar_before η :
    M v Amp (y, η) = exp y * (averagedDrop v y * η) := by
  rw [M_eq_massMoment, massMoment, integral_congr fun t ht ↦ by rw [axial_before_pulse  $ by grind [mem_uIcc, pulseStart_pos], ← mul_assoc], intervalIntegral.integral_mul_const, averagedDrop, historyAverage_formula]
  field_simp
theorem canonical_W_before η :
    W v Amp (y, η) = transportW v v.h y η := by
  unfold transportW L
  simp [W_formula, ha, dEta_eq_deriv, Ubar_smooth, Ubar, X, canonical_Ubar_before, hy, axialExponent, coordinateFactor]
  ring
theorem canonical_Ns_before η :
    Ns w Amp (y, η) = axialLag v y η := by
  have := dropCoefficient_contDiff $ m_pos v
  have := clockEnergy_contDiff v
  simp [Ns_integrated, canonical_W_before, ha, hy, U, axial_before_pulse, canonical_Ubar_before, dEta_eq_deriv, M_smooth, S_smooth, Pi_smooth, entrancePressure_hasDerivAt_eta, fun η ↦ show Pi w (y, η) = entrancePressure v y η ∧ S w Amp (y, η) = exp y * (η ^ 2 * averagedDropSquare v y - shape η ^ 2 * averagedClockEnergy v y / 2) by
    unfold S OutgoingHistories.Pi history ProfileHistories.primitive averagedDropSquare averagedClockEnergy initialS initialPi entrancePressure pressureClock primitive
    constructor
    rw [integral_congr fun t ht ↦ show _ = shape η ^ 2 / 2 * clockEnergy v t by grind [pressureWeight, E_before, angular, clockEnergy, mem_uIcc, endpoint_pos, pulseStart_le_endpoint], intervalIntegral.integral_const_mul]
    ring
    rw [integral_congr fun t ht ↦ show _ = η ^ 2 * (exp t * dropCoefficient v.m t ^ 2) - shape η ^ 2 / 2 * (exp t * clockEnergy v t) by unfold energyWeight energyDensity U X clockEnergy
                                                                                                                                        grind [axial_before_pulse, E_before, angular, mem_uIcc, pulseStart_pos, pulseStart_le_endpoint], intervalIntegral.integral_sub ?_ ?_]
    simp [historyAverage_formula]
    field_simp
    ring
    all_goals apply Continuous.intervalIntegrable
              fun_prop]
  unfold axialLag geometricAxialLag pressureAxialLag averagedEnergy X coordinateFactor velocityExponent d A
  have := (shape_hasDerivAt η).differentiableAt
  simp (disch := fun_prop) [(shape_hasDerivAt η).deriv]
  field_simp
  ring
end
theorem dropCoefficient_deriv_late (hm : 0 < m) (hy : exp m < y) :
    deriv (dropCoefficient m) y = 0 := by simp [EventuallyEq.deriv_eq $ (eventually_gt_nhds hy).mono fun _ ↦ dropCoefficient_late hm ∘ le_of_lt]
theorem dropCoefficient_deriv_early (hy : y < 1) : deriv (dropCoefficient m) y = 0 := by
  simp [EventuallyEq.deriv_eq $ (eventually_lt_nhds hy).mono fun _ ↦ dropCoefficient_early m ∘ le_of_lt]
def pressureSourceBound := 10 * pressureBound + 10
theorem pressureSourceBound_pos : 0 < pressureSourceBound := by
  unfold pressureSourceBound pressureBound envelopeConstant
  positivity
def amplitudeThreshold m := exp (exp m + 11) + 1
def heightThreshold m lam :=
  1 / 100 ⊓ (lam / 4 ⊓ exp (-(entranceTime m + 3 / 5)) / 8)
theorem dropThreshold_pos : 0 < dropThreshold := by
  unfold dropThreshold coneFloor axialBound pressureBound envelopeConstant
  positivity
variable {v} (w : ResetWitness v K) (Amp : Rfn) (p : R2)
def coneA :=
  2 - 2 * (dY (H w) p / H w p)
def coneB :=
  2 * dY (U v Amp) p / E w p
def coneRatio :=
  Ns w Amp p / (E w p * Qs w Amp p)
def firstMargin := coneA w p - coneB w Amp p * coneRatio w Amp p
def secondMargin :=
  2 * coneB w Amp p * coneRatio w Amp p + coneB w Amp p ^ 2 / coneA w p + (coneA w p - 2) * coneRatio w Amp p ^ 2
theorem coneA_eq_E_derivative :
    coneA w p = 1 - 2 * dY (E w) p / E w p := by
  unfold coneA
  simp [(dY_hasDerivAt (H_smooth w) p).unique $ (hasDerivAt_mul_const _).exp.mul $ dY_hasDerivAt (E_smooth w) p, H]
  field_simp [ne_of_gt, E_pos]
  ring
theorem coneA_before
    {y} (hy : y < v.endpoint) η : coneA w (y, η) = radialA v y := by
  simp [coneA_eq_E_derivative, dY_eq_deriv, E_smooth, EventuallyEq.deriv_eq $ (eventually_lt_nhds hy).mono fun _ ↦ E_before w η ∘ le_of_lt, angular, (radialAmplitude_hasDerivAt _ _ _ y).deriv, E_before w η hy.le]
  have := P_pos v
  unfold radialA radialAmplitude shape
  field_simp
  ring
variable {Amp} (ha : Sm Amp) {y : ℝ} (hy : y ≤ 0)
theorem coneB_before (ha : Sm Amp) (hy : y < v.pulseStart) η :
    coneB w Amp (y, η) = 2 * deriv (dropCoefficient v.m) y * η / E w (y, η) := by
  unfold coneB U
  simp [dY_eq_deriv, axial_contDiff, ha, EventuallyEq.deriv_eq $ (eventually_lt_nhds hy).mono fun _ ↦ axial_before_pulse ∘ le_of_lt]
  ring
include ha
theorem Qs_eq_lag (hy' : y ≤ pulseStart v) η : Qs w Amp (y, η) = angularLag v v.h η y := by
  have := P_pos v
  have := shape_pos η
  have hs := shape_hasDerivAt η
  apply linearLag_eq_of_solution (Qs w Amp ⟨·, η⟩) (angularRate_contDiff _) $ angularSource_contDiff _ _ _
  simp [Qs_integrated, W, XW, dEta_eq_deriv, M_smooth, I_smooth, J_smooth, ha, initialM, initialI, hs.deriv, initialJ, hs.differentiableAt, mul_comm]
  unfold axialExponent coordinateFactor idealAngularLag idealAngularSource L D d
  field_simp
  ring
  intro t ht
  have ht' : t ≤ pulseStart v := by grind [mem_uIcc, pulseStart_pos]
  have hyend := lt_of_le_of_lt ht' $ lt_add_of_pos_right _ v.pulseLength_pos
  have hr := coneA_before w hyend η
  simp [coneA, radialA] at hr
  convert Qs_hasDerivAt w ha (t, η) using 1
  unfold angularSource angularRate D d
  simp [Sq_formula, canonical_W_before, ha, ht', hr, U, axial_before_pulse, dEta_eq_deriv, E_smooth, E_before w _ hyend.le, angular, hs.deriv, axialExponent, coordinateFactor, radialAmplitude]
  field_simp
  ring
theorem actual_preliminary_margins (hh1 : h v ≤ 1 / 100)
    (hP : exp (v.dropLength + 1) ≤ v.P ^ 2)
    (hhT : h v ≤ exp (-(v.holdStart + 3 / 5)) / 8)
    (he : dropSpeed v.m ≤ dropThreshold)
    (hlam : v.lam * entranceRatioBound v.P v.m ^ 2 ≤ 1 / 4)
    {p : R2} (hp : p ∈ Icc 0 v.holdStart ×ˢ uIcc1) :
    4 / 5 ≤ firstMargin w Amp p ∧ secondMargin w Amp p ≤ 5 / 8 := by
  rcases p with ⟨y, η⟩
  choose hy hetaq2 using hp
  choose hy hyT using hy
  have hyp : y < pulseStart v := by grind [pulseStart, wait_gt]
  have hyend := lt_of_lt_of_le hyp $ pulseStart_le_endpoint _
  unfold firstMargin secondMargin coneRatio
  rw [coneA_before w hyend, radialA, coneB_before w ha hyp, canonical_Ns_before w ha hyp.le, Qs_eq_lag w ha hyp.le, E_before w η hyend.le]
  replace hetaq2 := abs_le.mpr hetaq2
  have := slope_bounds v y
  have hQ := angularLag_lower v v.h_nonneg hh1 hy hyT hetaq2 hhT
  have hg := geometricAxialLag_bound v v.h_nonneg hh1 hy hetaq2
  have := coneFloor_pos
  have := pressureBound_pos
  have := P_pos v
  have := angular_lower_envelope v hy hyT hetaq2
  choose hpb' hpb using actual_pressure_bounds v hh1 hy hyend.le hetaq2
  generalize hE : angular _ _ _ _ = E at *
  have hA : E ^ 2 = shape η ^ 2 * clockEnergy v y := by
    subst hE
    unfold angular clockEnergy
    ring
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) this
  generalize hR : axialLag v y η / (E * angularLag _ _ η y) = R
  set k := deriv (dropCoefficient v.m) y with hk
  rcases show k = 0 ∨ 1 ≤ y ∧ y ≤ dropLength v + 1 by grind [dropCoefficient_deriv_early, dropCoefficient_deriv_late, dropLength, m_pos] with h0 | ⟨h1, h2⟩
  simp [h0]
  constructor
  linarith
  nlinarith [lam_pos v, show R ^ 2 ≤ entranceRatioBound v.P v.m ^ 2 by
    rw [← sq_abs]
    gcongr
    subst hR
    unfold entranceRatioBound axialLag energyEnvelope
    rw [← holdStart_eq_entranceTime, abs_div, abs_mul, abs_of_pos hE0]
    gcongr
    grw [abs_add_le, hg, pressureAxialLag_le_envelope v hh1 hy hyT hyend.le hetaq2, energyEnvelope, hetaq2]
    linarith
    grw [← le_abs_self, ← hQ, hyT]
    bound]
  simp [slope_drop h1 h2]
  have hy0 := lt_of_lt_of_le one_pos h1
  choose hEb hE2 using show averagedClockEnergy _ y ≤ (y + 1) * clockEnergy _ y ∧ 1 / 4 ≤ E ^ 2 by
    have hc := continuous_exp.fun_mul $ clockEnergy_contDiff v
    have hw := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y) hc.continuousOn (fun x _ ↦ ((hasDerivAt_exp x).mul $ (radialAmplitude_hasDerivAt _ _ _ x).fun_pow 2).hasDerivWithinAt) fun x hx ↦ by
      have := slope_nonneg_before_dropEnd v x
      ring_nf
      positivity
    have h0 : P v ^ 2 ≤ exp y * clockEnergy v y := by
      simpa [clockEnergy, radialAmplitude, logAmplitude, primitive] using hw ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
    constructor
    rw [averagedClockEnergy, historyAverage_formula]
    field_simp
    grw [integral_mono_on hy (hc.intervalIntegrable 0 y) intervalIntegrable_const fun t ht ↦ hw ht ⟨hy, le_rfl⟩ ht.2]
    simp
    linarith [sq_nonneg v.P]
    grw [hA, ← (shape_interval hetaq2).1]
    all_goals nlinarith only [h0, exp_pos y, le_trans (exp_monotone h2) hP]
  have hd : abs k * (1 + y) ≤ 2 * dropSpeed v.m := by
    have := m_pos v
    rw [hk, ((((sigma_contDiff.diff _).hasDerivAt.comp y $ (hasDerivAt_log $ ne_of_gt hy0).div_const _).const_sub 1).const_mul 4).congr_of_eventuallyEq ((eventually_gt_nhds hy0).mono fun _ ↦ dropCoefficient_eq this) |>.deriv]
    simp [abs_of_pos, abs_of_nonneg, hy0, this, sigma_derivative_nonneg, dropSpeed]
    field_simp
    nlinarith only [sigma_derivative_nonneg $ log y / m v, sigma_derivative_le $ log y / m v, h1]
  choose hs' hs using le_min_iff.mp he
  suffices 2 * k * η / E * R ≤ 1 / 4 ∧ (2 * k * η / E) ^ 2 ≤ 1 / 4 by grind
  subst hR
  have := lt_of_lt_of_le (by positivity) hQ
  rw [div_mul_div_comm, div_le_iff₀ $ by positivity, div_pow, div_le_iff₀ $ by positivity]
  constructor
  rw [← sq_abs η] at hQ
  apply le_trans $ le_abs_self _
  simp
  grw [show |axialLag v y η| ≤ axialBound * abs η * (1 + y) * E ^ 2 by
    have : 0 ≤ abs η * y * E ^ 2 := by positivity
    grw [axialLag, abs_add_le, hg, hpb, averagedEnergy, hEb]
    rw [hA] at *
    unfold axialBound
    nlinarith only [hE2, abs_nonneg η, this, pressureBound_pos], ← hQ]
  nlinarith only [hd, show 0 ≤ axialBound * abs η ^ 2 * E ^ 2 by unfold axialBound; positivity, (le_div_iff₀ $ by unfold axialBound; positivity).mp hs, sq_nonneg $ abs η * E, mul_pos (mul_pos coneFloor_pos $ exp_pos $ -y) $ pow_pos hE0 2]
  nlinarith only [hE2, abs_le.mp $ show |k * η| ≤ 1 / 8 by
    rw [abs_mul]
    nlinarith only [abs_nonneg η, hs', hd, h1, hetaq2]]
include hy
theorem canonical_Qs_ideal η :
    Qs w Amp (y, η) = idealAngularLag v.h η := by
  rw [Qs_eq_lag w ha $ by grind [pulseStart_pos]]
  symm
  refine linearLag_eq_of_solution _ (angularRate_contDiff _) (angularSource_contDiff _ _ _) rfl fun t ht ↦ (hasDerivAt_const t _).congr_deriv ?_
  unfold angularRate idealAngularLag
  grind [angularSource_ideal, slope_ideal, dropLength_pos, mem_uIcc]
end OutgoingEntranceCone
end NavierStokes
end
