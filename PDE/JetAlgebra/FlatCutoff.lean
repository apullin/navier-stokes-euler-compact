import PDE.Evolution.AxisymmetricResidual
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Flat cutoffs and flat primitives

The flat edge `exp(−c/x²)` with its polynomial jet recursion, primitives against flat weights,
jets of continuous linear maps, self-similar Gamma-kernel solutions of the radial heat equation,
flat-factor decompositions, and extension of smooth maps to closures of convex sets.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped ContDiff
open Filter Function MeasureTheory Set Polynomial Real Topology
-- === NavierStokes.FlatCutoff ===
namespace FlatCutoff
variable {n : ℕ∞} {x}
def edge c x :=
  if x ≤ 0 then 0 else exp $ -c / x ^ 2
variable (c : ℝ)
theorem edge_of_nonpos (hx : x ≤ 0) : edge c x = 0 :=
  ite_eq_left hx
@[simp] theorem edge_zero : edge c 0 = 0 := edge_of_nonpos c le_rfl
theorem edge_of_pos (hx : 0 < x) :
    edge c x = exp (-c / x ^ 2) :=
  ite_eq_right hx.not_ge
theorem edge_nonneg x : 0 ≤ edge c x := by
  unfold edge
  positivity
theorem edge_pos (hx : 0 < x) : 0 < edge c x :=
  edge_of_pos c hx ▸ exp_pos _
def polynomialEdge (p : ℝ[X]) x :=
  p.eval x⁻¹ * edge c x
attribute [local simp] polynomialEdge
@[simp] theorem polynomialEdge_zero p :
    polynomialEdge c p 0 = 0 := by simp
def derivativePolynomial p :=
  C (2 * c) * X ^ 3 * p - X ^ 2 * p.derivative
def jetPolynomial (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | m + 1 => derivativePolynomial c $ jetPolynomial p m
@[simp] theorem polynomialEdge_one : polynomialEdge c 1 = edge c := by
  ext
  simp
theorem polynomialEdge_div_pow p loss :
    (fun x ↦ polynomialEdge c p x / x ^ loss) = polynomialEdge c (p * X ^ loss) := by
  ext
  simp
  ring
variable {c} (hc : 0 < c) (p)
include hc
theorem polynomialEdge_hasDerivAt x :
    HasDerivAt (polynomialEdge c p)
      (polynomialEdge c (derivativePolynomial c p) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  simp [edge_of_nonpos c hx.le]
  apply (hasDerivAt_const x 0).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hx] with y hy
  simp [edge_of_nonpos c hy.le]
  rw [polynomialEdge_zero, hasDerivAt_iff_tendsto_slope]
  refine (tendsto_nhdsWithin_of_tendsto_nhds $ squeeze_zero_norm' (f := polynomialEdge c $ p * X) ?_ $ by simpa using (expNegInvGlue.tendsto_polynomial_inv_mul_zero $ p * X).norm).congr ?_
  filter_upwards [gt_mem_nhds hc] with x hxc
  simp
  unfold edge expNegInvGlue
  split_ifs with hx
  rfl
  simp at hx
  gcongr
  field_simp
  nlinarith
  simp [slope_def_field, div_eq_mul_inv, mul_right_comm]
  have hinv :=
    hasDerivAt_inv hx.ne'
  convert! (((p.hasDerivAt x⁻¹).comp x hinv).mul $ ((hinv.pow 2).const_mul $ -c).exp).congr_of_eventuallyEq ?_ using 1
  simp [derivativePolynomial, edge_of_pos c hx]
  ring
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [edge_of_pos c hy, div_eq_mul_inv]
theorem iteratedDeriv_polynomialEdge m :
    iteratedDeriv m (polynomialEdge c p) = polynomialEdge c (jetPolynomial c p m) := by
  induction m
  rfl
  simp [iteratedDeriv_succ, *]
  funext x
  exact (polynomialEdge_hasDerivAt hc _ x).deriv
theorem edge_div_pow_contDiff loss :
    ContDiff ℝ n fun x ↦ edge c x / x ^ loss := by
  rw [← polynomialEdge_one, polynomialEdge_div_pow]
  exact contDiff_of_differentiable_iteratedDeriv fun m _ ↦ iteratedDeriv_polynomialEdge hc _ m ▸ fun x ↦ (polynomialEdge_hasDerivAt hc _ x).differentiableAt
theorem edge_contDiff : ContDiff ℝ n $ edge c := by
  simpa using edge_div_pow_contDiff hc 0
end FlatCutoff
-- === NavierStokes.FlatPrimitive ===
namespace FlatPrimitive
open FlatCutoff intervalIntegral
variable (c : ℝ) (j)
def scale x :=
  edge c x / x ^ j * x ^ 3
variable (b : Rfn) (x)
def integrand :=
  edge c x / x ^ j * b x
def primitive :=
  ∫ u in 0..x, integrand c j b u
theorem primitive_of_nonpos
    {x} (hx : x ≤ 0) : primitive c j b x = 0 :=
  integral_zero_ae $ ae_of_all _ fun u hu ↦ by grind [integrand, edge_of_nonpos]
variable {c} (hc : 0 < c)
include hc
variable (j : ℕ) {b : Rfn} (hb : Continuous b)
include hb
theorem integrand_continuous : Continuous $ integrand c j b :=
  (edge_div_pow_contDiff hc j : Sm _).continuous.mul hb
theorem primitive_hasDerivAt x :
    HasDerivAt (primitive c j b) (integrand c j b x) x :=
  ((integrand_continuous hc j hb).integral_hasStrictDerivAt 0 x).hasDerivAt
end FlatPrimitive
-- === NavierStokes.ParametricKernelBounds ===
theorem ParametricKernelBounds.norm_iteratedFDeriv_linear_le {X F}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : LinR X F) n (hn : 1 ≤ n) x : ‖jDeriv n L x‖ ≤ norm L := by
  rcases n with _ | _ | n
  all_goals simp_all [← norm_iteratedFDeriv_fderiv, funext fun y ↦ L.fderiv (x := y)]
-- === NavierStokes.FlatPrimitiveFactor ===
namespace FlatPrimitiveFactor
def denominator x t := sqrt $ 1 + x ^ 2 * t
def coordinate x t := x / denominator x t
end FlatPrimitiveFactor
-- === NavierStokes.RadialHeatProfile ===
namespace RadialHeatProfile
variable (a : ℝ) (n : ℕ)
abbrev kernel z v :=
  exp (-v) * v ^ (a + n - 1) * (1 + z * v) ^ (1 - a - n)
def moment z :=
  ∫ v in Ioi 0, kernel a n z v
def profile z := (Gamma a)⁻¹ * moment a 0 z
def derivativeCoeff : Nseq
  | 0 => 1
  | n + 1 => derivativeCoeff n * (1 - a - n)
def profileJet z :=
  (Gamma a)⁻¹ * derivativeCoeff a n * moment a n z
section
variable {a} {z : ℝ} (ha : 1 < a)
include ha
attribute [local simp] profileJet derivativeCoeff profile kernel abs_of_pos
section
variable (hz : 0 ≤ z)
include hz
theorem kernel_norm_le_gamma {n} (hv : 0 < v) :
    ‖kernel a n z v‖ ≤ exp (-v) * v ^ (a + n - 1) := by
  simp (disch := positivity)
  apply rpow_le_one_of_one_le_of_nonpos
  all_goals nlinarith
theorem kernel_integrable n :
    IntegrableOn (kernel a n z) $ Ioi 0 :=
  (GammaIntegral_convergent $ by positivity).mono' (by fun_prop) $ ae_restrict_of_forall_mem measurableSet_Ioi fun v ↦ kernel_norm_le_gamma ha hz
theorem moment_pos (hw : w ≤ z) :
    0 < (Gamma a)⁻¹ * (moment a n z - w * moment a (n + 1) z) := by
  have h0 := kernel_integrable ha hz n
  have h1 := (kernel_integrable ha hz $ n + 1).const_mul w
  unfold moment
  rw [← integral_const_mul, ← integral_sub h0 h1]
  have h v (hv : 0 < v) : 0 < kernel a n z v - w * kernel a (n + 1) z v := by
    simp (disch := positivity) [rpow_add, rpow_sub]
    field_simp
    nlinarith
  apply mul_pos $ by positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ le_of_lt $ h v hv) $ h0.sub h1, inter_eq_right.2 ?_]
  simp
  exact fun v hv ↦ ne_of_gt $ h v hv
omit hz in
theorem profileJet_hasDerivAt (hz : 0 < z) : HasDerivAt (profileJet a n) (profileJet a (n + 1) z) z := by
  unfold profileJet moment
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := ((1 - a - n) * kernel a (n + 1) · ·)) (Ioi_mem_nhds hz)
    (.of_forall fun y ↦ by fun_prop)
    (kernel_integrable ha hz.le n)
    (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv y hy ↦ norm_mul_le_of_le le_rfl $ kernel_norm_le_gamma ha hy.le hv)
    ((GammaIntegral_convergent $ by positivity).const_mul _)
    $ ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : 0 < v) y (hy : 0 < y) ↦ by
      convert! (((hasDerivAt_id' y).mul_const v).const_add 1).rpow_const (.inl $ by positivity) |>.const_mul _ using 1
      simp (disch := positivity) [rpow_add, rpow_sub]
      field_simp).2.const_mul _ using 1
  simp [integral_const_mul, mul_assoc]
theorem profileJet_hasDerivWithinAt :
    HasDerivWithinAt (profileJet a n) (profileJet a (n + 1) z) (Ici 0) z := by
  have hc k : ContinuousWithinAt (profileJet a k) (Ioi 0) 0 := continuousWithinAt_const.mul $ continuousWithinAt_of_dominated (.of_forall fun z ↦ by fun_prop) (eventually_nhdsWithin_of_forall fun z hz ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun v ↦ kernel_norm_le_gamma ha hz.le) (GammaIntegral_convergent $ by positivity) $ ae_of_all _ fun v ↦ by
      fun_prop (disch := simp)
  rcases hz.eq_or_lt with rfl | hz
  exact hasDerivWithinAt_Ici_of_tendsto_deriv (fun z hz ↦ (profileJet_hasDerivAt n ha hz).differentiableAt.differentiableWithinAt) (hc n) self_mem_nhdsWithin $ (hc $ n + 1).congr' $ eventually_nhdsWithin_of_forall fun y hy ↦ (profileJet_hasDerivAt n ha hy).deriv.symm
  exact (profileJet_hasDerivAt n ha hz).hasDerivWithinAt
end
theorem iteratedDerivWithin_profile n {z} (hz : 0 ≤ z) :
    iteratedDerivWithin n (profile a) (Ici 0) z = profileJet a n z := by
  induction n generalizing z
  simp
  rw [iteratedDerivWithin_succ]
  exact ((profileJet_hasDerivWithinAt _ ha hz).congr_of_mem ‹_› hz).derivWithin $ uniqueDiffOn_Ici 0 z hz
theorem profile_contDiffOn :
    SmOn (profile a) $ Ici 0 :=
  contDiffOn_of_differentiableOn_deriv fun n _ _ hz ↦ ((profileJet_hasDerivWithinAt n ha hz).congr_of_mem (@iteratedDerivWithin_profile _ ha n) hz).differentiableWithinAt
theorem profile_derivative_bound n {z} (hz : 0 ≤ z) :
    |iteratedDerivWithin n (profile a) (Ici 0) z| ≤
      |(Gamma a)⁻¹ * derivativeCoeff a n| * Gamma (a + n) := by
  rw [iteratedDerivWithin_profile ha n hz, profileJet, abs_mul]
  gcongr
  rw [Gamma_eq_integral]
  exact norm_integral_le_of_norm_le (GammaIntegral_convergent $ by positivity) $ ae_restrict_of_forall_mem measurableSet_Ioi fun v ↦ kernel_norm_le_gamma ha hz
  positivity
theorem profile_hasDerivAt (hz : 0 < z := by positivity) :
    HasDerivAt (profile a) (profileJet a 1 z) z := by
  convert profileJet_hasDerivAt 0 ha hz
  ext
  simp
theorem profile_zero : profile a 0 = 1 := by
  simp (disch := positivity) [moment, ← Gamma_eq_integral]
variable (hz : 0 ≤ z)
include hz
theorem profile_pos : 0 < profile a z := by
  simpa using moment_pos 0 ha hz hz
theorem profile_le_one : profile a z ≤ 1 := by
  simpa (disch := positivity) using le_trans (le_abs_self _) $ profile_derivative_bound ha 0 hz
theorem profile_derivWithin_neg :
    derivWithin (profile a) (Ici 0) z < 0 := by
  rw [← iteratedDerivWithin_one, iteratedDerivWithin_profile ha 1 hz]
  simp
  nlinarith [moment_pos 1 ha hz hz]
theorem profile_logSlope_lt :
    -z * profileJet a 1 z < (a - 1) * profile a z := by
  simp
  nlinarith [moment_pos 0 ha hz le_rfl]
theorem profile_first_derivative_bound :
    |derivWithin (profile a) (Ici 0) z| ≤ a * (a - 1) := by
  simpa (disch := positivity) [Gamma_add_one, abs_of_neg $ sub_neg_of_lt ha, mul_comm, mul_left_comm] using profile_derivative_bound ha 1 hz
end
def spatialExponent := 1 / 2 - a
section
variable (τ s r : ℝ)
def spatialProfile :=
  s ^ spatialExponent a * profile a (2 * τ / s)
def spatialFirst :=
  s ^ (spatialExponent a - 1) *
    (spatialExponent a * profile a (2 * τ / s) -
      2 * τ / s * profileJet a 1 (2 * τ / s))
def radialProfile := spatialProfile a τ $ r ^ 2 / 2
def radialFirst := spatialFirst a τ (r ^ 2 / 2) * r
theorem radiusSquared_hasDerivAt :
    HasDerivAt (· ^ 2 / 2) r r := by
  simpa using (hasDerivAt_pow 2 r).div_const 2
variable {a τ s r} (ha : 1 < a) (htau : 0 < τ)
include ha htau
theorem spatialProfile_hasDerivAt_s (hs : 0 < s) :
    HasDerivAt (spatialProfile a τ) (spatialFirst a τ s) s := by
  convert! (hasDerivAt_rpow_const $ .inl hs.ne').fun_mul
    $ (profile_hasDerivAt ha).comp s $ (hasDerivAt_inv hs.ne').const_mul $ 2 * τ using 1
  simp [spatialFirst, rpow_sub_one hs.ne']
  ring
variable (hr : 0 < r)
include hr
theorem radialProfile_first_derivative :
    deriv (radialProfile a τ) r = radialFirst a τ r :=
  ((spatialProfile_hasDerivAt_s ha htau $ by positivity).comp r $ radiusSquared_hasDerivAt r).deriv
theorem radialProfile_hasDerivAt_time :
    HasDerivAt (radialProfile a · r)
      (2 * (r ^ 2 / 2) ^ (spatialExponent a - 1) * profileJet a 1 (2 * τ / (r ^ 2 / 2))) τ := by
  convert! ((profile_hasDerivAt ha).comp τ
    $ (hasDerivAt_const_mul 2).div_const $ r ^ 2 / 2).const_mul _ using 1
  rw [rpow_sub_one $ by positivity]
  ring
theorem radial_heat_equation :
    -deriv (radialProfile a · r) τ =
      iteratedDeriv 2 (radialProfile a τ) r + deriv (radialProfile a τ) r / r -
        radialProfile a τ r / r ^ 2 := by
  set s := r ^ 2 / 2
  have hs : 0 < s := by positivity
  let z := 2 * τ / s
  have hz' : 0 < z := by positivity
  have hk := kernel_integrable ha hz'.le
  have hq := (hasDerivAt_inv hs.ne').const_mul $ 2 * τ
  rw [(radialProfile_hasDerivAt_time ha htau hr).deriv, radialProfile_first_derivative ha htau hr, iteratedDeriv_succ, iteratedDeriv_one, (eventuallyEq_of_mem (Ioi_mem_nhds hr) fun y ↦ radialProfile_first_derivative ha htau).deriv_eq, HasDerivAt.deriv (f := radialFirst a τ) (((hasDerivAt_rpow_const $ .inl hs.ne').fun_mul
    $ (((profile_hasDerivAt ha).comp s hq).const_mul $ spatialExponent a).fun_sub $ hq.fun_mul $ (profileJet_hasDerivAt 1 ha hz').comp s hq).comp r (radiusSquared_hasDerivAt r) |>.fun_mul $ hasDerivAt_id r :)]
  have h2 := (hk 2).const_mul $ a * z ^ 2
  have h1 := (hk 1).const_mul $ 1 + 2 * a * z
  have h0 := (hk 0).const_mul a
  have hB v (hv : 0 ≤ v) := ((hasDerivAt_neg v).exp.fun_mul $ hasDerivAt_rpow_const $ .inr ha.le).fun_mul
      $ ((hasDerivAt_const_mul z).const_add 1).rpow_const (p := -a) $ .inl $ by positivity
  have hd v (hv : 0 < v) : HasDerivAt _ (a * z ^ 2 * kernel a 2 z v - (1 + 2 * a * z) * kernel a 1 z v + a * kernel a 0 z v) v := (hB v hv.le).congr_deriv $ by
      simp (disch := positivity) [kernel, rpow_add, rpow_sub, rpow_neg]
      field_simp
      ring
  have hi := (h2.sub h1).add h0
  have hm0 := integral_Ioi_of_hasDerivAt_of_tendsto (hB 0 le_rfl).continuousAt.continuousWithinAt hd hi $ tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hi $ (hk 1).congr_fun (by simp [EqOn, kernel]) measurableSet_Ioi
  erw [integral_add (h2.sub h1) h0, integral_sub h2 h1] at hm0
  unfold radialFirst radialProfile spatialFirst spatialProfile spatialExponent profileJet profile moment
  simp +zetaDelta (disch := positivity) [integral_const_mul, rpow_sub_one, derivativeCoeff] at hm0 ⊢
  field_simp at hm0 ⊢
  grind
end
theorem radialProfile_source_formula h τ r :
    radialProfile (1 + h) τ r =
      (r ^ 2 / 2) ^ (-(1 / 2 + h)) * profile (1 + h) (2 * τ / (r ^ 2 / 2)) := by
  unfold radialProfile spatialProfile spatialExponent
  ring
theorem profile_h_sub_one_bound (hh : 0 < h) (hz : 0 ≤ z) :
    |profile (1 + h) z - 1| ≤ h * (1 + h) * z := by
  have ha := lt_add_of_pos_right 1 hh
  simpa [profile_zero ha, abs_of_nonneg hz, mul_comm] using (convex_Ici 0).norm_image_sub_le_of_norm_derivWithin_le ((profile_contDiffOn ha).differentiableOn $ by simp) (fun x ↦ profile_first_derivative_bound ha) self_mem_Ici hz
end RadialHeatProfile
-- === NavierStokes.ParametricFlatFactor ===
namespace ParametricFlatFactor
open ContinuousLinearMap FlatCutoff FlatPrimitive FlatPrimitiveFactor SmoothParameterIntegral Asymptotics ParametricKernelBounds ContinuousMultilinearMap Metric intervalIntegral JetBounds
variable [NormedAddCommGroup E] [NormedSpace ℝ E] (c j) (b : E × ℝ → ℝ) (y : E × ℝ)
def kernel t :=
  1 / 2 * exp (-c * t) * (denominator y.2 t ^ j / denominator y.2 t ^ 3) * b (y.1, coordinate y.2 t)
def factor := ∫ t in Ioi 0, kernel c j b y t
attribute [local simp] kernel coordinate denominator
def primitive := FlatPrimitive.primitive c j (fun u ↦ b (y.1, u)) y.2
theorem primitive_eq_scale_mul_factor :
    primitive c j b y = scale c j y.2 * factor c j b y := by
  rcases y with ⟨e, x⟩
  rcases le_or_gt x 0 with hx | hx
  unfold primitive scale
  simp [primitive_of_nonpos, edge_of_nonpos, hx]
  rw [primitive, FlatPrimitive.primitive, integral_of_le hx.le, integral_Ioc_eq_integral_Ioo, ← show coordinate x '' Ioi 0 = Ioo 0 x by
    ext u
    constructor
    rintro ⟨t, ht : 0 < t, rfl⟩
    use by unfold coordinate denominator; positivity, div_lt_self hx $ lt_sqrt_of_sq_lt $ by simp_all
    rintro ⟨hu, hux⟩
    use 1 / u ^ 2 - 1 / x ^ 2, sub_pos_of_lt $ one_div_lt_one_div_of_lt (pow_pos hu 2) $ by nlinarith
    simp (disch := positivity) [mul_sub]
    field_simp, integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi
    (fun t (ht : 0 < t) ↦ HasDerivAt.hasDerivWithinAt (f := coordinate x) $ (hasDerivAt_const t x).div (((hasDerivAt_const_mul _).const_add 1).sqrt $ by positivity) $ ne_of_gt $ sqrt_pos_of_pos $ by positivity)
    (fun t (ht : 0 < t) s _ hts ↦ by unfold coordinate denominator; gcongr) $ integrand c j fun u ↦ b (e, u), factor, ← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  rintro t (ht : 0 < t)
  unfold integrand scale
  simp (disch := positivity) [edge_of_pos, div_pow, div_div_eq_mul_div, mul_add, add_div, exp_add]
  grind
theorem factor_contDiff [FiniteDimensional ℝ E] {c} (hc : 0 < c) j {b : E × ℝ → ℝ} (hb : Sm b) :
    Sm $ factor c j b := by
  have hK {y t} (ht : 0 < t) : SmAt (uncurry $ kernel c j b) (y, t) := by
    unfold SmAt kernel coordinate denominator
    fun_prop (disch := positivity)
  apply contDiffOn_univ.1 (hasFTaylorSeriesUpToOn_integral isOpen_univ ?_ ?_ ?_).contDiffOn
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (contDiff_iff_contDiffAt.mpr fun y ↦
    (hK ht).comp y $ by fun_prop).contDiffOn
  intro n y _
  exact ContinuousOn.aestronglyMeasurable (fun t ht ↦ (contDiffAt_jet (hK ht) n).continuousAt.comp_continuousWithinAt $ by fun_prop) measurableSet_Ioi
  intro n y0 _
  choose M hM using fun k ↦ show ∃ M, ∀ w, ‖iteratedDeriv k arctan w‖ ≤ M by
    choose g hg hk using (k.rec ⟨id, contDiff_id, rfl⟩ (fun k ⟨g, hg, hk⟩ ↦ ⟨_, (hg.iterate_deriv 1).mul $ contDiff_cos.pow 2, by rw [iteratedDeriv_succ, hk]
                                                                                                                                  funext w
                                                                                                                                  simp [deriv_comp w (hg.diff _) (differentiableAt_arctan w), cos_sq_arctan]⟩) : ∃ g, Sm g ∧ iteratedDeriv k arctan = g ∘ arctan)
    exact (isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn).imp fun M hM w ↦ hk ▸ hM _ (Ioo_subset_Icc_self $ arctan_mem_Ioo w)
  let H σ (q : (E × ℝ) × ℝ) := 1 / 2 * (1 - σ + σ * q.1.2 ^ 2) ^ j * cos q.2 ^ (j + 3) * b (q.1.1, cos q.2 * q.1.2)
  have hH : Sm (uncurry H) := by unfold Sm
                                 fun_prop
  choose Bk hBk using fun k ↦ (isCompact_Icc.prod $ (isCompact_closedBall y0 1).prod isCompact_Icc).exists_bound_of_continuousOn fun z _ ↦ (contDiffAt_partial_iteratedFDeriv _ k _ _ hH.contDiffAt).continuousAt.continuousWithinAt
  choose S hS0 hS using finite_prefix_ub (Bk ⊔ M) 1 n
  exists _, closedBall_mem_nhds y0 one_pos, fun t ↦ n.factorial * S * S ^ n * (1 + t) ^ (j + n) * exp (-c * t),
    integrable_of_isBigO_exp_neg (half_pos hc) (by fun_prop) $ (((isLittleO_pow_exp_pos_mul_atTop _ $ half_pos hc).comp_tendsto $ tendsto_atTop_add_const_left _ 1 tendsto_id).isBigO.const_mul_left _ |>.mul $ isBigO_refl _ _).trans $ isBigO_of_le' (c := exp $ c / 2) _ fun t ↦ by
      simp [← exp_add]
      linarith
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
  let L := sqrt t • snd ℝ E ℝ
  have : ‖L‖ ≤ 1 + t := L.opNorm_le_bound (by positivity) fun v ↦ by
    simp [L, abs_of_nonneg]
    gcongr
    nlinarith [sq_sqrt ht.le, sqrt_nonneg t]
    exact norm_snd_le v
  set u := 1 + t
  have h1 : 0 < u := by positivity
  have hq := contDiff_arctan.comp (n := ∞) L.contDiff
  have hf := contDiff_fun_id.prodMk hq
  have hg : Sm (H $ t / u) := hH.comp $ contDiff_prodMk_right _
  rw [jet, show (kernel c j b · t) = ((exp (-c * t) * u ^ j) • (H (t / u) ∘ fun z ↦ (z, (arctan ∘ L) z)) ·) by
    ext w
    simp [H, cos_arctan, L, mul_pow, div_pow, sq_sqrt ht.le, mul_comm t, show 1 - t / u + t / u * w.2 ^ 2 = sqrt (1 + w.2 ^ 2 * t) ^ 2 / u by
      rw [sq_sqrt $ by positivity]
      grind]
    field_simp
    ring, norm_const_smul_jet (hg.comp hf).contDiffAt, norm_of_nonneg $ by positivity]
  grw [norm_iteratedFDeriv_comp_le hg hf (by simp) z (D := S * u) (fun i hi ↦ le_trans (hBk i (_, _) ⟨⟨by positivity, (div_le_one h1).2 $ by linarith⟩, hz, Ioo_subset_Icc_self $ arctan_mem_Ioo _⟩) $ le_trans le_sup_left $ hS i hi) fun i hi1 hin ↦ by
    rw [iteratedFDeriv_prodMk contDiffAt_fun_id hq.contDiffAt $ by simp, opNorm_prod]
    apply max_le $ le_trans (norm_iteratedFDeriv_linear_le (.id ℝ _) i hi1 z) $ le_trans norm_id_le $ one_le_pow₀ $ by nlinarith
    apply le_trans $ linear_jet_bound_at L contDiff_arctan.contDiffAt
    simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_pow]
    gcongr
    exact le_trans (hM i _) $ le_trans le_sup_right $ le_trans (hS i hin) $ le_self_pow₀ hS0 $ by omega]
  ring_nf
  rfl
end ParametricFlatFactor
-- === NavierStokes.GenericEndpointExtension ===
namespace GenericEndpointExtension
variable {V Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (s : Set Y) (f : Y → V)
def closureJet n
 := extendFrom s $ jDeriv n f
def closedField x :=
  (closureJet s f 0 x).curry0
variable {s f} (hs : IsOpen s)
include hs
theorem closureJet_eq (hf : SmOn f s) {n x} (hx : x ∈ s) : closureJet s f n x = jDeriv n f x :=
  extendFrom_extends (ContinuousOn.continuousOn_iteratedFDeriv hf hs $ by simp) x hx
theorem closedField_contDiffOn (hc : Convex ℝ s) (hf : SmOn f s)
    (hb : ∀ n, ∃ C, ∀ x ∈ s, ‖jDeriv n f x‖ ≤ C) :
    SmOn (closedField s f) (closure s) := by
  have hA n {x} (hx : x ∈ s) := ((hf.contDiffAt_open hs hx).iteratedFDeriv_right (i := n) $ by simp).diffAt.hasFDerivAt
  have hL n x (hx : x ∈ closure s) :=
    have := mem_closure_iff_nhdsWithin_neBot.mp hx
    cauchy_map_iff_exists_tendsto.mp $ (cauchy_nhds.mono' this nhdsWithin_le_nhds).map_of_le (hc.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (fun x hx ↦ (hA _ hx).hasFDerivWithinAt) fun x hx ↦ NNReal.le_toNNReal_of_coe_le $ by simpa [norm_fderiv_iteratedFDeriv] using (hb $ n + 1).choose_spec x hx).uniformContinuousOn inf_le_right
  refine HasFTaylorSeriesUpToOn.contDiffOn ⟨fun _ _ ↦ rfl, ?_, fun n _ ↦ continuousOn_extendFrom le_rfl $ hL n⟩
  intro n hn x hx
  have hD y (hy : y ∈ s) := (hA n hy).congr_of_eventuallyEq $ eventually_of_mem (hs.mem_nhds hy) fun y ↦ closureJet_eq hs hf
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv (fun y hy ↦ (hD y hy).differentiableAt.differentiableWithinAt) hc hs (fun y hy ↦ (continuousOn_extendFrom le_rfl (hL n) y hy).mono subset_closure) $ (((continuousMultilinearCurryLeftEquiv ℝ _ V).continuous.tendsto _).comp $ tendsto_extendFrom $ hL (n + 1) x hx).congr' $ eventually_nhdsWithin_of_forall fun y hy ↦ (hD y hy).fderiv.symm
end GenericEndpointExtension
end NavierStokes
end
