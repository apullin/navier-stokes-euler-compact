import NavierStokes.SlowBorelBase
import PDE.JetAlgebra.AnalyticJets
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# The natural entrance profile

The axis pressure datum, entrance coefficients and parameter ranges, the contraction solving the
entrance remainder system, complexified natural coefficients, the rescaled natural profile
family, and the main entrance theorem.
-/

noncomputable section
namespace NavierStokes

open Filter MeasureTheory Set AxisCoefficientSpace AxisWeightEstimates Metric Window
-- === NavierStokes.AxisSeries ===
namespace AxisSeries
open Finset Real Summable Nat
variable (k n : ℕ) (t χ Y)
def profile := bessel 1 $ χ / 2 * Y
theorem deriv_profile :
    deriv (profile χ) Y = -(χ / 2) * bessel 2 (χ / 2 * Y) := by
  have hb t : HasDerivAt (bessel 1) (-bessel 2 t) t := by
    have ht := abs_lt.1 $ lt_add_one |t|
    rw [show bessel 1 = fun x ↦ 1 + ∑' n, term 1 (n + 1) x by
        funext x
        simpa [bessel, term] using (summable_term 1 x).tsum_eq_zero_add, bessel, ← tsum_neg]
    refine .const_add _ $ hasDerivAt_tsum_of_isPreconnected (g' := (-term 2 · ·)) (summable_pow_div_factorial $ abs t + 1) isOpen_Ioo isPreconnected_Ioo (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) ht ((summable_nat_add_iff 1).2 $ summable_term 1 t) ht
    convert! ((hasDerivAt_id y).fun_neg.fun_pow _).div_const _ using 1
    simp [term, factorial_succ]
    field_simp
    simpa using term_norm_le 2 n y $ le_of_lt $ abs_lt.2 hy
  unfold profile
  simp [deriv_comp_mul_left, (hb _).deriv]
theorem magnitude_tail_antitone {k t} (ht0 : 0 ≤ t := by linarith) (ht : t ≤ 4 := by linarith) :
    Antitone fun n ↦ term k (n + 1) $ -t :=
  antitone_nat_of_succ_le fun n ↦ le_of_eq_of_le (show term k (n + 1 + 1) (-t) = t / ((n + 2) * (n + k + 2)) * _ by
    simp [term, add_right_comm _ 1 k, factorial_succ, pow_succ]
    grind) $ mul_le_of_le_one_left (by
    unfold term
    bound) $ div_le_one_of_le₀ (by nlinarith) $ by positivity
theorem bessel_one_gt_quarter (ht0 : 0 ≤ t) (ht : t ≤ 41 / 20) :
    1 / 4 < bessel 1 t := by
  have := (magnitude_tail_antitone).tendsto_le_alternating_series (hasSum_tail 1 t).tendsto_sum_nat 1
  norm_num [sum_range_succ, term, factorial_succ] at this
  nlinarith
theorem bessel_one_log_slope_gt (ht0 : 99 / 50 ≤ t) (ht1 : t ≤ 2) :
    236 / 100 * bessel 1 t < 2 * t * bessel 2 t := by
  have := (magnitude_tail_antitone).alternating_series_le_tendsto (hasSum_tail 1 t).tendsto_sum_nat 1
  have := (magnitude_tail_antitone).tendsto_le_alternating_series (hasSum_tail 2 t).tendsto_sum_nat 1
  norm_num [sum_range_succ, term, factorial_succ] at *
  nlinarith [pow_le_pow_left₀ (by norm_num) ht0 3]
end AxisSeries
-- === NavierStokes.PressureDatum ===
namespace PressureDatum
open Filter.Eventually Real
open Complex (continuous_im continuous_ofReal hasDerivAt_log ofReal_log slitPlane slitPlane_ne_zero)
variable {A : ℝ} {g : Rfn} (a η : ℝ)
def kernel := exp $ -2 * a * log (1 + η ^ 2)
def pressure (g a : Rfn) η :=
  -(1 / 2) * ∫ y, g y * kernel (a y) η
structure Admissible (g a : Rfn) (A : ℝ) : Prop where
  integrable : Integrable g
  nonneg : ∀ y, 0 ≤ g y
  measurable : Measurable a
  exponent_nonneg : ∀ y, 0 ≤ a y
  exponent_le : ∀ y, a y ≤ A
open Admissible
def strip : Set ℂ := {z | abs z.im < 1 / 2}
theorem strip_open : IsOpen strip :=
  isOpen_lt continuous_im.abs continuous_const
@[simp] theorem real_mem_strip : ↑η ∈ strip := by
  unfold strip
  norm_num
theorem base_mem_slitPlane (hz : z ∈ strip) :
    1 + z ^ 2 ∈ slitPlane := by
  left
  simp [strip, abs_lt, pow_two] at *
  nlinarith
def complexKernel z :=
  Complex.exp $ -2 * ↑a * Complex.log (1 + z ^ 2)
def complexKernelDeriv z :=
  complexKernel a z * (-2 * ↑a * ((1 + z ^ 2)⁻¹ * (↑2 * z ^ (2 - 1))))
theorem continuous_complexKernel_parameter z :
    Continuous (complexKernel · z) := by
  continuity
def complexPressure (g a : Rfn) z :=
  -(1 / 2) * ∫ y, ↑(g y) * complexKernel (a y) z
@[simp] theorem complexKernel_ofReal :
    complexKernel a ↑η = ↑(kernel a η) := by
  unfold complexKernel kernel
  simp [ofReal_log (by positivity : 0 ≤ 1 + η ^ 2)]
@[simp] theorem complexPressure_ofReal g a (η : ℝ) :
    complexPressure g a ↑η = ↑(pressure g a η) := by
  unfold complexPressure pressure
  simp
  norm_cast
theorem kernel_one : kernel 1 η = (1 + η ^ 2)⁻¹ ^ 2 := by
  rw [kernel, ← exp_log (by positivity : 0 < (1 + η ^ 2)⁻¹ ^ 2), log_pow, log_inv]
  ring_nf
theorem ideal_prefix_mass P :
    (∫ y in Iic 0, P ^ 2 * exp (1 / 5 * y)) = 5 * P ^ 2 := by
  norm_num [integral_const_mul, integral_exp_mul_Iic]
  ring
variable {a : Rfn} (h : Admissible g a A)
include h
attribute [local fun_prop] ContinuousOn.clog continuous_ofReal
theorem integrable_weighted (hk : Continuous k) :
    Integrable fun y ↦ (g y : ℂ) * k (a y) :=
  h.integrable.ofReal.mul_bdd (hk.measurable.comp h.measurable).aestronglyMeasurable $ of_forall fun y ↦ (isCompact_Icc.exists_bound_of_continuousOn hk.continuousOn).choose_spec _ ⟨exponent_nonneg h y, exponent_le h y⟩
theorem hasDerivAt_complexPressure (hz : z ∈ strip) :
    HasDerivAt (complexPressure g a)
      (-(1 / 2) * ∫ y, g y * complexKernelDeriv (a y) z) z := by
  choose ε he hes using nhds_basis_closedBall.mem_iff.mp $ strip_open.mem_nhds hz
  choose M hM using (isCompact_Icc.prod $ isCompact_closedBall z ε).exists_bound_of_continuousOn
    $ show ContinuousOn (Function.uncurry complexKernelDeriv) (Icc 0 A ×ˢ closedBall z ε) by
      unfold complexKernelDeriv complexKernel
      fun_prop (disch :=
        intro p hp
        have := base_mem_slitPlane (hes hp.2)
        simp_all [slitPlane_ne_zero])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (closedBall_mem_nhds _ he)
    (of_forall fun w ↦ (integrable_weighted h $ continuous_complexKernel_parameter w).1)
    (integrable_weighted h $ continuous_complexKernel_parameter z)
    (integrable_weighted h (show Continuous (complexKernelDeriv · z) by
        unfold complexKernelDeriv complexKernel
        fun_prop)).1
    (of_forall fun y w hw ↦ by
      simpa [abs_of_nonneg $ nonneg h y, complexKernelDeriv, complexKernel] using mul_le_mul_of_nonneg_left
        (hM (a y, w) ⟨⟨exponent_nonneg h y, exponent_le h y⟩, hw⟩)
        $ nonneg h y)
    (h.integrable.mul_const M)
    $ of_forall fun y w hw ↦
      ((((hasDerivAt_log $ base_mem_slitPlane $ hes hw).comp w $ (hasDerivAt_pow 2 w).const_add 1).const_mul
    $ -2 * (a y : ℂ)).cexp).const_mul _).2.const_mul _
theorem complexPressure_analytic : AnalyticOnNhd ℂ (complexPressure g a) strip :=
  DifferentiableOn.analyticOnNhd (fun _ hz ↦ (hasDerivAt_complexPressure h hz).differentiableAt.differentiableWithinAt) strip_open
theorem pressure_contDiff : Sm $ pressure g a := contDiff_iff_contDiffAt.mpr fun η ↦ by
  simpa using (complexPressure_analytic h η $ real_mem_strip η).contDiffAt.real_of_complex
variable (η : ℝ)
theorem integrable_kernel : Integrable fun y ↦ g y * kernel (a y) η := by
  simpa using (integrable_weighted h (k := fun a ↦ ↑(kernel a η)) $ by
    unfold kernel
    fun_prop).re
theorem hasDerivAt_pressure :
    HasDerivAt (pressure g a)
      (2 * η / (1 + η ^ 2) * ∫ y, g y * a y * kernel (a y) η) η := by
  convert (hasDerivAt_complexPressure h $ real_mem_strip η).real_of_complex using 1
  simp
  simp only [complexKernelDeriv, complexKernel_ofReal]
  norm_cast
  simp [← integral_const_mul, integral_neg]
  congr 1
  ext
  ring
end PressureDatum
-- === NavierStokes.NaturalAxisData ===
namespace NaturalAxisData

section
variable (h j σ η : ℝ)
def D := 1 / 2 - h
def A := 1 / 2 + h
def d := 1 - η ^ 2
def L := 1 - 2 * h * η ^ 2
def U := 4 * η + j
def H := D h * η + d η * U j η
def W := 1 - 4 * d η - 2 * D h * η * U j η
def chi := H h j η ^ 2 / (H h j η ^ 2 + σ ^ 2)
end
def Z h j (P : Rfn) η :=
  -A h * (1 - 2 * η * U j η) * U j η - H h j η * 4 -
    d η * deriv P η + 4 * A h * η * P η
structure SmallParameters (h j : ℝ) : Prop where
  h_pos : 0 < h
  h_le : h ≤ 1 / 1000
  j_pos : 0 < j
  j_le : j ≤ 1 / 1000
theorem d_nonneg (heta : η ∈ uIcc1) : 0 ≤ d η := by
  unfold d
  nlinarith [heta.1, heta.2]
section
variable (p : SmallParameters h j) (heta : η ∈ uIcc1)
include p heta
theorem L_pos : 0 < L h η := by
  have := d_nonneg heta
  unfold d L at *
  cases p
  nlinarith
theorem neg_W_lower_bound : 2991 / 1000 ≤ -W h j η := by
  have := d_nonneg heta
  unfold W U d D at *
  cases p
  nlinarith [mul_nonneg ‹0 < j›.le $ neg_le_iff_add_nonneg.1 heta.1]
end
theorem chi_bounds h j {σ} (hsig : 0 < σ) η :
    0 ≤ chi h j σ η ∧ chi h j σ η < 1 := by
  unfold chi
  refine ⟨?_, (div_lt_one ?_).2 $ lt_add_of_pos_right _ ?_⟩
  all_goals positivity
end NaturalAxisData
private local instance (I) (ε) : NormedAddCommGroup (AxisSpace I ε) := inferInstance
private local instance (I) (ε) : NormedSpace ℝ (AxisSpace I ε) := inferInstance
-- === NavierStokes.NaturalAxisRange ===
namespace NaturalAxisRange
open NaturalAxisData
structure Parameters (h j : ℝ) : Prop where
  h_pos : 0 < h
  h_le : h ≤ 1 / 100
  j_pos : 0 < j
  j_le : j ≤ 1 / 20
theorem ofSmall (p : SmallParameters h j) : Parameters h j := by
  cases p
  constructor
  all_goals linarith
instance : CoeOut (SmallParameters h j) (Parameters h j) := ⟨ofSmall⟩
theorem base_source_lower (p : SmallParameters h j)
    (hetaq2 : η ∈ uIcc1) :
    29 / 10 < -W h j η - h * (1 - 2 * η * U j η) := by
  unfold W U d D
  cases p
  nlinarith [neg_le_iff_add_nonneg.1 hetaq2.1]
end NaturalAxisRange
-- === NavierStokes.AxisContraction ===
namespace AxisContraction
open ContinuousLinearMap (lsmul fst snd)
open AxisOperators

private def PolyBound {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] (f : E → F) : Prop :=
  ∀ R, 0 ≤ R → ∃ B L, 0 ≤ B ∧ 0 ≤ L ∧ (∀ x, norm x ≤ R → ‖f x‖ ≤ B) ∧
    ∀ x y, norm x ≤ R → norm y ≤ R → ‖f x - f y‖ ≤ L * ‖x - y‖

variable {E F G H} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]
  [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedSpace ℝ H]
theorem pb_const (c : F) : PolyBound fun _ : E ↦ c :=
  fun _ _ ↦ ⟨norm c, 0, by simp⟩
section
variable {f : E → F} {g : E → G} (hf : PolyBound f) (hg : PolyBound g)
include hf
include hg in
theorem pb_prod : PolyBound fun x ↦ (f x, g x) := fun R hR ↦ by
  choose Bf Lf hBf hLf hbf hlf using hf R hR
  choose Bg Lg hBg hLg hbg hlg using hg R hR
  use Bf ⊔ Bg, Lf ⊔ Lg, by positivity, by positivity, fun x hx ↦ max_le_max (hbf x hx) $ hbg x hx, fun x y hx hy ↦ by simpa [max_mul_of_nonneg] using max_le_max (hlf x y hx hy) $ hlg x y hx hy
include hg in
theorem pb_clm2 (M : F →L[ℝ] G →L[ℝ] H) : PolyBound fun x ↦ M (f x) $ g x := fun R hR ↦ by
  choose Bf Lf hBf hLf hbf hlf using hf R hR
  choose Bg Lg hBg hLg hbg hlg using hg R hR
  use norm M * Bf * Bg, norm M * (Lf * Bg + Bf * Lg), by positivity, by positivity,
    fun x hx ↦ M.le_of_opNorm₂_le_of_le le_rfl (hbf x hx) $ hbg x hx
  intro x y hx hy
  have := norm_add_le_of_le (M.le_of_opNorm₂_le_of_le le_rfl (hlf x y hx hy) $ hbg x hx) $ M.le_of_opNorm₂_le_of_le le_rfl (hbf y hy) $ hlg x y hx hy
  simp at this
  linarith
theorem pb_clm (T : LinR F G) : PolyBound fun x ↦ T $ f x := by
  simpa using pb_clm2 (pb_const 1) hf $ (lsmul ℝ ℝ).flip T
theorem pb_add (hk : PolyBound k) : PolyBound fun x ↦ f x + k x := by
  simpa using pb_clm (pb_prod hf hk) $ fst ℝ F F + snd ℝ F F
end

structure NaturalOperators (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  product : V →L[ℝ] V →L[ℝ] V
  (average primitive parameterPrimitive mulY j1 j2 : LinR V V)
  (param1 param2 dot1 dot2 mixed1 mixed2 : V →L[ℝ] V →L[ℝ] V)

structure AxisData (V : Type*) where
  (A D h : ℝ)
  (one eta d inverseL uStar uStarEta wStar hStar normalizedGradient zStar : V)

variable {V} [NormedAddCommGroup V] [NormedSpace ℝ V] (O : NaturalOperators V) (d : AxisData V) (S : LinR V V)
open NaturalOperators AxisData
def angularLinearCoefficient := wStar d + h d • one d - (2 * h d) • product O d.eta d.uStar
def angularQuadraticCoefficient := product O d.d d.normalizedGradient
def averageCoefficient := (2 * D d) • eta d
def angularSlowCoefficient := (2 * h d) • eta d
def axialLinearCoefficient := A d • one d - (4 * A d) • product O d.eta d.uStar + product O d.d d.uStarEta
def axialQuadraticCoefficient := (2 * A d) • eta d
def naturalRemainder (t : ℝ) a (x : V × V) :=
  let φ := x.1
  let u := x.2
  let bu := average O u
  let source := product O (product O a a) $ product O φ φ
  (S $ product O d.inverseL $ j2 O (product O (angularLinearCoefficient O d) φ) + dot2 O d.wStar φ +
      param2 O φ d.hStar + j2 O (product O (product O (angularQuadraticCoefficient O d) u) φ) -
      t • (j2 O (product O (product O (averageCoefficient d) bu + product O (angularSlowCoefficient d) u) φ) +
        param2 O bu (product O d.d φ) + dot2 O (product O (averageCoefficient d) bu) φ +
        product O d.d (mixed2 O bu φ) - param2 O φ (product O d.d u)),
    product O d.inverseL $ j1 O (product O (axialLinearCoefficient O d) u) + dot1 O d.wStar u + param1 O u d.hStar -
      t • (j1 O (product O (axialQuadraticCoefficient d) $ product O u u) +
        dot1 O (product O (averageCoefficient d) bu) u + product O d.d (mixed1 O bu u) - param1 O u (product O d.d u)) +
      j1 O (-product O ((4 * A d) • eta d) (primitive O source) +
        product O d.d (parameterPrimitive O source) - product O ((2 : ℝ) • eta d) (mulY O source)))
def referencePair := (S d.one, -(1 / 2 : ℝ) • j1 O (product O d.inverseL d.zStar))

theorem naturalRemainder_polyBound :
    PolyBound fun p : ℝ × V × V × V ↦ naturalRemainder O d S p.1 p.2.1 p.2.2 := by
  simp only [naturalRemainder, sub_eq_add_neg, ← ContinuousLinearMap.lsmul_apply (𝕜 := ℝ), ← neg_apply]
  repeat' (first
    | exact pb_const _ | apply pb_prod | apply pb_add | apply pb_clm2 | apply pb_clm
    | exact fun R hR ↦ ⟨R, 1, hR, zero_le_one, fun x ↦ le_trans (by simp [Prod.norm_def]), fun x y _ _ ↦ by simp [Prod.norm_def]⟩)

def remainderBound (R M : ℝ) :=
  Classical.choose $ naturalRemainder_polyBound O d S (1 ⊔ (M ⊔ R)) $ by positivity

attribute [irreducible] remainderBound

theorem natural_axis_profiles [CompleteSpace V] x0q M :
    ∃ Lam0, ∀ Λ ≥ Lam0, ∀ a, norm a ≤ M →
      ∃ x, ‖x - x0q‖ ≤ 1 ∧
        ‖x - x0q‖ ≤ remainderBound O d S (norm x0q + 1) M / (2 * Λ) ∧ x0q + (1 / (2 * Λ)) • naturalRemainder O d S (1 / Λ) a x = x := by
  choose L hB hL hbd hlip using Classical.choose_spec $ naturalRemainder_polyBound O d S (max 1 $ max M $ norm x0q + 1) $ by positivity
  rw [← remainderBound] at *
  set B := remainderBound O d S (norm x0q + 1) M
  use 1 + B + L
  intro Λ hLam a ha
  set N := naturalRemainder O d S (1 / Λ) a
  have hL1 : 1 ≤ Λ := by linarith
  have hmem {x} (hx : x ∈ closedBall x0q 1) : ‖(1 / Λ, a, x)‖ ≤ _ :=
    max_le_max (by simpa using inv_le_one_of_one_le₀ $ le_trans hL1 $ le_abs_self Λ) $ max_le_max ha $ norm_le_of_mem_closedBall hx
  have key x (hx : x ∈ closedBall x0q 1) :
      ‖(1 / (2 * Λ)) • N x‖ ≤ B / (2 * Λ) := by
    rw [norm_smul_of_nonneg $ by positivity, one_div_mul_eq_div]
    gcongr
    exact hbd (1 / Λ, a, x) $ hmem hx
  choose x hx hfix _ using ContractingWith.exists_fixedPoint'
    (f := (x0q + (1 / (2 * Λ)) • N ·))
    isClosed_closedBall.isComplete
    (fun x hx ↦ le_of_eq_of_le (dist_self_add_left _ _) $ le_trans (key x hx) $ div_le_one_of_le₀ (by linarith) $ by positivity)
    ⟨one_half_lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hl := hlip _ _ (hmem x.2) $ hmem y.2
      simp [-one_div] at hl
      simp [Subtype.dist_eq, dist_eq_norm, ← smul_sub, norm_smul]
      rw [abs_of_pos $ by positivity]
      field_simp
      nlinarith [norm_nonneg $ x.1 - y.1]⟩
    (mem_closedBall_self zero_le_one) $ edist_ne_top _ _
  use x, mem_closedBall_iff_norm.1 hx, eq_sub_of_add_eq' hfix ▸ key x hx, hfix

variable (I : Window) {ε : ℝ} (heq3 : 0 < ε)
def coefficientOperators : NaturalOperators (AxisSpace I ε) :=
  ⟨product I heq3, average I heq3, primitive I heq3, parameterPrimitive I heq3, mulY I heq3,
    regularInverse I heq3 1 le_rfl, regularInverse I heq3 2 one_le_two,
    inverseParamProduct I heq3 1 le_rfl, inverseParamProduct I heq3 2 one_le_two,
    inverseDotProduct I heq3 1 le_rfl, inverseDotProduct I heq3 2 one_le_two,
    inverseMixed I heq3 1 le_rfl, inverseMixed I heq3 2 one_le_two⟩
end AxisContraction
-- === NavierStokes.NaturalAxisBridge ===
namespace NaturalAxisBridge
open AxisContraction AxisEvaluationAlgebra AxisOperators AxisResolvent AxisEvaluation
variable (F : R2 → ℝ) (p : R2)
variable {I} {ε : ℝ} (heq3 : 0 < ε)
variable (I) in
def referenceCoefficients χ d :=
  referencePair (coefficientOperators I heq3) d
    $ naturalResolvent I heq3 χ
end NaturalAxisBridge
-- === NavierStokes.AxisReference ===
namespace AxisReference
open AxisEvaluation
def stabilityScale ε K :=
  1 + 500 * (jetBound ε 5 0 0 + jetBound ε 5 1 0) * K
end AxisReference
-- === NavierStokes.NaturalAxisCoefficients ===
namespace NaturalAxisCoefficients
open Complex AnalyticCoefficientBounds AnalyticPrimitive NaturalAxisBridge NaturalAxisData NaturalAxisRange PressureDatum Real Admissible
def window : Window := ⟨-11 / 10, 11 / 10, by norm_num⟩
theorem original_interval_interior :
    uIcc1 ⊆ Ioo window.left window.right := by
  unfold window
  grind
def complexD (z : ℂ) := 1 - z ^ 2
inductive Field
  | one | eta | d | inverseL | uStar | uStarEta | wStar | hStar | zStar | chi | gradient
  deriving DecidableEq
variable (h j σ : ℝ)
def complexL z := 1 - 2 * (h : ℂ) * z ^ 2
def complexU z := 4 * z + (j : ℂ)
def complexH z :=
  ↑(D h) * z + complexD z * complexU j z
def denominator z := complexH h j z ^ 2 + ↑σ ^ 2
def complexGradient z :=
  -complexL h z * complexH h j z / denominator h j σ z
def realGradient x :=
  -L h x * H h j x /
    (H h j x ^ 2 + σ ^ 2)
theorem L_pos_on_window {h j} (hp : Parameters h j) (hx : x ∈ interval window) : 0 < L h x := by
  simp [window, interval, L] at *
  cases hp
  nlinarith
section
variable (x : ℝ)
@[simp] theorem denominator_ofReal :
    denominator h j σ ↑x = ↑(H h j x ^ 2 + σ ^ 2) := by
  unfold denominator complexH complexD complexU H d U
  simp
@[simp] theorem complexGradient_ofReal :
    complexGradient h j σ ↑x = ↑(realGradient h j σ x) := by
  unfold complexGradient realGradient complexL L complexH complexD complexU
  simp [H, d, U]
end
def axisPhase :=
  primitive $ complexGradient h j σ
def realPhase x :=
  x * ∫ t in 0..1, realGradient h j σ (t * x)
@[simp] theorem axisPhase_ofReal (x : ℝ) :
    axisPhase h j σ ↑x = ↑(realPhase h j σ x) := by
  unfold axisPhase primitive realPhase
  simp [← ofReal_mul, intervalIntegral.integral_ofReal]
def regularSet :=
  strip ∩ {z | complexL h z ≠ 0} ∩ {z | denominator h j σ z ≠ 0}
theorem regularSet_open : IsOpen $ regularSet h j σ := by
  unfold regularSet complexL denominator complexH complexD complexU
  apply_rules [IsOpen.inter, isOpen_ne_fun, strip_open]
  all_goals fun_prop
theorem real_mem_regularSet {h j σ} (hp : Parameters h j) (hsig : 0 < σ) (hx : x ∈ interval window) :
    ↑x ∈ regularSet h j σ :=
  ⟨⟨real_mem_strip x, by simpa [complexL, L] using ofReal_ne_zero.2 $ ne_of_gt $ L_pos_on_window hp hx⟩, by
    simp only [mem_setOf_eq, denominator_ofReal, ofReal_ne_zero]
    positivity⟩
def realField (P : Rfn) : Field → Rfn
  | .one => fun _ ↦ 1
  | .eta => (·)
  | .d => d
  | .inverseL => fun x ↦ (L h x)⁻¹
  | .uStar => U j
  | .uStarEta => fun _ ↦ 4
  | .wStar => W h j
  | .hStar => H h j
  | .zStar => Z h j P
  | .chi => chi h j σ
  | .gradient => realGradient h j σ
structure CoefficientFamily (h j σ : ℝ) (P : Rfn) where
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  elements : Field → AxisSpace window epsilon
  coefficient_eq : ∀ k n x, x ∈ interval window →
    coefficient (elements k) n x =
      if n = 0 then realField h j σ P k x else 0
variable {h j σ} (v : CoefficientFamily h j σ P)
def CoefficientFamily.axisData : AxisContraction.AxisData (AxisSpace window v.epsilon) :=
  ⟨A h, D h, h, elements v .one, elements v .eta, elements v .d, elements v .inverseL, elements v .uStar,
    elements v .uStarEta, elements v .wStar, elements v .hStar, elements v .gradient, elements v .zStar⟩
variable (k)
theorem CoefficientFamily.radiallyConstant :
    RadiallyConstant $ elements v k :=
  by simp +contextual [RadiallyConstant, coefficient_eq v]
theorem CoefficientFamily.value (hx : x ∈ interval window) :
    inputValue (elements v k) x =
      realField h j σ P k x := (coefficient_eq v k 0 x hx).trans $ ite_eq_left rfl
structure AnalyticInputs (h j σ : ℝ) (P : Rfn) where
  coefficients : CoefficientFamily h j σ P
  radius : ℝ
  radius_gap : coefficients.epsilon < radius
  compactSet : Set ℂ
  isCompact : IsCompact compactSet
  covers : ∀ x ∈ interval window, closedBall ↑x radius ⊆ compactSet
  phase_analytic : AnalyticOnNhd ℂ (axisPhase h j σ) compactSet
  phase_derivative : ∀ z ∈ compactSet,
    HasDerivAt (axisPhase h j σ) (complexGradient h j σ z) z
variable (d : AnalyticInputs h j σ P)
protected abbrev AnalyticInputs.epsilon := d.coefficients.epsilon
protected abbrev AnalyticInputs.epsilon_pos := d.coefficients.epsilon_pos
theorem AnalyticInputs.radius_pos : 0 < radius d :=
  lt_trans d.epsilon_pos d.radius_gap
theorem AnalyticInputs.real_mem_compact (hx : x ∈ interval window) :
    ↑x ∈ compactSet d :=
  covers d x hx $ mem_closedBall_self d.radius_pos.le
def realAmplitude h j σ Λ C x := rexp (Λ * realPhase h j σ x) / C
include d in
theorem AnalyticInputs.realAmplitude_hasDerivAt Λ C {x} (hx : x ∈ interval window) :
    HasDerivAt (realAmplitude h j σ Λ C)
      (Λ * realGradient h j σ x * realAmplitude h j σ Λ C x) x := by
  convert! (((show HasDerivAt (realPhase h j σ) _ x by
      simpa using
        (phase_derivative d x $ real_mem_compact d hx).real_of_complex).const_mul Λ).exp).div_const C using 1
  unfold realAmplitude
  ring
def AnalyticInputs.normalizationThreshold (Λ : ℝ) : ℝ :=
  exp $ Λ * realPartSup (axisPhase h j σ) d.compactSet
theorem ideal_prefix_analytic_inputs {g cap a h j} (hsmall : Parameters h j) {B} (hp : Admissible g a cap)
    (hB : 2 ≤ B) (hg : ∀ y ≤ 0, g y = B ^ 2 * rexp (1 / 5 * y)) (ha : ∀ y ≤ 0, a y = 1) :
    ∃ δ σ, 0 < δ ∧ 0 < σ ∧
      (∀ x ∈ uIcc1, |Z h j (pressure g a) x| ≤ δ → 99 / 100 < chi h j σ x) ∧
      Nonempty (AnalyticInputs h j σ $ pressure g a) := by
  have hAI σ (hsig : 0 < σ) : Nonempty $ AnalyticInputs h j σ $ pressure g a := by
    let F : Field → ℂ → ℂ := (·.rec 1 id complexD (complexL h)⁻¹ (complexU j) 4
      (1 - 4 * complexD - (2 * D h : ℂ) • id * complexU j) (complexH h j)
      (-↑(A h) • (1 - 2 * id * complexU j) * complexU j - complexH h j * 4 - complexD * deriv (complexPressure g a) + (4 * A h : ℂ) • id * complexPressure g a)
      (complexH h j ^ 2 / denominator h j σ) $ complexGradient h j σ)
    have hF k : AnalyticOnNhd ℂ (F k ·) (regularSet h j σ) := fun z ⟨⟨hz, hL⟩, hden⟩ ↦ by
      have hP := complexPressure_analytic hp z hz
      unfold F complexGradient denominator complexH complexD complexL complexU
      cases k
      all_goals
        dsimp
        fun_prop (disch := assumption)
    let R := ofReal '' interval window
    have hR : IsCompact R := isCompact_Icc.image continuous_ofReal
    choose ρ hd' hUreg using hR.exists_thickening_subset_open (regularSet_open h j σ) $ image_subset_iff.2 fun _ ↦ real_mem_regularSet hsmall hsig
    have hKU := cthickening_subset_thickening' hd' (half_lt_self hd') R
    have h4 := half_pos $ half_pos hd'
    have h5 := half_lt_self $ half_pos hd'
    have hsub : closedTube window (ρ / 2) ⊆ _ := fun _ ⟨x, hx, hz⟩ ↦ closedBall_subset_cthickening (mem_image_of_mem ofReal hx) _ hz
    choose b hb using fun k ↦ hR.cthickening.exists_bound_of_continuousOn ((hF k).mono $ subset_trans hKU hUreg).continuousOn
    have hu k : UnitHolomorphic window (ρ / 2) (F k · / ↑(1 ⊔ b k)) := ⟨((hF k).mono $ subset_trans hsub $ subset_trans hKU hUreg).div_const, fun z hz ↦ by
      rw [norm_div, Complex.norm_of_nonneg ?_, div_le_one ?_]
      grind
      all_goals positivity⟩
    have hg := ((hF .gradient).mono hUreg).differentiableOn
    have hP z (hz : z ∈ thickening ρ R) : HasDerivAt (primitive $ F .gradient) (F .gradient z) z := by
      have hc := ((convex_Icc window.left window.right).linear_image ofRealCLM.toLinearMap).thickening ρ
      choose f hf using hc.exists_forall_hasDerivWithinAt hg
      have hd {w} (hw : w ∈ thickening ρ R) := (hf w hw).hasDerivAt $ isOpen_thickening.mem_nhds hw
      refine ((hd hz).sub_const $ f 0).congr_of_eventuallyEq $ eventually_of_mem (isOpen_thickening.mem_nhds hz) fun w hw ↦ ?_
      have hseg {t : ℝ} (ht : t ∈ uIcc 0 1) := hc.smul_mem_of_zero_mem (self_subset_thickening hd' R ⟨0, by
        unfold window interval
        norm_num, rfl⟩) hw $ by simpa using ht
      have := hg.continuousOn
      unfold primitive
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ (hd $ hseg ht).scomp t $ (hasDerivAt_id t).smul_const w)
        (ContinuousOn.intervalIntegrable $ by fun_prop (disch := exact fun _ ↦ hseg))
    refine ⟨⟨⟨_, h4, fun k ↦ (1 ⊔ b k) • (hu k).toAxisSpace h4 h5, fun k n x hx ↦ ?_⟩, _, h5, _, hR.cthickening, fun x hx ↦ closedBall_subset_cthickening (mem_image_of_mem ofReal hx) _,
        (DifferentiableOn.analyticOnNhd (fun z hz ↦ (hP z hz).differentiableAt.differentiableWithinAt) isOpen_thickening).mono hKU,
        fun z hz ↦ hP z $ hKU hz⟩⟩
    rw [coefficient, Submodule.coe_smul, jet_smul, ← coefficient, (hu k).coefficient_toAxisSpace h4 h5 n hx, show F k x = ↑(realField h j σ (pressure g a) k x) by
      have hp' := (hasDerivAt_pressure hp x).ofReal_comp.unique $ by simpa using ((complexPressure_analytic hp x $ real_mem_strip x).differentiableAt.hasDerivAt).comp_ofReal
      unfold F realField Z chi W complexH complexD complexU complexL L
      cases k
      all_goals simp [H, d, U, ← hp', (hasDerivAt_pressure hp x).deriv, mul_assoc], div_ofReal_re, ofReal_re]
    grind
  cases hsmall
  have hroot η (hE : η ∈ uIcc1) (hz : H h j η = 0) : j / 10 < Z h j (pressure g a) η := by
    have hd' := d_nonneg hE
    rw [Z, hz]
    unfold H d U D A at *
    have : η < 0 := by
      by_contra! hn
      nlinarith [mul_nonneg hn hd']
    have : pressure g a η ≤ -1 := by
      have hle := setIntegral_le_integral (s := Iic 0) (integrable_kernel hp η) $ ae_of_all _ fun y ↦ mul_nonneg (nonneg hp y) $ exp_nonneg _
      rw [show (∫ y in Iic 0, g y * kernel (a y) η) = 5 * B ^ 2 * kernel 1 η by
        rw [← ideal_prefix_mass, ← integral_mul_const]
        exact setIntegral_congr_fun measurableSet_Iic fun y hy ↦ by grind, kernel_one] at hle
      unfold pressure
      nlinarith [pow_le_pow_left₀ zero_le_two hB 2, show 1 / 2 ≤ (1 + η ^ 2)⁻¹ by
        field_simp
        linarith]
    have : -j / 4 < η ∧ η < -j / 5 := by
      constructor
      all_goals nlinarith
    have : j / 5 < -(1 - 2 * η * (4 * η + j)) * (4 * η + j) + 4 * η * pressure g a η := by
      nlinarith [show 1 - 2 * η * (4 * η + j) ≤ 2 by nlinarith]
    have : deriv (pressure g a) η ≤ 0 := by
      rw [(hasDerivAt_pressure hp η).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) $ by positivity) $ integral_nonneg fun y ↦ mul_nonneg (mul_nonneg (nonneg hp y) $ exponent_nonneg hp y) $ exp_nonneg _
    nlinarith [mul_nonneg hd' $ neg_nonneg.2 this]
  have hK : IsCompact (uIcc1 ∩ {η | |Z h j (pressure g a) η| ≤ j / 10}) := isCompact_Icc.inter_right $ isClosed_le (by
      have := (pressure_contDiff hp).continuous_deriv $ by simp
      have := (pressure_contDiff hp).continuous
      unfold Z H U d
      fun_prop) continuous_const
  choose m hm hbound using hK.exists_forall_le' ((show Continuous (H h j) by
    unfold H d U
    fun_prop).pow 2).continuousOn fun η h ↦ sq_pos_of_ne_zero $ by grind
  refine ⟨j / 10, sqrt m / 20, by positivity, by positivity, ?_, hAI _ $ by positivity⟩
  intro η hE hZ
  have : m ≤ H h j η ^ 2 := hbound η ⟨hE, hZ⟩
  unfold chi
  field_simp
  grind
end NaturalAxisCoefficients
-- === NavierStokes.NaturalProfile ===
namespace NaturalProfile
open NaturalAxisBridge NaturalAxisCoefficients AxisEvaluation NaturalAxisData AxisContraction AxisResolvent AnalyticCoefficientBounds
variable {p : R2} {F : R2 → ℝ} {a P0 b : Rfn} {h j σ Λ}
section
variable (Λ)
def rescalePoint (p : R2) : R2 := (Λ * p.1, p.2)
def domain :=
  rescalePoint Λ ⁻¹' strip window 20
def pullback (F : R2 → ℝ) p := F $ rescalePoint Λ p
end
def affineProfile (b : Rfn) c Λ F p :=
  b p.2 + c * pullback Λ F p
def angularProfile (a : Rfn) Λ Φ p :=
  a p.2 * pullback Λ Φ p
theorem domain_isOpen Λ : IsOpen $ domain Λ :=
  (strip_isOpen window).preimage $ by
    unfold rescalePoint
    fun_prop
theorem affineProfile_partialY :
    (∀ {b c}, partialY (affineProfile b c Λ F) p = c * Λ * partialY F (rescalePoint Λ p)) ∧ ∀ {a}, partialY (angularProfile a Λ F) p = a p.2 * Λ * partialY F (rescalePoint Λ p) := by
  unfold affineProfile angularProfile pullback rescalePoint partialY
  simp [deriv_comp_mul_left Λ fun Y ↦ F (Y, p.2), mul_assoc]
theorem uStar_hasDerivAt j η : HasDerivAt (U j) 4 η :=
  (hasDerivAt_const_mul 4).add_const j
theorem uStar_smooth j : Sm $ U j := by
  unfold Sm U
  fun_prop
section
variable (h)
def transportW V p :=
  1 - 2 * D h * p.2 * V p - d p.2 * partialEta V p
def transportH (U : R2 → ℝ) p :=
  D h * p.2 + d p.2 * U p
end
section
variable {b' : ℝ} (hF : SmOn F $ strip window 20)
include hF
theorem affineProfile_partialEta c Λ (hp : p ∈ domain Λ) (hb : HasDerivAt b b' p.2) :
    partialEta (affineProfile b c Λ F) p = b' + c * partialEta F (rescalePoint Λ p) := (hb.add $ (((hF.contDiffAt $ (strip_isOpen window).mem_nhds hp).comp p.2 $ contDiffAt_const.prodMk contDiffAt_id).differentiableAt $ by norm_num).hasDerivAt.const_mul c).deriv
theorem pullback_smooth :
    SmOn (pullback Λ F) $ domain Λ :=
  hF.comp (by
    unfold rescalePoint
    fun_prop) fun _ ↦ id
theorem angularProfile_partialEta (hp : p ∈ domain Λ) (ha : HasDerivAt a a' p.2) :
    partialEta (angularProfile a Λ F) p =
      a' * F (rescalePoint Λ p) + a p.2 * partialEta F (rescalePoint Λ p) := (ha.mul (((hF.contDiffAt $ (strip_isOpen window).mem_nhds hp).comp p.2 $ contDiffAt_const.prodMk contDiffAt_id).differentiableAt $ by norm_num).hasDerivAt).deriv
end
theorem transportH_reconstruct :
    transportH h (affineProfile (U j) c Λ u) p =
      H h j p.2 + c * d p.2 * u (rescalePoint Λ p) := by
  unfold transportH affineProfile pullback H
  ring
theorem gradient_identity h j σ η :
    H h j η * realGradient h j σ η =
      -L h η * chi h j σ η := by
  unfold realGradient chi
  ring
structure IsNaturalSolution (h j Λ : ℝ) (P0 a₀ : Rfn)
    (f U V Pr : R2 → ℝ) : Prop where
  f_smooth : SmOn f $ domain Λ
  U_smooth : SmOn U $ domain Λ
  average_smooth : SmOn V $ domain Λ
  pressure_smooth : SmOn Pr $ domain Λ
  U_axis : ∀ η ∈ Ioo window.left window.right, U (0, η) = NaturalAxisData.U j η
  average_axis : ∀ η ∈ Ioo window.left window.right, V (0, η) = NaturalAxisData.U j η
  pressure_equation : ∀ p ∈ domain Λ, partialY Pr p = f p ^ 2
  average_integral : ∀ p ∈ domain Λ,
    p.1 * V p = ∫ X in 0..p.1, U (X, p.2)
  pressure_integral : ∀ p ∈ domain Λ,
    Pr p - P0 p.2 = ∫ X in 0..p.1, f (X, p.2) ^ 2
  angular_equation : ∀ p ∈ domain Λ,
    2 * L h p.2 * radialDifferential 2 f p =
      transportW h V p * (p.1 * partialY f p + f p) +
      h * (1 - 2 * p.2 * U p) * f p + transportH h U p * partialEta f p
  axial_equation : ∀ p ∈ domain Λ,
    2 * L h p.2 * radialDifferential 1 U p =
      transportW h V p * p.1 * partialY U p +
      A h * (1 - 2 * p.2 * U p) * U p +
      transportH h U p * partialEta U p + d p.2 * partialEta Pr p -
      4 * A h * p.2 * Pr p - 2 * p.2 * p.1 * partialY Pr p
theorem domain_segment (hp : p ∈ domain Λ) {X} (hX : X ∈ uIcc 0 p.1) : (X, p.2) ∈ domain Λ :=
  ⟨ordConnected_Ioo.uIcc_subset (x := 0) (by norm_num) hp.1 $ by
    unfold rescalePoint
    simpa using mem_image_of_mem (Λ * ·) hX, hp.2⟩
theorem radialDifferential_pullback G b c r (hG : ∀ Y, G (Y, p.2) = b + c * pullback Λ F (Y, p.2)) :
    radialDifferential r G p = c * Λ * radialDifferential r F (rescalePoint Λ p) := by
  unfold radialDifferential partialY
  simp [hG, pullback, rescalePoint, iteratedDeriv_succ, deriv_comp_mul_left Λ fun Y ↦ F (Y, p.2), deriv_comp_mul_left Λ $ deriv fun Y ↦ F (Y, p.2)]
  ring
def profileErrorConstant {h j σ P0} (d : AnalyticInputs h j σ P0) :=
  remainderBound (coefficientOperators window d.epsilon_pos)
    d.coefficients.axisData
    (naturalResolvent window d.epsilon_pos $ d.coefficients.elements .chi)
    (‖referenceCoefficients window d.epsilon_pos (d.coefficients.elements .chi) d.coefficients.axisData‖ + 1)
    $ radiusLoss $ d.epsilon / d.radius
structure ProfileFamily {h j σ P0}
    (d : AnalyticInputs h j σ P0) (Λ C : ℝ) where
  (phi u average pressure : R2 → ℝ)
  natural : IsNaturalSolution h j Λ P0 (realAmplitude h j σ Λ C)
    (angularProfile (realAmplitude h j σ Λ C) Λ phi)
    (affineProfile (U j) (1 / Λ) Λ u)
    (affineProfile (U j) (1 / Λ) Λ average)
    $ affineProfile P0 (1 / Λ) Λ pressure
  positive : ∀ p ∈ domain Λ, 0 ≤ Λ * p.1 → Λ * p.1 ≤ 41 / 10 →
    0 < angularProfile (realAmplitude h j σ Λ C) Λ phi p
  slope : ∀ η ∈ Ioo window.left window.right, 99 / 100 ≤ chi h j σ η →
    23 / 10 <
      -2 * (4 / Λ) * partialY (angularProfile (realAmplitude h j σ Λ C) Λ phi) (4 / Λ, η) /
        angularProfile (realAmplitude h j σ Λ C) Λ phi (4 / Λ, η)
variable {C} {d : AnalyticInputs h j σ P0} (F : ProfileFamily d Λ C)
def ProfileFamily.f :=
  angularProfile (realAmplitude h j σ Λ C) Λ F.phi
def ProfileFamily.U :=
  affineProfile (NaturalAxisData.U j) (1 / Λ) Λ F.u
def ProfileFamily.Ubar :=
  affineProfile (NaturalAxisData.U j) (1 / Λ) Λ F.average
def ProfileFamily.Pi :=
  affineProfile P0 (1 / Λ) Λ F.pressure
end NaturalProfile
-- === NavierStokes.NaturalEntrance ===
namespace NaturalEntrance
open NaturalProfile NaturalAxisBridge NaturalAxisCoefficients AxisEvaluation AxisOperators AxisReference NaturalAxisData NaturalAxisRange Real AnalyticCoefficientBounds AxisContraction AxisResolvent CoefficientFamily intervalIntegral AnalyticInputs UnitHolomorphic Prod Submodule
open AxisSeries (bessel_one_gt_quarter bessel_one_log_slope_gt deriv_profile)
section
variable (f U : R2 → ℝ) (p : R2)
def p1 :=
  -2 * p.1 * partialY f p / f p
def ns := -2 * partialY U p
def angularVelocity :=
  sqrt (2 * p.1) * f p
def p2 :=
  p.1 * ns U p / angularVelocity f p
def coneSize :=
  p1 f p + p2 f U p ^ 2 / p1 f p
variable (h j) {σ η : ℝ} (hsigq : 0 < σ)
include hsigq
theorem realGradient_continuous :
    Continuous $ realGradient h j σ := by
  unfold realGradient L H d U
  fun_prop (disch :=
    intro
    positivity)
theorem chi_continuous :
    Continuous $ chi h j σ := by
  unfold chi H d U
  fun_prop (disch :=
    intro
    positivity)
variable (hchi : chi h j σ η = 0)
include hchi
theorem chi_zero_imp_H_zero : H h j η = 0 := sq_eq_zero_iff.1 $ (div_eq_zero_iff.1 hchi).resolve_right $ by positivity
theorem gradient_zero_of_chi_zero : realGradient h j σ η = 0 := by
  simp [realGradient, chi_zero_imp_H_zero h j hsigq hchi]
end
theorem compact_absorption [TopologicalSpace K] [CompactSpace K]
    (χ R : K → ℝ) (hchiq : Continuous χ) (hR : Continuous R)
    (hnonneg : ∀ p, 0 ≤ χ p) b (hzero : ∀ p, χ p = 0 → b < R p) :
    ∃ M, 0 < M ∧ ∀ Λ, M ≤ Λ → ∀ p, b < Λ * χ p + R p := by
  choose a ha using isCompact_univ.elim_directed_cover ({p | b < · * χ p + R p}) (fun a ↦ isOpen_lt continuous_const $ by fun_prop) (fun p _ ↦ mem_iUnion.2 ⟨(b - R p + 1) / χ p, by
    by_cases hp : χ p = 0
    all_goals simp_all
    linarith⟩) $ Monotone.directed_le fun a a' h p hp ↦ by
    simp at *
    nlinarith [hnonneg p]
  use a ⊔ 1, by positivity
  intro Λ hL p
  nlinarith [hnonneg p, le_of_max_le_left hL, show b < _ from ha $ mem_univ p]
theorem compact_small_perturbation [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [ProperSpace E] (F : K × E → ℝ) (hF : Continuous F)
    {ε} (heq3 : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ p e, norm e < δ → |F (p, e) - F (p, 0)| < ε := by
  choose δ hd h using Metric.eventually_nhds_iff.1 $ tendstoUniformly_iff.1 ((hF.comp continuous_swap).tendstoUniformly (fun e p ↦ F (p, e)) 0) ε heq3
  use δ, hd
  intro p e he
  simpa [dist_eq, abs_sub_comm] using h (mem_ball_zero_iff.2 he) p
def entranceSet : Set R2 := Icc 0 (41 / 10) ×ˢ uIcc1
instance : CompactSpace entranceSet :=
  isCompact_iff_compactSpace.mp $ isCompact_Icc.prod isCompact_Icc
theorem entrance_mem_strip (hp : p ∈ entranceSet) :
    p ∈ strip window 20 := by
  unfold entranceSet strip window at *
  grind
theorem entrance_abs_le_five (hp : p ∈ entranceSet) : abs p.1 ≤ 5 := by grind [entranceSet]
abbrev CoefficientPair ε :=
  AxisSpace window ε × AxisSpace window ε
def sourceJets (heq3 : 0 < ε) (x : CoefficientPair ε) (p : R2) : Fin 6 → ℝ :=
  ![mixedSeries x.1 0 0 p,
    mixedSeries x.1 1 0 p,
    mixedSeries x.1 0 1 p,
    mixedSeries x.2 0 0 p,
    mixedSeries (average window heq3 x.2) 0 0 p,
    mixedSeries (average window heq3 x.2) 0 1 p]
theorem sourceJets_continuous (heq3 : 0 < ε) x :
    Continuous fun p : entranceSet ↦ sourceJets heq3 x p :=
  continuous_pi fun i ↦ by
    fin_cases i
    all_goals exact continuous_iff_continuousAt.2 fun p ↦ (mixedSeries_smooth heq3 _ _ _ $ entrance_mem_strip p.2).continuousAt.comp continuousAt_subtype_val
def sourceRemainder h j σ Y η t (v : Fin 6 → ℝ) :=
  let phi := 1 / 8 ⊔ v 0
  (t * (2 * D h * η * v 4 + d η * v 5) - W h j η) * (1 + Y * v 1 / phi) - h * (1 - 2 * η * (U j η + t * v 3)) - (H h j η + t * d η * v 3) * (v 2 / phi) -
      d η * v 3 * realGradient h j σ η
variable {h j σ} (v : CoefficientFamily h j σ P0)
def referencePair :
    CoefficientPair v.epsilon :=
  referenceCoefficients window v.epsilon_pos (elements v .chi) v.axisData
theorem referenceCoefficients_profile_eq_series (hE : η ∈ interval window) Y :
    profile (referencePair v).1 (Y, η) = AxisSeries.profile (chi h j σ η) Y := by
  have hchiq := radiallyConstant v .chi
  have he := radiallyConstant v .one
  have hc := coefficient_eq v .chi 0 η hE
  have he0 := coefficient_eq v .one 0 η hE
  unfold referencePair referenceCoefficients AxisContraction.referencePair axisData profile RadiallyConstant coefficient realField at *
  rcases v with ⟨ε, heq3, el, _⟩
  dsimp only at *
  generalize el .chi = χ, el .one = e at *
  have heq n := congrArg (coefficient · n η) $ naturalResolvent_equation window heq3 χ e
  unfold coefficient at heq
  apply tsum_congr
  intro n
  rw [show jet (weight ε) (naturalResolvent window heq3 χ e).1 n 0 η = AxisSeries.term 1 n (chi h j σ η / 2) by
    induction n
    simpa [naturalOperator, jet_regularInverse_zero, hE, he0, AxisSeries.term] using heq 0
    rename_i n ih
    have := heq $ n + 1
    have h2 := coefficient_product_constant heq3 χ (naturalResolvent window heq3 χ e) hchiq n hE
    simp [naturalOperator, coefficient, inputJet, jet_regularInverse_succ, hE] at this h2
    rw [h2, hc, he (n + 1) n.succ_ne_zero η hE, ih] at this
    rw [eq_neg_of_add_eq_zero_left this]
    simp [Nat.factorial_succ, radialDivisor, AxisSeries.term]
    grind]
  unfold AxisSeries.term
  ring
theorem reference_phiY_zero
    (p : entranceSet) (hchi : chi h j σ p.val.2 = 0) :
    sourceJets v.epsilon_pos (referencePair v) p 1 = 0 := by
  have hp := entrance_mem_strip p.property
  simp [sourceJets, ← partialY_profile v.epsilon_pos _ hp, partialY, referenceCoefficients_profile_eq_series v $ Ioo_subset_Icc_self hp.2, hchi, deriv_profile]
open AxisEvaluationAlgebra ContinuousLinearMap in
theorem integrated_solution {heq3 : 0 < epsilon v} (ha : RadiallyConstant a)
    (hfix : referencePair v + (1 / (2 * Λ)) • naturalRemainder (coefficientOperators window heq3) v.axisData (naturalResolvent window heq3 $ elements v .chi) (1 / Λ) a x = x)
    (hsmall : Parameters h j) (hL2 : 0 < Λ) (hP0 : Sm P0) (haSmooth : SmOn a0 window.interval)
    (had : ∀ η ∈ interval window, HasDerivAt a0 (Λ * realGradient h j σ η * a0 η) η)
    (hav : ∀ x ∈ interval window, inputValue a x = a0 x) :
    IsNaturalSolution h j Λ P0 a0 (angularProfile a0 Λ $ profile x.1)
      (affineProfile (U j) (1 / Λ) Λ $ profile x.2)
      (affineProfile (U j) (1 / Λ) Λ $ profile $ average window heq3 x.2)
      $ affineProfile P0 (1 / Λ) Λ $ profile $ primitive window heq3 $ product window heq3 (product window heq3 a a) $ product window heq3 x.1 x.1 := by
  have hu := congrArg snd hfix
  simp only [referencePair, referenceCoefficients, AxisContraction.referencePair, snd_add, smul_snd] at hu
  constructor
  exact (haSmooth.comp contDiff_snd.contDiffOn fun _ hp ↦ Ioo_subset_Icc_self hp.2).mul $ pullback_smooth $ profile_smooth heq3 _
  iterate 2 exact ((uStar_smooth j).comp contDiff_snd).contDiffOn.add $ contDiffOn_const.mul $ pullback_smooth $ profile_smooth heq3 _
  exact (hP0.comp contDiff_snd).contDiffOn.add $ contDiffOn_const.mul $ pullback_smooth $ profile_smooth heq3 _
  all_goals intro p hp
  iterate 2
    replace hE : p ∈ interval window := Ioo_subset_Icc_self hp
    have := congrArg (coefficient · 0 p) hu
    unfold coefficient naturalRemainder coefficientOperators product inverseParamProduct inverseDotProduct inverseMixed differentialLift at this
    simp only [inputJet, coe_add, Submodule.coe_sub, coe_smul, jet_add, jet_sub, jet_smul, productFamily, jetProduct, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, jet_regularInverse_zero, jet_bilinearLift, differentialFamily, hE] at this
    unfold affineProfile pullback rescalePoint profile coefficient
    simp [zero_pow_eq, AxisOperators.average, rowLift, jet_rowVal, hE, ne_of_gt hL2]
    linear_combination -this
  all_goals
    have hq : (Λ * p.1, p.2) ∈ strip window 20 := hp
    have hetaq2 : p.2 ∈ interval window := Ioo_subset_Icc_self hp.2
    have h1 := hp
  on_goal 2 =>
    dsimp only [affineProfile]
    rw [integral_add intervalIntegrable_const ?_, intervalIntegral.integral_const_mul]
    have := (profile_mulY heq3 hq hetaq2 x.2).2.symm.trans $ primitive_integral heq3 hq hetaq2 _
    simp [integral_comp_mul_left (fun Y ↦ profile x.2 (Y, p.2)) hL2.ne', pullback, rescalePoint] at this ⊢
    rw [← this]
    field_simp
    exact ((pullback_smooth $ profile_smooth heq3 _).continuousOn.comp (by fun_prop) fun _ ↦ domain_segment hp).intervalIntegrable.const_mul _
  on_goal 2 =>
    unfold affineProfile angularProfile pullback rescalePoint
    simp only [add_sub_cancel_left, primitive_integral heq3 hq hetaq2, integral_comp_mul_left (fun Y ↦ (a0 p.2 * profile x.1 (Y, p.2)) ^ 2) hL2.ne', mul_zero, smul_eq_mul, one_div]
    congr 1
    exact integral_congr fun y hy ↦ by
      have hq : (y, p.2) ∈ strip window 20 := ⟨ordConnected_Ioo.uIcc_subset (by norm_num) hp.1 hy, hp.2⟩
      simp [profile_product, profile_const, hq, hetaq2, ha, hav]
      ring
  on_goal 3 =>
    rw [radialDifferential_pullback (affineProfile _ _ _ _) (U j p.2) _ 1 fun _ ↦ rfl, affineProfile_partialEta (profile_smooth heq3 _) _ Λ hp (hP0.differentiable (by norm_num) _).hasDerivAt]
    have h1 := congrArg (radialValue 1 · (rescalePoint Λ p)) hu
  on_goal 2 =>
    rw [radialDifferential_pullback (angularProfile a0 Λ _) _ (a0 p.2) 2 fun _ ↦ (zero_add _).symm, angularProfile_partialEta (profile_smooth heq3 _) hp $ had _ hetaq2]
    have h1 := congrArg (radialValue 2 · (rescalePoint Λ p)) ((congrArg (fun y ↦ y + naturalOperator window heq3 _ y) $ (congrArg fst hfix).symm.trans $ by
      rw [map_add, map_smul]
      rfl).trans $ naturalResolvent_equation window heq3 _ (v.axisData.one + (1 / (2 * Λ)) • (naturalRemainder (coefficientOperators window heq3) v.axisData (.id ℝ _) (1 / Λ) a x).1))
  all_goals
    unfold naturalRemainder coefficientOperators angularLinearCoefficient angularQuadraticCoefficient angularSlowCoefficient axialLinearCoefficient axialQuadraticCoefficient averageCoefficient axisData inverseDotProduct inverseMixed at *
    simp only [transportW, affineProfile_partialEta (profile_smooth heq3 _) _ _ hp $ uStar_hasDerivAt _ _, smul_apply, comp_apply, id_apply, map_smul, map_add, map_sub, add_apply, sub_apply, ← neg_smul, radialValue_const, naturalOperator, (profile_mulY heq3 hq hetaq2 _).1, profile_parameterPrimitive, primitive_Y_value, radialValue_add, radialValue_sub, radialValue_smul, radialValue_regularInverse, radialValue_param, radialValue_dot, radialValue_product, radialValue_eq, mixedSeries_zero, profile_product, profile_const, partialY_profile, partialEta_profile, radiallyConstant v, value v, realField, ha, hav, heq3, affineProfile_partialY, transportH_reconstruct, rescalePoint, hq, hetaq2, angularProfile, affineProfile, pullback, mul_assoc, Z, W, one_div, mul_inv] at h1 ⊢
    clear hfix hu
    grind only [ne_of_gt hL2, ne_of_gt $ L_pos_on_window hsmall hetaq2, gradient_identity]
variable {a : Rfn} {p : R2}
theorem angularProfile_radial_log_derivative
 (ha : 0 < a p.2) :
    p.1 * partialY (angularProfile a Λ Φ) p / angularProfile a Λ Φ p =
      (rescalePoint Λ p).1 * partialY Φ (rescalePoint Λ p) / Φ (rescalePoint Λ p) := by
  simp only [affineProfile_partialY]
  unfold angularProfile pullback rescalePoint
  field_simp
theorem angularProfile_parameter_log_derivative {Λ κ Φ} (hPhiq : SmOn Φ $ strip window 20)
 (hp : p ∈ domain Λ) (ha : 0 < a p.2)
    (hval : 0 < Φ (rescalePoint Λ p))
    (had : HasDerivAt a (Λ * κ * a p.2) p.2) :
    partialEta (angularProfile a Λ Φ) p / angularProfile a Λ Φ p =
      Λ * κ + partialEta Φ (rescalePoint Λ p) / Φ (rescalePoint Λ p) := by
  simp [angularProfile_partialEta hPhiq hp had, angularProfile, pullback]
  field_simp
def angularField h j σ Λ C {ε} (x : CoefficientPair ε)
  := angularProfile (realAmplitude h j σ Λ C) Λ
      $ profile x.1
def axialField j Λ {ε} (x : CoefficientPair ε)
  := affineProfile (U j) (1 / Λ) Λ
      $ profile x.2
theorem value_error_le (heq3 : 0 < ε) (hK : 0 ≤ K) (hL2 : stabilityScale ε K ≤ Λ) {x x0q : CoefficientPair ε} (hx : ‖x - x0q‖ ≤ K / (2 * Λ)) p (hY : abs p.1 ≤ 5) k (hk : k ≤ 1) :
    |mixedSeries x.1 k 0 p - mixedSeries x0q.1 k 0 p| ≤ 1 / 1000 := by
  have := jetBound_nonneg heq3
  unfold stabilityScale at hL2
  have hL : 0 < Λ := by nlinarith [this 0 0, this 1 0]
  interval_cases k
  all_goals
    refine le_trans (mixedSeries_sub_bound heq3 _ _ 0 hY) $ le_trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hx) $ this _ 0) ?_
    field_simp
    nlinarith [this 0 0, this 1 0]
theorem coefficient_phi_lower {Λ K} {v : CoefficientFamily h j σ P0} (hsigq : 0 < σ) (hK : 0 ≤ K) (hscale : stabilityScale v.epsilon K ≤ Λ) (x : CoefficientPair v.epsilon) (hx : ‖x - referencePair v‖ ≤ K / (2 * Λ)) {Y η} (hY0 : 0 ≤ Y) (hY1 : Y ≤ 41 / 10) (hetaq2 : η ∈ Ioo window.left window.right) :
    1 / 8 < profile x.1 (Y, η) := by
  have := chi_bounds h j hsigq η
  have := bessel_one_gt_quarter (chi h j σ η / 2 * Y) (by nlinarith) $ by nlinarith
  have := value_error_le v.epsilon_pos hK hscale hx (Y, η) (by grind) 0 zero_le_one
  simp only [mixedSeries_zero, referenceCoefficients_profile_eq_series v $ Ioo_subset_Icc_self hetaq2, AxisSeries.profile] at this
  grind
theorem axialField_partialY {j Λ ε} (hLamq : Λ ≠ 0)
    (x : CoefficientPair ε) :
    partialY (axialField j Λ x) p =
      partialY (profile x.2) (rescalePoint Λ p) := by
  simp [axialField, affineProfile_partialY, hLamq]
theorem L_le_one (hsmall : SmallParameters h j) η :
    L h η ≤ 1 := sub_le_self _ $ by
  cases hsmall
  positivity
section
variable {h j σ : ℝ} {P0 : Rfn} (d : AnalyticInputs h j σ P0) (v : CoefficientFamily h j σ P0)
def profileBound :=
  1 + jetBound v.epsilon 5 0 0 * (‖referencePair v‖ + 1)
def entranceNormalization Λ δ :=
  normalizationThreshold d Λ * (1 + 100 * Λ * profileBound d.coefficients / δ)
structure CoefficientProfile (Λ C : ℝ) where
  family : ProfileFamily d Λ C
  coefficients : CoefficientPair d.epsilon
  phi_eq : family.phi = profile coefficients.1
  u_eq : family.u = profile coefficients.2
  norm_ball : ‖coefficients - referencePair d.coefficients‖ ≤ 1
  norm_error : ‖coefficients - referencePair d.coefficients‖ ≤ profileErrorConstant d / (2 * Λ)
structure EntranceProfile (Λ C : ℝ) where
  profile : CoefficientProfile d Λ C
  slope_positive : ∀ p, rescalePoint Λ p ∈ entranceSet → 0 < p.1 →
    0 < p1 profile.family.f p
  cone_margin : ∀ η ∈ uIcc1,
    9 / 4 < coneSize profile.family.f profile.family.U (4 / Λ, η)
end
variable {Λ C δ} (d : AnalyticInputs h j σ P0)
theorem realAmplitude_le_threshold (hLamq : 0 < Λ) (hC : 0 < C) {η} (hetaq2 : η ∈ interval window) :
    realAmplitude h j σ Λ C η ≤ normalizationThreshold d Λ / C := by
  unfold realAmplitude normalizationThreshold
  gcongr
  unfold realPartSup
  simpa using le_csSup (d.isCompact.bddAbove_image $ Complex.continuous_re.comp_continuousOn d.phase_analytic.continuousOn) ⟨_, real_mem_compact d hetaq2, rfl⟩
theorem entranceNormalization_ge (hLamq : 0 < Λ) (hdq2 : 0 < δ) :
    normalizationThreshold d Λ ≤ entranceNormalization d Λ δ :=
  le_mul_of_one_le_right (exp_nonneg _) $ le_add_of_nonneg_right $ by
    have := jetBound_nonneg d.epsilon_pos 0 0
    unfold profileBound
    positivity
section
variable {P0} {d : AnalyticInputs h j σ P0} (F : CoefficientProfile d Λ C)
theorem CoefficientProfile.f_eq :
    F.family.f = angularField h j σ Λ C F.coefficients :=
  congrArg _ F.phi_eq
theorem CoefficientProfile.U_eq :
    F.family.U = axialField j Λ F.coefficients :=
  congrArg _ F.u_eq
end
theorem profileErrorConstant_nonneg : 0 ≤ profileErrorConstant d := by
  unfold profileErrorConstant remainderBound
  grind
open Complex Function in
theorem exists_entranceProfile (hsmall : SmallParameters h j) (hsigq : 0 < σ) (hP0 : Sm P0) (hdq2 : 0 < δ) (hcut : ∀ η ∈ uIcc1, |Z h j P0 η| ≤ δ →
      99 / 100 < chi h j σ η) :
    ∃ M, ∀ Λ, M ≤ Λ → ∀ C,
      entranceNormalization d Λ δ ≤ C → Nonempty (EntranceProfile d Λ C) := by
  have heq3 := d.epsilon_pos
  have hK := profileErrorConstant_nonneg d
  choose M hex using natural_axis_profiles (coefficientOperators window heq3) d.coefficients.axisData (naturalResolvent window heq3 $ elements d.coefficients .chi) (referencePair _) $ radiusLoss $ d.epsilon / radius d
  have hc : Continuous fun z : R2 × ℝ × _ ↦ sourceRemainder h j σ z.1.1 z.1.2 z.2.1 z.2.2 := by
    unfold sourceRemainder realGradient L W H U NaturalAxisData.d
    dsimp only
    fun_prop (disch :=
      intros
      positivity)
  have hJc := sourceJets_continuous heq3 $ referencePair _
  choose Cj hJ hsub using show ∃ C ≥ 0, ∀ x y, ∀ p ∈ entranceSet, ‖sourceJets heq3 x p - sourceJets heq3 y p‖ ≤ C * ‖x - y‖ by
    have h0 := jetBound_nonneg heq3 0 0
    have h1 := jetBound_nonneg heq3 1 0
    have h2 := jetBound_nonneg heq3 0 1
    refine ⟨_, add_nonneg (add_nonneg h0 h1) h2, fun x y p hp ↦ (pi_norm_le_iff_of_nonneg $ by positivity).2 fun i ↦ ?_⟩
    fin_cases i
    all_goals
      apply le_trans (mixedSeries_sub_bound heq3 _ _ _ $ entrance_abs_le_five hp)
      gcongr
      all_goals first | linarith | exact norm_fst_le $ x - y | exact norm_snd_le $ x - y | rw [← map_sub]; exact le_trans (norm_rowVal_le heq3 (average_row_bound heq3) _) $ le_of_eq_of_le (one_mul _) $ norm_snd_le $ x - y
  choose M1 _ hmain using compact_absorption (fun p ↦ L h p.1.2 * chi h j σ p.1.2) _ (by
      unfold L
      have := chi_continuous h j hsigq
      fun_prop) (hc.comp $ continuous_subtype_val.prodMk $ continuous_zero.prodMk hJc) (fun p ↦ by
      have := L_pos hsmall p.2.2
      unfold chi
      positivity) 1 fun p hp ↦ by
    simp [ne_of_gt $ L_pos hsmall p.2.2] at hp
    unfold sourceRemainder realGradient
    simp [chi_zero_imp_H_zero h j hsigq hp, reference_phiY_zero _ p hp]
    linarith [base_source_lower hsmall p.2.2]
  choose τ htau hpert using compact_small_perturbation _ (hc.comp $ continuous_fst.subtype_val.prodMk $ continuous_snd.fst.prodMk $ (hJc.comp continuous_fst).add continuous_snd.snd :) one_pos
  use 1 ⊔ M ⊔ stabilityScale d.epsilon (profileErrorConstant d) ⊔ M1 ⊔ (2 + Cj * profileErrorConstant d) / τ ⊔ 2 * jetBound d.epsilon 5 1 0 * profileErrorConstant d / δ
  simp
  intro Λ hLamone hLamM hscale hLam1 hLamtau hLamN C hC
  have hLampos := lt_of_lt_of_le one_pos hLamone
  have hL0 := ne_of_gt hLampos
  have hCnormal := le_trans (entranceNormalization_ge d hLampos hdq2) hC
  have hCpos := lt_of_lt_of_le (exp_pos _) hCnormal
  choose x hball herr hfx using hex Λ hLamM (toAxisSpace (f := fun z ↦ exp (Λ * axisPhase h j σ z) / C) ⟨fun z ⟨x, hx, hz⟩ ↦ by
    have := phase_analytic d z $ covers d x hx hz
    fun_prop (disch := exact_mod_cast ne_of_gt hCpos), fun z ⟨x, hx, hz⟩ ↦ by
    simp [norm_exp, abs_of_pos hCpos, div_le_one hCpos]
    apply le_trans' hCnormal
    unfold normalizationThreshold
    gcongr
    exact le_csSup (d.isCompact.bddAbove_image $ continuous_re.comp_continuousOn d.phase_analytic.continuousOn) ⟨_, covers d x hx hz, rfl⟩⟩ heq3 d.radius_gap) $ norm_ofJetFamily_le ..
  have hA x : 0 < realAmplitude h j σ Λ C x := by
    unfold realAmplitude
    positivity
  let F : CoefficientProfile d Λ C := ⟨⟨_, _, _, _, integrated_solution _ (by simp +contextual [RadiallyConstant, coefficient_toAxisSpace]) hfx hsmall hLampos hP0 (fun η hetaq2 ↦ ((contDiffAt_const.mul $ by simpa using (phase_analytic d η $ real_mem_compact d hetaq2).contDiffAt.real_of_complex).exp.mul contDiffAt_const).contDiffWithinAt) (fun η ↦ realAmplitude_hasDerivAt d Λ C) (by simp +contextual [inputValue, realAmplitude, coefficient_toAxisSpace, exp_re]), fun p hp hY0 hY1 ↦ mul_pos (hA _) $ lt_trans' (coefficient_phi_lower hsigq hK hscale x herr hY0 hY1 hp.2) $ by norm_num, fun η hetaq2 hchi ↦ by
      rw [mul_assoc, mul_div_assoc, angularProfile_radial_log_derivative $ hA (4 / Λ, η).2]
      have := chi_bounds h j hsigq η
      have := bessel_one_gt_quarter (chi h j σ η / 2 * 4) (by linarith) $ by linarith
      have hv := value_error_le heq3 hK hscale herr (4, η) $ by norm_num
      have h1 := hv 0 zero_le_one
      have h2 := hv 1 le_rfl
      simp only [← partialY_profile heq3 _ (p := (4, η)) ⟨by norm_num, hetaq2⟩] at h2
      simp [rescalePoint, mul_div_cancel₀ _ hL0, mixedSeries_zero, abs_le, partialY, referenceCoefficients_profile_eq_series _ $ Ioo_subset_Icc_self hetaq2, deriv_profile] at h1 h2 ⊢
      unfold AxisSeries.profile at h1
      rw [mul_div_assoc', ← neg_div, lt_div_iff₀ $ by linarith]
      linarith [bessel_one_log_slope_gt (chi h j σ η / 2 * 4) (by linarith) $ by linarith]⟩, x, rfl, rfl, hball, herr⟩
  set G := F.family
  have hf {q} (hq : rescalePoint Λ q ∈ entranceSet) := G.positive _ (entrance_mem_strip hq) hq.1.1 hq.1.2
  have hs p (hp : rescalePoint Λ p ∈ entranceSet) : 0 < -transportW h G.Ubar p * (1 + p.1 * partialY G.f p / G.f p) - h * (1 - 2 * p.2 * G.U p) - transportH h G.U p * (partialEta G.f p / G.f p) := by
    have hp' := entrance_mem_strip hp
    field_simp at hLamtau
    have := mul_nonneg hJ hK
    have h1 := hpert ⟨_, hp⟩ (1 / Λ, _) $ max_lt (by
      norm_num [abs_of_pos hLampos]
      field_simp
      linarith) $ lt_of_le_of_lt (hsub x _ _ hp) $ lt_of_le_of_lt (mul_le_mul_of_nonneg_left F.norm_error hJ) $ by
      field_simp
      linarith
    have h2 := hmain Λ hLam1 ⟨_, hp⟩
    simp only [comp_apply, Pi.add_apply, add_sub_cancel, fst_zero, snd_zero, add_zero, Pi.zero_apply] at *
    have hphiq := coefficient_phi_lower hsigq hK hscale x herr hp.1.1 hp.1.2 $ original_interval_interior hp.2
    unfold ProfileFamily.f ProfileFamily.U ProfileFamily.Ubar transportW
    simp only [G, F, angularProfile_radial_log_derivative $ hA _, angularProfile_parameter_log_derivative (profile_smooth heq3 _) hp' (hA _) (lt_trans (by norm_num) hphiq) $ realAmplitude_hasDerivAt d Λ C $ Ioo_subset_Icc_self hp'.2, affineProfile_partialEta (profile_smooth heq3 _) _ _ hp' $ uStar_hasDerivAt _ _]
    simp only [transportH_reconstruct, sourceRemainder, Matrix.cons_val, max_eq_right hphiq.le, sourceJets, ← partialY_profile, ← partialEta_profile, heq3, hp', mixedSeries_zero] at *
    unfold affineProfile pullback rescalePoint W at *
    linarith only [abs_lt.1 h1, h2, congrArg (Λ * ·) $ gradient_identity h j σ p.2, congrArg (· * (NaturalAxisData.d p.2 * profile x.2 (Λ * p.1, p.2) * realGradient h j σ p.2)) $ one_div_mul_cancel hL0]
  refine (fun ha ↦ ⟨⟨F, ha, fun η hetaq2 ↦ ?_⟩⟩) fun p hp hX ↦ ?_
  have := L_pos hsmall hp.2
  have hseg {X} (hX' : X ∈ Icc 0 p.1) : rescalePoint Λ (X, p.2) ∈ entranceSet := ⟨⟨mul_nonneg hLampos.le hX'.1, le_trans (mul_le_mul_of_nonneg_left hX'.2 hLampos.le) hp.1.2⟩, hp.2⟩
  have hd {X} (hX' : X ∈ Icc 0 p.1) := (hasDerivAt_pow 2 X).fun_mul ((((G.natural.f_smooth.contDiffAt $ (domain_isOpen Λ).mem_nhds $ entrance_mem_strip $ hseg hX').comp X $ contDiffAt_id.prodMk contDiffAt_const).derivWithin (m := 1) $ by simp).differentiableAt one_ne_zero).hasDerivAt
  have := strictAntiOn_of_deriv_neg (convex_Icc 0 p.1) (HasDerivAt.continuousOn @hd) (fun X hX' ↦ by
    rw [interior_Icc] at hX'
    have hI := Ioo_subset_Icc_self hX'
    have := ne_of_gt $ hf $ hseg hI
    have h1 := lt_of_lt_of_eq (mul_pos (hs _ $ hseg hI) $ hf $ hseg hI) (by
      unfold ProfileFamily.f ProfileFamily.U ProfileFamily.Ubar
      field_simp
      linear_combination G.natural.angular_equation _ (entrance_mem_strip $ hseg hI) : _ = -2 * L h p.2 * radialDifferential 2 G.f (X, p.2))
    rw [(hd hI).deriv]
    simp [radialDifferential, partialY, iteratedDeriv_succ, comp_def, ProfileFamily.f] at h1 ⊢
    linarith [mul_neg_of_pos_of_neg hX'.1 $ neg_of_mul_neg_right h1 $ by positivity]) ⟨le_rfl, le_of_lt hX⟩ ⟨le_of_lt hX, le_rfl⟩ hX
  simp at this
  unfold p1 partialY
  exact div_pos (mul_pos_of_neg_of_neg (by linarith) $ neg_of_mul_neg_right this $ sq_nonneg _) $ hf hp
  set q := rescalePoint Λ (4 / Λ, η)
  have hq : q ∈ entranceSet := ⟨by norm_num [q, rescalePoint, mul_div_cancel₀ _ hL0], hetaq2⟩
  have := ha _ hq $ by positivity
  by_cases hchi : 99 / 100 ≤ chi h j σ η
  apply lt_add_of_lt_of_nonneg $ lt_trans' (G.slope η (original_interval_interior hetaq2) hchi) $ by norm_num
  positivity
  have hL := L_pos hsmall hetaq2
  have hE := Ioo_subset_Icc_self $ original_interval_interior hetaq2
  have hm := le_trans (abs_sub_abs_le_abs_sub _ _) $ le_of_eq_of_le (abs_sub_comm _ _) $ le_trans (mixedSeries_sub_bound heq3 _ 1 0 $ entrance_abs_le_five hq) $ mul_le_mul_of_nonneg_left ((norm_snd_le _).trans F.norm_error) $ jetBound_nonneg heq3 1 0
  have hf := hf hq
  unfold entranceNormalization profileBound at hC
  field_simp at hC
  have hfb : 100 * Λ * G.f (4 / Λ, η) ≤ δ := by
    simp only [G, F.f_eq]
    unfold angularField angularProfile pullback
    have hT : 0 < normalizationThreshold d Λ := exp_pos _
    have := hA η
    have := jetBound_nonneg heq3 0 0
    grw [le_norm_self $ profile _ _, ← mixedSeries_zero, mixedSeries_bound heq3 _ 0 0 $ entrance_abs_le_five hq, norm_fst_le, norm_le_of_mem_closedBall $ mem_closedBall_iff_norm.2 F.norm_ball, realAmplitude_le_threshold d hLampos hCpos hE]
    field_simp
    linarith [mul_pos hT hdq2, mul_pos hLampos hT]
  have hX : δ / 4 < |mixedSeries x.2 1 0 q| := by linarith only [hm, (by
      rw [show mixedSeries (referencePair d.coefficients).2 1 0 q = -Z h j P0 η / (2 * L h η) by
          have hA n B := coefficient_product_constant heq3 _ B (radiallyConstant d.coefficients .inverseL) n hE
          have hc := (coefficient_eq d.coefficients · · η hE)
          unfold coefficient at *
          rw [mixedSeries, tsum_eq_single 1 fun n hn ↦ ?_]
          on_goal 2 =>
            rcases n with _ | _ | n
            unfold term polynomialJet
            simp
            omega
          all_goals
            unfold term polynomialJet referencePair referenceCoefficients AxisContraction.referencePair coefficientOperators axisData q rescalePoint
            simp [jet_regularInverse_succ (hx := hE), hA, hc, realField, radialDivisor, -neg_smul]
          ring, abs_div, abs_neg, abs_of_pos $ mul_pos two_pos hL]
      field_simp
      nlinarith only [lt_of_not_ge $ hchi ∘ le_of_lt ∘ hcut η hetaq2, L_le_one hsmall η, hdq2] : δ / 2 < |mixedSeries (referencePair d.coefficients).2 1 0 q|), (by
      field_simp
      linarith only [(div_le_iff₀ hdq2).1 hLamN] : jetBound d.epsilon 5 1 0 * (profileErrorConstant d / (2 * Λ)) ≤ δ / 4)]
  have hp2 : 2 < p2 G.f G.U (4 / Λ, η) ^ 2 := by
    unfold p2 angularVelocity ns
    rw [F.U_eq, axialField_partialY hL0, partialY_profile heq3 _ $ entrance_mem_strip hq, div_pow, mul_pow, mul_pow, mul_pow, sq_sqrt $ by positivity, lt_div_iff₀ $ by positivity]
    field_simp
    nlinarith only [mul_le_mul hfb hfb (by positivity) $ by positivity, mul_self_lt_mul_self (by positivity) hX, abs_mul_abs_self $ mixedSeries x.2 1 0 q, hLamone]
  rw [coneSize]
  field_simp
  nlinarith [sq_nonneg $ p1 G.f (4 / Λ, η) - 9 / 8]
theorem slice_radialDifferential_integral (hp : p ∈ domain Λ)
    k c (hg : SmOn g $ domain Λ) {S : Rfn}
    (hS : ∀ x ∈ uIcc 0 p.1, S x = c * x ^ k * radialDifferential (k + 1) g (x, p.2)) :
    (∫ x in 0..p.1, S x) = c * p.1 ^ (k + 1) * partialY g p := by
  let q t := g (t, p.2)
  have h1 x (hx : x ∈ uIcc 0 p.1) : ContDiffAt ℝ 1 (deriv q) x := ((hg.contDiffAt $ (domain_isOpen Λ).mem_nhds $ domain_segment hp hx).comp x $ contDiffAt_id.prodMk contDiffAt_const).derivWithin $ by simp
  rw [integral_congr (g := fun x ↦ c * x ^ k * (x * deriv (deriv q) x + (k + 1) * deriv q x)) fun x hx ↦ by
    simp [hS x hx, q, radialDifferential, partialY, iteratedDeriv_succ],
    integral_eq_sub_of_hasDerivAt (fun x hx ↦ (((hasDerivAt_pow (k + 1) x).mul ((h1 x hx).differentiableAt one_ne_zero).hasDerivAt).const_mul c).congr_deriv $ by grind) $ ContinuousOn.intervalIntegrable fun x hx ↦ by
      have := (h1 x hx).continuousAt
      have := ((h1 x hx).derivWithin (m := 0) $ by norm_num).continuousAt
      fun_prop]
  unfold partialY q
  simp [mul_assoc]

end NaturalEntrance
end NavierStokes
end
