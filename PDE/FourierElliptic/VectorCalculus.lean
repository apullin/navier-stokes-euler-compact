import PDE.Sobolev.CylinderSobolev
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Vector calculus and Gevrey cutoffs on ℝ³

Coordinate curl and divergence on `ℝ³` with their product rules, Gevrey-class cutoff functions and
spatial cutoff families, periodic profiles, and global existence for globally Lipschitz ODEs
(Picard iteration glued by uniqueness).
-/

open Asymptotics Filter FourierTransform Function LineDeriv MeasureTheory Metric SchwartzMap Topology
open scoped ContDiff NNReal RealInnerProductSpace

variable {E F V α : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [MeasurableSpace α]
noncomputable section
section
open EulerLiftedGradientSpace EulerMetricTransport EulerSobolev EulerTransportDerivatives EulerSobolevDerivativeNorm Real Fin ENNReal EulerGevrey EuclideanSpace EulerSmoothLimit InnerProductSpace EulerSmoothSobolev ContinuousMultilinearMap AddCircle Finset

open EulerCylinderCoordinates

open EulerCylinderSobolev

namespace EulerVectorCalculus

variable (ψ : Fin 3 → Space → ℝ) (hq : ∀ i, ContDiff ℝ ∞ $ ψ i) (f) (L : CLEnd Space) (i) (x : Space)

/-- The ordinary coordinate derivative, evaluated using the Fréchet derivative. -/
def partialDerivative : ℝ :=
  fderiv ℝ f x $ single i 1

/-- The three-dimensional curl of a vector potential in standard coordinates. -/
def curl : Space :=
  (equiv (Fin 3) ℝ).symm
    fun i ↦ partialDerivative (ψ $ i + 2) (i + 1) x -
      partialDerivative (ψ $ i + 1) (i + 2) x
@[simp] theorem curl_apply  i :
    curl ψ x i = partialDerivative (ψ $ i + 2) (i + 1) x -
      partialDerivative (ψ $ i + 1) (i + 2) x := rfl

theorem contDiff_partialDerivative (hf : ContDiff ℝ ∞ f)  i :
    ContDiff ℝ ∞ $ partialDerivative f i := by
  unfold partialDerivative
  fun_prop

theorem partialDerivative_comm (hf : ContDiff ℝ 2 f)
    i j  x :
    partialDerivative (partialDerivative f i) j x =
      partialDerivative (partialDerivative f j) i x := by
  unfold partialDerivative
  simp [fderiv_clm_apply $ (hf.fderiv_right le_rfl).differentiable_one x]
  apply hf.contDiffAt.isSymmSndFDerivAt
  simp

theorem fderiv_coordinate (f : Space → Space)  x
    (hf : DifferentiableAt ℝ f x)  i  v :
    fderiv ℝ (f · i) x v = fderiv ℝ f x v i :=
  ((proj i).hasFDerivAt.comp x hf.hasFDerivAt).fderiv ▸ rfl

theorem tsupport_curl_subset {K}
    (hK : IsClosed K) (hq : ∀ i, tsupport (ψ i) ⊆ K) :
    tsupport (curl ψ) ⊆ K :=
  closure_minimal (support_subset_iff'.2 fun x hnot ↦ by
    ext
    simp [partialDerivative, fderiv_of_notMem_tsupport ℝ $ hnot ∘ @hq _ x]) hK

/-- The vector potential `-x × (L x) / 3` in cyclic coordinates. -/
def linearPotential : ℝ :=
  -1 / 3 * (x (i + 1) * L x (i + 2) - x (i + 2) * L x (i + 1))

include hq

theorem contDiff_curl :
    ContDiff ℝ ∞ $ curl ψ := by
  unfold curl partialDerivative
  fun_prop

theorem divergence_curl : divergence (curl ψ) x = 0 := by
  simp [divergence_eq_coordinate_sum, sum_univ_three, ← fderiv_coordinate, (contDiff_curl ψ hq).differentiable nofun x, fderiv_fun_sub, (contDiff_partialDerivative _ (hq _) _).differentiable nofun x, ← partialDerivative.eq_1, partialDerivative_comm _ $ contDiff_infty.1 (hq _) 2]
  ring

end EulerVectorCalculus

namespace EulerGevreyCutoff

open Set Complex intervalIntegral expNegInvGlue

variable (x n)

/-- Cauchy's estimate for a real function that is locally the real part of a holomorphic one. -/
theorem cauchy_re f g r M : 0 < r →
    g =ᶠ[nhds x] re ∘ f ∘ ofReal →
    (∀ z ∈ closedBall ↑x r, DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ M) →
    |iteratedDeriv n g x| ≤ n.factorial * M / r ^ n := by
  rcases show AnalyticAt ℂ f x → iteratedDeriv n (re ∘ f ∘ ofReal) x = re (iteratedDeriv n f x) by
    intro hf
    induction n generalizing f
    simp
    rename_i ih
    simp_rw [iteratedDeriv_succ', ← ih _ hf.deriv]
    apply EventuallyEq.iteratedDeriv_eq
    filter_upwards [continuous_ofReal.tendsto x hf.eventually_analyticAt] with t ht
    exact ht.differentiableAt.hasDerivAt.real_of_complex.deriv with key
  intro hr hg hf
  have hd : DifferentiableOn ℂ f _ := (hf · · |>.1.differentiableWithinAt)
  grw [hg.iteratedDeriv_eq, key $ hd.analyticAt $ closedBall_mem_nhds _ hr, abs_re_le_norm]
  exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr (hd.diffContOnCl_ball subset_rfl) (hf · ·.le |>.2)

theorem expNegInvGlue_gevrey_bound :
    |iteratedDeriv n expNegInvGlue x| ≤ majorant 16 0 n := by
  rcases le_or_gt x 0 with hx | hx
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) _ hx,
    iteratedDerivWithin_congr (s := Iic 0) @zero_of_nonpos hx]
  simp [majorant]
  fun_prop
  grw [cauchy_re x n ( exp $ -·⁻¹) _ _ (rexp _) $ half_pos hx]
  have := pow_div_factorial_le_exp (2 / x / 16) ?_ n
  rw [majorant, add_zero, Real.exp_neg, div_pow, div_pow] at *
  field_simp at *
  assumption
  positivity
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [expNegInvGlue, hy.not_ge]
  norm_cast
  intro z hz
  simp_all [dist_eq_re_im, sqrt_le_iff, norm_exp, normSq_eq_norm_sq]
  rcases eq_or_ne z 0 with rfl | this
  simp_all
  nlinarith
  constructor
  fun_prop
  field_simp
  nlinarith [sq_norm_sub_sq_re z]

/-- Nonnegative even smooth bump supported on the unit interval. -/
def rawBump := expNegInvGlue (x + 1) * expNegInvGlue (1 - x)

theorem rawBump_contDiff : ContDiff ℝ ∞ rawBump := by
  unfold rawBump
  fun_prop

theorem rawBump_nonneg : 0 ≤ rawBump x :=
  mul_nonneg (nonneg _) $ nonneg _

theorem rawBump_pos_zero : 0 < rawBump 0 := by
  simp [rawBump]

theorem rawBump_eq_zero : x ≤ -1 ∨ 1 ≤ x → rawBump x = 0 := by
  simp [rawBump]
  grind

theorem rawBump_gevrey_bound :
    |iteratedDeriv n rawBump x| ≤ 3 * majorant 16 0 n := by
  unfold rawBump
  grw [iteratedDeriv_fun_mul, sequence_product_majorant 16 1 1 _ _ _ 0 0 (iteratedDeriv · _ x)]
  any_goals simp [iteratedDeriv_comp_add_const, iteratedDeriv_comp_const_sub, expNegInvGlue_gevrey_bound]
  all_goals fun_prop

/-- Positive integral used to normalize the smooth transition. -/
def bumpMass := ∫ t in (-1)..1, rawBump t

theorem bumpMass_pos : 0 < bumpMass :=
  intervalIntegral_pos_of_pos_on (rawBump_contDiff.continuous.intervalIntegrable _ _)
    (by
      intros
      apply _root_.mul_pos
      all_goals
        apply pos_of_pos
        grind) $ by norm_num

/-- Smooth monotone transition from zero to one, with explicit Gevrey bounds. -/
def transition := (∫ t in (-1)..x, rawBump t) / bumpMass

theorem transition_hasDerivAt :
    HasDerivAt transition (rawBump x / bumpMass) x :=
  (rawBump_contDiff.continuous.integral_hasStrictDerivAt _ x).hasDerivAt.div_const bumpMass

theorem transition_contDiff : ContDiff ℝ ∞ transition :=
  contDiff_infty_iff_deriv.2 ⟨(transition_hasDerivAt · |>.differentiableAt),
    funext (transition_hasDerivAt · |>.deriv) ▸ rawBump_contDiff.div_const _⟩

theorem transition_zero_of_le : x ≤ -1 → transition x = 0 := by
  intro hx
  simp [transition, integral_congr
    fun t ht ↦ rawBump_eq_zero t $ .inl (uIcc_of_ge hx ▸ ht).2]

theorem transition_one_of_ge : 1 ≤ x → transition x = 1 := by
  intro
  rw [transition, ← integral_add_adjacent_intervals , integral_congr (a := 1)
    fun t ht ↦ rawBump_eq_zero t $ by simp_all]
  simp
  exact div_self bumpMass_pos.ne'
  all_goals apply rawBump_contDiff.continuous.intervalIntegrable

end EulerGevreyCutoff

variable [NormedSpace ℝ E]

namespace EulerGevreyFunctions

theorem product_bound (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {R A B} (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb1 : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ A * majorant R 0 n)
    (hb2 : ∀ n x, ‖iteratedFDeriv ℝ n g x‖ ≤ B * majorant R 0 n)
    n  x :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y * g y) x‖ ≤ 3 * A * B * majorant R 0 n :=
  le_trans (norm_iteratedFDeriv_mul_le hf hg x $ by simp) $ le_of_abs_le $ sequence_product_majorant R A B hR hA hB 0 0 _
      (by simp_all) (le_of_eq_of_le (abs_norm _) $ hb2 · x) n

theorem affine_composition_bound  f (hf : ContDiff ℝ ∞ f)
    (L : CLM E ℝ) a R A C (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hL : norm L ≤ C) (hb : ∀ n x, |iteratedDeriv n f x| ≤ A * majorant R 0 n)
     n  x :
    ‖iteratedFDeriv ℝ n (f $ L · + a) x‖ ≤ A * majorant (R * C) 0 n := by
  erw [L.iteratedFDeriv_comp_right (f := (f $ · + a)) $ by fun_prop]
  grw [norm_compContinuousLinearMap_le, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_add_const, norm_eq_abs, hb, hL]
  all_goals simp [majorant]
  ring_nf
  rfl
  positivity

end EulerGevreyFunctions

/-- A bijective differentiable map with unit Jacobian preserves Lebesgue measure. -/
theorem EulerDeformationVolume.measurePreserving_of_det_one [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] μ [Measure.IsAddHaarMeasure μ]
     f {F : E → CLEnd E}
    (hf : ∀ x, HasFDerivAt f (F x) x) (hbij : Bijective f)
    (hdet : ∀ x, (F x).det = 1) : MeasurePreserving f μ μ := by
  use (continuous_iff_continuousAt.2 (hf · |>.continuousAt)).measurable
  simpa [hdet, hbij.2.range_eq] using map_withDensity_abs_det_fderiv_eq_addHaar μ
    nullMeasurableSet_univ (fun x _ ↦ (hf x).hasFDerivWithinAt) hbij.1.injOn

namespace EulerSpatialCutoffs

open EulerGevreyCutoff EulerGevreyFunctions

variable (t) {g : ℝ → ℝ} {a} (n) (x : Space)

/-- The even one-dimensional bump normalized to have value one at the origin. -/
def normalizedBump := rawBump t / rawBump 0

/-- A plateau on the unit interval with support inside the interval of radius nine eighths. -/
def outerWindow := transition (17 + 16 * t) * transition (17 - 16 * t)

variable (g a) in
/-- Product of three copies of a scalar profile at a common coordinate scale. -/
def tensorCutoff := ∏ i, g (a * x i)

theorem tensorCutoff_gevrey (hg : ContDiff ℝ ∞ g)
    R A (ha : 0 ≤ a)
    (hb : ∀ n t, ‖iteratedDeriv n g t‖ ≤ A * majorant R 0 n)
    {n x} (hR : 0 ≤ R := by positivity) (hA : 0 ≤ A := by positivity) :
    ‖iteratedFDeriv ℝ n (tensorCutoff g a) x‖ ≤ (3 * A) ^ 3 * majorant (R * a) 0 n := by
  rcases fun i : Fin 3 ↦ affine_composition_bound g hg (a • proj i) 0 R A a hR hA
    (ContinuousLinearMap.opNorm_le_bound _ ha fun y ↦ by
      simp [abs_of_nonneg ha]
      gcongr
      apply y.norm_apply_le) hb with hi
  unfold tensorCutoff
  simp_all [prod_univ_three]
  grw [product_bound _ _ _ _ _
    _ hA (product_bound _ _ _ _ _ hA hA
    (hi 0) $ hi 1) $ hi 2]
  gcongr
  apply majorant_nonneg
  any_goals fun_prop
  all_goals nlinarith [sq_nonneg A]

/-- Inner spatial cutoff used to localize the leading oscillatory packet. -/
def innerCutoff := tensorCutoff normalizedBump 4

/-- Outer plateau used by the compactly supported mean correction. -/
def outerCutoff := tensorCutoff outerWindow 1

theorem innerCutoff_contDiff : ContDiff ℝ ∞ innerCutoff := by
  have := rawBump_contDiff
  unfold innerCutoff tensorCutoff normalizedBump
  fun_prop

theorem outerCutoff_contDiff : ContDiff ℝ ∞ outerCutoff := by
  have := transition_contDiff
  unfold outerCutoff tensorCutoff outerWindow
  fun_prop

theorem innerCutoff_even : innerCutoff (-x) = innerCutoff x := by
  simp [innerCutoff, tensorCutoff, normalizedBump, rawBump, mul_comm]
  ring_nf

theorem outerCutoff_even : outerCutoff (-x) = outerCutoff x := by
  simp [outerCutoff, tensorCutoff, outerWindow, mul_comm]
  ring_nf

theorem innerCutoff_nonneg : 0 ≤ innerCutoff x := by
  unfold innerCutoff tensorCutoff
  exact prod_nonneg fun i _ ↦ div_nonneg (rawBump_nonneg _) $ le_of_lt rawBump_pos_zero

theorem innerCutoff_zero : innerCutoff 0 = 1 := by
  simp [innerCutoff, tensorCutoff, normalizedBump, ne_of_gt rawBump_pos_zero]

theorem outerCutoff_one (hx : norm x ≤ 1) : outerCutoff x = 1 := by
  unfold outerCutoff tensorCutoff
  apply prod_eq_one
  intro i _
  grind [outerWindow, transition_one_of_ge, PiLp.norm_apply_le x i, norm_eq_abs]

theorem innerCutoff_gevrey :
    ‖iteratedFDeriv ℝ n innerCutoff x‖ ≤
      (9 / rawBump 0) ^ 3 * majorant 64 0 n := by
  have := rawBump_pos_zero
  apply le_of_le_of_eq $ tensorCutoff_gevrey (rawBump_contDiff.div_const _) 16 (3 / rawBump 0)
    zero_le_four ?_
  ring_nf
  intros
  simp [abs_of_pos this]
  field_simp
  apply rawBump_gevrey_bound

theorem outerCutoff_gevrey :
    ‖iteratedFDeriv ℝ n outerCutoff x‖ ≤
      (9 * (1 + 3 / bumpMass) ^ 2) ^ 3 * majorant 256 0 n := by
  rcases bumpMass_pos with hm
  have := transition_contDiff
  have h c := affine_composition_bound transition this
    (c • .id ℝ ℝ) 17 16 (1 + 3 / bumpMass) |c| ?_ ?_ ?_ fun n x ↦ by
    rcases monotone_of_hasDerivAt_nonneg transition_hasDerivAt fun x ↦ by positivity [rawBump_nonneg x] with hM
    cases n
    simp [majorant]
    grind [hM $ min_le_left x $ -1, hM $ le_max_left x 1, transition_zero_of_le, transition_one_of_ge, div_pos three_pos hm]
    grw [iteratedDeriv_succ', funext (transition_hasDerivAt · |>.deriv), iteratedDeriv_div_const, abs_div, abs_of_pos hm, rawBump_gevrey_bound]
    simp [majorant]
    field_simp
    gcongr
    all_goals linarith
  apply le_of_le_of_eq $ tensorCutoff_gevrey _ _ _ zero_le_one fun _ _ ↦
    norm_iteratedFDeriv_eq_norm_iteratedDeriv.symm.trans_le $ product_bound
      (hb1 := by simpa [add_comm] using h 16) (hb2 := by simpa [neg_add_eq_sub] using h $ -16) ..
  ring_nf
  any_goals
    intros
    positivity
  any_goals fun_prop
  simp [norm_smul]

/-- A tensor cutoff whose profile vanishes outside `[-r, r]` (after scaling) is supported in a ball of radius `7r/4`. -/
theorem tensorCutoff_support r (h : ∀ t, g (a * t) ≠ 0 → |t| ≤ r) :
    tsupport (tensorCutoff g a) ⊆ closedBall 0 (7 / 4 * r) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  have h i := h _ $ prod_ne_zero_iff.mp hx i $ mem_univ _
  have := real_norm_sq_eq x
  simp_all [abs_le, sum_univ_three, forall_fin_succ]
  nlinarith

theorem innerCutoff_support : tsupport innerCutoff ⊆ ball 0 (1 / 2) :=
  (tensorCutoff_support (1 / 4) $ by grind [normalizedBump, rawBump_eq_zero]).trans $ closedBall_subset_ball $ by norm_num

theorem outerCutoff_support : tsupport outerCutoff ⊆ closedBall 0 2 :=
  (tensorCutoff_support (9 / 8) $ by grind [outerWindow, transition_zero_of_le]).trans $ closedBall_subset_closedBall $ by norm_num

theorem innerCutoff_compactSupport : HasCompactSupport innerCutoff :=
  isCompact_of_isClosed_isBounded (isClosed_tsupport _) $ isBounded_ball.subset innerCutoff_support

end EulerSpatialCutoffs

namespace EulerPeriodicProfile

open Nat

variable (δ t : ℝ)

/-- Explicit smooth periodic profile with a narrow positive derivative peak. -/
def profile := arctan $ sin t / (1 + δ - cos t)

/-- Denominator of the derivative of the periodic profile. -/
def denominator := (1 + δ) ^ 2 - 2 * (1 + δ) * cos t + 1

theorem profile_odd : profile δ (-t) = -profile δ t := by
  simp [profile, neg_div]

theorem profile_periodic : Periodic (profile δ) $ 2 * π := by
  simp [profile]

section
variable (hd' : 0 < δ)
include hd'

variable (t : ℝ)

theorem denominator_pos : 0 < denominator δ t := by
  unfold denominator
  nlinarith [cos_le_one t]

theorem profile_hasDerivAt :
    HasDerivAt (profile δ) (((1 + δ) * cos t - 1) / denominator δ t) t := by
  have := denominator_pos δ hd' t
  have : 0 < 1 + δ - cos t := by grind [cos_le_one]
  apply ((hasDerivAt_sin t).fun_div ((hasDerivAt_cos t).const_sub _) this.ne').arctan.congr_deriv
  grind [denominator, sin_sq]

theorem profile_deriv_zero : deriv (profile δ) 0 = δ⁻¹ := by
  simp [(profile_hasDerivAt δ hd' _).deriv, denominator]
  grind

theorem profile_deriv_lower : -1 ≤ deriv (profile δ) t := by
  rw [(profile_hasDerivAt δ hd' _).deriv, le_div_iff₀ $ denominator_pos δ hd' t, denominator]
  nlinarith [cos_le_one t]

end

variable (hd : 0 < δ)
include hd

theorem profile_contDiff : ContDiff ℝ ∞ $ profile δ :=
  contDiff_arctan.comp $ by fun_prop (disch := grind [cos_le_one])

open Complex EulerGevreyCutoff

theorem profile_gevrey (hd1 : δ ≤ 1) n  t :
    |iteratedDeriv n (profile δ) t| ≤
      100 * (δ ^ 2)⁻¹ * majorant (40 * (δ ^ 2)⁻¹) 0 n := by
  cases n
  simp [majorant, profile]
  grw [abs_lt.2 $ arctan_mem_Ioo _, pi_le_four]
  field_simp
  nlinarith
  rename_i n
  grw [iteratedDeriv_succ', cauchy_re t n (fun z ↦ ((1 + δ) * exp (z * I) - 1)⁻¹) _
    (δ ^ 2 / 40) (δ ^ 4 / 4000)⁻¹ _ $ .of_forall fun t ↦ (profile_hasDerivAt δ hd t).deriv.trans _, factorial_le n.le_succ, le_self_pow two_ne_zero (n + 1)!]
  simp [majorant]
  ring_nf
  simp
  intro z hz
  constructor
  refine .inv (by fun_prop) $ norm_pos_iff.1 ?_
  swap
  rw [norm_inv]
  gcongr
  any_goals
    grw [← norm_sub_norm_le]
    have := im_le_norm $ z - t
    have := re_le_norm $ 1 + δ
    simp_all [norm_exp, dist_eq_norm]
    nlinarith [exp_pos $ -z.im, one_sub_le_exp_neg z.im, pow_le_pow_left₀ hd.le hd1 3]
  positivity
  simp [normSq_apply, denominator]
  grind [Real.sin_sq]

end EulerPeriodicProfile

end

open Set Real

namespace EulerPacketExistence

open Nat ContractingWith FloorSemiring Prod

/-- Global existence for a jointly continuous vector field with a uniform
global Lipschitz constant in the state variable.  Finite-interval solutions
are glued using the proved ODE uniqueness theorem. -/
theorem exists_global_solution
    {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f K}
    (hf : Continuous $ uncurry f) (hLip : ∀ t, LipschitzWith K $ f t)  x :
    ∃ u : ℝ → E, u 0 = x ∧ ∀ t, HasDerivAt u (f t $ u t) t := by
  have h a b (ht0 : 0 ∈ Icc a b) : ∃ α, α 0 = x ∧ ∀ t ∈ Ioo a b, HasDerivAt α (f t $ α t) t := by
    rcases le_trans ht0.1 ht0.2 with h0
    let P (α : ContinuousMap _ E) : ContinuousMap (Icc a b) E :=
      ⟨fun t ↦ x + ∫ s in 0..t, f s (IccExtend h0 α s),
        by fun_prop⟩
    have H α β n t : dist (P^[n] α t) (P^[n] β t) ≤ (K * |t.1 - 0|) ^ n / n ! * dist α β := by
      induction n generalizing t
      simpa using ContinuousMap.dist_apply_le_dist t
      rename_i n hn
      simp [iterate_succ_apply', P]
      rw [dist_eq_norm, ← intervalIntegral.integral_sub, intervalIntegral.norm_intervalIntegral_eq]
      refine le_of_le_of_eq (norm_integral_le_of_norm_le (g := fun s ↦ |s - 0| ^ n * (K ^ (n + 1) / n ! * dist α β)) (Continuous.integrableOn_uIoc ?_) $ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_) ?_
      fun_prop
      simp [← dist_eq_norm, IccExtend_of_mem _ _ $ uIcc_subset_Icc ht0 t.2 $ uIoc_subset_uIcc hs]
      grw [(hLip s).dist_le_mul, hn]
      ring_nf
      rfl
      rw [integral_mul_const, integral_pow_abs_sub_uIoc, factorial_succ]
      simp
      field_simp
      ring
      all_goals
        apply Continuous.intervalIntegrable
        fun_prop
    rcases ((tendsto_pow_div_factorial_atTop $ K * (b - a)).eventually_lt_const zero_lt_one).exists with ⟨n, hn⟩
    rcases isFixedPt_fixedPoint_iterate ⟨toNNReal_lt_one.2 hn, .of_dist_le' fun α β ↦ (ContinuousMap.dist_le $ by positivity).2 fun t ↦ le_trans (H α β n t) $ by
      gcongr
      exact dist_le_of_mem_Icc t.2 ht0⟩ with h
    refine ⟨_, by simp, fun t ht ↦ (((by fun_prop : Continuous fun t ↦ f t $ IccExtend h0 _ t).integral_hasStrictDerivAt 0 _).hasDerivAt.const_add x).congr_deriv $ congrArg _ $ (IccExtend_of_mem _ _ $ Ioo_subset_Icc_self ht).trans (DFunLike.congr_fun h _).symm⟩
  choose v hv0 hvd using fun R ↦ h (-exp R) (exp R) $ by
    simp
    positivity
  use fun t ↦ v (|t| + 1) t, hv0 _
  intro t
  refine (hvd _ t $ abs_lt.1 $ by linarith [add_one_le_exp $ abs t + 1]).congr_of_eventuallyEq $
    (eventually_abs_sub_lt t one_pos).mono fun s hs ↦ have := abs_sub_abs_le_abs_sub s t
      (ODE_solution_unique_of_mem_Ioo (fun t _ ↦ (hLip t).lipschitzOnWith) ⟨neg_neg_of_pos $ exp_pos _, exp_pos _⟩
      (⟨hvd _ · $ Ioo_subset_Ioo (by
        simp
        linarith) (by
        simp
        linarith) ·, mem_univ _⟩)
      (⟨hvd _ · $ Ioo_subset_Ioo (by
        simp) (by
        simp) ·, mem_univ _⟩) (by simp_all) $ abs_lt.mp $ lt_of_lt_of_le (lt_add_one _) $ add_one_le_exp _).symm

end EulerPacketExistence

end
