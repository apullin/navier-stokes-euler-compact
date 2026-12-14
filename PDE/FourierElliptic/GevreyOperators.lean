import PDE.Evolution.TimeLp

/-!
# Gevrey operator calculus and coercive parameter families

Coefficient-jet pressure bounds, coercive Hilbert operators depending on parameters, their Gevrey
regularity and transport, and the Gevrey calculus of operator-valued functions.
-/

open scoped RealInnerProductSpace
open ContDiff ContinuousLinearMap EulerCoerciveProjection EulerJetProductBounds EulerTimeH1OperatorProduct EulerTimeLp Finset Nat Polynomial Real

variable {E F G P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
noncomputable section
open EulerGevrey
theorem natCastLeInftyPS {n : ℕ} : ↑n ≤ ∞ := by simp

-- Merged_CoefficientJetPressureBounds
namespace EulerCoefficientJetPressureBounds

/-!
Uniform finite-order product and pressure constants from bounds on the
actual coefficient derivative tree. At each fixed Sobolev order these
costs are finite polynomials in the coefficient bound and inverse coercivity.
-/

open EulerSpatialSobolevInverse

def productCost {A : Type*} [Semiring A] (B : A) : ℕ → A
  | 0 => B
  | q+1 => B+8*productCost B q

@[simp] def pressureCostModel {A : Type*} [Semiring A] (i B : A) : ℕ → A
  | 0 => i
  | q+1 => i+4*(pressureCostModel i B q*(1+productCost B q*pressureCostModel i B q))

abbrev pressureCost (c B : ℝ) := pressureCostModel c⁻¹ B

theorem productCost_nonneg {B : ℝ} (hB : 0 ≤ B) q : 0 ≤ productCost B q := by
  induction q
  all_goals simp [productCost]
  all_goals positivity

theorem pressureCost_nonneg c B (hc : 0 < c) (hB : 0 ≤ B) q :
    0 ≤ pressureCost c B q := by
  induction q
  all_goals simp [pressureCost, le_of_lt hc]
  positivity [productCost_nonneg hB ‹_›]

open CoefficientJet in
/-- The pressure recurrence only needs uniform bounds on the actual word levels. -/
theorem pressureConstant_le {dirs s A} (K : CoefficientJet dirs s A) {B}
    (hK : ∀ n ≤ s, boundLevel K n ≤ B) c (hc : 0 < c) (hB : 0 ≤ B) :
    pressureConstant K c ≤ pressureCost c B s := by
  suffices productConstant K ≤ productCost B s ∧ _ from this.2
  induction s generalizing A
  all_goals have hA := hK 0 $ by omega
  cases K
  simp_all [productConstant, productCost, pressureConstant, pressureCost, boundLevel]
  rename_i s ih
  have hP := pressureConstant_nonneg K.truncate c hc
  obtain ⟨h1, h2⟩ := ih K.truncate fun n hn ↦ boundLevel_truncate K hn ▸ hK n $ by omega
  cases K
  rename_i lower _
  have hchild i := (ih (lower i) fun n hn ↦ le_trans (single_le_sum (fun _ _ ↦ boundLevel_nonneg _) $ mem_univ i) $ by simpa [boundLevel] using hK (n+1) $ by omega).1
  constructor
  grw [productConstant, productCost, sum_le_sum fun i _ ↦ add_le_add h1 $ hchild i]
  simp [boundLevel] at hA ⊢
  linarith
  grw [pressureConstant, pressureCost, sum_le_sum fun i _ ↦ mul_le_mul h2 (add_le_add_right (mul_le_mul (hchild i) h2 hP $ productCost_nonneg hB s) 1) (by positivity [productConstant_nonneg $ lower i]) $ pressureCost_nonneg c B hc hB s]
  simp

end EulerCoefficientJetPressureBounds

-- Merged_HilbertCoerciveParameter
namespace EulerHilbertCoerciveParameter

/-!
# Parameter regularity of the genuinely constructed coercive inverse

The positive lower-bound certificate may vary with the parameter and need not
be differentiable. The inverse itself is the actual operator inverse, so its
regularity depends only on the operator coefficients.
-/

open EulerInverseRegularity

/-- Actual forcing-to-solution regularity for a parameterized coercive solve. -/
theorem contDiff_coerciveSolution_variable {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {P} [NormedAddCommGroup P] [NormedSpace ℝ P] {A : P → CLEnd E} {c : P → ℝ} (hc : ∀ x, 0 < c x) (hA : ∀ x v, c x * norm v^2 ≤ ⟪A x v, v⟫)
    {f} {n} (hreg : ContDiff ℝ n A) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ coerciveInverse _ (hc x) (hA x) $ f x) := by
  simp_rw [coerciveInverse_eq_mapInverse]
  exact clm_apply (contDiff_iff_contDiffAt.2 fun x ↦ (IsInvertible.contDiffAt_map_inverse ⟨coerciveEquiv _ (hc x) $ hA x, by
    ext
    simp⟩).comp x hreg.contDiffAt) hf

end EulerHilbertCoerciveParameter

namespace EulerGevrey

/-! Exact shift gains and the final coarse factorial splitting for finite packets. -/

theorem majorant_succ_identity R d n :
    majorant R (d+1) n=R*↑(n+d+1)^2*majorant R d n := by
  simp [majorant, factorial]
  ring

theorem majorant_mono_shift R (hR : 1 ≤ R) d D n (h : d ≤ D) :
    majorant R d n ≤ majorant R D n := by
  unfold majorant
  gcongr

/-- Used once at the final coarse split, or for a fixed coefficient shift. -/
theorem majorant_coarse_split R (hR : 0 ≤ R) d n :
    majorant R d n ≤ (4*R)^d*d !^2*majorant (4*R) 0 n := by
  unfold majorant
  grw [← add_choose_mul_factorial_mul_factorial, choose_le_two_pow]
  simp [mul_pow, ← pow_right_comm _ 2]
  ring_nf
  rfl

end EulerGevrey

-- Merged_HilbertCoerciveGevrey
namespace EulerHilbertCoerciveGevrey

/-!
# Actual all-order estimates for a coercive inverse

At a parameter value `x`, freeze the inverse of `A x` and write
`u y = (A x)⁻¹ (f y - (A y - A x) (u y))`. The coefficient difference
vanishes at `x`, so differentiating gives a triangular estimate with no
highest-order solution term on the right. The factorial estimate below is
therefore derived from genuine derivatives of the constructed inverse.
-/

/-- Freezing the inverse on the left leaves only positive-order coefficient derivatives. -/
theorem inverse_derivative_recurrence {P B} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedRing B] [NormedAlgebra ℝ B]
    {A u : P → B} (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u)
    (hAu : ∀ y, A y * u y = 1) x (huA : u x * A x = 1) n :
    ‖iteratedFDeriv ℝ n u x‖ ≤ ‖u x‖ *
      (‖iteratedFDeriv ℝ n (fun _ ↦ (1 : B)) x‖ + ∑ j ∈ range n,
        choose n (j+1) * ‖iteratedFDeriv ℝ (j+1) A x‖ *
          ‖iteratedFDeriv ℝ (n-(j+1)) u x‖) := by
  nth_rw 1 [← funext fun y ↦ show u x * (1 - (A y - A x) * u y) = u y by simp [sub_mul, hAu, ← mul_assoc, huA]]
  grw [norm_iteratedFDeriv_mul_le contDiff_const (by fun_prop) x natCastLeInftyPS]
  simp [sum_range_succ', iteratedFDeriv_succ_const, fun_iteratedFDeriv_sub contDiff_const $ of_le (mul (sub hA contDiff_const) hu) natCastLeInftyPS]
  grw [norm_sub_le, norm_iteratedFDeriv_mul_le (by fun_prop) hu x natCastLeInftyPS]
  simp [sum_range_succ', fun_iteratedFDeriv_sub (of_le hA natCastLeInftyPS) contDiff_const, iteratedFDeriv_succ_const, iteratedFDeriv_zero_eq_comp]

/-- A uniform majorant for a positive triangular inverse recurrence. -/
theorem inverse_sequence_majorant (a f u : ℕ → ℝ) K C D M Rc R
    (hK : 0 ≤ K) (hM : 1 ≤ M) (hMC : K*C ≤ M) (hMD : K*D ≤ M)
    (hRc : 0 ≤ Rc) (hR : 2*M*(Rc+1) ≤ R) d
    (hu : ∀ n, 0 ≤ u n) (hcoeff : ∀ j, a (j+1) ≤ C*(Rc^(j+1)*(j+1)!^2))
    (hforce : ∀ n, f n ≤ D*majorant R d n)
    (hrec : ∀ n, u n ≤ K*(f n+∑ j ∈ range n, choose n (j+1)*a (j+1)*u (n-(j+1)))) :
    ∀ n, u n ≤ majorant R (d+1) n := by
  have : 0 < R := by nlinarith
  have h0 := le_of_lt this
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  have := majorant_convolution R h0 n 0 $ d+1
  simp [sum_range_succ', majorant.eq_1 R 0 0] at this
  have := majorant_nonneg R h0 d n
  grw [hrec, mul_add, mul_sum, sum_le_sum fun j _ ↦ show _ ≤ M*(choose n _*Rc^(j+1)*(j+1)!^2*u _) by
      have := hu $ n-(j+1)
      grw [hcoeff, ← hMC]
      linarith, ← mul_sum, sum_le_sum fun j hj ↦ show _ ≤ Rc/R*(_*majorant R 0 (j+1)*majorant R _ _) by
      grw [ih]
      simp [majorant, pow_succ]
      field_simp
      ring_nf
      gcongr
      nlinarith
      grind, ← mul_sum, hforce, ← mul_assoc, hMD]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hM hRc, majorant_nonneg R h0 (d+1) n, majorant_succ_identity .. ▸ mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h0 $ one_le_pow₀ $ by
    simp
    positivity) this]

end EulerHilbertCoerciveGevrey

-- Merged_HilbertCoerciveTransport
namespace EulerHilbertCoerciveTransport

variable {V W}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  (D : CLM V W) (A : CLEnd W)
def transportedOperator  :=
  D.adjoint.comp $ A.comp D

theorem transportedOperator_inner u v :
    ⟪transportedOperator D A u, v⟫ = ⟪A (D u), D v⟫ :=
  adjoint_inner_left D v _

end EulerHilbertCoerciveTransport

-- Merged_OperatorGevreyCalculus
namespace EulerOperatorGevreyCalculus
open Asymptotics Metric

theorem majorant_radius_mono R S (hR : 0 ≤ R) (hRS : R ≤ S) d n :
    majorant R d n ≤ majorant S d n := by
  unfold majorant
  gcongr

/-- Uniform bounds on the actual Fréchet derivatives with a fixed Gevrey shift. -/
abbrev HasDerivativeMajorant {P E} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : P → E) (R C : ℝ) (d : ℕ) :=
  ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * majorant R d n

/-- One spatial Gevrey bound, uniform in the time parameter. -/
abbrev HasUniformSpatialMajorant {K P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : K → P → E) (R C : ℝ) :=
  ∀ n t x, ‖iteratedFDeriv ℝ n (f t) x‖ ≤ C * majorant R 0 n

/-- A quadratic remainder gives the claimed derivative in the target norm. -/
theorem hasFDerivAt_of_quadratic {E F} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f} {D : CLM E F}
    {a C} (h : ∀ᶠ b in nhds a, ‖f b - f a - D (b-a)‖ ≤ C * ‖b-a‖^2) :
    HasFDerivAt f D a :=
  .of_isLittleO
    $ (IsBigO.of_bound C
      $ by simp_all).trans_isLittleO
      $ isLittleO_pow_sub_sub a one_lt_two

theorem norm_linearization_remainder_le {X E}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : ContDiff ℝ ∞ f) M
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) x v :
    ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ M * norm v ^ 2 := by
  simpa [pow_two, mul_assoc] using (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le'
    (y := x+v)
    (fun z _ ↦ differentiable hf nofun z)
    (fun z hz ↦ le_trans (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ differentiable (fderiv_right hf (m := ∞) le_rfl) nofun z) (fun z _ ↦ hD2 z) trivial trivial)
      $ mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) $ le_trans (by positivity) $ hD2 x)
    (mem_closedBall_self $ norm_nonneg _) $ by simp

section

/-- A constant field satisfies the order-zero multiplier bound. -/
theorem const_bound {v : E} {R C} (hR : 0 ≤ R) (hv : norm v ≤ C)
    n (x : P) :
    ‖iteratedFDeriv ℝ n (fun _ ↦ v) x‖ ≤ C * majorant R 0 n := by
  cases n
  all_goals simp [majorant, iteratedFDeriv_succ_const, hv]
  positivity [le_trans (norm_nonneg v) hv]

variable {L : CLM E F}
/-- Bounded linear maps preserve every factorial shift. -/
theorem linear_bound_of_le {M} (hL : norm L ≤ M)
    {f : P → E} (hf : ContDiff ℝ ∞ f)
    {R A d}
    (hb : HasDerivativeMajorant f R A d)
    n x :
    ‖iteratedFDeriv ℝ n ( L $ f ·) x‖ ≤ M*A * majorant R d n := by
  apply le_trans $ norm_iteratedFDeriv_comp_left L hf.contDiffAt natCastLeInftyPS
  grw [hL, hb]
  all_goals linarith [norm_nonneg L]

theorem contraction_bound (hL : norm L ≤ 1)
    {f : P → E} (hf : ContDiff ℝ ∞ f)
    {R A d}
    (hb : HasDerivativeMajorant f R A d)
    n x :
    ‖iteratedFDeriv ℝ n ( L $ f ·) x‖ ≤ A * majorant R d n :=
  by simpa using linear_bound_of_le hL hf hb n x

theorem bilinear_bound {B : CLM E $ CLM F G} (hB : norm B ≤ 1)
    f (g : P → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    R A C (hR : 0 ≤ R) (hA : 0 ≤ A) (hC : 0 ≤ C) d e
    (hb : HasDerivativeMajorant f R A d)
    (hc : HasDerivativeMajorant g R C e)
    n x :
    ‖iteratedFDeriv ℝ n (fun y ↦ B (f y) $ g y) x‖ ≤
      3*A*C * majorant R (d+e) n :=
  le_trans (norm_iteratedFDeriv_le_of_bilinear_of_le_one B hf hg x natCastLeInftyPS hB) $ le_of_abs_le $ sequence_product_majorant R A C hR hA hC d e _ (le_of_eq_of_le (abs_norm _) $ hb · x) (le_of_eq_of_le (abs_norm _) $ hc · x) n

theorem clm_apply_bound {A : P → CLM E F} {u}
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u)
    {R C D} (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) {d e}
    (hcoeff : HasDerivativeMajorant A R C d)
    (hfield : HasDerivativeMajorant u R D e)
    n x :
    ‖iteratedFDeriv ℝ n (fun y ↦ A y $ u y) x‖ ≤
      3*C*D * majorant R (d+e) n := by
  apply bilinear_bound norm_id_le
  all_goals assumption

section
variable {f g : P → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {R A B d} (ha : HasDerivativeMajorant f R A d) (hb : HasDerivativeMajorant g R B d) (n x)
theorem neg_bound {R C d}
    (hb : HasDerivativeMajorant f R C d)
    n x :
    ‖iteratedFDeriv ℝ n (-f ·) x‖ ≤ C * majorant R d n := by
  simp [← Pi.neg_def, iteratedFDeriv_neg_apply, hb]

include hf hg ha hb
theorem add_bound :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y + g y) x‖ ≤ (A+B) * majorant R d n := by
  grw [fun_iteratedFDeriv_add_apply (hf.contDiffAt.of_le natCastLeInftyPS) $ hg.contDiffAt.of_le natCastLeInftyPS, norm_add_le, ha, hb, add_mul]

theorem sub_bound :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y - g y) x‖ ≤ (A+B) * majorant R d n := by
  simp [sub_eq_add_neg, add_bound hf hg.neg ha $ neg_bound hb]

end
theorem norm_compL_flip_apply_le B : ‖flip (compL ℝ E F G) B‖ ≤ norm B := by
  simpa using le_of_opNorm_le _ (le_of_eq_of_le (opNorm_flip _) $ norm_compL_le ℝ E F G) B

variable {A : P → CLM F G}
theorem clm_comp_bound {B : P → CLM E F}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    {R C D} (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) {d e}
    (hcoeff : HasDerivativeMajorant A R C d)
    (hfield : HasDerivativeMajorant B R D e)
    n x :
    ‖iteratedFDeriv ℝ n (fun y ↦ comp (A y) $ B y) x‖ ≤
      3*C*D * majorant R (d+e) n := by
  apply bilinear_bound $ norm_compL_le ℝ E F G
  all_goals assumption

variable (A : CLM F G)
theorem norm_compL_apply_le : ‖compL ℝ E F G A‖ ≤ norm A :=
  norm_postcomp_le A

end

end EulerOperatorGevreyCalculus
