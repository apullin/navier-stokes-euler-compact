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
# Basic operator notation and Lax–Milgram projections

Real linear-map abbreviations (`CLM`, `CLEnd`, `CMLM`, `LIsom`, ...), the angular period `2π`,
Gevrey-two factorial majorants and weights, and coercive (Lax–Milgram) projections and inverses
on real Hilbert spaces. These are the shared low-level conventions of the whole `PDE` library.
-/

open Asymptotics Filter FourierTransform Function LineDeriv MeasureTheory Metric SchwartzMap Topology
open scoped ContDiff NNReal RealInnerProductSpace

variable {E F V α : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [MeasurableSpace α]
noncomputable section
def period := 2 * Real.pi

instance period_pos : Fact $ 0 < period := ⟨Real.two_pi_pos⟩

/-- Real continuous linear maps: `CLM M N` is `M →L[ℝ] N`. -/
abbrev CLM := ContinuousLinearMap $ RingHom.id ℝ
/-- Real continuous multilinear maps: `CMLM n M N` is `M [×n]→L[ℝ] N`. -/
abbrev CMLM n M := ContinuousMultilinearMap ℝ fun _ : Fin n ↦ M
/-- Real linear isometries: `LIsom M N` is `M →ₗᵢ[ℝ] N`. -/
abbrev LIsom := LinearIsometry $ RingHom.id ℝ
/-- Real linear isometric equivalences: `LIsomEquiv M N` is `M ≃ₗᵢ[ℝ] N`. -/
abbrev LIsomEquiv := LinearIsometryEquiv $ RingHom.id ℝ
/-- Real linear maps: `LinMap M N` is `M →ₗ[ℝ] N`. -/
abbrev LinMap := LinearMap $ RingHom.id ℝ
/-- Real continuous linear equivalences: `CLEquiv M N` is `M ≃L[ℝ] N`. -/
abbrev CLEquiv := ContinuousLinearEquiv $ RingHom.id ℝ
/-- Real continuous linear endomorphisms: `CLEnd M` is `M →L[ℝ] M`. -/
abbrev CLEnd (M : Type*) [TopologicalSpace M] [AddCommMonoid M] [Module ℝ M] := CLM M M

section

open Finset Real Fin EuclideanSpace

/-!
Explicit numerical estimates for the factorial majorants used in the proposed
Euler construction. These lemmas prove combinatorial implications; they do not
assert the analytic estimates needed to apply the implications to Euler.
-/

namespace EulerGevrey

open Nat

variable (R A B : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)

/-- The Gevrey-two factorial majorant with a nonnegative integer shift. -/
def majorant d n :=
  R ^ (n + d) * (n + d)! ^ 2

include hR

theorem majorant_nonneg d n :
    0 ≤ majorant R d n := by
  unfold majorant
  positivity

/-- The product constant is exactly `3`, independently of order and both shifts. -/
theorem majorant_convolution n d1 d2 :
    ∑ k ∈ range $ n + 1,
        choose n k * majorant R d1 k * majorant R d2 (n - k)
      ≤ 3 * majorant R (d1 + d2) n := by
  grw [sum_le_sum fun k hk ↦ show _ ≤ majorant R _ n / choose n k by
    rcases exists_add_of_le $ mem_range_succ_iff.1 hk with ⟨j, rfl⟩
    simp [majorant, le_div_iff₀, choose_pos]
    rw [add_add_add_comm _ _ d1 d2, ← add_choose_mul_factorial_mul_factorial $ k + d1]
    push_cast
    have h : choose (k + j) k ≤ choose (k + d1 + (j + d2)) (j + d2) := le_trans (choose_le_add _ d2 _) $ le_of_eq_of_le (choose_symm_of_eq_add $ by omega) $ choose_le_choose _ $ by omega
    grw [h, h]
    ring_nf
    rfl]
  simp_rw [div_eq_inv_mul, ← sum_mul, majorant]
  gcongr
  cases n
  norm_num
  rename_i n
  grw [sum_range_succ', sum_range_succ, sum_le_card_nsmul _ _ (n + 1 : ℝ)⁻¹]
  simp
  field_simp
  linarith
  simp
  intro k hk
  gcongr
  norm_cast
  nlinarith [add_one_mul_choose_eq n k, choose_le_choose k hk, choose_succ_self_right k]

include hA hB in
/-- The shifted product rule applies directly to arbitrary real sequences bounded in absolute value. -/
theorem sequence_product_majorant d1 d2 {f : ℕ → ℝ} (g : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ A * majorant R d1 n)
    (hg : ∀ n, |g n| ≤ B * majorant R d2 n)  n :
    |∑ k ∈ range $ n + 1, choose n k * f k * g (n - k)|
      ≤ 3 * A * B * majorant R (d1 + d2) n := by
  grw [mul_right_comm, mul_right_comm 3, abs_sum_le_sum_abs, ← majorant_convolution R hR .., sum_mul, sum_mul]
  gcongr
  simp
  grw [hg, hf]
  linarith
  apply_rules [majorant_nonneg, mul_nonneg]

end EulerGevrey

/-!
Exact weight identities used in the proposed packet's Gevrey estimates (18)--(19).
These lemmas do not assert the nonlinear PDE estimates or an Euler blowup theorem.
-/

namespace EulerPacketWeights

/-- Factorial weight at radius `ρ` for the Gevrey-two energy series. -/
def weight ρ n :=
  ρ ^ n / (Nat.factorial n : ℝ) ^ 2

theorem weight_pos {ρ} (hr : 0 < ρ)  n : 0 < weight ρ n := by
  unfold weight
  positivity

end EulerPacketWeights

/-!
The Hilbert-space inverse used for the packet pressure equation.
Invertibility is constructed from Lax--Milgram, not assumed.  The coercivity
hypothesis is an explicit quadratic inequality on the given bounded operator.
This does not assert the Fourier or Sobolev realization of the pressure space.
-/

namespace EulerInverseRegularity
end EulerInverseRegularity

open Submodule MemLp ContinuousLinearMap Lp L2 EulerInverseRegularity Subtype ContDiff IsCoercive QuotientAddGroup LinearMap IsBigO HasFDerivAt HasDerivAt Continuous Integrable HasCompactSupport DifferentiableAt Eventually

namespace EulerCoerciveProjection

variable [InnerProductSpace ℝ E]

section

variable [CompleteSpace E] (T U : CLEnd E) (c d) (hc : 0 < c) (hd : 0 < d) (hT : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪T x, x⟫) (hU : ∀ x, d * ‖x‖ ^ 2 ≤ ⟪U x, x⟫)

variable {T} in
/-- Lax--Milgram constructs an equivalence from the operator's coercivity. -/
def coerciveEquiv :=
  continuousLinearEquivOfBilin (⟨c, hc, by simp_all [sq, mul_assoc]⟩ : IsCoercive $ (innerSL ℝ).comp T)

@[simp]
theorem coerciveEquiv_apply x :
    coerciveEquiv c hc hT x = T x :=
  ext_inner_right ℝ $ continuousLinearEquivOfBilin_apply _ x

variable {T} in
/-- The inverse operator constructed from the coercive Lax–Milgram equivalence. -/
def coerciveInverse :=
  (coerciveEquiv c hc hT).symm.toContinuousLinearMap

@[simp]
theorem operator_inverse_apply y :
    T (coerciveInverse c hc hT y) = y := by
  simp [coerciveInverse, ← coerciveEquiv_apply T c hc hT]

@[simp]
theorem inverse_operator_apply x :
    coerciveInverse c hc hT (T x) = x := by
  simp [coerciveInverse, ContinuousLinearEquiv.symm_apply_eq]

theorem coerciveInverse_norm_le :
    ‖coerciveInverse c hc hT‖ ≤ c⁻¹ :=
  opNorm_le_bound _ (by positivity) fun y ↦ by
    rw [le_inv_mul_iff₀ hc]
    nlinarith [operator_inverse_apply T c hc hT y ▸ hT _, real_inner_le_norm y $ coerciveInverse c hc hT y, norm_nonneg y]

theorem _root_.EulerInverseRegularity.coerciveInverse_eq_mapInverse :
    coerciveInverse c hc hT = inverse T := by
  rw [coerciveInverse, ← inverse_equiv]
  congr
  ext
  simp

theorem _root_.EulerInverseRegularity.coerciveInverse_eq_ringInverse :
    coerciveInverse c hc hT = Ring.inverse T := by
  rw [ringInverse_eq_inverse, coerciveInverse_eq_mapInverse]

theorem coerciveInverse_norm_sub_le :
    ‖coerciveInverse c hc hT - coerciveInverse d hd hU‖ ≤
      c⁻¹ * d⁻¹ * ‖U - T‖ := by
  grw [show coerciveInverse .. - coerciveInverse .. = coerciveInverse c hc hT * (U - T) * coerciveInverse d hd hU by
    ext
    simp, norm_mul_le, norm_mul_le, coerciveInverse_norm_le, coerciveInverse_norm_le]
  linarith

end

variable (S : Submodule ℝ E) [CompleteSpace S] (G : CLEnd E) (c) (hc : 0 < c) (hG : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪G x, x⟫)

/-- Orthogonal projection of the given ambient operator, restricted to the subspace. -/
def projectedOperator  :=
  S.orthogonalProjectionOnto.comp $ G.comp S.subtypeL

variable {G c} in
include hG in
theorem projectedOperator_coercive x :
    c * ‖x‖ ^ 2 ≤ ⟪projectedOperator S G x, x⟫ := (inner_orthogonalProjectionOnto_eq_of_mem_right x _).symm ▸ hG x

/-- Solves the projected equation with an ambient forcing vector, inverting the projected operator by
Lax--Milgram on `S`. -/
def pressureSolver : CLM E S :=
  comp (coerciveInverse c hc $ projectedOperator_coercive S hG) S.orthogonalProjectionOnto

theorem hasDerivAt_pressureSolver {G : ℝ → CLEnd E} {G' c hc f f'}
    {hG : ∀ t x, c * ‖x‖ ^ 2 ≤ ⟪G t x, x⟫}
    (hGd : HasDerivAt G G' 0) (hf : HasDerivAt f f' 0) :
    let P t := pressureSolver S _ c hc $ hG t
    HasDerivAt (fun t ↦ (P t $ f t : E)) (P 0 $ f' - G' (P 0 $ f 0)) 0 := by
  have hP := projectedOperator_coercive S $ hG 0
  simp [pressureSolver, coerciveInverse_eq_ringInverse]
  refine congr_deriv (comp_hasDerivAt 0 S.subtypeL.hasFDerivAt $ clm_apply (comp_hasDerivAt_of_eq 0 (hasFDerivAt_ringInverse ⟨_, coerciveInverse c hc hP, ext $ by simp_all, ext $ inverse_operator_apply _ c hc hP⟩) (clm_comp (hasDerivAt_const _ _) $ clm_comp hGd $ hasDerivAt_const _ _) rfl) $ clm_apply (hasDerivAt_const _ _) hf) ?_
  simp [coerciveInverse_eq_ringInverse]
  abel

end EulerCoerciveProjection
