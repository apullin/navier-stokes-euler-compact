import PDE.FourierElliptic.VectorCalculus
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
# Packet ODE dynamics

Growth and perturbation of the packet ODE, frame stability and quantitative frame renewal, the
ray dynamics, the scalar equation (30) with its global solutions, and the packet source and
base scales. This is the root of the Euler construction on top of the `PDE` library.
-/

open Asymptotics Filter FourierTransform Function LineDeriv MeasureTheory Metric SchwartzMap Topology
open scoped ContDiff NNReal RealInnerProductSpace

variable {E F V α : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [MeasurableSpace α]
noncomputable section
/-!
Order estimates for the scalar ODE occurring in equation (30) of the proposed
Euler packet argument.  These are finite-dimensional ODE results only.
-/

-- tokenizer aliases (EP3-local short names for frequently used lemmas)

open Set Real

namespace EulerPacketGrowth

/-- Barrier comparison for functions differentiable on a closed interval. -/
theorem barrier_c05 {f f' B B' : ℝ → ℝ} {a b} (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (ha : f a ≤ B a) (hB : ∀ t, HasDerivAt B (B' t) t) (h : ∀ t ∈ Icc a b, f t = B t → f' t < B' t) :
    ∀ ⦃t⦄, t ∈ Icc a b → f t ≤ B t :=
  image_le_of_deriv_right_lt_deriv_boundary (HasDerivAt.continuousOn hf)
    (fun t ht ↦ (hf t $ Ico_subset_Icc_self ht).hasDerivWithinAt) ha hB (h · $ Ico_subset_Icc_self ·)

/-- Positivity for a cooperative pair of differential inequalities.  The
nonnegative quadrant is invariant; positivity is not an additional hypothesis. -/
theorem cooperative_nonneg {f g df dg : ℝ → ℝ} {T} K
    (h : ∀ t ∈ Icc 0 T, HasDerivAt f (df t) t ∧ HasDerivAt g (dg t) t ∧ ∃ a b, 0 ≤ a ∧ a < K ∧
      0 ≤ b ∧ b < K ∧ a * g t ≤ df t ∧ b * f t ≤ dg t)
    (h0 : 0 ≤ f 0 ∧ 0 ≤ g 0 := by norm_num [*]) :
    ∀ t ∈ Icc 0 T, 0 ≤ f t ∧ 0 ≤ g t := by
  rcases h0
  choose hf hg a b h using h
  intro t ht
  have key ε : 0 < ε → Icc 0 T ⊆ {s | let E := ε * exp (K * (s - t))
      0 ≤ f s + E ∧ 0 ≤ g s + E} := by
    intro he
    have hE s := (((hasDerivAt_id' s).sub_const t).const_mul K).exp.const_mul ε
    have hF s hs := (hf s hs).add $ hE s
    have hG s hs := (hg s hs).add $ hE s
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin (inter_comm _ _ ▸ ((HasDerivAt.continuousOn hF).prodMk
      $ HasDerivAt.continuousOn hG).preimage_isClosed_of_isClosed isClosed_Icc $ isClosed_Ici.prod isClosed_Ici)
    constructor
    positivity
    positivity
    rintro s ⟨⟨⟩, hs⟩
    rcases Ico_subset_Icc_self hs with hs
    have := h s hs
    have := mul_pos he $ exp_pos $ K * (s - t)
    filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.1 $ hF s hs).2.eventually_const_lt (u := 0) $ by nlinarith,
      (hasDerivAt_iff_tendsto_slope_left_right.1 $ hG s hs).2.eventually_const_lt (u := 0) $ by nlinarith,
      self_mem_nhdsWithin] with y _ _ hxy
    simp_all [slope_pos_iff hxy.out]
    constructor
    linarith
    linarith
  simpa [forall_and, ← le_iff_forall_pos_le_add] using (key · · ht)

theorem flux_D_deriv {β t : ℝ} : HasDerivAt (fun s ↦ 1 + (β * s ^ 2) ^ 2) (4 * β ^ 2 * t ^ 3) t :=
  ((((hasDerivAt_pow 2 t).const_mul β).fun_pow 2).const_add 1).congr_deriv $ by ring

/-- The derivative of `u` recovered from the derivative of a flux `D u`. -/
theorem deriv_of_flux_c05 {D u : ℝ → ℝ} {t F D'} (h : HasDerivAt (fun s ↦ D s * u s) F t)
    (hD : HasDerivAt D D' t := by exact flux_D_deriv) (h0 : ∀ s, D s ≠ 0 := by
      intro
      positivity) :
    HasDerivAt u ((F - D' * u t) / D t) t := by
  convert! h.fun_div hD $ h0 t using 1
  simp_all
  field_simp

section
variable {β} {V V1 : ℝ → ℝ}
    (hb : 0 < β) (hbsmall : β ≤ 1 / 16)
    (hV : ∀ t ∈ Icc 0 (1 / √β), HasDerivAt V (V1 t) t)
    (hflux : ∀ t ∈ Icc 0 (1 / √β),
      HasDerivAt (fun s ↦ (1 + (β * s ^ 2) ^ 2) * V1 s)
        (2 * (1 - β * (β * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV10 : 0 ≤ V1 0)
include hb hbsmall hV hflux hV0 hV10

/-- The precise cosine-hyperbolic growth comparison used after equation (30).
The initial derivative is allowed to be arbitrarily large and nonnegative. -/
theorem equation30_cosh_lower :
    ∀ t ∈ Icc 0 (1 / √β), cosh (t / 2) ≤ V t ∧ sinh (t / 2) ≤ (1 + (β * t ^ 2) ^ 2) * V1 t := by
  have := cooperative_nonneg 3 fun t ht ↦ by
      rcases (hasDerivAt_id' t).div_const 2 with hd
      use (hV t ht).fun_sub hd.cosh, (hflux t ht).fun_sub hd.sinh, (1 + (β * t ^ 2) ^ 2)⁻¹,
        2 * (1 - β * (β * t ^ 2))
      rcases show 0 ≤ 1 - β * t ^ 2 by
        grw [ht.2]
        field_simp
        simp [le_of_lt hb]
        exact ht.1 with h1
      and_intros
      all_goals
        field_simp
        nlinarith [mul_nonneg (sinh_nonneg_iff.2 $ div_nonneg ht.1 zero_le_two) h1, mul_nonneg hb.le h1, cosh_pos $ t / 2, mul_nonneg hb.le $ sq_nonneg t]
  simpa

/-- At `T = 1 / sqrt β`, equation (30) amplifies by at least
`exp (1 / (4 sqrt β))`, uniformly over every nonnegative initial derivative. -/
theorem equation30_endpoint_exponential :
    exp (1 / (4 * √β)) ≤ V (1 / √β) := by
  set x := 1 / (4 * √β)
  have : 1 ≤ x := one_le_one_div (by positivity) $ by nlinarith [sq_sqrt hb.le]
  grw [← (equation30_cosh_lower hb hbsmall hV hflux hV0 hV10 _ ⟨by positivity, le_rfl⟩).1, cosh_eq, show 1 / √β / 2 = x + x by ring, exp_add]
  nlinarith [exp_pos $ -(x + x), add_one_le_exp x]

end

section
variable {D c u u1 v v1 : ℝ → ℝ} {a b} (hu : ∀ t ∈ Icc a b, HasDerivAt u (u1 t) t) (hv : ∀ t ∈ Icc a b, HasDerivAt v (v1 t) t) (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ D s * u1 s) (c t * u t) t) (hfv : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ D s * v1 s) (c t * v t) t)
include hu hv hfu hfv

/-- The Wronskian flux of two solutions of `(D u')' = c u` is conserved. -/
theorem flux_wronskian_constant
    :
    ∀ t ∈ Icc a b,
      u t * (D t * v1 t) - D t * u1 t * v t =
        u a * (D a * v1 a) - D a * u1 a * v a :=
  have hw t ht := ((hu t ht).mul $ hfv t ht).sub $ (hfu t ht).mul $ hv t ht
  constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hw)
    fun t ht ↦ (hw t $ Ico_subset_Icc_self ht).hasDerivWithinAt.congr_deriv $ by ring

/-- The derivative of the quotient of two scalar solutions, expressed using
their initial Wronskian rather than either exponentially large solution. -/
theorem quotient_derivative_of_flux
    (hD : ∀ t ∈ Icc a b, D t ≠ 0) (hupos : ∀ t ∈ Icc a b, u t ≠ 0) t (ht : t ∈ Icc a b) :
      HasDerivAt (fun s ↦ v s / u s)
        ((u a * (D a * v1 a) - D a * u1 a * v a) / (D t * u t ^ 2)) t :=
  ((hv t ht).div (hu t ht) $ hupos t ht).congr_deriv $
    flux_wronskian_constant hu hv hfu hfv t ht ▸ by field_simp [hD]

end

-- SPLIT
variable {ε} {V V1 : ℝ → ℝ} (he : 0 < ε) (hesmall : ε ≤ 1 / 4) (hV : ∀ t, 0 ≤ t → HasDerivAt V (V1 t) t) (hflux : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * V1 s) (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t) (hV0 : V 0 = 1) (hV10 : 0 ≤ V1 0)

include he hesmall hV hflux hV0 hV10

theorem pos_c05 t (ht : t ∈ Icc 0 (1 / ε)) : 0 < V t ∧ 0 ≤ V1 t :=
  (equation30_cosh_lower (sq_pos_of_pos he) (by nlinarith) (hV · ·.1) (hflux · ·.1) hV0 hV10 t $ by rwa [sqrt_sq he.le]).imp
    (cosh_pos _).trans_le fun h ↦ by nlinarith [sinh_nonneg_iff.2 $ div_nonneg ht.1 zero_le_two]

/-- The logarithmic derivative in equation (30) is uniformly bounded away
from the initial time, independently of the initial nonnegative slope. -/
theorem equation30_log_derivative_upper :
    ∀ t ∈ Icc 0 (1 / ε), t * V1 t - (1 + 2 * t) * V t ≤ 0 :=
  barrier_c05 (fun t ht ↦ ((hasDerivAt_id' t).fun_mul $ deriv_of_flux_c05 $ hflux t ht.1).fun_sub
    $ ((hasDerivAt_const_mul 2).const_add 1).fun_mul $ hV t ht.1) (by simp_all) (hasDerivAt_const · 0)
    fun t ht hb ↦ by
      have := pos_c05 he hesmall hV hflux hV0 hV10 t ht
      field_simp
      nlinarith [mul_nonneg ht.1 this.1.le, sq_nonneg $ ε ^ 2 * t, sq_nonneg $ ε ^ 2 * t ^ 2]
set_option maxHeartbeats 400000 in
/-- Positivity, range and Riccati estimate for the inverted scalar solution. -/
theorem invertedScalar_props_c05 {t} y (hy1 : y ≤ 1) (hty : y⁻¹ / ε = t) (hy : 0 < y := by positivity) :
    let f y := V (y⁻¹ / ε) / y
    let g y := -V (y⁻¹ / ε) / y ^ 2 - V1 (y⁻¹ / ε) / (ε * y ^ 3)
    (f 1 ≤ f y ∧ 0 < f y ∧ g y < 0) ∧ ∃ z, ε * y - z * y ^ 2 = -(V1 t / V t) ∧ 0 ≤ z ∧ z ≤ 4 ∧
      (y ≤ 1 / 2 → |z ^ 2 - 2 / (1 + y ^ 4)| ≤ 360 * ε) := by
  intro f g
  set z := fun t ↦ -ε * g (1 - ε * t) / f (1 - ε * t)
  rcases show 0 < f 1 ∧ g 1 < 0 ∧ z 0 ≤ 4 by
    rcases pos_c05 he hesmall hV hflux hV0 hV10 _ ⟨by positivity, le_rfl⟩ with ⟨hp⟩
    rcases equation30_log_derivative_upper he hesmall hV hflux hV0 hV10 _ ⟨by positivity, le_rfl⟩ with hl
    simp_all [z, f, g, ← one_div]
    field_simp at *
    constructor
    all_goals nlinarith with ⟨hf1, hg1, hz0⟩
  have hE s : 0 < s → HasDerivAt f (g s) s ∧
      HasDerivAt (fun z ↦ (1 + (1 * z ^ 2) ^ 2) * g z) ((2 / ε ^ 2 - 2 * s ^ 2) * f s) s := by
    intro hs0
    dsimp [f, g]
    rcases (hasDerivAt_inv $ ne_of_gt hs0).div_const ε with harg
    rcases (hV _ $ by positivity).comp s harg with h0
    constructor
    apply (h0.div (hasDerivAt_id' s) $ ne_of_gt hs0).congr_deriv
    swap
    apply (flux_D_deriv.mul $ (h0.neg.div (hasDerivAt_pow 2 s)
      $ by positivity).sub $ ((deriv_of_flux_c05 $ hflux _ $ by positivity).comp s harg).div ((hasDerivAt_pow 3 s).const_mul ε)
      $ by positivity).congr_deriv
    all_goals
      dsimp
      field_simp
      ring
  rcases show ∃ T, y = 1 - ε * T by
    exists (1 - y) / ε
    field_simp
    ring with ⟨T, rfl⟩
  have hm t : t ∈ Icc 0 T → 1 - ε * t ∈ Ioc 0 1 := by
    rintro ⟨⟩
    constructor
    all_goals nlinarith
  have hd t := ((hasDerivAt_id' t).const_mul ε).const_sub 1
  rcases cooperative_nonneg (3 / ε) fun t ht ↦ by
      rcases hm t ht with ⟨h0, h1⟩
      use ((hE _ h0).1.comp t $ hd t).sub_const $ f 1,
        ((hE _ h0).2.comp t $ hd t).const_sub $ 2 * g 1, ε / (1 + (1 - ε * t) ^ 4),
        2 / ε - 2 * ε * (1 - ε * t) ^ 2
      and_intros
      all_goals
        try simp
        field_simp
        nlinarith [mul_pos (mul_pos he he) hf1, mul_pos he hf1, pow_le_pow_left₀ h0.le h1 2] with hp
  simp only [sub_nonneg, comp_apply] at hp
  rcases right_mem_Icc.2 $ show 0 ≤ T by nlinarith with ht
  rcases hp T ht with ⟨h6, h7⟩
  rcases lt_of_lt_of_le hf1 h6 with h8
  use ⟨h6, h8, by nlinarith⟩, z T
  constructor
  simp [z, f, g, hty, hy] at h8 ⊢
  field_simp
  ring
  clear_value f g
  clear h6 h7 h8
  set R := fun t ↦ √(2 / (1 + (1 - ε * t) ^ 4))
  have key t : t ∈ Icc 0 T → ∃ w r', HasDerivAt z w t ∧ HasDerivAt R r' t ∧ 0 ≤ z t ∧ 1 ≤ R t ∧
      R t ^ 2 ≤ 2 ∧ 0 ≤ r' ∧ r' ≤ 4 * ε ∧
      R t ^ 2 - z t ^ 2 - ε ≤ w ∧ w ≤ R t ^ 2 - z t ^ 2 + 4 * ε * z t := by
    intro ht
    rcases hp t ht with ⟨h6⟩
    rcases lt_of_lt_of_le hf1 h6 with h6
    rcases hm t ht with ⟨h0, h1⟩
    rcases hE _ h0 with ⟨hA, hB⟩
    rcases show 0 ≤ z t by
      apply div_nonneg _ $ le_of_lt h6
      nlinarith with h5
    rcases le_of_lt h0 with h0
    rcases show R t ^ 2 = _ by
      apply sq_sqrt
      positivity with h2
    rcases show 1 ≤ R t by
      apply one_le_sqrt.2
      field_simp
      linarith [pow_le_pow_left₀ h0 h1 4] with hu
    set s := 1 - ε * t
    refine ⟨_, _, ((((deriv_of_flux_c05 hB).comp t $ hd t).const_mul _).fun_div (hA.comp t $ hd t)
      h6.ne').congr_deriv $ show _ = R t ^ 2 * (1 - ε ^ 2 * s ^ 2 + 2 * ε * z t * s ^ 3) - z t ^ 2 by
        simp_all [z, s]
        field_simp
        ring,
      (((hasDerivAt_const t 2).fun_div (((hd t).fun_pow 4).const_add 1)
      $ by positivity).sqrt $ by positivity).congr_deriv $ show _ = 4 * ε * s ^ 3 / ((1 + s ^ 4) ^ 2 * R t) by
        field_simp [s]
        ring,
      ?_⟩
    and_intros
    assumption
    assumption
    all_goals
      try rw [h2]
      field_simp
      nlinarith [pow_le_pow_left₀ h0 h1 2, pow_le_pow_left₀ h0 h1 3, mul_nonneg he.le h5, mul_nonneg (pow_nonneg h0 3) h5]
  choose! w r' hz hr key using key
  rcases barrier_c05 hz hz0 (hasDerivAt_const · 4)
    (fun t ht hb ↦ by nlinarith [key t ht]) ht with h4
  use (key T ht).1, h4
  intro
  have : 1 * (z T - R T) ≤ 18 * ε ∧ -1 * (z T - R T) ≤ 18 * ε := by
    constructor
    all_goals apply le_trans (barrier_c05 (fun t ht ↦ ((hz t ht).fun_sub $ hr t ht).const_mul _) _
                (fun t ↦ ((hasDerivAt_neg t).exp.add_const ε).const_mul 6) _ ht) $ by
                  rw [exp_neg]
                  field_simp
                  nlinarith [add_one_le_exp T]
    any_goals
      intro t ht hb
      nlinarith [key t ht, exp_pos $ -t]
    all_goals
      norm_num
      nlinarith [key 0 $ left_mem_Icc.2 ht.1]
  apply max_le
  all_goals nlinarith [key T ht, (sq_sqrt $ by positivity : R T ^ 2 = _)]
/-- Growth remains at least the value at `x=1` divided by `x` after
inversion.  This is the lower bound used in the exponential gain estimate. -/
theorem equation30_post_inversion_lower x (hx : 1 ≤ x) :
    V (1 / ε) / x ≤ V (x / ε) ∧ 0 < V (x / ε) := by
  have := invertedScalar_props_c05 he hesmall hV hflux hV0 hV10 _
    (inv_le_one_of_one_le₀ hx) rfl
  field_simp at *
  constructor
  all_goals nlinarith

/-- Before `x=1`, the original scalar solution is nondecreasing. -/
theorem equation30_prefix_monotone
    :
    MonotoneOn V (Icc 0 $ 1 / ε) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) (HasDerivAt.continuousOn (hV · ·.1))
    (fun t ht ↦ (hV t (interior_subset ht).1).hasDerivWithinAt) fun t ht ↦
    (pos_c05 he hesmall hV hflux hV0 hV10 t $ interior_subset ht).2

/-- A solution with the source's initial conditions stays positive for every
nonnegative original time, including beyond the inversion point. -/
theorem equation30_global_positive t (ht : 0 ≤ t) :
    0 < V t := by
  by_cases h : t ≤ 1 / ε
  linarith [pos_c05 he hesmall hV hflux hV0 hV10 t ⟨ht, h⟩]
  have := equation30_post_inversion_lower he hesmall hV hflux hV0 hV10 _ $ (div_le_iff₀' he).1 $ le_of_not_ge h
  field_simp at this
  linarith

/-- The derivative of `t V(t)` is strictly positive after inversion. -/
theorem equation30_post_inversion_positive_derivative t : 1 / ε ≤ t → 0 < V t + t * V1 t := by
  rw [div_le_iff₀' he]
  intro h
  have := invertedScalar_props_c05 he hesmall hV hflux hV0 hV10 _
    (inv_le_one_of_one_le₀ h) rfl
  field_simp at this
  nlinarith [sq_nonneg $ ε * t]

/-- After `x=1`, the product `t V(t)` is nondecreasing. -/
theorem equation30_weighted_monotone
    :
    MonotoneOn (fun t ↦ t * V t) (Ici $ 1 / ε) :=
  have hd t ht :=
    (hasDerivAt_id t).fun_mul $ hV t $ le_trans (by positivity) ht
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (HasDerivAt.continuousOn hd)
    (fun t ht ↦ (hd t $ interior_subset ht).hasDerivWithinAt) fun t ht ↦ by
      linarith [equation30_post_inversion_positive_derivative he hesmall hV hflux hV0 hV10 t
        $ interior_subset ht]

/-- The logarithmic slope is bounded uniformly in the initial nonnegative
slope after time one. -/
theorem _root_.EulerPacketFrameStability.equation30_primary_logderivative_bound t (ht : 1 ≤ t) :
    |V1 t / V t| ≤ 4 := by
  by_cases h2 : 1 ≤ ε * t
  · have := inv_pos_of_pos $ lt_of_lt_of_le one_pos h2
    rcases inv_le_one_of_one_le₀ h2 with hy1
    rcases invertedScalar_props_c05 he hesmall hV hflux hV0 hV10 _ hy1 (by field_simp : _ = t) with ⟨-, z, h⟩
    apply max_le
    all_goals nlinarith
  rcases pos_c05 he hesmall hV hflux hV0 hV10 t ⟨by linarith, by field_simp; linarith⟩ with ⟨hp, hp'⟩
  rw [abs_of_nonneg $ by positivity]
  field_simp
  nlinarith [equation30_log_derivative_upper he hesmall hV hflux hV0 hV10 t ⟨by linarith, by field_simp; linarith⟩]

end EulerPacketGrowth

/-!
Relative perturbation estimates for the finite-dimensional scalar ODE in the
Euler packet proposal.  These results do not assert the PDE packet lemma.
-/

namespace EulerPacketPerturbation

open EulerPacketGrowth intervalIntegral

theorem sgn_choice x : ∃ σ : ℝ, (∀ p, σ * p ≤ abs p) ∧ σ * x = abs x :=
  ⟨_, by
    intro
    cases SignType.sign x
    all_goals simp [le_abs, le_total], sign_mul_self x⟩

variable {ε Θ a b δ lam : ℝ} {U U1 V V1 Y Y1 Z Z1 f g : ℝ → ℝ} (he : 0 < ε) (hesmall : ε ≤ 1 / 4) (hlam : 0 ≤ lam) (hT' : 1 ≤ Θ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ) (hd : 0 ≤ δ) (hsmall : 20 * Θ ^ 8 * δ * (b - a) ≤ 1 / 2) (hU : ∀ t, 0 ≤ t → HasDerivAt U (U1 t) t) (hV : ∀ t, 0 ≤ t → HasDerivAt V (V1 t) t) (hfluxU : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U1 s) (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t) (hfluxV : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * V1 s) (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t) (hU0 : U 0 = 1) (hU10' : U1 0 = 0) (hV0 : V 0 = 1) (hV10' : V1 0 = 1) (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y1 t + f t) t) (hfluxY : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y1 s) (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t) (hZ : ∀ t ∈ Icc a b, HasDerivAt Z (Z1 t) t) (hfluxZ : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z1 s) (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t) (hforcing : ∀ t ∈ Icc a b, |f t| + |g t| ≤ δ * (|Y t| + |Y1 t|))
include he hesmall hU hfluxU hU0 hU10'

/-- A fixed upper bound for the zero-slope reference solution on `[0,1]`. -/
theorem equation30_zero_slope_prefix_upper :
    ∀ t ∈ Icc 0 1, U t ≤ exp 3 := by
  intro t ht
  rcases pos_c05 he hesmall hU hfluxU hU0 hU10'.ge with hp
  rcases Icc_subset_Icc_right (one_le_one_div he $ by linarith) ht with h
  nlinarith [hp t h, exp_monotone $ mul_le_of_le_one_right zero_le_three ht.2,
    barrier_c05 (fun t ht ↦ (hU t ht.1).fun_add $ hfluxU t ht.1) (by simp_all)
    (fun t ↦ (hasDerivAt_const_mul 3).exp) (by
      intro s hs hb
      nlinarith [hp s hs, sq_nonneg $ ε ^ 2 * s]) h]

include hlam hV hfluxV hV0 in
/-- The solution with slope `lam ≥ 0` dominates the zero-slope reference
solution by a fixed multiple of `(1+lam)` after time `1`. -/
theorem equation30_slope_uniform_lower (hV10 : V1 0 = lam) t : 1 ≤ t →
    (1 + lam) / (2 * exp 6) * U t ≤ V t := by
  intro ht
  rcases equation30_global_positive he hesmall hU hfluxU hU0 hU10'.ge with hpos
  rcases quotient_derivative_of_flux (hU · ·.1)
    (hV · ·.1) (hfluxU · ·.1) (hfluxV · ·.1)
    (by
      intros
      positivity) (ne_of_gt $ hpos · ·.1) with hq
  rcases HasDerivAt.continuousOn hq with hc
  rcases exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (hc.mono $ Icc_subset_Icc_right ht) (hq · $ Icc_subset_Icc_right ht $ Ioo_subset_Icc_self ·) with ⟨c, ⟨hc0, hc1⟩, hc2⟩
  simp [*] at hc2
  have := hpos c hc0.le
  rw [← le_div_iff₀ $ hpos t $ by linarith, add_div]
  linarith [le_of_le_of_eq (div_le_div_of_nonneg_left hlam (by positivity) $ show _ ≤ 2 * exp 6 by
    have := exp_add 3 3
    norm_num at this
    nlinarith [pow_le_pow_left₀ (by positivity) (by nlinarith : ε * c ≤ 1) 4,
      equation30_zero_slope_prefix_upper he hesmall hU hfluxU hU0 hU10' c ⟨le_of_lt hc0, le_of_lt hc1⟩]) hc2,
    div_le_self zero_le_one $ show 1 ≤ 2 * exp 6 by linarith [add_one_le_exp 6],
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) hc
    (fun s hs ↦ (hq s $ interior_subset hs).hasDerivWithinAt)
    (by
      intros
      simp_all
      positivity) ⟨zero_le_one, ht⟩ ⟨by linarith, le_rfl⟩ ht]

include hT' ha hb

include hab hZ hfluxZ in
/-- The ideal scalar propagator has only a polynomial loss relative to the
zero-slope growing solution.  This proves the reference propagator estimate
used before (32), with the explicit constant `20`. -/
theorem equation30_relative_propagator :
    |Z b| + |Z1 b| ≤ 20 * Θ ^ 8 * (U b / U a) * (|Z a| + |Z1 a|) := by
  rcases ge_of_eq hU10' with hz
  rcases equation30_global_positive he hesmall hU hfluxU hU0 hz with hp
  rcases equation30_prefix_monotone he hesmall hU hfluxU hU0 hz with hpre
  rcases equation30_weighted_monotone he hesmall hU hfluxU hU0 hz with hpost
  set D := fun s ↦ 1 + (ε ^ 2 * s ^ 2) ^ 2
  have H : ∀ t ∈ Icc a b, 0 < U t ∧ |U1 t| ≤ 2 * U t ∧ U a ≤ Θ * U t ∧ 1 ≤ D t ∧ D t ≤ 2 * Θ ^ 4 :=
    fun t ⟨ht, hT⟩ ↦ have h0 := le_trans ha ht
    have := hp t h0
    have h1 := one_le_one_div he $ by linarith
    ⟨this, max_le (le_of_sub_nonpos (barrier_c05 (fun s hs ↦ (deriv_of_flux_c05 $ hfluxU s hs.1).fun_sub $ (hU s hs.1).const_mul 2)
      (by linarith) (hasDerivAt_const · 0) (fun s ⟨h, _⟩ hb ↦ by
        rw [eq_of_sub_eq_zero hb, ← neg_pos]
        field_simp
        ring_nf
        positivity [hp s h]) ⟨h0, le_rfl⟩)) ?_, ?_, by
      simp [D]
      constructor
      all_goals nlinarith [pow_le_pow_left₀ (by positivity) (show ε * t ≤ Θ by nlinarith) 4, pow_le_pow_left₀ zero_le_one hT' 4]⟩
  rcases right_mem_Icc.2 hab with hbI
  rcases H a $ left_mem_Icc.2 hab with ⟨hA, hl, -, h1, h2⟩
  rcases H b hbI with ⟨hB, hl', F3, h3, -⟩
  set N := |Z a| + |Z1 a|
  rcases show |U a * (D a * Z1 a) - D a * U1 a * Z a| ≤ 4 * Θ ^ 4 * U a * N by
    grw [abs_sub, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hA, abs_of_pos $ by positivity, hl, h2]
    nlinarith [mul_nonneg hA.le $ abs_nonneg $ Z1 a] with hW
  have : 0 ≤ 4 * Θ ^ 4 * N := by positivity
  rcases le_trans (abs_sub_abs_le_abs_sub _ _) $ norm_image_sub_le_of_norm_deriv_le_segment' (quotient_derivative_of_flux (hU · $ le_trans ha ·.1) hZ (hfluxU · $ le_trans ha ·.1) hfluxZ (by
      intros
      positivity)
    (H · · |>.1.ne') · · |>.hasDerivWithinAt)
    (fun t ht ↦ by
      rcases H t $ Ico_subset_Icc_self ht with ⟨h4, -, h5, hDt⟩
      rw [norm_eq_abs, abs_div, abs_of_pos $ show 0 < D t * U t ^ 2 by positivity,
        div_le_div_iff₀ (by positivity) hA]
      nlinarith [mul_self_le_mul_self hA.le h5, mul_nonneg (mul_nonneg this $ sq_nonneg Θ) $ sq_nonneg $ U t])
    b hbI with e3
  rcases le_trans (abs_sub_abs_le_abs_sub (U b * Z1 b) $ U1 b * Z b) $ le_trans (by
      rw [← flux_wronskian_constant (hU · $ le_trans ha ·.1) hZ (hfluxU · $ le_trans ha ·.1) hfluxZ b hbI, mul_left_comm, mul_assoc, ← mul_sub,
        abs_mul, abs_of_pos $ lt_of_lt_of_le one_pos h3]
      exact le_mul_of_one_le_left (abs_nonneg _) h3) hW with e5
  simp [abs_div, abs_of_pos, *] at e3 e5
  field_simp at *
  nlinarith [mul_self_le_mul_self hA.le F3, show 0 ≤ N * U b ^ 2 by positivity, show 3 + 12 * Θ ^ 7 + 4 * Θ ^ 6 ≤ 20 * Θ ^ 8 by
    nlinarith [pow_le_pow_left₀ zero_le_one hT' 6, pow_le_pow_left₀ zero_le_one hT' 7], mul_nonneg this $ sq_nonneg $ Θ * U b, mul_nonneg (sq_nonneg $ U b) $ abs_nonneg $ Z1 a, mul_nonneg hA.le $ abs_nonneg $ Z b]
  all_goals rcases le_total t $ 1 / ε with h | h
  linarith [pos_c05 he hesmall hU hfluxU hU0 hz t ⟨h0, h⟩]
  nlinarith [equation30_post_inversion_positive_derivative he hesmall hU hfluxU hU0 hz t h]
  nlinarith [hpre ⟨ha, le_trans ht h⟩ ⟨h0, h⟩ ht]
  have := hp a ha
  by_cases h' : a ≤ 1 / ε
  nlinarith [hpre ⟨ha, h'⟩ ⟨by positivity, le_rfl⟩ h', hpost self_mem_Ici h h]
  nlinarith [hpost (le_of_not_ge h') h ht]

include hV hfluxV hV10' hY hfluxY

/-- Duhamel's inequality for the exact scalar ODE, measured relative to the
zero-slope reference solution.  The forcing may occur in both components. -/
theorem equation30_forced_bound M
    (hf : ∀ s ∈ Icc a b, (|f s| + |g s|) / U s ≤ M) :
    ∀ t ∈ Icc a b,
      |Y t| + |Y1 t| ≤ (20 * Θ ^ 8 * (|Y a| + |Y1 a|) / U a + 20 * Θ ^ 8 * (t - a) * M) * U t := by
  rintro t ⟨ht, hT⟩
  rcases sgn_choice $ Y t with ⟨u, k, m⟩
  rcases sgn_choice $ Y1 t with ⟨v, l, n⟩
  rcases le_trans ha ht with h0
  have hW {s} hs :=
    flux_wronskian_constant (hU · ·.1) (hV · ·.1) (hfluxU · ·.1) (hfluxV · ·.1) s ⟨hs, le_rfl⟩
  simp [*] at hW
  set c := u * U t + v * U1 t
  set d := u * V t + v * V1 t
  have hlin p q {s α β} : 0 ≤ s → s ≤ t → α * U s + β * V s = p ∧ α * U1 s + β * V1 s = q →
      α * c + β * d ≤ 20 * Θ ^ 8 * U t * ((abs p + abs q) / U s) := by
    rintro hs hst ⟨rfl, rfl⟩
    linear_combination le_trans (add_le_add (k _) $ l _) $ equation30_relative_propagator he hesmall hT' hs hst (le_trans hT hb) hU hfluxU hU0 hU10'
      (fun r hr ↦ have h := le_trans hs hr.1
        ((hU r h).const_mul α).fun_add $ (hV r h).const_mul β)
      fun r hr ↦ have h := le_trans hs hr.1
        by simpa [mul_add, mul_left_comm] using ((hfluxU r h).const_mul α).fun_add $ (hfluxV r h).const_mul β
  have hc x hx :=
    have h := le_trans ha hx.1
    have hx := Icc_subset_Icc_right hT hx
    ((((hfluxV x h).fun_mul $ hY x hx).fun_sub
      $ (hV x h).fun_mul $ hfluxY x hx).mul_const c).fun_add
      $ (((hU x h).fun_mul $ hfluxY x hx).fun_sub
      $ (hfluxU x h).fun_mul $ hY x hx).mul_const d
  have := le_trans' (sub_le_integral_of_hasDeriv_right_of_le_Ico ht
    (HasDerivAt.continuousOn hc)
    (HasDerivAt.hasDerivWithinAt $ hc · $ Ico_subset_Icc_self ·)
    continuousOn_const.integrableOn_Icc
    fun x hx ↦ have h := le_trans ha hx.1
      le_trans (hlin _ _ h hx.2.le $ by grind)
        $ mul_le_mul_of_nonneg_left (hf x $ Icc_subset_Icc_right hT $ Ico_subset_Icc_self hx) $ by positivity [equation30_global_positive he hesmall hU hfluxU hU0 hU10'.ge t h0])
      $ sub_le_sub le_rfl $ hlin (Y a) (Y1 a) ha ht $ by grind
  simp_all
  linear_combination this - (u * Y t + v * Y1 t) * hW h0 - m - n

include hab hd hsmall hforcing

/-- A sufficiently small perturbation grows by at most twice the ideal
relative propagator bound.  Smallness is an explicit interval inequality. -/
theorem equation30_perturbed_bound t (ht : t ∈ Icc a b) :
      |Y t| + |Y1 t| ≤ 40 * Θ ^ 8 * (U t / U a) * (|Y a| + |Y1 a|) := by
  have hUp {t} ht := equation30_global_positive he hesmall hU hfluxU hU0 hU10'.ge t $ le_trans ha ht
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) (((HasDerivAt.continuousOn hY).abs.fun_add
      (HasDerivAt.continuousOn (deriv_of_flux_c05 $ hfluxY · ·)).abs).div₀
      (HasDerivAt.continuousOn (hU · $ le_trans ha ·.1)) fun _ h ↦ ne_of_gt $ hUp h.1) with ⟨m, hm, hmax⟩
  rcases hUp hm.1 with h
  have := hUp ht.1
  linear_combination 2 * U t * ((|Y m| + |Y1 m|) / U m * (20 * Θ ^ 8 * δ * hm.2 + hsmall) + (div_le_iff₀ h).2 (equation30_forced_bound he hesmall hT' ha hb hU hV hfluxU hfluxV hU0 hU10' hV10' hY hfluxY _
      (fun s hs ↦ le_trans (mul_div_assoc δ _ _ ▸ div_le_div_of_nonneg_right (hforcing s hs)
        (hUp hs.1).le) $ mul_le_mul_of_nonneg_left (hmax hs) hd) m hm)) + (div_le_iff₀ this).1 (hmax ht)

include hZ hfluxZ in
/-- Quantitative difference from an ideal solution.  A perturbation of
size `δ = O(e Θ^12)` produces the source's `O(e Θ^29)` relative error. -/
theorem equation30_perturbed_difference_bound t (ht : t ∈ Icc a b) :
      |Y t - Z t| + |Y1 t - Z1 t| ≤
        20 * Θ ^ 8 * (U t / U a) * (|Y a - Z a| + |Y1 a - Z1 a|) +
          800 * δ * Θ ^ 17 * (U t / U a) * (|Y a| + |Y1 a|) := by
  rcases equation30_global_positive he hesmall hU hfluxU hU0 hU10'.ge with hUp
  have := hUp a ha
  rcases hUp t $ le_trans ha ht.1 with h
  linear_combination 800 * δ * Θ ^ 16 * U t / U a * (|Y a| + |Y1 a|) * (le_trans (sub_le_self t ha) $ le_trans ht.2 hb) + equation30_forced_bound he hesmall hT' ha hb hU hV hfluxU hfluxV hU0 hU10' hV10'
    (fun t ht ↦ by simpa [add_sub_right_comm] using (hY t ht).fun_sub $ hZ t ht)
    (fun t ht ↦ by simpa [mul_sub, add_sub_right_comm] using (hfluxY t ht).fun_sub $ hfluxZ t ht)
    (40 * δ * Θ ^ 8 * (|Y a| + |Y1 a|) / U a)
    (fun s hs ↦ by
      rw [div_le_iff₀ $ hUp s $ le_trans ha hs.1]
      linear_combination hforcing s hs + δ * equation30_perturbed_bound he hesmall hT' ha hab hb hd hsmall hU hV hfluxU hfluxV hU0 hU10' hV10' hY hfluxY hforcing s hs) t ht

end EulerPacketPerturbation

/-!
The triangular ray system and its perturbation estimates.  These results
derive ray closeness from the differential equations and coefficient errors.
-/

namespace EulerPacketRay

/-- The sum norm of three scalar coordinates. -/
def norm3 (p q n : ℝ) := abs p + abs q + abs n

variable (β) (B : Fin 3 → Fin 3 → ℝ) (i j : Fin 3)

/-- Entries of the triangular ideal ray generator. -/
def idealRayEntry : ℝ :=
  if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 2 then -2 * β else 0

theorem three_term_bound {a b c p q n e}
    (ha : abs a ≤ e) (hb : abs b ≤ e) (hc : abs c ≤ e) :
    |a * p + b * q + c * n| ≤ e * norm3 p q n := by
  grw [abs_add_three]
  simp [norm3, mul_add]
  gcongr

/-- The skew matrix of the moving orthonormal frame in the source. -/
def frameSkew :=
  if i = 0 then if j = 1 then B 0 1 else if j = 2 then B 0 2 else 0
  else if i = 1 then if j = 0 then -B 0 1 else if j = 2 then B 2 1 else 0
  else if j = 0 then -B 0 2 else if j = 1 then -B 2 1 else 0

/-- The older gradient plus rank-one parent shear and error. -/
def parentEntry (B E : Fin 3 → Fin 3 → ℝ) h i j :=
  B i j + E i j + if i = 1 ∧ j = 0 then h else 0

/-- Coordinate scaling for the normalized ray. -/
def rayScale (ε : ℝ) (i : Fin 3) := if i = 1 then ε else 1

/-- Coefficients after the moving-frame transformation and the scaling
`m/s₀=(P,εQ,N)`, `dt/dτ=ε/a`. -/
def scaledRayEntry a ε (M S : Fin 3 → Fin 3 → ℝ) i j :=
  -(ε / a) * (rayScale ε j / rayScale ε i) * (M j i - S j i)

/-- A product difference estimate used to control the projection denominator. -/
theorem abs_product_difference
    {a b c d ea eb A B : ℝ}
    (ha : |a - c| ≤ ea) (hb : |b - d| ≤ eb)
    (hc : abs c ≤ A) (hd : abs b ≤ B) :
    |a * b - c * d| ≤ ea * B + A * eb := by
  grw [abs_sub_le, ← sub_mul, ← mul_sub]
  simp
  gcongr
  all_goals grind

/-- The third velocity coordinate imposed by ray orthogonality. -/
def velocityThird (P Q N U V : ℝ) := -(P * U + Q * V) / N

/-- Squared norm of the scaled ray. -/
def rayDenominator (ε P Q N : ℝ) := P ^ 2 + ε ^ 2 * Q ^ 2 + N ^ 2

/-- The ideal scaled parent action on velocity coordinates. -/
def idealVelocityEntry : ℝ :=
  if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then 1
  else if i = 2 ∧ j = 1 then β else 0

/-- Parent-gradient entries after ray and velocity rescaling. -/
def scaledVelocityEntry a ε (M : Fin 3 → Fin 3 → ℝ) i j :=
  (if i = 1 then ε else 1) * (if j = 1 then 1 else ε) * M i j / a

/-- The scalar pressure numerator in the scaled coordinates. -/
def velocityNumerator (A : Fin 3 → Fin 3 → ℝ) P Q N U V W :=
  P * (A 0 0 * U + A 0 1 * V + A 0 2 * W) +
  Q * (A 1 0 * U + A 1 1 * V + A 1 2 * W) +
  N * (A 2 0 * U + A 2 1 * V + A 2 2 * W)

variable {A : Fin 3 → Fin 3 → ℝ} {Θ ρ e β ε P Q N P₀ Q0 U V W : ℝ} (hT : 1 ≤ Θ) (hr : 0 ≤ ρ) (hrupper : ρ ≤ 1 / 2)
    (hP0 : abs P₀ ≤ Θ ^ 2) (hQ0 : abs Q0 ≤ 2 * Θ ^ 2) (hr' : 0 ≤ ρ) (he : 0 ≤ e) (hb : abs β ≤ 1)
    (hA : ∀ i j, |A i j - idealVelocityEntry β i j| ≤ e)
    (hp : abs P ≤ 2 * Θ ^ 2) (hq : abs Q ≤ 3 * Θ ^ 2) (hn : abs N ≤ 2)
    (hP : |P - P₀| ≤ ρ) (hQ : |Q - Q0| ≤ ρ) (hN : |N - 1| ≤ ρ)
    (hw : abs W ≤ 6 * Θ ^ 2 * (abs U + abs V))

include hT hr hrupper hP0 hQ0 hP hQ hN in
/-- Elimination of the third velocity component and the denominator estimate
are consequences of the proved ray error. -/
theorem ray_geometric_bounds :
    1 / 2 ≤ N ∧ abs P ≤ 2 * Θ ^ 2 ∧ abs Q ≤ 3 * Θ ^ 2 ∧ abs N ≤ 2 ∧
      |velocityThird P Q N U V| ≤ 6 * Θ ^ 2 * (abs U + abs V) ∧
      1 / 4 ≤ rayDenominator ε P Q N ∧
      |rayDenominator ε P Q N - (1 + P₀ ^ 2)| ≤
        6 * ρ * Θ ^ 2 + 9 * ε ^ 2 * Θ ^ 4 := by
  have := one_le_mul_of_one_le_of_one_le hT hT
  unfold rayDenominator
  refine (fun hn hp hq ↦ ⟨hn, hp, hq, ?_⟩) ?_ ?_ ?_
  and_intros
  any_goals grind
  grw [velocityThird, abs_div, abs_neg, abs_add_le, abs_mul, abs_mul, hp, hq, ← le_trans hn $ le_abs_self N]
  nlinarith [abs_nonneg U]
  nlinarith
  rw [abs_le] at *
  constructor
  all_goals nlinarith [sq_le_sq' hq.1 hq.2]

include hT hr' he hb hA hp hq hn hP hQ hN hw in
theorem velocity_numerator_error :
    |velocityNumerator A P Q N U V W - ((P₀ + β) * V + Q0 * U)| ≤
      (49 * e * Θ ^ 4 + 2 * ρ) * (abs U + abs V) := by
  have := one_le_mul_of_one_le_of_one_le hT hT
  have := abs_nonneg U
  have := abs_nonneg V
  have hr i := le_trans (three_term_bound (hA i 0) (hA i 1) $ hA i 2)
    $ mul_le_mul_of_nonneg_left (show norm3 U V W ≤ 7 * Θ ^ 2 * (abs U + abs V) by
      unfold norm3
      nlinarith) he
  rcases le_trans (three_term_bound (hr 0) (hr 1) $ hr 2)
    $ mul_le_mul_of_nonneg_left (show norm3 P Q N ≤ 7 * Θ ^ 2 by
      unfold norm3
      linarith)
      $ by positivity with k1
  rcases le_trans (three_term_bound hP hQ hN)
    $ mul_le_mul_of_nonneg_left (show norm3 V U (β * V) ≤ 2 * (abs U + abs V) by
      simp [norm3]
      nlinarith) hr' with k2
  simp_all [idealVelocityEntry, velocityNumerator]
  grind

/-- Ideal entries of the unprojected two-component velocity equation. -/
def idealUnprojectedEntry : ℝ :=
  if i = 0 then if j = 1 then 2 else 0 else if j = 0 then 1 else 0

/-- A quotient difference bound requiring only the quantitative lower
bounds actually available for the ray denominator. -/
theorem quotient_difference_bound
    {P P0 D D0 ρ d A : ℝ}
    (hD : 1 / 4 ≤ D) (hD0 : 1 ≤ D0)
    (hP : |P - P0| ≤ ρ) (hP0 : abs P0 ≤ A) (hDD : |D - D0| ≤ d) :
    |P / D - P0 / D0| ≤ 4 * ρ + 4 * A * d := by
  rw [div_sub_div _ _ (by linarith) $ by linarith, abs_div, abs_of_pos $ show 0 < D * D0 by positivity,
    div_le_iff₀ $ by positivity, mul_comm D P0]
  nlinarith [abs_product_difference hP (abs_sub_comm D D0 ▸ hDD) hP0
    $ le_of_eq $ abs_of_nonneg $ by linarith, mul_nonneg (le_trans (abs_nonneg _) hP) $ le_trans zero_le_one hD0, mul_le_mul hD hD0 zero_le_one $ by linarith,
    mul_nonneg (le_trans (abs_nonneg _) hP0) $ le_trans (abs_nonneg _) hDD]

variable (A C : Fin 3 → Fin 3 → ℝ) (ε P Q N U V : ℝ)

/-- The first normalized velocity equation with pressure projection. -/
def velocityFirstRhs :=
  let W := velocityThird P Q N U V;
  -(C 0 0 * U + C 0 1 * V + C 0 2 * W) +
    2 * P * velocityNumerator A P Q N U V W / rayDenominator ε P Q N

/-- The second normalized velocity equation with pressure projection. -/
def velocitySecondRhs :=
  let W := velocityThird P Q N U V;
  -(C 1 0 * U + C 1 1 * V + C 1 2 * W) +
    2 * ε ^ 2 * Q * velocityNumerator A P Q N U V W / rayDenominator ε P Q N

end EulerPacketRay

open EulerPacketRay EulerPacketGrowth

namespace EulerPacketFrameStability

variable {Θ ρ η j P Q N P0 Q0 β U V r r0 J : ℝ} (hT : 1 ≤ Θ) (hr' : 0 ≤ ρ) (hrsmall : ρ ≤ 1 / 2) (hh : 0 ≤ η)
    (hhsmall : η ≤ 1 / 2) (hj : 0 ≤ j) (hV : 0 < V) (hP0 : abs P0 ≤ Θ ^ 2) (hQ0 : abs Q0 ≤ 2 * Θ ^ 2)
    (hP : |P - P0| ≤ ρ) (hQ : |Q - Q0| ≤ ρ) (hN : |N - 1| ≤ ρ) (hr0 : abs r0 ≤ 4)
section
variable (hr : |U / V - r0| ≤ 10 * η) (hJ : |J - ((P0 + β) * V + Q0 * U)| ≤ j * (abs U + abs V))
include hhsmall hj hV hQ0 hr0 hr hJ in
/-- Division of the pressure-numerator error is safe once positivity and
the logarithmic-ratio bounds have been derived. -/
theorem pressure_ratio_error :
    |J / V - (P0 + β + Q0 * r0)| ≤ 10 * j + 20 * Θ ^ 2 * η := by
  rcases show |U / V| ≤ 9 by grind with hU
  simp_all [div_sub' hV.ne', abs_div, abs_of_pos hV, div_le_iff₀ hV]
  apply max_le
  all_goals nlinarith [abs_le.1 hJ, abs_le.1 $ norm_mul_le_of_le (α := ℝ) hQ0 hr]

end

variable (hr : |r - r0| ≤ 10 * η)
include hT hr' hrsmall hhsmall hP0 hQ0 hP hQ hN hr0 hr in
/-- The third normalized velocity ratio follows from orthogonality and
the already controlled ray and first velocity ratio. -/
theorem third_ratio_error :
    abs r ≤ 9 ∧ |-(P0 * r0 + Q0)| ≤ 6 * Θ ^ 2 ∧
      |velocityThird P Q N r 1| ≤ 60 * Θ ^ 2 ∧
      |velocityThird P Q N r 1 - -(P0 * r0 + Q0)| ≤ (32 * ρ + 20 * η) * Θ ^ 2 := by
  have : 0 < N := by grind
  refine (fun hrabs g5 ↦ (fun h4 ↦ ⟨hrabs, g5, by nlinarith [le_trans (abs_sub_abs_le_abs_sub _ _) h4], h4⟩) ?_) ?_ ?_
  · have := abs_product_difference hP hr hP0 hrabs
    rw [velocityThird, abs_le] at *
    constructor
    all_goals
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hT hT) hr']
  grind
  grw [abs_neg, abs_add_le, abs_mul, hr0]
  linarith

/-- A normalized parent-gradient row applied to the velocity ratios. -/
def rowAction (A : Fin 3 → Fin 3 → ℝ) i r w :=
  A i 0 * r + A i 1 + A i 2 * w

/-- The cross-product numerator for the next normalized coupling.
The middle argument `Tq` denotes ε times the physical middle component. -/
def frameCrossNumerator (ε P Q N r w Tp Tq Tn : ℝ) :=
  (-N + ε ^ 2 * Q * w) * Tp + (N * r - P * w) * Tq + (P - ε ^ 2 * Q * r) * Tn

/-- Squared norm of the normalized velocity direction. -/
def velocityDirectionNormSq (ε r w : ℝ) := 1 + ε ^ 2 * (r ^ 2 + w ^ 2)

theorem velocity_direction_norm_bound
    {Θ ε r w} (hT : 1 ≤ Θ) (hr : abs r ≤ 9) (hw : abs w ≤ 60 * Θ ^ 2) :
    1 ≤ velocityDirectionNormSq ε r w ∧
      velocityDirectionNormSq ε r w - 1 ≤ 3681 * ε ^ 2 * Θ ^ 4 := by
  unfold velocityDirectionNormSq
  constructor
  all_goals nlinarith [pow_le_pow_left₀ zero_le_one hT 4, sq_le_sq' (neg_le_of_abs_le hr) $ le_of_abs_le hr, sq_le_sq' (neg_le_of_abs_le hw) $ le_of_abs_le hw]

end EulerPacketFrameStability

/-- The coordinate quadratic form of a real three-by-three matrix. -/
def EulerPacketFrameRenewal.quadraticForm3 (B : Fin 3 → Fin 3 → ℝ) p q n :=
  p * (B 0 0 * p + B 0 1 * q + B 0 2 * n) +
  q * (B 1 0 * p + B 1 1 * q + B 1 2 * n) +
  n * (B 2 0 * p + B 2 1 * q + B 2 2 * n)

namespace EulerPacketFrameQuantitative

open EulerPacketFrameStability

/-- Square roots preserve an additive error away from zero. -/
theorem sqrt_error {D c d0 dD} : 1 / 4 ≤ D → c ^ 2 = d0 → 1 ≤ c → |D - d0| ≤ dD →
    |√D - c| ≤ dD := by
  intros
  rw [abs_le] at *
  constructor
  all_goals nlinarith [sqrt_nonneg D, sq_sqrt $ show 0 ≤ D by linarith]

/-- Comparison of the polynomial losses on a common time scale. -/
theorem scaled_power_le
    {Θ K e : ℝ} {n m} (hT : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hnm : n ≤ m) :
    e * Θ ^ n ≤ K * e * Θ ^ m :=
  by
  gcongr
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The source's `Θ^40` frame-renewal estimate, derived from coefficient,
ray, and relative state errors and the actual scalar initial value problem. -/
theorem frame_renewal_order40
    {σ y Θ K e ε P Q N r A} {Z Z1 : ℝ → ℝ}
    (hs' : 0 < σ) (hssmall : σ ≤ 1 / 4) (hy : 0 < y) (hysmall : y ≤ 1 / 2)
    (hT : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (he' : 0 ≤ ε) (hee : ε ≤ e)
    (htT : y⁻¹ / σ ≤ Θ) (hsmall : 1000000 * K * e * Θ ^ 40 ≤ 1)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z1 t) t)
    (hfluxZ : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z1 s)
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hZ0 : Z 0 = 1) (hZ10 : 0 ≤ Z1 0)
    (hP : |P - y⁻¹ ^ 2| ≤ 800 * e * Θ ^ 5)
    (hQ : |Q + 2 * σ * y⁻¹| ≤ 800 * e * Θ ^ 5)
    (hN : |N - 1| ≤ 800 * e * Θ ^ 5)
    (hr : |r + Z1 (y⁻¹ / σ) / Z (y⁻¹ / σ)| ≤ 10 * (K * e * Θ ^ 29))
    (hA : ∀ i j, |A i j - idealVelocityEntry (σ ^ 2) i j| ≤ 3 * e) :
    let w := velocityThird P Q N r 1
    let D := rayDenominator ε P Q N
    let E := velocityDirectionNormSq ε r w
    let J := velocityNumerator A P Q N r 1 w
    let S := frameCrossNumerator ε P Q N r w (rowAction A 0 r w) (rowAction A 1 r w) $ rowAction A 2 r w
    |J / (sqrt D * sqrt E) - 1| ≤
      y ^ 4 + σ ^ 2 * y ^ 2 + 8 * σ * y ^ 3 + 30000000 * K * e * Θ ^ 40 ∧
    |y⁻¹ ^ 2 * S / (J * sqrt E) - 1| ≤ 1500 * σ + 30000000 * K * e * Θ ^ 40 := by
  intro w D E
  rcases inv_anti₀ hy hysmall with hyi
  rcases le_trans (le_div_self (by positivity) hs' $ by linarith) htT with g4
  rcases invertedScalar_props_c05 hs' hssmall hZ hfluxZ hZ0 hZ10 y (by linarith) rfl with ⟨-, z, hR, hz, hz4, herr⟩
  set R := σ * y - z * y ^ 2
  simp [← sub_neg_eq_add, ← hR] at hQ hr
  let D0 := 1 + σ ^ 2 * y ^ 2 - 2 * σ * y * R
  set p := 1 + y ^ 4
  set T := Θ ^ 2
  let N0 := p * z ^ 2 - D0
  set q := √p
  have := pow_le_pow_left₀ hy.le hysmall 2
  rcases mul_pos hs' $ pow_pos hy 3 with h3
  rcases show 1 / 2 ≤ D0 by nlinarith with hD
  rcases show |D0 / q - 1| ≤
        y ^ 4 + σ * y ^ 2 * (σ + 8 * y) ∧
      |N0 / D0 - 1| ≤ 1500 * σ ∧ D0 ≤ 20 ∧ |σ ^ 2| ≤ 1 ∧ |N0| ≤ 20 ∧ |R| ≤ 4 ∧ q ≤ 20 ∧ |-(2 * σ * y⁻¹)| ≤ 2 * T ∧ |y⁻¹ ^ 2| ≤ T ∧ 1 ≤ y⁻¹ ^ 2 * D0 ∧ 1 ≤ y⁻¹ ^ 2 * q ∧ 0 ≤ K * e by
    clear hP hQ hN hr hsmall hR
    rcases one_le_sqrt.2 $ le_add_of_nonneg_right $ le_of_lt $ pow_pos hy 4 with hr
    and_intros
    grw [div_sub_one, abs_div, abs_of_nonneg $ sqrt_nonneg _, div_le_self (abs_nonneg _) hr]
    all_goals try rw [div_sub_one, abs_div, div_le_iff₀]
    any_goals apply max_le
    all_goals nlinarith [abs_le.1 $ herr hysmall, pow_le_pow_left₀ hy.le hysmall 3, sq_sqrt $ show 0 ≤ p by positivity, pow_le_pow_left₀ hz hz4 2, div_mul_cancel₀ 2 $ show p ≠ 0 by positivity, le_abs_self D0] with ⟨hB3, hB4, hA1, g3, hA2, hr0, h2, hQ1, hP1, k1, kC, hKe⟩
  have : ∀ n ∈ List.range' 0 40, _ ∧ _ ∧ ε ^ 2 * Θ ^ n ≤ e * Θ ^ n := fun n _ ↦ ⟨scaled_power_le hT hK he n.le_succ, scaled_power_le hT le_rfl hKe n.le_succ, by
    gcongr
    nlinarith [scaled_power_le hT hK he $ Nat.zero_le 40]⟩
  simp [List.range'] at this
  rcases third_ratio_error hT (by positivity) (by linarith) (by linarith) hP1 hQ1 hP hQ hN hr0 hr with ⟨hrabs, g5, hwabs, hw⟩
  rcases ray_geometric_bounds (ε := ε) hT (by positivity) (by linarith) hP1 hQ1 hP hQ hN with ⟨-, hp', hq', hn', hw', hD1, hDE⟩
  rcases velocity_direction_norm_bound hT hrabs hwabs with ⟨hE1, hEE⟩
  rcases one_le_sqrt.2 hE1 with h1
  have := sqrt_le_self_iff.2 $ .inr hE1
  have qe {D C J dD} j0 dJ : dD ≤ 1 / 2 → 1 ≤ C → |D - C| ≤ dD → |J - j0| ≤ dJ → abs j0 ≤ Θ ^ 2 * 20 → C ≤ Θ ^ 2 * 20 →
      |J / (D * √E) - 1| ≤ |j0 / C - 1| + 4 * dJ + 160 * T * dD + 5889600 * e * Θ ^ 8 := by
    intro hD k1 hDE hJE k2 hroot
    grw [abs_sub_le _ $ j0 / C, quotient_difference_bound (by nlinarith only [hD, h1, k1, abs_le.1 hDE]) k1 hJE k2 $ mul_one C ▸ abs_product_difference hDE (max_le (le_trans (sub_le_sub_right this 1) hEE) $ by linarith) (max_le hroot $ by linarith) (max_le (by linarith : √E ≤ 2) $ by linarith)]
    linarith
  rcases pressure_ratio_error (by linarith) (by positivity) one_pos hQ1 hr0 (div_one r ▸ hr)
    $ velocity_numerator_error hT (by positivity) (by positivity) g3 hA hp' hq' hn' hP hQ hN hw' with hJ
  rw [div_one, show y⁻¹ ^ 2 + σ ^ 2 + -(2 * σ * y⁻¹) * R = y⁻¹ ^ 2 * D0 by
    field_simp
    ring] at hJ
  constructor
  apply le_trans $ qe _ _ _ kC (sqrt_error hD1 _ kC hDE) hJ _ _
  rw [mul_div_mul_left _ _ $ by positivity]
  linarith
  linarith
  field_simp
  rw [sq_sqrt $ by positivity]
  ring
  rw [abs_of_nonneg $ by linarith]
  gcongr
  gcongr
  apply le_trans $ qe (_ * N0) (T * (1000000 * K * e * Θ ^ 38)) _ k1 hJ
    ?_ (by
      rw [abs_mul]
      gcongr)
    $ by gcongr
  rw [mul_div_mul_left _ _ $ by positivity]
  linarith
  linarith
  rewrite [← mul_sub, abs_mul]
  gcongr
  have h i := le_trans (three_term_bound (hA i 0) (hA i 1) $ hA i 2) $ mul_le_mul_of_nonneg_left (show norm3 r 1 w ≤ 10 + 60 * T by
      simp [norm3]
      linarith) $ by positivity
  simp [Fin.forall_fin_succ, idealVelocityEntry, add_sub_assoc', sub_add_eq_add_sub, sub_mul] at h
  rcases h with ⟨hTp, hTq, hTn⟩
  rcases le_trans (abs_sub_le _ r _) $ add_le_add hTq hr with hq
  have := abs_product_difference hTp hN abs_one.le hn'
  have := abs_product_difference (abs_product_difference hq hr hr0 hrabs) hN (norm_mul_le_of_le (α := ℝ) hr0 hr0) hn'
  have := abs_product_difference (abs_product_difference hq hw hr0 hwabs) hP (norm_mul_le_of_le (α := ℝ) hr0 g5) hp'
  have := abs_product_difference hTn hP g3 hp'
  have : |ε ^ 2 * Q * (w * rowAction A 0 r w - r * rowAction A 2 r w)| ≤ ε ^ 2 * (3 * T) * (60 * T * 2 + 9 * 2) := by
    simp [rowAction]
    grw [abs_sub]
    simp
    gcongr
    all_goals
      rw [abs_le] at *
      constructor
      all_goals linarith
  simp only [frameCrossNumerator, rowAction, abs_le, show N0 = (y⁻¹ ^ 2 * R - σ * y⁻¹) ^ 2 + R ^ 2 - 1 by
    field_simp
    ring] at *
  constructor
  all_goals linarith
end EulerPacketFrameQuantitative

namespace EulerPacketExistence

open Nat ContractingWith FloorSemiring Prod

/-- Global construction of equation (30) for arbitrary real initial data. -/
theorem equation30_exists_global {β} (hb' : 0 ≤ β) (hbupper : β ≤ 1)
    a b :
    ∃ V W : ℝ → ℝ, V 0 = a ∧ W 0 = b ∧
      (∀ t, HasDerivAt V (W t) t) ∧
      ∀ t, HasDerivAt (fun s ↦ (1 + (β * s ^ 2) ^ 2) * W s)
        (2 * (1 - β * (β * t ^ 2)) * V t) t := by
  rcases exists_global_solution (K := max 1 $ 3 + 4) (by fun_prop (disch :=
        intros
        positivity))
    (fun t ↦ let D := 1 + (β * t ^ 2) ^ 2
      (LipschitzWith.prod_snd.prodMk $ ((lipschitzWith_smul $ (2 - 2 * (β * t) ^ 2) / D).comp .prod_fst).sub $ (lipschitzWith_smul $ 4 * β ^ 2 * t ^ 3 / D).comp .prod_snd).weaken $ by
      gcongr
      all_goals
        push_cast [← NNReal.coe_le_coe, D]
        rw [mul_one, norm_eq_abs, abs_le, le_div_iff₀, div_le_iff₀]
        constructor
        all_goals nlinarith [pow_le_pow_left₀ hb' hbupper 2, sq_nonneg $ β * t ^ 2 - β]) (a, b) with ⟨u, hu0, hud⟩
  use fst ∘ u, snd ∘ u, congrArg fst hu0, congrArg snd hu0, (hud · |>.fst)
  intro t
  apply (flux_D_deriv.mul (hud t).snd).congr_deriv
  simp
  field_simp
  ring

end EulerPacketExistence

/-!
Convergence estimates for the actual quadratic scale recurrence in (37).
The sequence is reindexed so that `x 0 = x_{J-1}` and
`x (n+1) = (J+n)^2 x n`; hence `J+n` is the stage index in the source.
-/

namespace EulerScale

variable {j x : ℕ → ℝ} (hj : ∀ n, 1 ≤ j n) (hj1 : ∀ n, j (n + 1) = j n + 1) (hx0 : ∀ n, 0 < x n)
  (hx : ∀ n, x (n + 1) = j n ^ 2 * x n)

theorem stage_ratio_tendsto J d (A : ℝ) (B : ℕ) (hAB : A < B) (hJ : d < J := by omega) :
    Tendsto (fun n ↦ ((J + n : ℕ) : ℝ) ^ A / (J - d + n : ℕ) ^ B) atTop $ 𝓝 0 := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) $ by simpa using ((tendsto_rpow_neg_atTop $ sub_pos.2 hAB).comp $ tendsto_atTop_add_const_left _ (J : ℝ) tendsto_natCast_atTop_atTop).const_mul (J ^ B : ℝ)
  have := tsub_pos_of_lt hJ
  have := pos_of_gt hJ
  push_cast
  rw [rpow_sub_natCast $ by positivity]
  field_simp
  rw [← mul_pow]
  gcongr
  norm_cast
  nlinarith

/-- Positivity propagates through the scale recurrence from any positive initial scale. -/
theorem quadratic_growth_pos J (hJ : 1 ≤ J) (x : ℕ → ℝ) (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ↑(J + n) ^ 2 * x n) :
    ∀ n, 0 < x n := Nat.rec hx0 $ by
  intros
  rw [hx]
  positivity

include hj hx0 hx hj1

theorem scale_doubles A (n : ℕ) : 2 ^ (A + 1) ≤ n + j 0 →
    2 * (x n / j n ^ A) ≤ x (n + 1) / j (n + 1) ^ A := by
  have : n + j 0 ≤ j n := by induction n <;> grind
  intro
  have := hj n
  rw [hx, hj1]
  trans 2 ^ (A + 1) * x n / (2 * j n) ^ A
  field_simp
  ring_nf
  rfl
  gcongr
  all_goals nlinarith [hx0 n]

theorem logb C p q n :
    |C + p * log (j n) + q * log (x n)| ≤ (abs C + abs p + abs q + abs q * |log (x 0)|) * j n ^ 2 := by
  have hl n : |log (x n)| ≤ |log _| + j n ^ 2 := n.rec (le_add_of_nonneg_right $ by positivity)
    fun n ih ↦ by
      rw [hx, log_mul, log_pow, hj1]
      all_goals grind [log_le_self, log_nonneg]
  rcases hj n with h1
  grw [abs_add_three, abs_mul, abs_mul, abs_of_nonneg $ log_nonneg h1, hl n, log_le_self $ by positivity]
  nlinarith [le_self_pow₀ h1 two_ne_zero, abs_nonneg C, abs_nonneg p, mul_nonneg (abs_nonneg q) $ abs_nonneg $ log $ x 0]

end EulerScale

open EulerScale

variable (J) (x : ℕ → ℝ) (n)

namespace EulerPacketSourceScales

/-- A fixed polynomial majorant for the dimensionless stage horizon. -/
def sourceTheta J C (x : ℕ → ℝ) n :=
  C * (1 + ↑(J + n) ^ 2 * x n ^ 2)

/-- The older gradient bound expressed using the quadratic recurrence. -/
def sourceOlderGradient :=
  1 + exp (x n / (↑(J - 1 + n) ^ 2 * ↑(J - 2 + n) ^ 7))

/-- The horizon majorant is bounded by a single monomial. -/
theorem sourceTheta_bounds {J} (hJ : 1 ≤ J) {C} (hC : 1 ≤ C)
    {x} (hx : ∀ n, 1 ≤ x n)  n :
    1 ≤ sourceTheta J C x n ∧
      sourceTheta J C x n ≤ 2 * C * ↑(J + n) ^ 2 * x n ^ 2 := by
  have : 1 ≤ (↑(J + n) * x n) ^ 2 := by bound
  unfold sourceTheta
  constructor
  all_goals nlinarith

/-- The explicit logarithmic scale comparison also allows an arbitrary
fixed polynomial prefactor. -/
theorem polynomial_source_scale_summable
    (J d B : ℕ) (hJ : d < J) {x : ℕ → ℝ} (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ↑(J + n) ^ 2 * x n)
    (A b c C : ℝ) p q (hAB : A < B) (hb : 0 < b) (hC : 0 < C) :
    Summable fun n ↦ C * ↑(J + n) ^ p * x n ^ q *
      exp (-b * (x n / ↑(J + n) ^ A) +
        c * (x n / ↑(J - d + n) ^ B)) := by
  have hj n : (1:ℝ) ≤ ↑(J + n) := by bound
  rcases quadratic_growth_pos J hJ.pos x hx0 hx with hp
  have ps m : Summable fun n ↦ (x n / ↑(J + n) ^ m)⁻¹ := by
    apply summable_of_ratio_norm_eventually_le one_half_lt_one
    filter_upwards [eventually_ge_atTop $ 2 ^ (m + 1)] with n h
    simpa [abs_of_pos, hp, mul_comm, -Nat.cast_add] using inv_anti₀ (by positivity [hp n, hj n]) $ scale_doubles hj (by grind) hp hx m n $ by
      norm_cast
      omega
  apply ((ps B).mul_left b⁻¹).of_norm_bounded_eventually_nat
  have := div_pos hb four_pos
  filter_upwards [(mul_zero c ▸ (stage_ratio_tendsto J d A B hAB).const_mul c).eventually_le_const this, ((ps $ B + 2).mul_left $ |log C| + abs ↑p + abs ↑q + abs ↑q * |log (x 0)|).tendsto_atTop_zero.eventually_le_const this] with n hn hl
  rcases hj n with h1
  have := hp n
  rw [pow_add, ← div_div, inv_div, mul_div_assoc', div_le_iff₀] at hl
  rcases div_le_div_of_nonneg_left this.le (by positivity) $ rpow_natCast _ B ▸ rpow_le_rpow_of_exponent_le h1 hAB.le with hX
  rcases mul_le_mul_of_nonneg_right hn $ le_trans (by positivity) hX with h4
  rw [mul_assoc, div_mul_div_cancel₀'] at h4
  rw [norm_eq_abs, ← exp_log_eq_abs, log_mul, log_mul, log_mul, log_pow, log_pow, log_exp, ← mul_inv, le_inv_comm₀, ← exp_neg]
  apply le_trans _ two_mul_le_exp
  nlinarith [le_of_abs_le $ logb hj (by grind) hp hx (log C) p q n]
  all_goals positivity

end EulerPacketSourceScales

/-- The following time width, using `x_j=j²x_{j-1}` twice. -/
def EulerPacketSourceTime.sourceNextTimeWidth :=
  3 * (↑(J + n) + 1) ^ 2 * ↑(J + n) ^ 4 * x n ^ 2 *
    exp (-x n / (2 * ↑(J + n) ^ 5))

/-- A negative total real power absorbs a fixed monomial horizon. -/
theorem EulerPacketBaseScales.base_power_decay (T p : ℝ) (m k : ℕ)
    (hp : p + 2 * m + k < 0) :
    Tendsto (fun x ↦ x ^ p * (T * x ^ 2) ^ m * x ^ k) atTop $ 𝓝 0 := by
  apply (mul_zero (T ^ m) ▸ (tendsto_rpow_neg_atTop $ neg_pos.2 hp).const_mul _).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [rpow_add hx]
  norm_cast
  ring

end
