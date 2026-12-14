import PDE.Evolution.PeriodicUniqueness
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Normed.Group.ZeroAtInfty
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Algebra.Order.Chebyshev

/-!
# Whole-space comparison and uniqueness

Finite-energy setup, compact energy identities, comparison cutoffs, conservative differences of
two solutions, Riesz transforms and their commutators, weak pressure recovery, pressure-flux
bounds, and uniqueness of classical solutions on `ℝ³` on compact time intervals.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped BigOperators ContDiff Topology InnerProductSpace Pointwise
open Filter MeasureTheory Set ProblemStatement Function InnerProductSpace Metric Real
namespace ComparatorBridge
open CylindricalResidual (dCoord)
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
open SpacetimeGluing (infty_add_one_le)
open SpatialCurl (contDiff_spatialSlice)
open ContDiff (diff)
open scoped Laplacian RealInnerProductSpace
open EuclideanSpace Pi Measure Eventually
open ContinuousLinearMap (mul norm_smulRight_apply opNorm_comp_le mul_apply')
open Finset (mul_sum smul_sum sum_mul sum_le_sum sum_neg_distrib)
-- === Whole-space uniqueness ===
open NormedSpace FourierTransform SchwartzMap
open scoped Convolution ZeroAtInfty
open PiLp (norm_apply_le)

-- === NavierStokes.R3.ComparisonSetup ===
abbrev comparisonLpNorm p (f : Space → E) := lpNorm f p volume
abbrev L2n (f : Space → E) := comparisonLpNorm 2 f
def UniformFiniteEnergy T (u : VelocityField) :=
  ∃ E, 0 ≤ E ∧ ∀ t ∈ Icc 0 T, let g x := u (t, x)
    MemLp g 2 ∧ L2n g ≤ E
theorem norm_clm_le_sum (A : LinR Space E) :
    ‖A‖ ≤ ∑ k, ‖A (coordinateVector k)‖ :=
  A.opNorm_le_bound (by positivity) fun v ↦ by
    grw [clm_sum A v, sum_mul, norm_sum_le]
    gcongr
    grw [norm_smul, mul_comm, norm_apply_le]
def tensorDiff (u v : VelocityField) t i j x :=
  u (t, x) i * u (t, x) j - v (t, x) i * v (t, x) j
section
open ENNReal
variable [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Space → E} {g : Space → V}
theorem lpNorm_mono_of_norm_le (hg : MemLp g p) (hfg : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    comparisonLpNorm p f ≤ comparisonLpNorm p g :=
  (lpNorm_mono_real hg.norm hfg).trans_eq $ lpNorm_norm hg.1 _
theorem memLp_le_sum_norm [Fintype ι] {g : ι → Space → V}
    (hf : AEStronglyMeasurable f) (hg : ∀ i, MemLp (g i) 2)
    (hle : ∀ x, ‖f x‖ ≤ ∑ i, ‖g i x‖)
    (hC : ∀ i, L2n (g i) ≤ C) :
    MemLp f 2 ∧ L2n f ≤ Fintype.card ι * C :=
  have := memLp_finsetSum' .univ fun i _ ↦ (hg i).norm
  ⟨this.mono' hf $ by simp_all, (lpNorm_mono_real this $ by simp_all).trans $ (lpNorm_sum_le (fun i _ ↦ (hg i).norm) one_le_two).trans $
    (sum_le_sum fun i _ ↦ (lpNorm_norm (hg i).1 _).trans_le $ hC i).trans_eq $ by simp⟩
theorem lpNorm_le_mul_add_mul
    {h : Space → G} (hg : MemLp g 2) (hh : MemLp h 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : ∀ x, ‖f x‖ ≤ a * ‖g x‖ + b * ‖h x‖) :
    L2n f ≤ a * L2n g + b * L2n h :=
  have := hg.norm.const_smul a
  (lpNorm_mono_real (this.add $ hh.norm.const_smul b) hle).trans $ (lpNorm_add_le this one_le_two).trans_eq $ by
    simp_all [lpNorm_const_smul, hg.1, hh.1, abs_of_nonneg]
section
variable {φ : SF} {g : Space → G} (hφ : MemLp φ p) (hg : MemLp g q)
include hφ hg
theorem lpNorm_smul_le
    [HolderTriple p q r] :
    comparisonLpNorm r (φ • g) ≤ comparisonLpNorm p φ * comparisonLpNorm q g := by
  simpa [← toReal_eLpNorm, hφ.1, hg.1, hφ.1.smul hg.1] using toReal_mono (mul_ne_top hφ.eLpNorm_ne_top hg.eLpNorm_ne_top)
    $ eLpNorm_smul_le_mul_eLpNorm hg.1 hφ.1
theorem norm_integral_smul_le
    [CompleteSpace G] [HolderTriple p q 1] :
    ‖∫ x, φ x • g x‖ ≤ comparisonLpNorm p φ * comparisonLpNorm q g :=
  (norm_integral_le_integral_norm _).trans $
    (lpNorm_one_eq_integral_norm $ hφ.1.smul hg.1).symm.trans_le $ lpNorm_smul_le hφ hg
end
theorem lpNorm_two_sq_eq_l2Sq (hf : MemLp f 2) : L2n f ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [L2n, comparisonLpNorm, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ofNat_ne_top hf.1]
  norm_num [← sqrt_eq_rpow]
  exact sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
abbrev sobolevConstant := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2
theorem lpNorm_six_le [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {f : Space → Y} (hf : Sm f) (hs : HasCompactSupport f) :
    comparisonLpNorm 6 f ≤ sobolevConstant * L2n (fderiv ℝ f) := by
  have := hf.continuous_fderiv nofun
  simpa [ toReal_eLpNorm, hf.continuous.aestronglyMeasurable, this.aestronglyMeasurable] using
    toReal_mono (mul_ne_top coe_ne_top (this.memLp_of_hasCompactSupport $ hs.fderiv ℝ).eLpNorm_ne_top) $ eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume (hf.of_le $ by simp) hs (p := 2) (p' := 6) (by norm_num) (by simp) $ by norm_num
end
abbrev ComplexTest := SchwartzMap Space ℂ
abbrev FCL := fourierCLE ℂ ComplexTest
theorem lpNorm_fourier_eq :
    L2n (FCL f) = L2n f := by
  simpa [norm_toLp, toReal_eLpNorm, SchwartzMap.continuous, Continuous.aestronglyMeasurable] using norm_fourier_toL2_eq f
def partialCLM i :=
  LineDeriv.lineDerivOpCLM ℂ ComplexTest $ coordinateVector i
def laplacianCLM :=
  LineDeriv.laplacianCLM ℂ Space ComplexTest
theorem fourier_partialCLM_apply i ψ ξ :
    FCL (partialCLM i ψ) ξ =
      (2 * (π : ℂ) * Complex.I * ξ i) * FCL ψ ξ := by
  simp [partialCLM, fourier_lineDerivOp_eq, smulLeftCLM_apply_apply $ show (· i : SF).HasTemperateGrowth from (proj i).hasTemperateGrowth, coordinateVector, inner_single_right, mul_assoc]

theorem fourier_laplacianCLM_apply ψ ξ :
    FCL (laplacianCLM ψ) ξ =
      (-(4 * (π : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * FCL ψ ξ := by
  simp [laplacianCLM, laplacian_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply,
    smulLeftCLM_apply_apply (by fun_prop : (‖·‖ ^ 2 : SF).HasTemperateGrowth)]
  ring
theorem partial_laplacian_comm k ψ :
    partialCLM k (laplacianCLM ψ) = laplacianCLM (partialCLM k ψ) := by
  apply FCL.injective
  ext
  simp only [fourier_partialCLM_apply, fourier_laplacianCLM_apply]
  ring

-- === NavierStokes.R3.CompactEnergy ===
theorem compact_partial
    {f : Space → V} (hf : HasCompactSupport f) i :
    HasCompactSupport $ dCoord i f :=
  hf.fderiv_apply ℝ $ coordinateVector i
open AxisymmetricResidual (scalarLaplacian)
section
variable {f ψ : SF} (hpsiq : Sm ψ) (hf : Sm f) (hc : HasCompactSupport ψ)

include hpsiq hf hc
theorem integrable_mul_test : Integrable fun x ↦ f x * ψ x :=
  (hf.continuous.mul hpsiq.continuous).integrable_of_hasCompactSupport hc.mul_left
theorem integral_partial_mul i :
    (∫ x, dCoord i f x * ψ x) = -(∫ x, f x * dCoord i ψ x) :=
  neg_eq_iff_eq_neg.mp (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_test hpsiq (sps hf i) hc)
    (integrable_mul_test (sps hpsiq i) hf $ compact_partial hc i)
    (integrable_mul_test hpsiq hf hc)
    (fun x _ ↦ diff hf x) fun x _ ↦ diff hpsiq x).symm

omit hf hc in
theorem integral_div_test {f : Fin 3 → SF}
    (hf : ∀ i, Sm $ f i)
    (hc : HasCompactSupport ψ ∨ ∀ i, HasCompactSupport $ f i) :
    (∫ x, (∑ i, dCoord i (f i) x) * ψ x) =
      -(∑ i, ∫ x, f i x * dCoord i ψ x) := by
  simp [sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ ?_, ← sum_neg_distrib]
  congr 1
  ext i
  rcases hc with h | h
  exact integral_partial_mul hpsiq (hf i) h i
  simpa [mul_comm, neg_eq_iff_eq_neg] using (integral_partial_mul (hf i) hpsiq (h i) i).symm
  exact ((sps (hf i) i).continuous.mul hpsiq.continuous).integrable_of_hasCompactSupport $
    hc.elim (·.mul_left) fun h ↦ (compact_partial (h i) i).mul_right

theorem integral_test_laplacian :
    (∫ x, f x * scalarLaplacian ψ x) = -(∑ i, ∫ x, dCoord i f x * dCoord i ψ x) := by
  change (∫ x, f x * ∑ i, dCoord i (dCoord i ψ) x) = _
  simpa [mul_comm] using integral_div_test hf (sps hpsiq) (.inr (compact_partial hc ·))
omit hf hc in
theorem integral_weighted_fderiv_apply {v : VF} (hchi : Sm χ) (hv : Sm v) (hcchi : HasCompactSupport χ) (hdiv : ∀ x, (∑ i, dCoord i v x i) = 0) :
    (∫ x, χ x * rDeriv ψ x (v x)) =
      -(∫ x, ψ x * rDeriv χ x (v x)) := by
  have hF i := hchi.mul $ component_contDiff hv i
  have := integral_div_test hpsiq hF $ .inr fun i ↦ hcchi.mul_right
  rw [← integral_finsetSum _ fun i _ ↦ ?_] at this
  simp [↓divergence_mul hchi hv, ↓hdiv, mul_assoc,
    ← mul_sum, dCoord, clm_sum (rDeriv ψ _) $ v _, mul_comm $ ψ _] at this ⊢
  linarith
  exact ((hF i).continuous.mul (sps hpsiq i).continuous).integrable_of_hasCompactSupport hcchi.mul_right.mul_right
end

-- === NavierStokes.R3.ComparisonCutoffs ===
instance : ENNReal.HolderTriple (6 / 5) 6 1 :=
  .of_toReal $ by
    constructor
    all_goals norm_num
instance : ENNReal.HolderTriple 2 3 $ 6 / 5 :=
  .of_toReal $ by
    constructor
    all_goals norm_num
section
open Classical
def baseBump : ContDiffBump (0 : Space) :=
  ⟨1, 2, one_pos, one_lt_two⟩
section
variable (R : ℝ) (x : Space)
def cutoff := baseBump $ R⁻¹ • x
abbrev weight := cutoff R x ^ 8
abbrev multiplier := cutoff R x ^ 2
def cutoffVelocity (w : VF) := (cutoff R · ^ 4) • w
theorem cutoff_nonneg : 0 ≤ cutoff R x :=
  baseBump.nonneg
theorem cutoff_le_one : cutoff R x ≤ 1 :=
  baseBump.le_one
theorem cutoff_smooth : Sm $ cutoff R :=
  baseBump.contDiff.comp $ by fun_prop
theorem weight_smooth : Sm $ weight R :=
  (cutoff_smooth R).pow 8
theorem cutoffPower_bound k n :
    ∃ C, ∀ x, ‖jDeriv n (baseBump · ^ (k+1)) x‖ ≤ C :=
  JetBounds.compactSupport_bound (baseBump.contDiff.pow _)
    (baseBump.hasCompactSupport.comp_left $ zero_pow k.succ_ne_zero) n
abbrev cutoffPowerConstant k n := |choose $ cutoffPower_bound k n|

theorem cutoffVelocity_smooth (hw : Sm w) :
    Sm $ cutoffVelocity R w :=
  ((cutoff_smooth R).pow 4).smul hw
end
section
variable {R : ℝ} (hR : 0 < R)
include hR
theorem cutoff_eq_one (hx : ‖x‖ ≤ R) :
    cutoff R x = 1 := by
  apply baseBump.one_of_mem_closedBall
  simpa [norm_smul, abs_of_pos hR, inv_mul_le_iff₀ hR, baseBump] using hx
theorem cutoff_hasCompactSupport : HasCompactSupport $ cutoff R :=
  baseBump.hasCompactSupport.comp_homeomorph $ Homeomorph.smulOfNeZero R⁻¹ $ by positivity
theorem cutoff_pow_compact (hk : k ≠ 0 := by norm_num) :
    HasCompactSupport (cutoff R · ^ k) :=
  (cutoff_hasCompactSupport hR).comp_left $ zero_pow hk
theorem cutoffPower_derivative_le k n x :
    ‖iteratedFDeriv ℝ n (cutoff R · ^ (k+1)) x‖ ≤ cutoffPowerConstant k n / R ^ n := by
  erw [iteratedFDeriv_comp_const_smul R⁻¹ $ baseBump.contDiff.pow _]
  simp [norm_smul, abs_of_pos hR, div_eq_inv_mul]
  gcongr
  exact (choose_spec (cutoffPower_bound k n) _).trans $ le_abs_self _
theorem cutoffVelocity_compact w :
    HasCompactSupport $ cutoffVelocity R w :=
  (cutoff_pow_compact hR).smul_right
/-- The same weighted velocity controls the pressure pairing and the cubic transport flux. -/
theorem cutoff_velocity_bound (hs : Sm w) (hw : MemLp w 2) (hM : L2n w ≤ M) (hB : comparisonLpNorm 6 (cutoffVelocity R w) ≤ B) :
    let g x := cutoff R x ^ 2 * ‖w x‖
    let h x := cutoff R x ^ 6 * ‖w x‖ ^ 3
    MemLp g 3 ∧ comparisonLpNorm 3 g ≤ (M + 1) * (B + 1) ∧ Integrable h ∧ (∫ x, h x) ≤ M * (M + 1) * (B + 1) ^ 2 := by
  intro g h
  have hweighted : MemLp _ 6 volume := (cutoffVelocity_smooth R hs).continuous.memLp_of_hasCompactSupport $ cutoffVelocity_compact hR w
  have hM0 := lpNorm_nonneg.trans hM
  have hm : MemLp _ 3 volume := (((cutoff_smooth R).continuous.fun_pow 2).fun_mul hs.continuous.norm).memLp_of_hasCompactSupport (cutoff_pow_compact hR).mul_right
  set X := comparisonLpNorm 3 g
  have : X ^ 3 = ∫ x, h x := by
    unfold X comparisonLpNorm
    rw [lpNorm_eq_integral_norm_rpow_toReal three_ne_zero ENNReal.ofNat_ne_top hm.1, ← rpow_natCast, ← rpow_mul $ by positivity]
    norm_num [h, mul_pow, ← pow_mul]
  have := this ▸ (integral_congr_ae $ .of_forall fun x ↦ by simp [cutoffVelocity, norm_smul, abs_of_nonneg, cutoff_nonneg]
                                                            ring).trans_le ((le_norm_self _).trans $ (norm_integral_smul_le (hm.smul hw.norm (r := 6 / 5)) hweighted.norm).trans $ mul_le_mul ((lpNorm_smul_le hw.norm hm).trans $ mul_le_mul_of_nonneg_right (by simpa [hw.1]) lpNorm_nonneg) (by simpa [hweighted.1]) lpNorm_nonneg $ mul_nonneg hM0 lpNorm_nonneg)
  have := lpNorm_nonneg.trans hB
  have := mul_nonneg hM0 this
  have : X ≤ (M + 1) * (B + 1) := by nlinarith [mul_self_nonneg X]
  use hm, this, by simpa [ mul_pow, ← pow_mul] using hm.integrable_norm_pow three_ne_zero
  nlinarith
end
theorem eventually_cutoff_eq_one x :
    ∀ᶠ R : ℝ in atTop, cutoff R x = 1 :=
  (eventually_gt_atTop ‖x‖).mono fun _ hR ↦ cutoff_eq_one ((norm_nonneg x).trans_lt hR) hR.le
end

-- === NavierStokes.R3.WeightedSobolev ===

-- === NavierStokes.R3.ConservativeDifference ===
theorem norm_component_mul_sub_le (a b : Space) i j :
    ‖a i * a j - b i * b j‖ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  grw [show a i * a j - b i * b j = (a - b) i * a j + b i * (a - b) j by
    simp
    ring, norm_add_le, norm_mul, norm_mul]
  repeat grw [norm_apply_le]
  linarith
theorem tensorDiff_weighted_bound r {a b : Space → Space}
    [ENNReal.HolderTriple 2 q r]
    (hu : MemLp a 2) (hv : MemLp b 2)
    (hm : AEStronglyMeasurable φ) (hn : ∀ x, 0 ≤ φ x) i j :
    let g x := φ x * ‖a x - b x‖
    MemLp g q →
    let T x := φ x * (a x i * a x j - b x i * b x j)
    MemLp T r ∧ comparisonLpNorm r T ≤ (L2n a + L2n b) * comparisonLpNorm q g := by
  intro g hb
  have ha := hu.norm.add hv.norm
  have hab := hb.mul' ha (r := r)
  have := hu.1
  have := hv.1
  use hab.mono' (by fun_prop) $ of_forall fun x ↦ ?_,
    (lpNorm_mono_real hab fun x ↦ ?_).trans $ (lpNorm_smul_le ha hb).trans $
      mul_le_mul_of_nonneg_right ((lpNorm_add_le hu.norm one_le_two).trans_eq $ by simp_all) lpNorm_nonneg
  all_goals
    have := hn x
    rw [norm_mul, norm_of_nonneg this, mul_left_comm]
    gcongr
    apply norm_component_mul_sub_le
section
variable {f : PressureField} (hf : ContinuousOn f $ slab 0 T)
include hf
theorem time_meas : AEStronglyMeasurable f $ (volume.restrict $ Icc 0 T).prod volume := by
  rw [restrict_prod_eq_prod_univ]
  exact hf.aestronglyMeasurable $ measurableSet_Icc.prod .univ
theorem time_integrable
    (h : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ f (t, x)) ∧ (∫ x, ‖f (t, x)‖) ≤ M) :
    Integrable f $ (volume.restrict $ Icc 0 T).prod volume := by
  refine (integrable_prod_iff $ time_meas hf).2 ⟨?_, (integrable_const M).mono' (time_meas hf).norm.integral_prod_right' ?_⟩
  all_goals filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  grind
  rw [norm_of_nonneg $ by positivity]
  grind
theorem test_avg (hpsi : Sm ψ) (hs : HasCompactSupport ψ) :
    let F t := ∫ x, f (t, x) * ψ x
    ContinuousOn F (Icc 0 T) ∧ (∫ x, (∫ t in Icc 0 T, f (t, x)) * ψ x) = ∫ t in Icc 0 T, F t := by
  have := hf.mul $ hpsi.continuous.comp_continuousOn continuousOn_snd
  use continuousOn_integral_of_compact_support hs this fun _ _ _ hx ↦ by simp_all [image_eq_zero_of_notMem_tsupport]
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap]
  rw [restrict_prod_eq_prod_univ]
  exact ((this.mono $ prod_mono_right $ subset_univ _).integrableOn_compact $
    isCompact_Icc.prod hs).of_forall_sdiff_eq_zero (measurableSet_Icc.prod .univ)
      fun z hz ↦ by simp_all [image_eq_zero_of_notMem_tsupport]
end
structure Hypotheses T u v p q : Prop where
  equation : ∀ t ∈ Ioo 0 T, ∀ x,
    navierStokesResidual u p t x = navierStokesResidual v q t x
  smooth_u : SmOn u $ slab 0 T
  smooth_v : SmOn v $ slab 0 T
  smooth_p : SmOn p $ slab 0 T
  smooth_q : SmOn q $ slab 0 T
  divs : ∀ t ∈ Ioo 0 T, ∀ x, spatialDivergence u t x = 0 ∧ spatialDivergence v t x = 0
  energy_u : UniformFiniteEnergy T u
  energy_v : UniformFiniteEnergy T v
namespace Hypotheses
variable (H : Hypotheses T u v p q)
include H
theorem pq : SmOn (p - q) $ slab 0 T := H.smooth_p.sub H.smooth_q
theorem uv : SmOn (u - v) $ slab 0 T := H.smooth_u.sub H.smooth_v
theorem energy : UniformFiniteEnergy T $ u - v := by
  choose Eu hEu hu using H.energy_u
  choose Ev hEv hv using H.energy_v
  use Eu + Ev, by positivity
  intro t ht
  choose a b using hu t ht
  choose c d using hv t ht
  exact ⟨a.sub c, (lpNorm_sub_le a one_le_two).trans $ by gcongr⟩
theorem tensor_bound :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ i j,
      Integrable (tensorDiff u v t i j) ∧ (∫ x, ‖tensorDiff u v t i j x‖) ≤ M := by
  choose U hU hu using H.energy_u
  choose V hV hv using H.energy_v
  choose W hW hw using H.energy
  use (U + V) * W, by positivity
  intro t ht i j
  choose hu hbu using hu t ht
  choose hv hbv using hv t ht
  choose hw hbw using hw t ht
  choose hi hb using tensorDiff_weighted_bound 1
    hu hv aestronglyMeasurable_const (fun _ ↦ zero_le_one) i j
    (hw.norm.const_mul 1)
  simp [↓lpNorm_one_eq_integral_norm hi.1] at hi hb
  use memLp_one_iff_integrable.mp hi
  apply hb.trans
  gcongr
  simp
  exact (lpNorm_norm hw.1 _).trans_le hbw

end Hypotheses
open Complex Finset VectorFourier
section
variable {ψ : SF} (hpsi : Sm ψ) (hcpsi : HasCompactSupport ψ)
include hcpsi in
theorem compact_scalarLaplacian :
    HasCompactSupport $ scalarLaplacian ψ :=
  (HasCompactSupport.finset_sum (s := .univ) fun i _ ↦ compact_partial (compact_partial hcpsi i) i).mono fun x ↦ by tauto
include hpsi
theorem scalarLaplacian_contDiff :
    Sm $ scalarLaplacian ψ :=
  .sum fun i _ ↦ sps (sps hpsi i) i
include hcpsi
def realTest :=
  (hcpsi.comp_left ofReal_zero).toSchwartzMap $ ofRealCLM.contDiff.comp hpsi
@[simp] theorem realTest_apply x :
    realTest hpsi hcpsi x = (ψ x : ℂ) := rfl
theorem partialCLM_realTest i :
    partialCLM i (realTest hpsi hcpsi) =
      realTest (sps hpsi i) (compact_partial hcpsi i) := by
  ext x
  exact congrArg (· $ coordinateVector i)
    (ofRealCLM.hasFDerivAt.comp x (diff hpsi x).hasFDerivAt).fderiv
theorem laplacianCLM_realTest :
    laplacianCLM (realTest hpsi hcpsi) =
      realTest (scalarLaplacian_contDiff hpsi) (compact_scalarLaplacian hcpsi) := by
  ext x
  rw [laplacianCLM, laplacianCLM_eq, laplacian_apply, realTest_apply]
  exact ((hpsi.of_le $ nat_le_infty 2).contDiffAt.laplacian_CLM_comp_left (l := ofRealCLM)).trans $ congrArg _ (sum_partials_eq_laplacian (hpsi.contDiffAt.of_le $ nat_le_infty 2)).symm
theorem partial_scalarLaplacian k x :
    dCoord k (scalarLaplacian ψ) x = scalarLaplacian (dCoord k ψ) x :=
  ofReal_injective $ by
    have := partial_laplacian_comm k $ realTest hpsi hcpsi
    simp [laplacianCLM_realTest, partialCLM_realTest] at this
    exact congrArg (· x) this
end

-- === NavierStokes.R3.RieszTestOperators ===
section
variable (i j) {f : Space → ℂ}
def rieszSymbol (ξ : Space) :=
  -(normalize ξ i * normalize ξ j)
def rieszTest ψ :=
  fourierInv fun ξ ↦
    rieszSymbol i j ξ * FCL ψ ξ
def pressurePair (g : SF) ψ :=
  ∫ x, g x • rieszTest i j ψ x
theorem norm_normalize_le (x : Space) : ‖normalize x‖ ≤ 1 := by
  simp [NormedSpace.normalize, norm_smul, inv_mul_le_one_of_le₀]

theorem norm_rieszMultiplier_le ξ :
    ‖rieszSymbol i j ξ * f ξ‖ ≤ ‖f ξ‖ := by
  have h k := (norm_apply_le _ k).trans $ norm_normalize_le ξ
  simp [rieszSymbol] at h ⊢
  grw [h i, h j]
  simp
theorem memLp_rieszMultiplier (hf : MemLp f p) :
    MemLp (fun ξ ↦ (rieszSymbol i j ξ : ℂ) * f ξ) p :=
  hf.mono (by
    have := hf.1
    unfold rieszSymbol NormedSpace.normalize
    fun_prop)
    $ of_forall $ norm_rieszMultiplier_le i j
theorem integrable_rieszMultiplier ψ :
    Integrable fun ξ ↦ rieszSymbol i j ξ * FCL ψ ξ :=
  memLp_one_iff_integrable.mp $ memLp_rieszMultiplier i j $ (FCL ψ).memLp 1
theorem integrable_pow_mul_norm_rieszMultiplier ψ n :
    Integrable fun ξ ↦ ‖ξ‖ ^ n *
      ‖rieszSymbol i j ξ * FCL ψ ξ‖ := by
  have := (integrable_rieszMultiplier i j ψ).1
  refine ((FCL ψ).integrable_pow_mul volume n).mono'
    (by fun_prop) $ of_forall fun ξ ↦ ?_
  rw [norm_of_nonneg $ by positivity]
  gcongr
  apply norm_rieszMultiplier_le
theorem contDiff_rieszTest ψ :
    Sm $ rieszTest i j ψ := by
  rw [rieszTest, funext $ fourierInv_eq_fourier_neg _]
  exact (contDiff_fourier fun _ _ ↦ integrable_pow_mul_norm_rieszMultiplier ..).comp contDiff_neg
theorem memLp_invFourier_top (hf : Integrable f) : MemLp (𝓕⁻ f) ⊤ :=
  Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hf) ▸ BoundedContinuousFunction.memLp_top _

theorem integral_fourierInv_mul (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕⁻ f x * g x) =
      ∫ ξ, f ξ * 𝓕⁻ g ξ := by
  simpa [show (-innerₗ Space).flip = -innerₗ Space by
    ext
    simp [real_inner_comm]] using! integral_fourierIntegral_smul_eq_flip
    (L := -innerₗ Space)
    continuous_fourierChar (innerSL ℝ).continuous₂.neg hf hg
theorem fourierInvLp_pair (h : MemLp f 2) (ψ : ComplexTest) :
    (∫ x, (𝓕⁻ h.toLp : Lp ℂ 2 volume) x * ψ x) =
      ∫ x, f x * (𝓕⁻ ψ) x := by
  have hF := congrArg (· ψ) $ Lp.fourierInv_toTemperedDistribution_eq h.toLp
  simp [mul_comm] at hF
  exact hF.symm.trans $ integral_congr_ae $ h.coeFn_toLp.mul .rfl

theorem lpNorm_partialCLM_le :
    L2n (partialCLM k ψ) ≤ L2n (rDeriv ψ) :=
  lpNorm_mono_of_norm_le ((fderivCLM ℂ Space ℂ ψ).memLp 2 volume) fun x ↦ by
    simpa [partialCLM, lineDerivOp_apply_eq_fderiv, coordinateVector] using (rDeriv ψ x).le_opNorm $ coordinateVector k
open ENNReal in
theorem rieszTest_six ψ :
    let f := rieszTest i j ψ
    MemLp f 6 ∧ comparisonLpNorm 6 f ≤ 3 * sobolevConstant * L2n (rDeriv ⇑ψ) := by
  have hl ψ : MemLp (rieszTest i j ψ) 2 ∧ L2n (rieszTest i j ψ) ≤ L2n ψ := by
    have hM := memLp_rieszMultiplier i j $ (FCL ψ).memLp 2
    have h : _ =ᵐ[volume] _ := ae_eq_of_integral_contDiff_smul_eq (contDiff_rieszTest i j ψ).continuous.locallyIntegrable
        ((Lp.memLp $ 𝓕⁻ hM.toLp).locallyIntegrable one_le_two) fun g hg hs ↦ by
      have := integral_fourierInv_mul (integrable_rieszMultiplier i j ψ) (realTest hg hs).integrable
      rw [← fourierInv_coe] at this
      simpa [rieszTest, mul_comm] using this.trans (fourierInvLp_pair hM _).symm
    have := (Lp.memLp _).ae_eq h.symm
    use this
    erw [L2n, comparisonLpNorm, ← toReal_eLpNorm this.1, eLpNorm_congr_ae h, ← Lp.norm_def, ← lpNorm_fourier_eq (f := ψ), LinearIsometryEquiv.norm_map, Lp.norm_toLp, toReal_eLpNorm hM.1]
    exact lpNorm_mono_of_norm_le ((FCL ψ).memLp 2) $ norm_rieszMultiplier_le i j
  intro f
  have hpart k := (show dCoord k f = rieszTest i j (partialCLM k ψ) from funext fun x ↦ by
      have hf := integrable_rieszMultiplier i j ψ
      have := integrable_pow_mul_norm_rieszMultiplier i j ψ 1
      simp only [pow_one] at this
      change fderiv ℝ (fourierIntegral _ _ (-innerSL ℝ).toLinearMap₁₂ _) x _ = fourierIntegral _ _ _ _ x
      rw [fderiv_fourierIntegral _ hf this, fourierIntegral_continuousLinearMap_apply']
      congr 1
      ext ξ
      rw [fourier_partialCLM_apply]
      simp
      erw [innerSL_apply_apply]
      simp [coordinateVector, inner_single_right]
      ring
      exact (this.const_mul _).mono' hf.aestronglyMeasurable.fourierSMulRight
          $ of_forall fun ξ ↦ (norm_fourierSMulRight_le ..).trans_eq $ mul_assoc ..) ▸ hl (partialCLM k ψ)
  have hf := contDiff_rieszTest i j ψ
  choose hD2 hp using memLp_le_sum_norm
    (hf.continuous_fderiv nofun).aestronglyMeasurable (fun k ↦ (hpart k).1)
    (fun x ↦ norm_clm_le_sum _)
    fun k ↦ (hpart k).2.trans lpNorm_partialCLM_le
  norm_num at hp
  have hu (n : ℕ) := (cutoff_smooth n).smul hf
  have h : eLpNorm f 6 ≤ _ :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ (hu n).continuous.aestronglyMeasurable) f $
      of_forall fun x ↦ tendsto_nhds_of_eventually_eq $ by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually $ eventually_cutoff_eq_one x] with n hn
        simp [hn, f]).trans $ (liminf_le_liminf (by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n hnR
      rw [← ofReal_lpNorm $ (hu n).continuous.memLp_of_hasCompactSupport (cutoff_hasCompactSupport hnR).smul_right]
      exact ofReal_le_ofReal $ (lpNorm_six_le (hu n) (cutoff_hasCompactSupport hnR).smul_right).trans
        $ mul_le_mul_of_nonneg_left (by
          refine lpNorm_le_mul_add_mul hD2 (hl ψ).1 zero_le_one (by positivity : 0 ≤ cutoffPowerConstant 0 1 / n) fun x ↦ ?_
          grw [fderiv_smul (diff (cutoff_smooth _) x) $ diff hf x, norm_add_le, norm_smul, norm_of_nonneg $ cutoff_nonneg _ _, cutoff_le_one, norm_smulRight_apply]
          gcongr
          simpa using cutoffPower_derivative_le hnR 0 1 x) sobolevConstant.coe_nonneg)).trans_eq (tendsto_ofReal $ tendsto_const_nhds.mul $ tendsto_const_nhds.add $ (tendsto_const_div_atTop_nhds_zero_nat _).mul_const _).liminf_eq
  use ⟨hf.continuous.aestronglyMeasurable, h.trans_lt ofReal_lt_top⟩, (toReal_eLpNorm hf.continuous.aestronglyMeasurable ▸ toReal_le_of_le_ofReal (mul_nonneg sobolevConstant.coe_nonneg $ by simp) h).trans $ by nlinarith [sobolevConstant.coe_nonneg]
theorem pressurePair_laplacianCLM g ψ :
    pressurePair i j g (laplacianCLM ψ) = -(∫ x, g x * (partialCLM j $ partialCLM i ψ) x) := by
  have : (fun ξ ↦ rieszSymbol i j ξ * FCL (laplacianCLM ψ) ξ) =
        FCL (-partialCLM j (partialCLM i ψ)) := funext fun ξ ↦ by
    have hc k : ‖ξ‖ * normalize ξ k = ξ k :=
      congrArg (· k) $ norm_smul_normalize ξ
    simp [fourier_laplacianCLM_apply, fourier_partialCLM_apply, rieszSymbol, ← hc i, ← hc j, -fourierCLE_apply]
    grind [I_sq]
  simp only [pressurePair, rieszTest, this, ← fourierInv_coe]
  simp [integral_neg]

-- === NavierStokes.R3.FourierCommutator ===
theorem riesz_sub_le_weighted :
    |rieszSymbol i j x - rieszSymbol i j (x - z)| ≤ 4 * (1 + ‖z‖) / (1 + ‖x - z‖) := by
  unfold rieszSymbol
  rw [le_div_iff₀ $ by positivity, neg_sub_neg, abs_sub_comm]
  let u := normalize x
  let v := normalize $ x - z
  have := norm_add_le ((‖x - z‖ - ‖x‖) • u) z
  rw [← show ‖x - z‖ • (u-v) = (‖x - z‖ - ‖x‖) • u + z by
    simp [u, v, smul_sub, sub_smul]
    abel, norm_smul, norm_smul, norm_norm, norm_eq_abs] at this
  have := norm_normalize_le x
  have := norm_normalize_le $ x - z
  have := abs_norm_sub_norm_le (x - z) x
  simp at this
  have : |u i * u j - v i * v j| ≤ 2 * ‖u-v‖ :=
    (norm_component_mul_sub_le ..).trans $ by
      bound
  nlinarith [norm_nonneg $ x - z, norm_sub_le u v, norm_nonneg u, norm_nonneg z]
abbrev baseSqTest :=
  realTest ((cutoff_smooth 1).pow 2) $ cutoff_pow_compact one_pos
abbrev M := mul ℂ ℂ
theorem fourier_weight_integrable ψ :
    Integrable fun z ↦ ‖FCL ψ z‖ * (1 + ‖z‖) :=
  ((FCL ψ).integrable.norm.add $ (FCL ψ).integrable_pow_mul volume 1).congr $
    of_forall fun z ↦ by
      simp
      ring

abbrev invWeight (y : Space) := ((1 + ‖y‖) ^ 2)⁻¹
-- === NavierStokes.R3.PressureRecovery ===

/-- Fourier densities that can be integrated against every Schwartz test. -/
def Density : Submodule ℂ (Space → ℂ) where
  carrier := {f | ∀ ψ : ComplexTest, Integrable fun x ↦ f x * ψ x}
  zero_mem' := by simp
  add_mem' hf hg ψ := by simpa [add_mul] using (hf ψ).fun_add $ hg ψ
  smul_mem' c f hf ψ := by simpa [mul_assoc] using (hf ψ).const_mul c

def densityTest : Density →ₗ[ℂ] ComplexTest →ₗ[ℂ] ℂ :=
  .mk₂ ℂ (fun D ψ ↦ ∫ x, D.1 x * ψ x)
    (fun D E ψ ↦ by simpa [add_mul] using integral_add (D.2 ψ) $ E.2 ψ)
    (by simp [mul_assoc, integral_const_mul])
    (fun D ψ φ ↦ by simp [mul_add, integral_add (D.2 ψ) $ D.2 φ])
    $ by simp [mul_left_comm, integral_const_mul]

def ofMemLp [Fact $ 1 ≤ p] (hf : MemLp f p) : Density :=
  ⟨f, fun ψ ↦ hf.integrable_mul $ ψ.memLp p.conjExponent⟩

section
variable (D : Density) {m T : _ → _} (h : ∀ ψ x, FCL (T ψ) x = m x * FCL ψ x) (hf : MemLp f 2)
/-- A Schwartz operator given by a Fourier symbol preserves integrable test pairings. -/
def mulSymbol : Density :=
  ⟨fun x ↦ D.1 x * m x, fun ψ ↦ by
    simpa only [h, FCL.apply_symm_apply, mul_assoc] using D.2 $ FCL $ T $ FCL.symm ψ⟩

theorem densityTest_mulSymbol ψ :
    densityTest (mulSymbol D h) (FCL ψ) = densityTest D (FCL $ T ψ) := by
  simp only [densityTest, LinearMap.mk₂_apply, mulSymbol, h, mul_assoc]

def inverseL2 :=
  ofMemLp $ Lp.memLp $ 𝓕⁻ hf.toLp

theorem inverseL2_test ψ :
    densityTest (inverseL2 hf) (FCL ψ) = ∫ x, f x * ψ x :=
  (fourierInvLp_pair hf $ FCL ψ).trans $ by simp

end
theorem inverseL1_test (hf : Integrable f) ψ :
    densityTest (ofMemLp $ memLp_invFourier_top hf) (FCL ψ) = ∫ x, f x * ψ x :=
  (integral_fourierInv_mul hf (𝓕 ψ).integrable).trans $ by simp [← fourierInv_coe]

variable {g : SF} (hg : Integrable g)
def inverseRiesz :=
  ofMemLp $ memLp_rieszMultiplier i j $
    memLp_invFourier_top $ ofRealCLM.integrable_comp hg

theorem inverseRiesz_test ψ :
    densityTest (inverseRiesz i j hg) (FCL ψ) = pressurePair i j g ψ := by
  simpa [pressurePair, rieszTest, densityTest, inverseRiesz, ofMemLp, mul_assoc, mul_left_comm] using
    integral_fourierInv_mul (ofRealCLM.integrable_comp hg) $ integrable_rieszMultiplier i j ψ

variable (H : Hypotheses T u v p q) (ht : t ∈ Ioo 0 T) {ψ : SF} (hpsi : Sm ψ) (hcpsi : HasCompactSupport ψ)
include H ht
theorem div_w x : spatialDivergence (u - v) t x = 0 := by
  have h := Ioo_subset_Icc_self ht
  rw [ResidualRegularity.spatialDivergence_sub (diff (contDiff_spatialSlice H.smooth_u h) x)
    (diff (contDiff_spatialSlice H.smooth_v h) x)]
  simp [(H.divs t ht x).1, (H.divs t ht x).2]
include hpsi hcpsi
theorem weak_pressure_gradient_on_slab k :
    let W := u - v
    let Pq y := (p - q) (t, y)
    HasDerivAt (fun s ↦ ∫ x, W (s, x) k * ψ x) ((∫ x, W (t, x) k * scalarLaplacian ψ x) +
      ∑ i, (∫ x, tensorDiff u v t k i x * dCoord i ψ x) -
      ∫ x, dCoord k Pq x * ψ x) t := by
  intro W Pq
  refine (hasDerivAt_integral_of_contDiffOn_of_hasDerivAt hcpsi (((proj k).contDiff.comp_contDiffOn H.uv).mul
      (hpsi.comp contDiff_snd).contDiffOn) ht (fun x ↦
    ((proj k).hasFDerivAt.comp_hasDerivAt t
      (time_differentiable_at_interior H.uv ht x).hasDerivAt).mul_const $ ψ x) : HasDerivAt _ (∫ x, temporalDerivative W t x k * ψ x) t).congr_deriv ?_
  have hus := contDiff_spatialSlice H.smooth_u $ Ioo_subset_Icc_self ht
  have hvs := contDiff_spatialSlice H.smooth_v $ Ioo_subset_Icc_self ht
  have hws : Sm fun x ↦ W (t, x) := hus.sub hvs
  have hprod {w : VelocityField} hw i :
      Sm fun y ↦ w (t, y) k * w (t, y) i :=
    (component_contDiff hw k).mul $ component_contDiff hw i
  have hten i := (hprod hus i).sub $ hprod hvs i
  have hcons x : temporalDerivative W t x k = spatialLaplacian W t x k -
      (∑ i, dCoord i (tensorDiff u v t k i) x) -
      dCoord k Pq x := by
    have hd := H.divs t ht x
    have := divergence_mul (component_contDiff hus k) hus hd.1
    have := divergence_mul (component_contDiff hvs k) hvs hd.2
    have := congrArg (· k) $ difference_equation H.smooth_u H.smooth_v H.smooth_p H.smooth_q ht $ H.equation t ht x
    unfold tensorDiff
    simp_all [Pq, spatialDivergence, spatialDerivative, dCoord, fderiv_component, advection, fderiv_fun_sub (diff (hprod hus _) x) $ diff (hprod hvs _) x, pressureGradient, coordinateVector, Pi.single_apply]
    linarith
  have hInt {f} (hf : Sm f) := integrable_mul_test hpsi hf hcpsi
  have hiL := hInt $ component_contDiff (spatialLaplacian_contDiff hws) k
  have := hInt $ .sum (s := .univ) fun i _ ↦ sps (hten i) i
  have hcomp x :
      spatialLaplacian W t x k = ∑ i, dCoord i (dCoord i fun y ↦ W (t, y) k) x := by
    unfold dCoord
    simp [spatialLaplacian, spatialDerivative, fderiv_component hws,
      fderiv_component $ (hws.fderiv_right infty_add_one_le).clm_apply contDiff_const]
  simp_rw [hcons, sub_mul]
  erw [integral_sub (hiL.sub this) $ hInt $ sps (contDiff_spatialSlice H.pq $ Ioo_subset_Icc_self ht) k, integral_sub hiL this, integral_div_test hpsi hten $ .inl hcpsi]
  simp_rw [hcomp, integral_div_test hpsi (sps $ component_contDiff hws k) $ .inl hcpsi, ← integral_test_laplacian hpsi (component_contDiff hws k) hcpsi]
  unfold tensorDiff
  abel
theorem weak_pressure_poisson :
    (∫ x, (p - q) (t, x) * scalarLaplacian ψ x) =
      -(∑ k, ∑ i,
        ∫ x, tensorDiff u v t k i x * dCoord i (dCoord k ψ) x) := by
  have hdiv_test {s φ} (hs : s ∈ Ioo 0 T) (hphi : Sm φ) (hcphi : HasCompactSupport φ) :
      (∑ i, ∫ x, (u - v) (s, x) i * dCoord i φ x) = 0 := by
    have hws := contDiff_spatialSlice H.uv $ Ioo_subset_Icc_self hs
    have := integral_div_test hphi (component_contDiff hws) $ .inl hcphi
    have := div_w H hs
    simp_all only [spatialDivergence, spatialDerivative, dCoord, fderiv_component hws, zero_mul, integral_zero, zero_eq_neg]
  have := ((HasDerivAt.fun_sum fun k _ ↦ weak_pressure_gradient_on_slab H ht (sps hpsi k) (compact_partial hcpsi k) k).congr_of_eventuallyEq $ eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hdiv_test hs hpsi hcpsi).symm).unique $ hasDerivAt_const t 0
  simp only [sum_sub_distrib, sum_add_distrib, ← partial_scalarLaplacian hpsi hcpsi] at this
  linarith [integral_test_laplacian hpsi (contDiff_spatialSlice H.pq $ Ioo_subset_Icc_self ht) hcpsi, hdiv_test ht (scalarLaplacian_contDiff hpsi) $ compact_scalarLaplacian hcpsi]
/-- Integrate the weak momentum identity on `[0, S]`. The change in endpoint velocities
provides the time derivative term in the Fourier density. Differentiating the resulting
pressure identity in `S` recovers the pressure pairing at each interior time. -/
theorem gradient_recovery k :
    let P ψ s := ∫ x, dCoord k (fun y ↦ (p - q) (s, y)) x * ψ x
    let Q Ψ s := ∑ i, ∑ j, pressurePair i j (tensorDiff u v s i j) Ψ
    P ψ t = -(Q (partialCLM k $ realTest hpsi hcpsi) t).re := by
  intro P Q
  choose M hM0 hM using H.tensor_bound
  have tc i j : ContinuousOn (fun z ↦ tensorDiff u v z.1 i j z.2) (slab 0 T) := by
    have := H.2.continuousOn
    have := H.3.continuousOn
    unfold tensorDiff VelocityField at *
    fun_prop
  have hpair_cont i j Ψ : ContinuousOn (fun s ↦ pressurePair i j (tensorDiff u v s i j) Ψ) $ Icc 0 T := by
    unfold pressurePair
    let f t x := tensorDiff u v t i j x • rieszTest i j Ψ x
    let c0 : C₀(Space, ℂ) := ⟨⟨_, (contDiff_rieszTest i j Ψ).continuous⟩, show Tendsto (rieszTest i j Ψ) _ _ by
      rw [rieszTest, fourierInv_eq_fourier_comp_neg]
      exact tendsto_integral_exp_inner_smul_cocompact _⟩
    have hi t ht : Integrable $ f t :=
      (hM t ht i j).1.smul_of_top_left c0.toBCF.memLp_top
    have hc R : ContinuousOn (fun t ↦ ∫ x in closedBall 0 R, f t x) (Icc 0 T) :=
      continuousOn_iff_continuous_domRestrict.2 $
        continuous_parametric_integral_of_continuous
          (f := fun (t : Icc 0 T) x ↦ f t x)
          (((tc i j).smul (c0.continuous.comp continuous_snd).continuousOn).comp_continuous
            (continuous_subtype_val.prodMap continuous_id) fun z ↦ mk_mem_prod z.1.2 trivial)
          (isCompact_closedBall ..)
    refine (tendstoUniformlyOn_iff.2 fun ε he ↦ ?_).continuousOn (.of_forall (f := atTop) hc)
    choose d hd hdM using exists_pos_mul_lt he M
    choose A hA using ZeroAtInftyContinuousMapClass.norm_le c0 d hd
    filter_upwards [eventually_ge_atTop A] with R hR t ht
    rw [dist_eq_norm, ← setIntegral_compl measurableSet_closedBall (hi t ht)]
    have h := hM t ht i j
    have hdI := h.1.norm.mul_const d
    refine (norm_integral_le_of_norm_le hdI.integrableOn
      (ae_restrict_of_forall_mem measurableSet_closedBall.compl fun x hx ↦ ?_)).trans_lt $
      (setIntegral_le_integral hdI (.of_forall fun _ ↦ by positivity)).trans_lt ?_
    · simp only [f, norm_smul]
      exact mul_le_mul_of_nonneg_left (hA x $ hR.trans_lt $ by simpa using hx).le (norm_nonneg _)
    rw [integral_mul_const]
    nlinarith
  let Ψ := realTest hpsi hcpsi
  have hQ : ContinuousOn (Q $ partialCLM k Ψ) $ Icc 0 T := by fun_prop
  have hPc ψ hpsi hcpsi : ContinuousOn (P ψ) _ :=
    (test_avg H.pq.continuousOn (sps hpsi k)
      $ compact_partial hcpsi k).1.neg.congr fun _ ht ↦ integral_partial_mul hpsi (contDiff_spatialSlice H.pq ht) hcpsi k
  have hP := continuous_ofReal.comp_continuousOn $ hPc ψ hpsi hcpsi
  have hPQ := hP.add hQ
  have hnh := Icc_mem_nhds ht.1 ht.2
  have := (intervalIntegral.integral_hasDerivAt_right
    ((hPQ.mono $ Icc_subset_Icc_right ht.2.le).intervalIntegrable_of_Icc ht.1.le)
    ⟨_, hnh, hPQ.aestronglyMeasurable measurableSet_Icc⟩ $ hPQ.continuousAt hnh).congr_of_eventuallyEq ?_ |>.unique $ hasDerivAt_const t 0
  simpa using
    congrArg re $ eq_neg_of_add_eq_zero_left this
  filter_upwards [hnh] with S hS
  rw [intervalIntegral.integral_of_le hS.1, ← integral_Icc_eq_integral_Ioc]
  have hcc : Icc 0 S ⊆ _ := Icc_subset_Icc_right hS.2
  choose E0 _ hE using H.energy
  have he s hs : MemLp (fun x ↦ (u - v) (s, x) k) 2 :=
    (hE s $ hcc hs).1.continuousLinearMap_comp (proj k : LinR Space ℝ)
  have hk : ContinuousOn ((u - v) · k) _ := (proj k).continuous.comp_continuousOn (H.uv.mono $ prod_mono_left hcc).continuousOn
  have : MemLp (fun x ↦ ∫ t in Icc 0 S, (u - v) (t, x) k) 2 := by
    let f z := (u - v) z k
    let μ := volume.restrict $ Icc 0 S
    have hm : AEStronglyMeasurable f _ := time_meas hk
    have : Integrable (‖f ·‖ ^ 2) _ :=
      time_integrable (hk.norm.pow 2) fun t ht ↦ ⟨(he t ht).norm.integrable_sq, by
        choose h1 h2 using hE t $ hcc ht
        simpa only [f, norm_pow, norm_norm, ← lpNorm_two_sq_eq_l2Sq $ he t ht] using pow_le_pow_left₀ lpNorm_nonneg ((lpNorm_mono_of_norm_le h1 fun x ↦ norm_apply_le _ k).trans h2) 2⟩
    have havg := hm.prod_swap.integral_prod_right'
    refine (memLp_two_iff_integrable_sq_norm havg).2 $
      (this.integral_prod_right.const_mul (∫ _t, 1 ^ 2 ∂μ)).mono' (havg.norm.pow 2) ?_
    filter_upwards [this.prod_left_ae, hm.prodMk_right] with x hx hx'
    have :=
      (norm_integral_le_integral_norm _).trans $ by
        simpa only [norm_one, one_mul, rpow_two, ← sqrt_eq_rpow] using integral_mul_norm_le_Lp_mul_Lq HolderConjugate.two_two
          (g := fun t ↦ f (t, x)) (memLp_const (μ := μ) 1) $ by simpa using (memLp_two_iff_integrable_sq_norm hx').mpr hx
    simpa only [ mul_pow, sq_sqrt $ integral_nonneg fun _ ↦ sq_nonneg _,
      norm_pow, norm_norm, Prod.swap_prod_mk] using pow_le_pow_left₀ (norm_nonneg _) this 2
  have hGprod i j := time_integrable ((tc i j).mono $ prod_mono_left hcc) fun s hs ↦ hM s (hcc hs) i j
  let Ta i j x := ∫ s in Icc 0 S, tensorDiff u v s i j x
  have hG i j : Integrable $ Ta i j := (hGprod i j).integral_prod_right
  have hint Ψ : (∫ s in Icc 0 S, Q Ψ s) = ∑ i, ∑ j, pressurePair i j (Ta i j) Ψ := by
    have h i j := ((hpair_cont i j Ψ).mono hcc).integrableOn_Icc (μ := volume)
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h i j]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ h i j]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [pressurePair, Ta, ← integral_smul_const]
    exact integral_integral_swap $ (hGprod i j).smul_bdd _
      ((contDiff_rieszTest i j Ψ).continuous.comp continuous_snd).aestronglyMeasurable
      $ of_forall fun z ↦ norm_fourierIntegral_le_integral_norm ..
  let D := mulSymbol (inverseL2 this.ofReal) fourier_laplacianCLM_apply + inverseL2 (he 0 $ left_mem_Icc.2 hS.1).ofReal - inverseL2 (he S $ right_mem_Icc.2 hS.1).ofReal +
    (∑ i, mulSymbol (ofMemLp $ memLp_invFourier_top (hG k i).ofReal)
      (fourier_partialCLM_apply i)) +
    ∑ i, ∑ j, mulSymbol (inverseRiesz i j $ hG i j) (fourier_partialCLM_apply k)
  have havg ψ (hpsi : Sm ψ) hcpsi :
      densityTest D (FCL $ realTest hpsi hcpsi) =
        (∫ t in Icc 0 S, P ψ t) + ∫ s in Icc 0 S, Q (partialCLM k $ realTest hpsi hcpsi) s := by
    rw [hint]
    choose hL hL2 using test_avg hk (scalarLaplacian_contDiff hpsi) $ compact_scalarLaplacian hcpsi
    have hF i := test_avg ((tc k i).mono $ prod_mono_left hcc) (sps hpsi i) $ compact_partial hcpsi i
    have := continuousOn_finsetSum univ fun i _ ↦ (hF i).1
    have hP := (hPc ψ hpsi hcpsi).mono hcc
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS.1 (test_avg hk hpsi hcpsi).1 (fun s hs ↦ weak_pressure_gradient_on_slab H (Ioo_subset_Ioo_right hS.2 hs) hpsi hcpsi k)
      $ ((hL.add this).sub hP).intervalIntegrable_of_Icc hS.1
    rw [intervalIntegral.integral_of_le hS.1, ← integral_Icc_eq_integral_Ioc, integral_sub (hL.integrableOn_Icc.fun_add this.integrableOn_Icc) hP.integrableOn_Icc,
      integral_add hL.integrableOn_Icc this.integrableOn_Icc] at h
    simp [D, densityTest_mulSymbol, inverseL2_test, inverseRiesz_test, inverseL1_test (hG k _).ofReal, -Pi.sub_apply, -fourierCLE_apply, laplacianCLM_realTest, partialCLM_realTest]
    norm_cast
    erw [hL2, (sum_congr rfl fun i _ ↦ (hF i).2).trans (integral_finsetSum _ fun i _ ↦ (hF i).1.integrableOn_Icc).symm]
    linarith
  have : densityTest D (FCL Ψ) = 0 := by
    let f ξ := D.1 ξ * FCL (laplacianCLM Ψ) ξ
    have : 𝓕⁻ f = 0 := by
      ext z
      let φ := ψ ∘ (· + z)
      have hphi : Sm φ := hpsi.comp $ by fun_prop
      have : HasCompactSupport φ := hcpsi.comp_homeomorph $ .addRight z
      have hphiq ξ : FCL (realTest hphi this) ξ = fourierChar (inner ℝ ξ z) • FCL Ψ ξ := by
        change fourierIntegral _ _ _ (⇑Ψ ∘ (· + z)) ξ = _
        rw [fourierIntegral_comp_add_right, real_inner_comm]
        rfl
      have h : densityTest D (FCL $ laplacianCLM $ realTest hphi this) = 0 := by
        rw [laplacianCLM_realTest, havg _ (scalarLaplacian_contDiff hphi) $ compact_scalarLaplacian this, ← laplacianCLM_realTest hphi this, ← integral_complex_ofReal, add_eq_zero_iff_eq_neg, ← integral_neg]
        simp [integral_Icc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        simp [Q, partial_laplacian_comm, pressurePair_laplacianCLM, partialCLM_realTest]
        norm_cast
        exact (integral_partial_mul (scalarLaplacian_contDiff hphi) (contDiff_spatialSlice H.pq $ hcc $ Ioo_subset_Icc_self hs)
          (compact_scalarLaplacian this) k).trans $ by
          simp only [partial_scalarLaplacian hphi this, weak_pressure_poisson H (Ioo_subset_Ioo_right hS.2 hs) (sps hphi k) $ compact_partial this k, neg_neg]
      rw [Pi.zero_apply, fourierInv_eq, ← h]
      refine integral_congr_ae $ of_forall fun ξ ↦ ?_
      simp only [f, fourier_laplacianCLM_apply, hphiq, Circle.smul_def]
      ring
    have hfi : Integrable f := D.2 _
    apply integral_eq_zero_of_ae
    filter_upwards [ae_eq_zero_of_integral_contDiff_smul_eq_zero hfi.locallyIntegrable fun g hg hs ↦ by
      have he := integral_fourierInv_mul hfi (𝓕 $ realTest hg hs).integrable
      rw [this, ← fourierInv_coe, fourierInv_fourier_eq] at he
      simpa [mul_comm] using he.symm, volume.ae_ne 0] with ξ hxiq hn
    simp only [f, fourier_laplacianCLM_apply] at hxiq
    simp_all
  erw [integral_add (hP.mono hcc).integrableOn_Icc (hQ.mono hcc).integrableOn_Icc]
  simpa [ integral_complex_ofReal] using this.symm.trans $ havg ψ hpsi hcpsi
end

-- === NavierStokes.R3.PressureFlux ===

theorem exists_uniform_actual_pressure_flux_bound (H : Hypotheses T u v p q) :
    ∃ CP, 0 ≤ CP ∧ ∀ R ≥ 1, ∀ t ∈ Ioo 0 T, let w x := (u - v) (t, x)
      let W := cutoffVelocity R w
      let A := L2n $ rDeriv W
      let B := comparisonLpNorm 6 W
      ∫ x, (p - q) (t, x) * rDeriv (weight R) x (w x) ≤ CP * (B + 1) * ((A + 1) / R) := by
  choose E0 hM0 hM using H.energy
  choose U0 hU0 hU using H.energy_u
  choose V0 hV0 hV using H.energy_v
  choose G0 hG0 hG using H.tensor_bound
  let F w := ‖FCL baseSqTest w‖ * (1 + ‖w‖)
  let CF := 16 * integral volume F * L2n invWeight
  have : 0 ≤ CF := mul_nonneg (by positivity) lpNorm_nonneg
  let C1 := 3 * sobolevConstant * (U0 + V0) * (E0 + 1)
  let C2 := CF * G0
  let K0 := max (cutoffPowerConstant 1 1) $ cutoffPowerConstant 1 2
  use 36 * ((C1 + C2) * (E0 + 1) * K0), by positivity
  intro R hR t ht
  have hR0 := zero_lt_one.trans_le hR
  have ht' := Ioo_subset_Icc_self ht
  let KR := 4 * K0 / R
  let D := rDeriv $ multiplier R
  have hmd x :
      4 * ‖D x‖ ≤ KR ∧
      4 * ‖rDeriv D x‖ ≤ KR := by
    have h n (hn : cutoffPowerConstant 1 n ≤ K0) :
        4 * ‖jDeriv n (multiplier R) x‖ ≤ 4 * K0 / R ^ n := by
      rw [mul_div_assoc]
      gcongr
      exact (cutoffPower_derivative_le hR0 1 n x).trans $ by bound
    use by simpa using h 1 $ le_max_left ..
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (h 2 $ le_max_right ..).trans $ by bound
  intro w W A B
  have hw : Sm w := contDiff_spatialSlice H.uv ht'
  choose hw2 hM' using hM t ht'
  have hcv x : ‖W x‖ ≤ ‖w x‖ := by
    have := cutoff_nonneg R x
    simp [W, cutoffVelocity, norm_smul]
    grw [cutoff_le_one]
    simp
  let Dn := KR * (A + E0)
  have hA : 0 ≤ A := lpNorm_nonneg
  have hB : 0 ≤ B := lpNorm_nonneg
  have hc2 := (cutoff_smooth R).pow 2
  have hm := hc2.fderiv_right infty_add_one_le
  let c x := 4 * D x (W x)
  have hv := cutoffVelocity_smooth R hw
  have hpsi : Sm c := contDiff_const.mul $ hm.clm_apply hv
  have : HasCompactSupport c := (cutoffVelocity_compact hR0 w).mono fun _ hx hz ↦ hx $ by simp [c, W, hz]
  let ψ := realTest hpsi this
  let η := realTest hc2 $ cutoff_pow_compact hR0
  let φ := realTest (hc2.mul hpsi) this.mul_left
  have hconv : FCL φ = SchwartzMap.convolution M (FCL η) (FCL ψ) := by
    apply FCL.symm.injective
    ext x
    rw [FCL.symm_apply_apply, fourierCLE_symm_apply, fourierInv_apply_eq, fourier_convolution]
    change _ = (𝓕⁻ (𝓕 η)) x * (𝓕⁻ (𝓕 ψ)) x
    simp [φ, ψ, η]
  have hKR : 0 ≤ KR := by positivity
  have h1 : L2n (rDeriv ⇑ψ) ≤ Dn := by
    refine (lpNorm_le_mul_add_mul ((hv.continuous_fderiv nofun).memLp_of_hasCompactSupport
        $ (cutoffVelocity_compact hR0 w).fderiv ℝ) hw2 hKR hKR fun x ↦ ?_).trans ?_
    have := diff hm x
    erw [(congrArg norm (ofRealCLM.hasFDerivAt.comp x (diff hpsi x).hasFDerivAt).fderiv).trans
      ofRealLI.norm_toContinuousLinearMap_comp]
    unfold c
    rw [fderiv_const_mul (this.clm_apply $ diff hv x) _, norm_smul,
      norm_of_nonneg zero_le_four, fderiv_clm_apply this $ diff hv x]
    grw [norm_add_le, opNorm_comp_le, (rDeriv D x).flip.le_opNorm, ContinuousLinearMap.opNorm_flip]
    linarith [mul_le_mul_of_nonneg_right (hmd x).1 (norm_nonneg (rDeriv W x)),
      mul_le_mul (hmd x).2 (hcv x) (norm_nonneg _) hKR]
    linear_combination KR * hM'
  choose hw3 hB3' _ using cutoff_velocity_bound hR0 hw hw2 hM' le_rfl
  choose hu2 hub using hU t ht'
  choose hv2 hvb using hV t ht'
  have hbd i j : ‖pressurePair i j (tensorDiff u v t i j) φ‖ ≤ (C1 + C2) * (B + 1) * Dn := by
    let g := tensorDiff u v t i j
    choose hg hGle using hG t ht' i j
    choose hten htenB using tensorDiff_weighted_bound (6 / 5) hu2 hv2
      hc2.continuous.aestronglyMeasurable (sq_nonneg $ cutoff R ·) i j hw3
    choose hr6 hriesz6 using rieszTest_six i j ψ
    let f x := (multiplier R x * g x) • rieszTest i j ψ x
    let e x := g x • (rieszTest i j φ x - multiplier R x • rieszTest i j ψ x)
    have : Integrable f := memLp_one_iff_integrable.mp $ hr6.smul hten
    have : pressurePair i j g φ = (∫ x, f x) + ∫ x, e x := by
      apply eq_add_of_sub_eq'
      rw [pressurePair, ← integral_sub ?_ this]
      congr 1
      simp [e, f]
      ring
      exact (ofRealCLM.integrable_comp hg).mul_of_top_left $ memLp_invFourier_top $ integrable_rieszMultiplier i j φ
    have hrem : ‖∫ x, e x‖ ≤ C2 * Dn := (norm_integral_le_of_norm_le (hg.norm.mul_const $ CF * Dn) $ of_forall fun x ↦ by
        simp only [e, norm_smul]
        gcongr
        have hW : MemLp invWeight 2 volume := (memLp_two_iff_integrable_sq_norm $ by fun_prop).2 $ (integrable_one_add_norm (r := 4) $ by norm_num).congr $
            of_forall fun y ↦ by norm_num [← pow_mul]
        let G k := Option.elim k (FCL ψ) $ FCL ∘ (partialCLM · ψ)
        have hG k : L2n (G k) ≤ Dn := by
          cases k
          exact lpNorm_fourier_eq.trans_le $ (lpNorm_le_mul_add_mul hw2 hw2 hKR le_rfl fun x ↦ by
            simp only [ψ, realTest_apply, norm_real, c, norm_mul, norm_of_nonneg zero_le_four]
            linarith [(D x).le_opNorm $ W x, mul_le_mul (hmd x).1 (hcv x) (norm_nonneg _) hKR]).trans $ by
            linear_combination KR * (hM' + hA)
          exact lpNorm_fourier_eq.trans_le $ lpNorm_partialCLM_le.trans h1
        have hpt y : ‖(1 + ‖y‖) * ‖FCL ψ y‖‖ ≤ ∑ k, ‖G k y‖ := by
          have := norm_clm_le_sum $ innerSL ℝ y
          simp [coordinateVector, inner_single_right] at this
          grw [norm_of_nonneg $ by positivity, this]
          simp [G, add_mul, sum_mul, fourier_partialCLM_apply, abs_of_pos pi_pos, -fourierCLE_apply]
          gcongr with k
          nlinarith only [pi_gt_three, abs_nonneg $ y k]
        choose hm hb using memLp_le_sum_norm (by fun_prop) (fun k ↦ (G k).memLp 2) hpt hG
        norm_num at hb

        have hfs ζ : FCL η ζ = R ^ 3 • FCL baseSqTest (R • ζ) := by
          have h := integral_comp_smul_of_nonneg volume
            (fun x ↦ fourierChar (-⟪x, ζ⟫) • η x) R (hR := hR0.le)
          simp only [fourierCLE_apply, fourier_coe, fourier_eq, finrank_euclideanSpace_fin, show ∀ x, η (R • x) = baseSqTest x by simp [η, cutoff, hR0.ne'], real_inner_smul_left, real_inner_smul_right] at h ⊢
          rw [h, smul_inv_smul₀ $ by positivity]
        have : (∫ z, ‖FCL η z‖ * (1 + ‖z‖)) ≤ integral volume F :=
            (integral_mono (fourier_weight_integrable _) (((fourier_weight_integrable _).comp_smul hR0.ne').const_mul $ R ^ 3) fun z ↦ by
              rw [hfs z]
              simp [norm_smul, abs_of_pos hR0, ← mul_assoc]
              gcongr
              nlinarith only [norm_nonneg z, hR]).trans_eq $ by
            rw [integral_const_mul, integral_comp_smul_of_nonneg volume F R (hR := hR0.le),
              finrank_euclideanSpace_fin, smul_eq_mul]
            field_simp
        refine le_trans ?_ $ (mul_le_mul (mul_le_mul_of_nonneg_left this zero_le_four) ((le_abs_self _).trans $ (norm_integral_smul_le hW hm).trans $ mul_le_mul_of_nonneg_left hb lpNorm_nonneg) (by positivity) $ by positivity).trans_eq $ by
          linarith
        let a := FCL η
        let b := FCL ψ
        let m := rieszSymbol i j
        let g y := m y * b y
        let p y := m y * FCL φ y
        let c := a ⋆[M] g
        have hg := integrable_rieszMultiplier i j ψ
        have hp := integrable_rieszMultiplier i j φ
        have ha : Integrable a := a.integrable
        have hc := ha.integrable_convolution M hg
        have hWP := hW.integrable_mul hm
        let L := mul ℝ ℝ
        have hA := (fourier_weight_integrable η).const_mul 4
        have h1 : 𝓕⁻ c x = η x * 𝓕⁻ g x := by
          rw [fourierInv_eq_fourier_neg, fourier_mul_convolution_eq (FCL η).integrable hg,
            ← fourierInv_eq_fourier_neg, ← fourierInv_eq_fourier_neg, fourierCLE_apply, ← fourierInv_coe, fourierInv_fourier_eq]
        have : rieszTest i j φ x - 𝓕⁻ c x = 𝓕⁻ (p - c) x := by
          simp only [rieszTest, fourierInv_eq_fourier_neg, fourier_eq, Pi.sub_apply, smul_sub]
          exact (integral_sub ((Real.fourierIntegral_convergent_iff _).2 hp)
            $ (Real.fourierIntegral_convergent_iff _).2 hc).symm

        erw [real_smul, ← h1, this]
        refine (norm_fourierIntegral_le_integral_norm ..).trans $ le_trans ?_ ((integral_convolution L hA hWP).trans $ congrArg (L · _) $ integral_const_mul ..).le
        apply integral_mono_ae (hp.sub hc).norm $ hA.integrable_convolution L hWP
        filter_upwards [(ha.convolution_integrand M b.integrable).prod_right_ae,
          (ha.convolution_integrand M hg).prod_right_ae,
          (hA.convolution_integrand L hWP).prod_right_ae] with u hu huv hAB
        have : (p - c) u = ∫ z, a z * ((m u - m (u - z) : ℝ) : ℂ) * b (u - z) := by
          simp only [p, Pi.sub_apply, hconv, convolution_apply, c, convolution_def]
          rw [← integral_const_mul, ← integral_sub (hu.const_mul _) huv]
          congr 1
          ext z
          dsimp only [mul_apply']
          push_cast
          ring
        refine this ▸ norm_integral_le_of_norm_le hAB $ of_forall fun z ↦ ?_
        simp only [L, mul_apply', norm_mul, norm_real, norm_eq_abs, mul_apply]
        grw [riesz_sub_le_weighted]
        field_simp
        linarith).trans $ by
      simp [integral_mul_const]
      linear_combination CF * Dn * hGle
    rw [this]
    refine (norm_add_le _ _).trans $ (add_le_add ((norm_integral_smul_le hten hr6).trans $ mul_le_mul (htenB.trans $ mul_le_mul (add_le_add hub hvb) hB3' lpNorm_nonneg $ by positivity) (hriesz6.trans $ mul_le_mul_of_nonneg_left h1 $ by positivity) lpNorm_nonneg $ by positivity) hrem).trans ?_
    linear_combination C2 * Dn * hB
  refine Eq.trans_le ?_ $ (re_le_norm _).trans $ (norm_sum_le_of_le univ fun i _ ↦ norm_sum_le_of_le univ fun j _ ↦ hbd i j).trans ?_
  have hws k := (weight_smooth R).mul $ component_contDiff hw k
  have hwc k : HasCompactSupport fun x ↦ weight R x * w x k := (cutoff_pow_compact hR0).mul_right
  have hsum_pt x := divergence_mul (weight_smooth R) hw $ div_w H ht x
  have : (∑ k, partialCLM k (realTest (hws k) $ hwc k)) = φ := by
    ext x
    simp [partialCLM_realTest]
    exact (map_sum ofRealCLM _ _).symm.trans $ congrArg ofReal $ (hsum_pt x).trans $ by
      unfold c
      simp [fderiv_fun_pow _ (diff (cutoff_smooth _) _), cutoffVelocity, W, D]
      ring
  have hsc k := gradient_recovery H ht (hws k) (hwc k) k
  simp [mul_comm] at hsc
  simp only [← this, ← inverseRiesz_test _ _ (hG t ht' _ _).1, ← LinearMap.sum_apply]
  simpa [hsum_pt, mul_comm, hsc, inverseRiesz_test, -fourierCLE_apply] using integral_div_test (contDiff_spatialSlice H.pq ht') hws $ .inr hwc
  simp
  linear_combination 9 * (C1 + C2) * (B + 1) * KR * (mul_nonneg hA hM0 + zero_le_one' ℝ)

open SpatialLocalization ResidualRegularity
section
variable {g : SpaceTime → V} (hg : ∀ t x, x ∉ supportCylinder → g (t, x) = 0)
include hg
theorem ev_zero_out t (hz : x ∉ supportCylinder) :
    GermEq (t, x) g fun _ ↦ 0 := by
  filter_upwards [(isClosed_supportCylinder.isOpen_compl.preimage continuous_snd).mem_nhds hz] with y hy
  simp_all
end
theorem classical_uniqueness_on_Icc (hT : 0 < T) (hu : SmOn u $ slab 0 T)
    (H : UniformFiniteEnergy T u → Hypotheses T u v p q)
    (hsupp : ∀ t x, x ∉ supportCylinder → u (t, x) = 0) (hzero : ∀ x, u (0, x) = v (0, x)) :
    u (T, 0) = v (T, 0) := by
  choose C hC using (isCompact_Icc.prod isCompact_supportCylinder).exists_bound_of_continuousOn
    $ hu.continuousOn.mono $ prod_mono_right $ subset_univ _
  let b := supportCylinder.indicator fun _ ↦ C
  have : MemLp b 2 := memLp_indicator_const 2 isCompact_supportCylinder.measurableSet C $ .inr isCompact_supportCylinder.measure_lt_top.ne
  replace H := H ⟨_, lpNorm_nonneg, fun t ht ↦ by
    have hx x : ‖u (t, x)‖ ≤ b x := by
      by_cases x ∈ supportCylinder
      all_goals simp_all [b]
    use this.mono' (contDiff_spatialSlice hu ht).continuous.aestronglyMeasurable $ of_forall hx,
      lpNorm_mono_real this hx⟩
  choose M hM0 hM using H.energy
  choose CP hCP hpressure using exists_uniform_actual_pressure_flux_bound H
  choose G hG0 hbound using exists_gradient_bound hu hT isCompact_supportCylinder
  have hG t (ht : t ∈ Icc 0 T) x : ‖spatialDerivative u t x‖ ≤ G := by
    by_cases hx : x ∈ supportCylinder
    simp_all
    simp [spatialDerivative, space_fderiv_congr $ ev_zero_out hsupp t hx, hG0.le]
  choose r hr using isCompact_supportCylinder.isBounded.exists_norm_le
  let C0 := 3 * (cutoffPowerConstant 3 1 * M) ^ 2
  let C1 := 4 * cutoffPowerConstant 0 1 * M * (M + 1)
  have := sobolevConstant.coe_nonneg
  let Q : ℝ := sobolevConstant + 1
  let Kc := C0 + C1 * Q ^ 2 + CP * Q
  let w := u - v
  let E R t := ∫ x, weight R x * ‖w (t, x)‖ ^ 2
  have hw_smooth := H.uv
  have ht := Set.right_mem_Icc.2 hT.le
  have hs := (contDiff_spatialSlice hw_smooth ht).continuous.norm.pow 2
  have hi_w := (hM T ht).1.norm.integrable_sq
  have : Tendsto (E · T) atTop $ 𝓝 _ :=
    tendsto_integral_filter_of_dominated_convergence _
      (of_forall fun R ↦ ((weight_smooth R).continuous.mul hs).aestronglyMeasurable)
      (of_forall fun R ↦ of_forall fun x ↦ by
        simp [abs_of_nonneg, cutoff_nonneg, w, mul_le_of_le_one_left, pow_le_one₀, cutoff_le_one])
      hi_w $ of_forall fun x ↦ tendsto_nhds_of_eventually_eq $ (eventually_cutoff_eq_one x).mono fun R h ↦ by
        simp [weight, h]
        rfl
  have : ∫ x, ‖w (T, x)‖ ^ 2 = 0 := by
    refine le_antisymm ?_ $ by positivity
    apply le_of_tendsto_of_tendsto this (by simpa [ gronwallBound_ε0_δ0] using
      ((gronwallBound_continuous_ε 0 (2 * G) T).tendsto 0).comp $ (tendsto_const_nhds (x := 4 * Kc)).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop $ 6 * Kc, eventually_ge_atTop r] with R hR1 h6 hRr
    have hRpos := zero_lt_one.trans_le hR1
    have hW := weight_smooth R
    have hF :=
      (hW.comp contDiff_snd).contDiffOn.mul $ hw_smooth.norm_sq ℝ
    have hK : HasCompactSupport $ weight R := cutoff_pow_compact hRpos
    exact le_gronwall (continuousOn_integral_of_compact_support hK hF.continuousOn fun _ _ _ hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]) (by simp [E, w, hzero])
      (fun t ht ↦ ⟨hasDerivAt_integral_of_contDiffOn_of_hasDerivAt hK
        hF ht
        (fun x ↦ (time_differentiable_at_interior hw_smooth ht x).hasFDerivAt.hasDerivAt.norm_sq.const_mul $ weight R x), by
        have htcc := Ioo_subset_Icc_self ht
        have hwt := contDiff_spatialSlice hw_smooth htcc
        choose hw2 hM2 using hM t htcc
        let χ := weight R
        let e0 x := w (t, x)
        let g := cutoffVelocity R e0
        let A := L2n $ rDeriv g
        let B := comparisonLpNorm 6 g
        let a x := cutoff R x ^ 4
        let la x := ‖e0 x‖ ^ 2 * ∑ i, ‖dCoord i a x‖ ^ 2
        let gs x := ∑ i, ‖dCoord i g x‖ ^ 2
        let Tr := C1 / R * (B + 1) ^ 2
        have hg := cutoffVelocity_smooth R hwt
        have hgc := cutoffVelocity_compact hRpos e0
        have hgrad : Integrable gs :=
          integrable_finsetSum _ fun i _ ↦ ((sps hg i).continuous.memLp_of_hasCompactSupport $ compact_partial hgc i).norm.integrable_sq
        have : A ^ 2 ≤ 3 * ∫ x, gs x := by
          have : MemLp (rDeriv g) 2 :=
            (hg.continuous_fderiv nofun).memLp_of_hasCompactSupport $ hgc.fderiv ℝ
          rw [lpNorm_two_sq_eq_l2Sq this, ← integral_const_mul]
          exact integral_mono this.norm.integrable_sq
            (hgrad.const_mul 3) fun x ↦
            (pow_le_pow_left₀ (norm_nonneg _) (norm_clm_le_sum _) 2).trans $ sq_sum_le_card_mul_sum_sq.trans_eq $ rfl
        have hcut_int {f} (hf : Continuous f) : Integrable fun x ↦ χ x * f x :=
          (hW.continuous.mul hf).integrable_of_hasCompactSupport hK.mul_right
        have hc : -(∫ x, χ x * ⟪e0 x, spatialDerivative u t x (e0 x)⟫_ℝ) ≤ G * E R t := by
          rw [← integral_neg, ← integral_const_mul]
          refine integral_mono (hcut_int $ hwt.continuous.inner $ ((contDiff_spatialSlice hu htcc).continuous_fderiv nofun).clm_apply hwt.continuous).neg ((hcut_int $ hwt.continuous.norm.pow 2).const_mul G) fun x ↦ ?_
          nlinarith [nonlinear_energy_bound (e0 x) $ hG t htcc x, show 0 ≤ weight R x by positivity]
        have : ∫ x, la x ≤ C0 / R ^ 2 := (integral_mono_of_nonneg (of_forall fun x ↦ by positivity)
              (hw2.norm.integrable_sq.mul_const $ ∑ i : Fin 3, (cutoffPowerConstant 3 1 / R) ^ 2) $ of_forall fun x ↦ by
            dsimp only [la]
            gcongr with i
            refine ((rDeriv a x).le_opNorm _).trans ?_
            simpa [ coordinateVector] using cutoffPower_derivative_le hRpos 3 1 x).trans $ by
            rw [integral_mul_const, ← lpNorm_two_sq_eq_l2Sq hw2]
            exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lpNorm_nonneg hM2 2) $ by positivity).trans_eq $ by
              simp
              grind
        have : ∫ x, ‖e0 x‖ ^ 2 * rDeriv χ x (v (t, x)) ≤
            2 * Tr := by
          choose _ _ hT_int hTb using cutoff_velocity_bound hRpos hwt hw2 hM2 le_rfl
          refine ((le_norm_self _).trans $ (norm_integral_le_of_norm_le (hT_int.const_mul $ 8 * (cutoffPowerConstant 0 1 / R)) $ of_forall fun x ↦ ?_).trans_eq $ integral_const_mul _ _).trans $
            (mul_le_mul_of_nonneg_left hTb $ by positivity).trans_eq $ by grind
          have := ((rDeriv χ x).le_opNorm $ e0 x).trans $ mul_le_mul_of_nonneg_right ((show ‖rDeriv (cutoff R · ^ (6 + 2)) x‖ ≤ ((6 + 2 : ℕ) : ℝ) * cutoff R x ^ 6 * (cutoffPowerConstant 0 1 / R) by
            have := cutoff_nonneg R x
            rw [rDeriv, fderiv_fun_pow _ (diff (cutoff_smooth _) _), nsmul_eq_mul, norm_smul,
              norm_of_nonneg $ by positivity, Nat.add_succ_sub_one, pow_succ]
            gcongr
            bound [cutoff_le_one]
            simpa using cutoffPower_derivative_le hRpos 0 1 x).trans_eq $ mul_right_comm ..) $ norm_nonneg _
          rw [norm_mul, norm_pow, norm_norm, show rDeriv χ x (v (t, x)) = -rDeriv χ x (w (t, x)) by
            by_cases hx : x ∈ supportCylinder
            simp [χ, (show IsLocalMax (weight R) x from of_forall fun y ↦ by simp [weight, cutoff_eq_one hRpos $ (hr x hx).trans hRr, pow_le_one₀, cutoff_nonneg, cutoff_le_one]).fderiv_eq_zero]
            simp [ w, hsupp t x hx], norm_neg]
          linear_combination ‖e0 x‖ ^ 2 * this
        have hRate := integral_energy_rate hu H.3 H.4 H.5 ht (H.1 t ht) hcut_int
        have : (∫ x, χ x * ⟪e0 x, spatialLaplacian w t x⟫_ℝ) =
            -(∫ x, gs x) + ∫ x, la x := by
          have ha : Sm a := (cutoff_smooth R).pow 4
          have : HasCompactSupport a := cutoff_pow_compact hRpos
          let F i x := ⟪a x ^ 2 • e0 x, dCoord i e0 x⟫_ℝ
          have hF i : Sm $ F i :=
            ((ha.pow 2).smul hwt).inner ℝ $ sps hwt i
          have hz : (∫ x, ∑ i, dCoord i (F i) x) = 0 := by
            simpa [dCoord] using integral_div_test (ψ := fun _ ↦ 1)
              contDiff_const hF $ .inr fun i ↦ this.mono fun x hx hz ↦ hx $ by simp [F, hz]
          have hd x :
              (∑ i, dCoord i (F i) x) =
                χ x * ⟪e0 x, spatialLaplacian w t x⟫_ℝ + gs x - la x := by
            simp [spatialLaplacian, spatialDerivative, gs, la, inner_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
            congr 1
            ext i
            have ha' := diff ha x
            have : DfAt e0 x := diff hwt x
            unfold dCoord
            erw [fderiv_inner_apply ℝ (g := dCoord i e0) ((ha'.pow 2).smul this) (diff (sps hwt i) x), fderiv_fun_smul (ha'.fun_pow 2) this, fderiv_fun_pow 2 ha', fderiv_fun_smul ha' this]
            unfold dCoord
            simp [ e0, inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_add_sq_real, norm_smul, mul_pow, real_inner_comm $ w (t, x)]
            ring
          have hL := hcut_int (hwt.inner ℝ $ spatialLaplacian_contDiff hwt).continuous
          rw [funext hd, integral_sub (hL.fun_add hgrad) (by
            simp_rw [la, mul_sum]
            exact integrable_finsetSum _ fun i _ ↦ ((hwt.continuous.norm.pow 2).mul $ (sps ha i).continuous.norm.pow 2).integrable_of_hasCompactSupport $ ((compact_partial this i).norm.comp_left (g := (· ^ 2)) $ zero_pow two_ne_zero).mul_left), integral_add hL hgrad] at hz
          linarith
        have := integral_weighted_fderiv_apply (hwt.norm_sq ℝ) hW (contDiff_spatialSlice H.3 htcc) hK fun x ↦ (H.6 t ht x).2
        simp only [fderiv_normsq hwt, mul_left_comm (weight R _) 2, integral_const_mul, spatialDerivative, inner_pressureGradient, temporalDerivative] at this hRate hc
        rw [integral_weighted_fderiv_apply (contDiff_spatialSlice H.pq htcc) hW hwt hK $ div_w H ht] at hRate
        have hA : 0 ≤ A := lpNorm_nonneg
        have : 0 ≤ B := lpNorm_nonneg
        have : B + 1 ≤ Q * (A + 1) := by linarith [lpNorm_six_le hg hgc]
        have : C0 / R ^ 2 + Tr +
            CP * (B + 1) * ((A + 1) / R) ≤ A ^ 2 / 3 + 4 * Kc / R / 2 := by
          linear_combination (by bound : C0 / R ^ 2 ≤ C0 / R) + C0 / R * (A + 2) * hA + C1 / R * pow_le_pow_left₀ (by positivity) this 2 + CP * (A + 1) / R * this + A ^ 2 / 3 * (div_le_one hRpos).2 h6 + Kc / R * sq_nonneg (A - 1)
        grind⟩) hT
  simpa [ sub_eq_zero] using congrFun
    (eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi_w).mp this)
      hs continuous_const) 0

end ComparatorBridge
end NavierStokes
end
