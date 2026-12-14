import PDE.JetAlgebra.WaveEdgeExtension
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
# Periodic integration, lifespan and periodic uniqueness

The unit-cube divergence theorem for periodic fields, axis blowup versus smooth continuation,
uniform weighted jet decay on compact representatives, and energy/Grönwall uniqueness for
smooth periodic Navier–Stokes solutions.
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
theorem spatialLaplacian_eq {u : VelocityField}
    (hu : Sm fun y ↦ u (t, y)) :
    spatialLaplacian u t x = Δ (fun y ↦ u (t, y)) x :=
  sum_partials_eq_laplacian (hu.contDiffAt.of_le $ nat_le_infty 2)

abbrev SF := Space → ℝ
abbrev VF := Space → Space
theorem clm_sum (A : LinR Space E) v : A v = ∑ i, v i • A (coordinateVector i) := by
  simpa [coordinateVector] using congrArg A ((basisFun _ ℝ).sum_repr v).symm
theorem inner_pressureGradient :
    ⟪w, pressureGradient p t x⟫_ℝ = rDeriv (fun y ↦ p (t, y)) x w := by
  simp [clm_sum _ w, pressureGradient, inner_sum, inner_smul_right, coordinateVector, inner_single_right, mul_comm]
section
variable {F : ℝ × V → ℝ} [MeasureSpace V] [BorelSpace V] [SecondCountableTopology V]
    [IsFiniteMeasureOnCompacts $ @volume V _] (hK : IsCompact (K : Set V))
    (hF : SmOn F $ Icc a b ×ˢ univ) (ht : t ∈ Ioo a b) {G : V → ℝ} (hG : ∀ x, HasDerivAt (fun s ↦ F (s, x)) (G x) t)
include hK hF ht hG
theorem hasDerivAt_restrict :
    HasDerivAt (fun s ↦ ∫ x in K, F (s, x)) (∫ x in K, G x) t :=
  SmoothParameterIntegral.hasDerivAt_setIntegral (F := fun s x ↦ F (s, x))
    isOpen_Ioo hK hK.measurableSet Subset.rfl
    (fun _ hs _ _ ↦ hF.contDiffAt $ prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem)
    ht fun x _ ↦ hG x
theorem hasDerivAt_integral_of_contDiffOn_of_hasDerivAt
    (hsupp : ∀ r x, x ∉ K → F (r, x) = 0 := by intro _ _ hx; simp [image_eq_zero_of_notMem_tsupport hx]) :
    HasDerivAt (fun r ↦ ∫ x, F (r, x)) (∫ x, G x) t :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx ↦ (hG x).unique $ (hasDerivAt_const t 0).congr_of_eventuallyEq $
      .of_forall (hsupp · x hx)) ▸
    hasDerivAt_restrict hK hF ht hG).congr_of_eventuallyEq $ .of_forall fun r ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero $ hsupp r).symm
end
-- === NavierStokes.PeriodicIntegration ===
def toSpace : EquivR R3 Space := (equiv (Fin 3) ℝ).symm
theorem integrable_cube {f : SF} (hf : Continuous f) : IntegrableOn (f $ toSpace ·) $ Icc 0 1 :=
  (hf.comp toSpace.continuous).integrableOn_Icc
/-- Each pair of opposite faces cancels when the corresponding flux component is periodic. -/
theorem cubeIntegral_flux_eq_zero {F : _ → SF}
    (hs : ∀ i, Sm $ F i)
    (hp : ∀ i x, F i (x + coordinateVector i) = F i x) :
    ∫ y in Icc 0 1, ∑ i, dCoord i (F i) (toSpace y) = 0 := by
  have hg i := (hs i).comp toSpace.contDiff
  have hc i : coordinateVector i = toSpace (Pi.single i 1) := rfl
  have hface i y : F i (toSpace $ i.insertNth 1 y) = F i (toSpace $ i.insertNth 0 y) := by
    simpa [hc, ← map_add, ← Fin.insertNth_zero_right, ← Fin.insertNth_add] using hp i $ toSpace $ i.insertNth 0 y
  simpa [toSpace.comp_right_fderiv, hface, dCoord, ← hc] using integral_divergence_of_hasFDerivAt_off_countable'
    0 1 zero_le_one _ _ ∅ countable_empty
    (hg · |>.continuous.continuousOn)
    (fun y _ i ↦ (diff (hg i) y).hasFDerivAt) $ (continuous_finsetSum _ fun i _ ↦ ((hg i).continuous_fderiv nofun).clm_apply continuous_const).integrableOn_Icc
-- === NavierStokes.MaximalLifespan ===
theorem incompatible_axis_limit (hv : SmOn v futureDomain)
    (hu : AxisBlowup u)
    (he : ∀ t ∈ Ioo 0 1, u (t, 0) = v (t, 0)) : False :=
  not_tendsto_atTop_of_tendsto_nhds ((hv.continuousOn.continuousAt $ prod_mem_nhds (Ici_mem_nhds one_pos) univ_mem).tendsto.comp $ (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds).norm $ hu.congr' $ eventually_of_mem (Ioo_mem_nhdsLT one_pos) (congrArg norm $ he · ·)

-- === NavierStokes.PeriodicUniqueness ===
section
open Finset Int
def slab (a b : ℝ) : Set SpaceTime := Icc a b ×ˢ univ
theorem nonlinear_energy_bound {A : LinR Space Space} w (hB : ‖A‖ ≤ B) :
    -⟪w, A w⟫_ℝ ≤ B * ‖w‖ ^ 2 :=
  (neg_le_abs _).trans $ (abs_real_inner_le_norm _ _).trans $ by nlinarith [A.le_opNorm w, norm_nonneg w]
theorem sps {f : Space → V} (hf : Sm f) i : Sm $ dCoord i f :=
  (hf.fderiv_right infty_add_one_le).clm_apply contDiff_const
section
variable {f : VF} (hf : Sm f) (j)
include hf
theorem component_contDiff :
    Sm (f · j) :=
  (contDiff_piLp_apply _).comp hf
theorem fderiv_component :
    rDeriv (f · j) x v = rDeriv f x v j :=
  congrArg (· v) ((PiLp.hasFDerivAt_apply _ _ j).comp x
    (diff hf x).hasFDerivAt).fderiv
end
theorem divergence_mul {w : VF} (hg : Sm g) (hw : Sm w) (hd : ∑ i, dCoord i w x i = 0) :
    (∑ i, dCoord i (fun y ↦ g y * w y i) x) = rDeriv g x (w x) := by
  simp_all [dCoord, fderiv_fun_mul (diff hg x)
    $ diff (component_contDiff hw _) x, fderiv_component hw, sum_add_distrib, ← mul_sum,
    clm_sum _ $ w x]
theorem fderiv_normsq {f : VF} (hf : Sm f) :
    rDeriv (‖f ·‖ ^ 2) x v = 2 * ⟪f x, rDeriv f x v⟫_ℝ := by
  simp [(diff hf x).hasFDerivAt.norm_sq.fderiv]
theorem spatialLaplacian_contDiff (hw : Sm fun x ↦ w (t, x)) : Sm $ spatialLaplacian w t :=
  .sum fun i _ ↦ sps (sps hw i) i

section
variable {u v : VelocityField} {p q : PressureField} (hu : SmOn u $ slab a b) (hv : SmOn v $ slab a b) (hp : SmOn p $ slab a b) (hq : SmOn q $ slab a b) (ht : t ∈ Ioo a b)
include hu
theorem exists_gradient_bound (hab : a < b) (hK : IsCompact K) :
    ∃ B, 0 < B ∧ ∀ t ∈ Icc a b, ∀ x ∈ K, ‖spatialDerivative u t x‖ ≤ B :=
  ((isCompact_Icc.prod hK).image_of_continuousOn $
    ((hu.fderivWithin ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ)
      infty_add_one_le).continuousOn.clm_comp continuousOn_const).mono $ prod_mono_right $ subset_univ _).isBounded.exists_pos_norm_le.imp fun _B h ↦ h.imp_right fun h t ht x hx ↦ h _ ⟨_, ⟨ht, hx⟩, ((hu.differentiableOn nofun _ $ mk_mem_prod ht trivial).hasFDerivWithinAt.comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x) $ of_forall fun _y ↦ mk_mem_prod ht trivial).fderiv.symm⟩
include ht
theorem time_differentiable_at_interior x : DfAt (fun s ↦ u (s, x)) t :=
  ((hu.contDiffAt $ prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem).comp t
    $ by fun_prop).diffAt
include hv hp hq
theorem difference_equation (hNS : navierStokesResidual u p t x = navierStokesResidual v q t x) :
    temporalDerivative (u - v) t x = spatialLaplacian (u - v) t x -
      (advection u t x - advection v t x) - pressureGradient (p - q) t x := by
  have ht' := Ioo_subset_Icc_self ht
  have hu2 := contDiff_spatialSlice hu ht'
  have := contDiff_spatialSlice hv ht'
  simp [show Δ (fun y ↦ u (t, y) - v (t, y)) x = _ from (hu2.of_le $ nat_le_infty 2).contDiffAt.laplacian_sub (this.of_le $ nat_le_infty 2).contDiffAt, spatialLaplacian_eq hu2, spatialLaplacian_eq this,
    spatialLaplacian_eq (u := u - v) (hu2.sub this), navierStokesResidual, temporalDerivative, pressureGradient, fderiv_fun_sub (time_differentiable_at_interior hu ht x) $ time_differentiable_at_interior hv ht x, fderiv_fun_sub (diff (contDiff_spatialSlice hp ht') x) $ diff (contDiff_spatialSlice hq ht') x, sub_smul] at hNS ⊢
  grind
theorem integral_energy_rate [MeasurableSpace X]
    (hNS : ∀ x, navierStokesResidual u p t x = navierStokesResidual v q t x)
    {f : X → Space} {χ : X → ℝ}
    (hI : ∀ {g : SF}, Continuous g → Integrable (fun x ↦ χ x * g (f x)) μ) :
    let w := u - v
    let I (g : VF) := ∫ x, χ x * ⟪w (t, f x), g (f x)⟫_ℝ ∂μ
    (∫ x, χ x * (2 * ⟪w (t, f x), temporalDerivative w t (f x)⟫_ℝ) ∂μ) =
      2 * (I (spatialLaplacian w t) - I (fun y ↦ spatialDerivative u t y $ w (t, y)) - I (fun y ↦ spatialDerivative w t y $ v (t, y)) - I (pressureGradient (p - q) t)) := by
  dsimp only
  have ht' := Ioo_subset_Icc_self ht
  have hut := contDiff_spatialSlice hu ht'
  have hvt := contDiff_spatialSlice hv ht'
  have := contDiff_spatialSlice (A := u - v) (hu.sub hv) ht'
  have hc {g} (hg : Sm g) := hI (this.inner ℝ hg).continuous
  have hL := hc $ spatialLaplacian_contDiff this
  have hN := hc $ (hut.fderiv_right infty_add_one_le).clm_apply this
  have := hc $ (this.fderiv_right infty_add_one_le).clm_apply hvt
  unfold spatialDerivative at *
  rw [← integral_sub' hL hN, ← integral_sub' (hL.sub hN) this,
    ← integral_sub' ((hL.sub hN).sub this) $ hc $ show Sm $ pressureGradient (p - q) t from .sum fun i _ ↦ (sps (contDiff_spatialSlice (hp.sub hq) ht') i).smul contDiff_const, ← integral_const_mul]
  congr 1
  ext x
  simp [difference_equation hu hv hp hq ht $ hNS $ f x, advection, spatialDerivative, fderiv_fun_sub (diff hut _) $ diff hvt _, inner_sub_right]
  ring
end
/-- Gronwall on a closed interval when the derivative is known only in the interior. -/
theorem le_gronwall {E E' : ℝ → ℝ}
    (hc : ContinuousOn E $ Icc 0 b) (hzero : E 0 = 0)
    (hd : ∀ s ∈ Ioo 0 b, HasDerivAt E (E' s) s ∧ E' s ≤ K * E s + ε) (hb : 0 < b) :
    E b ≤ gronwallBound 0 K ε b :=
  -- Apply Grönwall from an interior time s, then let s approach 0.
  ge_of_tendsto
    (by simpa [hzero] using (show ContinuousOn (fun s ↦ gronwallBound (E s) K ε $ b - s) $ Icc 0 b by
      unfold gronwallBound
      split_ifs
      all_goals fun_prop) 0 ⟨le_rfl, hb.le⟩ |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hb) |>.tendsto)
    $ eventually_of_mem (Ioc_mem_nhdsGT hb) fun s hs ↦
      le_gronwallBound_of_liminf_deriv_right_le
        (hc.mono $ Icc_subset_Icc_left hs.1.le)
        (fun x hx _ ↦ (hd x $ Ico_subset_Ioo_left hs.1 hx).1.hasDerivWithinAt.liminf_right_slope_le)
        le_rfl (fun x hx ↦ (hd x $ Ico_subset_Ioo_left hs.1 hx).2) b ⟨hs.2, le_rfl⟩
end
