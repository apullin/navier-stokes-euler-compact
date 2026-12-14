import NavierStokes.ActualCandidateAssembly
import PDE.Evolution.WholeSpaceUniqueness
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
# Comparator definitions and the breakdown theorems

The Formal-Conjectures solution predicates for Navier–Stokes on ℝ³ and on the torus with the
bridge from the project’s operators, and the final assembly of both breakdown theorems: the
periodic one from periodic uniqueness, and the whole-space one from the compact axis-blowup
candidate together with whole-space uniqueness (`PDE.Evolution.*Uniqueness`).
-/

noncomputable section
namespace NavierStokes
open scoped BigOperators ContDiff Topology InnerProductSpace Pointwise
open Filter MeasureTheory Set ProblemStatement Function InnerProductSpace Metric Real
-- === NavierStokes.ComparatorDefinitions ===
section
open scoped Laplacian
namespace Comparator
local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {n}
noncomputable
def divergence (v : ℝ^n → ℝ^n) (x : ℝ^n) := (fderiv ℝ v x).trace ℝ $ ℝ^n
@[inherit_doc]
local notation "∇⬝" => divergence
def IsOnePeriodic {α : Sort*} (f : ℝ^n → α) :=
  ∀ x i, f (x + EuclideanSpace.single i 1) = f x
structure InitialVelocityCondition (u0 : ℝ^n → ℝ^n) : Prop where
  div_free : ∀ x, ∇⬝ u0 x = 0
  smooth : ContDiff ℝ ∞ u0
structure InitialVelocityConditionDecay (u0 : ℝ^n → ℝ^n) : Prop extends
    InitialVelocityCondition u0 where
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u0 x‖ ≤ C / (1 + ‖x‖) ^ K
structure InitialVelocityConditionPeriodic (u0 : ℝ^n → ℝ^n) : Prop extends
    InitialVelocityCondition u0 where
  isOnePeriodic : IsOnePeriodic u0
structure ForceCondition (f : ℝ^n → ℝ → ℝ^n) : Prop where
  smooth : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ici 0)
structure ForceConditionDecay (f : ℝ^n → ℝ → ℝ^n) : Prop extends ForceCondition f where
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ∀ t ≥ 0,
    ‖iteratedFDerivWithin ℝ m (↿f) (univ ×ˢ Ici 0) (x, t)‖ ≤ C / (1 + ‖x‖ + t) ^ K
structure ForceConditionPeriodic (f : ℝ^n → ℝ → ℝ^n) : Prop extends ForceCondition f where
  isOnePeriodic : ∀ t ≥ 0, IsOnePeriodic (f · t)
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ∀ t ≥ 0,
    ‖iteratedFDerivWithin ℝ m (↿f) (univ ×ˢ Ici 0) (x, t)‖ ≤ C / (1 + t) ^ K
section
variable (nu : ℝ) (u0 : ℝ^n → ℝ^n) (f v : ℝ^n → ℝ → ℝ^n) (p : ℝ^n → ℝ → ℝ)
structure NavierStokesExistenceAndSmoothness : Prop where
  navier_stokes : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x + f x t
  div_free : ∀ x, ∀ t ≥ 0, ∇⬝ (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u0 x
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0)
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ici 0)
structure NavierStokesExistenceAndSmoothnessRn : Prop
  extends NavierStokesExistenceAndSmoothness nu u0 f v p where
  integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  globally_bounded_energy : ∃ E, ∀ t ≥ 0, (∫ x, ‖v x t‖ ^ 2) < E
structure NavierStokesExistenceAndSmoothnessPeriodic : Prop
  extends NavierStokesExistenceAndSmoothness nu u0 f v p where
  isOnePeriodic_velocity : ∀ t ≥ 0, IsOnePeriodic (v · t)
  isOnePeriodic_pressure : ∀ t ≥ 0, IsOnePeriodic (p · t)
end
end Comparator
end
namespace ComparatorBridge
open CylindricalResidual (dCoord)
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
open SpacetimeGluing (infty_add_one_le)
open SpatialCurl (contDiff_spatialSlice)
open ContDiff (diff)
open scoped Laplacian RealInnerProductSpace
open Comparator EuclideanSpace Pi Measure Eventually
open ContinuousLinearMap (mul norm_smulRight_apply opNorm_comp_le mul_apply')
open Finset (mul_sum smul_sum sum_mul sum_le_sum sum_neg_distrib)
def toComparator (f : SpaceTime → V) x t :=
  f (t, x)
abbrev fromComparator (f : Space → ℝ → V) (z : SpaceTime) :=
  f z.2 z.1
def rescale (a c : ℝ) (f : SpaceTime → V) (z : SpaceTime) :=
  a • f (c * z.1, z.2)
theorem rescale_smooth
    {f : SpaceTime → V} (hf : SmOn f futureDomain) a (hc : 0 ≤ c := by positivity) :
    SmOn (rescale a c f) futureDomain :=
  (hf.comp (by fun_prop)
    fun _ hz ↦ ⟨mul_nonneg hc hz.1, trivial⟩).const_smul a
theorem rescale_periodic (f : SpaceTime → V)
    (hf : UnitSpatialPeriodsOn (Ici 0) f) a (hc : 0 < c) :
    UnitSpatialPeriodsOn (Ici 0) $ rescale a c f :=
  by simp_all [rescale, UnitSpatialPeriodsOn]
theorem rescale_support f (hf : CompactFutureTimeSupport f)
    a (hc : 0 < c) : CompactFutureTimeSupport $ rescale a c f :=
  by
  choose T hT hz using hf
  use T / c, by positivity
  simp_all [rescale, div_le_iff₀']
theorem rescale_spatialDerivative :
    spatialDerivative (rescale a c v) t x = a • spatialDerivative v (c * t) x :=
  congrFun (fderiv_const_smul_field a) x
theorem normalized_base (hnu : 0 < ν)
    (h : NavierStokesExistenceAndSmoothness ν 0
      (toComparator $ rescale (ν ^ 2) ν f) v p) :
    let V := rescale ν⁻¹ ν⁻¹ $ fromComparator v
    let P := rescale (ν⁻¹ ^ 2) ν⁻¹ $ fromComparator p
    SmOn V futureDomain ∧ SmOn P futureDomain ∧
    (∀ x, V (0, x) = 0) ∧
    (∀ t ≥ 0, ∀ x, spatialDivergence V t x = 0) ∧
    (∀ t > 0, ∀ x, navierStokesResidual V P t x = f (t, x)) := by
  have := inv_pos.mpr hnu
  set c := ν⁻¹
  have hv : SmOn (fromComparator v) futureDomain := h.velocity_smooth.comp (contDiffOn_snd.prodMk contDiffOn_fst) $ mapsTo_swap_prod _ _
  use rescale_smooth hv _, rescale_smooth (h.pressure_smooth.comp (contDiffOn_snd.prodMk contDiffOn_fst) $ mapsTo_swap_prod _ _) _,
    by simp [rescale, h.initial_condition]
  constructor
  all_goals intro t ht x
  have := h.div_free x _ $ mul_nonneg this.le ht
  simp_all [divergence, LinearMap.trace_eq_sum_inner _ $ basisFun _ ℝ, spatialDivergence, ↓rescale_spatialDerivative, ← mul_sum, spatialDerivative, coordinateVector, inner_single_left]
  have hct := mul_pos this ht
  have := congrArg (c ^ 2 • ·) $ h.navier_stokes x _ hct.le
  simp only [derivWithin_of_mem_nhds $ Ici_mem_nhds hct, ← spatialLaplacian_eq (contDiff_spatialSlice hv hct.le), ← show pressureGradient (fromComparator p) (c * t) x = gradient (p · $ c * t) x from ext_inner_left ℝ $ by simp [inner_pressureGradient], smul_add, smul_sub, show c ^ 2 • toComparator (rescale (ν ^ 2) ν f) x (c * t) = f (t, x) by simp [toComparator, rescale, c, hnu.ne'],
    navierStokesResidual, temporalDerivative, advection, spatialLaplacian, pressureGradient, rescale_spatialDerivative, rescale, _root_.smul_apply, ← smul_def, fderiv_const_smul_field] at *
  simp [smul_smul, smul_sum, spatialDerivative, deriv_comp_mul_left c fun s ↦ fromComparator v (s, x)] at this ⊢
  grind
-- === NavierStokes.ComparatorTheorem ===
/-- A bound on a closed support region controls the jets on the entire future domain. -/
theorem futureJet_decay_of_bound m (K : ℝ) (hf : SmOn (f : VelocityField) futureDomain) (hS : IsClosed S)
    (hC : IsCompact C) (hCf : C ⊆ futureDomain) (hzero : EqOn f 0 $ futureDomain \ S)
    (hg : ∀ z ∈ futureDomain, 0 < g z)
    (hrep : let N y := ‖g y ^ K • iteratedFDerivWithin ℝ m f futureDomain y‖
      ∀ z ∈ futureDomain ∩ S, ∃ y ∈ C, N y = N z) (hgc : Continuous g := by fun_prop) :
    ∃ C, ∀ x t, 0 ≤ t →
      ‖iteratedFDerivWithin ℝ m (↿(toComparator f)) (univ ×ˢ Ici 0) (x, t)‖ ≤ C / g (t, x) ^ K := by
  have hs : UniqueDiffOn ℝ futureDomain := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  choose B hB using hC.exists_bound_of_continuousOn $ (hgc.continuousOn.rpow_const fun z hz ↦ .inl (hg z $ hCf hz).ne').smul $ (hf.continuousOn_iteratedFDerivWithin (nat_le_infty m) hs).mono hCf
  use B ⊔ 0
  intro x t ht
  have hd := mk_mem_prod ht $ mem_univ x
  have := rpow_pos_of_pos (hg _ hd) K
  erw [← preimage_swap_prod, (LinearIsometryEquiv.prodComm ℝ Space ℝ).norm_iteratedFDerivWithin_comp_right f hs hd m, le_div_iff₀' this]
  by_cases hz : (t, x) ∈ S
  choose y hy he using hrep _ ⟨hd, hz⟩
  simpa [norm_smul, abs_of_pos this] using (he.symm.trans_le $ hB y hy).trans le_sup_left
  simp [EventuallyEq.iteratedFDerivWithin_eq (mem_of_superset (inter_mem_nhdsWithin _ $ hS.isOpen_compl.mem_nhds hz) hzero) (hzero ⟨hd, hz⟩) m]
-- === NavierStokes.PeriodicUniqueness ===
section
open Finset CompactForceDecay TimeLocalization Int
theorem navier_stokes_breakdown_periodic (ν : ℝ) (hnu : ν > 0) :
    ∃ (u0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
      InitialVelocityConditionPeriodic u0 ∧ ForceConditionPeriodic f ∧
      ¬ (∃ v p, NavierStokesExistenceAndSmoothnessPeriodic ν u0 f v p) := by
  choose _ _ _ f0 h haxis using ActualCandidateAssembly.selected_axis_witness
  let f := rescale (ν ^ 2) ν f0
  have hFs := rescale_smooth h.force_smooth $ ν ^ 2
  have := rescale_periodic _ h.force_periodic (ν ^ 2) hnu
  choose T _ hzero using rescale_support _ h.force_time_support _ hnu
  use 0, toComparator f,
    ⟨⟨fun _ ↦ by simp [divergence], contDiff_const⟩, fun _ _ ↦ rfl⟩,
    ⟨⟨hFs.comp (by fun_prop) $ mapsTo_swap_prod _ _⟩, this, fun m K ↦ futureJet_decay_of_bound m K hFs
    (isClosed_le continuous_fst continuous_const) (isCompact_Icc.prod $ isCompact_Icc.image toSpace.continuous)
    (prod_mono Icc_subset_Ici_self $ subset_univ _) (fun z hz ↦ hzero _ (le_of_not_ge hz.2) _)
    (fun z hz ↦ add_pos_of_pos_of_nonneg one_pos hz.1) fun ⟨t, x⟩ ht ↦ ⟨(t, x - integerShift (⌊x ·⌋)), ⟨⟨ht.1.1, ht.2⟩, fract ∘ x, ⟨fun i ↦ fract_nonneg _, fun i ↦ (fract_lt_one _).le⟩, by
      ext
      aesop⟩, congrArg (‖_ • ·‖) $ (periodic_integerShift (g := fun z ↦ iteratedFDerivWithin ℝ m f futureDomain (t, z.2)) (fun _ _ x i ↦ by
        simpa [show ((0, coordinateVector i) : SpaceTime) +ᵥ futureDomain = futureDomain by ext
                                                                                            simp [mem_vadd_set_iff_neg_vadd_mem, futureDomain], iteratedFDerivWithin_congr (x := (t, x)) (show EqOn (f $ · + (0, coordinateVector i)) f futureDomain from fun ⟨s, y⟩ hz ↦ by simpa using this s hz.1 y i) ht.1 m] using (iteratedFDerivWithin_comp_add_right (f := f) (s := futureDomain)
          m (0, coordinateVector i) (t, x)).symm) 0 _).sub_eq x⟩⟩
  generalize activatedVelocity _ = u at h haxis
  rintro ⟨v, q, hV⟩
  choose hvs hq hinitial hdv hns using normalized_base hnu hV.1
  have hc := inv_pos.2 hnu
  apply incompatible_axis_limit hvs haxis
  intro b hT
  have hu := h.velocity_smooth.mono $ prod_mono_left $ Icc_subset_Ico_right hT.2
  have hp := h.pressure_smooth.mono $ prod_mono_left $ Icc_subset_Ico_right hT.2
  have : slab 0 b ⊆ _ := prod_mono_left Icc_subset_Ici_self
  have hv := hvs.mono this
  replace hq := hq.mono this
  let W := u - rescale ν⁻¹ ν⁻¹ (fromComparator v)
  choose B _ hB using exists_gradient_bound hu hT.1 $ isCompact_Icc.image toSpace.continuous
  have : SmOn W _ := hu.sub hv
  have hn := this.norm_sq ℝ
  have hk := (contDiff_spatialSlice hn ⟨hT.1.le, le_rfl⟩).continuous
  simpa [sub_eq_zero, W] using eqOn_of_ae_eq ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) $ integrable_cube hk).1 $ le_antisymm
    ((le_gronwall (K := 2 * B) (
    continuousOn_iff_continuous_domRestrict.2 $ continuous_parametric_integral_of_continuous
      (f := fun (t : Icc 0 b) y ↦ ‖W (t, toSpace y)‖ ^ 2) (hn.continuousOn.comp_continuous
        (by fun_prop) fun z ↦ mk_mem_prod z.1.2 trivial) isCompact_Icc) (by simp [W, h.zero_initial_velocity, hinitial]) (fun t ht ↦
    ⟨hasDerivAt_restrict isCompact_Icc
      (hn.comp (contDiffOn_fst.prodMk $ toSpace.contDiff.comp_contDiffOn contDiffOn_snd)
        fun _ ↦ id) ht fun y ↦ (time_differentiable_at_interior this ht $ toSpace y).hasFDerivAt.hasDerivAt.norm_sq, by
    have ht' := Ioo_subset_Icc_self ht
    have hI := Ioo_subset_Ico_self $ Ioo_subset_Ioo_right hT.2.le ht
    have hvp := h.velocity_periodic t hI
    have hpv := rescale_periodic (fromComparator v) hV.isOnePeriodic_velocity ν⁻¹ hc t ht'.1
    have hut := contDiff_spatialSlice hu ht'
    have hvt := contDiff_spatialSlice hv ht'
    have hwt := contDiff_spatialSlice this ht'
    have hdw x : spatialDivergence W t x = 0 := by
      rw [show W = _ from rfl, ResidualRegularity.spatialDivergence_sub (diff hut x) (diff hvt x),
        h.divergence_free t hI x, hdv t ht.1.le x, sub_self]
    have := integrable_cube (hwt.inner ℝ $ spatialLaplacian_contDiff hwt).continuous
    have hz := cubeIntegral_flux_eq_zero
      (hwt.inner ℝ $ sps hwt ·) $ by
        simp [← fderiv_comp_add_right, W, hvp, hpv, dCoord]
    simp [↓dCoord, ↓fderiv_inner_apply ℝ (diff hwt _) $ diff (sps hwt _) _, sum_add_distrib, ← inner_sum] at hz
    have := (integral_mono this (this.add $ integrable_cube $ continuous_finsetSum univ fun i _ ↦ (sps hwt i).continuous.norm.pow 2) fun _ ↦ by simp [sum_nonneg]).trans_eq hz
    have hP := contDiff_spatialSlice (A := activatedPressure _ - _) (hp.sub hq) ht'
    have hn := contDiff_spatialSlice hn ht'
    have := cubeIntegral_flux_eq_zero (hn.mul $ component_contDiff hvt ·) $ by
      simp_all [W]
    have := cubeIntegral_flux_eq_zero (hP.mul $ component_contDiff hwt ·) $ by
      simp [W, rescale_periodic (fromComparator q) hV.isOnePeriodic_pressure _ hc t ht'.1, h.pressure_periodic t hI, hvp, hpv]
    have := setIntegral_mono_on (integrable_cube (hwt.inner ℝ $ (hut.fderiv_right infty_add_one_le).clm_apply hwt).continuous).neg (integrable_cube $ continuous_const.mul hn.continuous) measurableSet_Icc (nonlinear_energy_bound _ $ hB t ht' _ ⟨·, ·, rfl⟩)
    have := integral_energy_rate hu hv hp hq ht (fun x ↦ (h.navier_stokes t ⟨ht.1, hI.2⟩ x).trans (hns t ht.1 x).symm)
      fun hg ↦ (integrable_cube hg).const_mul 1
    unfold spatialDivergence spatialDerivative at *
    simp only [↓divergence_mul hn hvt, ↓divergence_mul hP hwt, dCoord, hdv t ht.1.le, hdw, fderiv_normsq hwt, comp_apply, Pi.neg_apply, mul_apply, integral_neg, integral_const_mul, inner_pressureGradient, temporalDerivative] at *
    linarith⟩) hT.1).trans_eq $ gronwallBound_ε0_δ0 _ _)
    $ by positivity) (hk.comp toSpace.continuous).continuousOn
    continuousOn_const (by simp [← pi_univ_Icc, interior_pi_set, closure_pi_set]) ⟨le_rfl, zero_le_one⟩
end

open NormedSpace FourierTransform SchwartzMap
open scoped Convolution ZeroAtInfty
open PiLp (norm_apply_le)

open AxisymmetricResidual (scalarLaplacian)
open Complex Finset VectorFourier
-- === NavierStokes.R3.WholeSpaceUniqueness ===
open SpatialLocalization PeriodicLocalization ResidualRegularity TimeLocalization ActualCandidateAssembly MixedPeriodicAssembly
def forceBump : ContDiffBump (0 : R3) :=
  ⟨1 / 4, 1 - 1 / 4, by norm_num, by norm_num⟩
abbrev forceCutoff x := forceBump $ toSpace.symm x
theorem forceCutoff_one (hx : x ∈ supportCylinder) : forceCutoff x = 1 :=
  forceBump.one_of_mem_closedBall $ mem_closedBall_zero_iff.2 $
    (pi_norm_le_iff_of_nonempty _).2 $ supportCylinder_coordinate_bound hx
theorem forceCutoff_inner (hx : forceCutoff x ≠ 0) : x ∈ innerCube (1 / 4) :=
  (pi_norm_lt_iff forceBump.rOut_pos).1 $ mem_ball_zero_iff.1 $ forceBump.support_eq.subset hx
section
variable {g : SpaceTime → V} (hg : ∀ t x, x ∉ supportCylinder → g (t, x) = 0)
include hg
theorem model_smooth
    (hG : SmOn G preSingularDomain)
    (he : ∀ z, z.2 ∈ innerCube (1 / 4) → GermEq z G g) :
    SmOn g preSingularDomain := fun z hz ↦ by
  by_cases hx : z.2 ∈ supportCylinder
  exact (hG z hz).congr_of_eventuallyEq_of_mem (nhdsWithin_le_nhds $ (he z $ forceCutoff_inner (forceCutoff_one hx ▸ one_ne_zero)).symm) hz
  exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem (nhdsWithin_le_nhds $ ev_zero_out hg _ hx) hz
end
-- === Whole-space comparator ===
-- === NavierStokes.R3CompactCandidate ===
-- === NavierStokes.ComparatorR3Theorem ===
theorem navier_stokes_breakdown_R3 ν (hnu : ν > 0) :
    ∃ (u0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
      InitialVelocityConditionDecay u0 ∧ ForceConditionDecay f ∧
      ¬ (∃ v p, NavierStokesExistenceAndSmoothnessRn ν u0 f v p) := by
  choose A B P f0 hc haxis using selected_axis_witness
  let U := activatedVelocity $ cutVelocity A B
  let Q := activatedPressure $ cutPressure P
  have hcut x (hx : x ∉ supportCylinder) :=
    notMem_support.1 $ hx ∘ (spatialCutoff_support_subset ·)
  have hu_sup t x (hx : x ∉ supportCylinder) : U (t, x) = 0 := by
    have hA := SolenoidalDiagonal.spatialCurl_eq_of_eventuallyEq
      (ev_zero_out (g := cutPotential A) (fun _ y hy ↦ by simp_all [cutPotential]) t hx)
    simp only [U, activatedVelocity, MixedPeriodicAssembly.cutVelocity, SpatialLocalization.cutVelocity, hA]
    simp [SpatialCurl.spatialCurl, SpatialCurl.curl, cutPotential, hcut x hx]
  have hp_sup t x (hx : x ∉ supportCylinder) : Q (t, x) = 0 := by
    simp [Q, activatedPressure, cutPressure, hcut x hx]
  have heu z (hz : z.2 ∈ innerCube (1 / 4)) :
      GermEq z (activatedVelocity $ periodicVelocity A B) U :=
    EventuallyEq.rfl.smul $ periodicVelocity_eventuallyEq_cut A B hz
  have hep z (hz : z.2 ∈ innerCube (1 / 4)) :
      GermEq z (activatedPressure $ periodicPressure P) Q :=
    EventuallyEq.rfl.mul $ periodicPressure_eventuallyEq_cut P hz
  have := model_smooth hu_sup hc.velocity_smooth heu
  let F z := forceCutoff z.2 • f0 z
  use fun _ ↦ 0, toComparator $ rescale (ν ^ 2) ν F, ⟨⟨fun _ ↦ by simp [divergence], contDiff_const⟩, fun _ _ ↦ ⟨0, by simp⟩⟩
  constructor
  have := rescale_smooth ((forceBump.contDiff.comp $ toSpace.symm.contDiff.comp contDiff_snd).contDiffOn.smul hc.force_smooth) $ ν ^ 2
  choose T hT hzero using hc.force_time_support
  choose T _ hT using rescale_support F ⟨T, hT, fun t ht x ↦ by aesop⟩ (ν ^ 2) hnu
  use ⟨this.comp (by fun_prop) $ mapsTo_swap_prod _ _⟩
  intro m K
  have hC : IsCompact $ Icc 0 T ×ˢ tsupport forceCutoff := isCompact_Icc.prod $ forceBump.hasCompactSupport.comp_homeomorph toSpace.symm.toHomeomorph
  refine futureJet_decay_of_bound m K this hC.isClosed hC (prod_mono Icc_subset_Ici_self $ subset_univ _) ?_
    (fun z hz ↦ add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos $ norm_nonneg z.2) hz.1) fun z hz ↦ ⟨z, hz.2, rfl⟩
  intro z hz
  by_cases ht : z.1 ≤ T
  simp [rescale, image_eq_zero_of_notMem_tsupport fun hx ↦ hz.2 ⟨⟨hz.1.1, ht⟩, hx⟩]
  exact hT _ (le_of_not_ge ht) _
  rintro ⟨v, q, hv⟩
  choose hvs hqs hv0 hdiv hns using normalized_base hnu hv.toNavierStokesExistenceAndSmoothness
  choose E hE using hv.globally_bounded_energy
  apply incompatible_axis_limit hvs haxis
  intro t ht
  have hsubu : slab 0 t ⊆ preSingularDomain := prod_mono_left $ Icc_subset_Ico_right ht.2
  exact (heu (t, 0) $ plateau_subset_innerCube zero_mem_plateau).eq_of_nhds.trans $ classical_uniqueness_on_Icc ht.1 (this.mono hsubu) (fun hE' ↦ ⟨fun s hs y ↦ .trans (by
        have he hi :=
          (residual_congr (heu (s, y) hi) $ hep (s, y) hi).symm.trans $ hc.navier_stokes s ⟨hs.1, hs.2.trans ht.2⟩ y
        by_cases hx : y ∈ supportCylinder
        rw [he $ forceCutoff_inner (forceCutoff_one hx ▸ one_ne_zero)]
        simp [F, forceCutoff_one hx]
        have : navierStokesResidual U Q s y = 0 := by
          simpa using residual_congr (ev_zero_out hu_sup s hx) $ ev_zero_out hp_sup s hx
        rw [this, eq_comm]
        simpa [F] using or_iff_not_imp_left.2 fun hchi ↦ (he $ forceCutoff_inner hchi).symm.trans this) (hns s hs.1 y).symm,
    this.mono hsubu, hvs.mono $ prod_mono_left Icc_subset_Ici_self,
    (model_smooth hp_sup hc.pressure_smooth hep).mono hsubu, hqs.mono $ prod_mono_left Icc_subset_Ici_self, fun s hs x ↦ ⟨by
        unfold spatialDivergence spatialDerivative
        by_cases hx : x ∈ supportCylinder
        rw [space_fderiv_congr (heu (s, x) $ forceCutoff_inner (forceCutoff_one hx ▸ one_ne_zero)).symm]
        exact hc.divergence_free s ⟨hs.1.le, hs.2.trans ht.2⟩ x
        rw [space_fderiv_congr $ ev_zero_out hu_sup s hx]
        simp, hdiv s hs.1.le x⟩, hE',
    ⟨_, sqrt_nonneg _, fun s hs ↦ by
        have hcs := mul_nonneg (inv_nonneg.2 hnu.le) hs.1
        have := (memLp_norm_iff (contDiff_spatialSlice hvs hs.1).continuous.aestronglyMeasurable).mp $ by
          simpa [rescale, norm_smul] using
            (hv.integrable (ν⁻¹ * s) hcs).const_mul ‖ν⁻¹‖
        use this, le_sqrt_of_sq_le $ (lpNorm_two_sq_eq_l2Sq this).trans_le ?_
        simpa [rescale, norm_smul, mul_pow, integral_const_mul] using mul_le_mul_of_nonneg_left (hE _ hcs).le $ sq_nonneg ν⁻¹⟩⟩) hu_sup
    fun y ↦ (activatedVelocity_zero_initial _ y).trans (hv0 y).symm
end ComparatorBridge
end NavierStokes
end
