import PDE.JetAlgebra.SmoothFamilies
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.MeanValue

/-!
# Borel extensions and moment repair

Borel-type terms with prescribed jets at a point, bumps with prescribed power moments,
parametric circle rephasing, and jet limits of residuals away from the axis.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Function MeasureTheory Classical Fin Real
open Set hiding pi
open Filter hiding pi
open ProblemStatement
open SmoothCutoffs
-- === NavierStokes.BorelExtension ===
namespace BorelExtension
variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ℝ) (j : ℕ) (v : E) (s : ℝ)
def monomial := (s ^ j / j.factorial) • v
def term := cutoff (b * s) • monomial j v s
theorem iteratedDeriv_term_zero :
    iteratedDeriv k (term b j v) 0 = if k = j then v else 0 := by
  rw [(show GermEq 0 _ (monomial j v) by
      filter_upwards [scaledCutoff_eventually_one_at_zero b] with s hs
      simp_all [term, scaledCutoff]).iteratedDeriv_eq]
  unfold monomial
  rw [iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
  split_ifs
  all_goals simp [Nat.factorial_ne_zero]
end BorelExtension
-- === NavierStokes.LocalizedMomentRepair ===
namespace LocalizedMomentRepair
open Matrix Finset
theorem expSum_zero : ∀ n (a c x : Fin n → ℝ), Injective a → StrictMono x →
    (∀ j, ∑ i, c i * exp (a i * x j) = 0) → c = 0
  | 0, _, c, _, _, _, _ => funext nofun
  | n + 1, a, c, x, ha, hx, hz => by
    let a' j := a (.succ j) - a 0
    let d j := a' j * c j.succ
    let g t := ∑ j, c j * exp ((a j - a 0) * t)
    have hgd t : HasDerivAt g (∑ j, d j * exp (a' j * t)) t := by
      convert! HasDerivAt.fun_sum (fun j _ ↦
        ((hasDerivAt_id t).const_mul $ a j - a 0).exp.const_mul $ c j) using 1
      simp [sum_univ_succ, a', d, mul_comm, mul_assoc]
    choose y hy hy0 using fun j : Fin n ↦ exists_hasDerivAt_eq_zero (hx j.castSucc_lt_succ)
      (HasDerivAt.continuousOn fun t _ ↦ hgd t)
      (by simp_all [g, sub_mul, exp_sub, mul_div_assoc', ← sum_div]) fun t _ ↦ hgd t
    have := expSum_zero n a' d y (fun _ _ h ↦ by grind)
        (fun i k hik ↦ by grind [hx.monotone $ succ_le_castSucc_iff.mpr hik]) hy0
    simp_all [funext_iff, d, a', ha.eq_iff, sub_eq_zero, forall_fin_succ, sum_univ_succ]
variable (l u : ℝ)
def innerLower := (3 * l + u) / 4
def innerUpper := (l + 3 * u) / 4
def bump (t : ℝ) : ℝ :=
  cutoff $ (t - (l + u) / 2) / ((u - l) / 4)
theorem bump_contDiff : Sm $ bump l u :=
  cutoff_contDiff.comp $ by fun_prop
theorem bump_nonneg {l u} t : 0 ≤ bump l u t :=
  cutoffBump.nonneg
section
theorem bump_at_center : bump l u ((l + u) / 2) = 1 :=
  cutoff_one_of_abs_le $ by simp
variable (hlu : l < u)
include hlu
theorem bump_support_subset :
    support (bump l u) ⊆ Icc (innerLower l u) (innerUpper l u) := by
  intro t ht
  have hs := abs_lt.1 $ not_le.1 $ ht ∘ cutoff_zero_of_one_le_abs
  have := sub_pos.2 hlu
  field_simp at hs
  unfold innerLower innerUpper
  grind
variable {l u}
theorem bump_tsupport_subset_open :
    tsupport (bump l u) ⊆ Ioo l u :=
  (closure_minimal (bump_support_subset l u hlu) isClosed_Icc).trans fun t ht ↦ by grind [innerLower, innerUpper]
end
theorem integrable_power_mul_bump {p : ℝ} {l u} (hl : 0 < l) (hlu : l < u) :
    Integrable fun t ↦ t ^ p * bump l u t :=
  (integrableOn_iff_integrable_of_support_subset fun t ht ↦ bump_support_subset l u hlu $ right_ne_zero_of_mul ht).mp $ ContinuousOn.integrableOn_Icc $ by
    have := (bump_contDiff l u).continuous
    fun_prop (disch := grind [innerLower])
variable {n : ℕ} (a l u : Fin n → ℝ)
def matrix : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ∫ t, t ^ a i * bump (l j) (u j) t
variable (d : Fin n → ℝ) (ha : Injective a) (hl : ∀ j, 0 < l j) (hlu : ∀ j, l j < u j) (hsep : ∀ i j, i < j → u i ≤ l j)
include ha hl hlu hsep in
theorem matrix_det_ne_zero : (matrix a l u).det ≠ 0 := by
  intro h
  choose v hv hM using exists_vecMul_eq_zero_iff.2 h
  let P t := ∑ i, v i * t ^ a i
  choose x hx hxr using fun j ↦ show ∃ x ∈ Ioo (l j) $ u j, P x = 0 by
    have hPc : ContinuousOn P $ Icc (l j) (u j) := by fun_prop (disch := grind)
    have hz t ht := image_eq_zero_of_notMem_tsupport $ mt (@bump_tsupport_subset_open _ _ (hlu j) t) ht
    have hb := (bump_contDiff (l j) (u j)).continuous
    choose c hc he using exists_eq_const_mul_setIntegral_of_nonneg (μ := volume) (isConnected_Ioo $ hlu j) measurableSet_Ioo (hPc.mono Ioo_subset_Icc_self) (hb.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ((hPc.mul hb.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self) fun t _ ↦ bump_nonneg t
    use c, hc
    refine (mul_eq_zero.1 $ he.symm.trans ?_).resolve_right ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by simp_all]
    simp_rw [P, sum_mul, mul_assoc, integral_finsetSum _ fun i _ ↦ (integrable_power_mul_bump (hl j) $ hlu j).const_mul _]
    simp_all [integral_const_mul, matrix, vecMul, dotProduct, funext_iff]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact (hb.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_support_subset_isCompact isCompact_Icc $ bump_support_subset _ _ $ hlu j) bump_nonneg $ (bump_at_center _ _).trans_ne one_ne_zero).ne'
  exact hv $ expSum_zero _ _ _ _ ha (fun i j hij ↦ log_lt_log ((hl i).trans (hx i).1) $ by grind) fun j ↦ by simpa [P, rpow_def_of_pos $ (hl j).trans (hx j).1, mul_comm] using hxr j
def coefficients : Fin n → ℝ := (matrix a l u)⁻¹.mulVec d
def repair t :=
  ∑ j, coefficients a l u d j * bump (l j) (u j) t
theorem repair_contDiff : Sm $ repair a l u d := by
  have := bump_contDiff
  unfold Sm repair
  fun_prop
section
variable {a l u d}
include hlu in
theorem repair_tsupport_subset_open :
    tsupport (repair a l u d) ⊆ ⋃ j, Ioo (l j) (u j) :=
  (closure_minimal (fun t ht ↦ let ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero ht
    mem_iUnion.2 ⟨j, bump_support_subset _ _ (hlu j) $ right_ne_zero_of_mul hj⟩) (isCompact_iUnion fun _ ↦ isCompact_Icc).isClosed).trans $ iUnion_mono fun j t ht ↦ by grind [innerLower, innerUpper]
include ha hl hlu hsep in
theorem repair_exact i :
    (∫ t, t ^ a i * repair a l u d t) = d i := by
  simp_rw [repair, mul_sum, mul_left_comm $ _ ^ a i, integral_finsetSum _ fun j _ ↦ (integrable_power_mul_bump (hl j) $ hlu j).const_mul _]
  simp [integral_const_mul]
  simpa [matrix, coefficients, mulVec, dotProduct, mul_comm] using congrFun (MomentRepair.matrix_mul_coefficients _ (matrix_det_ne_zero a l u ha hl hlu hsep) d) i
end
def repairLinearMap : (Fin n → ℝ) →ₗ[ℝ] Rfn where
  toFun := repair a l u
  map_add' d e := by
    ext
    unfold repair coefficients
    simp [mulVec_add, add_mul, sum_add_distrib]
  map_smul' r d := by
    ext
    unfold repair coefficients
    simp [mulVec_smul, mul_sum, mul_assoc]
theorem repair_eq_sum_coordinate :
    repair a l u d = fun t ↦ ∑ j, d j * repair a l u (Pi.single j 1) t := by
  ext
  unfold repair coefficients mulVec dotProduct
  simp [mul_sum, sum_mul, Pi.single_apply]

  rw [sum_comm]
  grind
end LocalizedMomentRepair
-- === NavierStokes.ParametricRephase ===
namespace ParametricRephase
open SmoothLoop SmoothParameterIntegral
variable {E : Type*} (d : E → CircleDensity) (z : E × ℝ)
def familyPhase := phaseMap (d z.1) z.2
def inverseMap :=
  (z.1, (phaseHomeomorph $ d z.1).symm z.2)
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Type*}
def rephaseFamily (d : E → CircleDensity) (f : E × ℝ → V) (z : E × ℝ) :=
  f $ inverseMap d z
variable [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E × ℝ → V}
theorem intervalIntegral_contDiffOn_of_joint {U} (hU : IsOpen U) (hF : SmOn F $ U ×ˢ univ) {a b} (hab : a ≤ b) :
    SmOn (fun p ↦ ∫ t in a..b, F (p, t)) U :=
  contDiffOn_intervalIntegral_of_smoothAt hU hab
    fun _x hx _t _ ↦ hF.contDiffAt $ prod_mem_nhds (hU.mem_nhds hx) univ_mem

end ParametricRephase
-- === NavierStokes.JointResidualLimits ===
namespace JointResidualLimits
open SpacetimeEndpoint
variable {V} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : SpaceTime → V}
variable (f) in
structure OneSidedExtension (x : Space) where
  value : SpaceTime → V
  domain : Set SpaceTime
  isOpen : IsOpen domain
  mem : (1, x) ∈ domain
  smooth : SmOn value domain
  agrees : EqOn value f $ domain ∩ openPast 1
section
variable (f)
def AwayExtensions :=
  ∀ x, x ≠ 0 → Nonempty (OneSidedExtension f x)
def VanishingJointJets :=
  ∀ n, Tendsto (jDeriv n f)
    (𝓝[openPast 1] (1, (0 : Space))) $ 𝓝 0
variable (hext : AwayExtensions f)
def boundaryLimits
    (x : Space) : FormalMultilinearSeries ℝ SpaceTime V := by
  classical
  exact if hx : x = 0 then 0 else
    ftaylorSeries ℝ (choice $ hext x hx).value (1, x)
@[simp] theorem boundaryLimits_zero n :
    boundaryLimits f hext 0 n = 0 := by
  unfold boundaryLimits
  simp
end
theorem boundaryLimits_joint (hzero : VanishingJointJets f)
    (hext : AwayExtensions f) n (x : Space) :
    Tendsto (jDeriv n f) (𝓝[openPast 1] (1, x))
      (𝓝 $ boundaryLimits f hext x n) := by
  by_cases hx : x = 0
  aesop
  unfold boundaryLimits
  simp_all
  let e := choice $ hext x hx
  let e0 := e.isOpen.mem_nhds e.mem
  exact ((e.smooth.contDiffAt e0).continuousAt_iteratedFDeriv $ nat_le_infty n).continuousWithinAt.congr'
    (eventually_nhdsWithin_iff.2 $ eventually_of_mem e0 fun z hz hzp ↦ ((e.agrees.eventuallyEq_of_mem $ (e.isOpen.inter $ openPast_isOpen 1).mem_nhds $ mem_inter hz hzp).iteratedFDeriv ℝ n).eq_of_nhds)
end JointResidualLimits
namespace AxisymmetricResidual
variable (a b c : ℝ)
def pack :=
  a • coordinateVector 0 + b • coordinateVector 1 + c • coordinateVector 2
attribute [local simp] pack coordinateVector
@[simp] theorem pack_zero : pack a b c 0 = a := by
  simp
@[simp] theorem pack_one : pack a b c 1 = b := by
  simp
@[simp] theorem pack_two : pack a b c 2 = c := by
  simp
variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b c : LinR E ℝ)
def packDerivative :=
  a.smulRight (coordinateVector 0) + b.smulRight (coordinateVector 1) +
    c.smulRight (coordinateVector 2)
@[simp] theorem packDerivative_apply v : packDerivative a b c v = pack (a v) (b v) (c v) := rfl
theorem hasFDerivAt_pack {a b c : E → ℝ} {x da db dc}
    (ha : HasFDerivAt a da x) (hb : HasFDerivAt b db x) (hc : HasFDerivAt c dc x) :
    HasFDerivAt (fun y ↦ pack (a y) (b y) $ c y) (packDerivative da db dc) x :=
  ((ha.smul_const _).add $ hb.smul_const _).add $ hc.smul_const _
theorem dd {g : E → ℝ} {x} (hg : ContDiffAt ℝ 2 g x) v : DfAt (rDeriv g · v) x := by
  unfold DfAt
  fun_prop
end AxisymmetricResidual
