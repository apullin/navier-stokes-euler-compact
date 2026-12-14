import PDE.FourierElliptic.TorusInverse
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Real.Irrational

/-!
# Squared partitions of unity and polar charts

Locally finite squared partitions of unity on lines, grids and dyadic scales, smooth rotated polar
charts on annuli, and phase characters.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
open scoped BigOperators ContDiff Topology InnerProductSpace
noncomputable section
namespace NavierStokes
open Function MeasureTheory AddCircle AxisymmetricFields Filter Set
-- === NavierStokes.SquaredPartition ===
namespace SquaredPartition
open Real
open Finset (mem_univ prod_congr prod_ne_zero_iff)
open Int (cast_add floor_le lt_floor_add_one toNat_of_nonneg)
variable {q x : ℝ}
section
variable (k : ℤ)
section
include k
def translatedBump x := SmoothCutoffs.cutoff $ x - k
theorem translatedBump_smooth : Sm $ translatedBump k :=
  SmoothCutoffs.cutoff_contDiff.comp $ contDiff_id.sub contDiff_const
theorem translatedBump_support :
    support (translatedBump k) = Ioo ((k : ℝ) - 1) ((k : ℝ) + 1) := by
  ext x
  change SmoothCutoffs.cutoffBump (x - k) ≠ 0 ↔ _
  rw [← mem_support, SmoothCutoffs.cutoffBump.support_eq]
  simp [SmoothCutoffs.cutoffBump]
  grind
end
theorem integer_intervals_locallyFinite :
    LocallyFinite fun k : ℤ ↦ Icc ((k : ℝ) - 1) $ (k : ℝ) + 1 :=
  locallyFinite_Icc_of_tendsto (tendsto_atTop_add_const_right _ _ tendsto_intCast_atTop_atTop) (tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 tendsto_id))
theorem squaredBump_locallyFinite :
    LocallyFinite fun k ↦ support (translatedBump k · ^ 2) :=
  integer_intervals_locallyFinite.subset fun k ↦ by simp [translatedBump_support, Ioo_subset_Icc_self]
def denominatorSquared x := ∑ᶠ k : ℤ, translatedBump k x ^ 2
theorem denominatorSquared_pos : 0 < denominatorSquared x := by
  apply finsum_pos (sq_nonneg $ translatedBump · x)
  · refine ⟨⌊x⌋, pow_pos ?_ 2⟩
    apply SmoothCutoffs.cutoffBump.pos_of_mem_ball
    simp only [Metric.mem_ball, dist_eq, SmoothCutoffs.cutoffBump, abs_lt]
    constructor
    linarith [floor_le x]
    linarith [lt_floor_add_one x]
  exact squaredBump_locallyFinite.point_finite x
section
include k
def lineMask x :=
  translatedBump k x / sqrt (denominatorSquared x)
theorem lineMask_smooth : Sm $ lineMask k :=
  (translatedBump_smooth k).div
    ((contDiff_iff_contDiffAt.2 fun x ↦ let ⟨_s, hs⟩ := finsum_eventually_eq_sum squaredBump_locallyFinite x; (ContDiff.sum fun i _ ↦ (translatedBump_smooth i).pow 2).contDiffAt.congr_of_eventuallyEq hs).sqrt fun _ ↦ denominatorSquared_pos.ne')
    $ fun _x ↦ (sqrt_pos.mpr denominatorSquared_pos).ne'
theorem lineMask_support :
    support (lineMask k) = Ioo ((k : ℝ) - 1) ((k : ℝ) + 1) := by
  rw [← translatedBump_support]
  ext x
  simp [lineMask, (sqrt_pos.mpr denominatorSquared_pos).ne']
end
end
theorem lineMask_locallyFinite : LocallyFinite fun k ↦ support $ lineMask k :=
  integer_intervals_locallyFinite.subset fun k ↦ (lineMask_support k).trans_subset Ioo_subset_Icc_self
theorem lineMask_sum_sq : (∑ᶠ k : ℤ, lineMask k x ^ 2) = 1 := by
  simp [lineMask, div_pow, sq_sqrt denominatorSquared_pos.le]
  simp [div_eq_mul_inv]
  rw [← finsum_mul _ _]
  exact mul_inv_cancel₀ denominatorSquared_pos.ne'
theorem lineMask_eq_translate k x :
    lineMask k x = lineMask 0 (x - k) := by
  simp [lineMask, translatedBump, show denominatorSquared (x - k) = denominatorSquared x from (finsum_congr fun j ↦ by simp [translatedBump, sub_sub, add_comm]).trans (finsum_comp_equiv (Equiv.addRight k))]
section
variable (δ : ℝ)
section
variable (k)
def gridMask x := lineMask k $ x / δ
theorem gridMask_smooth : Sm $ gridMask δ k :=
  (lineMask_smooth k).comp $ contDiff_id.div_const δ
end
section
variable (hd : 0 < δ) (k : ℤ)
include hd
theorem gridMask_support :
    support (gridMask δ k) = Ioo (δ * k - δ) (δ * k + δ) := by
  ext x
  change x / δ ∈ support (lineMask k) ↔ _
  rw [lineMask_support]
  simp
  field_simp
theorem gridMask_tsupport :
    tsupport (gridMask δ k) = Icc (δ * k - δ) (δ * k + δ) := by
  rw [tsupport, gridMask_support δ hd, closure_Ioo $ by linarith]
theorem gridMask_compactSupport :
    HasCompactSupport $ gridMask δ k := by
  rw [HasCompactSupport, gridMask_tsupport δ hd]
  exact isCompact_Icc
end
theorem gridMask_locallyFinite :
    LocallyFinite fun k ↦ support $ gridMask δ k := lineMask_locallyFinite.preimage_continuous $ continuous_id.div_const δ
end
section
variable {ι κ X} (hq : 0 < q) (n : ℕ)
section
variable {d : ℕ}
section
variable (δ : ℝ)
section
variable (k : Fin d → ℤ)
def productMask (x : Fin d → ℝ) :=
  ∏ j, gridMask δ (k j) (x j)
theorem productMask_smooth :
    Sm $ productMask δ k := contDiff_prod fun j _ ↦ (gridMask_smooth δ (k j)).comp (contDiff_apply ℝ ℝ j)
end
theorem productMask_locallyFinite :
    LocallyFinite fun k : Fin d → ℤ ↦ support $ productMask δ k := by
  classical
  intro x
  choose V hV hfinite using fun j ↦ (gridMask_locallyFinite δ).preimage_continuous (continuous_apply j) x
  refine ⟨⋂ i, V i, iInter_mem.mpr hV, (Finite.pi' hfinite).subset ?_⟩
  rintro k ⟨y, hy, hyV⟩ j
  exact ⟨y, prod_ne_zero_iff.1 hy j (mem_univ j), mem_iInter.mp hyV j⟩
theorem productMask_tsupport_subset (hd : 0 < δ) (k : Fin d → ℤ) :
    tsupport (productMask δ k) ⊆
      pi univ (fun j ↦ Icc (δ * k j - δ) $ δ * k j + δ) := by
  intro x hx j _
  change x j ∈ Icc _ _
  rw [← gridMask_tsupport δ hd]
  exact tsupport_comp_subset_preimage (gridMask δ (k j)) (f := fun p : Fin d → ℝ ↦ p j) (continuous_apply j)
    (closure_mono (fun y hy ↦ prod_ne_zero_iff.1 hy j (mem_univ j)) hx)
theorem productMask_sum_sq x :
    (∑ᶠ k : Fin d → ℤ, productMask δ k x ^ 2) = 1 := by
  classical
  let F := fun j ↦ ((gridMask_locallyFinite δ).point_finite $ x j).toFinset
  have hF (j : Fin d) : support (gridMask δ · (x j) ^ 2) ⊆ F j := by aesop
  rw [finsum_eq_sum_of_support_subset (productMask δ · x ^ 2) fun k hk ↦ Fintype.mem_piFinset.2 fun j ↦ hF j $ pow_ne_zero 2 $ prod_ne_zero_iff.1 ((pow_ne_zero_iff two_ne_zero).1 hk) j $ mem_univ j]
  simp [productMask, ← Finset.prod_pow]
  rw [← Finset.prod_univ_sum F (fun j k ↦ gridMask δ k (x j) ^ 2)]
  simp_rw [fun j ↦ (finsum_eq_sum_of_support_subset _ (hF j)).symm.trans lineMask_sum_sq]
  simp
end
theorem productMask_eq_rescale δ (k : Fin d → ℤ) x :
    productMask δ k x = productMask 1 0 (δ⁻¹ • x - fun j ↦ (k j : ℝ)) := by
  apply prod_congr rfl
  intro j _
  simp [gridMask, lineMask_eq_translate (k j), div_eq_mul_inv, mul_comm]
end
def logCoordinate q := -log q / log 2
def dyadicProfile q := if 0 < q then lineMask 0 $ logCoordinate q else 0
theorem dyadicProfile_support : support dyadicProfile = Ioo (1 / 2 : ℝ) 2 := by
  ext q
  by_cases hq : 0 < q
  · change (if 0 < q then lineMask 0 $ logCoordinate q else 0) ≠ 0 ↔ _
    rw [ite_eq_left hq, ← mem_support, lineMask_support]
    simpa using (show logCoordinate q ∈ uIoo1 ↔ q ∈ Ioo (1 / 2 : ℝ) 2 by
        have h2 : 0 < log 2 := by positivity
        change (-1 < -log q / log 2 ∧ -log q / log 2 < 1) ↔ 1 / 2 < q ∧ q < 2
        rw [lt_div_iff₀ h2, div_lt_iff₀ h2, ← log_lt_log_iff (by norm_num) hq, ← log_lt_log_iff hq two_pos, one_div, log_inv]
        grind)
  · simp [dyadicProfile]
    grind
theorem dyadicProfile_smooth : Sm dyadicProfile := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : 0 < q
  · exact ((lineMask_smooth 0).contDiffAt.comp q
      $ ((contDiffAt_log.mpr hq.ne').neg).div_const $ log 2).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hq] with y hy
      exact ite_eq_left hy)
  · refine contDiffAt_const.congr_of_eventuallyEq $
      eventually_of_mem (Iio_mem_nhds (by linarith : q < (1 / 2 : ℝ))) fun y hy ↦
        notMem_support.1 (by rw [dyadicProfile_support]
                             grind)
theorem dyadicProfile_tsupport : tsupport dyadicProfile = Icc (1 / 2 : ℝ) 2 := by
  rw [tsupport, dyadicProfile_support, closure_Ioo $ by norm_num]
section
variable (n : ℤ)
def integerQ : ℝ := 2 ^ (-(n : ℝ))
theorem integerQ_pos : 0 < integerQ n := rpow_pos_of_pos (by norm_num) _
theorem log_integerQ : log (integerQ n) = -(n : ℝ) * log 2 :=
  log_rpow (by norm_num) _
end
section
variable (n : ℤ)
def dyadicMask q := dyadicProfile $ q / integerQ n
theorem dyadicMask_eq_line (hq : 0 < q) :
    dyadicMask n q = lineMask n (logCoordinate q) := by
  rw [dyadicMask, dyadicProfile, ite_eq_left (div_pos hq $ integerQ_pos n), lineMask_eq_translate n]
  unfold logCoordinate
  rw [log_div hq.ne' (integerQ_pos n).ne', log_integerQ]
  field_simp
  ring
theorem dyadicMask_support :
    support (dyadicMask n) = Ioo (integerQ n / 2) (2 * integerQ n) := by
  ext q
  change q / integerQ n ∈ support dyadicProfile ↔ _
  rw [dyadicProfile_support]
  simp
  rw [lt_div_iff₀ $ integerQ_pos n, div_lt_iff₀ $ integerQ_pos n]
  ring
theorem dyadicMask_tsupport :
    tsupport (dyadicMask n) = Icc (integerQ n / 2) (2 * integerQ n) := by
  rw [tsupport, dyadicMask_support, closure_Ioo (by linarith [integerQ_pos n] :
    integerQ n / 2 ≠ 2 * integerQ n)]
end
include hq in
theorem dyadicMask_sum_sq : (∑ᶠ n : ℤ, dyadicMask n q ^ 2) = 1 := by
  simp_rw [dyadicMask_eq_line _ hq]
  exact lineMask_sum_sq
theorem dyadicMask_locallyFinite :
    LocallyFinite fun n ↦ support (fun q : Ioi (0 : ℝ) ↦ dyadicMask n q) := by
  simp_rw [show ∀ n (q : Ioi (0 : ℝ)), dyadicMask n q = lineMask n (logCoordinate q) from
    fun n q ↦ dyadicMask_eq_line n q.property]
  exact lineMask_locallyFinite.preimage_continuous (((continuous_subtype_val.log (·.property.ne')).neg).div_const $ log 2)
include hq in
theorem dyadicMask_nat_sum_sq (hq1 : q ≤ 1) :
    (∑ᶠ n : ℕ, dyadicMask (n : ℤ) q ^ 2) = 1 := by
  rw [← finsum_mem_range (f := (dyadicMask · q ^ 2)) Nat.cast_injective, finsum_mem_inter_support_eq' _ _ univ, finsum_mem_univ, dyadicMask_sum_sq hq]
  intro n hn
  simp
  refine ⟨n.toNat, toNat_of_nonneg ?_⟩
  by_contra h
  apply hn
  simp [dyadicMask_eq_line n hq, pow_eq_zero_iff two_ne_zero, ← notMem_support, lineMask_support]
  have hl : 0 ≤ logCoordinate q := div_nonneg (neg_nonneg.mpr $ log_nonpos hq.le hq1) (log_pos one_lt_two).le
  have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
  grind
theorem dyadicMask_add n m q :
    dyadicMask (n + m) q = dyadicMask n (q / integerQ m) := by
  simp [dyadicMask, (show integerQ (n + m) = integerQ n * integerQ m by simp only [integerQ, cast_add, neg_add, rpow_add (by norm_num : (0 : ℝ) < 2)]), div_div, mul_comm]
end
end SquaredPartition
-- === NavierStokes.PartitionedCovariance ===
namespace PartitionedCovariance
open Prod Matrix Real SmoothLoop Finset
section
variable {ι : Type*} (s)
theorem angularMean_sum (f : ι → Rfn)
    (hf : ∀ a ∈ s, Continuous $ f a) :
    angularMean (fun θ ↦ ∑ a ∈ s, f a θ) =
      ∑ a ∈ s, angularMean (f a) := by
  simp [angularMean, intervalIntegral.integral_finsetSum
    (fun a ha ↦ (hf a ha).intervalIntegrable ..), sum_div]
end
end PartitionedCovariance
-- === NavierStokes.PolarCharts ===
namespace PolarCharts
open RadialPullback Real Metric Prod
abbrev Index := Fin 4
variable (j : Index)
section
variable {p : Plane} (hp : 0 < p.1)
def rotate (p : Plane) : Plane :=
  ![(p.1, p.2), (p.2, -p.1), (-p.1, -p.2), (-p.2, p.1)] j
def offset :=
  ![0, Real.pi / 2, Real.pi, Real.pi + Real.pi / 2] j
theorem rotate_contDiff : Sm $ rotate j := by
  unfold rotate Sm
  fin_cases j <;> simp <;> fun_prop
section
variable (p)
theorem rotate_unrotate : rotate j (rotate (-j) p) = p := by
  fin_cases j <;> simp [rotate]
def radius := sqrt $ p.1 ^ 2 + p.2 ^ 2
theorem radius_nonneg : 0 ≤ radius p := sqrt_nonneg _
theorem radius_sq : radius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  sq_sqrt $ by positivity
theorem radius_continuous : Continuous radius := by
  unfold radius
  fun_prop
theorem radius_eq_complex_norm : radius p = ‖(⟨p.1, p.2⟩ : ℂ)‖ := by
  simp [radius, Complex.norm_def, sq]
theorem norm_le_radius : ‖p‖ ≤ radius p := by
  rw [norm_def, norm_eq_abs, norm_eq_abs, radius_eq_complex_norm]
  let z : ℂ := ⟨p.1, p.2⟩
  exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
theorem radius_le_two_norm : radius p ≤ 2 * ‖p‖ := by
  rw [radius_eq_complex_norm, two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans $
    add_le_add (norm_fst_le p) (norm_snd_le p)

end
include hp in
theorem radius_pos_of_fst_pos : 0 < radius p := by
  apply sqrt_pos.2
  positivity
theorem radius_rotate p : radius (rotate j p) = radius p := by
  fin_cases j <;> simp [radius, rotate, add_comm]
def polar (q : Plane) : Plane :=
  (q.1 * cos q.2, q.1 * sin q.2)
theorem polar_contDiff : Sm polar := by
  unfold polar Sm
  fun_prop
theorem polar_add_offset r θ :
    polar (r, θ + offset j) = rotate (-j) (polar (r, θ)) := by
  fin_cases j <;> ext <;>
    simp [polar, offset, rotate, cos_add, sin_add]
def baseChart (p : Plane) : Plane :=
  (radius p, arctan $ p.2 / p.1)
section
variable (p)
def localChart : Plane :=
  ((baseChart $ rotate j p).1, (baseChart $ rotate j p).2 + offset j)
theorem localChart_apply :
    localChart j p = (radius p,
      arctan ((rotate j p).2 / (rotate j p).1) + offset j) := by
  simp [localChart, baseChart, radius_rotate]
end
end
section
variable (a : ℝ)
def annulus (b : ℝ) : Set Plane :=
  closedBall 0 b ∩ {p | a ≤ ‖p‖}
section
variable (j : Index)
def chartDomain : Set Plane :=
  {p | a / 4 < (rotate j p).1}
theorem chartDomain_open : IsOpen $ chartDomain a j :=
  isOpen_lt continuous_const (rotate_contDiff j).continuous.fst
end
end
section
variable {a b : ℝ}
theorem sector_subset_chartDomain (ha : 0 < a) j :
    closedBall 0 b ∩ {p | a / 2 ≤ (rotate j p).1} ⊆ chartDomain a j := by
  grind [chartDomain]
theorem annulus_covered (ha : 0 < a) {p} (hp : p ∈ annulus a b) :
    ∃ j, p ∈ closedBall 0 b ∩ {p | a / 2 ≤ (rotate j p).1} := by
  suffices ∃ j, a ≤ (rotate j p).1 by
    obtain ⟨j, hj⟩ := this
    exact ⟨j, hp.1, (show a / 2 ≤ a by linarith).trans hj⟩
  have h := hp.2
  simp [Prod.norm_def] at h
  simp [Fin.exists_fin_succ, rotate]
  grind
end
def extendedBase (a : ℝ) (p : Plane) : Plane :=
  (sqrt $ positiveRadius (a ^ 2 / 32) $ p.1 ^ 2 + p.2 ^ 2,
    arctan $ p.2 / positiveRadius (a / 8) p.1)
variable {a : ℝ} (ha : 0 < a)
def chart (a : ℝ) (j : Index) (p : Plane) : Plane :=
  ((extendedBase a $ rotate j p).1, (extendedBase a $ rotate j p).2 + offset j)
section
include ha
section
variable (j : Index)
theorem chart_contDiff : Sm $ chart a j :=
  (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).comp $ (((positiveRadius_contDiff _).comp $ (contDiff_fst.pow 2).add $ contDiff_snd.pow 2).sqrt fun _ ↦ (positiveRadius_pos (by positivity) _).ne').prodMk (contDiff_snd.div ((positiveRadius_contDiff _).comp contDiff_fst) fun _ ↦ (positiveRadius_pos (by positivity) _).ne').arctan |>.comp $ rotate_contDiff j
section
variable {p : Plane} (hp : p ∈ chartDomain a j)
include hp
theorem chart_eq_localChart : chart a j p = localChart j p := by
  have extendedBase_eq {p} (hp : a / 4 < p.1) : extendedBase a p = baseChart p := by
    simp [extendedBase, baseChart, radius,
      positiveRadius_eq_self (by positivity) $ show 2 * (a ^ 2 / 32) ≤ p.1 ^ 2 + p.2 ^ 2 by nlinarith,
      positiveRadius_eq_self (by positivity) $ show 2 * (a / 8) ≤ p.1 by linarith]
  simp [chart, extendedBase_eq hp, localChart]
end
end
end
theorem rotate_smul (c : ℝ) p : rotate j (c • p) = c • rotate j p := by
  fin_cases j <;> ext <;> simp [rotate, mul_neg]
section
variable {c : ℝ} (hc : 0 < c) (p : Plane)
include hc
theorem radius_smul : radius (c • p) = c * radius p := by
  simp [radius_eq_complex_norm]
  change ‖Complex.equivRealProdCLM.symm (c • p)‖ = c * ‖Complex.equivRealProdCLM.symm p‖
  simp [abs_of_pos hc]
theorem chartDomain_smul {p : Plane} (hp : p ∈ chartDomain a j) :
    c • p ∈ chartDomain (c * a) j := by
  change c * a / 4 < (rotate j (c • p)).1
  rw [rotate_smul, mul_div_assoc]
  aesop

end
end PolarCharts
-- === NavierStokes.PhysicalGraphBounds ===
namespace PhysicalGraphBounds
open Finset PolarCharts Real ContinuousLinearMap PiLp Metric
open Complex (I exp norm_exp_ofReal_mul_I ofRealCLM)
variable {E : Type*} {a b B : ℝ} {k : ℕ}
def radialProjection : LinR SpaceTime Plane :=
  ((projection 0).comp $ snd ℝ ℝ Space).prod
    $ (projection 1).comp $ snd ℝ ℝ Space
export PolarCharts (annulus)
variable (a b) in
theorem isCompact_annulus : IsCompact $ annulus a b :=
  (isCompact_closedBall 0 b).inter_right $ isClosed_le continuous_const continuous_norm
theorem annulus_axisFree (ha : 0 < a) :
    annulus a b ⊆ {y : Plane | y ≠ 0} := by
  intro y hy hz
  grind [hy.2, norm_zero]
export PhaseJetBounds (compact_jet_bound)
theorem axisFree_open : IsOpen {y : Plane | y ≠ 0} := isClosed_singleton.isOpen_compl
/-- The transverse Cartesian pair, the slow time and axial pair, and the torus coordinates. -/
abbrev CartesianPoint := (Plane × R2) × Plane
section
variable (c : ℝ)
def phaseFactor := (c : ℂ) * I
section
variable (t : ℝ)
def character :=
  exp $ phaseFactor c * (t : ℂ)
end
theorem character_phase_add s t : character c (s + t) = character c s * character c t := by
  simp [character, mul_add, Complex.exp_add]

theorem character_eq_of_mul_eq {a b s t} (h : a * s = b * t) :
    character a s = character b t := by
  simp [character, phaseFactor, mul_right_comm _ I, ← Complex.ofReal_mul, h]

theorem character_smooth : Sm $ character c := (contDiff_const.mul ofRealCLM.contDiff).cexp
theorem character_hasDerivAt t :
    HasDerivAt (character c) (phaseFactor c * character c t) t := by
  convert! (ofRealCLM.hasDerivAt.const_mul $ phaseFactor c).cexp using 1
  simp [character]
  ring

end
theorem comparable_rpow {Q q : ℝ} (hQ : 0 < Q) (hq : 0 < q) (hlo : q / 2 ≤ Q) (hhi : Q ≤ 2 * q) {e : ℝ} :
    Q ^ e ≤ 2 ^ |e| * q ^ e := by
  rw [← div_le_iff₀ (rpow_pos_of_pos hq e), ← div_rpow hQ.le hq.le]
  by_cases he : 0 ≤ e
  · rw [abs_of_nonneg he]
    exact rpow_le_rpow (by positivity) ((div_le_iff₀ hq).2 hhi) he
  rw [abs_of_neg (lt_of_not_ge he), rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
    ← inv_rpow (by norm_num : 0 ≤ (2 : ℝ))]
  exact rpow_le_rpow_of_nonpos (by positivity) (by rw [le_div_iff₀ hq]
                                                   linarith) (le_of_not_ge he)
end PhysicalGraphBounds
end NavierStokes
end
