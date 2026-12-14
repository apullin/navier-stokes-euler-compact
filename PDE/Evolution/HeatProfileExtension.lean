import PDE.JetAlgebra.AnalyticJets

/-!
# Heat-profile extensions and moment corrections

Smooth extension of radial heat profiles past the origin with uniform jet bounds, Leibniz jets of
products, and compactly supported bump corrections with invertible moment matrices.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Filter Function MeasureTheory Set Metric RadialHeatProfile Real SmoothParameterIntegral SpacetimeGluing

-- === NavierStokes.HeatProfileExtension ===
namespace HeatProfileExtension
variable {z}
theorem neg_profile_smooth (ha : 1 < a) :
    SmOn (fun z : R2 ↦ profile a $ -z.1) $ past 0 :=
  (profile_contDiffOn ha).comp contDiff_fst.neg.contDiffOn fun _ hw ↦ by simpa using hw.1
def extension a z :=
  if ha : 1 < a then smoothExtension (neg_profile_smooth ha) (-z, 0) else profile a z
theorem extension_contDiff (ha : 1 < a) : Sm $ extension a := by
  unfold extension
  simpa [ha, comp_def] using (smoothExtension_contDiff $ neg_profile_smooth ha).comp $ contDiff_neg.prodMk contDiff_const
theorem extension_eq_profile a (hz : 0 ≤ z) : extension a z = profile a z := by
  unfold extension
  split_ifs with ha
  simpa using smoothExtension_eqOn_past (neg_profile_smooth ha) (x := (-z, 0)) ⟨by simpa, trivial⟩
  rfl
theorem exists_leftBound a n :
    ∃ C, 0 ≤ C ∧ (1 < a → ∀ z ≤ 0, ‖iteratedDeriv n (extension a) z‖ ≤ C) := by
  by_cases ha : 1 < a
  choose C hC using isCompact_Icc.exists_bound_of_continuousOn
    ((extension_contDiff ha).continuous_iteratedDeriv n $ nat_le_infty n).continuousOn
  use abs C, abs_nonneg _
  intro _ z hz
  by_cases h1 : -1 ≤ z
  linarith [hC z ⟨h1, hz⟩, le_abs_self C]
  simp [(show extension a =ᶠ[𝓝 z] 0 by
    filter_upwards [Iio_mem_nhds $ lt_of_not_ge h1] with y (hy : y < -1)
    exact (dite_eq_left ha).trans $ smoothExtension_zero_from _ (by linarith) 0).iteratedDeriv_eq]
  aesop
def derivativeBound a n :=
  (Classical.choose $ exists_leftBound a n) ⊔
    |(Gamma a)⁻¹ * derivativeCoeff a n| * Gamma (a + n)
def scaledProfile a X ν := extension a $ 2 * ν / X
theorem scaledProfile_eq_profile {a X ν} (hX : 0 < X) (hnu : 0 ≤ ν) :
    scaledProfile a X ν = profile a (2 * ν / X) :=
  extension_eq_profile a $ by positivity
variable {a : ℝ} (ha : 1 < a)
include ha
theorem extension_zero : extension a 0 = 1 :=
  extension_eq_profile a le_rfl ▸ profile_zero ha
theorem iteratedDeriv_extension_eq_profileJet n (hz : 0 ≤ z) :
    iteratedDeriv n (extension a) z = profileJet a n z := by
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) ((extension_contDiff ha).of_le $ nat_le_infty n).contDiffAt hz,
    iteratedDerivWithin_congr (s := Ici 0) (fun _ ↦ extension_eq_profile a) hz, iteratedDerivWithin_profile ha n hz]
theorem extension_derivative_bound n z :
    ‖iteratedDeriv n (extension a) z‖ ≤ derivativeBound a n := by
  rcases le_total 0 z with hz | hz
  exact le_max_of_le_right $ iteratedDeriv_extension_eq_profileJet ha n hz ▸ iteratedDerivWithin_profile ha n hz ▸ profile_derivative_bound ha n hz
  exact le_max_of_le_left $ (exists_leftBound a n).choose_spec.2 ha z hz
end HeatProfileExtension

-- === NavierStokes.ParametricHeatTail ===
namespace ParametricHeatTail
def jetProduct (a b : Nseq) : Nseq
  | 0 => a 0 * b 0
  | n + 1 => jetProduct (a $ · + 1) b n +
      jetProduct a (b $ · + 1) n
theorem jetProduct_bound (hX : 1 ≤ X)
    (ha : ∀ i, |a i| ≤ A i / X) (hb : ∀ i, |b i| ≤ B i / X) n :
    |jetProduct a b n| ≤ jetProduct A B n / X := by
  induction n generalizing a b A B
  all_goals simp only [jetProduct, add_div]
  apply le_trans $ norm_mul_le_of_le (α := ℝ) (ha 0) $ hb 0
  convert le_mul_of_one_le_right (mul_nonneg (le_trans (abs_nonneg _) $ ha 0) $ le_trans (abs_nonneg _) $ hb 0) hX using 1
  field_simp
  rename_i ih
  exact norm_add_le_of_le (E := ℝ) (ih (ha $ · + 1) hb) $ ih ha (hb $ · + 1)
variable {a b : ℕ → Rfn}
theorem jetProduct_hasDerivAt
    (ha : ∀ i, HasDerivAt (a i) (a (i + 1) ν) ν)
    (hb : ∀ i, HasDerivAt (b i) (b (i + 1) ν) ν) n :
    HasDerivAt (fun u ↦ jetProduct (a · u) (b · u) n)
      (jetProduct (a · ν) (b · ν) $ n + 1) ν := by
  induction n generalizing a b
  exact (ha 0).mul $ hb 0
  rename_i ih
  exact (ih (ha $ · + 1) hb).add $ ih ha (hb $ · + 1)
theorem jetProduct_continuousOn
    (ha : ∀ i, ContinuousOn (a i) s) (hb : ∀ i, ContinuousOn (b i) s) n :
    ContinuousOn (fun x ↦ jetProduct (a · x) (b · x) n) s := by
  induction n generalizing a b
  exact (ha 0).mul $ hb 0
  rename_i ih
  exact (ih (ha $ · + 1) hb).add $ ih ha (hb $ · + 1)
end ParametricHeatTail

-- === NavierStokes.TerminalCompensation ===
namespace TerminalCompensation
open Finset LocalizedMomentRepair Matrix
variable {n}
abbrev Coeff := R3
section
variable (a b : ℝ)
abbrev cellStep (n : ℕ) := (b - a) / (2 * n + 1)
abbrev cellLower (j : Fin n) := a + (2 * j + 1) * cellStep a b n
abbrev cellUpper (j : Fin n) := a + (2 * j + 2) * cellStep a b n
variable {a b}
theorem cell_positive (ha : 0 < a) (hab : a < b) (j : Fin n) : 0 < cellLower a b j := by positivity
variable (hab : a < b) (j : Fin n)
include hab
theorem cell_lower_lt_upper : cellLower a b j < cellUpper a b j := by
  unfold cellLower cellUpper
  gcongr
  norm_num
theorem cellUpper_lt : cellUpper a b j < b := by
  have : (j : ℝ) + 1 ≤ n := mod_cast j.isLt
  field_simp
  nlinarith
theorem cell_separated (i j : Fin n) (hij : i < j) : cellUpper a b i ≤ cellLower a b j := by
  have : (i : ℝ) + 1 ≤ j := mod_cast hij
  nlinarith [show 0 < cellStep a b n by positivity]
theorem cell_union_subset :
    ⋃ j : Fin n, Ioo (cellLower a b j) (cellUpper a b j) ⊆ Ioo a b :=
  iUnion_subset fun j ↦ Ioo_subset_Ioo (le_add_of_nonneg_right $ by positivity) (cellUpper_lt hab j).le
end
structure Patch where
  left : ℝ
  right : ℝ
  left_pos : 0 < left
  ordered : left < right
open Patch
variable (P : Patch)
def Patch.mid := (left P + right P) / 2
def Patch.leftHalf : Patch :=
  ⟨left P, mid P, left_pos P, left_lt_add_div_two.2 $ ordered P⟩
def Patch.rightHalf : Patch :=
  ⟨mid P, right P, P.left_pos.trans $ left_lt_add_div_two.2 P.ordered,
    add_div_two_lt_right.2 P.ordered⟩
variable (j : Fin n)
def lower := cellLower P.left P.right j
def upper := cellUpper P.left P.right j
theorem lower_gt_left : left P < lower P j := lt_add_of_pos_right _ $ by
  have := ordered P
  positivity
theorem lower_lt_upper : lower P j < upper P j := cell_lower_lt_upper P.ordered j
theorem upper_lt_right : upper P j < right P := cellUpper_lt P.ordered j
def bump := LocalizedMomentRepair.bump (lower P j) $ upper P j
@[fun_prop] theorem bump_contDiff : ContDiff ℝ ∞ $ bump P j := LocalizedMomentRepair.bump_contDiff _ _
theorem bump_tsupport : tsupport (bump P j) ⊆ Ioo (lower P j) (upper P j) :=
  bump_tsupport_subset_open $ lower_lt_upper P j
theorem bump_support_patch : support (bump P j) ⊆ Icc P.left P.right :=
  subset_trans (subset_tsupport _) $ subset_trans (bump_tsupport P j) $ subset_trans Ioo_subset_Icc_self $ Icc_subset_Icc (lower_gt_left P j).le (upper_lt_right P j).le
theorem intervals_separated (i j : Fin n) (hij : i < j) : upper P i ≤ lower P j :=
  cell_separated P.ordered i j hij
section
variable (s : ℝ) (c : Fin n → ℝ)
def correction x := ∑ j, c j * bump P j x
theorem correction_contDiff : Sm $ correction P c := by
  unfold Sm correction
  fun_prop
theorem correction_tsupport : tsupport (correction P c) ⊆ Ioo P.left P.right :=
  subset_trans (closure_mono $ support_sum _ _) $ le_trans (closure_biUnion _ _).le $ iUnion₂_subset fun j _ ↦ subset_trans tsupport_mul_subset_right $ subset_trans (bump_tsupport P j) $ Ioo_subset_Ioo (lower_gt_left P j).le (upper_lt_right P j).le
theorem correction_support : support (correction P c) ⊆ Icc P.left P.right :=
  subset_trans (subset_tsupport _) $ subset_trans (correction_tsupport P c) Ioo_subset_Icc_self
theorem weighted_integrable {g} (hg : Continuous g) (hs : support g ⊆ Icc P.left P.right) :
    Integrable fun x ↦ x ^ s * g x :=
  (integrableOn_iff_integrable_of_support_subset $ subset_trans (support_mul_subset_right _ _) hs).mp $
    ((continuousOn_id.rpow_const fun _ hx ↦ .inl $ ne_of_gt $ lt_of_lt_of_le P.left_pos hx.1).mul hg.continuousOn).integrableOn_Icc
def squareMoment (j : Fin n) := ∫ x, x ^ s * bump P j x ^ 2
theorem weighted_correction_integrable : Integrable fun x ↦ x ^ s * correction P c x :=
  weighted_integrable P s (correction_contDiff P c).continuous $ correction_support P c
theorem weighted_correction_sq_integrable : Integrable fun x ↦ x ^ s * correction P c x ^ 2 :=
  weighted_integrable P s ((correction_contDiff P c).continuous.pow 2) fun _ hx ↦
    correction_support P c $ by simp_all
theorem correction_square_moment :
    ∫ x, x ^ s * correction P c x ^ 2 = ∑ j, c j ^ 2 * squareMoment P s j := by
  have h x : correction P c x ^ 2 = ∑ j, c j ^ 2 * bump P j x ^ 2 := by
    rw [correction, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ ↦ (sum_eq_single i (fun j _ hji ↦ ?_) $ by simp).trans $ by ring
    by_contra hne
    simp at hne
    rcases lt_or_gt_of_ne hji with h | h
    all_goals grind [intervals_separated P _ _ h, bump_tsupport P i $ subset_tsupport _ hne.1.2, bump_tsupport P j $ subset_tsupport _ hne.2.2]
  simp_rw [h, mul_sum, mul_left_comm $ _ ^ s]
  rw [integral_finsetSum]
  simp [integral_const_mul, squareMoment]
  exact fun j _ ↦ (weighted_integrable P s ((bump_contDiff P j).continuous.pow 2) fun _ hx ↦ bump_support_patch P j $ by simp_all).const_mul _
section
variable (a : Fin n → ℝ)
def momentMatrix := matrix a (lower P) $ upper P
variable (ha : Injective a)
include ha
theorem momentMatrix_det_ne_zero : (momentMatrix P a).det ≠ 0 :=
  matrix_det_ne_zero a _ _ ha (lt_trans P.left_pos $ lower_gt_left P ·) (lower_lt_upper P) $ intervals_separated P
def matrixEquiv : EquivR (Fin n → ℝ) $ Fin n → ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := (momentMatrix P a).mulVec
      invFun := (momentMatrix P a)⁻¹.mulVec
      map_add' := mulVec_add _
      map_smul' := mulVec_smul _
      left_inv _ := by simp [momentMatrix_det_ne_zero, ha]
      right_inv _ := by simp [momentMatrix_det_ne_zero, ha] }
theorem matrixEquiv_apply c i :
    matrixEquiv P a ha c i = ∫ x, x ^ a i * correction P c x := by
  simp_rw [correction, mul_sum, mul_comm $ c _, ← mul_assoc]
  rw [integral_finsetSum _ fun j _ ↦ (weighted_integrable P _ (bump_contDiff P j).continuous $ bump_support_patch P j).mul_const _]
  simp [integral_mul_const]
  rfl
end
theorem correction_iteratedDeriv k x :
    iteratedDeriv k (correction P c) x = ∑ j, c j * iteratedDeriv k (bump P j) x := by
  unfold correction
  simp [iteratedDeriv_fun_sum fun i _ ↦ contDiffAt_infty.1 (contDiff_const.mul $ bump_contDiff P i).contDiffAt k]
theorem correction_derivative_bound k :
    ∃ C, 0 ≤ C ∧ ∀ (c : Fin n → ℝ) x,
      |iteratedDeriv k (correction P c) x| ≤ C * norm c := by
  choose C hC hbound using fun j ↦ smooth_compact_derivative_bound (bump_contDiff P j)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc $ bump_support_patch P j) k
  use ∑ j, C j, sum_nonneg fun j _ ↦ hC j
  intro c x
  rw [correction_iteratedDeriv, mul_comm, mul_sum]
  exact norm_sum_le_of_le _ fun j _ ↦ norm_mul_le_of_le (norm_le_pi_norm c j) $ hbound j x
end
end TerminalCompensation
