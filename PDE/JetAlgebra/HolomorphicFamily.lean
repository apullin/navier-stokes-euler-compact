import PDE.JetAlgebra.FlatCutoff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Analysis.PSeries

/-!
# Cauchy estimates and holomorphic families

Cauchy-integral derivatives as continuous linear maps, Gevrey/analytic double-sequence weights
with Leibniz convolution bounds, Banach spaces of compatible weighted jet families, smooth
dependence of holomorphic disk families on parameters, and Cauchy estimates on tubes.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Filter Function MeasureTheory Set Metric
-- === NavierStokes.CauchyRestriction ===
namespace CauchyRestriction
open Complex Real intervalIntegral ContinuousMap
abbrev Disk (c : ℂ) r := ↥(closedBall c r)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
section
variable (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ) (δ θ : ℝ)
def sample :
    C(Disk c ρ, Disk c σ) where
  toFun z := ⟨z.1 + circleMap 0 (σ - ρ) θ, mem_closedBall.2 $ by
    grw [dist_triangle _ z.1 c, mem_closedBall.1 z.2]
    simp [abs_of_pos, hgap]⟩
  continuous_toFun := by fun_prop
def weight := I / circleMap 0 δ θ
variable (f : C(Disk c σ, E))
def integrand θ :=
  weight (σ - ρ) θ • f.comp (sample c hgap θ)
attribute [local simp] integrand weight
theorem continuous_integrand : Continuous $ integrand c hgap f := by
  apply continuous_of_continuous_uncurry
  simp [sample]
  fun_prop (disch := grind [circleMap_ne_center])
def cauchyMap :=
  (2 * π * I)⁻¹ • ∫ θ in 0..(2 * π), integrand c hgap f θ
def derivativeCLM
 :=
  ({ toFun := cauchyMap c hgap
     map_add' f g := by
       simp (disch := exact (continuous_integrand c hgap _).intervalIntegrable ..) only [cauchyMap, ← smul_add, ← intervalIntegral.integral_add]
       simp
     map_smul' a f := by
       simp [cauchyMap, smul_comm a, ← intervalIntegral.integral_smul] } :
       C(Disk c σ, E) →ₗ[ℂ] C(Disk c ρ, E)).mkContinuous
    (σ - ρ)⁻¹ fun f ↦ by
      apply le_of_eq_of_le (norm_smul _ _)
      grw [norm_integral_le_of_norm_le_const fun θ _ ↦ show _ ≤ (σ - ρ)⁻¹ * norm f by
            rw [norm_le _ $ by positivity]
            intro z
            simpa [norm_smul, abs_of_pos, hgap] using f.norm_coe_le_norm _]
      simp
      field_simp
      rfl
end
variable [CompleteSpace E] (c)
theorem derivativeCLM_apply_of_eq {ρ σ} (hgap : ρ < σ) (f : C(Disk c σ, E)) F
    (hF : DiffContOnCl ℂ F $ ball c σ)
    (hvalues : ∀ w, f w = F w) z :
    derivativeCLM c hgap f z = deriv F z := by
  rw [← inv_smul_smul₀ two_pi_I_ne_zero $ deriv F z, ← (hF.mono $ ball_subset_ball' $ by linarith [mem_closedBall.1 z.2]).deriv_eq_smul_circleIntegral $ sub_pos.mpr hgap]
  refine congrArg _ $ ((evalCLM ℂ z).intervalIntegral_comp_comm $ (continuous_integrand c hgap f).intervalIntegrable (μ := volume) _ _).symm.trans $ integral_congr ?_
  intro θ _
  simp [integrand, sample, circleMap, smul_smul, weight]
  grind
end CauchyRestriction
-- === NavierStokes.AxisWeightEstimates ===
namespace AxisWeightEstimates
open Finset Nat
section
variable (ε : ℝ) (n m : ℕ)
def weight :=
  (1 / 20) ^ n * ε⁻¹ ^ m * m.factorial * (n + m).choose m /
    ((n + 1) ^ 2 * (m + 1) ^ 2)
abbrev squareDecay := 1 / (n + 1 : ℝ) ^ 2
def productWeightSum :=
  ∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
    m.choose kl.1 * weight ε ij.1 kl.1 * weight ε ij.2 kl.2
def shiftedProductWeightSum :=
  ∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
    m.choose kl.1 * weight ε (ij.1 + 1) kl.1 * weight ε ij.2 kl.2
end
variable {ε : ℝ} (he : 0 < ε)
theorem squareDecay_convolution_le :
    (∑ ij ∈ antidiagonal n, squareDecay ij.1 * squareDecay ij.2) ≤ 8 * squareDecay n := by
  calc _ ≤ ∑ ij ∈ antidiagonal n, 2 * squareDecay n * (squareDecay ij.1 + squareDecay ij.2) := sum_le_sum fun ij hij ↦ by
        simp [← mem_antidiagonal.1 hij]
        field_simp
        nlinarith [sq_nonneg $ (ij.1 : ℝ) - ij.2, ij.1.cast_nonneg (α := ℝ)]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_antidiagonal_swap (f := fun ij ↦ squareDecay ij.2)]
      simp only [Prod.snd_swap, sum_antidiagonal_eq_sum_range_succ_mk]
      nlinarith [show 0 < squareDecay n by positivity, show ∑ i ∈ range (n + 1), squareDecay i ≤ 2 by simpa [add_comm, ← Ico_add_one_left_eq_Ioo, sum_Ico_eq_sum_range] using sum_Ioo_inv_sq_le (α := ℝ) 0 (n + 2)]
section
variable (n m : ℕ)
include he
theorem weight_pos : 0 < weight ε n m := by
  have := choose_pos (le_add_left m n)
  unfold weight
  positivity
theorem weight_radial_shift :
    weight ε n m ≤ 80 * weight ε (n + 1) m := by
  rw [show weight ε n m = 80 * weight ε _ m * ((n + 2) ^ 2 / (4 * (n + 1) * (n + m + 1))) by
    unfold weight
    rw [add_right_comm n 1 m, cast_choose ℝ le_add_self, cast_choose ℝ $ le_trans le_add_self le_self_add, Nat.sub_add_comm le_add_self, Nat.add_sub_cancel, factorial_succ, factorial_succ]
    push_cast
    field_simp
    ring]
  exact mul_le_of_le_one_right (by
    unfold weight
    positivity) $ div_le_one_of_le₀ (by nlinarith) $ by positivity
theorem productWeightSum_le :
    productWeightSum ε n m ≤ 64 * weight ε n m := by
  have := weight_pos he n m
  rw [show 64 * weight ε n m = weight ε n m / (squareDecay n * squareDecay m) * (8 * squareDecay n * (8 * squareDecay m)) by
    field_simp
    ring]
  grw [← squareDecay_convolution_le, ← squareDecay_convolution_le, sum_mul_sum]
  simp only [mul_sum]
  apply sum_le_sum
  intro ⟨i, j⟩ hij
  apply sum_le_sum
  intro ⟨k, l⟩ hkl
  simp at hij hkl
  subst_vars
  have hv := single_le_sum (fun p _ ↦ zero_le $ (i + k).choose p.1 * (j + l).choose p.2) $ show (k, l) ∈ antidiagonal (k + l) by simp
  rw [← add_choose_eq, add_add_add_comm i k j l] at hv
  unfold weight squareDecay
  grw [← choose_mul_factorial_mul_factorial $ le_add_right k l, Nat.add_sub_cancel_left, ← hv]
  push_cast
  apply le_of_eq
  field_simp
  ring
end
def jetProduct (f g : ℕ → Nseq) (n m : ℕ) :=
  ∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
    m.choose kl.1 * f ij.1 kl.1 * g ij.2 kl.2
def radialDivisor (r n : ℕ) := (n + 1 : ℝ) * (n + r)
theorem radialDivisor_pos (hr : 1 ≤ r) n : 0 < radialDivisor r n := by
  unfold radialDivisor
  positivity
end AxisWeightEstimates
-- === NavierStokes.AxisCoefficientSpace ===
namespace AxisCoefficientSpace
open AxisWeightEstimates BoundedContinuousFunction intervalIntegral
structure Window where
  (left right : ℝ)
  nondegenerate : left < right
variable (I : Window) (w : ℕ → Nseq)
def Window.interval := Icc I.left I.right
def Window.project : ℝ → I.interval :=
  projIcc I.left I.right I.nondegenerate.le
open Window (interval project)
abbrev RawJets := (ℕ × ℕ) × interval I →ᵇ ℝ
section
variable {I} (A B : RawJets I) (c : ℝ) (n m : ℕ) (x : ℝ)
def jet :=
  w n m * A ((n, m), project I x)
theorem continuous_jet :
    Continuous $ jet w A n m := by
  unfold jet project
  fun_prop
@[simp] theorem jet_add :
    jet w (A + B) n m x = jet w A n m x + jet w B n m x :=
  mul_add ..
@[simp] theorem jet_sub :
    jet w (A - B) n m x = jet w A n m x - jet w B n m x :=
  mul_sub ..
@[simp] theorem jet_smul :
    jet w (c • A) n m x = c * jet w A n m x :=
  mul_left_comm ..
def Compatible :=
  ∀ n m x, x ∈ interval I →
    jet w A n m x = jet w A n m I.left +
      ∫ t in I.left..x, jet w A n (m + 1) t
end
abbrev CoefficientSpace : Submodule ℝ (RawJets I) where
  carrier := {A | Compatible w A}
  zero_mem' := by unfold Compatible jet; simp
  add_mem' hA hB n m x hx := by
    simp (disch := exact (continuous_jet ..).intervalIntegrable ..) [hA n m x hx, hB n m x hx]
    ring
  smul_mem' c _ hA n m x hx := by
    simp [hA n m x hx]
    ring
attribute [local simp] jet project
instance coefficientSpace_complete :
    CompleteSpace $ CoefficientSpace I w :=
  (show IsClosed {A | Compatible w A} by
      simp [Compatible, ofPred_forall]
      repeat refine isClosed_iInter fun _ ↦ ?_
      apply isClosed_eq
      all_goals fun_prop).completeSpace_coe
section
variable {I w} (A : CoefficientSpace I w) (n m : ℕ)
def coefficient : Rfn :=
  jet w A.1 n 0
theorem hasDerivWithinAt_jet {x} (hx : x ∈ interval I) :
    HasDerivWithinAt (jet w A.1 n m) (jet w A.1 n (m + 1) x) I.interval x := (((continuous_jet ..).integral_hasStrictDerivAt I.left x).hasDerivAt.const_add _).hasDerivWithinAt.congr_of_mem (A.2 n m) hx
theorem iteratedDerivWithin_coefficient {x} (hx : x ∈ interval I) :
    iteratedDerivWithin m (coefficient A n) I.interval x = jet w A.1 n m x := by
  induction m generalizing x
  unfold coefficient
  simp
  expose_names
  rw [iteratedDerivWithin_succ, derivWithin_congr @h $ h hx, (hasDerivWithinAt_jet A n _ hx).derivWithin $ uniqueDiffOn_Icc I.nondegenerate x hx]
end
section
variable {I w}
theorem normalized_derivative (hw : ∀ n m, w n m ≠ 0) {A : CoefficientSpace I w} {n m} {x : interval I} :
    iteratedDerivWithin m (coefficient A n) I.interval x / w n m =
      A.1 ((n, m), x) := by
  simp [iteratedDerivWithin_coefficient A n m x.2, projIcc_of_mem _ x.2, hw]
  rfl
variable (hw : ∀ n m, 0 < w n m) (J : ℕ → ℕ → Rfn) (hcont : ∀ n m, ContinuousOn (J n m) I.interval)
include hw
theorem norm_le_iff_derivative_bound (A : CoefficientSpace I w) {C} (hC : 0 ≤ C) :
    norm A ≤ C ↔ ∀ n m (x : interval I),
      |iteratedDerivWithin m (coefficient A n) I.interval x| / w n m ≤ C := by
  simp [norm_le hC, ← normalized_derivative (ne_of_gt $ hw · ·), abs_of_pos, hw]
variable (hderiv : ∀ n m x, x ∈ interval I → HasDerivWithinAt (J n m) (J n (m + 1) x) I.interval x) (C : ℝ) (hbound : ∀ n m x, x ∈ interval I → |J n m x| ≤ C * w n m)
def ofJetFamily : CoefficientSpace I w :=
  let A : RawJets I := ofNormedAddCommGroup
    (fun p ↦ J p.1.1 p.1.2 p.2 / w p.1.1 p.1.2)
    (continuous_prod_of_discrete_left.mpr
      fun p ↦ (hcont p.1 p.2).domRestrict.div_const $ w p.1 p.2) C
    fun x ↦ by simpa [abs_of_pos, div_le_iff₀, hw] using hbound _ _ _ x.2.2
⟨A, 
    fun n m x hx ↦ by
        have hsub : Icc I.left x ⊆ _ := Icc_subset_Icc_right hx.2
        have hj {n m x} (hx : x ∈ interval I) : jet w A n m x = J n m x := by
          simp [A, projIcc_of_mem _ hx]
          grind
        rw [hj hx, hj ⟨le_rfl, le_of_lt I.nondegenerate⟩, integral_congr fun y hy ↦ hj $ hsub $ uIcc_of_le hx.1 ▸ hy, integral_eq_sub_of_hasDerivAt_of_le hx.1 ((hcont n m).mono hsub) (fun y hy ↦ (hderiv n m y $ hsub $ Ioo_subset_Icc_self hy).hasDerivAt $ Icc_mem_nhds hy.1 $ lt_of_lt_of_le hy.2 hx.2) $ ContinuousOn.intervalIntegrable_of_Icc hx.1 $ (hcont n $ m + 1).mono hsub]
        ring⟩
theorem jet_ofJetFamily
    n m {x} (hx : x ∈ interval I) :
    jet w (ofJetFamily hw J hcont hderiv C hbound).1 n m x = J n m x := by
  simp [ofJetFamily, projIcc_of_mem _ hx]
  grind
theorem norm_ofJetFamily_le :
    ‖ofJetFamily hw J hcont hderiv C hbound‖ ≤ C :=
  norm_ofNormedAddCommGroup_le _ (nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) $ hbound 0 0 _ ⟨le_rfl, le_of_lt I.nondegenerate⟩) $ hw 0 0) fun x ↦ by simpa [abs_of_pos, div_le_iff₀, hw] using hbound _ _ _ x.2.2
end
abbrev AxisSpace ε :=
  CoefficientSpace I $ weight ε
end AxisCoefficientSpace
-- === NavierStokes.HolomorphicFamily ===
namespace HolomorphicFamily
open CompactSmoothFamily Complex CauchyRestriction Real intervalIntegral
variable {S E} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem contDiffOn_of_disk_family [CompleteSpace E] c {σ} (hsig : 0 < σ)
    {V : ℝ → C(Disk c σ, E)} {F : ℝ → ℂ → E}
    (hV : SmOn V S) (hF : ∀ r ∈ S, DifferentiableOn ℂ (F r) $ ball c σ)
    (hvalues : ∀ r ∈ S, ∀ z, V r z = F r z) :
    SmOn (fun p ↦ F p.1 p.2) $ S ×ˢ ball c σ := by
  let ker (p : ℂ × ℝ) := circleMap 0 σ p.2 * I * (circleMap c σ p.2 - p.1)⁻¹
  have hker : SmOn ker $ ball c σ ×ˢ univ := by
    have := contDiff_circleMap
    unfold SmOn
    fun_prop (disch := grind [circleMap_ne_mem_ball])
  refine (((((LinearMap.mk₂ ℝ (fun k f ↦ ∫ θ in 0..(2 * π), k (projIcc 0 _ two_pi_pos.le θ) • f ⟨circleMap c σ θ, circleMap_mem_closedBall c hsig.le θ⟩)
    ?_ ?_ ?_ ?_).mkContinuous₂ _ fun k f ↦
    le_of_le_of_eq (norm_integral_le_of_norm_le_const fun θ _ ↦ by grw [norm_smul, k.norm_coe_le_norm, f.norm_coe_le_norm]) (mul_rotate ..).symm).contDiff.comp_contDiffOn $ (contDiffOn_family_of_joint isOpen_ball isOpen_univ (subset_univ _) hker).comp contDiffOn_snd mapsTo_snd_prod).clm_apply $ hV.comp contDiffOn_fst mapsTo_fst_prod).const_smul (2 * π * I)⁻¹).congr fun ⟨r, z⟩ ⟨hr, hz⟩ ↦ ?_
  rotate_left 4
  rw [← (DiffContOnCl.mk_ball (hF r hr) $ continuousOn_iff_continuous_domRestrict.mpr $ by
    convert! (V r).continuous using 1
    grind).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz]
  congr 1
  apply integral_congr
  intro θ hth
  rw [uIcc_of_le two_pi_pos.le] at hth
  simp [projIcc_of_mem _ hth, family_apply_of_joint _ hker.continuousOn hz ⟨θ, hth⟩, hvalues r hr, ker]
  all_goals
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) [add_smul, mul_smul, smul_comm _ (_ : ℝ)]
end HolomorphicFamily
-- === NavierStokes.AnalyticCoefficientBounds ===
namespace AnalyticCoefficientBounds
open Complex AxisCoefficientSpace AxisWeightEstimates Window
def closedTube (I : Window) ρ :=
  {z | ∃ x ∈ interval I, dist z (x : ℂ) ≤ ρ}
structure UnitHolomorphic (I : Window) ρ (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f $ closedTube I ρ
  norm_le_one : ∀ z ∈ closedTube I ρ, ‖f z‖ ≤ 1
def radiusLoss q := ∑' m : ℕ, (m + 1 : ℝ) ^ 2 * q ^ m
def degreeZeroJet (f : ℂ → ℂ) n m (x : ℝ) :=
  if n = 0 then (iteratedDeriv m f x).re else 0
def realPartSup (F : ℂ → ℂ) K :=
  sSup $ (fun z ↦ (F z).re) '' K
variable {I : Window} {ε ρ f} (hf : UnitHolomorphic I ρ f) (heq3 : 0 < ε) (her : ε < ρ)
include hf heq3 her
theorem UnitHolomorphic.degreeZeroJet_hasDerivWithinAt
    (hx : x ∈ interval I) :
    HasDerivWithinAt (degreeZeroJet f n m) (degreeZeroJet f n (m + 1) x) I.interval x := by
  unfold degreeZeroJet
  split_ifs
  simpa [iteratedDeriv_succ, ← iteratedDeriv_eq_iterate] using ((hf.analytic x ⟨x, hx, by
    simp
    linarith⟩).iterated_deriv m).differentiableAt.hasDerivAt.real_of_complex.hasDerivWithinAt
  exact hasDerivWithinAt_const ..
def UnitHolomorphic.toAxisSpace : AxisSpace I ε :=
  ofJetFamily (weight_pos heq3)
    (degreeZeroJet f) (fun n m _ hx ↦ (hf.degreeZeroJet_hasDerivWithinAt heq3 her hx).continuousWithinAt)
    (fun n m _ hx ↦ hf.degreeZeroJet_hasDerivWithinAt heq3 her hx)
    (radiusLoss $ ε / ρ)
    fun n m x hx ↦ by
      have hr := lt_trans heq3 her
      unfold degreeZeroJet
      split_ifs
      subst_vars
      have hn : ‖ε / ρ‖ < 1 := by simp [abs_of_pos, div_lt_one, *]
      have := weight_pos heq3 0 m
      grw [abs_re_le_norm, norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr (hf.analytic.differentiableOn.mono fun _ hz ↦ ⟨x, hx, closure_ball_subset_closedBall hz⟩).diffContOnCl fun z hz ↦ hf.norm_le_one z ⟨x, hx, sphere_subset_closedBall hz⟩, radiusLoss, ← (show Summable fun m : ℕ ↦ (m + 1 : ℝ) ^ 2 * (ε / ρ) ^ m by
          convert! ((summable_pow_mul_geometric_of_norm_lt_one 2 hn).add $ (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left 2).add $ summable_geometric_of_norm_lt_one hn using 1
          grind).le_tsum m fun _ _ ↦ by positivity]
      simp [weight, div_pow]
      field_simp
      rfl
      unfold radiusLoss weight
      simp
      positivity
theorem UnitHolomorphic.coefficient_toAxisSpace n {x} (hx : x ∈ interval I) :
    coefficient (hf.toAxisSpace heq3 her) n x =
      if n = 0 then (f x).re else 0 :=
  jet_ofJetFamily (hx := hx) ..
end AnalyticCoefficientBounds
namespace EvenRadialDescent
open Real ContinuousLinearMap intervalIntegral SmoothParameterIntegral
section
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem deriv_zero_of_even_germ {f : ℝ → E}
    (h : GermEq 0 (fun x ↦ f (-x)) f) : deriv f 0 = 0 := by
  simpa [neg_eq_iff_add_eq_zero, ← two_smul ℝ] using (deriv_comp_neg f 0).symm.trans h.deriv_eq

section
variable (F : ℝ × P → E) (p : ℝ × P)
def radialPartial :=
  deriv (fun r ↦ F (r, p.2)) p.1
def reduceFamily :=
  (1 / 2 : ℝ) • ∫ t in 0..1, radialPartial (radialPartial F) (t * p.1, p.2)
end
section
variable {I : Set ℝ} (hI : IsOpen I) {F : ℝ × P → E} {z : P}
include hI
theorem reduceFamily_even_on
    (hsc : ∀ r ∈ I, ∀ t ∈ Icc 0 1, t * r ∈ I)
    (he : ∀ r ∈ I, F (-r, z) = F (r, z))
    {r} (hr : r ∈ I) : reduceFamily F (-r, z) = reduceFamily F (r, z) := by
  unfold reduceFamily
  congr 1
  apply integral_congr
  intro t ht
  have := iteratedDeriv_comp_neg 2 (fun x ↦ F (x, z)) (t * r)
  rw [EventuallyEq.iteratedDeriv_eq 2 $ eventually_of_mem (hI.mem_nhds $ hsc r hr t $ by simpa using ht) he] at this
  simp_all [iteratedDeriv_succ, radialPartial]
theorem reduceFamily_identity_on [CompleteSpace E] (h0 : 0 ∈ I) (hc : I.OrdConnected)
    (hf : SmOn (fun r ↦ F (r, z)) I) (he : ∀ r ∈ I, F (-r, z) = F (r, z))
    {r} (hr : r ∈ I) : (2 * r) • reduceFamily F (r, z) = radialPartial F (r, z) := by
  have huIcc := hc.uIcc_subset h0 hr
  have h1 := hf.deriv_of_isOpen hI SpacetimeGluing.infty_add_one_le
  rw [reduceFamily, smul_smul, mul_right_comm, mul_one_div_cancel two_ne_zero, one_mul]
  apply (smul_integral_comp_mul_right (deriv $ deriv fun r ↦ F (r, z)) r).trans
  rw [zero_mul, one_mul, integral_deriv_eq_sub (fun x hx ↦ (h1.contDiffAt_open hI $ huIcc hx).diffAt) ((h1.continuousOn_deriv_of_isOpen hI $ by simp).mono huIcc).intervalIntegrable]
  exact sub_eq_self.2 $ deriv_zero_of_even_germ $ eventually_of_mem (hI.mem_nhds h0) he
end
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
theorem radialPartial_contDiffOn {I U} (hI : IsOpen I) (hU : IsOpen U)
    {F : ℝ × P → E} (hF : SmOn F $ I ×ˢ U) : SmOn (radialPartial F) $ I ×ˢ U := fun p hp ↦
  ((((hF.contDiffAt_open (hI.prod hU) hp).comp _ $ by fun_prop).fderiv
    contDiffAt_fst $ by simp).clm_apply contDiffAt_const).contDiffWithinAt
theorem reduceFamily_contDiffOn [ProperSpace P] {I U}
    (hI : IsOpen I) (hU : IsOpen U) (hsc : ∀ r ∈ I, ∀ t ∈ Icc 0 1, t * r ∈ I)
    {F : ℝ × P → E} (hF : SmOn F $ I ×ˢ U) : SmOn (reduceFamily F) $ I ×ˢ U :=
  .const_smul _ $ contDiffOn_intervalIntegral_of_smoothAt (hI.prod hU) zero_le_one
    fun p hp t ht ↦ ((radialPartial_contDiffOn hI hU $ radialPartial_contDiffOn hI hU hF).contDiffAt_open (hI.prod hU) (x := (t * p.1, p.2)) ⟨hsc p.1 hp.1 t ht, hp.2⟩).comp
      (p, t) $ by fun_prop
end
variable {P : Type} {E : Type u}

def descend (F : ℝ × P → E) (q : ℝ × P) := F (sqrt q.1, q.2)

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem descend_smoothOn {F : ℝ × P → E} (hF : Sm F)
    (he : ∀ p r, F (-r,p) = F (r,p)) :
    SmOn (descend F) $ Ici 0 ×ˢ univ := contDiffOn_infty.mpr fun n ↦ by
  have hc : Continuous fun z : ℝ × P ↦ (sqrt z.1, z.2) := by fun_prop
  induction n generalizing E
  exact contDiffOn_zero.mpr (hF.continuous.comp hc).continuousOn
  expose_names
  let G q := (fst ℝ ℝ P).smulRight (reduceFamily F q) + (fderiv ℝ (fun x ↦ F (q.1, x)) q.2).comp (snd ℝ ℝ P)
  have hg : ContDiff ℝ ∞ G := by
    have := contDiffOn_univ.mp $ univ_prod_univ ▸ reduceFamily_contDiffOn isOpen_univ isOpen_univ (by simp) hF.contDiffOn
    fun_prop
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn $ (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ).2 ⟨by simp, _, h hg fun p r ↦ by
      ext
      all_goals simp [G, reduceFamily_even_on isOpen_univ (by simp) (fun r _ ↦ he p r) trivial, he], fun q _ ↦ ?_⟩
  have hpos {z} (hz : 0 < z.1) :
      HasFDerivAt (descend F) (descend G z) z := by
    have hD := (hF.diff (sqrt z.1, z.2)).hasFDerivAt
    apply (hD.comp z $ ((hasDerivAt_sqrt hz.ne').comp_hasFDerivAt z hasFDerivAt_fst).prodMk hasFDerivAt_snd).congr_fderiv
    ext
    all_goals
      unfold descend G
      simp
    rw [← inv_smul_smul₀ (mul_pos two_pos $ sqrt_pos.2 hz).ne' (reduceFamily F _), (reduceFamily_identity_on isOpen_univ trivial ordConnected_univ
        (hF.comp $ by fun_prop).contDiffOn (fun s _ ↦ he z.2 s) trivial).trans
          (hD.comp_hasDerivAt _ (hasFDerivAt_prodMk_left _ _).hasDerivAt).deriv, ← map_smul]
    simp
    exact (DFunLike.congr_fun (hD.comp _ $ hasFDerivAt_prodMk_right _ _).fderiv _).symm
  simpa [closure_prod_eq, descend] using hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun z hz ↦ (hpos hz.1).differentiableAt.differentiableWithinAt)
    ((convex_Ioi 0).prod convex_univ) (isOpen_Ioi.prod isOpen_univ)
    (fun _ _ ↦ (hF.continuous.comp hc).continuousWithinAt)
    $ (hg.continuous.comp hc).continuousWithinAt.tendsto.congr' $ by
      filter_upwards [self_mem_nhdsWithin] with z hz using (hpos hz.1).fderiv.symm

end EvenRadialDescent
end NavierStokes
end
