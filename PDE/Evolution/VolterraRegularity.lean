import PDE.Evolution.RadialPullback
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Conformal

/-!
# Regularity of Volterra primitives

Smoothness of weighted means and regular primitives `ξ ∫₀¹ tᶜ f(tξ) dt`, and holomorphy of
parametric families and integrals.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Filter MeasureTheory Set CompactSmoothFamily Complex Metric Real ContinuousMap intervalIntegral Filter.EventuallyEq
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace VolterraCore
open Nat
section
variable (c : ℕ) (f : ℝ → E) (ξ : ℝ)
def weightedMean := ∫ t in 0..1, t ^ c • f (t * ξ)
def regularPrimitive := ξ • weightedMean c f ξ
end
end VolterraCore
-- === NavierStokes.VolterraRegularity ===
namespace VolterraRegularity
open VolterraCore
variable [CompleteSpace E] {r : ℝ} {f : ℝ → E}
abbrev radialDomain (R : ℝ) : Set ℝ := ball 0 R
section
variable (hr : r ∈ radialDomain R)
include hr
theorem scaled_mem_radialDomain (ht : t ∈ uIcc 0 1) : t * r ∈ radialDomain R := by
  simp_all [uIcc_of_le, abs_of_nonneg]
  nlinarith [abs_nonneg r]
theorem regularPrimitive_hasDerivAt_on c
    (hf : ContinuousOn f $ radialDomain R) :
    ContinuousAt (weightedMean c f) r ∧ HasDerivAt (regularPrimitive c f) (f r - (c : ℝ) • weightedMean c f r) r := by
  choose a haR hra' using exists_lt_mem_ball_of_mem_ball hr
  choose g hg hfg using (⟨fun x ↦ f $ projIcc (-a) a (by grind [pos_of_mem_ball hra']) x, hf.comp_continuous (by fun_prop) fun x ↦ by
    simp
    grind, fun x hx ↦ by simp_all [projIcc_of_mem, abs_lt, le_of_lt]⟩ : ∃ g, _ ∧ EqOn f g (radialDomain a))
  have hev : weightedMean c f =ᶠ[_] weightedMean c g :=
    eventually_of_mem (isOpen_ball.mem_nhds hra') fun _ h ↦ integral_congr fun t ht ↦ congrArg _ $ hfg $ scaled_mem_radialDomain h ht
  have hw : Continuous $ weightedMean c g :=
    continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  use hw.continuousAt.congr_of_eventuallyEq hev
  rw [hfg hra', eq_of_nhds hev]
  refine (hasDerivAt_of_hasDerivAt_of_ne' (x := 0) ?_ ?_ (hg.sub $ continuous_const.smul hw).continuousAt r).congr_of_eventuallyEq $ smul EventuallyEq.rfl hev
  intro ξ hxi
  have hI ξ : ξ ^ c • regularPrimitive c g ξ = ∫ s in 0..ξ, s ^ c • g s := by
    unfold regularPrimitive weightedMean
    simpa [mul_pow, smul_smul, ← intervalIntegral.integral_smul, mul_comm, mul_left_comm] using smul_integral_comp_mul_right (a := 0) (b := 1) (fun s ↦ s ^ c • g s) ξ
  convert! (((hasDerivAt_pow c ξ).fun_inv $ pow_ne_zero c hxi).fun_smul
    (((continuous_pow c).fun_smul hg).integral_hasStrictDerivAt 0 ξ).hasDerivAt).congr_of_eventuallyEq (by
      filter_upwards [eventually_ne_nhds hxi] with x hx
      rw [← hI, inv_smul_smul₀ $ pow_ne_zero c hx]) using 1
  simp [← hI, regularPrimitive, smul_smul, show -(c * ξ ^ (c - 1)) / (ξ ^ c) ^ 2 * (ξ ^ c * ξ) = -c by
    cases c
    all_goals simp [pow_succ]
    field_simp
    ring, sub_eq_add_neg, hxi]
  all_goals fun_prop
end
theorem scaled_mem_open : ∀ r ∈ Ioo (-R) R, ∀ t ∈ Icc (0 : ℝ) 1, t * r ∈ Ioo (-R) R := by
  simp
  intros
  constructor
  all_goals nlinarith
theorem regularPrimitive_contDiffOn_succ {n : ℕ} c
    (hf : ContDiffOn ℝ n f $ radialDomain R) :
    ContDiffOn ℝ (n + 1) (regularPrimitive c f) (radialDomain R) := by
  induction n generalizing c f
  all_goals refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_ball).2 ⟨fun r hr ↦ (regularPrimitive_hasDerivAt_on hr c hf.continuousOn).2.differentiableAt.differentiableWithinAt, by simp,
      (hf.sub $ contDiffOn_const.smul ?_).congr fun r hr ↦ (regularPrimitive_hasDerivAt_on hr c hf.continuousOn).2.deriv⟩
  exact contDiffOn_zero.2 fun r hr ↦ (regularPrimitive_hasDerivAt_on hr c hf.continuousOn).1.continuousWithinAt
  rename_i n ih
  choose hd _ hf' using (contDiffOn_succ_iff_deriv_of_isOpen isOpen_ball).1 $ by simpa using hf
  apply ((hf.sub $ ih (c + 1) hf').const_smul (c + 1 : ℝ)⁻¹).congr
  intro r hr
  have := integral_smul_deriv_eq_deriv_smul (fun t _ ↦ hasDerivAt_pow (c + 1) t)
    (fun t ht ↦ (hd.differentiableAt_open isOpen_ball $ scaled_mem_radialDomain hr ht).hasDerivAt.scomp t $ hasDerivAt_mul_const r)
    (Continuous.intervalIntegrable ?_ _ _) $ (continuousOn_const.smul $ hf'.continuousOn.comp ?_ fun _ ↦ scaled_mem_radialDomain hr).intervalIntegrable
  simp_all [regularPrimitive, weightedMean, ← intervalIntegral.integral_smul, smul_comm r, mul_smul, c.cast_add_one_ne_zero]
  all_goals fun_prop

theorem radialDomain_subset_Icc : radialDomain R ⊆ Icc (-R) R := by
  simp [ball_eq_Ioo, Ioo_subset_Icc_self]

end VolterraRegularity
end
-- === NavierStokes.BoundaryAxisJets ===
namespace BoundaryAxisJets
open EvenRadialDescent
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
section
variable {U : Set ℂ} (hU : IsOpen U) {G : ℂ × ℝ → B} {V : Set ℝ} (hV : IsOpen V)
include hU hV
theorem holoFamily (hKV : K ⊆ V) (hG : SmOn G $ U ×ˢ V) [CompactSpace K] (hhol : ∀ r ∈ K, DifferentiableOn ℂ (fun z ↦ G (z, r)) U) :
    DifferentiableOn ℂ (family K G) U := fun z hz ↦ by
  have hn := hU.mem_nhds hz
  have hF := ((contDiffOn_family_of_joint hU hV hKV hG).contDiffAt hn).diffAt
  refine (differentiableAt_complex_iff_differentiableAt_real.2 ⟨hF, ?_⟩).differentiableWithinAt
  ext x
  have := DFunLike.congr_fun $ ((evalCLM ℝ x).hasFDerivAt.comp z hF.hasFDerivAt).unique
    $ (((hhol x x.2).differentiableAt hn).congr_of_eventuallyEq $ by
      filter_upwards [hn] with w hw using family_apply_of_joint hKV hG.continuousOn hw x).hasFDerivAt.restrictScalars ℝ
  simp_all
theorem intervalIntegral_holomorphic (hKV : Icc 0 1 ⊆ V) (hGV : SmOn G $ U ×ˢ V)
    (hhol : ∀ t ∈ Icc 0 1, DifferentiableOn ℂ (fun z ↦ G (z, t)) U) :
    DifferentiableOn ℂ (fun z ↦ ∫ t in 0..1, G (z, t)) U :=
  ((LinearMap.mkContinuous
    { toFun (f : C(_, B)) := ∫ t in 0..1, f (projIcc 0 1 zero_le_one t)
      map_add' f g := by
        apply intervalIntegral.integral_add
        all_goals
          apply Continuous.intervalIntegrable
          fun_prop
      map_smul' c f := integral_smul c _ } 1 fun f ↦
    (norm_integral_le_of_norm_le_const fun t _ ↦ norm_coe_le_norm f _).trans_eq $ by simp).differentiable.comp_differentiableOn $
    holoFamily hU hV hKV hGV hhol).congr fun z hz ↦
    integral_congr fun t ht ↦ by simp_all [uIcc_of_le, projIcc_of_mem, family_apply_of_joint hKV hGV.continuousOn]
end
def complexPartial (F : ℝ × ℂ → B) (p : ℝ × ℂ) :=
  deriv (fun z ↦ F (p.1, z)) p.2
variable [CompleteSpace B] {I U} (hI : IsOpen I) (hU : IsOpen U)
    {F : ℝ × ℂ → B} (hF : SmOn F $ I ×ˢ U)
    (hhol : ∀ r ∈ I, DifferentiableOn ℂ (fun z ↦ F (r, z)) U)
include hI hU hF hhol
theorem radialPartial_holomorphic {r} (hr : r ∈ I) : DifferentiableOn ℂ (fun z ↦ radialPartial F (r, z)) U := by
  have hnear : ∀ᶠ t in 𝓝[≠] 0, r + t ∈ I := nhdsWithin_le_nhds $ (continuous_const_add r).continuousAt.preimage_mem_nhds $ hI.mem_nhds $ by simpa
  refine ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 ?_).differentiableOn (hnear.mono fun t ht ↦ ((hhol (r + t) ht).sub $ hhol r hr).const_smul t⁻¹) hU
  intro K hKU hK
  have := isCompact_iff_compactSpace.1 hK
  have hd := ((contDiffOn_family_of_joint hI hU hKU hF).contDiffAt_open hI hr).diffAt.hasDerivAt
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, ← tendstoUniformlyOn_univ]
  refine (((tendstoUniformly_congr ?_).1 $ tendsto_iff_tendstoUniformly.1 hd.tendsto_slope_zero).tendstoUniformlyOn.congr_right fun w _ ↦ (((evalCLM ℝ w).hasFDerivAt.comp_hasDerivAt r hd).congr_of_eventuallyEq $ eventually_of_mem (hI.mem_nhds hr) fun s hs ↦ (family_apply_of_joint hKU hF.continuousOn hs w).symm).deriv.symm)
  filter_upwards [hnear] with t ht
  simp_all [family_apply_of_joint hKU hF.continuousOn]
theorem complexPartial_contDiffOn : SmOn (complexPartial F) (I ×ˢ U) :=
  ((hF.fderiv_of_isOpen (hI.prod hU) le_rfl).clm_apply $ contDiffOn_const (c := (0, 1))).congr fun ⟨r, z⟩ hq ↦ by
    simpa [complexPartial] using DFunLike.congr_fun ((((hhol r hq.1).differentiableAt_open hU hq.2).hasFDerivAt.restrictScalars ℝ).unique $ (hF.contDiffAt $ (hI.prod hU).mem_nhds hq).diffAt.hasFDerivAt.comp z $ hasFDerivAt_prodMk_right r z) 1
end BoundaryAxisJets
end NavierStokes
end
