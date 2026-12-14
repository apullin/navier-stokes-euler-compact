import PDE.Evolution.VolterraRegularity
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Parametric extensions and holomorphic regularity

Parameter-window bumps with half-plane and even extensions, complex tubes around real windows,
and the algebra of jointly smooth/holomorphic regular functions (sums, products, averages,
primitives).
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
open scoped BigOperators ContDiff Topology
noncomputable section
namespace NavierStokes
open Filter Function Set Metric Real intervalIntegral
theorem integral_norm_bound {F : Rfn} (hab : a ≤ b)
    (hb : ∀ t ∈ Ioc a b, |F t| ≤ M) : |∫ t in a..b, F t| ≤ M * (b - a) := by
  simpa [abs_of_nonneg, hab] using
    norm_integral_le_of_norm_le_const (f := F) fun t ht ↦ hb t $ uIoc_of_le hab ▸ ht
end NavierStokes
namespace NavierStokes
open Filter Function MeasureTheory Set Real
-- === NavierStokes.MatchingDebtBounds ===
-- === NavierStokes.ParametricRadialExtension ===
namespace ParametricRadialExtension
open Metric SpacetimeGluing
variable {S} {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : Plane → E} (hg : SmOn g $ Ici 0 ×ˢ univ)
structure ParameterWindow S where
  inner : ℝ
  outer : ℝ
  one_lt_inner : 1 < inner
  inner_lt_outer : inner < outer
  outer_subset : Ioo (-outer) outer ⊆ S
namespace ParameterWindow
variable (w : ParameterWindow S) (eta)
theorem inner_pos : 0 < inner w := lt_trans zero_lt_one w.one_lt_inner
def bump : ContDiffBump (0 : ℝ) := ⟨
  inner w,
  outer w,
  inner_pos w,
  inner_lt_outer w⟩
def parameterMap := bump w eta * eta
theorem parameterMap_contDiff : Sm w.parameterMap :=
  w.bump.contDiff.mul contDiff_id
theorem parameterMap_eq {eta} (heta : abs eta ≤ inner w) :
    parameterMap w eta = eta := by
  simp [parameterMap, w.bump.one_of_mem_closedBall $ by simpa]
theorem target_subset : Ioo (-w.inner) w.inner ⊆ S :=
  fun _ h ↦ outer_subset w $ by grind [inner_lt_outer w]
end ParameterWindow
def halfPlaneExtension (p : Plane) :=
  smoothExtension (T := 0)
    (hg.comp (contDiffOn_fst.neg.prodMk contDiffOn_snd) fun _ hz ↦ ⟨by simpa using hz.1, trivial⟩)
    (-p.1, p.2)
theorem halfPlaneExtension_contDiff : Sm $ halfPlaneExtension hg :=
  (smoothExtension_contDiff _).comp $ by fun_prop
theorem halfPlaneExtension_eq {p} (hp : 0 ≤ p.1) :
    halfPlaneExtension hg p = g p := by
  rw [halfPlaneExtension, smoothExtension_eqOn_past _ $ by grind]
  simp
variable (hS : IsOpen S) (hI : uIcc1 ⊆ S)
include hS hI
theorem exists_parameterWindow : Nonempty $ ParameterWindow S := by
  choose δ hd hsub using isCompact_Icc.exists_thickening_subset_open hS hI
  use 1 + δ / 2, 1 + δ, by linarith, by linarith, fun y hy ↦ hsub $ mem_thickening_iff.2
    ⟨-1 ⊔ y ⊓ 1, by simp, by grind [dist_eq]⟩
def parameterWindow :=
  Classical.choice $ exists_parameterWindow hS hI
end ParametricRadialExtension
end NavierStokes
namespace NavierStokes
open Filter Function MeasureTheory Set AxisCoefficientSpace Metric intervalIntegral
-- === NavierStokes.AxisHolomorphic ===
def AxisHolomorphic.parameterTube (J : Window) dl :=
  {z | ∃ x ∈ J.interval, dist z (x : ℂ) < dl}
-- === NavierStokes.ActivationHolomorphic ===
namespace ActivationHolomorphic
open scoped Real
open Complex BoundaryAxisJets ContinuousLinearMap ContinuousMap SmoothParameterIntegral AxisOperators
abbrev CPoint := ℝ × ℂ
abbrev CField := CPoint → ℂ
structure Regular (S : Set ℝ) (Om : Set ℂ) (F : CField) : Prop where
  smooth : SmOn F $ S ×ˢ Om
  holomorphic : ∀ x ∈ S, DifferentiableOn ℂ (fun z ↦ F (x, z)) Om
theorem spec_comp (hS : MapsTo φ S' S) (hF : Regular S Om F) (hg : ContDiff ℝ ∞ φ := by fun_prop) : Regular S' Om fun p ↦ F (φ p.1, p.2) :=
  ⟨hF.smooth.comp (by fun_prop) fun _ ↦ And.imp_left (hS ·), fun _ h ↦ hF.holomorphic _ $ hS h⟩
variable {S Om Om' F G}
theorem reg_param (hg : AnalyticOnNhd ℂ g Om) : Regular S Om (g ·.2) :=
  ⟨(hg.contDiffOn_of_completeSpace.restrict_scalars ℝ).comp contDiffOn_snd fun _ ↦ And.right, fun _ _ ↦ hg.differentiableOn⟩
section
variable (F : CField) (p : CPoint)
def cAverage := ∫ t in 0..1, F (t * p.1, p.2)
def cPrimitive  := ∫ x in 0..p.1, F (x, p.2)
end
section
variable (hF : Regular S Om F)
include hF
theorem Regular.mono (hOm : Om' ⊆ Om) : Regular S Om' F :=
  ⟨hF.smooth.mono $ prod_mono_right hOm, (holomorphic hF · · |>.mono hOm)⟩
theorem Regular.add (hG : Regular S Om G) : Regular S Om fun p ↦ F p + G p :=
  ⟨hF.smooth.add hG.smooth, fun x hx ↦ (holomorphic hF x hx).add $ holomorphic hG x hx⟩
theorem Regular.mul (hG : Regular S Om G) : Regular S Om fun p ↦ F p * G p :=
  ⟨hF.smooth.mul hG.smooth, fun x hx ↦ (holomorphic hF x hx).mul $ holomorphic hG x hx⟩
theorem Regular.pow n : Regular S Om fun p ↦ F p ^ n :=
  ⟨hF.smooth.pow n, (holomorphic hF · · |>.pow n)⟩
variable (hS : IsOpen S) (hOm : IsOpen Om) (hscale : StarConvex ℝ 0 S)
include hS hOm hscale
theorem Regular.average : Regular S Om $ cAverage F := by
  use contDiffOn_intervalIntegral_of_smoothAt (hS.prod hOm) zero_le_one
    fun p hp t ht ↦
      (hF.smooth.contDiffAt $ prod_mem_nhds (hS.mem_nhds $ hscale.smul_mem hp.1 ht.1 ht.2) $ hOm.mem_nhds hp.2).comp
        (p, t) $ by fun_prop
  intro x hx
  exact intervalIntegral_holomorphic hOm (hS.preimage $ by fun_prop)
      (fun t ht ↦ hscale.smul_mem hx ht.1 ht.2) (hF.smooth.comp ((contDiff_snd.mul contDiff_const).prodMk contDiff_fst).contDiffOn
        fun _ ↦ And.symm) fun t ht ↦ holomorphic hF _ $ hscale.smul_mem hx ht.1 ht.2
theorem Regular.primitive : Regular S Om $ cPrimitive F := by
  convert (mk (ofRealCLM.contDiff.comp contDiff_fst).contDiffOn fun x _ ↦ differentiableOn_const (x : ℂ)).mul (average hF hS hOm hscale) using 1
  funext p
  unfold cPrimitive cAverage
  simpa [mul_comm] using (smul_integral_comp_mul_left (fun x ↦ F _) _ (a := 0) (b := 1)).symm
end

def signedSquare (F : CField) (p : CPoint) := F (p.1 ^ 2, p.2)

end ActivationHolomorphic
end NavierStokes
end
