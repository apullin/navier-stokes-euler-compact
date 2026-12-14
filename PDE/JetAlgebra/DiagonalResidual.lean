import PDE.JetAlgebra.AnalyticJets
import PDE.Evolution.HeatProfileExtension
import PDE.FourierElliptic.PolarCharts
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Jet rates of residual differences

Spatial restrictions and curl readouts, and finite jet-rate calculus for differences of
Navier–Stokes residuals.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped ContDiff Topology InnerProductSpace
open Filter Function MeasureTheory Set Real ProblemStatement SpatialCurl
-- === NavierStokes.ResidualStability ===
namespace ResidualStability
open ContinuousLinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def spaceRestriction (V) [NormedAddCommGroup V] [NormedSpace ℝ V]
 :=
  (compL ℝ Space SpaceTime V).flip $ inr ℝ ℝ Space
theorem space_fderiv_eq_full
    (hf : DfAt f z) :
    fderiv ℝ (fun y ↦ f (z.1, y)) z.2 = spaceRestriction V (fderiv ℝ f z) :=
  (hf.hasFDerivAt.comp _ $ hasFDerivAt_prodMk_right z.1 z.2).fderiv

abbrev curlReadout := curlLinear.comp (spaceRestriction Space)

theorem spatialCurl_eq_full {z} {f : VelocityField} (hf : DfAt f z) :
    spatialCurl f z = curlReadout (fderiv ℝ f z) :=
  congrArg curlLinear $ space_fderiv_eq_full hf

theorem spatialCurl_sub {z} {A B : VelocityField} (hA : DfAt A z) (hB : DfAt B z) :
    spatialCurl (A - B) z = spatialCurl A z - spatialCurl B z := by
  simp [spatialCurl_eq_full, hA, hB, fderiv_sub hA hB]

def residualDifference (u w : VelocityField) (p r : PressureField) : VelocityField :=
  fun z ↦ navierStokesResidual (fun y ↦ u y + w y) (fun y ↦ p y + r y) z.1 z.2 -
    navierStokesResidual u p z.1 z.2
end ResidualStability
-- === NavierStokes.DiagonalResidual ===
namespace DiagonalResidual
open Finset ResidualStability JetBounds
variable {D V : Type*} {a : Nseq} [NormedAddCommGroup D] [NormedAddCommGroup V] [NormedSpace ℝ D] [NormedSpace ℝ V]

variable (l) (q : D → ℝ) (f : D → V)
def JetRate m (r : ℝ) :=
  ∃ C, 0 ≤ C ∧ ∀ᶠ x in l, ‖iteratedFDeriv ℝ m f x‖ ≤ C * q x ^ r
abbrev FiniteJetRate M (r : ℝ) :=
  ∀ m ≤ M, JetRate l q f m r
section
variable {l q f} {g : D → V}
theorem JetRate.weaken
    (hf : JetRate l q f m r) (hq : ∀ᶠ x in l, 0 < q x ∧ q x ≤ 1) (hsr : s ≤ r) :
    JetRate l q f m s :=
  hf.imp fun _ ⟨h1, h2⟩ ↦ ⟨h1, by filter_upwards [hq, h2] with x hx hbound using le_trans hbound $ mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hx.1 hx.2 hsr) h1⟩
/-- Use one majorant for the finite prefix on a single event. -/
theorem FiniteJetRate.uniform (h : FiniteJetRate l q f M r)
    (hq : ∀ᶠ x in l, 0 ≤ q x) :
    ∃ C ≥ 0, ∀ᶠ x in l, ∀ m ≤ M, ‖jDeriv m f x‖ ≤ C * q x ^ r := by
  choose! A _ hb using h
  obtain ⟨C, hC, h⟩ := finite_prefix_ub A 0 M
  exact ⟨C, hC, by
    filter_upwards [hq, (eventually_all_finite (finite_le_nat M)).2 hb] with x hx hb m hm
    exact (hb m hm).trans (mul_le_mul_of_nonneg_right (h m hm) (rpow_nonneg hx r))⟩
variable {m r} {U : Set D} (hf : JetRate l q f m r)
include hf
theorem JetRate.add (hg : JetRate l q g m r)
    (hU : IsOpen U) (hlU : ∀ᶠ x in l, x ∈ U)
    (hsf : SmOn f U) (hsg : SmOn g U) :
    JetRate l q (fun x ↦ f x + g x) m r :=
  let ⟨A, hA, ha⟩ := hf
  let ⟨B, hB, hb⟩ := hg
  ⟨_, add_nonneg hA hB, by filter_upwards [hlU, ha, hb] with x hx hax hbx using le_trans (add_jet_le (hsf.contDiffAt_open hU hx) $ hsg.contDiffAt_open hU hx) $ by linarith⟩
theorem JetRate.clm {W} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : LinR V W) (hU : IsOpen U) (hlU : ∀ᶠ z in l, z ∈ U) (hs : SmOn f U) :
    JetRate l q (L ∘ f) m r :=
  let ⟨C, hC, hb⟩ := hf
  ⟨‖L‖ * C, by positivity, by filter_upwards [hlU, hb] with x hx h using le_trans (L.norm_iteratedFDeriv_comp_left (hs.contDiffAt_open hU hx) (nat_le_infty m)) $ by rw [mul_assoc]
                                                                                                                                                                     gcongr⟩
theorem JetRate.congr_on (hU : IsOpen U)
    (hlU : ∀ᶠ x in l, x ∈ U) (hfg : EqOn f g U) : JetRate l q g m r :=
  hf.imp fun _ h ↦ ⟨h.1, by filter_upwards [hlU, h.2] with x hx hbound using ((hfg.eventuallyEq_of_mem $ hU.mem_nhds hx).iteratedFDeriv ℝ m).self_of_nhds ▸ hbound⟩
end
section
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter D} {q : D → ℝ}
section
variable {U} {f g : D → E} (hf : FiniteJetRate l q f M r)
include hf
theorem FiniteJetRate.truncate m (hm : m ≤ M := by omega) : FiniteJetRate l q f m r :=
  by grind
theorem finiteRate_weaken (hq : ∀ᶠ x in l, 0 < q x ∧ q x ≤ 1) (hsr : s ≤ r) :
    FiniteJetRate l q f M s :=
  fun _ hm ↦ (hf _ hm).weaken hq hsr
end
section
variable {U} {f g : D → E} (hf : FiniteJetRate l q f M r)
include hf
section
variable (hU : IsOpen U) (hlU : ∀ᶠ x in l, x ∈ U)
include hU hlU
theorem finiteRate_congr_on (hfg : EqOn f g U) : FiniteJetRate l q g M r :=
  fun _ hm ↦ (hf _ hm).congr_on hU hlU hfg
theorem finiteRate_linear (hs : SmOn f U) (L : LinR E F) :
    FiniteJetRate l q (L $ f ·) M r :=
  fun _ hm ↦ (hf _ hm).clm L hU hlU hs
end
theorem finiteRate_add (hg : FiniteJetRate l q g M r)
    (hU : IsOpen U) (hlU : ∀ᶠ x in l, x ∈ U)
    (hsf : SmOn f U) (hsg : SmOn g U) :
    FiniteJetRate l q (fun x ↦ f x + g x) M r :=
  fun m hm ↦ (hf m hm).add (hg m hm) hU hlU hsf hsg
end
variable {f : D → E}
theorem finiteRate_bilinear (hf : FiniteJetRate l q f M r) (hg : FiniteJetRate l q g M s) (hU : IsOpen U) (hlU : ∀ᶠ x in l, x ∈ U) (hq : ∀ᶠ x in l, 0 < q x ∧ q x ≤ 1) (hsf : SmOn f U) (hsg : SmOn g U) (L : E →L[ℝ] LinR F G) :
    FiniteJetRate l q (fun x ↦ L (f x) $ g x) M $ r + s := by
  have hq0 := hq.mono fun _ hx ↦ hx.1.le
  obtain ⟨A, hA, ha⟩ := hf.uniform hq0
  obtain ⟨B, hB, hb⟩ := hg.uniform hq0
  intro m hm
  use ‖L‖ * 2 ^ M * A * B, by positivity
  filter_upwards [hlU, hq, ha, hb] with x hx ⟨hqx, _⟩ hax hbx
  exact le_of_le_of_eq (bilinear_jet_bound_at L (hsf.contDiffAt_open hU hx) (hsg.contDiffAt_open hU hx) hm hax hbx) $ by
    rw [rpow_add hqx]
    ring
theorem FiniteJetRate.fderiv (hf : FiniteJetRate l q f (M + 1) r) :
    FiniteJetRate l q (_root_.fderiv ℝ f) M r :=
  fun j hj ↦ by simpa only [JetRate, norm_iteratedFDeriv_fderiv] using hf (j + 1) (Nat.succ_le_succ hj)
theorem finiteRate_compact
    (hf : Sm f) (hK : IsCompact K)
    (hlK : ∀ᶠ x in l, x ∈ K) M : FiniteJetRate l q f M 0 := by
  choose D hD hb using compact_jet_bound isOpen_univ hf.contDiffOn hK (subset_univ _) M
  exact fun m hm ↦ ⟨D, zero_le_one.trans hD, hlK.mono fun x hx ↦ by simp_all⟩
end
section
open ContinuousLinearMap ResidualRegularity
variable {U : Set SpaceTime} {l : Filter SpaceTime} {q : SpaceTime → ℝ}
theorem residualDifference_jetRate {u w : VelocityField} {p r : PressureField}
    (hU : IsOpen U) (hlU : ∀ᶠ z in l, z ∈ U)
    (hq : ∀ᶠ z in l, 0 < q z ∧ q z ≤ 1)
    (hu : SmOn u U) (hw : SmOn w U)
    (hp : SmOn p U) (hr : SmOn r U)
    m {b n} (hb : 0 ≤ b) (hn : 0 ≤ n)
    (hbg : FiniteJetRate l q u (m + 1) $ -b)
    (hwu : FiniteJetRate l q w (m + 2) $ n + b)
    (hpr : FiniteJetRate l q r (m + 1) $ n + b) :
    JetRate l q (residualDifference u w p r) m n := by
  have d {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : SpaceTime → V} (hf : SmOn f U) {x} (hx : x ∈ U) : DfAt f x :=
    (hf.contDiffAt_open hU hx).diffAt
  let B := spaceRestriction Space
  let T := apply ℝ Space ((1, 0) : SpaceTime)
  let Δ := ∑ i, (apply ℝ Space ((0, coordinateVector i) : SpaceTime)).comp (apply ℝ _ ((0, coordinateVector i) : SpaceTime))
  let G := ∑ i, (apply ℝ ℝ ((0, coordinateVector i) : SpaceTime)).smulRight (coordinateVector i)
  have hDu := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hu).2
  have hDw := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hw).2
  have key (v ρ) (hv : SmOn v U) (hR : SmOn ρ U) y (hy : y ∈ U) :
      navierStokesResidual v ρ y.1 y.2 = T (fderiv ℝ v y) + B (fderiv ℝ v y) (v y) - Δ (fderiv ℝ (fderiv ℝ v) y) + G (fderiv ℝ ρ y) := by
    have e := d (hv.fderiv_of_isOpen hU $ by simp) hy
    erw [navierStokesResidual, show spatialLaplacian v y.1 y.2 = Δ (fderiv ℝ (fderiv ℝ v) y) by
        unfold Δ spatialLaplacian
        simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, apply_apply]
        apply sum_congr rfl
        intro i _
        rw [space_fderiv_congr (show (fun z ↦ spatialDerivative v z.1 z.2 $ coordinateVector i) =ᶠ[𝓝 y] (fderiv ℝ v · (0, coordinateVector i)) by
          filter_upwards [hU.mem_nhds hy] with z hz
          rw [spatialDerivative, space_fderiv_eq_full $ d hv hz]
          rfl)]
        rw [space_fderiv_eq_full $ e.clm_apply $ differentiableAt_const _, fderiv_clm_apply e $ differentiableAt_const _]
        simp [spaceRestriction],
      temporalDerivative, congrArg (· 1) ((d hv hy).hasFDerivAt.comp y.1 $ hasFDerivAt_prodMk_left (𝕜 := ℝ) y.1 y.2).fderiv,
      advection, pressureGradient, spatialDerivative, space_fderiv_eq_full $ d hv hy, space_fderiv_eq_full $ d hR hy]
    unfold B G T spaceRestriction
    simp
  have hDDw := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hDw).2
  have hDr := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hr).2
  have hwn := finiteRate_weaken hwu hq $ le_add_of_nonneg_right hb
  have v := hwn.fderiv.truncate m
  have w0 := hwu.truncate m
  have huv := finiteRate_bilinear hbg.fderiv w0 hU hlU hq hDu hw B
  have hvu := finiteRate_bilinear (hwu.fderiv.truncate m) (hbg.truncate _) hU hlU hq hDw hu B
  have hvv := finiteRate_bilinear v (finiteRate_weaken w0 hq $ add_nonneg hn hb) hU hlU hq hDw hw B
  simp only [neg_add_cancel_comm_assoc, add_neg_cancel_right, add_zero] at *
  refine (finiteRate_congr_on (finiteRate_add (finiteRate_add (finiteRate_add (finiteRate_add (finiteRate_add (finiteRate_linear v hU hlU hDw T) (finiteRate_linear hwn.fderiv.fderiv hU hlU hDDw $ -Δ) hU hlU ?_ ?_) (finiteRate_linear (finiteRate_weaken hpr hq $ le_add_of_nonneg_right hb).fderiv hU hlU hDr G) hU hlU ?_ ?_) huv hU hlU ?_ ?_) hvu hU hlU ?_ ?_) hvv hU hlU ?_ ?_) hU hlU fun y hy ↦ by
    rw [residualDifference, key _ _ (hu.add hw) (hp.add hr) y hy, key u p hu hp y hy, fderiv_fun_add (d hu hy) $ d hw hy, fderiv_fun_add (d hp hy) $ d hr hy, EventuallyEq.fderiv_eq $ eventually_of_mem (hU.mem_nhds hy) fun x hx ↦ fderiv_fun_add (d hu hx) $ d hw hx, fderiv_fun_add (d hDu hy) $ d hDw hy]
    simp only [map_add, add_apply, neg_apply]
    abel) m le_rfl
  all_goals unfold SmOn VelocityField PressureField at *
  all_goals fun_prop
theorem JetRate.spatialCurl
    (hbound : JetRate l q A (m + 1) r) (hU : IsOpen U)
    (hlU : ∀ᶠ z in l, z ∈ U) (hA : SmOn A U) :
    JetRate l q (spatialCurl A) m r := by
  have hD : JetRate l q (fderiv ℝ A) m r := by
    simpa only [JetRate, norm_iteratedFDeriv_fderiv] using hbound
  exact (hD.clm curlReadout hU hlU $ hA.fderiv_of_isOpen hU $ by simp).congr_on hU hlU
      fun y hy ↦ (spatialCurl_eq_full (hA.contDiffAt_open hU hy).diffAt).symm
end
end DiagonalResidual
end NavierStokes
end
