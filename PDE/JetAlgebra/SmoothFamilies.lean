import PDE.Evolution.NavierStokesOperators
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
# Smooth parameter families, cutoffs and parametric integrals

Smoothness of `p ↦ F(p, ·)` into continuous functions on compacts, diagonal doubling scales,
smooth bump and cutoff functions with compact-support jet bounds, circle densities and smooth
rephasing, Taylor expansions of parametric set and interval integrals, smooth extension to a
closed past from jet limits, the spatial curl, and coordinate partial derivatives.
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
-- === NavierStokes.CompactSmoothFamily ===
namespace CompactSmoothFamily
open Metric Asymptotics ContinuousMap
universe u
variable {P Z E : Type u} [NormedAddCommGroup Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
def family (K : Set Z) (F : P × Z → E) (p : P) : C(K, E) :=
  if h : Continuous (fun z : K ↦ F (p, z)) then ⟨_, h⟩ else 0
theorem family_apply {K : Set Z} {F : P × Z → E} {p}
    (hp : Continuous fun z : K ↦ F (p, z)) z :
    family K F p z = F (p, z) := by
  simp [family, hp]
variable [NormedAddCommGroup P] {U : Set P} {K : Set Z}
theorem slice_continuous {F : P × Z → E}
    (hF : ContinuousOn F $ U ×ˢ K) {p} (hp : p ∈ U) :
    Continuous fun z : K ↦ F (p, z) :=
  hF.comp_continuous (by fun_prop) fun z ↦ mk_mem_prod hp z.2
theorem continuousOn_family [CompactSpace K] {F : P × Z → E}
    (hF : ContinuousOn F $ U ×ˢ K) : ContinuousOn (family K F) U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_of_continuous_uncurry
  convert! (hF.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val) fun z ↦ mk_mem_prod z.1.2 z.2.2) using 1
  funext z
  exact family_apply (slice_continuous hF z.1.2) z.2
variable [NormedSpace ℝ P] [NormedSpace ℝ Z] {K : Set Z}
theorem contDiffOn_family_of_joint [CompactSpace K] {U V} (hU : IsOpen U) (hV : IsOpen V) (hK : K ⊆ V) {F : P × Z → E} (hF : SmOn F $ U ×ˢ V) :
    SmOn (family K F) U := by
  apply contDiffOn_infty.2
  intro n
  have hc := hF.continuousOn.mono $ prod_mono_right hK
  induction n generalizing E
  exact contDiffOn_zero.mpr $ continuousOn_family hc
  rename_i ih _ _
  push_cast
  have hdata := (contDiffOn_infty_iff_fderiv_of_isOpen $ hU.prod hV).mp hF
  have hD := hdata.2.clm_comp $ contDiffOn_const (c := .inl ℝ P Z)
  have hG := hD.continuousOn.mono $ prod_mono_right hK
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn]
  exists nofun, _, (ih hD hG).continuousLinearMap_comp ((LinearMap.mk₂ ℝ (fun g v ↦ ContinuousMap.mk (fun z ↦ g z v) $ by fun_prop) (by aesop) (by aesop) (by aesop) (by aesop)).mkContinuous₂ 1 fun g v ↦ (norm_le _ $ by positivity).2 fun z ↦ (g z).le_of_opNorm_le (by simpa using g.norm_coe_le_norm z) v)
  intro p hp
  apply HasFDerivAt.hasFDerivWithinAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε he
  choose δ hd hdmem using Metric.eventually_nhds_iff.mp $ (hU.eventually_mem hp).and $ by simpa [dist_eq_norm] using tendsto_nhds.mp ((continuousOn_family hG).continuousAt_open hU hp) ε he
  filter_upwards [ball_mem_nhds _ hd] with v hv
  have hv' : p + v ∈ ball p δ := by simp_all
  apply (norm_le _ $ by positivity).mpr
  intro z
  unfold family
  simpa [slice_continuous hc (hdmem hv').1, slice_continuous hc hp]
 using (convex_ball p δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (fun q hq' ↦ ((hdata.1.differentiableAt_open (hU.prod hV) $ mk_mem_prod (hdmem hq').1 $ hK z.2).hasFDerivAt.comp q $ hasFDerivAt_prodMk_left _ _).hasFDerivWithinAt) (fun q hq' ↦ by simpa [family, slice_continuous hG (hdmem hq').1] using (norm_coe_le_norm _ z).trans (hdmem hq').2.le) (mem_ball_self hd) hv'
theorem family_apply_of_joint {U V} (hK : K ⊆ V) {F : P × Z → E} (hF : ContinuousOn F $ U ×ˢ V) {p} (hp : p ∈ U) z : family K F p z = F (p, z) :=
  family_apply (slice_continuous (hF.mono $ prod_mono_right hK) hp) z
end CompactSmoothFamily
-- === NavierStokes.DiagonalScale ===
namespace DiagonalScale
def doublingEnvelope (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 1 $ b 0
  | n + 1 => max (b $ n + 1) $ 2 * doublingEnvelope b n
theorem exists_diagonal_scales (C : ℕ → Nseq) (g : Nseq)
    (hg : ∀ j, 1 ≤ j → 0 < g j) B :
    ∃ a : ℕ → ℕ,
      B ≤ a 0 ∧
      (∀ j, 0 < a j) ∧
      (∀ j, 2 * a j ≤ a (j + 1)) ∧
      StrictMono a ∧
      (∀ j, 1 ≤ j → ∀ m, m ≤ j + 2 → ∀ q,
        0 < q → q ≤ 1 / (a j : ℝ) →
          |C j m * q ^ (g j / 2)| ≤ (1 / 2) ^ j) := by
  choose b hb using fun j ↦ (show ∀ᶠ n : ℕ in atTop, 1 ≤ j → ∀ m ≤ j + 2, ∀ q > 0, q ≤ 1 / (n : ℝ) → _ by
      apply eventually_imp_distrib_left.2
      intro hj
      have := hg j hj
      choose δ hd hbound using mem_nhdsGT_iff_exists_Ioo_subset.1 ((finite_Iic $ j + 2).eventually_all.2 fun i _ ↦ (show Tendsto (|C j i * · ^ (g j / 2)|) _ (𝓝 0) by simpa [zero_rpow (div_pos this two_pos).ne'] using ((continuousAt_rpow_const 0 (g j / 2) $ .inr $ by positivity).tendsto.const_mul _).abs.mono_left nhdsWithin_le_nhds).eventually $ gt_mem_nhds $ pow_pos one_half_pos j)
      filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually $ gt_mem_nhds hd.out] with n hn m hm q hq hqa
      exact (hbound ⟨hq, hqa.trans_lt hn⟩ m hm).le).exists_forall_of_atTop
  exists doublingEnvelope (b · + B + 1), by grind [doublingEnvelope], (fun j ↦ by induction j <;> grind [doublingEnvelope]), fun _ ↦ le_max_right _ _, strictMono_nat_of_lt_succ $ by grind [doublingEnvelope]
  intro j
  apply hb j
  cases j <;> simp [doublingEnvelope] <;> omega
end DiagonalScale
-- === NavierStokes.GraphCalculus ===
def GraphCalculus.radialSpeed (d r : ℝ) := d * r ^ (d - 1)
-- === NavierStokes.MomentRepair ===
theorem MomentRepair.matrix_mul_coefficients {ι} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (hB : B.det ≠ 0)
    d : B.mulVec (B⁻¹.mulVec d) = d := by
  simp_all
-- === NavierStokes.PhaseCalculus ===
/-- Cylindrical radius, rescaled time, and axial position, in that order. -/
abbrev SlowPoint := ℝ × R2
abbrev MeanPoint := SlowPoint × R2
abbrev WavePoint := MeanPoint × ℝ

-- === NavierStokes.ResidualRegularity ===
namespace ResidualRegularity
attribute [local simp] navierStokesResidual temporalDerivative advection spatialLaplacian pressureGradient
variable {u : VelocityField} {p : PressureField} {z : SpaceTime} {times : Set ℝ} {s : Set SpaceTime} {V} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : SpaceTime → V} {v : VelocityField} {q : PressureField}
theorem spatialDivergence_sub
    (hu : DfAt (fun y ↦ u (t, y)) x) (hv : DfAt (fun y ↦ v (t, y)) x) :
    spatialDivergence (u - v) t x = spatialDivergence u t x - spatialDivergence v t x := by
  simp [spatialDivergence, spatialDerivative, fderiv_fun_sub hu hv]

theorem space_fderiv_congr (h : GermEq z f g) :
    fderiv ℝ (fun y ↦ f (z.1, y)) z.2 =
      fderiv ℝ (fun y ↦ g (z.1, y)) z.2 :=
  EventuallyEq.fderiv_eq $ h.comp_tendsto $ continuousAt_const.prodMk continuousAt_id
section
variable (hu : GermEq z u v) (hp : GermEq z p q)
include hu hp
theorem residual_congr :
    navierStokesResidual u p z.1 z.2 = navierStokesResidual v q z.1 z.2 := by
  have h w : rDeriv (spatialDerivative u z.1 · w) z.2 = _ :=
    EventuallyEq.fderiv_eq $ (continuousAt_const.prodMk continuousAt_id).eventually hu.eventuallyEq_nhds |>.mono fun y hy ↦ DFunLike.congr_fun (space_fderiv_congr hy) _
  have : rDeriv (fun s ↦ u _) z.1 = _ := (hu.comp_tendsto $ continuousAt_id.prodMk continuousAt_const).fderiv_eq
  simp_all [spatialDerivative, space_fderiv_congr hu, space_fderiv_congr hp, hu.self_of_nhds, comp_def]
theorem residual_eventuallyEq :
    (fun w ↦ navierStokesResidual u p w.1 w.2) =ᶠ[𝓝 z]
      fun w ↦ navierStokesResidual v q w.1 w.2 := by
  filter_upwards [hu.eventuallyEq_nhds, hp.eventuallyEq_nhds] with w using residual_congr

end
variable (hs : IsOpen s)
include hs
theorem contDiffOn_residual (hu : SmOn u s) (hp : SmOn p s) :
    SmOn (fun z ↦ navierStokesResidual u p z.1 z.2) s := by
  intro z hz
  have := hs.mem_nhds hz
  unfold navierStokesResidual temporalDerivative advection spatialLaplacian pressureGradient spatialDerivative VelocityField PressureField at *
  apply ContDiffAt.contDiffWithinAt
  fun_prop
end ResidualRegularity
-- === NavierStokes.SlotGeometry ===
namespace SlotGeometry
open ContinuousLinearMap
variable {x y : Plane} (m D : ℕ)
def latticePoint : ℤ × ℤ →+ Plane where
  toFun k := (k.1, k.2)
  map_zero' := by simp
  map_add' _ _ := by simp
def lattice : Set Plane := range (Int.cast : ℤ → ℝ) ×ˢ range (Int.cast : ℤ → ℝ)
def torusEq (x y : Plane) := x - y ∈ lattice
theorem torusEq_iff_exists_latticePoint {x y : Plane} :
    torusEq x y ↔ ∃ k, latticePoint k = x - y := by
  rw [torusEq, lattice, ← range_prodMap]
  rfl
end SlotGeometry
-- === NavierStokes.SmoothCutoffs ===
theorem JetBounds.compactSupport_bound {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : D → E} (hf : Sm f) (hc : HasCompactSupport f) j :
    ∃ C, ∀ x, ‖jDeriv j f x‖ ≤ C :=
  (hc.iteratedFDeriv j).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (nat_le_infty j))

theorem LocalizedMomentRepair.smooth_compact_derivative_bound {f : Rfn} (hf : Sm f) (hc : HasCompactSupport f) k :
    ∃ C, 0 ≤ C ∧ ∀ t, |iteratedDeriv k f t| ≤ C :=
  (JetBounds.compactSupport_bound hf hc k).imp fun C hC ↦ ⟨(norm_nonneg _).trans $ hC 0, by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hC⟩
namespace SmoothCutoffs
variable {x a q : ℝ}
def cutoffBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
def cutoff : Rfn := cutoffBump
theorem cutoff_contDiff : Sm cutoff := cutoffBump.contDiff
theorem cutoff_one_of_abs_le (hx : |x| ≤ 1 / 2) : cutoff x = 1 :=
  cutoffBump.one_of_mem_closedBall $ by simpa
theorem cutoff_zero_of_one_le_abs (hx : 1 ≤ |x|) : cutoff x = 0 :=
  cutoffBump.zero_of_le_dist $ by simpa
theorem cutoff_zero_of_one_le (hx : 1 ≤ x) : cutoff x = 0 :=
  cutoff_zero_of_one_le_abs $ hx.trans $ le_abs_self x
def scaledCutoff (a : ℝ) : Rfn := fun q ↦ cutoff $ a * q
theorem scaledCutoff_contDiff a : Sm $ scaledCutoff a :=
  cutoff_contDiff.comp $ by fun_prop
theorem scaledCutoff_eventually_one (hq : |a * q| < 1 / 2) :
    scaledCutoff a =ᶠ[𝓝 q] fun _ ↦ 1 :=
  (cutoffBump.eventuallyEq_one_of_mem_ball $ by simp_all [cutoffBump]).comp_tendsto
    (continuous_const_mul a).continuousAt
theorem scaledCutoff_eventually_zero (hq : 1 < |a * q|) :
    scaledCutoff a =ᶠ[𝓝 q] fun _ ↦ 0 :=
  ((continuous_const_mul a).abs.continuousAt.eventually $ lt_mem_nhds hq).mono
    fun _ hy ↦ cutoff_zero_of_one_le_abs hy.le
theorem scaledCutoff_eventually_one_at_zero a :
    scaledCutoff a =ᶠ[𝓝 0] fun _ ↦ 1 :=
  scaledCutoff_eventually_one $ by simp
theorem scaledCutoffs_zero_on_common_neighborhood {a : Nseq}
    (ha : Tendsto a atTop atTop) {q0q} (hq0 : 0 < q0q) :
    ∃ N, ∀ n ≥ N, ∀ q, q0q / 2 < q → scaledCutoff (a n) q = 0 :=
  (ha.eventually $ eventually_ge_atTop $ 2 / q0q).exists_forall_of_atTop.imp fun N hN n hn q hq ↦ cutoff_zero_of_one_le $ by
  have := hN n hn
  field_simp at this
  nlinarith
end SmoothCutoffs
-- === NavierStokes.SmoothLoop ===
namespace SmoothLoop
open Real (pi)
variable (t : Rfn) (c a m ρ v : ℝ) (f : Rfn)
def angularMean := (∫ θ in 0..2 * pi, f θ) / (2 * pi)
theorem angularMean_const : angularMean (fun _ ↦ c) = c := by
  unfold angularMean
  simp
theorem angularMean_add (g : Rfn) (hf : Continuous f) (hg : Continuous g) :
    angularMean (fun θ ↦ f θ + g θ) = angularMean f + angularMean g := by
  unfold angularMean
  rw [intervalIntegral.integral_add]
  ring
  all_goals
    apply Continuous.intervalIntegrable
    assumption
theorem angularMean_const_mul :
    angularMean (c * f ·) = c * angularMean f := by
  simp [angularMean, mul_div_assoc]
structure CircleDensity where
  rate : Rfn
  smooth : ContDiff ℝ ∞ rate
  positive : ∀ θ, 0 < rate θ
  periodic : Periodic rate $ 2 * pi
  integral_one : (∫ θ in 0..2 * pi, rate θ) = 1
variable (d : CircleDensity) (θ : ℝ)
def phaseMap := ∫ x in 0..θ, d.rate x
theorem phaseMap_hasDerivAt :
    HasDerivAt (phaseMap d) (d.rate θ) θ :=
  (d.smooth.continuous.integral_hasStrictDerivAt 0 θ).hasDerivAt
open Int StrictMono in
def phaseHomeomorph :=
  (orderIsoOfSurjective (phaseMap d) (strictMono_of_hasDerivAt_pos (phaseMap_hasDerivAt d) d.positive) $ by
    have h (n : ℤ) : phaseMap d (n * (2 * pi)) = n := by simpa [phaseMap, d.integral_one] using d.periodic.intervalIntegral_add_zsmul_eq n 0 d.smooth.continuous.intervalIntegrable
    exact fun y ↦ intermediate_value_univ _ _ (continuous_iff_continuousAt.2 fun θ ↦ (phaseMap_hasDerivAt d θ).continuousAt) ⟨h ⌊y⌋ ▸ floor_le y, h ⌈y⌉ ▸ le_ceil y⟩).toHomeomorph
theorem phaseHomeomorph_apply :
    phaseHomeomorph d θ = phaseMap d θ := rfl
variable (f : Rfn)
def rephase φ :=
  f $ (phaseHomeomorph d).symm φ
theorem rephase_periodic
    (hf : Periodic f $ 2 * pi) : Periodic (rephase d f) 1 := by
  intro φ
  unfold rephase
  convert hf _ using 2
  rw [Homeomorph.symm_apply_eq, phaseHomeomorph_apply, phaseMap, d.periodic.intervalIntegral_add_eq_add 0 _ d.smooth.continuous.intervalIntegrable]
  simp [d.integral_one, ← phaseMap.eq_1, ← phaseHomeomorph_apply]
theorem integral_rephase (hf : Continuous f) :
    (∫ φ in 0..1, rephase d f φ) =
      ∫ θ in 0..2 * pi, f θ * d.rate θ := by
  simpa [rephase, phaseHomeomorph_apply d 0, phaseHomeomorph_apply d (2 * pi), phaseMap, d.integral_one] using (intervalIntegral.integral_comp_mul_deriv (f := phaseHomeomorph d) (a := 0) (b := 2 * pi) (fun θ _ ↦ phaseMap_hasDerivAt d θ) d.smooth.continuous.continuousOn $ hf.comp (phaseHomeomorph d).symm.continuous).symm
end SmoothLoop
-- === NavierStokes.SmoothParameterIntegral ===
namespace SmoothParameterIntegral
open LinearIsometryEquiv ContinuousLinearEquiv
variable {α H E : Type*} [MeasurableSpace α] {s} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Partial jets depend smoothly on both the differentiated point and the parameter. -/
theorem contDiffAt_partial_iteratedFDeriv {P Y Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : P → Y → Z) n p y (hF : SmAt (uncurry F) (p, y)) :
    ContDiffAt ℝ ∞ (fun z ↦ jDeriv n (F z.1) z.2) (p, y) := by
  induction n
  exact (continuousMultilinearCurryFin0 ℝ Y Z).symm.contDiff.contDiffAt.comp _ hF
  rename_i n ih
  have hd : SmAt (fun z ↦ rDeriv (jDeriv n $ F z.1) z.2) (p, y) :=
    (ih.comp ((p, y), y) $ contDiffAt_fst.fst.prodMk contDiffAt_snd).fderiv contDiffAt_snd le_rfl
  simp [iteratedFDeriv_succ_eq_comp_left]
  fun_prop
def jet (F : H → α → E) k x t :=
  iteratedFDeriv ℝ k (F · t) x
theorem contDiffAt_jet {T} [MeasurableSpace T] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {F : H → T → E} {x t} (hF : SmAt (uncurry F) (x, t)) k :
    SmAt (fun z ↦ jet F k z.1 z.2) (x, t) :=
  (contDiffAt_partial_iteratedFDeriv (fun t x ↦ F x t) k t x
    (hF.comp (t, x) (contDiffAt_snd.prodMk contDiffAt_fst))).comp
    (x, t) $ contDiffAt_snd.prodMk contDiffAt_fst
variable {F : H → α → E} {μ : Measure α}
theorem hasFTaylorSeriesUpToOn_integral (hs : IsOpen s) (h_smooth : ∀ᵐ t ∂μ, SmOn (F · t) s) (h_meas : ∀ k x, x ∈ s → AEStronglyMeasurable (jet F k x) μ) (h_dom : ∀ k x, x ∈ s → ∃ u ∈ 𝓝 x,
    ∃ bound, Integrable bound μ ∧
      ∀ᵐ t ∂μ, ∀ y ∈ u, ‖jet F k y t‖ ≤ bound t) :
    HasFTaylorSeriesUpToOn ∞ (fun x ↦ ∫ t, F x t ∂μ)
      (fun x k ↦ ∫ t, jet F k x t ∂μ) s := by
  apply (hasFTaylorSeriesUpToOn_top_iff' le_rfl).2
  exists fun x _ ↦ (integral_comp_comm (continuousMultilinearCurryFin0 ℝ H E).toContinuousLinearEquiv $ jet F 0 x).symm
  intro k x hx
  apply HasFDerivAt.hasFDerivWithinAt
  rcases h_dom _ x hx with ⟨u, hu, bound, hb, hbound⟩
  rcases h_dom k x hx with ⟨v, hv, b, hbi, hbd⟩
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (inter_mem hu $ hs.mem_nhds hx) (eventually_of_mem (hs.mem_nhds hx) $ h_meas k)
      (hbi.mono' (by fun_prop) $ hbd.mono fun t ht ↦ ht x $ mem_of_mem_nhds hv) (by fun_prop) (hbound.mono fun t h y hy ↦ ((continuousMultilinearCurryLeftEquiv ℝ _ E).norm_map _).trans_le $ h y hy.1) hb $ by
                filter_upwards [h_smooth] with t ht y hy
                simpa [jet, fderiv_iteratedFDeriv] using (((ht.contDiffAt_open hs hy.2).iteratedFDeriv_right $ by simp).differentiableAt one_ne_zero).hasFDerivAt).congr_fderiv $ by
                  rw [← coe_toContinuousLinearEquiv, integral_comp_comm]
                  rfl
section
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [MeasurableSpace T] [OpensMeasurableSpace T] [SecondCountableTopology T]
    {μ : Measure T} [IsFiniteMeasureOnCompacts μ] {F : H → T → E} {K L}
    (hs : IsOpen s) (hK : IsCompact K) (hL : MeasurableSet L) (hLK : L ⊆ K)
    (hF : ∀ x ∈ s, ∀ t ∈ K, SmAt (uncurry F) (x, t))
include hs hK hL hLK hF
/-- Joint smoothness near a compact integration set controls every Taylor coefficient. -/
theorem hasFTaylorSeriesUpToOn_setIntegral :
    HasFTaylorSeriesUpToOn ∞ (fun x ↦ ∫ t in L, F x t ∂μ)
      (fun x k ↦ ∫ t in L, jet F k x t ∂μ) s := by
  have hsl k x hx : ContinuousOn (jet F k x) K :=
    fun t ht ↦ ((contDiffAt_jet (hF x hx t ht) k).continuousAt.comp $ by fun_prop).continuousWithinAt
  refine hasFTaylorSeriesUpToOn_integral hs
    (ae_restrict_of_forall_mem hL fun t ht x hx ↦
      ((hF x hx t (hLK ht)).comp x $ contDiffAt_id.prodMk contDiffAt_const).contDiffWithinAt)
    (fun k x hx ↦ ((hsl k x hx).mono hLK).aestronglyMeasurable hL) fun k x hx ↦ ?_
  choose C hC using hK.exists_bound_of_continuousOn (hsl k x hx)
  exact ⟨_, hK.eventually_forall_of_forall_eventually
      (P := fun y t ↦ ‖jet F k y t‖ < C + 1) fun t ht ↦
        (contDiffAt_jet (hF x hx t ht) k).continuousAt.norm.eventually_lt
          continuousAt_const (by grind), _, (integrableOn_const hK.measure_lt_top.ne).mono_set hLK,
    ae_restrict_of_forall_mem hL fun t ht y hy ↦ (hy t (hLK ht)).le⟩

theorem hasFDerivAt_setIntegral (hx : x ∈ s) :
    HasFDerivAt (fun y ↦ ∫ t in L, F y t ∂μ)
      (∫ t in L, fderiv ℝ (F · t) x ∂μ) x := by
  let e := (continuousMultilinearCurryFin1 ℝ H E).toContinuousLinearEquiv
  refine ((hasFTaylorSeriesUpToOn_setIntegral (μ := μ) hs hK hL hLK hF).hasFDerivAt
    (by simp) (hs.mem_nhds hx)).congr_fderiv ?_
  change e (∫ t in L, jet F 1 x t ∂μ) = _
  rw [← e.integral_comp_comm]
  congr 1 with t
  simp [e, jet]

end

/-- Differentiate a scalar-parameter integral over a compact subset. -/
theorem hasDerivAt_setIntegral {T} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [MeasurableSpace T] [OpensMeasurableSpace T] [SecondCountableTopology T]
    {μ : Measure T} [IsFiniteMeasureOnCompacts μ] {F : ℝ → T → E} {U K L x}
    (hU : IsOpen U) (hK : IsCompact K) (hL : MeasurableSet L) (hLK : L ⊆ K)
    (hF : ∀ x ∈ U, ∀ t ∈ K, SmAt (uncurry F) (x, t)) (hx : x ∈ U)
    {g : T → E} (hg : ∀ t ∈ L, HasDerivAt (F · t) (g t) x) :
    HasDerivAt (fun y ↦ ∫ t in L, F y t ∂μ) (∫ t in L, g t ∂μ) x := by
  refine (hasFDerivAt_setIntegral hU hK hL hLK hF hx).hasDerivAt.congr_deriv ?_
  let e := (ContinuousLinearMap.toSpanSingletonLIE ℝ E).toContinuousLinearEquiv.symm
  change e _ = _
  rw [← e.integral_comp_comm]
  exact setIntegral_congr_fun hL fun t ht ↦ (congrArg e (hg t ht).hasFDerivAt.fderiv).trans (e.apply_symm_apply _)

section
variable {F : H → ℝ → E} {a b} (hs : IsOpen s) (hab : a ≤ b) (hF : ∀ x ∈ s, ∀ t ∈ Icc a b, SmAt (uncurry F) (x, t))
include hs hab hF
theorem intervalTaylor :
    HasFTaylorSeriesUpToOn ∞ (fun x ↦ ∫ t in a..b, F x t)
      (fun x k ↦ ∫ t in a..b, jet F k x t) s := by
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact hasFTaylorSeriesUpToOn_setIntegral hs isCompact_Icc measurableSet_Icc Subset.rfl hF

theorem contDiffOn_intervalIntegral_of_smoothAt :
    SmOn (fun x ↦ ∫ t in a..b, F x t) s :=
  (intervalTaylor hs hab hF).contDiffOn
end
end SmoothParameterIntegral
-- === NavierStokes.SpacetimeEndpoint ===
namespace SpacetimeEndpoint
variable {V : Type*}
variable (T : ℝ)
def openPast : Set SpaceTime := Iio T ×ˢ univ
def closedPast : Set SpaceTime := Iic T ×ˢ univ
theorem openPast_isOpen : IsOpen $ openPast T :=
  isOpen_Iio.prod isOpen_univ
theorem closure_openPast : closure (openPast T) = closedPast T := by
  simp [openPast, closedPast, closure_prod_eq]
variable (f : SpaceTime → V) (L : Space → V)
def extendTrace z := if z.1 < T then f z else L z.2
variable {T f L} in
theorem extendTrace_of_lt (hz : z.1 < T) : extendTrace T f L z = f z := ite_eq_left hz
variable [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℝ} {f : SpaceTime → V} {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V} {L : Space → FormalMultilinearSeries ℝ SpaceTime V} (hzero : ∀ z, z.1 < T → (J z 0).curry0 = f z)
include hzero
theorem contDiffOn_joint_extension
    (hderiv : ∀ n z, z.1 < T → HasFDerivAt (J · n) (J z $ n + 1).curryLeft z)
    (hlim : ∀ n x, Tendsto (J · n) (𝓝[openPast T] (T, x)) (𝓝 (L x n))) :
    SmOn (extendTrace T f fun x ↦ (L x 0).curry0) $ closedPast T := by
  have hj n z (hz : z ∈ closedPast T) : Tendsto (J · n) (𝓝[openPast T] z) (𝓝 $ extendTrace T (J · n) (L · n) z) := by
    rcases z with ⟨t, x⟩
    rcases hz.1.out.lt_or_eq with h | rfl
    exact extendTrace_of_lt h ▸ (hderiv n _ h).continuousAt.continuousWithinAt
    simpa [extendTrace] using hlim n x
  refine ((hasFTaylorSeriesUpToOn_top_iff' (p := fun z n ↦ extendTrace T (J · n) (L · n) z) le_rfl).2 ⟨fun z hz ↦ by grind [extendTrace], fun n z hz ↦ ?_⟩).contDiffOn
  have hd {y} hy : HasFDerivAt (extendTrace T _ (L · n)) _ y := (hderiv n y hy).congr_of_eventuallyEq $ continuousAt_fst.eventually (Iio_mem_nhds hy) |>.mono fun _ ↦ extendTrace_of_lt
  rw [← closure_openPast]
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv (fun y hy ↦ (hd hy.1).differentiableAt.differentiableWithinAt) ((convex_Iio _).prod convex_univ) (openPast_isOpen _) (fun y hy ↦ (hj n y $ closure_openPast T ▸ hy).congr' $ eventually_nhdsWithin_of_forall fun z hz ↦ (extendTrace_of_lt hz.1).symm) (((continuousMultilinearCurryLeftEquiv ℝ _ V).continuous.tendsto _).comp (hj _ z hz) |>.congr' $ eventually_nhdsWithin_of_forall fun y hy ↦ (hd hy.1).fderiv.symm)
theorem unit_periods_joint_extension
    (hlim : ∀ x, Tendsto (J · 0) (𝓝[openPast T] (T, x)) (𝓝 (L x 0)))
    (hperiod : UnitSpatialPeriodsOn (Iio T) f) :
    UnitSpatialPeriodsOn univ
      $ extendTrace T f fun x ↦ (L x 0).curry0 := by
  intro t _ x i
  unfold extendTrace
  split_ifs with ht
  apply hperiod t ht
  have h y := ((continuousMultilinearCurryFin0 ℝ SpaceTime V).continuous.tendsto _).comp $
    (hlim y).comp ((continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin
      (t := openPast T) $ fun _ hs ↦ mk_mem_prod hs (mem_univ y))
  exact tendsto_nhds_unique (h _) $ (h x).congr' $ eventually_nhdsWithin_of_forall fun s hs ↦ by simp_all [hperiod s hs x i]
end SpacetimeEndpoint
-- === NavierStokes.SpatialCurl ===
namespace SpatialCurl
variable {n m times} (A : Space → Space)
def derivativeEntry (i j : Fin 3) : LinR Space Space →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp $ .apply ℝ Space $ coordinateVector i
def curlLinear : LinR Space Space →L[ℝ] Space :=
  (derivativeEntry 1 2 - derivativeEntry 2 1).smulRight (coordinateVector 0) +
  (derivativeEntry 2 0 - derivativeEntry 0 2).smulRight (coordinateVector 1) +
  (derivativeEntry 0 1 - derivativeEntry 1 0).smulRight (coordinateVector 2)
variable (L)
attribute [local simp] curlLinear coordinateVector derivativeEntry
@[simp] theorem curlLinear_apply (i : Fin 3) :
    curlLinear L i = L (coordinateVector (i + 1)) (i + 2) -
      L (coordinateVector (i + 2)) (i + 1) := by
  fin_cases i <;> simp [Fin.add_def, Fin.ext_iff]
def curl x := curlLinear $ fderiv ℝ A x
def spatialCurl (A : VelocityField) : VelocityField :=
  fun z ↦ curl (fun y ↦ A (z.1, y)) z.2
variable {A : VelocityField} {t : ℝ}
theorem contDiffAt_spatialCurl (hA : ContDiffAt ℝ n A z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (spatialCurl A) z := curlLinear.contDiff.comp_contDiffAt z $ (hA.comp _ $ by fun_prop).fderiv contDiffAt_snd hmn
theorem contDiffOn_spatialCurl (hA : ContDiffOn ℝ n A $ times ×ˢ univ) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (spatialCurl A) $ times ×ˢ univ := fun z hz ↦
  curlLinear.contDiff.comp_contDiffWithinAt $ by simpa using ContDiffWithinAt.fderivWithin ((hA z hz).comp _ (by fun_prop) fun p hp ↦ by aesop) contDiffWithinAt_snd uniqueDiffOn_univ hmn hz $ by simp
theorem contDiff_spatialSlice {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ × E → V} (hA : ContDiffOn ℝ n A (times ×ˢ univ)) (ht : t ∈ times) :
    ContDiff ℝ n fun x ↦ A (t, x) :=
  hA.comp_contDiff (by fun_prop) fun _ ↦ mk_mem_prod ht trivial
theorem spatialDivergence_spatialCurl_on
    (hA : ContDiffOn ℝ 2 A $ times ×ˢ univ)
 (ht : t ∈ times) x :
    spatialDivergence (spatialCurl A) t x = 0 := by
  have hA := (contDiff_spatialSlice hA ht).contDiffAt (x := x)
  unfold spatialDivergence spatialDerivative
  rw [HasFDerivAt.fderiv (f := fun y ↦ spatialCurl A _) $ curlLinear.hasFDerivAt.comp x ((hA.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt, sum_univ_three]
  have := (hA.isSymmSndFDerivAt $ by simp).eq
  simp_all
end SpatialCurl
-- === NavierStokes.SimilarityProfile ===
namespace SimilarityProfile
variable {h : ℝ}
abbrev InnerPoint := R2
abbrev InnerProfile := InnerPoint → ℝ
abbrev PhysicalProfile := PhysicalPoint → ℝ
section
variable (h : ℝ) (F : PhysicalProfile) (p : PhysicalPoint) (b : ℝ) (f : InnerProfile) (w : InnerPoint)
def partialX := rDeriv f w (1, 0)
def partialEta := rDeriv f w (0, 1)
def partialT := rDeriv F p (1, (0, 0))
def partialS := rDeriv F p (0, (1, 0))
def partialZ := rDeriv F p (0, (0, 1))
theorem partialT_hasDerivAt (hF : DfAt F p) :
    HasDerivAt (fun t ↦ F (t, p.2)) (partialT F p) p.1 :=
  hF.hasFDerivAt.comp_hasDerivAt _ $ (hasDerivAt_id _).prodMk $ hasDerivAt_const _ _

end
variable {b : ℝ} {f : InnerProfile} {p : PhysicalPoint}
variable {w : InnerPoint} {m n}
theorem partialX_smoothAt (hf : ContDiffAt ℝ n f w) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialX f) w :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const
end SimilarityProfile
