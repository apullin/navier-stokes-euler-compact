import PDE.FourierElliptic.SmoothFamilyTorusInverse
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Cylindrical charts, stream functions and radial moments

Cylindrical charts and frames with their Laplacian and divergence, stream functions and torus
averages, complexification and radial support of torus inverses, radial moments, and centered
Fourier folds.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
open scoped ContDiff Topology ComplexConjugate
namespace NavierStokes
open RadialAlias ProblemStatement
noncomputable section
open Filter Function MeasureTheory Set WeightedClasses RadialPullback SmoothFourierData

-- === NavierStokes.CylindricalResidual ===
namespace CylindricalResidual
open Real Fin
section
open AxisymmetricFields AxisymmetricResidual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def chart (q : Space) :=
  pack (q 0 * cos (q 1)) (q 0 * sin (q 1)) $ q 2
def horizontal :=
  packDerivative (projection 0) (projection 1) 0
def connection :=
  packDerivative (-(projection 1)) (projection 0) 0
def vertical :=
  packDerivative 0 0 $ projection 2
section
variable (θ : ℝ) (v : Space)
def frame :=
  cos θ • horizontal + sin θ • connection + vertical
theorem frame_apply :
    frame θ v = pack (cos θ * v 0 - sin θ * v 1)
      (sin θ * v 0 + cos θ * v 1) (v 2) := by
  unfold frame horizontal connection vertical
  simp [pack]
  module
theorem frame_inverse : frame (-θ) (frame θ v) = v := by
  ext i
  fin_cases i
  all_goals simp [frame_apply]
  all_goals grind [sin_sq_add_cos_sq]
theorem frame_inverse' : frame θ (frame (-θ) v) = v := by
  simpa using frame_inverse (-θ) v
end
section
variable (q : Space)
def chartJacobian : LinR Space Space :=
  (frame $ q 1).comp $ packDerivative (projection 0) (q 0 • projection 1) $ projection 2
theorem hasFDerivAt_chart : HasFDerivAt chart (chartJacobian q) q :=
  (hasFDerivAt_pack ((projection 0).hasFDerivAt.mul (projection 1).hasFDerivAt.cos) ((projection 0).hasFDerivAt.mul (projection 1).hasFDerivAt.sin) (projection 2).hasFDerivAt).congr_fderiv $ by
    ext v i
    fin_cases i
    all_goals simp [chartJacobian, frame_apply]
    all_goals ring
end
variable {n : WithTop ℕ∞}
theorem contDiff_chart : ContDiff ℝ n chart := by
  unfold chart pack
  fun_prop
/-- Realize a cylindrical spacetime point in Cartesian coordinates. -/
abbrev cartesianCylinder (x : SpaceTime) := (x.1, chart x.2)

theorem cartesianCylinder_smooth : Sm cartesianCylinder :=
  contDiff_fst.prodMk $ contDiff_chart.comp contDiff_snd

def dCoord i (f : Space → E) q :=
  fderiv ℝ f q $ coordinateVector i
def scalarLaplacian (f : Space → E) q :=
  dCoord 0 (dCoord 0 f) q + (q 0)⁻¹ • dCoord 0 f q +
    (q 0 ^ 2)⁻¹ • dCoord 1 (dCoord 1 f) q + dCoord 2 (dCoord 2 f) q
variable {i : Fin 3} (w : Space → Space) (q : Space)
theorem contDiff_frame : ContDiff ℝ n frame := by
  unfold frame
  fun_prop
def encode (w : Space → Space) q := frame (q 1) $ w q
theorem fderiv_encode {w q} (hw : DfAt w q) v :
    fderiv ℝ (encode w) q v =
      frame (q 1) (fderiv ℝ w q v + v 1 • connection (w q)) := by
  erw [((show HasFDerivAt (frame $ · 1) _ q from (((projection 1).hasFDerivAt.cos.smul_const horizontal).add $ (projection 1).hasFDerivAt.sin.smul_const connection).add_const
        vertical).clm_apply hw.hasFDerivAt).fderiv]
  ext i
  fin_cases i
  all_goals simp [frame_apply, horizontal, connection]
  all_goals ring
def vectorLaplacian :=
  scalarLaplacian w q + (2 / q 0 ^ 2) • connection (dCoord 1 w q) +
    (q 0 ^ 2)⁻¹ • connection (connection $ w q)
section
variable (f : Space → Space)
def components q :=
  frame (-(q 1)) $ f $ chart q
theorem encode_components :
    encode (components f) = fun q ↦ f $ chart q :=
  funext fun _ ↦ frame_inverse' _ _
end
theorem cartesianDerivative_components {f : Space → Space} {q}
    (hf : DfAt f $ chart q) (hr : q 0 ≠ 0) b :
    frame (-(q 1)) (rDeriv f (chart q) $ frame (q 1) b) =
      b 0 • dCoord 0 (components f) q +
        (b 1 / q 0) • (dCoord 1 (components f) q + connection (components f q)) +
        b 2 • dCoord 2 (components f) q := by
  rcases hf.hasFDerivAt.comp q $ hasFDerivAt_chart q with hc
  rw [← show chartJacobian q (pack (b 0) (b 1 / q 0) $ b 2) = frame _ b by
      ext i
      fin_cases i <;> simp [chartJacobian, frame_apply, hr, mul_div_cancel₀],
    ← ContinuousLinearMap.comp_apply _ $ chartJacobian q, ← hc.fderiv, comp_def, ← encode_components, fderiv_encode, frame_inverse]
  simp [pack, dCoord, coordinateVector]
  module
  exact .clm_apply (by unfold frame; fun_prop) hc.differentiableAt
def vectorDivergence : ℝ :=
  (dCoord 0 w q) 0 + w q 0 / q 0 + (dCoord 1 w q) 1 / q 0 + (dCoord 2 w q) 2
theorem cartesianDivergence_components {f : Space → Space} {q}
    (hf : DfAt f $ chart q) (hr : q 0 ≠ 0) :
    (∑ i, rDeriv f (chart q) (coordinateVector i) i) = vectorDivergence (components f) q := by
  trans ∑ i, (frame (-q 1) $ rDeriv f (chart q) $ frame (q 1) $ coordinateVector i) i
  simp [sum_univ_three, frame_apply, pack, coordinateVector]
  grind [cos_sq_add_sin_sq]
  simp [cartesianDerivative_components hf hr, sum_univ_three, vectorDivergence, coordinateVector, connection]
  ring
def velocityComponents (u : VelocityField) : VelocityField :=
  fun tq ↦ components (fun x ↦ u (tq.1, x)) tq.2
def pressurePullback (p : PressureField) : PressureField :=
  p ∘ cartesianCylinder
end
end CylindricalResidual

theorem radialIntegral_eq_whole {f : ℝ → ℝ} {a b}
    (hf : Continuous f) (hs : support f ⊆ Icc a b) :
    (∫ r in a..b, f r) = ∫ r, f r :=
  intervalIntegral.integral_eq_integral_of_support_subset $ (interior_maximal hs hf.isOpen_support).trans $ interior_Icc.trans_subset Ioo_subset_Ioc_self

-- === NavierStokes.PressureStream ===
section
open scoped Interval
namespace PressureStream
open TransportPrimitive FourierAlias RadialSplit Real Prod TorusAverages ParametricTorusInverse ContDiffBump
variable {E S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
section
variable {a b : ℝ} (hab : a < b)
include hab
def meanBump : ContDiffBump ((a + b) / 2) where
  rIn := (b - a) / 8
  rOut := (b - a) / 4
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith
def rho : Rfn :=
  (meanBump hab).normed volume
theorem rho_contDiff : Sm $ rho hab :=
  (meanBump hab).contDiff_normed
theorem rho_support : support (rho hab) ⊆ Icc a b := by
  intro r
  simp [rho, support_normed_eq, meanBump, dist_eq]
  grind
end
def torusAverage (f : Lift S → ℝ) (p : ℝ × S) : ℝ :=
  squareAverage (f ∘ torusPoint p)
section
variable {f : Lift S → ℝ} (hf : Sm f)
include hf
theorem torusAverage_contDiff :
    Sm $ torusAverage f := by
  unfold torusAverage
  simpa [comp_def] using
    (squareAverage_taylor parameterInclusion torusInclusion hf).contDiff

theorem torusAverage_slice_contDiff s :
    Sm fun r ↦ torusAverage f (r, s) :=
  (torusAverage_contDiff hf).comp $ contDiff_id.prodMk contDiff_const
end
theorem torusAverage_supported {a b} {f : Lift S → ℝ}
    (hs : RadiallySupported a b f) :
    RadiallySupported a b (torusAverage f) :=
  support_subset_iff'.2 fun p hp ↦ by
    unfold torusAverage squareAverage
    simp [support_subset_iff'.1 hs (p, _) hp]
theorem torusAverage_sub_slow {f} (hf : Sm f)
    (g : ℝ × S → ℝ) p :
    torusAverage (fun q ↦ f q - g q.parameter) p = torusAverage f p - g p :=
  (torusMean_sub (by fun_prop) $ continuous_const (y := g p)).trans $ by
    simp
    rfl
def pressureMass (f : Lift S → ℝ) (s : S) : ℝ :=
  ∫ r, torusAverage f (r, s)
section
variable {a b} {f : Lift S → ℝ} (hf : Sm f) (hs : RadiallySupported a b f)
theorem torusAverage_slice_hasCompactSupport (hs : RadiallySupported a b f) s :
    HasCompactSupport (fun r ↦ torusAverage f (r, s)) :=
  .of_support_subset_isCompact isCompact_Icc
    fun _ hr ↦ torusAverage_supported hs hr
include hf hs
theorem torusAverage_slice_integrable s :
    Integrable fun r ↦ torusAverage f (r, s) :=
  (torusAverage_slice_contDiff hf s).continuous.integrable_of_hasCompactSupport $
    torusAverage_slice_hasCompactSupport hs s
theorem pressureMass_eq_interval s :
    pressureMass f s = ∫ r in a..b, torusAverage f (r, s) :=
  .symm $ radialIntegral_eq_whole (torusAverage_slice_contDiff hf s).continuous
    $ preimage_mono $ torusAverage_supported hs
theorem pressureMass_contDiff : Sm $ pressureMass f :=
  contDiffOn_univ.1 $ (SmoothParameterIntegral.hasFTaylorSeriesUpToOn_setIntegral
    (F := flip $ curry $ torusAverage f) isOpen_univ isCompact_Icc measurableSet_Icc le_rfl
    fun _ _ _ _ ↦ (torusAverage_contDiff hf).contDiffAt.comp _ $ by fun_prop).contDiffOn.congr fun s _ ↦ .symm $ setIntegral_eq_integral_of_forall_compl_eq_zero $ support_subset_iff'.1 fun _ hr ↦ torusAverage_supported hs hr
end
def pressureSource {a b : ℝ} (hab : a < b) (f : Lift S → ℝ)
    (p : Lift S) : ℝ := f p - rho hab p.radialCoord * pressureMass f p.slowPair
variable {a b M d : ℝ} (hab : a < b) {f : Lift S → ℝ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [RadialSplit X E] (k : Rfn) (v : E)
/-- Removing the pressure mass preserves the regularity and walls of a frozen fiber. -/
theorem pressureSource_regular (hf : Sm f) (hs : RadiallySupported a b f) :
    let F := pressureSource hab f
    Sm F ∧ RadiallySupported a b F ∧ ∀ s, pressureMass F s = 0 :=
  ⟨hf.sub $ (rho_contDiff hab).fst'.fst'.mul (pressureMass_contDiff hf hs).snd'.fst', (support_sub _ _).trans $ union_subset hs $ (support_mul_subset_left _ _).trans $ preimage_mono $ rho_support hab, fun s ↦ by
    unfold pressureSource
    simp [↓torusAverage_sub_slow hf (fun q ↦ rho hab q.1 * pressureMass f q.2), pressureMass, rho, integral_sub, torusAverage_slice_integrable hf hs,
      Integrable.mul_const, ContDiffBump.integrable_normed, integral_mul_const, integral_normed]⟩
def TorusPeriodicLift (f : Lift S → ℝ) : Prop :=
  ∀ r, ∀ s, UnitPeriodic fun Y ↦ f ((r, s), Y)

theorem torusAverage_sub {g} (hf : Continuous f) (hg : Continuous g)
    p : torusAverage (fun q ↦ f q - g q) p = torusAverage f p - torusAverage g p := by
  apply torusMean_sub
  all_goals fun_prop
/-- Normalizing the radial coordinate preserves periodicity and total pressure mass. -/
theorem normalizeSource_regular
    (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hf : Sm f) (hs : RadiallySupported a b f) (hp : TorusPeriodicLift f) :
    let F := normalizeSource d a f
    Sm F ∧ RadiallySupported (a ^ d) (b ^ d) F ∧ TorusPeriodicLift F ∧
      ∀ s, pressureMass F s = pressureMass f s :=
  have hsF := normalizeSource_supported ha hab hd hs
  have hfF := normalizeSource_contDiff ha hd hf
  ⟨hfF, hsF, by
    simp_all [TorusPeriodicLift, UnitPeriodic, normalizeSource, liftChart], by
    simpa [pressureMass_eq_interval hfF hsF, pressureMass_eq_interval hf hs, torusAverage, squareAverage, normalizeSource, liftChart, integral_const_mul] using
      normalized_radial_integral ha hd hab.le (torusAverage_contDiff hf) 0 0 0⟩

theorem torusAverage_physicalAlias_zero
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) v
    (hf : Sm f) (hs : RadiallySupported a b f) (hp : TorusPeriodicLift f)
    {p} (hm : pressureMass f p.2 = 0) :
    torusAverage (physicalAlias d a b M ((0 : S), v) f) p = 0 := by
  choose hN hNs hpN hmN using normalizeSource_regular ha hab hd hf hs hp
  simp [torusAverage, physicalAlias, totalIntegral_eq_radialInterval hN.continuous hNs, radialSlice, squareAverage, integral_const_mul]
  right
  rw [← hm, ← hmN, pressureMass_eq_interval hN hNs, ← intervalIntegral_integral_swap $ by
      rw [Measure.prod_restrict]
      exact ((Continuous.continuousOn $ by fun_prop).integrableOn_compact
        $ isCompact_uIcc.prod $ isCompact_Icc.prod isCompact_Icc).mono_set
        $ prod_mono uIoc_subset_uIcc $ prod_mono Ico_subset_Icc_self Ico_subset_Icc_self]
  congr 1
  ext
  exact squareAverage_translate (hpN _ _) _

def radialVector (p : X) : X :=
  point 1 (k (radius p) • v)
def graphDr (f : X → ℝ) (p : X) : ℝ :=
  fderiv ℝ f p $ radialVector k v p
variable (w : E) (f : X → ℝ) (p : X)
def graphDz : ℝ :=
  fderiv ℝ f p (point 0 w)
def divideRadius : ℝ := f p / radius p
def streamBeta (w : E) (Ψ : X → ℝ) : X → ℝ :=
  fun p ↦ -graphDz w Ψ p
def streamGamma (Ψ : X → ℝ) : X → ℝ :=
  fun p ↦ graphDr k v Ψ p + divideRadius Ψ p
def graphDivergence (w : E)
    (β γ : X → ℝ) (p : X) : ℝ :=
  graphDr k v β p + β p / (radius p) + graphDz w γ p
def physicalSpeed (d M r : ℝ) : ℝ := radialJacobian d r * M
theorem physicalSpeed_smooth d M {r} (hr : r ≠ 0) :
    SmAt (physicalSpeed d M) r :=
  (contDiffAt_const.mul $ contDiffAt_rpow_const_of_ne hr).mul contDiffAt_const
def weightedSource (gd : X → ℝ) (p : X) : ℝ := (radius p) * gd p
theorem physicalCompact_periodic_fiber {d a b M v s} {f : Lift S → ℝ}
    (hp : ∀ r, UnitPeriodic (fun Y ↦ f ((r, s), Y))) R :
    UnitPeriodic (fun Y ↦ physicalCompact d a b M ((0 : S), v) f ((R, s), Y)) := by
  simp [UnitPeriodic, physicalCompact, pullback, liftChart, compactIntegral, pastIntegral, totalIntegral, shiftIntegral, normalizeSource, add_right_comm, hp ..]
theorem torusAverage_congr_slice {f g : Lift S → ℝ} {p}
    (h : ∀ Y, f (torusPoint p Y) = g (torusPoint p Y)) :
    torusAverage f p = torusAverage g p :=
  congrArg squareAverage $ funext h
/-- A multiplier that is constant on each torus fiber passes through the average. -/
theorem torusAverage_slow_mul (c : ℝ × S → ℝ)
    f p :
    torusAverage (fun x ↦ c x.1 * f x) p = c p * torusAverage f p :=
  torusMean_smul (c p) _

theorem torusAverage_weightedSource (f : Lift S → ℝ) p :
    torusAverage (weightedSource f) p = p.1 * torusAverage f p :=
  torusAverage_slow_mul fst f p
end PressureStream
end

namespace TemporalMeanUpdate
open PressureStream
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {a b : ℝ} {f : Lift S → ℝ}
def centered (f : Lift S → ℝ) (z : Lift S) : ℝ :=
  f z - torusAverage f z.parameter
theorem centered_smooth (hf : Sm f) :
    Sm (centered f) :=
  hf.sub $ (torusAverage_contDiff hf).comp
    parameterProjection.contDiff
theorem centered_supported (hs : RadiallySupported a b f) :
    RadiallySupported a b $ centered f :=
  (support_sub _ _).trans $ union_subset hs fun _z hz ↦
    torusAverage_supported hs hz
end TemporalMeanUpdate

-- === NavierStokes.UniformFourierAlias ===
section
open scoped Interval
namespace UniformFourierAlias
open Complex SmoothFamilyTorusInverse Prod
variable {E : Type} {a b : ℝ} {S D : Type} [NormedAddCommGroup D]
section
variable [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
def complexify (f : D → ℝ) (z : D) : ℂ := f z
section
variable {f : D → ℝ} (hf : Sm f)
include hf
theorem complexify_smooth :
    Sm $ complexify f := ofRealCLM.contDiff.comp hf
theorem norm_iteratedFDeriv_complexify
    m z :
    ‖jDeriv m (complexify f) z‖ = ‖jDeriv m f z‖ :=
  ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt $ nat_le_infty m
end
end
section
variable [NormedAddCommGroup S] [NormedSpace ℝ S]

open TorusInverse TorusAverages in
theorem inverse_supported d {f : Source S} (hs : RadiallySupported a b f) :
    RadiallySupported a b (inverse d f) :=
  support_subset_iff'.2 fun z hz ↦ by
    unfold inverse directionalInverse series inverseCoeff SmoothFamilyTorusInverse.coefficient SmoothFourierData.coefficient squareAverage slice
    simp_all [support_subset_iff'.1 hs]

def Admissible (a b : ℝ) (f : Source S) : Prop :=
  Sm f ∧ Periodic f ∧ ZeroMean f ∧ RadiallySupported a b f

end
end UniformFourierAlias
end

-- === NavierStokes.IntegratedMeanBalances ===
namespace IntegratedMeanBalances
open scoped Interval
open TransportPrimitive
def moment n (f : Rfn) := ∫ r, r ^ n * f r
theorem weighted_integrable {f : Rfn} (hf : Continuous f)
    (hs : HasCompactSupport f) n : Integrable fun r ↦ r ^ n * f r :=
  Continuous.integrable_of_hasCompactSupport (by continuity) hs.mul_left
open RadialSplit in
theorem totalIntegral_radial {X E} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [RadialSplit X E] (f : X → ℝ) M (v : E) x :
    totalIntegral M v f x = ∫ r, radialSlice M v f x r := by
  simpa [totalIntegral, shiftIntegral, shift_eq, radialSlice] using
    integral_add_left_eq_self (radialSlice M v f x) $ radius x
def radialDivergence c (f : Rfn) r :=
  deriv f r + c / r * f r

variable {P : Type} [NormedAddCommGroup P]
section
variable [NormedSpace ℝ P]
def radialMoment n (F : ℝ × P → ℝ) p :=
  moment n fun r ↦ F (r, p)
section
variable (v)
def parameterPartial (F : ℝ × P → ℝ) (x : ℝ × P) : ℝ :=
  rDeriv F x (0, v)
theorem parameterPartial_smooth {F : ℝ × P → ℝ}
    (hF : Sm F) : Sm (parameterPartial v F) :=
  (hF.fderiv_right le_rfl).clm_apply contDiff_const
end
end
end IntegratedMeanBalances

-- === NavierStokes.TemporalMeanUpdate ===
namespace TemporalMeanUpdate
open scoped Interval
open Complex PressureStream SmoothFamilyTorusInverse UniformFourierAlias
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
section
variable {f : Lift S → ℝ}
theorem complexFold_periodic (hp : TorusPeriodicLift f) :
    Periodic (complexify f) :=
  fun _p Y k ↦ congrArg ofReal $ hp _ _ Y k

theorem centered_fourier (hf : Sm f) (hp : TorusPeriodicLift f) :
    let F := complexify (centered f)
    Sm F ∧ Periodic F ∧ ZeroMean F :=
  ⟨complexify_smooth $ centered_smooth hf, complexFold_periodic $ by
      unfold TorusPeriodicLift UnitPeriodic centered at *
      simp_all,
    fun p ↦ integral_complex_ofReal.trans $ ofReal_eq_zero.2 $ (torusAverage_sub_slow hf _ p).trans $ sub_self _⟩
end

def temporalInverse (f : Lift S → ℝ) (z : Lift S) : ℝ :=
  (inverse .temporal (complexify f) z).re

end TemporalMeanUpdate

-- === NavierStokes.MeanMomentBounds ===
namespace MeanMomentBounds
section
open scoped Interval
open PressureStream ContinuousLinearMap
variable {P D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
open RadialSplit in
theorem supported_zero_outside_open {X} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [RadialSplit X D] {a b} {f : X → E}
    (hf : Continuous f) (hs : RadiallySupported a b f)
    {x} (hx : radius x ∉ Ioo a b) : f x = 0 := by
  by_contra hn
  exact hx $ interior_Icc.subset $ interior_maximal (fun r hr ↦ by simpa using hs hr) (hf.comp $ continuous_point_of continuous_id continuous_const).isOpen_support $ point_eta x ▸ hn
def slowStripData {ε S}
    (scaleBounds : JetScaleBounds ε S) :
    StripData D where
  domain := univ
  isOpen_domain := isOpen_univ
  epsilon := ε
  slow := S
  scaleBounds := scaleBounds
  delta := fun _ ↦ 1
  delta_pos := fun _ _ ↦ zero_lt_one
  zeta := fun _ ↦ 1
  zeta_smooth := contDiffOn_const
  zeta_nonneg := fun _ _ ↦ zero_le_one
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
def liftedTorusAverage (f : Lift P → ℝ) (x : Lift P) : ℝ :=
  torusAverage f (parameterProjection x)
theorem liftedTorusAverage_contDiff {f : Lift P → ℝ}
    (hf : Sm f) : Sm $ liftedTorusAverage f :=
  (torusAverage_contDiff hf).comp contDiff_fst
def liftedPressureMass (f : Lift P → ℝ)
    (x : Lift P) := pressureMass f x.slowPair
abbrev insertSlow : P →L[ℝ] Lift P :=
  parameterInclusion.comp (inr ℝ ℝ P)
end
end MeanMomentBounds

-- === NavierStokes.MeanIncrementBounds ===
namespace MeanIncrementBounds
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {s : StripData D} {x : D}
theorem lineDeriv_eq {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f} {g} {v} {a : E} (hf : DfAt f x)
    (hg : HasDerivAt g a 0) (he : ∀ t : ℝ, f (x + t • v) = g t) : rDeriv f x v = a :=
  (hf.hasFDerivAt.hasLineDerivAt v).unique (funext he ▸ hg :)
end MeanIncrementBounds

end

noncomputable section
open Filter Function MeasureTheory Set Finset
