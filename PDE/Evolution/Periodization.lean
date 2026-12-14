import PDE.FourierElliptic.CylindricalWaves

/-!
# Lattice periodization and localization

Uniform wave classes, copy sums over locally finite cells, polar-radius maps, lattice shifts of
unit-periodic fields, periodization near the unit cube, time switches, cylinder cutoffs,
nearest-lattice-point representatives, clock windows and rotation fields.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
open scoped ContDiff Topology
namespace NavierStokes
open WeightedClasses
open RadialSplit (point_assoc tail_assoc)

noncomputable section
open scoped Interval
open Filter Function MeasureTheory Set MeanMomentBounds PhysicalMeanDomain
open PressureStream in
theorem PhysicalMeanDomain.lift_slow_jets {S F}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
    s {U} (hU : IsOpen U)
    (hSU : MapsTo (Prod.slowPair : Lift S → S) s.domain U) {α} {f : ℕ → S → F}
    (hf : UnweightedClass (localSlowStripData hU s.scaleBounds) α f) :
    UnweightedClass s α (fun n x ↦ f n x.slowPair) :=
  (hf.precomp_linear $ .snd ℝ ℝ S ∘L parameterProjection).restrict_growth
    (fun _ _ ↦ And.imp_left (hSU ·)) (fun n x _ ↦ by
      simpa [JetContext.pullback, StripData.growth, localSlowStripData, slowStripData] using s.slow_le_growth n x)
    fun _ _ ↦ le_rfl

end

noncomputable section
open Filter Function MeasureTheory Set
namespace PeriodizedWaveBounds
abbrev IndexedJets {D E I} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : StripData D) (K : ℕ → I → Set D) (w : ℕ → I → D → ℝ) α
    (f : ℕ → I → D → E) :=
  s.Jets Prod.fst (fun i ↦ K i.1 i.2) (fun i ↦ w i.1 i.2) α (fun i ↦ f i.1 i.2)

end PeriodizedWaveBounds

-- === NavierStokes.LabelSumBounds ===
namespace LabelSumBounds
open PeriodizedWaveBounds Finset Complex Real
open HarmonicResidual (band_sub realAngularMean_add realCoefficients)
variable {N} {ι E : Type*} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev UniformClass s (w : ι → ℕ → D → ℝ) α
    (f : ι → ℕ → D → E) :=
  IndexedJets s (fun _ _ ↦ univ) (fun n l ↦ w l n) α (fun n l ↦ f l n)
abbrev UniformWaveClass s (P : ι → ℕ → D → ℝ) α
    (f : ι → ℕ → D → E) :=
  UniformClass s (fun l n ↦ s.waveWeight (P l n)) α f
variable {s P}
namespace UniformClass
variable {w α β} {f g : ι → ℕ → D → E} (hf : UniformClass s w α f)
include hf
theorem each l : MemClass s (w l) α (f l) :=
  hf.reindex fun n ↦ (n, l)
theorem smooth l n : SmOn (f l n) s.domain := hf.smooth_on (n, l)
theorem congr (hfg : ∀ l n, EqOn (f l n) (g l n) s.domain) :
    UniformClass s w α g :=
  hf.congr_on (fun _ ↦ s.isOpen_domain) $ by simp_all
abbrev mono_exponent (hba : β ≤ α) : UniformClass s w β f :=
  StripData.Jets.mono_exponent hf hba
abbrev add (hg : UniformClass s w α g) :
    UniformClass s w α (fun l n x ↦ f l n x + g l n x) :=
  WeightedJets.add hf hg
end UniformClass
end LabelSumBounds
end

noncomputable section
open Filter Function Set Real
-- === NavierStokes.PeriodizedWaveBounds ===
open Finset HarmonicCalculus
namespace PeriodizedWaveBounds
section
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*}
structure Cells (D : Type*) [TopologicalSpace D] (I : Type*) where
  carrier : ℕ → I → Set D
  closed : ∀ n i, IsClosed $ carrier n i
  locallyFinite : ∀ n, LocallyFinite $ carrier n
  unique : ∀ n i j x, x ∈ carrier n i → x ∈ carrier n j → i = j
def Cells.preimages {X} [TopologicalSpace X] (K : Cells D I)
    {view : ℕ → X → D} (hview : ∀ n, Continuous (view n)) : Cells X I where
  carrier n i := view n ⁻¹' K.carrier n i
  closed n i := (K.closed n i).preimage (hview n)
  locallyFinite n := (K.locallyFinite n).preimage_continuous (hview n)
  unique n i j z := K.unique n i j (view n z)

def copySum (f : I → D → E) x := ∑' i, f i x
theorem copySum_smoothOn {f : I → D → E} {K} {U}
    (hK : LocallyFinite K) (hs : ∀ i, support (f i) ⊆ K i)
    (_hU : IsOpen U) (hf : ∀ i, SmOn (f i) U) : SmOn (copySum f) U :=
  fun x hx ↦
  let ⟨_, hI⟩ := (hK.subset hs).exists_finset_support x
  (ContDiffWithinAt.sum fun i _ ↦ hf i x hx).congr_of_eventuallyEq_insert (nhdsWithin_le_nhds $ hI.mono fun _ ↦ tsum_eq_sum')
theorem zero_germ_of_support {K} (hK : IsClosed K) {f : D → E}
    (hf : support f ⊆ K) {x} (hx : x ∉ K) : GermEq x f fun _ ↦ 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (hx $ closure_minimal hf hK ·)

section
variable {K : Cells D I} {n} {f : I → D → E} (hs : ∀ i, support (f i) ⊆ K.carrier n i)
include hs
theorem copySum_germ {i x}
    (hx : x ∈ K.carrier n i) : copySum f =ᶠ[𝓝 x] f i := by
  filter_upwards [(K.locallyFinite n).eventually_subset (K.closed n) x] with y hy
  exact tsum_eq_single i fun j ↦ Not.imp_symm fun hn ↦
    K.unique n j i x (hy $ hs j hn) hx

theorem copySum_zero_germ {x}
    (hx : ∀ i, x ∉ K.carrier n i) : copySum f =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [(K.locallyFinite n).eventually_subset (K.closed n) x] with y hy
  simp [copySum, of_not_not (hx _ $ hy $ hs _ ·)]

end

/-- A copy sum agrees near the point with the unique selected copy, or with zero outside the cells. -/
theorem copySum_cover {K : Cells D I} {n} {f : I → D → E}
    (hs : ∀ i, support (f i) ⊆ K.carrier n i) x :
    (∃ i, x ∈ K.carrier n i ∧ GermEq x (copySum f) (f i)) ∨
      ((∀ i, x ∉ K.carrier n i) ∧ GermEq x (copySum f) 0) :=
  (exists_or_forall_not _).imp (.imp fun _ hi ↦ ⟨hi, copySum_germ hs hi⟩) fun h ↦ ⟨h, copySum_zero_germ hs h⟩

end
end PeriodizedWaveBounds
-- === NavierStokes.PhysicalClassBounds ===
namespace PhysicalClassBounds
open PhysicalGraphBounds
open PolarCharts (radius)
variable (x : CartesianPoint) {ι : Type*}
def cylindricalMap : MeanPoint :=
  ((radius x.1.1, x.1.2), x.2)
abbrev cylindricalDomain (a b : ℝ) : Set CartesianPoint := (·.1.1) ⁻¹' annulus a b
section
variable {a b : ℝ}
section
variable (ha : 0 < a)
include ha
/-- One compact annulus controls the jets of all the radial readouts. -/
theorem cylindricalLift_jets_family {ι V} [Finite ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ι → Plane → V} (hf : ∀ i, SmOn (f i) {y | y ≠ 0}) :
    UniformlyBoundedJets (fun _ ↦ cylindricalDomain a b) (fun i x ↦ f i x.1.1) :=
  (UniformlyBoundedJets.of_compact axisFree_open hf (isCompact_annulus ..)
      $ annulus_axisFree ha).precomp_linear $ .fst ℝ Plane R2 ∘L .fst ℝ _ Plane

end
end
end PhysicalClassBounds
-- === NavierStokes.PhysicalResidualNaturality ===
namespace PhysicalResidualNaturality
open Complex
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E] {e : EquivR D E} {U l br}
namespace ScaledOn
theorem mul {a b} {f v : D → ℝ} {g w}
    (hf : ScaledOn U e a f g) (hv : ScaledOn U e b v w) : ScaledOn U e (a*b) (f*v) (g*w) :=
  by simp_all [ScaledOn, mul_mul_mul_comm]
theorem smul {a} {f : D → ℝ} {g}
    (hf : ScaledOn U e a f g) (b : ℝ) : ScaledOn U e a (b • f) $ b • g :=
  by simp_all [ScaledOn, mul_left_comm]
end ScaledOn
end PhysicalResidualNaturality
end

noncomputable section
open Filter Function MeasureTheory Set ProblemStatement Real SmoothCutoffs SpatialCurl
-- === NavierStokes.CompactForceDecay ===
namespace CompactForceDecay
open Finset
variable (n : Fin 3 → ℤ) {V : Type*}
def integerShift :=
  ∑ i, n i • coordinateVector i
@[simp] theorem integerShift_apply j :
    integerShift n j = (n j : ℝ) := by
  simp [integerShift, coordinateVector, Pi.single_apply]
theorem periodic_integerShift {g : SpaceTime → V}
    (hg : UnitSpatialPeriodsOn univ g) t n :
    Periodic (fun x ↦ g (t, x)) (integerShift n) :=
  sum_induction _ _ (fun _ _ ↦ .add_period) (by simp) fun i _ ↦ .zsmul (hg t trivial · i) _
end CompactForceDecay
-- === NavierStokes.PeriodicLocalization ===
namespace PeriodicLocalization
variable {r : ℝ} {V} [NormedAddCommGroup V] (f : SpaceTime → V)
abbrev lattice : (Fin 3 → ℤ) → Space := CompactForceDecay.integerShift
def translate n (z : SpaceTime) :=
  f (z.1, z.2 - lattice n)
def periodize z :=
  ∑' n, translate f n z
def innerCube (r : ℝ) : Set Space := {x | ∀ i, |x i| < 1 - r}
open ContinuousAt CompactForceDecay Int
theorem periodize_eventuallyEq {f : SpaceTime → V}
    (hf : ∀ z ∈ support f, ∀ i, |z.2 i| ≤ r) {z} (hz : z.2 ∈ innerCube r) :
    periodize f =ᶠ[𝓝 z] f := by
  filter_upwards [eventually_all.2 fun i ↦ eventually_lt (by fun_prop : ContinuousAt (|·.2 i|) z) continuousAt_const $ hz i] with w hw
  refine (tsum_eq_single 0 fun n hn ↦ by_contra fun h ↦ hn $ funext fun i ↦ abs_lt_one_iff.1 ?_).trans $ by simp [translate, integerShift]
  have := hf _ h i
  rify
  simp_all
  grind
end PeriodicLocalization
-- === NavierStokes.TimeLocalization ===
abbrev AxisBlowup (u : VelocityField) :=
  Tendsto (fun t : ℝ ↦ ‖u (t, 0)‖) (𝓝[<] 1) atTop

-- === NavierStokes.SpatialLocalization ===
namespace SpatialLocalization
open PeriodicLocalization
variable (x : Space) {V} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : VelocityField) (p : PressureField) {z : SpaceTime}
  (hz : z.2 ∈ innerCube (1 / 4))
def radialSquare := x 0 ^ 2 + x 1 ^ 2
def cutoffProfile (p : R2) :=
  cutoff (16 * p.1) * cutoff (4 * p.2)
def spatialCutoff :=
  cutoffProfile (radialSquare x, x 2)
def supportCylinder :=
  {x | radialSquare x ≤ 1 / 16 ∧ |x 2| ≤ 1 / 4}
theorem continuous_cylinderCoordinates : Continuous fun x ↦ (radialSquare x, |x 2|) := by
  fun_prop [radialSquare]
theorem isClosed_supportCylinder : IsClosed supportCylinder :=
  (isClosed_Iic.prod isClosed_Iic).preimage continuous_cylinderCoordinates
theorem isCompact_supportCylinder : IsCompact supportCylinder := by
  refine (isCompact_closedBall (0 : Space) 1).of_isClosed_subset isClosed_supportCylinder ?_
  rintro x ⟨hx, hz⟩
  apply mem_closedBall_zero_iff.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, sqrt_le_iff]
  simp only [Real.norm_eq_abs, sq_abs]
  unfold radialSquare at hx
  have h2 : x 2 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x 2)) hz 2
  exact ⟨zero_le_one, by linarith⟩
theorem spatialCutoff_support_subset : support spatialCutoff ⊆ supportCylinder := by
  intro x hx
  constructor
  all_goals grind [cutoff_zero_of_one_le_abs, mul_ne_zero_iff.mp hx]
theorem supportCylinder_coordinate_bound {x} (hx : x ∈ supportCylinder)
    i : |x i| ≤ 1 / 4 := by
  fin_cases i <;> simp_all [supportCylinder, radialSquare, abs_le] <;> constructor <;> nlinarith
def plateau : Set Space := {x | radialSquare x < 1 / 32 ∧ |x 2| < 1 / 8}
theorem zero_mem_plateau : (0 : Space) ∈ plateau := by
  norm_num [plateau, radialSquare]
theorem spatialCutoff_eventually_one {x} (hx : x ∈ plateau) :
    GermEq x spatialCutoff fun _ ↦ 1 := by
  filter_upwards [((isOpen_Iio.prod isOpen_Iio).preimage continuous_cylinderCoordinates).mem_nhds hx] with y hy
  unfold spatialCutoff cutoffProfile
  simp_all [radialSquare, abs_lt]
  rw [cutoff_one_of_abs_le, cutoff_one_of_abs_le, one_mul]
  all_goals apply max_le
  all_goals nlinarith
theorem plateau_subset_innerCube : plateau ⊆ innerCube (1 / 4) := by
  intro x hx i
  grind [supportCylinder_coordinate_bound, plateau, supportCylinder]

abbrev cutField (f : SpaceTime → V) : SpaceTime → V :=
  fun z ↦ spatialCutoff z.2 • f z

theorem cutField_supported (f : SpaceTime → V) :
    ∀ z ∈ support (cutField f), ∀ i, |z.2 i| ≤ 1 / 4 :=
  fun _ hz ↦ supportCylinder_coordinate_bound $
    spatialCutoff_support_subset $ left_ne_zero_of_smul hz
def cutPotential := cutField A
def cutPressure (p : PressureField) := cutField p
def cutVelocity :=
  spatialCurl $ cutPotential A
def periodicVelocity :=
  spatialCurl $ periodize $ cutPotential A
def periodicPressure p :=
  periodize $ cutPressure p
include hz
theorem periodicPressure_eventuallyEq_cut :
    periodicPressure p =ᶠ[𝓝 z] cutPressure p :=
  periodize_eventuallyEq (cutField_supported p) hz
end SpatialLocalization
-- === NavierStokes.PeriodicResidualLimits ===
namespace PeriodicResidualLimits
variable (x : Space)
def nearestIndex := fun i ↦ round $ x i
def representative :=
  x - CompactForceDecay.integerShift (nearestIndex x)
end PeriodicResidualLimits
-- === NavierStokes.PeriodicPhaseAssembly ===
namespace PeriodicPhaseAssembly
def intervalCutoff a b d x :=
  smoothTransition ((x - (a - 2 * d)) / d) *
    smoothTransition ((b + 2 * d - x) / d)
structure ClockWindow where
  lower : Plane
  upper : Plane
  padding : ℝ
  padding_pos : 0 < padding
namespace ClockWindow
variable (w : ClockWindow) {z : Plane}
def core :=
  Icc w.lower.1 w.upper.1 ×ˢ Icc w.lower.2 w.upper.2
def outer :=
  Icc (w.lower.1 - 2 * w.padding) (w.upper.1 + 2 * w.padding) ×ˢ
    Icc (w.lower.2 - 2 * w.padding) (w.upper.2 + 2 * w.padding)
def cutoff (z : Plane) :=
  intervalCutoff w.lower.1 w.upper.1 w.padding z.1 *
    intervalCutoff w.lower.2 w.upper.2 w.padding z.2
theorem core_compact : IsCompact w.core := isCompact_Icc.prod isCompact_Icc
theorem core_subset_outer : w.core ⊆ w.outer := by
  unfold core outer
  gcongr <;> linarith [w.padding_pos]
theorem cutoff_support : support w.cutoff ⊆ w.outer := by
  intro z
  simp [cutoff, intervalCutoff, w.padding_pos]
  grind [outer]
theorem cutoff_germ (hz : z ∈ w.core) : GermEq z w.cutoff (fun _ ↦ 1) := by
  filter_upwards [Metric.ball_mem_nhds z w.padding_pos] with y hy
  simp_all [dist]
  unfold cutoff intervalCutoff
  simp (disch := rw [one_le_div w.padding_pos]; grind [core]) [smoothTransition.one_of_one_le]
end ClockWindow
end PeriodicPhaseAssembly
-- === NavierStokes.DirectAngularDiagonal ===
namespace PhysicalPolarChart
open CylindricalResidual
def rotationMap (y : Plane) : LinR Space Space :=
  (y.1 / PolarCharts.radius y) • horizontal + (y.2 / PolarCharts.radius y) • connection + vertical
end PhysicalPolarChart

end
end NavierStokes
