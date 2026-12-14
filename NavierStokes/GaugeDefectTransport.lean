import NavierStokes.WaveInteraction
import PDE.Evolution.Periodization

/-!
# Gauge transport and defect bounds

Radial-shell state fluxes, the variable-gauge mean reconstruction and its moment balances, rank
defects, label sums, alias decay, signed mean gain, debt increments, localized waves, periodic
phase assembly, the final slow base with its endpoint and tail gauge potential, and the mixed
periodic candidate assembly.
-/

open scoped ContDiff Topology
namespace NavierStokes
open WeightedClasses
open RadialSplit (point_assoc tail_assoc)

noncomputable section
open scoped Interval
open Filter Function MeasureTheory Set MeanMomentBounds MeanRankUpdate PhysicalMeanDomain SimilarityCoordinates
namespace LocalRankDefect
open PressureStream MeanIncrementBounds
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
def positiveDomain (U : Set P) : Set (Lift P) :=
  {x | 0 < x.radialCoord} ∩ slowDomain U
theorem positiveDomain_open {U : Set P} (hU : IsOpen U) : IsOpen $ positiveDomain U :=
  (isOpen_lt continuous_const continuous_fst.fst).inter $ slowDomain_open hU
structure LocalOperators (U : Set P) (o : Operators $ Lift P) : Prop where
  radius_eq : o.radius = fun x ↦ x.radialCoord
  radialProfile : SmOn o.radialProfile $ positiveDomain U
end LocalRankDefect

namespace TemporalMeanUpdate
open TorusAverages SmoothFourierData TorusInverse PressureStream SmoothFamilyTorusInverse UniformFourierAlias ParametricTorusInverse
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The temporal inverse and its transport equation require regularity only on the chosen torus. -/
theorem temporal_inverse_slice {U} {f : Lift S → ℝ}
    (hf : SmOn f (slowDomain U)) (hp : PeriodicOn U f) {p : ℝ × S} (hs : p.2 ∈ U) :
    let F := slice (complexify (centered f)) p
    let J := directionalInverse .temporal (coefficient F)
    Sm J ∧ UnitPeriodic J ∧ squareAverage J = 0 ∧ dirDiff (vector .temporal) J = F :=
  let ⟨hF, hP, hM⟩ := centered_fourier (VariableGaugeMean.freezeSlow_contDiff hs hf) fun r _ ↦ hp r _ hs
  have hs := slice_smooth hF p
  have h := rapid_coefficient hs $ hP p
  ⟨contDiff_infty.mpr (contDiff_series_nat · $ h.inverseCoeff _),
    fun _ _ ↦ directionalInverse_periodic ..,
    directionalInverse_average _ h,
    funext $ inverse_solves_smooth_periodic _ hs (hP p) $ hM p⟩
end TemporalMeanUpdate

namespace DefectIncrementBounds
open MeanIncrementBounds Class PressureStream LocalRankDefect
section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
/-- A smooth field supported on radial shells, with optional torus periodicity. -/
structure GaugeShell (periodic : Bool) (U : Set P) (lo hi : ℕ → P → ℝ)
    (f : ScalarField (Lift P)) : Prop where
  smooth : SmoothOn (slowDomain U) f
  shell : match periodic with
    | false => (∀ n, SupportedBetween (lo n) (hi n) U (f n))
    | true => (∀ n, SupportedBetween (lo n) (hi n) U (f n)) ∧ ∀ n, PeriodicOn U (f n)

/-- Per-band wall bounds for differential operators that preserve radial support. -/
structure ShellChart (U : Set P) (lo hi : ℕ → P → ℝ) : Prop where
  isOpen : IsOpen U
  lower : ∀ n, ContinuousOn (lo n) U
  upper : ∀ n, ContinuousOn (hi n) U
  positive : ∀ n s, s ∈ U → 0 < lo n s

abbrev PositivePeriodicOn (U : Set P) (f : ScalarField (Lift P)) :=
  ∀ n R, 0 < R → ∀ s, s ∈ U → SmoothFourierData.UnitPeriodic (fun Y ↦ f n ((R, s), Y))

/-- The base is smooth on positive radii, with the extra torus condition
only when reconstructing a periodic field. -/
abbrev BaseOn (periodic : Bool) (U : Set P) (m : Triple (Lift P)) :=
  let sm := SmoothTriple (positiveDomain U) m
  if periodic then sm ∧ Triple.All (PositivePeriodicOn U) m else sm

namespace GaugeShell
variable {periodic : Bool} {U : Set P} {lo hi lo' hi' : ℕ → P → ℝ} {f : ScalarField (Lift P)}

theorem of_parts (hs : SmoothOn (slowDomain U) f)
    (hb : (∀ n, SupportedBetween (lo n) (hi n) U (f n)))
    (hp : periodic = true → ∀ n, PeriodicOn U (f n)) : GaugeShell periodic U lo hi f :=
  ⟨hs, by grind⟩

section
variable (hf : GaugeShell periodic U lo hi f)
include hf
theorem supported :
    ∀ n, SupportedBetween (lo n) (hi n) U (f n) := by
  cases hf
  cases periodic
  all_goals simp_all

theorem periodic_of (hp : periodic = true) :
    ∀ n, PeriodicOn U (f n) := by
  cases hf
  simp_all

theorem frozen n {s} (hs : s ∈ U) :
    Sm (freezeSlow s (f n)) ∧ RadialAlias.RadiallySupported (lo n s) (hi n s)
      (freezeSlow s (f n)) :=
  ⟨VariableGaugeMean.freezeSlow_contDiff hs $ hf.smooth n, (hf.supported n).freeze hs⟩

theorem enlarge 
    (hl : ∀ n x, x ∈ U → lo' n x ≤ lo n x) (hr : ∀ n x, x ∈ U → hi n x ≤ hi' n x) :
    GaugeShell periodic U lo' hi' f :=
  of_parts hf.smooth (hf.supported · |>.enlarge (hl _) $ hr _) hf.periodic_of

theorem directional (hU : IsOpen U)
    (hl : ∀ n, ContinuousOn (lo n) U) (hr : ∀ n, ContinuousOn (hi n) U) (v : ℕ → Lift P) :
    GaugeShell periodic U lo hi fun n x ↦ rDeriv (f n) x (v n) := by
  rcases slowDomain_open hU with ho
  apply of_parts (fun n ↦ hf.smooth.directional ho (v n) n) _
    fun hp n R s hs Y k ↦ by
      simpa only [torusPoint_add] using DFunLike.congr_fun (JetBounds.fderiv_translate $ by
        filter_upwards [ho.mem_nhds hs] with x hx
        simpa [torusPoint_add] using hf.periodic_of hp n x.radialCoord _ hx x.2 k) (v n)
  intro n x hx hn
  contrapose hn
  simp [(radialSupport_zero_germ hU (hl n) (hr n) (hf.supported n) hx hn).fderiv_eq]
end

protected abbrev periodic (hf : GaugeShell true U lo hi f) := hf.shell.2

variable {g : ScalarField (Lift P)}

section
variable (hf : GaugeShell periodic U lo hi f)
include hf

theorem add (hg : GaugeShell periodic U lo hi g) : GaugeShell periodic U lo hi (f + g) :=
  of_parts (hf.smooth.add hg.smooth)
    (fun n x ↦ by grind [supported hf n x, supported hg n x, Pi.add_def])
    fun hp ↦ by
      have := periodic_of hf hp
      have := periodic_of hg hp
      simp_all [PeriodicOn, SmoothFourierData.UnitPeriodic]

theorem mul_left
    (hs : SmoothOn (slowDomain U) (g * f))
    (hg : periodic = true → ∀ n R s, s ∈ U → R ∈ Icc (lo n s) (hi n s) →
      SmoothFourierData.UnitPeriodic (fun Y ↦ g n ((R, s), Y))) :
    GaugeShell periodic U lo hi (g * f) :=
  of_parts hs (hf.supported · |>.mul_left _) fun hp n R s hs Y k ↦ by
    grind [hf.periodic_of hp n R s hs, hf.supported n, SmoothFourierData.UnitPeriodic, Pi.mul_def]

theorem band_mul (c : Nseq) : GaugeShell periodic U lo hi fun n x ↦ c n * f n x :=
  hf.mul_left (contDiffOn_const.mul $ hf.smooth ·) $ by
    unfold SmoothFourierData.UnitPeriodic
    simp

theorem radial_mul {φ} (hphi0 : Sm φ) :
    GaugeShell periodic U lo hi (fun n x ↦ φ x.radialCoord * f n x) := hf.mul_left ((hphi0.comp_contDiffOn contDiffOn_fst.fst).mul $ hf.smooth ·) $ by
    unfold SmoothFourierData.UnitPeriodic
    simp

theorem smul (c : ℝ) : GaugeShell periodic U lo hi (c • f) :=
  hf.band_mul fun _ ↦ c

theorem neg : GaugeShell periodic U lo hi (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

theorem sub (hg : GaugeShell periodic U lo hi g) : GaugeShell periodic U lo hi (f - g) :=
  hf.add hg.neg

end

section
variable (hf : GaugeShell periodic U lo hi f)
include hf

theorem coefficient_mul (C : ShellChart U lo hi) (hg : SmoothOn (positiveDomain U) g)
    (hgper : periodic = true → PositivePeriodicOn U g) : GaugeShell periodic U lo hi (g * f) :=
  hf.mul_left
    (fun n x hx ↦ ContDiffAt.contDiffWithinAt $ if hr : x.radialCoord ∈ Icc _ _ then
      ((hg n).mul ((hf.smooth n).mono inter_subset_right)).contDiffAt_open (positiveDomain_open C.isOpen) ⟨(C.positive n _ hx).trans_le hr.1, hx⟩
    else contDiffAt_const.congr_of_eventuallyEq $
      (radialSupport_zero_germ C.isOpen (C.lower n) (C.upper n) (hf.supported n) hx hr).mono
        fun _ ↦ mul_eq_zero_of_right _)
    fun hp n R s hs hR ↦ hgper hp n R ((C.positive n s hs).trans_le hR.1) s hs

section
variable (C : ShellChart U lo hi)
include C

section
variable (o : Operators (Lift P))
theorem dz : GaugeShell periodic U lo hi (o.dz f) :=
  (hf.directional C.isOpen C.lower C.upper _).band_mul o.epsilon

theorem time : GaugeShell periodic U lo hi (o.time f) := by apply_rules [add, neg, band_mul, directional, C.1, C.2, C.3]

end
variable {o : Operators (Lift P)} (ho : LocalOperators U o)
include ho

theorem inv_mul : GaugeShell periodic U lo hi (o.invRadius * f) := by
  cases o
  cases ho
  subst_vars
  exact hf.coefficient_mul C (fun _ ↦ contDiffOn_fst.fst.inv fun _ ↦ ne_of_gt ∘ And.left) fun _ _ _ _ _ _ _ _ ↦ rfl

variable (hp : periodic = true → PositivePeriodicOn U (fun _ ↦ o.radialProfile))
include hp

theorem dr : GaugeShell periodic U lo hi (o.dr f) := by
  cases id C
  apply_rules [add, band_mul, coefficient_mul, directional, fun _ ↦ ho.radialProfile]

theorem radialDiv c : GaugeShell periodic U lo hi (o.radialDiv c f) :=
  (hf.dr C ho hp).add $ (hf.inv_mul C ho).smul c

theorem viscosity c : GaugeShell periodic U lo hi (o.viscosity c f) := by
  apply_rules [dz, dr, inv_mul, sub, add, band_mul]

end
end

variable (C : ShellChart U lo hi)
include C

abbrev channel (m : Triple (Lift P)) (i : Fin 3) :=
  ![m.radial, m.angular, m.axial] i

section
variable {base m} (hm : Triple.All (GaugeShell periodic U lo hi) m)
    (hb : BaseOn periodic U base)
include hm hb

/-- The same closure proof applies to every pair of mean components. -/
theorem cross_component i j :
    GaugeShell periodic U lo hi (crossDelta (channel base i) (channel base j) (channel m i) (channel m j)) := by
  have holds {Q} {m : Triple $ Lift P} (h : Triple.All Q m) k :
      Q (channel m k) := by
    cases h
    fin_cases k <;> assumption
  rcases holds hm i with hi
  rcases holds hm j with hj
  exact ((hj.coefficient_mul C (holds (by grind) i) fun h ↦ holds (by grind) i).add
    $ mul_comm (channel m i) _ ▸ hi.coefficient_mul C (holds (by grind) j) fun h ↦ holds (by grind) j).add $
    hj.mul_left (hi.smooth.mul hj.smooth) fun h n R s hs _ ↦ hi.periodic_of h n R s hs

theorem diag_component i :
    GaugeShell periodic U lo hi (diagDelta (channel base i) (channel m i)) := by
  simpa [two_smul, mul_comm] using cross_component C hm hb i i

theorem theta_axial :
    GaugeShell periodic U lo hi (MeanIncrementBounds.thetaAxial base m) := by
  simpa [thetaAxial, mul_comm] using
    cross_component C hm hb 2 1
end

open Triple in
theorem gr {o} (ho : LocalOperators U o)
    (hop : periodic = true → PositivePeriodicOn U (fun _ ↦ o.radialProfile))
    {base m}
    (hm : All (GaugeShell periodic U lo hi) m)
    (hb : BaseOn periodic U base) {W}
    (hW : ∀ i j, GaugeShell periodic U lo hi (W i j)) :
    GaugeShell periodic U lo hi (gr o base m W) := by
  apply_rules [hm.radial, diag_component C hm hb 0, diag_component C hm hb 1, cross_component C hm hb 0 2, time, radialDiv, dz, viscosity, inv_mul, neg, add]

end GaugeShell
end
end DefectIncrementBounds

-- === NavierStokes.StateMomentBalances ===
namespace GaugeMomentBalances
open DefectIncrementBounds
variable {S} [NormedAddCommGroup S] [NormedSpace ℝ S]

abbrev FixedShell periodic a b (U : Set S) :=
  GaugeShell periodic U (fun _ _ ↦ a) (fun _ _ ↦ b)

end GaugeMomentBalances

namespace StateMomentBalances
open CorrectionState MeanIncrementBounds
open PressureStream (torusAverage_contDiff TorusPeriodicLift torusAverage pressureMass torusAverage_slow_mul)
variable {S} [NormedAddCommGroup S] [NormedSpace ℝ S] {u R Z T : ScalarField (Lift S)}
abbrev meanBar (f : ScalarField (Lift S)) := liftedTorusAverage ∘ f
namespace AuxiliaryAverage
theorem average_derivative {f : Lift S → ℝ} (hf : Sm f)
    (hp : TorusPeriodicLift f) v q :
    torusAverage (rDeriv f · v) q = rDeriv (torusAverage f) q v.parameter := by
  have havg x : TorusAverages.squareAverage (fun Y ↦ f $ x + PressureStream.torusInclusion Y) = liftedTorusAverage f x := by
    simpa [Prod.add_def, add_comm] using! SmoothFourierData.squareAverage_translate (hp _ _) _
  rcases ParametricTorusInverse.squareAverage_fderiv 1 PressureStream.torusInclusion hf (q, 0) v with h
  simp only [havg] at h
  erw [fderiv_comp _ ((torusAverage_contDiff hf).diff q) differentiableAt_fst] at h
  simp_all [fderiv_fst]
  rfl

open PressureStream (graphDr radialVector) in
theorem averaged_graphDr {f : Lift S → ℝ} (hf : Sm f) (hp : TorusPeriodicLift f)
    k (v : Plane) q :
    torusAverage (graphDr k ((0 : S), v) f) q = deriv (fun r ↦ torusAverage f (r, q.2)) q.1 :=
  (average_derivative hf hp (radialVector k _ (q, 0)) q).trans $ by
    simpa [radialVector, comp_def] using
      (((torusAverage_contDiff hf).diff q).hasFDerivAt.comp q.1 $ hasFDerivAt_prodMk_left _ q.2).hasDerivAt.deriv.symm

end AuxiliaryAverage
def averaged (f : ScalarField $ Lift S) :=
  fun n ↦ torusAverage $ f n
def nativeOperators r ε fast (z t : S) v :=
  graphOperators r ε fast (z, 0) (t, 0) v

abbrev fluxResidual := @Operators.flux (Lift S) _ _
abbrev FluxFields {F : Type*} (Valid : F → Prop) u R Z T :=
  Valid u ∧ Valid R ∧ Valid Z ∧ Valid T
protected abbrev FluxFields.axial {F} {Valid : F → Prop} {u R Z T}
    (h : FluxFields Valid u R Z T) := h.2.2.1

section
variable (c : Context (Lift S)) (u : State (Lift S))
def thetaAxialFlux :=
  thetaAxial c.base u.mean + u.covariance 2 1
def axialAxialFlux :=
  axialAxial c.base u.mean + u.covariance 2 2
end
theorem state_radialMoment_eq k f n (s : S) :
    radialMoment k f n s =
      IntegratedMeanBalances.radialMoment k (averaged f n) s :=
  integral_congr_ae $ .of_forall fun _ ↦ torusAverage_slow_mul (·.1 ^ k) _ _

theorem radialMoment_congr_fiber k n (s : S) {f g}
    (h : ∀ R Y, f n ((R, s), Y) = g n ((R, s), Y)) : radialMoment k f n s = radialMoment k g n s := liftedPressureMass_fiberLocal _ _ s (by simp_all) 0 0

end StateMomentBalances

namespace SignedMeanGain
open MeanIncrementBounds StateMomentBalances
variable {S} [NormedAddCommGroup S] [NormedSpace ℝ S] {U f g}
    (hf : SmoothOn (slowDomain U) f) (hg : SmoothOn (slowDomain U) g)
    (n : ℕ) {x : PressureStream.Lift S} (hx : x.slowPair ∈ U)
include hf hg hx
section
open AuxiliaryAverage
theorem meanBar_add_on :
    meanBar (f + g) n x = meanBar f n x + meanBar g n x := by
  apply_rules [FourierAlias.torusMean_add, torus_slice_continuous]
theorem meanBar_sub_on :
    meanBar (f - g) n x = meanBar f n x - meanBar g n x := FourierAlias.torusMean_sub
    (torus_slice_continuous (hf n) hx) $ torus_slice_continuous (hg n) hx
end
end SignedMeanGain

-- === NavierStokes.VariableGaugeMean ===
namespace GaugeAliasDecay
def fiberShell {S} (a b : ℝ) (s : S) : Set (PressureStream.Lift S) :=
  {z | z.radialCoord ∈ Icc a b ∧ z.slowPair = s}
open ChartScales TemporalStateCoherence
theorem pow_index_inv_le {b q : ℝ} (hb : 1 ≤ b) (hq : 0 < q)
    {i j k} (h : i ≤ j + k) : (b ^ j * q)⁻¹ ≤ b ^ k * (b ^ i * q)⁻¹ := by
  field_simp
  rw [← pow_add]
  gcongr

section
variable {D} [NormedAddCommGroup D] [NormedSpace ℝ D] (s : StripData D)

theorem bandBound_of_tail {f : Nseq} {β A} {N p} (hA : 0 ≤ A)
    (htail : ∀ n, N ≤ n → ‖f n‖ ≤ A * (s.epsilon n ^ β * s.slow n ^ p)) : BandBound s β f := by
  choose B hAB hB using JetBounds.finite_prefix_ub _ A N
  refine ⟨B, hA.trans hAB, p, fun n ↦ ?_⟩
  have := s.epsilon_pos n
  have := s.one_le_slow n
  rw [mul_assoc]
  rcases le_total n N with hn | hn
  exact (div_le_iff₀ $ by positivity).mp $ hB n hn
  exact (htail n hn).trans $ by gcongr

theorem band_clock_bound {h} (hh : 0 ≤ h) {index : ℕ → ℕ} {k}
    (hi : ∀ n, index n ≤ nativeIndex h n + k) :
    BandBound s 0 (fun n ↦ clock h n (index n)) := by
  apply bandBound_of_tail s (p := 0) (pow_pos Tg_pos k).le
  intro n hn
  simp [abs_of_pos, clock_pos]
  grw [clock, hi n, pow_add, mul_right_comm, ← timeCoefficient, timeCoefficient_le_one hh hn, one_mul]
  all_goals bound [Tg_one_lt, Q_pos n]
end

end GaugeAliasDecay

namespace VariableGaugeMean
open RadialPullback (normalizeSource powerChart physicalCutoff normalizeSource_supported liftChart normalizeSource_contDiff physicalCompact powerChart_eq normalizeSource_eq_formula)
open GaugeAliasDecay (bandBound_of_tail fiberShell pow_index_inv_le)
open PressureStream (physicalCompact_periodic_fiber pressureMass_contDiff pressureSource_regular torusAverage_slice_integrable torusAverage_sub torusFiber_eq)
open SupportedBetween (freeze)
open TemporalStateCoherence (clock clock_pos)
section
open JetBounds MeanIncrementBounds MeanIncrementBounds.Class Real TemporalMeanUpdate TransportPrimitive UniformFourierAlias
open ChartScales (S Q Q_pos Tg_pos Tg_one_lt nativeIndex timeCoefficient_inv_upper)
open CorrectionState hiding Lift
open PressureStream (graphDr physicalSpeed pressureMass radialVector rho_contDiff streamBeta streamGamma weightedSource Lift divideRadius rho)
open RadialAlias (RadiallySupported)
open MeanChartCompatibility (interiorCutoff_scale radialFrequency rho_scale temporalAtIndex physicalCutoff_scale)
open RadialPullback (physicalAlias physicalCompact_supported pullback_contDiff)
variable {e l L : ℝ} {E : Type}
section
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
section
def density {a b : ℝ} (hab : a < b) ell
    (z : Lift S) :=
  (ell z.slowPair)⁻¹ * rho hab (radialRatio ell z)
abbrev SupportedGauge (a b : ℝ) (ell : S → ℝ) U
    (f : Lift S → ℝ) :=
  SupportedBetween (ell · * a) (ell · * b) U f

abbrev GaugeOn periodic a b (ell : S → ℝ) U :=
  DefectIncrementBounds.GaugeShell periodic U (fun _ s ↦ ell s * a) (fun _ s ↦ ell s * b)

def compactPrimitive d a b M (ell : S → ℝ) (v : Plane)
    (f : Lift S → ℝ) z :=
  physicalCompact d (ell z.slowPair * a) (ell z.slowPair * b) M ((0 : S), v) f z
def pressureSource {a b : ℝ} (hab : a < b) ell
    f (z : Lift S) :=
  f z - density hab ell z * pressureMass f z.slowPair
def meanPressure (d : ℝ) {a b : ℝ} (M : ℝ) (hab : a < b) (ell : S → ℝ)
    v f :=
  compactPrimitive d a b M ell v $ pressureSource hab ell f
section
variable (d a b M : ℝ) (ell : S → ℝ) (v) (f : Lift S → ℝ)
def streamPotential :=
  divideRadius $ compactPrimitive d a b M ell v $ weightedSource f
def compactAlias z :=
  physicalAlias d (ell z.slowPair * a) (ell z.slowPair * b) M ((0 : S), v) f z
end

private theorem compactReadouts_freeze {d a b M ell v f} (z : Lift S) :
    compactPrimitive d a b M ell v f z =
      physicalCompact d (ell z.slowPair * a) (ell z.slowPair * b) M (0, v) (freezeSlow z.slowPair f) z ∧
    compactAlias d a b M ell v f z =
      physicalAlias d (ell z.slowPair * a) (ell z.slowPair * b) M (0, v) (freezeSlow z.slowPair f) z := by
  simpa using! ((compactReadouts_fiberLocal d M (ell · * a) (ell · * b) v).freeze f z).symm

theorem pressureFiber {s} (hab : a < b) {ell}
    f (hl : 0 < ell s) :
    let F := PressureStream.pressureSource (mul_lt_mul_of_pos_left hab hl) (freezeSlow s f)
    freezeSlow s (pressureSource hab ell f) = F ∧
      ∀ d M v (z : Lift S), z.slowPair = s →
        meanPressure d M hab ell v f z = physicalCompact d (ell s * a) (ell s * b) M (0, v) F z := by
  refine (fun hF ↦ ⟨hF, fun d M v z hz ↦ hF ▸ hz ▸ (compactReadouts_freeze z).1⟩) ?_
  funext z
  simp [pressureSource, density, radialRatio, freezeSlow, ← rho_scale hl, mul_div_cancel₀ _ hl.ne']
  rfl
end
end
section
structure GaugeData (S : Type) where
  radial : ReconstructionData
  length : ℕ → S → ℝ
section
variable {S} (g : GaugeData S)
protected abbrev GaugeData.inner := g.radial.inner
protected abbrev GaugeData.outer := g.radial.outer
protected abbrev GaugeData.inner_lt_outer := g.radial.inner_lt_outer
protected abbrev GaugeData.exponent := g.radial.exponent
protected abbrev GaugeData.frequency := g.radial.frequency
protected abbrev GaugeData.radialDirection := g.radial.radialDirection
end
def similarityGauge (h d : ℝ) {a b : ℝ} (M : ℝ) (hab : a < b) (index : ℕ → ℕ) :
    GaugeData Plane where
  radial :=
    { exponent := d, inner := a, outer := b, inner_lt_outer := hab,
      frequency := fun n ↦ radialFrequency n (index n) d M,
      radialDirection := TorusInverse.vector .radial }
  length := fun _ ↦ qLength $ 2 * h
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
section
variable (g : GaugeData S)
section
variable (c) (u : State (Lift S))
def reconstructState :=
  { u with
    pressure := fun n ↦
      meanPressure g.exponent (g.frequency n)
        g.inner_lt_outer (g.length n) g.radialDirection $ u.gr c n }
def pressureAliasState : Oscillation $ Lift S :=
  fun n p ↦ Pi.single 0 (-compactAlias g.exponent g.inner g.outer
    (g.frequency n) (g.length n) g.radialDirection
    (pressureSource g.inner_lt_outer (g.length n) $ u.gr c n) p.1)
end
section
variable (h : ℝ) (index : ℕ → ℕ)
include h index
def temporalPotential
    c
    (u : State $ Lift S) n :=
  streamPotential g.exponent g.inner g.outer (g.frequency n)
    (g.length n) g.radialDirection $ temporalAtIndex h n (index n) $ u.axialResidual c n
omit h index in
section
variable (axial : S × Plane) (c : Context $ Lift S)
abbrev streamIncrement 
    (angular potential : ScalarField $ Lift S) : Triple $ Lift S :=
  ⟨fun n ↦ streamBeta (c.epsilon n • axial) (potential n), angular,
    fun n ↦ streamGamma (physicalSpeed g.exponent $ g.frequency n)
       ((0 : S), g.radialDirection) (potential n)⟩
def temporalIncrementState
    (u : State $ Lift S) : Triple $ Lift S :=
  streamIncrement g axial c (fun n ↦ temporalAtIndex h n (index n) $ u.thetaResidual c n)
    (temporalPotential g h index c u)
end
section
variable (c : Context (Lift S)) (u : State (Lift S))
def temporalAxialDifference n z :=
  temporalAtIndex h n (index n) (u.axialResidual c n) z -
    (temporalIncrementState g h index 0 c u).axial n z
def temporalAliasState : Oscillation $ Lift S :=
  fun n p ↦ Pi.single 2 (-c.operators.fastTime (temporalAxialDifference g h index c u) n p.1)
end
def temporalStageState
    (axial : S × Plane) (c : Context $ Lift S)
    (u : State $ Lift S) : State $ Lift S :=
  reconstructState g c $ u.addIncrement (temporalIncrementState g h index axial c u) 0 0 0
    ⟨0, 0, temporalAliasState g h index c u⟩
variable (r)
def rankPotential
    (c : Context $ Lift S)
    (u : State $ Lift S) n :=
  streamPotential g.exponent g.inner g.outer (g.frequency n)
    (g.length n) g.radialDirection $ slowLift $ rankDesiredAxial r c u n
section
variable (axial) (c : Context (Lift S)) (u : State (Lift S))
def rankIncrementState : Triple (Lift S) :=
  streamIncrement g axial c (fun n ↦ slowLift $ rankAngular r c u n) (rankPotential g r c u)
def rankStageState :=
  reconstructState g c $ u.addIncrement (rankIncrementState g r axial c u) 0 0 0 ExcludedErrors.zero
end
end
end
end
section
open MeanChartCompatibility
variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
/-- The past and total integrals acquire the same Jacobian under radial dilation. -/
theorem transport_dilate {l u} (hl : 0 < l) {f g : Rfn}
    (he : ∀ t, f t = u * g (l * t)) :
    (∫ t in Iic 0, f t) = (u / l) * (∫ t in Iic 0, g t) ∧
    (∫ t, f t) = (u / l) * (∫ t, g t) := open Measure LinearOrderedField in by
  simp_all [integral_const_mul, integral_comp_mul_left, abs_of_pos hl, div_eq_mul_inv, mul_assoc]
  left
  simpa [smul_Iic hl] using setIntegral_comp_smul_of_pos volume g (Iic 0) hl

open RadialPullback in
theorem compactReadouts_pull {l a b d : ℝ} (hl : 0 < l) (ha : 0 < a)
    (hab : a < b) (hd : 0 < d) (P : LinR S T) k (M N : ℝ)
    (v w : Plane) (hshift : M • coverMap k v = (N * l ^ d) • w)
    ell (ell' : T → ℝ) {u} {z : Lift S}
    (hzl : 0 < ell z.slowPair) (hell : ell' (P z.slowPair) = l * ell z.slowPair)
    {F} G
    (hF : ∀ r Y, F ((r, z.slowPair), Y) = coverPull l P k u G ((r, z.slowPair), Y)) :
    let z' := ((l * z.radialCoord, P z.slowPair), coverMap k z.2)
    compactPrimitive d a b M ell v F z =
      (u / l) * compactPrimitive d a b N ell' w G z' ∧
    compactAlias d a b M ell v F z =
      u * compactAlias d a b N ell' w G z' := by
  intro z'
  rcases rpow_pos_of_pos hl d with hL
  simp at hshift
  rcases mul_pos hzl ha with hA
  let p := normalizedTransport d (ell z.slowPair * a) M v F z
  let q := normalizedTransport d (ell' z'.slowPair * a) N w G z'
  change p.1 - _ * p.2 =
    _ * (q.1 - _ * q.2) ∧
    _ * p.2 =
      _ * (_ * q.2)
  simp [z', hell, mul_assoc, ← physicalCutoff.eq_1, physicalCutoff_scale hl hA $ mul_lt_mul_of_pos_left hab hzl, show p = (u / l) • q from
    Prod.ext_iff.2 $ mul_div_cancel_right₀ (u / l) hL.ne' ▸ transport_dilate hL fun t ↦ by
      simp [hell, mul_assoc, powerChart_scale hl hA, liftChart, ← mul_add, mul_smul, smul_comm _ t, hshift, normalizeSource, sourceMultiplier, hF, coverPull, inverseChart, powerChart_scale hL $ rpow_pos_of_pos hA d, rpow_rpow_inv hl.le hd.ne', radialJacobian, mul_rpow_pos_left hl, rpow_sub_one hl.ne']
      field_simp]
  ring_nf
  trivial

end
section
variable {S} [NormedAddCommGroup S] [NormedSpace ℝ S] {a b d M : ℝ}
  (ha : 0 < a) (hab : a < b) (hd : 0 < d) {ell : S → ℝ} (v : Plane)
  {U} (hl : ∀ s ∈ U, 0 < ell s) {f} (hs : SupportedGauge a b ell U f)
include ha hab hd hl hs

theorem compactPrimitive_supportedGauge :
    SupportedGauge a b ell U $ compactPrimitive d a b M ell v f :=
  fun z hz hn ↦
    have := hl _ hz
    physicalCompact_supported (by positivity) (by gcongr) hd (hs.freeze hz) _ _ $
      hn ∘ (compactReadouts_freeze z).1.trans

theorem streamPotential_supportedGauge :
    SupportedGauge a b ell U $ streamPotential d a b M ell v f :=
  (compactPrimitive_supportedGauge ha hab hd v hl (hs.mul_left _) · · ∘ left_ne_zero_of_mul)
end

open WeightedRadialPrimitive RadialPullback
section
open LocalSignedRequest
theorem shellChart (U : SlowRegion coord) (ha : 0 < a) b :
    DefectIncrementBounds.ShellChart U.carrier
      (fun _ s ↦ qLength coord s * a) (fun _ s ↦ qLength coord s * b) := by
  constructor <;> intros <;> apply_rules [U.isOpen, (lcd U).continuousOn.mul_const _, mul_pos, lpos]

section
variable {coord a b} (U : SlowRegion coord)
theorem movingSupport_iff {f} :
    MovingSupport a b coord U.carrier f ↔ SupportedGauge a b (qLength coord) U.carrier f :=
  forall₃_congr fun _ hx _ ↦
    have := lpos U _ hx
    and_congr (le_div_iff₀' this) $ div_le_iff₀' this

theorem qLength_reference_bounds 
    (ha : 0 < a) (hab : a < b) :
    ∃ c e L, 0 < c ∧ c < e ∧ 0 < L ∧
      (∀ s ∈ U.carrier, 0 < qLength coord s) ∧
      (∀ s ∈ U.carrier, c ≤ qLength coord s * a) ∧
      (∀ s ∈ U.carrier, qLength coord s * b ≤ e) ∧
      (∀ s ∈ U.carrier, qLength coord s ≤ L) :=
  have := U.qlo_pos
  have upper s hs := sqrt_le_sqrt $ le_max_of_le_right (U.q_mem s hs).2
  ⟨_, _, _, by positivity, by gcongr; exact lt_max_of_lt_left $ lt_add_one _, by positivity, lpos U,
    fun s hs ↦ mul_le_mul_of_nonneg_right (sqrt_le_sqrt (U.q_mem s hs).1) ha.le,
    fun s hs ↦ mul_le_mul_of_nonneg_right (upper s hs) $ by linarith, upper⟩

/-- Pressure and weighted radial moments use the same fixed enclosure of the moving shell. -/
theorem liftedPressureMass_smooth (ha : 0 < a) (hab : a < b)
    {f : MeanPoint → ℝ} (hf : SmOn f (slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    SmOn (liftedPressureMass f) (slowDomain U.carrier) := by
  choose c e L h0 h1 h2 h3 hl hr h4 using qLength_reference_bounds U ha hab
  exact liftedPressureMass_fiberLocal.contDiffOn_of_local
    (fun _ h hc ↦ (pressureMass_contDiff h hc).comp contDiff_fst.snd)
    U.isOpen hf (localize_supported · $ hs.enlarge hl hr)
end
end
section
variable {S} [NormedAddCommGroup S] [NormedSpace ℝ S]
def referenceCompact 
    d c M (ell : S → ℝ) v
    (χ : Rfn) (f : Lift S → ℝ) z :=
  let p := normalizedTransport d c M v f z
  p.1 - χ (powerChart d c z.radialCoord / ell z.slowPair ^ d) • p.2
end

section
variable {c e : ℝ} {U : Set Plane} {f : MeanPoint → ℝ}
    (hU : IsOpen U) (hf : SmOn f (slowDomain U))
    (hs : SupportedBetween (fun _ ↦ c) (fun _ ↦ e) U f)
    (M : ℝ) (v : Plane)
include hU hf hs

/-- The past and total integrals use the same localization on a slow fiber. -/
private theorem transport_contDiffOn :
    SmOn (fun z ↦ (pastIntegral M (0, v) f z, totalIntegral M (0, v) f z)) (slowDomain U) :=
  FiberLocal.contDiffOn_of_local
    (fun _ _ _ he _ _ ↦ by simp [pastIntegral, totalIntegral, shiftIntegral, shift, he])
    (fun _ hg hs ↦ (pastIntegral_contDiff hg hs).prodMk $ totalIntegral_contDiff hg hs)
    hU hf (localize_supported · hs)

private theorem normalizedTransport_smooth {d} (hc : 0 < c) (hce : c < e) (hd : 0 < d) :
    SmOn (normalizedTransport d c M v f) (slowDomain U) := by
  have hg : SmOn (normalizeSource d c f) (slowDomain U) :=
    ((sourceMultiplier_contDiff hc hd).comp contDiff_fst.fst).contDiffOn.smul $
      hf.comp (liftChart_contDiff $ inverseChart_contDiff hc d).contDiffOn fun _ ↦ id
  exact (transport_contDiffOn hU hg
    (fun _ hz hn ↦ normalizeSource_supported hc hce hd (hs.freeze hz) hn) M v).comp
    (liftChart_contDiff $ powerChart_contDiff hc d).contDiffOn fun _ ↦ id
end

/-- On a positive supported strip, normalization is independent of the chart's extension. -/
theorem normalizeSource_global
    {S} [NormedAddCommGroup S] [NormedSpace ℝ S] {a b d}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {f : Lift S → ℝ} (hs : RadiallySupported a b f) z :
    normalizeSource d a f z = if 0 < z.radialCoord then
      (radialJacobian d (z.radialCoord ^ d⁻¹))⁻¹ • f ((z.radialCoord ^ d⁻¹, z.slowPair), z.2) else f z := by
  split_ifs with h
  exact normalizeSource_eq_formula ha hab hd h hs $ RadialSplit.tail z
  rw [radial_zero_of_lt hs, radial_zero_of_lt $ normalizeSource_supported ha hab hd hs] <;> exact (le_of_not_gt h).trans_lt $ by positivity

/-- Both compact readouts use the same normalized source and chart on each radial fiber. -/
theorem compactReadouts_reference
    {S} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {c a b d M} {U} {ell} {v}
    (hc : 0 < c) (hab : a < b) (hd : 0 < d) {f}
    (hs : SupportedGauge a b ell U f) {z : Lift S} (hz : z.slowPair ∈ U)
    (hl : 0 < ell z.slowPair) (hleft : c ≤ ell z.slowPair * a) :
    (compactPrimitive d a b M ell v f z =
      referenceCompact d c M ell v (interiorCutoff (a ^ d) (b ^ d)) f z) ∧
    compactAlias d a b M ell v f z =
      ((ell z.slowPair)⁻¹ * deriv (physicalCutoff d a b) (radialRatio ell z)) *
      (normalizedTransport d c M v f z).2 := by
  rcases lt_of_lt_of_le hc hleft with hA
  rcases mul_lt_mul_of_pos_left hab hl with hAB
  rcases hs.freeze hz with hsf
  rcases ne_of_gt $ rpow_pos_of_pos hl d with h
  rw [referenceCompact, ← (normalizedTransport_fiberLocal d c M v).freeze, normalizedTransport, ← interiorCutoff_scale h, funext $ normalizeSource_global hc ?_ hd $ hsf.trans $ preimage_mono $ Icc_subset_Icc_left hleft, ← funext $ normalizeSource_global hA hAB hd hsf]
  simp [compactReadouts_freeze, physicalCompact, pullback, physicalAlias, liftChart, radialRatio, ← (physicalCutoff_scale hl (by nlinarith) hab d _).2, mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ h, ← MeanChartCompatibility.mul_rpow_pos_left hl]
  by_cases hr : z.radialCoord < ell z.slowPair * a
  rcases rpow_lt_rpow hA.le hAB hd with hAB'
  refine ⟨(radial_zero_of_lt (physicalCompact_supported hA hAB hd hsf M _) hr).trans $ Eq.symm $ radial_zero_of_lt (compactIntegral_supported (normalizeSource_supported hA hAB hd hsf) (fun _ h ↦ interiorCutoff_zero hAB' $ le_trans h ?_) fun _ h ↦ interiorCutoff_one hAB' ?_) $ rpow_lt_rpow (positiveRadius_pos ?_ _).le (lt_of_le_of_lt (positiveRadius_mem ?_).2 $ max_lt ?_ hr) hd, .inr $ deriv_physicalCutoff_zero_left hA hAB hd hr⟩
  any_goals linarith
  rw [powerChart_eq hA, powerChart_eq hc]
  simp [compactIntegral]
  all_goals linarith

open LocalSignedRequest intervalIntegral FlatCutoff RadialSplit SupportedBetween StripData UniformlyBoundedJets in
/-- On a fixed reference strip the same cutoff gives shell smoothness and
weighted jet bounds. -/
private theorem referenceCompact_control
    {coord a b d} {Q : SlowRegion coord}
    {f : ℕ → MeanPoint → ℝ} {periodic} {c e lo hi : ℝ} {χ : Rfn}
    (hab : a < b) (hd : 0 < d) (hc : 0 < c) (hce : c < e)
    (hleft : ∀ s ∈ Q.carrier, c ≤ qLength coord s * a)
    (hright : ∀ s ∈ Q.carrier, qLength coord s * b ≤ e)
    (hchi0 : Sm χ) (hlo : a ^ d < lo) (hmid : lo < hi) (hhi : hi < b ^ d)
    (hzero : ∀ X ≤ lo, χ X = 0) (hone : ∀ X ≥ hi, χ X = 1)
    (hf : GaugeOn periodic a b (qLength coord) Q.carrier f) (M : Nseq) (v : ℕ → Plane) :
    let F n := referenceCompact d c (M n) (qLength coord) (v n) χ (f n)
    SmoothOn (slowDomain Q.carrier) F ∧
      ∀ {cL cR ε L α} {ha : 0 < a} {hcL : 0 < cL} {hcR : 0 < cR}
        {scaleBounds : JetScaleBounds ε L},
        MeanClass (movingStripData Q b ha hcL hcR scaleBounds) α f →
        MeanClass (movingStripData Q b ha hcL hcR scaleBounds) α F := by
  rcases Q.isOpen with hU
  let a' := a ^ d
  let b' := b ^ d
  obtain hellp := (lcd Q).rpow_const_of_ne (ne_of_gt $ lpos Q · ·)
  let gauge t := qLength coord t ^ d
  rcases radialRatio_contDiffOn hellp fun t ht ↦ rpow_pos_of_pos (lpos Q t ht) d with hr
  rcases hchi0.comp_contDiffOn hr with hcut
  have hs n := (hf.supported n).enlarge hleft hright
  obtain hF := fun n ↦
    let ht := normalizedTransport_smooth hU (hf.smooth n) (hs n) _ _ hc hce hd
    ht.fst.sub $ (hcut.comp (liftChart_contDiff $ powerChart_contDiff hc d).contDiffOn fun _ ↦ id).smul ht.snd
  refine ⟨hF, @fun cL cR ε L α ha hcL hcR scaleBounds hclass ↦ ⟨hclass.weight_nonneg, fun n z hz ↦ (hF n).contDiffAt_open
      (slowDomain_open hU) hz.1.1, fun m ↦ ?_⟩⟩
  let st := movingStripData Q b ha hcL hcR scaleBounds
  choose C hC p hb using hclass.bounds m
  choose B hB hbB using bound (Q.kernel_jets
    {domain := _}
    (fun _ ↦ inter_subset_left.trans inter_subset_left) (fun _ _ hz ↦ hz.1.2)
    fun y hy ↦ have := sqrt_pos.mpr hy
      (hchi0.contDiffAt.comp y $ contDiffAt_snd.fst.div
        ((contDiffAt_fst.sqrt hy.ne').rpow_const_of_ne this.ne') $ by positivity).contDiffWithinAt) m
  choose Kn hKn hbN using normalizeSource_jet_bound (S := Plane) (V := ℝ) hc hd m
  let KN := Kn * (min 1 d⁻¹ ^ p)⁻¹
  let cL' := d ^ 2 * cL
  let cR' := d ^ 2 * cR
  rcases rpow_pos_of_pos ha d with ha'
  rcases ha.le with ha0
  have := hc.trans hce
  rcases mul_pos (sq_pos_of_pos hd) hcL with hcL'
  rcases mul_pos (sq_pos_of_pos hd) hcR with hcR'
  let len := logLength a' b'
  have hL : 0 < len := logLength_pos ha' $ rpow_lt_rpow ha0 hab hd
  choose δ hd0 hmiddle using isCompact_Icc.exists_forall_le'
    ((@edge_contDiff 0 _ hcL').continuous.mul $ (@edge_contDiff 0 _ hcR').continuous.comp $
      continuous_sub_left len).continuousOn fun x hx ↦ zeta_pos cL' cR' $ Icc_subset_Ioo (lt_min (log_pos $ (one_lt_div ha').2 hlo) $ half_pos hL) (max_lt (logPosition_mem ha' ⟨hlo.trans hmid, hhi⟩).2 $ half_lt_self hL) hx
  choose W hW hw using weight_uniform_bound hcL' hcR' len p
  choose Kl hKl hlb using left_primitive_uniform (V := ℝ) hcL' hcR' hL p
  choose Kr hKr hrb using left_primitive_uniform (V := ℝ) hcR' hcL' hL p
  let Kmid := W * (e ^ d - c ^ d) * (1 + 2 ^ m * B) / δ
  let KT := (Kl ⊔ Kr) * e ^ d ⊔ Kmid
  choose KP hKP hbP using radial_comp_finiteJets_uniform (X := MeanPoint) (V := ℝ) _ _ (powerChart_contDiff hc d) m
  refine ⟨KP * KT * KN * (min 1 d ^ p)⁻¹ * C, by positivity, p, fun n z ⟨⟨hz, hR, _⟩, _⟩ j hj ↦ ?_⟩
  simp only [comp_id, neg_neg] at *
  have hmajor C x (hx : (profileMap coord x).radialCoord ∈ Ioo a b) :
      C * st.growth n x ^ p * st.zeta x =
        C * L n ^ p * logWeight cL cR a b p (profileMap coord x).radialCoord := by
    simp [st, growth, movingStripData, localStripData, logStripData,
      one_le_inv₀, delta_pos $ logPosition_mem ha hx, delta_le_one, logWeight, weight]
    ring
  have := st.epsilon_pos n
  have := scaleBounds.slow_ge_one n
  choose chis _ hcs hchif he using exists_fiber_localization hU hz $ hf.smooth n
  rcases normalizeSource_contDiff hc hd hchif with hg
  rcases normalizeSource_supported hc hce hd $ localize_supported hcs $ hs n with hgs
  let s := z.slowPair
  rcases lpos Q _ hz with hlz
  rcases ha.trans hab with h0b
  rcases (hleft _ hz).trans_lt ((div_mem_radial_iff hlz).mp hR).1 with hrl
  have pow_mem {R} (hR : 0 ≤ R) := and_congr (rpow_lt_rpow_iff ha0 hR hd) $ rpow_lt_rpow_iff hR h0b.le hd
  let zp := liftChart (powerChart d c) z
  have hratio : _ = radialRatio gauge zp := powerChart_eq hc ((half_le_self hc.le).trans hrl.le) d ▸ div_rpow (hc.trans hrl).le hlz.le d
  rcases hratio ▸ (pow_mem (ha.trans hR.1).le).mpr hR with hRU
  let g0 := normalizeSource d c $ localize chis $ f n
  let V := ((0 : Plane), v n)
  let P := pastIntegral (M n) V g0
  erw [hmajor _ z hR, ← ((normalizedTransport_fiberLocal _ _ _ _).map fun x q ↦ q.1 - _ • q.2).germ he |>.jet_eq j]
  rcases (slowDomain_open hU).mem_nhds (x := zp) hz with hnear
  obtain hP := pastIntegral_contDiff hg hgs
  obtain hT := totalIntegral_contDiff hg hgs
  let A := KN * (C * st.epsilon n ^ α * L n ^ p)
  rcases hcut.contDiffAt hnear with hcz
  rcases hcz.smul hT.contDiffAt with hcT
  rcases rpow_pos_of_pos hlz d with hgz
  rcases mul_rpow hlz.le h0b.le ▸ rpow_le_rpow (by positivity) (hright _ hz) hd.le with hGupper
  let l := gauge s
  let a0 := l * a'
  let b0 := l * b'
  rcases Ioo_subset_Icc_self.trans $ Icc_subset_Icc (mul_rpow hlz.le ha0 ▸ rpow_le_rpow hc.le (hleft _ hz) hd.le) hGupper with hIoo
  let t := logPosition a' $ radialRatio gauge zp
  rcases logPosition_mem ha' hRU with ht
  have := weight_pos cL' cR' p ht
  let w := weight cL' cR' len p t
  refine (hbP _ z (moving_radial_bounds ha hz hR) (hP.contDiffAt.sub hcT) (KT * A * w)
    (by positivity) ?_ j hj).trans $
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hratio ▸ logWeight_power_forward ha hd hR cL cR p) $ by positivity) hKP).trans_eq $ by ring
  intro j hj
  unfold jDeriv
  have hjets k (hk : k ≤ m) R (hR' : R ∈ Ioo a0 b0) Y :
      ‖jDeriv k g0 ((R, s), Y)‖ ≤ A * logWeight cL' cR' a' b' p (R / l) := by
    rcases hIoo hR' with hceR
    have hrpos : 0 < inverseChart d c R := rpow_pos_of_pos (positiveRadius_pos (by positivity) _) _
    rcases inverseChart_rpow hc hd hceR.1 ▸ div_rpow hrpos.le hlz.le d with hpow
    rcases hpow ▸ (div_mem_radial_iff hgz).mpr hR' with hX
    rcases (pow_mem $ by positivity).mp hX with hR''
    have := weight_pos cL cR p $ logPosition_mem ha hR''
    rcases logWeight_power_forward ha' (inv_pos.mpr hd) hX cL' cR' p with hwt
    simp (disch := positivity) [cL', cR', b'] at hwt
    exact (hbN hchif hceR (by exact he) _
      (by positivity)
      (fun i hi ↦ (hb n _ (by exact ⟨⟨hz, hR'', hz⟩, trivial⟩) i hi).trans_eq $
        hmajor _ _ $ by exact hR'') k hk).trans $ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow ▸ hwt) $ by positivity) hKn).trans_eq $ by ring
  rcases hr.continuousOn.continuousAt hnear with hratio
  rcases ha'.trans hRU.1 with hrpos
  rcases
    freeze_jets
      (fun w hw hn ↦ by
        rcases hf.supported n _ (by exact hw) $
          right_ne_zero_of_smul $ right_ne_zero_of_smul hn with ⟨h2, h3⟩
        rcases lpos Q _ hw with h
        change radius w ∈ _
        exact inverseChart_rpow hc hd (hgs hn).1 ▸ mul_rpow h.le ha0 ▸ mul_rpow h.le h0b.le ▸ ⟨by gcongr; exact h2, rpow_le_rpow (le_trans (by positivity) h2) h3 hd.le⟩)
      hU hg.contDiffOn (hellp.continuousOn.mul_const a') (hellp.continuousOn.mul_const b') hz with hH
  choose hH1 hH2 using hH j
  have ha00 : 0 < a0 := by positivity
  have hlen : expCoordinate a0 len = b0 := (mul_assoc l a' _).trans $ congrArg (l * ·) $ expCoordinate_logPosition ha' $ by positivity
  have hposition R : logPosition a' (R / l) = logPosition a0 R := congrArg log $ div_div R l a'
  let g := radialSlice (M n) V (freezeSlow s $ jDeriv j g0) zp
  have hG x (hx : x ∈ Ioo 0 len) : ‖‖expPullback a0 g x‖‖ ≤ b0 * A * weight cL' cR' len p x := by
    have h : expCoordinate a0 x ∈ Ioo a0 b0 := by simp [← hlen, expCoordinate, ha00, hx.1, hx.2]
    have : ‖g _‖ ≤ _ := hjets j hj _ h _
    rw [logWeight, hposition] at this
    simpa [expPullback, expCoordinate, logPosition, norm_smul, abs_of_pos ha00, ha00.ne', mul_assoc] using mul_le_mul h.2.le this (norm_nonneg _) $ by positivity
  rcases hposition _ ▸ expCoordinate_logPosition ha00 ((div_pos_iff_of_pos_right hgz).1 hrpos) with htR
  have edge u v {C} (hC : C ≤ Kl ⊔ Kr)
      (hb : ‖intervalIntegral (‖expPullback a0 g ·‖) u v volume‖ ≤ C * (b0 * A) * w) :
      ‖intervalIntegral g (expCoordinate a0 u) (expCoordinate a0 v) volume‖ ≤
        KT * A * w := by
    erw [← integral_deriv_smul_comp
        (fun x _ ↦ (hasDerivAt_exp x).const_mul a0) (by fun_prop)
        $ radialSlice_continuous hH1]
    refine norm_integral_le_abs_integral_norm.trans $ hb.trans ?_
    rw [← mul_assoc]
    gcongr
    exact le_sup_of_le_left $ by gcongr
  by_cases hleft' : t < logPosition a' lo ⊓ len / 2
  erw [((show P - (χ ∘ radialRatio gauge) • totalIntegral (M n) V g0 =ᶠ[𝓝 zp] P by
    filter_upwards [hratio $ gt_mem_nhds $ (div_lt_div_iff_of_pos_right ha').1 $ (log_lt_log_iff (div_pos hrpos ha') $ div_pos (ha'.trans hlo) ha').1 $ hleft'.trans_le inf_le_left] with x hx
    simp [gauge, hzero _ hx.le]).iteratedFDeriv ℝ j).self_of_nhds, ((shift_jets hg hgs).2 j zp).trans (transport_freeze ..).1.symm,
    pastIntegral_eq_radialInterval hH1 hH2]
  simpa [expCoordinate] using (htR ▸ edge 0 t le_sup_left
    $ hlb _ _ (by positivity) hG t ht.1 $ hleft'.le.trans inf_le_right :)
  by_cases hright' : logPosition a' hi ⊔ len / 2 < t
  erw [((show P - (χ ∘ radialRatio gauge) • totalIntegral (M n) V g0 =ᶠ[𝓝 zp] -futureIntegral (M n) V g0 by
    filter_upwards [hratio $ lt_mem_nhds $ (div_lt_div_iff_of_pos_right ha').1 $ (log_lt_log_iff (div_pos (ha'.trans $ hlo.trans hmid) ha') $ div_pos hrpos ha').1 $ le_sup_left.trans_lt hright'] with x hx
    simp [P, g0, gauge, hone _ hx.le,
      futureIntegral_eq_total_sub_past hg.continuous hgs]).iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_neg_apply, norm_neg,
    ((shift_jets hg hgs).2 j zp).trans (transport_freeze ..).2.2.symm, futureIntegral_eq_radialInterval hH1 hH2]
  simpa [hlen] using (htR ▸ edge t len le_sup_right $ by
    simpa [integral_comp_sub_left (‖expPullback a0 g ·‖), weight_reflect, w] using hrb (‖expPullback a0 g $ len - ·‖) _ (by positivity)
      (fun x hx ↦ weight_reflect ▸ hG (len - x) $ by grind) (len - t) (by grind) $ by linarith [le_sup_right.trans_lt hright'] :)
  choose hm hm' using fun i hi ↦ transportIntegrals_jet_bound_fiber (z := zp) (by gcongr) _ hg hgs (fun R _ Y ↦
    if hr : R ∈ Ioo a0 b0 then (hjets i hi R hr Y).trans $ mul_le_mul_of_nonneg_left (hw _ $ logPosition_mem ha' $ (div_mem_radial_iff hgz).mpr hr) $ by positivity
    else (norm_eq_zero.2 $ supported_zero_outside_open (hH i).1 (hH i).2 (x := ((R, s), Y)) hr).trans_le $ by positivity) rfl
  calc
    _ ≤ _ := iteratedFDeriv_sub_apply (contDiffAt_infty.1 hP.contDiffAt j)
        (contDiffAt_infty.1 hcT j) ▸
      norm_sub_le_of_le (hm j hj) $ smul_jet_bound_at hcz hT.contDiffAt
        hj (hbB () zp ⟨hz, hIoo $ (div_mem_radial_iff hgz).mp hRU⟩) hm'
    _ = Kmid * A * δ := by dsimp [Kmid]
                           field_simp
    _ ≤ _ := by
      gcongr
      exact le_sup_right
      have := delta_pos ht
      exact (hmiddle t ⟨le_of_not_gt hleft', le_of_not_gt hright'⟩).trans $
          le_div_self (zeta_pos cL' cR' ht).le (by positivity) $
            pow_le_one₀ this.le $ delta_le_one _ _

theorem compactPrimitive_periodicOn {S} [NormedAddCommGroup S] [NormedSpace ℝ S] {d a b M ell v U} {f : Lift S → ℝ} (hp : PeriodicOn U f) :
    PeriodicOn U $ compactPrimitive d a b M ell v f :=
  fun R s hs Y k ↦ physicalCompact_periodic_fiber (hp · s hs) R Y k

section
variable {coord a b : ℝ}
open LocalSignedRequest
section

variable {d cL cR : ℝ} (U : SlowRegion coord)
/-- Read the compact primitive on a fixed reference strip for both shell
regularity and weighted bounds. -/
private theorem compactPrimitive_control (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {periodic f} (hf : GaugeOn periodic a b (qLength coord) U.carrier f)
    (M : Nseq) (v : ℕ → Plane) :
    let F n := compactPrimitive d a b (M n) (qLength coord) (v n) (f n)
    GaugeOn periodic a b (qLength coord) U.carrier F ∧
      ∀ {cL cR ε L α} {hcL : 0 < cL} {hcR : 0 < cR} {scaleBounds : JetScaleBounds ε L},
        MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f →
        MeanClass (movingStripData U b ha hcL hcR scaleBounds) α F := by
  rcases qLength_reference_bounds U ha hab with ⟨_, _, _, hc, hce, _, hl, hleft, hright, _⟩
  rcases rpow_lt_rpow ha.le hab hd with hpab
  have H := referenceCompact_control hab hd hc hce hleft hright (interiorCutoff_contDiff _ _)
    ?_ ?_ ?_ (fun _ ↦ interiorCutoff_zero hpab) (fun _ ↦ interiorCutoff_one hpab) hf M v
  refine ⟨.of_parts (fun n ↦ (H.1 n).congr fun z hz ↦ ?_)
    (compactPrimitive_supportedGauge ha hab hd _ hl $ hf.supported ·)
    (compactPrimitive_periodicOn $ hf.periodic_of · ·), fun hclass ↦ class_congr (H.2 hclass) fun n z ⟨hz, _⟩ ↦ ?_⟩
  any_goals exact (compactReadouts_reference hc hab hd (hf.supported n) hz (hl _ hz) $ hleft _ hz).1
  all_goals linarith

variable (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR) (ε L : ℕ → ℝ) (scaleBounds : JetScaleBounds ε L)
section
variable {U : SlowRegion coord} {ha : 0 < a} {hcL : 0 < cL} {hcR : 0 < cR} {ε L : ℕ → ℝ} {scaleBounds : JetScaleBounds ε L} {f : ℕ → MeanPoint → ℝ} {periodic : Bool}
theorem meanClass_moving_bandJets {α}
    (hf : GaugeOn periodic a b (qLength coord) U.carrier f)
    (hclass : MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f)
    {N q M gain} (hq : ∀ n, 0 < q n)
    (hscale : ∀ m n, N ≤ n → ε n ^ α ≤ q n ^ gain m)
    (hg : ∀ n ≥ N, L n ≤ M n) :
    (JetContext.band N (fun _ ↦ slowDomain U.carrier) q M hq
      (fun n hn ↦ (scaleBounds.slow_ge_one n).trans (hg n hn))).GainJets gain f :=
  let C := shellChart U ha b
  flat_band_jets hclass _ hcL hcR zero_lt_one (fun _ hx ↦ ⟨logPosition_mem ha hx.2.1, rfl⟩)
    (by simp; intros; rfl) (fun n _ hx _ ↦ have S := hf.smooth n; (em _).imp (⟨⟨hx, ·, hx⟩, trivial⟩) fun h ↦
      ⟨S.contDiffAt_open (slowDomain_open U.isOpen) hx, fun j ↦
        ((hf.supported n).freeze_jets U.isOpen S (C.lower n)
          (C.upper n) hx j).elim supported_zero_outside_open $ mt (div_mem_radial_iff $ lpos U _ hx).mpr h⟩) hq hscale hg

open PressureStream IntegratedMeanBalances in
theorem liftedPressureMass_moving (hab : a < b) {α}
    (hf : GaugeOn periodic a b (qLength coord) U.carrier f)
    (hc : MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f) :
    (JetContext.band 0 (fun _ ↦ slowDomain U.carrier) ε L scaleBounds.eps_pos
      (fun n _ ↦ scaleBounds.slow_ge_one n)).GainJets (fun _ ↦ α) (liftedPressureMass $ f ·) := by
  rcases qLength_reference_bounds U ha hab with ⟨c, e, _, _, hce, _, _, hl, hr, _⟩
  refine liftedPressureMass_fiberLocal.jets (d := 0) _
    (meanClass_moving_bandJets hf hc
      _ (fun _ _ _ ↦ le_rfl) $ by simp) U.isOpen hf.smooth
    (fun _ ↦ inter_subset_left) (fun n _ hchi ↦ localize_supported hchi $ (hf.supported n).enlarge hl hr)
    (fun _ hg hs ↦ (pressureMass_contDiff hg hs).comp contDiff_fst.snd)
    (fun m ↦ ⟨e - c, by linarith, fun g hg hs p A _ hb j hj ↦ ?_⟩) (fun _ _ ↦ id) fun _ _ _ _ h ↦ by simp_all [slowDomain, JetContext.carrier, h.out]
  rw [mul_comm]
  convert (transportIntegrals_jet_bound_fiber (M := 0) hce.le 0 (liftedTorusAverage_contDiff hg)
    (fun _ hx ↦ torusAverage_supported hs hx)
    (fun R _ Y ↦ liftedTorusAverage_jet_bound hg j _ A
      fun _ ↦ hb _ (by rfl) j hj) rfl).2
  ext
  simp [totalIntegral_radial, liftedTorusAverage, liftedPressureMass, pressureMass]
end
theorem density_meanClass_moving (hab : a < b) :
    MeanClass (movingStripData U b ha hcL hcR scaleBounds) 0
      $ fun _ ↦ density hab $ qLength coord := by
  simpa using! moving_radialCoefficient 1 (rho_contDiff hab) (by linarith) (by linarith) $
    (ContDiffBump.support_normed_eq _).trans_subset $ (ball_eq_Ioo _ $ _ / 4).trans_subset Ioo_subset_Icc_self
theorem pressureSource_shell {periodic} (ha : 0 < a) (hab : a < b)
    (hf : GaugeOn periodic a b (qLength coord) U.carrier f) :
    let F n := pressureSource hab (qLength coord) (f n)
    GaugeOn periodic a b (qLength coord) U.carrier F ∧
      ∀ n s, s ∈ U.carrier → pressureMass (F n) s = 0 :=
  have regular n s hs :=
    (pressureFiber hab _ $ lpos U s hs).1 ▸ (hf.frozen n hs).elim (pressureSource_regular _)
  ⟨.of_parts
    (fun n ↦ have h := hf.smooth n
      h.sub $ ((((lcd U).inv (ne_of_gt $ lpos U · ·)).comp contDiffOn_fst.snd fun _ ↦ id).mul
      $ (rho_contDiff hab).comp_contDiffOn $ radialRatio_contDiffOn (lcd U) $ lpos U).mul $
      liftedPressureMass_smooth U ha hab h $ hf.supported n)
    (fun n _ hz hn ↦ (regular n _ hz).2.1 hn)
    (congrArg (· - _) $ hf.periodic_of · · · · · · ·),
    (regular · · · |>.2.2 0)⟩
section
variable {ha hcL hcR ε L scaleBounds} (hab : a < b)
theorem meanClass_pressureSource {periodic}
    (hf : GaugeOn periodic a b (qLength coord) U.carrier f)
    (hclass : MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f) :
    MeanClass (movingStripData U b ha hcL hcR scaleBounds) α
      (pressureSource hab (qLength coord) $ f ·) :=
  sub hclass $ zero_add α ▸ mul_coefficient (density_meanClass_moving ..) $ .restrict_growth (liftedPressureMass_moving hab hf hclass)
      (fun _ _ hx ↦ ⟨hx.1.1, by simp⟩)
      (fun n x _ ↦ (movingStripData ..).slow_le_growth n x) fun _ _ ↦ le_rfl
end
end
section

variable {cL cR : ℝ} {U : SlowRegion coord} {ha : 0 < a} {hcL : 0 < cL} {hcR : 0 < cR} {ε L : ℕ → ℝ} {scaleBounds : JetScaleBounds ε L} {f : ℕ → MeanPoint → ℝ}
theorem meanClass_radialMultiply_moving (hphi : Sm φ)
    (hf : MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f) :
    MeanClass (movingStripData U b ha hcL hcR scaleBounds) α
      (fun n z ↦ φ z.radialCoord * f n z) :=
  zero_add α ▸ coefficient_mul (radial_unweighted (fun _ hx ↦ moving_radial_bounds ha hx.1 hx.2.1) hphi) hf

theorem meanClass_divideRadiusPow_moving
    (hf : MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f) e :
    MeanClass (movingStripData U b ha hcL hcR scaleBounds) α (fun n x ↦ f n x / x.radialCoord ^ e) :=
  have hc := half_pos (mul_pos (sqrt_pos.2 U.qlo_pos) ha)
  class_congr (meanClass_radialMultiply_moving
    (((positiveRadius_contDiff _).pow e).inv fun r ↦ by positivity [positiveRadius_pos hc r]) hf)
    fun n x hx ↦ by
      grind [Pi.inv_apply, positiveRadius_eq_self, moving_radial_bounds ha hx.1 hx.2.1]

theorem meanClass_divideRadius_moving
    (hf : MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f) :
    MeanClass (movingStripData U b ha hcL hcR scaleBounds) α
      (divideRadius $ f ·) := by
  unfold divideRadius
  simpa using meanClass_divideRadiusPow_moving hf 1
end
theorem graphDr_eq_on_radialFiber {S} [NormedAddCommGroup S] [NormedSpace ℝ S] {f g : Lift S → ℝ} {z} (hf : DfAt f z) (hg : DfAt g z) (he : ∀ r Y, f ((r, z.slowPair), Y) = g ((r, z.slowPair), Y))
    k v :
    graphDr k ((0 : S), v) f z = graphDr k ((0 : S), v) g z := by
  simp [*, graphDr, ← DifferentiableAt.lineDeriv_eq_fderiv, lineDeriv, radialVector, Prod.add_def]
section

variable {d : ℝ} {U : SlowRegion coord} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
include ha hab hd
theorem compactPrimitive_radial_identity M v
    {f} (hf : SmOn f (slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) {z} (hz : z.slowPair ∈ U.carrier) :
    let p := compactPrimitive d a b M (qLength coord) v f
    DfAt p z ∧ graphDr (physicalSpeed d M) (0, v) p z =
      f z - compactAlias d a b M (qLength coord) v f z := by
  rcases lpos U _ hz with hell
  rcases mul_pos hell ha with hA
  rcases mul_lt_mul_of_pos_left hab hell with hAB
  rcases (((compactPrimitive_control U ha hab hd (periodic := false)
    ⟨fun _ ↦ hf, fun _ ↦ hs⟩ (fun _ ↦ M) (fun _ ↦ v)).1.smooth 0).contDiffAt_open (slowDomain_open U.isOpen) hz).diffAt with hleft
  use hleft
  rcases freezeSlow_contDiff hz hf with hg
  rcases hs.freeze hz with hgs
  rw [graphDr_eq_on_radialFiber hleft ((physicalCompact_contDiff hA hAB hd hg hgs ..).diff z)
    fun _ _ ↦ (compactReadouts_freeze _).1,
    (compactReadouts_freeze z).2]
  exact physicalGraphDeriv_physicalCompact_global hA hAB hd hg hgs ..

variable (M : ℝ) (v : Plane)
section
variable {f : MeanPoint → ℝ} (hf : SmOn f (slowDomain U.carrier)) (hs : SupportedGauge a b (qLength coord) U.carrier f)
include hf hs
theorem streamPotential_q_contDiffOn :
    SmOn (streamPotential d a b M (qLength coord) v f)
      $ slowDomain U.carrier :=
  (((compactPrimitive_control U ha hab hd (periodic := false)
    ⟨fun _ ↦ contDiffOn_fst.fst.mul hf, fun _ ↦ hs.mul_left _⟩ (const _ M) $ const _ v).1.coefficient_mul (shellChart U ha b)
    (fun _ ↦ contDiffOn_fst.fst.inv fun _ ↦ ne_of_gt ∘ And.left) nofun).smooth 0).congr
    fun _ _ ↦ div_eq_inv_mul _ _
open RadialSplit in
theorem streamGamma_eq_desired_sub_alias (hz : z.slowPair ∈ U.carrier)
    (hr : z.radialCoord ≠ 0) :
    streamGamma (physicalSpeed d M) ((0 : Plane), v)
      (streamPotential d a b M (qLength coord) v f) z =
        f z - compactAlias d a b M (qLength coord) v (weightedSource f) z / z.radialCoord := by
  rcases compactPrimitive_radial_identity ha hab hd M v
    (f := weightedSource f) (contDiffOn_fst.fst.mul hf) (hs.mul_left _) hz with h
  simp_all [streamGamma, streamPotential, graphDr, (show HasFDerivAt (divideRadius _) _ z from h.1.hasFDerivAt.fun_mul $ (hasDerivAt_inv hr).comp_hasFDerivAt z radiusLinear.hasFDerivAt).fderiv, divideRadius, radialVector, point, weightedSource]
  grind
end
end

section

variable {cL cR : ℝ} (U : SlowRegion coord) (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR) (ε L : Nseq) (scaleBounds : JetScaleBounds ε L) {f : ℕ → MeanPoint → ℝ}
open Complex SmoothFamilyTorusInverse StripData.Jets in
theorem meanClass_temporalAtIndex_moving (hh : 0 ≤ h) (hscale : ∀ n, S n ≤ L n) {index : ℕ → ℕ} {D} (hgap : ∀ n, nativeIndex h n ≤ index n + D) (hf : ∀ n, SmOn (f n) (slowDomain U.carrier)) (hp : ∀ n, PeriodicOn U.carrier $ f n) (hclass : MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f) :
    MeanClass (movingStripData U b ha hcL hcR scaleBounds) α
      $ fun n ↦ temporalAtIndex h n (index n) $ f n :=
  add_zero α ▸ band_smul (temporalInverse_fiberLocal.jets
      _ (sub hclass $ meanClass_liftedTorusAverage hf hclass) U.isOpen (centered_fiberLocal.contDiffOn (fun _ ↦ centered_smooth) U.isOpen $ hf ·)
      (fun _ _ hx ↦ hx.1.1)
      (fun n _ hcs ↦ localize_periodic hcs (congrArg (· - _) $ hp n · · · · ·))
      (fun _ hf hp ↦ reCLM.contDiff.comp $ inverse_smooth _ (complexify_smooth hf) $ complexFold_periodic hp)
      (fun m ↦ (inverse_finiteJets _ m).imp fun K ↦ .imp_right fun hb g hg hp p A hA h j hj ↦
      (reCLM.norm_iteratedFDeriv_comp_left (inverse_smooth _ (complexify_smooth hg) $ complexFold_periodic hp).contDiffAt (nat_le_infty j)).trans $ by simpa using hb _ {p.parameter} A (complexify_smooth hg) (complexFold_periodic hp) hA (fun z hz k hk ↦ (norm_iteratedFDeriv_complexify hg k z).trans_le $ h z hz k hk) p rfl j hj)
      (fun _ _ ↦ congrArg Prod.snd)
      (fun _ p hx _ he ↦ torusFiber_eq he ▸ ⟨hx, rfl, rfl⟩))
      (bandBound_of_tail (f := fun n ↦ -(clock h n (index n))⁻¹) _ (p := 1) (mul_nonneg (pow_pos Tg_pos D).le Tg_pos.le) fun n hn ↦ by
      simp [abs_of_pos, clock_pos, mul_assoc]
      have := Tg_pos
      apply (pow_index_inv_le Tg_one_lt.le (rpow_pos_of_pos (Q_pos n) _) (hgap n)).trans
      gcongr
      apply (timeCoefficient_inv_upper h hh hn).trans
      gcongr
      apply hscale)
end
end
section
variable {S} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] (h n i)
theorem temporalAtIndex_fiberLocal :
    FiberLocal (S := S) $ temporalAtIndex h n i :=
  .map (temporalInverse_fiberLocal _ _ _ $ centered_fiberLocal · · · ·) _
theorem temporalAtIndex_supportedGauge {a b}
    {ell U} {f : Lift S → ℝ}
    (hs : SupportedGauge a b ell U f) :
    SupportedGauge a b ell U $ temporalAtIndex h n i f := fun z hz hn ↦
  inverse_supported .temporal
    (f := complexify _)
    (fun _ h ↦ centered_supported (freeze hs hz) $ Complex.ofReal_ne_zero.mp h)
    fun h0 ↦ hn $ (temporalAtIndex_fiberLocal h n i).freeze f z ▸ by simp [temporalAtIndex, temporalInverse, h0]
theorem temporalAtIndex_contDiffOn {U} (hU : IsOpen U)
    {f : Lift S → ℝ}
    (hf : SmOn f $ slowDomain U)
    (hp : PeriodicOn U f) :
    SmOn (temporalAtIndex h n i f) $ slowDomain U :=
  (temporalAtIndex_fiberLocal h n i).contDiffOn_of_local (fun _ hf hp ↦ by
    choose h1 h2 h3 using centered_fourier hf hp
    exact contDiff_const.mul $ Complex.reCLM.contDiff.comp $ SmoothFamilyTorusInverse.inverse_smooth _ h1 h2) hU hf (localize_periodic · hp)
end

open LocalSignedRequest MeanChartCompatibility in
theorem temporal_shell {coord a b} {U : SlowRegion coord} (h : ℝ)
    (index : ℕ → ℕ) {f}
    (hf : GaugeOn true a b (qLength coord) U.carrier f) :
    GaugeOn true a b (qLength coord) U.carrier
      (fun n ↦ temporalAtIndex h n (index n) (f n)) :=
  ⟨fun n ↦ temporalAtIndex_contDiffOn _ _ _ U.isOpen (hf.smooth n) $ hf.periodic n,
    (temporalAtIndex_supportedGauge _ _ _ $ hf.supported ·),
    fun _ _ _ _ _ _ ↦ temporalAtIndex_periodic ..⟩

section
variable {coord : ℝ}
section
variable {a b : ℝ}
open LocalSignedRequest
section

variable {d : ℝ} {U : SlowRegion coord} {ha : 0 < a} (hab : a < b) (hd : 0 < d)
include hab hd

variable {cL cR : ℝ} {hcL : 0 < cL} {hcR : 0 < cR} {ε L : Nseq} {scaleBounds : JetScaleBounds ε L}
-- Bound the aliases by localizing and normalizing the source once, using the
-- caller's estimate for the total integral (possibly with extra decay).
open smoothTransition StripData Prod in
theorem meanClass_compactAlias_of_total {periodic} {α β}
    (M : Nseq) (v : ℕ → Plane) {f}
    (hf : GaugeOn periodic a b (qLength coord) U.carrier f)
    (hclass : MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f)
    {P : ℕ → (MeanPoint → ℝ) → Prop}
    (hlocal : ∀ n (χ : Plane → ℝ), tsupport χ ⊆ U.carrier → P n (localize χ (f n)))
    (N : ℕ → ℕ) {W : Nseq} (hW : ∀ n, 0 ≤ W n) {E} (hE : 0 ≤ E) {q}
    (hw : ∀ n, W n ≤ E * ε n ^ (β - α) * L n ^ q)
    (htrans : ∀ {c e : ℝ}, 0 < c → c < e → ∀ m, ∃ T : ℝ, 0 ≤ T ∧
      ∀ n (F : MeanPoint → ℝ), Sm F → RadiallySupported c e F →
      P n F → ∀ s A, 0 ≤ A →
      FiniteJetBound (N m) (normalizeSource d c F) (fiberShell (c ^ d) (e ^ d) s) A →
      ∀ j ≤ m, ∀ z : MeanPoint, z.slowPair = s →
        ‖iteratedFDeriv ℝ j (totalIntegral (M n) (0, v n) (normalizeSource d c F)) z‖ ≤ T * A * W n) :
    MeanClass (movingStripData U b ha hcL hcR scaleBounds) β
      (fun n ↦ compactAlias d a b (M n) (qLength coord) (v n) (f n)) := by
  choose c e _ hc hce _ hlpos hleft hright _ using qLength_reference_bounds U ha hab
  rcases rpow_lt_rpow ha.le hab hd with habU
  have hfix n := (hf.supported n).enlarge hleft hright
  refine class_congr (zero_add β ▸ mul_coefficient (moving_radialCoefficient 1 (physicalCutoff_contDiff ha d b).deriv'
      ((lt_rpow_inv_iff_of_pos ?_ ?_ hd).2 ?_)
      ((rpow_inv_lt_iff_of_pos ?_ ?_ hd).2 ?_)
      fun y hy ↦
      have := le_of_not_gt $ hy ∘ deriv_physicalCutoff_zero_left ha hab hd
      ⟨(rpow_inv_le_iff_of_pos ?_ ?_ hd).2 $ powerChart_eq ha ?_ d ▸ le_of_not_gt fun h ↦ hy $ IsLocalMin.deriv_eq_zero $ .of_forall fun _ ↦ (interiorCutoff_zero habU h.le).trans_le $ nonneg _, (le_rpow_inv_iff_of_pos ?_ ?_ hd).2 $ powerChart_eq ha ?_ d ▸ le_of_not_gt fun h ↦ hy $ IsLocalMax.deriv_eq_zero $ .of_forall fun _ ↦ (interiorCutoff_one habU h.le).trans_ge $ le_one _⟩) ⟨by simp, fun n z hz ↦ (normalizedTransport_smooth U.isOpen (hf.smooth n) (hfix n) _ _ hc hce hd).snd.contDiffAt_open (slowDomain_open U.isOpen) hz.1.1, fun m ↦ ?_⟩) fun n z ⟨hu, _⟩ ↦ by simp [(compactReadouts_reference hc hab hd (hf.supported n) hu (hlpos _ hu) $ hleft _ hu).2]; rfl
  all_goals try linarith [rpow_pos_of_pos ha d]
  choose KT hKT hbT using htrans hc hce m
  choose KN hKN hbN using normalizeSource_jet_bound (S := Plane) (V := ℝ) hc hd $ N m
  choose KP hKP hbP using radial_comp_finiteJets_uniform (X := MeanPoint) (V := ℝ) _ _ (powerChart_contDiff hc d) m
  choose C hC k hin using (meanClass_moving_bandJets hf hclass scaleBounds.eps_pos (by intros; rfl) fun _ _ ↦ le_rfl).bounds $ N m
  exists KP * KT * KN * C * E, by positivity, k + q
  rintro n z ⟨⟨hz, hR, _⟩, _⟩ j hj
  dsimp at *
  have := scaleBounds.eps_pos n
  choose χ _ hchi hF heq using exists_fiber_localization U.isOpen hz $ hf.smooth n
  rcases localize_supported hchi $ hfix n with hsF
  refine (((normalizedTransport_fiberLocal _ _ _ _).map fun _ ↦ snd).germ heq).jet_eq j ▸ (hbP _ z (moving_radial_bounds ha hz hR) (totalIntegral_contDiff (normalizeSource_contDiff hc hd hF) $ normalizeSource_supported hc hce hd hsF).contDiffAt _ ?_
    (hbT n _ hF hsF (hlocal n χ hchi) z.slowPair _ ?_ (fun x ⟨hx, hsx⟩ ↦ hbN hF hx (hsx ▸ heq) _ ?_ $ hin n _ ⟨(hsx ▸ hz.out :), n.zero_le⟩) · · _ rfl) j hj).trans ?_
  rotate_right
  grw [hw, ← slow_le_growth, rpow_sub this]
  field_simp
  ring_nf
  linarith!
  all_goals positivity [hW n, scaleBounds.slow_ge_one n]

section
variable {f} {periodic α}
    (hf : GaugeOn periodic a b (qLength coord) U.carrier f)
    (hclass : MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f)
    (M : Nseq) (v : ℕ → Plane)
include hf hclass

theorem meanClass_meanPressure :
    MeanClass (movingStripData U b ha hcL hcR scaleBounds) α
      (fun n ↦ meanPressure d (M n) hab (qLength coord) (v n) $ f n) :=
  (compactPrimitive_control U ha hab hd (pressureSource_shell U ha hab hf).1 M v).2 $
    meanClass_pressureSource U hab hf hclass

theorem meanClass_streamPotential :
    MeanClass (movingStripData U b ha hcL hcR scaleBounds) α
      (fun n ↦ streamPotential d a b (M n) (qLength coord) (v n) (f n)) :=
  meanClass_divideRadius_moving $
    (compactPrimitive_control U ha hab hd (hf.radial_mul contDiff_id) M v).2 $
      meanClass_radialMultiply_moving contDiff_id hclass

end
end
end
section
open LocalSignedRequest
variable {cL cR : ℝ} {U : SlowRegion coord} {g : GaugeData Plane} {ha : 0 < g.inner} (hd : 0 < g.exponent) {hcL : 0 < cL} {hcR : 0 < cR} {ε L : Nseq} {scaleBounds : JetScaleBounds ε L} (hell : ∀ n, g.length n = qLength coord)
include hd hell
theorem reconstructState_pressure_change_class
    {c u v α}
    (hf : ∀ n, SmOn (u.gr c n) $ slowDomain U.carrier)
    (hg : ∀ n, SmOn (v.gr c n) $ slowDomain U.carrier)
    (hsf : ∀ n, SupportedGauge g.inner g.outer (qLength coord) U.carrier $ u.gr c n)
    (hsg : ∀ n, SupportedGauge g.inner g.outer (qLength coord) U.carrier $ v.gr c n)
    (hclass : MeanClass (movingStripData U g.outer ha hcL hcR scaleBounds)
      α $ u.gr c - v.gr c) :
    MeanClass (movingStripData U g.outer ha hcL hcR scaleBounds)
      α ((reconstructState g c u).pressure - (reconstructState g c v).pressure) := by
  have hfu : GaugeOn false .. := ⟨hf, hsf⟩
  have hgv : GaugeOn false .. := ⟨hg, hsg⟩
  refine class_congr (meanClass_meanPressure g.inner_lt_outer hd (hfu.sub hgv) hclass g.frequency fun _ ↦ g.radialDirection) fun n z ⟨hz, _⟩ ↦ ?_
  rcases lpos U _ hz with hl
  let e0 := mul_lt_mul_of_pos_left g.inner_lt_outer hl
  simp [reconstructState, hell, (pressureFiber g.inner_lt_outer _ hl).2]
  choose hF hsF using hfu.frozen n hz
  choose hG hsG using hgv.frozen n hz
  set F := freezeSlow z.slowPair $ u.gr c n
  set G := freezeSlow z.slowPair $ v.gr c n
  let N := normalizeSource g.exponent (qLength coord z.slowPair * g.inner) ∘ PressureStream.pressureSource (S := Plane) e0
  have hn : N (F - G) = N F - N G := by
    ext
    simp [N, Pi.sub_def, normalizeSource, PressureStream.pressureSource, pressureMass,
      torusAverage_sub hF.continuous hG.continuous,
      integral_sub, torusAverage_slice_integrable hF hsF, torusAverage_slice_integrable hG hsG]
    ring
  rcases mul_pos hl ha with hm
  have hI {f} hf hs {M w y} :
      Integrable fun t ↦ N f (shift M w y t) :=
    let h := pressureSource_regular e0 hf hs
    shifted_integrable
      (normalizeSource_contDiff hm hd h.1).continuous
      (normalizeSource_supported hm e0 hd h.2.1) y
  change _ = compactIntegral _ _ _ (N (F - G)) _
  simp [hn, physicalCompact, pullback, compactIntegral, pastIntegral, totalIntegral, shiftIntegral, integral_sub, hI hF hsF, hI hG hsG, Integrable.restrict]
  ring!
end
end
end
end VariableGaugeMean

open SignedStressPrimitive VariableGaugeMean
namespace LocalSignedRequest
open Real TransportPrimitive RadialPullback PressureStream
open MeanIncrementBounds (class_congr)

section
variable {coord} {U : SlowRegion coord} {P : Patch}

/-- Torus averaging and the radial weight preserve the moving shell. -/
private theorem weightedAverage_regular e
    {f : MeanPoint → ℝ} (hf : SmOn f (slowDomain U.carrier))
    (hs : MovingSupport P.a P.b coord U.carrier f) :
    let F := fun x ↦ x.radialCoord ^ e * liftedTorusAverage f x
    SmOn F (slowDomain U.carrier) ∧ SupportedGauge P.a P.b (qLength coord) U.carrier F :=
  ⟨.mul (by fun_prop) $ liftedTorusAverage_contDiffOn U.isOpen hf,
    fun _ hx hn ↦ torusAverage_supported (((movingSupport_iff U).mp hs).freeze hx) $ right_ne_zero_of_mul hn⟩

theorem physicalBarSigma_contDiffOn e
    (hf : SmOn f $ slowDomain U.carrier)
    (hs : MovingSupport P.a P.b coord U.carrier f) :
    SmOn (fun x ↦ physicalBarSigma P e (coordinateQ coord) f (x.radialCoord, x.slowPair))
      (slowDomain U.carrier) := by
  obtain ⟨_, _, _, _, _, _, hl, hleft, hright, _⟩ := qLength_reference_bounds U P.a_pos P.a_lt_b
  obtain ⟨hF, hFs⟩ := weightedAverage_regular e hf hs
  have h := transport_contDiffOn U.isOpen hF (hFs.enlarge hleft hright) 0 0
  have hr := radialRatio_contDiffOn (lcd U) hl
  apply ((h.fst.sub $ ((OutgoingSchedule.primitive_contDiff $ density_contDiff P).comp_contDiffOn hr).mul h.snd).neg.div ((((lcd U).comp contDiffOn_fst.snd fun _ ↦ id).mul $ (positiveRadius_contDiff $ P.a / 4).comp_contDiffOn hr).pow e) fun x hx ↦ pow_ne_zero _ $
    mul_ne_zero (hl _ hx).ne' (positiveRadius_pos (div_pos P.a_pos four_pos) _).ne').congr
  intro x hx
  simp [physicalBarSigma, physicalSigma, (show lengthScale _ _ ≠ 0 from (hl _ hx).ne'), compactIntegral, pastIntegral, totalIntegral, shiftIntegral, shift_eq]
  rfl

theorem meanClass_physicalBarSigma {f : ℕ → MeanPoint → ℝ} e {cL cR}
    {hcL : 0 < cL} {hcR : 0 < cR}
    {ε} {L} {scaleBounds : JetScaleBounds ε L}
    {α}
    (hf : ∀ n, SmOn (f n) $ slowDomain U.carrier)
    (hs : ∀ n, MovingSupport P.a P.b coord U.carrier $ f n)
    (hclass : MeanClass (movingStripData U P.b P.a_pos hcL hcR scaleBounds) α f) :
    MeanClass (movingStripData U P.b P.a_pos hcL hcR scaleBounds) α
      (fun n x ↦ physicalBarSigma P e
        (coordinateQ coord) (f n) x.parameter) := by
  choose hF hF' using fun n ↦ weightedAverage_regular e (hf n) (hs n)
  have := P.a_pos
  choose c b _ hc hcb _ hpos hleft hright _ using qLength_reference_bounds U this P.a_lt_b
  refine class_congr (meanClass_divideRadiusPow_moving ((referenceCompact_control P.a_lt_b zero_lt_one
    hc hcb hleft hright ?_ (by simpa using P.a_lt_left) P.left_lt_right
    (by simpa using P.right_lt_b) (fun _ ↦ cutoff_zero P) (fun _ ↦ cutoff_one P)
    (periodic := false) ⟨hF, hF'⟩ 0 0).2
    (meanClass_radialMultiply_moving (contDiff_id.pow e) $
      meanClass_liftedTorusAverage hf hclass)) e).neg fun n x ⟨hx, hR, _⟩ ↦ ?_
  exact OutgoingSchedule.primitive_contDiff $ density_contDiff P
  have hl := hpos _ hx
  rw [referenceCompact, ← (normalizedTransport_fiberLocal 1 c _ _).freeze, normalizedTransport, funext $ normalizeSource_global hc hcb zero_lt_one $ ((hF' n).enlarge hleft hright).freeze hx]
  simp [powerChart_eq hc (by linarith [(hleft _ hx).trans_lt ((div_mem_radial_iff hl).mp hR).1] : c / 2 ≤ x.radialCoord) 1,
    freezeSlow, liftedTorusAverage, radialJacobian,
    compactIntegral, pastIntegral, totalIntegral, shiftIntegral, shift_eq, ← neg_div, physicalBarSigma, physicalSigma, lengthScale, ← qLength.eq_1, hl.ne']
  rw [positiveRadius_eq_self, mul_div_cancel₀ _ hl.ne']
  linarith
  exact hR.1.le.trans' $ by linarith

open scoped Interval
open IntegratedMeanBalances RadialAlias OutgoingSchedule in
theorem physicalBarSigma_divergence {f} (hf : SmOn f (slowDomain U.carrier)) (hs : MovingSupport P.a P.b coord U.carrier f) {s} (hsp : s ∈ U.carrier) {r} (hr : 0 < r) {e : ℕ} (he : e = 2 ∨ e = 1) :
    radialDivergence e
      (fun t ↦ physicalBarSigma P e (coordinateQ coord) f (t, s)) r =
      -physicalAdjusted P e (coordinateQ coord)
        (torusAverage f) (r, s) := by
  let l := lengthScale (coordinateQ coord) s
  let G r := r ^ e * torusAverage f (r, s)
  choose hF hFs using weightedAverage_regular e hf hs
  have hG : Continuous G := (freezeSlow_contDiff hsp hF).continuous.comp $ (continuous_id.prodMk continuous_zero).prodMk continuous_zero
  have hS : RadiallySupported (l * P.a) (l * P.b)
      fun y : ℝ × Plane ↦ G y.1 :=
    fun y ↦ hFs ((y.1, s), 0) hsp
  let J r := primitive (density P) (r / l) * radialMoment e (torusAverage f) s - ∫ R in l * P.a..r, G R
  have hl : 0 < l := lpos U s hsp
  simp [radialDivergence, physicalAdjusted, physicalBump, physicalDensity, l,
    HasDerivAt.deriv (f := fun t ↦ J t / t ^ e)
      ((((primitive_hasDerivAt (density_contDiff P).continuous _).comp r $ hasDerivAt_mul_const l⁻¹).mul_const _).sub
        (hG.integral_hasStrictDerivAt _ r).hasDerivAt |>.fun_div (hasDerivAt_pow e r) $ by positivity),
    fun t ↦ show physicalBarSigma P e (coordinateQ coord) f (t, s) = J t / t ^ e by
      simp [physicalBarSigma, physicalSigma, hl.ne', ← show -compactIntegral (fun R ↦ cutoff P $ R / l) 0 0 (G ·.1) (t, s) = J t by
        rw [compactIntegral, pastIntegral_eq_radialInterval (by fun_prop) hS, totalIntegral_radial]
        simp [J, G, radialSlice, radialMoment, moment]
        left
        rfl]
      by_cases h : t / l < P.a
      rw [compactIntegral, pastIntegral_eq_zero_of_le hS (t, s) ((div_lt_iff₀' hl).1 h).le]
      simp [cutoff_zero P (h.trans P.a_lt_left).le]
      rw [positiveRadius_eq_self, mul_div_cancel₀ _ hl.ne']
      all_goals linarith [P.a_pos] ]
  rcases he with rfl | rfl
  all_goals
    field_simp
    ring
end
end LocalSignedRequest

namespace LocalRankDefect
open DefectIncrementBounds
open PressureStream (Lift torusAverage torusAverage_slice_contDiff torusAverage_slice_hasCompactSupport)
open CorrectionState (radialMoment)
variable {P} [NormedAddCommGroup P] [NormedSpace ℝ P] {a b} {U : Set P}
abbrev LocalShell a b (U : Set P) (f : ScalarField $ Lift P) :=
  GaugeMomentBalances.FixedShell false a b U f
section
variable {periodic periodic'} {lo hi lo' hi' : ℕ → P → ℝ}
  {f g : ScalarField (Lift P)} (hf : GaugeShell periodic U lo hi f)
  (hg : GaugeShell periodic' U lo' hi' g) (k n) {p} (hp : p ∈ U)
include hf hg hp
open IntegratedMeanBalances StateMomentBalances SignedMeanGain in
theorem barMoment_add_on :
    radialMoment k (f + g) n p = radialMoment k f n p + radialMoment k g n p := by
  have integrable {periodic lo hi F} (hF : GaugeShell periodic U lo hi F) :=
    let h := hF.frozen n hp
    weighted_integrable (torusAverage_slice_contDiff h.1 p).continuous
      (torusAverage_slice_hasCompactSupport h.2 p) k
  have h R := meanBar_add_on hf.smooth hg.smooth n (x := ((R, p), 0)) hp
  have := integral_add (integrable hf) $ integrable hg
  simp_all [state_radialMoment_eq, IntegratedMeanBalances.radialMoment,
    averaged, liftedTorusAverage, moment, mul_add, freezeSlow, torusAverage, comp_def]
end
end LocalRankDefect

-- === NavierStokes.GaugeMomentBalances ===
namespace GaugeMomentBalances
open CorrectionState MeanIncrementBounds MeanIncrementBounds.Operators PressureStream IntegratedMeanBalances LiftedMeanResidual StateMomentBalances LocalSignedRequest RadialPullback AuxiliaryAverage MeanChartCompatibility SupportedBetween
open Prod (parameter)
variable {cL cR : ℝ}
def pressureCoefficient {S} (g : GaugeData S)
    n s :=
  (moment 2 (rho g.inner_lt_outer) / 2) * g.length n s ^ 2
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
theorem moving_pressure_moment (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (ell : S → ℝ) v
    (hf : SmOn f $ slowDomain U)
    (hs : SupportedGauge a b ell U f)
    (hp : PeriodicOn U f) (hsm : s ∈ U) (hl : 0 < ell s) :
    moment 1 (fun R ↦ torusAverage
      (meanPressure d M hab ell v f) (R, s)) =
      -(1 / 2 : ℝ) * moment 2
        (fun R ↦ torusAverage f (R, s)) +
      (moment 2 (rho hab) / 2 * ell s ^ 2) * pressureMass f s := by
  rcases mul_lt_mul_of_pos_left hab hl with hAB
  rcases mul_pos hl ha with hA
  rcases freezeSlow_contDiff hsm hf with hg
  rcases freeze hs hsm with hgs
  choose hF hFs hm using pressureSource_regular hAB hg hgs
  have hperF : TorusPeriodicLift $ pressureSource hAB $ freezeSlow s f := fun r _ Y k ↦
    congrArg (· - _) $ hp r s hsm Y k
  rcases physicalCompact_contDiff hA hAB hd hF hFs M (0, v) with hC
  rcases torusAverage_slice_contDiff hC s with hp
  have := torusAverage_contDiff hC
  rcases torusAverage_slice_hasCompactSupport
    (physicalCompact_supported hA hAB hd hFs M (0, v)) s with hsp
  have := moment_rescale hl 2 $ rho_scale hl hab
  have := integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun r _ ↦ hasDerivAt_pow 2 r)
        (fun r _ ↦ (hp.diff r).hasDerivAt)
        (weighted_integrable (hp.iterate_deriv 1).continuous hsp.deriv 2)
        (Continuous.integrable_of_hasCompactSupport ?_ hsp.mul_left)
        $ weighted_integrable hp.continuous hsp 2
  simp only [mul_sub, ← mul_assoc, fun r ↦ show deriv _ r = _ by
      erw [← averaged_graphDr hC (fun r t ↦ physicalCompact_periodic_fiber (hperF · t) r) (physicalSpeed d M) v (r, s), (torusAverage_congr_slice
          fun Y ↦ physicalGraphDeriv_physicalCompact_global hA hAB hd hF hFs ..).trans $ torusAverage_sub hF.continuous (physicalAlias_contDiff hA hAB hd hF hFs ..).continuous _,
        torusAverage_physicalAlias_zero hA hAB hd v hF hFs hperF $ hm s, sub_zero,
        torusAverage_sub_slow hg fun q ↦ rho hAB q.1 * pressureMass _ q.2] ] at this
  simp_all [↓integral_sub (weighted_integrable (torusAverage_slice_contDiff hg s).continuous (torusAverage_slice_hasCompactSupport hgs s) 2) $ (weighted_integrable (rho_contDiff hAB).continuous (meanBump hAB).hasCompactSupport_normed 2).mul_const _, ↓integral_mul_const, moment, mul_assoc, integral_const_mul, pow_succ', hl.ne', torusAverage, comp_def, freezeSlow, pressureMass, pressureFiber hab f hl]
  linarith
  fun_prop
@[simp] theorem reconstructState_idempotent (g : GaugeData S)
    c u :
    reconstructState g c (reconstructState g c u) =
      reconstructState g c u := rfl
theorem localize_mass_zero {U : Set S} {χ}
    (hchi0 : tsupport χ ⊆ U) {f} {s}
    (h : ∀ s ∈ U, pressureMass f s = 0) :
    pressureMass (fun x ↦ χ x.slowPair * f x) s = 0 := by
  simp_rw [pressureMass, torusAverage_slow_mul (χ ·.2), integral_const_mul]
  exact mul_eq_zero_of_ne_zero_imp_eq_zero (h s $ hchi0 $ subset_tsupport _ ·)

variable [FiniteDimensional ℝ S] {a b : ℝ}
open DefectIncrementBounds SignedMeanGain RadialAlias TransportPrimitive LocalRankDefect SmoothFourierData HarmonicCalculus And GaugeShell Eventually in
theorem local_moment (ha : 0 < a) {U : Set S} (hU : IsOpen U) r {u R Z T} {s : S} ε fast z t v (H : FluxFields (FixedShell true a b U) u R Z T) {e d k} (he : e = 2 ∧ d = 2 ∧ k = 1 ∨ e = 1 ∧ d = 1 ∧ k = 0)
    (hmass : ∀ n s, s ∈ U → radialMoment e u n s = 0)
    n (hs : s ∈ U) :
    radialMoment e
      (fluxResidual (nativeOperators r ε fast z t v) d k u R Z T) n s =
      ε n * fderiv ℝ (radialMoment e Z n) s z := by
  set o := nativeOperators r ε fast z t v
  rcases exists_slow_cutoff hU hs with ⟨χ, hc, hcs, hchi⟩
  let loc (f : ℕ → _ → ℝ) := localize χ ∘ f
  have fiber f : FiberGerm s (loc f n) $ f n :=
    mono hchi fun _ _ _ _ ↦ by simp_all [loc, localize]
  let Supported := FixedShell true a b (univ : Set S)
  have sm {f} (hf : Supported f) :=
    contDiffOn_univ.mp $ smooth hf n
  have commute {f} (hf : Supported f) w :
      radialMoment e (parameterPartial w (averaged f n)) = (fderiv ℝ (radialMoment e (averaged f n)) · w) := by
    funext p
    have hF : Sm $ averaged f n := torusAverage_contDiff $ sm hf
    rcases torusAverage_supported (supported hf n · trivial) with hs
    rcases (contDiff_snd.pow e).mul $ hF.comp₂ contDiff_snd contDiff_fst with hg
    have interval_moment {f} (hf : Sm f) (hs : RadiallySupported a b f) (q : S) :
        radialMoment e f q = ∫ r in a..b, r ^ e * f (r, q) :=
      .symm $ radialIntegral_eq_whole (by fun_prop) fun _ h ↦
          hs $ right_ne_zero_of_mul h
    rw [funext $ interval_moment hF hs, (parameterIntegral_hasFDerivAtOn isOpen_univ hg.contDiffOn a b trivial).fderiv,
      ContinuousLinearMap.intervalIntegral_apply, interval_moment (parameterPartial_smooth w hF) (radialSupport_fderiv_apply hs _)]
    congr 1 with r
    simpa [parameterPartial, parameterDerivative] using congrArg (· w) $
      (((hF.diff _).hasFDerivAt.comp p (hasFDerivAt_prodMk_right r p)).const_mul $ r ^ e).unique $ (hg.diff _).hasFDerivAt.comp p $ hasFDerivAt_prodMk_left p r
    apply Continuous.intervalIntegrable
    have := hg.continuous_fderiv nofun
    unfold parameterDerivative
    fun_prop
  have globalize {f} (hf : FixedShell true a b U f) : Supported $ loc f :=
    ⟨fun n ↦ (localize_smooth hU hc hcs $ smooth hf n).contDiffOn,
      fun n _ _ hn ↦ localize_supported hcs (supported hf n) hn,
      fun n r s _ ↦ localize_periodic hcs (hf.periodic n) r s⟩
  choose hu hR hZ hT using H.imp globalize $ imp globalize $ imp globalize globalize
  have hm : radialMoment e (averaged (loc u) n) = 0 := by
    funext q
    simpa [← state_radialMoment_eq, CorrectionState.radialMoment, loc, localize, mul_left_comm] using
      localize_mass_zero hcs $ hmass n
  trans radialMoment e (fluxResidual o d k (loc u) (loc R) (loc Z) (loc T)) n s
  apply radialMoment_congr_fiber
  intro r Y
  have hf f := (fiber f).eventuallyEq r Y
  simp [time_eq_along, dr_eq_along, along, Operators.radialDiv, Operators.viscosity, dz_eq_along, fun f ↦ (hf f).fderiv_eq (𝕜 := ℝ), fun f ↦ self_of_nhds $ hf f,
    (dr_germ o (hf u)).fderiv_eq, (dz_germ o (hf u)).fderiv_eq]
  rw [← EventuallyEq.fderiv_eq $ mono (fiber Z) fun t ↦ radialMoment_congr_fiber e n t,
    state_radialMoment_eq, funext $ state_radialMoment_eq e _ n]
  generalize loc u = u at *
  have C : ShellChart (univ : Set S) (fun _ _ ↦ a) fun _ _ ↦ b :=
    by constructor <;> simp [ha, continuous_const]
  have hz {f} (hf : Supported f) :
      averaged (dz o f) n = parameterPartial (ε n • z) (averaged f n) ∧ averaged (time o f) n = parameterPartial (-ε n • t) (averaged f n) := by
    constructor <;> funext q <;> [have := dz_eq_along o; have := time_eq_along o] <;>
    simpa [o, nativeOperators, graphOperators, parameterPartial, averaged] using
      (torusAverage_congr_slice fun _ ↦ this ..).trans $ average_derivative (sm hf) (hf.periodic n · · trivial) _ q
  let W f r := averaged f n (r, s)
  have sl {f} (hf : Supported f) : Sm (W f) := torusAverage_slice_contDiff (sm hf) s
  have cs {f} (hf : Supported f) :=
    torusAverage_slice_hasCompactSupport (supported hf n · trivial) s
  let G r := r ^ e * (W (loc R) r - ε n * deriv (W u) r - W (loc T) r) + ε n * k * r * W u r
  have hG : ContDiff ℝ ∞ G := by fun_prop
  rcases cs hu with hyc
  have hGc : HasCompactSupport G :=
    ((((cs hR).sub hyc.deriv.mul_left).sub (cs hT)).mul_left).add hyc.mul_left
  have hG' : Integrable $ deriv G := hG.deriv'.diff.continuous.integrable_of_hasCompactSupport hGc.deriv
  have part {F} (hF : Supported F) :=
    weighted_integrable (sl hF).continuous (cs hF) e
  rcases dz hu C o with hdu
  rcases part $ time hu C o with h1
  rcases part $ dz hZ C o with h2
  rcases part $ dz hdu C o with h3
  refine (integral_congr_ae ?_).trans $ (integral_add hG' $ (h1.fun_add h2).sub' $ h3.const_mul $ ε n).trans ?_
  filter_upwards [volume.ae_ne 0] with r hne
  have hD {f} (hf : Supported f) := (sl hf).diff
  have := (sl hu).deriv'.diff
  simp (maxDischargeDepth := 12) [Operators.radialDiv, sub_eq_add_neg, 
    fun {f g} (hf : Supported f) (hg : Supported g) q ↦ show averaged (f + g) n q = averaged f n q + averaged g n q from
      meanBar_add_on hf.smooth hg.smooth n (x := (q, 0)) trivial,
    fun f q ↦ show averaged (invRadius o * f) n q = q.1⁻¹ * averaged f n q ∧ averaged (-f) n q = -averaged f n q ∧ ∀ c : ℝ, averaged (c • f) n q = c • averaged f n q from ⟨integral_const_mul q.1⁻¹ _, integral_neg _, (integral_smul · _)⟩,
    fun {f} (hf : Supported f) R ↦ show averaged (dr o f) n (R, s) = deriv (W f) R from
      (torusAverage_congr_slice fun _ ↦ graphOperators_dr ..).trans $ averaged_graphDr (sm hf) (hf.periodic n · · trivial) ..,
    W, Supported, hu, hR, hZ, hT,
    fun p ↦ show UnitPeriodic (radialProfile o ⟨p, ·⟩) from fun _ _ ↦ rfl, C,
    show LocalOperators univ o from ⟨rfl, contDiffOn_const.mul $ contDiffOn_fst.fst.rpow_const_of_ne fun _ hx ↦ hx.1.ne'⟩, GaugeShell.dr, GaugeShell.viscosity,
    show averaged (viscosity o k u) n = averaged (ε n • (dr o (dr o u) + invRadius o * dr o u + dz o (dz o u) -
        k • (invRadius o * (invRadius o * u)))) n from rfl,
    add, neg,
    GaugeShell.dz, inv_mul, smul,
    GaugeShell.time]
  simp (disch := fun_prop) [G]
  rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> grind
  simp (disch := fun_prop) [integral_eq_zero_of_hasDerivAt_of_integrable (fun r ↦ (hG.diff r).hasDerivAt) hG' $ hG.continuous.integrable_of_hasCompactSupport hGc,
    integral_sub, integral_add, integral_const_mul, W, ← moment.eq_1, ← IntegratedMeanBalances.radialMoment.eq_1]
  rw [(hz hdu).1, commute hdu]
  simp [hz, commute, hZ, hu, hm]

abbrev MovingField {coord} (U : SlowRegion coord) a b :=
  GaugeOn true a b (qLength coord) U.carrier
variable {f : ScalarField MeanPoint} {a b coord : ℝ} {U : SlowRegion coord}
  (g : GaugeData Plane) (c : Context MeanPoint) (u : State MeanPoint)
theorem MovingField.containing {c e}
 (hf : MovingField U a b f)
    (hl : ∀ s ∈ U.carrier, c ≤ qLength coord s * a)
    (hr : ∀ s ∈ U.carrier, qLength coord s * b ≤ e) :
    FixedShell true c e U.carrier f :=
  hf.enlarge (by simp_all) $ by simp_all
theorem MovingField.radialMoment_smooth
    (ha : 0 < a) (hab : a < b) (hf : MovingField U a b f)
    e n : SmOn (CorrectionState.radialMoment e f n) U.carrier := by
  rcases hf.radial_mul $ contDiff_id.pow e with h
  exact (liftedPressureMass_smooth U ha hab (h.smooth n) $ h.supported n).comp
    insertSlow.contDiff.contDiffOn fun _ ↦ id
def axialDebtPotential :=
  fun n s ↦ axialDefect c u n s +
    pressureCoefficient g n s * pressureDefect c u n s

variable (U)
theorem pressureCoefficient_unweighted (P : Patch) (hcL : 0 < cL) (hcR : 0 < cR) {ε} {L} (scaleBounds : JetScaleBounds ε L) {g} (hg : ∀ n, g.length n = qLength coord)
    :
    UnweightedClass (movingStripData U P.b P.a_pos hcL hcR scaleBounds) 0
      (fun n x ↦ pressureCoefficient g n x.slowPair) :=
  class_congr ((chartKernel_unweighted contDiffOn_fst).const_smul _) fun n x hx ↦ by
    rw [pressureCoefficient, hg, qLength, Real.sq_sqrt]
    rfl
    exact le_of_lt $ U.chartQ_pos hx.1
end GaugeMomentBalances

-- === NavierStokes.LocalRankDefect ===
namespace LocalRankDefect
open DefectIncrementBounds MeanIncrementBounds PressureStream VolterraCore IntegratedMeanBalances FiveRowRank TransportPrimitive RadialAlias RadialPullback intervalIntegral ParametricRephase VolterraRegularity
open CorrectionState (Context RankData State debt radialMoment rankAngular rankDesiredAxial)
variable {P}
/-- Integrate a field that agrees with a single radial profile on the fiber. -/
theorem barMoment_eq_integral {f : ScalarField (Lift P)} {F : ℝ → ℝ} {k n} {p}
    (h : ∀ R Y, f n ((R, p), Y) = F R) :
    radialMoment k f n p = ∫ R, R ^ k * F R := by
  simp [CorrectionState.radialMoment, pressureMass, torusAverage, comp_def, Prod.radialCoord, h]
variable [NormedAddCommGroup P] [NormedSpace ℝ P] {a b} {U : Set P} {x o f} (hf : LocalShell a b U f)
namespace LocalShell
include hf
theorem dz (hU : IsOpen U) (o : Operators $ Lift P) :
    LocalShell a b U $ o.dz f :=
  (hf.directional hU (by fun_prop) (by fun_prop) _).band_mul _
theorem radialDiv (ha : 0 < a) (hU : IsOpen U) (ho : LocalOperators U o) c : LocalShell a b U $ o.radialDiv c f :=
  GaugeShell.radialDiv hf ⟨hU, by fun_prop, by fun_prop, by simp [ha]⟩ ho nofun c
end LocalShell
def IsSlowOn (U : Set P) (f : ScalarField $ Lift P) :=
  ∀ n R p, p ∈ U → ∀ Y, f n ((R, p), Y) = f n ((R,p),0)

structure RankGeometry (g : GaugeData P) (r : RankData P)
    (U : Set P) (c : Context $ Lift P) (u : State $ Lift P) : Prop where
  primitive_inner_pos : 0 < g.inner
  exponent_pos : 0 < g.exponent
  lambda_pos : 0 < r.lambda
  inner_pos : 0 < r.inner
  inner_lt_outer : r.inner < r.outer
  coefficient_ne : ∀ n x, x ∈ U → r.coefficient n x ≠ 0
  length_pos : ∀ n x, x ∈ U → 0 < r.length n x
  velocity_ne : ∀ n x, x ∈ U → r.velocity n x ≠ 0
  coefficient_smooth : ∀ n, SmOn (r.coefficient n) U
  length_smooth : ∀ n, SmOn (r.length n) U
  velocity_smooth : ∀ n, SmOn (r.velocity n) U
  debt_smooth : ∀ n, SmOn (debt c u n) U
  gauge_length_pos : ∀ n x, x ∈ U → 0 < g.length n x
  gauge_left : ∀ n x, x ∈ U → g.length n x * g.inner ≤ r.length n x * r.inner
  gauge_right : ∀ n x, x ∈ U → r.length n x * r.outer ≤ g.length n x * g.outer
  angular_model : ∀ n x, x ∈ U → ∀ R ∈ Ioo (r.length n x * r.inner) (r.length n x * r.outer),
    c.base.angular n ((R, x), 0) =
      background r.lambda (r.coefficient n x) (r.length n x) (r.velocity n x) R
  axial_model : ∀ n x, x ∈ U → ∀ R ∈ Ioo (r.length n x * r.inner) (r.length n x * r.outer),
    c.base.axial n ((R, x), 0) = 0
theorem streamBeta_smul a w (F : Lift P → ℝ) :
    streamBeta (a • w) F = fun p ↦ a * streamBeta w F p := by
  unfold streamBeta graphDz
  simp [← smul_eq_mul, ← map_smul]
theorem rankStage_covariance g (r : RankData P) axial c u :
    (rankStageState g r axial c u).covariance = u.covariance := by
  unfold rankStageState State.addIncrement
  simp
  rfl
namespace RankGeometry
section
variable {g r c u} (hg : RankGeometry g r U c u)
include hg
theorem rank_shell channel :
    GaugeShell false U (fun n x ↦ r.length n x * r.inner) (fun n x ↦ r.length n x * r.outer)
      (fun n ↦ slowLift $ CorrectionState.rankField r c u n channel) :=
  ⟨fun n ↦ by
    have hl := hg.length_smooth n
    have hV := hg.velocity_smooth n
    cases channel <;> [have hK := @deltaV_joint_contDiffOn; have hK := @gamma_joint_contDiffOn]
    all_goals exact ((hV.comp contDiffOn_snd fun _ ↦ And.right).mul $ hK _ _ _ (hg.coefficient_smooth n) (contDiffOn_pi' fun i ↦
      (contDiffOn_pi.mp (hg.debt_smooth n) i).div ((hl.pow _).mul (hV.pow 2))
        fun y hy ↦ by simp [hy, hg.velocity_ne, (hg.length_pos n y hy).ne']) (hg.coefficient_ne n)).comp ((contDiffOn_fst.fst.div (hl.comp contDiffOn_fst.snd fun _ ↦ id) fun x hx ↦ (hg.length_pos n _ hx).ne').prodMk contDiffOn_fst.snd) fun _ ↦ (mk_mem_prod trivial ·),
    fun n _ hp hn ↦ Ioo_subset_Icc_self $ increment_tsupport _ _ _ _ (hg.length_pos n _ hp)
      hg.inner_lt_outer _ $ subset_tsupport _ hn⟩
theorem desired_supportedGauge n :
    SupportedGauge r.inner r.outer (r.length n) U
      $ slowLift $ rankDesiredAxial r c u n := (hg.rank_shell _).supported n
theorem model_rows n (hx : x ∈ U) :
    FiveRowRank.FiveRows (background r.lambda (r.coefficient n x) (r.length n x) (r.velocity n x))
      0 (debt c u n x) (fun R ↦ rankAngular r c u n (R, x)) (fun R ↦ rankDesiredAxial r c u n (R, x)) := by
  let l := r.length n x
  let v := r.velocity n x
  rcases hg.length_pos n x hx with hl
  have := hg.velocity_ne n x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := five_rows _ _ _ _ (normalizeDebt l v $ debt c u n x)
    hg.lambda_pos (hg.coefficient_ne n x hx) hg.inner_pos hg.inner_lt_outer
  and_intros <;> [rw [integral_rescale hl (c := l ^ 2 * v), h1]; rw [integral_rescale hl (c := l * v), h2];
    rw [integral_rescale hl (c := v ^ 2 / l), h3]; rw [integral_rescale hl (c := l ^ 2 * v ^ 2), h4];
    rw [integral_rescale hl (c := l * v ^ 2), h5] ]
  all_goals intros
  all_goals simp +zetaDelta [scaleField, hl.ne', normalizeDebt, MeanRankUpdate.background, rankAngular, rankDesiredAxial, CorrectionState.rankField, increment, deltaVLinearMap, gammaLinearMap, deltaV, gamma, LocalizedMomentRepair.repairLinearMap, angularDebtLinearMap, axialDebtLinearMap]
  all_goals field_simp
/-- The rank source is constant on the torus and has zero weighted mass.
Its gauge primitive is the regular radial primitive on each slow fiber. -/
theorem potential_readout n {p} (hp : p.slowPair ∈ U) :
    rankPotential g r c u n p =
      regularPrimitive 1 (fun R ↦ rankDesiredAxial r c u n (R, p.slowPair)) p.radialCoord ∧
    (rankPotential g r c u n p ≠ 0 →
      p.radialCoord ∈ Icc (r.length n p.slowPair * r.inner) (r.length n p.slowPair * r.outer)) := by
  let F (q : Lift P) := q.radialCoord * rankDesiredAxial r c u n (q.radialCoord, p.slowPair)
  have hl := hg.gauge_length_pos n _ hp
  have hlo := mul_pos hl hg.primitive_inner_pos
  have hab := mul_lt_mul_of_pos_left g.inner_lt_outer hl
  rcases ((hg.rank_shell _).radial_mul contDiff_id).frozen n hp with ⟨hF : Sm F, hs⟩
  have hs' : RadiallySupported _ _ F :=
    hs.trans $ preimage_mono $ Icc_subset_Icc (hg.gauge_left n _ hp) $ hg.gauge_right n _ hp
  have htotal := (totalIntegral_radial F 0 0 p).trans (hg.model_rows n hp).2.1
  rw [show rankPotential g r c u n p = pastIntegral 0 0 F p / p.radialCoord by
    refine congrArg (· / _) $ (compactReadouts_freeze p).1.trans ?_
    change physicalCompact _ _ _ _ _ F p = _
    rcases le_or_gt _ p.radialCoord with hr | hr
    simp_all [physicalCompact_eq_radialIntegral hlo hab hg.exponent_pos hF hs' _ _ p hr,
        pastIntegral_eq_radialInterval hF.continuous hs', radialSlice, F, totalIntegral_eq_radialInterval hF.continuous hs']
    rw [radial_zero_of_lt
        (physicalCompact_supported hlo hab hg.exponent_pos hs' _ _) hr,
        pastIntegral_eq_zero_of_le hs' p hr.le] ]
  constructor
  simpa [pastIntegral_eq_radialInterval hF.continuous
    (hs'.trans $ preimage_mono $ Icc_subset_Icc_left hlo.le), radialSlice, regularPrimitive, weightedMean, mul_comm _ p.radialCoord, mul_assoc, mul_div_cancel_left_of_imp (mul_eq_zero_of_left · _)] using
    congrArg (· / p.radialCoord) (smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun R ↦ R * rankDesiredAxial r c u n (R, p.slowPair)) p.radialCoord).symm
  intro hn
  use le_of_not_gt (left_ne_zero_of_mul hn $ pastIntegral_eq_zero_of_le hs p ·.le),
    le_of_not_gt fun h ↦ left_ne_zero_of_mul hn $ (pastIntegral_eq_total_of_ge hs p h.le).trans htotal

variable [FiniteDimensional ℝ P] (hU : IsOpen U)
include hU
theorem potential_shell :
    GaugeShell false U (fun n x ↦ r.length n x * r.inner) (fun n x ↦ r.length n x * r.outer)
      (rankPotential g r c u) := by
  constructor
  intro n
  exact (contDiffOn_fst.fst.mul $ intervalIntegral_contDiffOn_of_joint
    (slowDomain_open hU) ((contDiffOn_snd.pow 1).mul $ ((rank_shell hg _).smooth n).comp
      (((contDiff_snd.mul contDiff_fst.fst.fst).prodMk contDiff_fst.fst.snd).prodMk contDiff_fst.snd).contDiffOn
      mapsTo_fst_prod) zero_le_one).congr fun _ hp ↦ (potential_readout hg n hp).1
  intro n _ hp
  exact (potential_readout hg n hp).2
open RadialSplit in
theorem axial_exact_on 
    axial n {p} (hp : p.slowPair ∈ U) :
    (rankIncrementState g r axial c u).axial n p =
      rankDesiredAxial r c u n (p.radialCoord, p.slowPair) := by
  let F R := rankDesiredAxial r c u n (R, p.slowPair)
  change graphDr _ _ _ p + _ / _ = _
  choose hs hsupp using (hg.rank_shell .axial).frozen n hp
  have hJ := (regularPrimitive_hasDerivAt_on (mem_ball_zero_iff.2 $ lt_add_one _)
    1 (show Continuous F from hs.continuous.comp $ continuous_point_of continuous_id continuous_zero).continuousOn).2.comp_hasFDerivAt p radiusLinear.hasFDerivAt
  rw [graphDr_eq_on_radialFiber (((hg.potential_shell hU).smooth n).contDiffAt_open (slowDomain_open hU) hp).diffAt hJ.differentiableAt fun R Y ↦ (hg.potential_readout n (p := ((R, _), Y)) hp).1, graphDr, hJ.fderiv]
  have : F 0 = 0 := radial_zero_of_lt hsupp (z := 0) $ mul_pos (hg.length_pos n _ hp) hg.inner_pos
  by_cases p.radialCoord = 0
  all_goals simp_all [equiv, regularPrimitive, radialVector, weightedMean, hg.potential_readout n hp, F]
end
variable [FiniteDimensional ℝ P] {g r c u} (hg : RankGeometry g r U c u) (hU : IsOpen U) (axial)
include hg hU
theorem axial_slow_on : IsSlowOn U (rankIncrementState g r axial c u).axial := by
  simp_all [IsSlowOn, hg.axial_exact_on]
end RankGeometry
end LocalRankDefect

-- === NavierStokes.MovingMomentBounds ===
namespace MovingMomentBounds
open DefectIncrementBounds (GaugeShell)
open MeanIncrementBounds.Operators (invRadius)
open CorrectionState MeanIncrementBounds LocalSignedRequest
open LocalRankDefect (IsSlowOn RankGeometry LocalOperators positiveDomain barMoment_add_on barMoment_eq_integral
  rankStage_covariance)
variable {coord cL cR a b : ℝ}
section
variable {U : SlowRegion coord} {ha : 0 < a} (hab : a < b) {hcL : 0 < cL} {hcR : 0 < cR} {ε L : Nseq} {scaleBounds : JetScaleBounds ε L}
include hab
section
variable {f α} (hf : ∀ n, SmOn (f n) (slowDomain U.carrier)) (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n)) (hclass : MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f)
include hf hs hclass
theorem radialMoment_mem k :
    UnweightedClass
      (localSlowStripData U.isOpen scaleBounds) α
      (radialMoment k f) :=
  ((liftedPressureMass_moving hab
    ((⟨hf, hs⟩ : GaugeShell false ..).radial_mul $ contDiff_id.pow k)
    $ meanClass_radialMultiply_moving (contDiff_id.pow k) hclass).precomp_linear insertSlow).restrict
    (fun i _ hx ↦ ⟨hx.1, i.zero_le⟩) rfl $ by
      ext
      simp [JetContext.pullback, StripData.growth, localSlowStripData, slowStripData]
end
end
section
variable {U : SlowRegion coord} {g r} {ha : 0 < g.inner} {hcL : 0 < cL} {hcR : 0 < cR} {ε L} {scaleBounds : JetScaleBounds ε L} (hell : ∀ n, g.length n = qLength coord) {axial : Plane × Plane} {c : Context MeanPoint} {u : State MeanPoint} (hg : RankGeometry g r U.carrier c u)
open StateMomentBalances DefectIncrementBounds.GaugeShell Triple State LocalRankDefect.RankGeometry in
include hell hg in
theorem rankStage_defectBounds {κ H σ : ℝ}
    (hop : LocalOperators U.carrier c.operators)
    (hbc : SmoothTriple (positiveDomain U.carrier) c.base)
    (hmc : SmoothTriple (slowDomain U.carrier) u.mean)
    (hms : Triple.All (fun f ↦ ∀ n, SupportedGauge g.inner g.outer
      (qLength coord) U.carrier (f n)) u.mean)
    (hWc : ∀ i j, SmoothOn (slowDomain U.carrier) $ u.covariance i j)
    (hWs : ∀ i j n, SupportedGauge g.inner g.outer (qLength coord) U.carrier (u.covariance i j n))
    (hV : IsSlowOn U.carrier c.base.angular)
    (hG : IsSlowOn U.carrier c.base.axial) :
    let s := movingStripData U g.outer ha hcL hcR scaleBounds
    OperatorBounds s c.operators κ → BaseBounds s c.base → CumulativeBounds s u.mean →
      IncrementBounds s H (rankIncrementState g r axial c u) → 9 / 10 ≤ H →
      1 + σ ≤ H + 9 / 10 - 2 * κ →
      DefectBounds (localSlowStripData U.isOpen scaleBounds) σ c (rankStageState g r axial c u) := by
  intro s ho hb hm hi hH hsig i
  rcases axial_exact_on hg U.isOpen axial with ax
  let Shell := GaugeOn false g.inner g.outer (qLength coord) U.carrier
  have hw i j : Shell _ := ⟨hWc i j, hWs i j⟩
  have hmu : All Shell u.mean := by
    cases hmc
    cases hms
    constructor <;> constructor <;> assumption
  set h := rankIncrementState g r axial c u with hh
  rcases rank_shell hg _ with hz
  have hhi : All Shell h :=
    have hl {c} n := (length_smooth hg n).continuousOn.mul_const c
    All.map ⟨neg $ directional (potential_shell hg U.isOpen) U.isOpen hl hl _, rank_shell hg _,
      ⟨(smooth hz · |>.congr fun _ ↦ ax _), fun n x hx ↦ ax n hx ▸ supported hz n x hx⟩⟩ (enlarge · (hell · ▸ gauge_left hg _) (hell · ▸ gauge_right hg _))
  rcases shellChart U ha _ with C
  let G m := gr c.operators c.base m u.covariance
  let radial := c.operators.invRadius * (2 : ℝ) • (c.base.angular * h.angular)
  let E := G (updated u.mean h) - G u.mean - radial
  rcases gr C hop (by nofun) hmu hbc hw with h0
  rcases inv_mul (smul (coefficient_mul hhi.angular C hbc.angular nofun) 2) C hop with hrs
  have he : Shell E :=
    sub (sub (gr C hop (by nofun) (hmu.updated hhi add) hbc hw) h0) hrs
  rcases cross_component C hhi $ hmc.map (· · |>.mono inter_subset_right) with hq
  rcases hq 2 1 with h21
  rcases hq 2 2 with h22
  rcases radialMoment_mem g.inner_lt_outer he.smooth he.supported $ (gr_remainder_mem ho hb hm hi hH u.covariance
    (hWc · · · |>.mono inter_subset_left)).mono_exponent hsig with hE
  fin_cases i <;> [apply class_congr $ hE 0;
    apply class_congr $ radialMoment_mem g.inner_lt_outer h21.smooth h21.supported
      ((meanCrossDelta_mem ho hm.axial hm.angular hi.axial hi.angular hH).mono_exponent _) 2;
    apply class_congr $ (radialMoment_mem g.inner_lt_outer h22.smooth h22.supported
      ((meanCrossDelta_mem ho hm.axial hm.axial hi.axial hi.axial hH).mono_exponent _) 1).sub $
      (hE 2).const_smul 2⁻¹]
  any_goals linarith [ho.kappa_nonneg]
  all_goals
    intro n x hx
    let inc ch R := rankField r c u n ch (R, x)
    let V := background r.lambda (r.coefficient n x) (r.length n x) $ r.velocity n x
    rcases model_rows hg n hx with ⟨-, -, h3, h4, h5⟩
    have hA R Y : let P := ((R, x), Y); h.angular n P = inc _ R ∧ h.axial n P = inc _ R ∧
        ∀ ch, c.base.angular n P * inc ch R = V R * inc ch R ∧ c.base.axial n P * inc ch R = 0 :=
      ⟨rfl, ax n hx, fun ch ↦ by
        by_cases he : inc ch R = 0
        · simp_all
        simp [V, hV n R x hx, hG n R x hx, angular_model hg n x hx, axial_model hg n x hx,
          increment_tsupport ch _ _ _ (length_pos hg n x hx) hg.inner_lt_outer _ $ subset_tsupport _ he]⟩
    let p R := 2 * V R / R * inc .angular R
    have hcancel : -debt c u n x 2 = -2⁻¹ * ∫ R, R ^ 2 * p R := by
      rw [← integral_const_mul, ← h5]
      congr 1 with R
      simp [p, rankAngular, div_mul_eq_mul_div, mul_div_assoc', div_sq_cancel]
      ring
    simp [debt, pressureDefect,
      thetaDefect, axialDefect, State.gr,
      ↓rankStage_covariance, rankStageState, reconstructState, addIncrement, ← hh] at hcancel ⊢
    try rw [show gr _ _ _ u.covariance = G u.mean + radial + E by simp +zetaDelta,
      barMoment_add_on (add h0 hrs) he, barMoment_add_on h0 hrs, barMoment_eq_integral (f := radial) (F := p) fun R Y ↦ by
        simp [radial, invRadius, hop.radius_eq, hA]; ring]
    all_goals try exact hx
  · simpa [add_eq_zero_iff_eq_neg'] using! h3
  · rcases add (theta_axial C hmu hbc) $ hw 2 1 with h1
    rcases coefficient_mul hhi.axial C hbc.angular nofun with h2
    rw [(radialMoment_congr_fiber 2 n x fun R Y ↦ by
        simp [thetaAxial, updated, mul_add, hA]; ring).trans $ barMoment_add_on (add h2 h1) h21 2 n hx, barMoment_add_on h2 h1,
      barMoment_eq_integral]
    · simpa [add_eq_zero_iff_eq_neg] using! h4
    simp [hA]
    intro
    rfl
    exact hx
  · rw [(radialMoment_congr_fiber 1 n x fun R Y ↦ by simp [axialAxial, updated, mul_add, hA]; ring).trans
      $ barMoment_add_on (add (diag_component C hmu hbc 2) $ hw 2 2) h22 1 n hx]
    simp_all [axialAxial]
    linarith
end
end MovingMomentBounds

end

noncomputable section
open Filter Function MeasureTheory Set HarmonicFields PhysicalMeanDomain
-- === NavierStokes.LabelSumBounds ===
namespace LabelSumBounds
open PeriodizedWaveBounds Finset SlotColoring TorusInverse Complex Real CorrectionState SignedMeanGain
open HarmonicResidual (band_sub realAngularMean_add realCoefficients)
open PartitionedCovariance (SlotSystem slotSet sum_product_diagonal)
variable {N} {ι E : Type*} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s P}
abbrev WindowPoint := ℝ × SlowPoint
def closedWindow d l :=
  Icc ((l.1 : ℝ) - 2) ((l.1 : ℝ) + 2) ×ˢ physicalBox d l
theorem closedWindow_adjacency {d l k x}
    (hl : 1 ≤ l.1) (hk : 1 ≤ k.1) (hne : l ≠ k)
    (hxl : x ∈ closedWindow d l) (hxk : x ∈ closedWindow d k) : Adj d l k := by
  simp_all [closedWindow]
  exact ⟨hl, hk, hne, by rify; linarith, by rify; linarith, _, hxl.2, hxk.2⟩
/-- A bounded number of windows can contribute jets at any point. -/
theorem window_sum {B} {C : JetContext B D} {w} {loss}
    {f : B × ι → D → E}
    (hf : WeightedJets (C.reindex Prod.fst) (w ∘ Prod.fst) loss f)
    (hU : ∀ i, IsOpen (C.carrier i))
    (hw : ∀ i x, x ∈ C.carrier i → 0 ≤ w i x)
    (J : B → Finset ι) (label : B → ι → Label)
    (hinj : ∀ i, InjOn (label i) (J i : Set ι))
    (hlevel : ∀ i, ∀ l ∈ J i, 1 ≤ (label i l).1)
    d (χ : B → D → WindowPoint) (hchi0 : ∀ i, ContinuousOn (χ i) (C.carrier i))
    (hs : ∀ i l, l ∈ J i → ∀ x ∈ C.carrier i, f (i,l) x ≠ 0 → χ i x ∈ closedWindow d (label i l)) :
    WeightedJets C w loss (fun i x ↦ ∑ l ∈ J i, f (i,l) x) := by
  classical
  refine hf.window_sum 2250 hw fun i x hx ↦ ⟨_, ?_, by
    filter_upwards [(eventually_all_finset $ J i).2 fun l hl ↦
    eventually_imp_distrib_right.mpr (PhysicalWaveSum.closed_property_on_tsupport (hU i) hx ((hchi0 i).continuousAt_open (hU i) hx)
        (by exact isClosed_Icc.prod $ physicalBox_closed ..) (hs i l hl) ∘ mem_closure_iff_frequently.mpr)] with y hy using (sum_filter_of_ne hy).symm⟩
  simpa using card_le_card_of_injOn (colorData ∘ label i) (fun _ _ ↦ mem_univ _) (by grind [closedWindow_adjacency, colorData_proper d, InjOn, mem_filter])

theorem uniform_realCoefficients {α}
    (a : ι → ℕ → Coefficients D)
    (ha : ∀ j, UniformWaveClass s P α fun l n x ↦ a l n j x) j :
    UniformWaveClass s P α (fun l n x ↦ realCoefficients (a l n) j x) := by
  simpa using (ha j).conj_average $ ha $ -j
abbrev BlockVelocityJets (s : StripData D) (P : ι → ℕ → D → ℝ) (α : ℝ)
    (b : ι → HarmonicBlock D) :=
  ∀ i j, UniformWaveClass s P α fun l n x ↦ (b l).velocity n i j x
abbrev BlockBandLimited (N : ℕ) (b : ι → HarmonicBlock D) :=
  ∀ l, (b l).BandLimited N
structure SameCarrier (a b : HarmonicBlock D) : Prop where
  frequency : b.frequency = a.frequency
  phase : b.phase = a.phase
  angular : b.angularFrequency = a.angularFrequency
variable (labels : ℕ → Finset ι)
def fieldSum (u : ι → Oscillation D) :=
  fun n p i ↦ ∑ l ∈ labels n, u l n p i
def AngularContinuous (u : Oscillation D) :=
  ∀ n x i, Continuous fun θ ↦ u n (x, θ) i
theorem block_angularContinuous (a : HarmonicBlock D) : AngularContinuous a.oscillation :=
  fun _ _ _ ↦ Complex.continuous_re.comp $ field_angular_continuous ..
def SupportedOscillations {d h vr vt}
    (sys : SlotSystem d h vr vt)
    (label : ℕ → ι → Label) (χ : ℕ → D → WindowPoint)
    (Y : ℕ → D → Plane) (U : Set D) (u : ι → Oscillation D) :=
  ∀ l n x, x ∈ U → ∀ θ i, u l n (x, θ) i ≠ 0 →
    χ n x ∈ closedWindow d (label n l) ∧
      Y n x ∈ SlotGeometry.liftedSupport (nativeIndex h (label n l).1)
        (slotSet h sys.radius vr vt $ label n l)
/-- Geometry and weight shared by every covariance on a family of windows. -/
structure CovarianceContext (s : StripData D) (P : ι → ℕ → D → ℝ) where
  width : ℝ
  exponent : ℝ
  vr : Plane
  vt : Plane
  slots : SlotSystem width exponent vr vt
  labels : ℕ → Finset ι
  label : ℕ → ι → Label
  injective : ∀ n, InjOn (label n) (labels n : Set ι)
  level : ∀ n l, l ∈ labels n → 1 ≤ (label n l).1
  window : ℕ → D → WindowPoint
  window_continuous : ∀ n, ContinuousOn (window n) s.domain
  auxiliary : ℕ → D → Plane
  envelope_nonneg : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x
  envelope_le_one : ∀ l n x, x ∈ s.domain → P l n x ≤ 1

abbrev CovarianceContext.Supports {s : StripData D} {P : ι → ℕ → D → ℝ}
    (W : CovarianceContext s P) :=
  SupportedOscillations W.slots W.label W.window W.auxiliary s.domain

section
variable {d h} {vr vt : Plane} {sys : SlotSystem d h vr vt}
  {label χ Y U} {u v : ι → Oscillation D}
  (hu : SupportedOscillations sys label χ Y U u) (hv : SupportedOscillations sys label χ Y U v)
include hu hv
theorem SupportedOscillations.add :
    SupportedOscillations sys label χ Y U (fun l ↦ u l + v l) := by
  simp_all [SupportedOscillations]
  grind
theorem SupportedOscillations.sub :
    SupportedOscillations sys label χ Y U (fun l ↦ u l - v l) := by
  simp_all [SupportedOscillations]
  grind
end
def symmetricCovariance (u v : Oscillation D) :=
  bilinearCovariance u v + bilinearCovariance v u
theorem symmetric_covariance_class {s} {α} {u v : Oscillation D}
    (h : ∀ i j, MeanClass s α (bilinearCovariance u v i j)) i j :
    MeanClass s α (symmetricCovariance u v i j) :=
  (h i j).add $ bilinearCovariance_comm .. ▸ h j i
section
variable {u v w : Oscillation D} (hu : AngularContinuous u) (hv : AngularContinuous v) (hw : AngularContinuous w)
include hu hv hw
theorem covariance_add_left :
    bilinearCovariance (u + v) w = bilinearCovariance u w + bilinearCovariance v w := by
  ext
  unfold bilinearCovariance angularAverage
  simp [add_mul]
  apply_rules [realAngularMean_add, Continuous.mul]
theorem covariance_add_right :
    bilinearCovariance u (v + w) = bilinearCovariance u v + bilinearCovariance u w := by
  ext
  simp_all [bilinearCovariance_comm u, covariance_add_left]
end
export HarmonicWaveInteraction (addBlock)
variable (a b : HarmonicBlock D)
def subBlock :=
  { a with velocity := fun n i ↦ a.velocity n i - b.velocity n i
           pressure := fun n ↦ a.pressure n - b.pressure n }
theorem addBlock_oscillation (a b : HarmonicBlock D) (h : SameCarrier a b) :
    (addBlock a b).oscillation = a.oscillation + b.oscillation := by
  cases h
  ext
  unfold addBlock HarmonicBlock.oscillation
  simp_all
variable {a b}
theorem subBlock_oscillation (h : SameCarrier a b) :
    (subBlock a b).oscillation = a.oscillation - b.oscillation := by
  cases h
  ext
  simp_all [subBlock, HarmonicBlock.oscillation]
structure SignedFamily (s : StripData D) (P : ι → ℕ → D → ℝ) (α δ β η : ℝ) where
  primary : ι → HarmonicBlock D
  old : ι → HarmonicBlock D
  tangent : ι → HarmonicBlock D
  curl : ι → HarmonicBlock D
  bandwidth : ℕ
  primary_band : BlockBandLimited bandwidth primary
  old_band : BlockBandLimited bandwidth old
  tangent_band : BlockBandLimited bandwidth tangent
  curl_band : BlockBandLimited bandwidth curl
  primary_carrier : ∀ l, SameCarrier (old l) (primary l)
  tangent_carrier : ∀ l, SameCarrier (old l) (tangent l)
  curl_carrier : ∀ l, SameCarrier (old l) (curl l)
  old_bounds : BlockVelocityJets s P α old
  difference_bounds : ∀ i j, UniformWaveClass s P δ
    (fun l n x ↦ (old l).velocity n i j x - (primary l).velocity n i j x)
  tangent_bounds : BlockVelocityJets s P β tangent
  curl_bounds : BlockVelocityJets s P η curl
  angular_ne_zero : ∀ l n, (old l).angularFrequency n ≠ 0
section
omit [NormedAddCommGroup D] [NormedSpace ℝ D]
theorem subBlock_band {a b : HarmonicBlock D} (ha : a.BandLimited N) (hb : b.BandLimited N) :
    (subBlock a b).BandLimited N := by
  simp_all [HarmonicBlock.BandLimited, band_sub, subBlock]
theorem fieldSum_add (u v : ι → Oscillation D) :
    fieldSum labels (fun l ↦ u l + v l) = fieldSum labels u + fieldSum labels v := by
  ext
  exact sum_add_distrib
theorem fieldSum_angularContinuous (u : ι → Oscillation D) (hu : ∀ l, AngularContinuous (u l)) : AngularContinuous (fieldSum labels u) :=
  fun n x i ↦ continuous_finsetSum _ fun l _ ↦ hu l n x i
end
def _root_.NavierStokes.SignedMeanGain.covarianceIncrement (u w : Oscillation D) :=
  bilinearCovariance (u + w) (u + w) - bilinearCovariance u u
private theorem covariance_increment_exact (u v : Oscillation D)
    (hu : AngularContinuous u) (hv : AngularContinuous v) :
    covarianceIncrement u v =
      symmetricCovariance u v + bilinearCovariance v v := by
  unfold SignedMeanGain.covarianceIncrement symmetricCovariance
  rw [covariance_add_left hu hv, covariance_add_right hu, covariance_add_right hv]
  abel
  all_goals
    intro _ _ _
    apply_rules [Continuous.add]
section
variable {s : StripData D} {P : ι → ℕ → D → ℝ} {α β}
    (W : CovarianceContext s P) {a b : ι → HarmonicBlock D} {N : ℕ} (hab : α ≤ β)
    (hNa : BlockBandLimited N a) (hNb : BlockBandLimited N b)
    (hcarrier : ∀ l, SameCarrier (a l) (b l))
    (ha : BlockVelocityJets s P α a) (hb : BlockVelocityJets s P β b)
    (hkp : ∀ l n, (a l).angularFrequency n ≠ 0)
    (hsu : W.Supports fun l ↦ (a l).oscillation) (hsv : W.Supports fun l ↦ (b l).oscillation)
include hNa hcarrier ha hb hkp hsu hsv

open WeightedJets HarmonicResidual in
theorem CovarianceContext.covariance i j :
    MeanClass s (α + β) (bilinearCovariance
      (fieldSum W.labels fun l ↦ (a l).oscillation)
      (fieldSum W.labels fun l ↦ (b l).oscillation) i j) := by
  have : UniformClass s (fun _ _ ↦ s.zeta) (α + β)
      fun l ↦ bilinearCovariance (a l).oscillation (b l).oscillation i j := by
    apply ((clm (sum (Icc (-N : ℤ) N) (fun _ _ _ ↦ mul_self_nonneg _) fun m _ ↦
      (uniform_realCoefficients _ (ha i) m).mul $ uniform_realCoefficients _ (hb j) $ 0 - m) reCLM).mono_weight fun p x ⟨hx, _⟩ ↦ by
          have := s.zeta_nonneg x hx
          rw [← sq, mul_pow, sq_sqrt this]
          exact mul_le_of_le_one_right this $ pow_le_one₀ (W.envelope_nonneg _ _ x hx) $ W.envelope_le_one _ _ x hx).congr_on
      fun _ ↦ s.isOpen_domain
    intro ⟨n, l⟩ x _
    apply ((realAngularMean_field _ ((a l).frequency n) ((a l).phase n) (hkp l n) x).trans (congrArg re (convolution_apply_on _ _ (fun m hm ↦ by
      have := band_realCoefficients ((hNa l).1 n i) m hm
      simp
      omega) 0 x))).symm.trans $ congrArg realAngularMean $ funext _
    cases hcarrier l
    simp [field_mul, field_realCoefficients, HarmonicBlock.oscillation, *]
  exact MemClass.congr (window_sum this
      (fun _ ↦ by exact s.isOpen_domain.inter isOpen_univ) (fun _ x hx ↦ s.zeta_nonneg x hx.1) W.labels W.label W.injective W.level W.width W.window
      (fun n ↦ (W.window_continuous n).mono inter_subset_left) fun n l _ x hx hn ↦ by
        contrapose hn
        simp [bilinearCovariance, angularAverage, fun θ ↦ not_not.1 $ hn ∘ And.left ∘ hsu l n x hx.1 θ i])
    fun n x hx ↦ ((congrArg realAngularMean $ funext fun θ ↦ sum_product_diagonal _ _ _ fun l hl k hk hlk ↦ by
      by_contra hne
      cases hsu l n x hx θ i $ left_ne_zero_of_mul hne
      cases hsv k n x hx θ j (right_ne_zero_of_mul hne)
      rename_i hwl hsl hwk hsk
      exact (W.slots.disjoint _ _ $ closedWindow_adjacency
        (W.level n l hl) (W.level n k hk) (hlk ∘ W.injective n hl hk) hwl hwk).notMem_of_mem_left hsl hsk).trans
      (realAngularMean_sum fun l _ ↦ (block_angularContinuous _ n x i).mul $
        block_angularContinuous _ n x j)).symm

include hab hNb in
theorem CovarianceContext.increment i j :
    MeanClass s (α + β) (covarianceIncrement
      (fieldSum W.labels fun l ↦ (a l).oscillation)
      (fieldSum W.labels fun l ↦ (b l).oscillation) i j) :=
  covariance_increment_exact _ _ (fieldSum_angularContinuous W.labels _ (block_angularContinuous $ a ·))
      (fieldSum_angularContinuous W.labels _ (block_angularContinuous $ b ·)) ▸ (symmetric_covariance_class
    (W.covariance hNa hcarrier ha hb hkp hsu hsv) i j).add
    ((W.covariance hNb (fun _ ↦ ⟨rfl, rfl, rfl⟩) hb hb
      (fun l ↦ (hcarrier l).angular ▸ hkp l) hsv hsv i j).mono_exponent $ by linarith)
end
end LabelSumBounds
-- === NavierStokes.GaugeAliasDecay ===
open ChartScales GaugeMomentBalances SmoothFamilyTorusInverse
namespace GaugeAliasDecay
open scoped Interval
open TorusInverse JetBounds UniformFourierAlias Finset MeanChartCompatibility RadialAlias RadialPullback Real TemporalMeanUpdate TransportPrimitive
open PressureStream hiding rho

variable {cL cR e : ℝ}
open VariableGaugeMean LocalSignedRequest
open ParametricTorusInverse MeanMomentBounds IntegratedMeanBalances SmoothFourierData StripData Complex Nat in
theorem meanClass_compactAlias_superflat {f : ℕ → MeanPoint → ℝ} {coord a b h Mbase α : ℝ} {U : SlowRegion coord} {ha : 0 < a} (hab : a < b) {hcL : 0 < cL} {hcR : 0 < cR} (hh : 0 < h) (hM : Mbase ≠ 0) {index : ℕ → ℕ} {D : ℕ} (hgap : ∀ n, nativeIndex h n ≤ index n + D) {L : Nseq} (hL : ∀ n, 1 ≤ L n) (hS : ∀ n, S n ≤ L n) (hf : MovingField U a b f) (hm : ∀ n s, s ∈ U.carrier → pressureMass (f n) s = 0) :
    let st := movingStripData U b ha hcL hcR ⟨epsilon_pos h, epsilon_le_one hh.le, hL⟩
    MeanClass st α f → ∀ β, MeanClass st β
      (fun n ↦ compactAlias (radialExponent h) a b
        (radialFrequency n (index n) (radialExponent h) Mbase)
        (qLength coord) (vector .radial) $ f n) := by
  intro st hclass β
  rcases radialExponent_pos hh.le with hd
  have := Lambda_pos
  let d := radialExponent h
  let M n := radialFrequency n (index n) d Mbase
  choose B hB q hfreq using (show BandBound st kappa M⁻¹ by
    apply bandBound_of_tail st (N := 4)
    swap
    intro n hn
    rcases rpow_pos_of_pos (Q_pos n) $ d / 2 with hQ
    rcases epsilon_pos h n with he
    rcases S_pos $ one_le_of_lt hn with hSpos
    show _ ≤ |Mbase|⁻¹ * Lambda ^ D * Lambda * (epsilon h n ^ kappa * L n ^ ⌈rho⌉₊)
    simp [M, radialFrequency, abs_of_pos hQ, abs_of_pos Lambda_pos, mul_assoc, -mul_inv_rev]
    grw [mul_inv, pow_index_inv_le _ hQ $ hgap n, ← le_trans (rpow_le_rpow hSpos.le (hS n) rho_pos.le) $ le_of_le_of_eq (rpow_le_rpow_of_exponent_le (hL n) $ le_ceil _) $ rpow_natCast _ _]
    gcongr
    simpa [radialCoefficient, rpow_neg he.le, rpow_neg hSpos.le, div_eq_mul_inv, mul_comm] using
              one_div_le_one_div_of_le (by positivity) (radialCoefficient_bounds h hh.le hn).1
    linarith [Lambda_two_lt]
    positivity)
  choose p hp using exists_nat_ge $ 100000 * (β - α)
  apply meanClass_compactAlias_of_total hab hd M _ hf hclass
    (P := fun _ F ↦ TorusPeriodicLift F ∧ ∀ s, pressureMass F s = 0)
    (fun n χ hchi0 ↦ ⟨localize_periodic hchi0 $ hf.periodic n, fun _ ↦ localize_mass_zero hchi0 $ hm n⟩)
    _ (fun n ↦ pow_nonneg (norm_nonneg (M⁻¹ n)) p) $ pow_nonneg hB p
  · intro n
    rcases epsilon_pos st n with he
    have := hL n
    grw [show ‖M⁻¹ n‖ ≤ _ by simpa using hfreq n, mul_pow, mul_pow, ← rpow_mul_natCast he.le, ← pow_mul]
    gcongr
    exact rpow_le_rpow_of_exponent_ge he (epsilon_le_one st n) $ by
      unfold kappa
      linarith
    rfl
  · intro c e hc hce m
    let lo := c ^ d
    let hi := e ^ d
    rcases rpow_le_rpow hc.le hce.le hd.le with hlohi
    -- One inverse and one radial derivative give one factor of the inverse frequency.
    choose K hK hdecay using show ∃ K ≥ 0, ∀ F : Source Plane, Admissible lo hi F →
        ∀ M ≠ 0, ∀ j ≤ m, ∀ z, ∀ C ≥ 0, FiniteJetBound (m + 6 * p) F (parameterProjection ⁻¹' Icc lo hi ×ˢ {z.slowPair}) C →
          ‖jDeriv j (totalIntegral M (0, vector .radial) F) z‖ ≤ K * C * ‖M⁻¹‖ ^ p from
      p.recAux ⟨hi - lo, by linarith, fun F hF M _ j hj z C _ hsrc ↦
          le_of_le_of_eq (transportIntegrals_jet_bound_fiber hlohi _ hF.1 hF.2.2.2
            (fun R hR Y ↦ hsrc _ (by simpa) j hj) rfl).2 $ by ring⟩ fun p ⟨K, hK, hb⟩ ↦ by
        choose B hB hInv using inverse_finiteJets (P := Plane) .radial $ m + 6 * p + 1
        use K * B, mul_nonneg hK hB
        rintro F ⟨hF1, hF2, hF3, hF4⟩ M hM j hj z C hC hsrc
        rcases inverse_smooth .radial hF1 hF2 with hJ
        rcases inverse_supported .radial hF4 with hs
        -- `F = ∂ (inverse F)`: integrating by parts trades the radial derivative for `-M⁻¹`.
        grw [← inverse_solves .radial hF1 hF2 hF3,
          funext $ totalIntegral_directional (contDiff_infty.1 hJ 1) hs hM,
          norm_const_smul_jet, hb (slowDeriv _) ⟨fixedPartial_smooth hJ, fixedPartial_periodic (f := inverse _ F) (fun q Y k ↦ directionalInverse_periodic ..) _,
            fun t ↦ coefficient_zero_eq_integral _ ▸ (coefficient_fderiv_apply hJ 0 t _).symm.trans (by
              simp [show (coefficient (inverse _ F) · 0) = 0 from funext fun p ↦ (coefficient_zero_eq_integral _).trans $ directionalInverse_average _ $
            rapid_coefficient (slice_smooth hF1 p) $ hF2 p]),
            radialSupport_fderiv_apply hs _⟩ M hM j hj z _ _
          fun x hx i hk ↦ le_trans (norm_jet_partial hJ) $ by
            simpa using hInv F _ C hF1 hF2 hC hsrc x hx _ $ by omega]
        simp
        ring_nf
        rfl
        positivity
        exact (totalIntegral_contDiff (fixedPartial_smooth hJ) $ radialSupport_fderiv_apply hs _).contDiffAt
    use 2 * K
    constructor
    positivity
    rintro n f00 hf0 hs0 hsource _ C hC hsrc j hj z rfl
    choose hf hs hp hmass using normalizeSource_regular hc hce hd hf0 hs0 hsource.1
    grw [← norm_iteratedFDeriv_complexify $ totalIntegral_contDiff hf hs, show totalIntegral _ _ _ = totalIntegral (M n) (0, vector .radial) (centered $ normalizeSource d c f00) by
      funext w
      simp [totalIntegral_radial]
      rw [← sub_zero (∫ _, _), ← hsource.2 w.slowPair, ← hmass, pressureMass, ← integral_sub ((radialSlice_continuous hf.continuous).integrable_of_hasCompactSupport $
        .of_support_subset_isCompact isCompact_Icc fun _ hr ↦ hs hr) $ torusAverage_slice_integrable hf hs _]
      simp [radialSlice, d, centered] ]
    unfold complexify totalIntegral
    simp only [← integral_complex_ofReal]
    apply le_of_le_of_eq (hdecay _ ((centered_fourier hf hp).imp_right $ .imp_right (⟨·, fun _ hz ↦ centered_supported hs $ ofReal_ne_zero.mp hz⟩)) _ _
      j hj z _ _
      fun w hw i hi ↦ norm_iteratedFDeriv_complexify (centered_smooth hf) i w ▸
        fun_iteratedFDeriv_sub_apply (contDiffAt_infty.1 hf.contDiffAt i)
          (contDiffAt_infty.1 (liftedTorusAverage_contDiff hf).contDiffAt i) ▸
        norm_sub_le_of_le (hsrc w hw i hi) $ liftedTorusAverage_jet_bound hf i w C
          fun Y ↦ hsrc (torusFiber w Y) hw i hi)
    ring!
    have := Q_pos n
    simp only [M, radialFrequency]
    positivity
    positivity

section
variable {coord} {U : SlowRegion coord} (h)
theorem temporalAtIndex_zeroMean_on n i
    {f} (hf : SmOn f $ slowDomain U.carrier)
    (hp : PeriodicOn U.carrier f) R {s} (hs : s ∈ U.carrier) :
    torusAverage (temporalAtIndex h n i f) (R, s) = 0 := by
  erw [torusAverage_slow_mul fun _ ↦ _]
  apply mul_eq_zero_of_right
  exact (integral_re $ TorusAverages.squareIntegrable (temporal_inverse_slice hf hp hs).1.continuous).trans $ congrArg _ (temporal_inverse_slice hf hp hs).2.2.1

end
end GaugeAliasDecay
-- === NavierStokes.SignedMeanGain ===
open LocalSignedRequest MeanIncrementBounds VariableGaugeMean
namespace SignedMeanGain
open StateMomentBalances CorrectionState MeanMomentBounds PartitionedCovariance PressureStream SignedStressPrimitive LabelSumBounds Operators TorusAverages
variable {D S : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup S] [NormedSpace ℝ S] {s : StripData D}
abbrev Tensor D := Fin 3 → Fin 3 → ScalarField D
section
variable (o : Operators D) (X : Tensor D)
def thetaCovarianceChange :=
  o.radialDiv 2 (X 0 1) + o.dz (X 2 1)
def axialCovarianceChange :=
  o.radialDiv 1 (X 0 2) + o.dz (X 2 2)
def radialCovarianceChange : ScalarField D :=
  -(o.radialDiv 1 (X 0 0) + o.dz (X 2 0)) + o.invRadius * X 1 1
end
def TensorClass s α (X : Tensor D) :=
  ∀ i j, MeanClass s α $ X i j
section
variable {o κ α} (ho : OperatorBounds s o κ) {X} (hX : TensorClass s α X)
include ho hX
theorem thetaCovarianceChange_mem :
    MeanClass s (α - κ) $ thetaCovarianceChange o X :=
  (ho.radialDiv (hX 0 1) 2).add $ (ho.dz $ hX 2 1).mono_exponent $ by linarith [ho.kappa_nonneg]
theorem axialCovarianceChange_mem :
    MeanClass s (α - κ) $ axialCovarianceChange o X :=
  (ho.radialDiv (hX 0 2) 1).add $ (ho.dz $ hX 2 2).mono_exponent $ by linarith [ho.kappa_nonneg]
theorem radialCovarianceChange_mem :
    MeanClass s (α - κ) $ radialCovarianceChange o X :=
  (axialCovarianceChange_mem ho fun i _ ↦ hX i 0).neg.add $
    (ho.inv_mul $ hX 1 1).mono_exponent $ sub_le_self α ho.kappa_nonneg
end
def zeroTriple : Triple D := ⟨0, 0, 0⟩
section
variable (g c) (u : State (PressureStream.Lift S)) (w q gaussian)
def waveStage :=
  reconstructState g c $ u.addIncrement zeroTriple 0 w q ⟨0, gaussian, 0⟩
def pressureChange :=
  (waveStage g c u w q gaussian).pressure - u.pressure
theorem waveStage_mean :
    (waveStage g c u w q gaussian).mean = u.mean := by
  change updated _ _ = _
  simp [updated, zeroTriple]
theorem waveStage_covariance :
    (waveStage g c u w q gaussian).covariance = u.covariance + covarianceIncrement u.oscillation w :=
  eq_add_of_sub_eq' rfl
end
section
variable {U} (hU : IsOpen U) (g)
  {c : Context (PressureStream.Lift S)} {u : State (PressureStream.Lift S)} {w}
  (q gaussian)
  (hb : SmoothTriple U c.base) (hm : SmoothTriple U u.mean)
  (hW : ∀ i j, SmoothOn U (u.covariance i j))
  (hX : ∀ i j, SmoothOn U (covarianceIncrement u.oscillation w i j))
include hU hb hm hW hX
theorem waveStage_theta_change :
    Agree U ((waveStage g c u w q gaussian).thetaResidual c - u.thetaResidual c)
      $ thetaCovarianceChange c.operators $ covarianceIncrement u.oscillation w := by
  have := dz_add hU
  have := radialDiv_add hU
  simp_all [Agree, EqOn, SmoothOn.add, SmoothTriple.thetaRadial, SmoothTriple.thetaAxial, State.thetaResidual, thetaResidual, waveStage_mean, waveStage_covariance, thetaCovarianceChange]
  intros
  abel
variable (c u w)
theorem waveStage_axial_change
    (hp : SmoothOn U u.pressure) (hdp : SmoothOn U $ pressureChange g c u w q gaussian) :
    Agree U ((waveStage g c u w q gaussian).axialResidual c - u.axialResidual c)
      (axialCovarianceChange c.operators (covarianceIncrement u.oscillation w) +
        c.operators.dz (pressureChange g c u w q gaussian)) := by
  intro n x hx
  have := dz_add hU
  have := radialDiv_add hU
  simp_all (maxDischargeDepth := 3) [Agree, EqOn, SmoothOn.add, SmoothTriple.axialAxial, SmoothTriple.axialRadial, State.axialResidual, axialResidual, waveStage_mean, waveStage_covariance, axialCovarianceChange, eq_add_of_sub_eq' (pressureChange.eq_1 ..).symm]
  linarith
end
theorem meanBar_radialDiv_on [FiniteDimensional ℝ S] {U} (hU : IsOpen U)
    {o : Operators $ PressureStream.Lift S} (hradius : o.radius = fun x ↦ x.radialCoord)
    (hprofile : ∀ R z Y, o.radialProfile ((R, z), Y) = o.radialProfile ((R, z), 0))
    {f : ScalarField $ PressureStream.Lift S} (hf : SmoothOn (slowDomain U) f)
    (hp : ∀ n, PeriodicOn U $ f n) e n
    {x} (hx : x.slowPair ∈ U) :
    meanBar (o.radialDiv e f) n x = o.radialDiv e (meanBar f) n x := by
  let v := o.eR + (o.radialFrequency n * o.radialProfile x) • o.vR
  let F (_ : ℕ) y := rDeriv (f n) y v
  choose χ _ hchi0 hglob he using exists_fiber_localization hU hx $ hf n
  trans meanBar (F + (e * x.radialCoord⁻¹) • f) n x
  exact torusAverage_congr_slice fun Y ↦ by
      simp [F, v, radialDiv, dr, graphDerivative, invRadius, hradius, hprofile, mul_assoc]
  rw [meanBar_add_on (fun _ ↦ hf.directional (slowDomain_open hU) v n) (hf.smul _) n hx,
    show meanBar F n x = rDeriv (meanBar f n) x v from
    (torusAverage_congr_slice fun Y ↦
      congrArg (· v) $ (he.eventuallyEq _ Y).fderiv_eq (𝕜 := ℝ)).symm.trans $
      (AuxiliaryAverage.average_derivative hglob (localize_periodic hchi0 $ hp n) v _).trans $
        congrArg (· v) $ (((torusAverage_contDiff hglob).diff _).hasFDerivAt.comp
      x parameterProjection.hasFDerivAt).fderiv.symm.trans $
          ((liftedTorusAverage_fiberLocal.germ he).eventuallyEq _ _).fderiv_eq]
  simp [v, radialDiv, dr, graphDerivative, invRadius, hradius, mul_assoc, liftedTorusAverage, torusAverage, squareAverage, integral_const_mul]
structure Geometry where
  coord : ℝ
  region : SlowRegion coord
  patch : Patch
  leftWeight : ℝ
  rightWeight : ℝ
  left_pos : 0 < leftWeight
  right_pos : 0 < rightWeight
  epsilon : Nseq
  slow : Nseq
  scaleBounds : JetScaleBounds epsilon slow
  gauge : GaugeData Plane
  inner_eq : gauge.radial.inner = patch.a
  outer_eq : gauge.radial.outer = patch.b
  exponent_pos : 0 < gauge.radial.exponent
  length_eq : ∀ n, gauge.length n = qLength coord
  fast : Nseq
  axial : Plane
  time : Plane
  temporal : Plane
variable (G : Geometry)
namespace Geometry
protected abbrev radial := G.gauge.radial
protected abbrev inner := G.gauge.inner
protected abbrev outer := G.gauge.outer
protected abbrev inner_lt_outer := G.gauge.inner_lt_outer
protected abbrev pa := G.patch.a
protected abbrev pb := G.patch.b
protected abbrev a_pos := G.patch.a_pos
protected abbrev carrier := G.region.carrier
def strip :=
  movingStripData G.region G.patch.b G.patch.a_pos G.left_pos G.right_pos G.scaleBounds
protected abbrev sdom := G.strip.domain
def slowStrip :=
  localSlowStripData G.region.isOpen G.scaleBounds
def domain := slowDomain G.region.carrier
def operators :=
  nativeOperators G.gauge.radial G.epsilon G.fast G.axial G.time G.temporal
theorem inner_pos : 0 < G.gauge.radial.inner := G.inner_eq ▸ G.a_pos
theorem domain_open : IsOpen G.domain := slowDomain_open G.region.isOpen
theorem strip_subset : G.strip.domain ⊆ G.domain := fun _ ↦ And.left
theorem strip_radius_pos {x : MeanPoint} (hx : x ∈ G.strip.domain) : 0 < x.radialCoord := (moving_radial_bounds G.a_pos hx.1 hx.2.1).1.trans_lt' $ by positivity [G.region.qlo_pos, G.a_pos]
theorem local_operators : LocalRankDefect.LocalOperators G.region.carrier G.operators :=
  ⟨rfl, contDiffOn_const.mul $ contDiffOn_fst.fst.rpow_const_of_ne fun _ hx ↦ hx.1.ne'⟩
theorem average_mem
    (hf : SmoothOn G.domain f) (hclass : MeanClass G.strip α f) :
    MeanClass G.strip α (meanBar f) :=
  meanClass_liftedTorusAverage hf hclass
theorem average_congr (he : Agree G.strip.domain f g) :
    Agree G.strip.domain (meanBar f) $ meanBar g :=
  fun n _ hx ↦ torusAverage_congr_slice fun _ ↦ he n hx
end Geometry
def MovingField (G : Geometry) (f : ScalarField MeanPoint) :=
  GaugeMomentBalances.MovingField G.region G.patch.a G.patch.b f
variable (e) (f : ScalarField MeanPoint)
  {ι : Type} {P : ι → ℕ → D → ℝ} {α δ β η}
def physicalSigma : ScalarField MeanPoint :=
  fun n x ↦ physicalBarSigma G.patch e
    (SimilarityCoordinates.coordinateQ G.coord) (f n) (x.radialCoord, x.slowPair)
def removedBump : ScalarField MeanPoint :=
  fun n x ↦ physicalBump G.patch e
    (SimilarityCoordinates.coordinateQ G.coord) (torusAverage $ f n) (x.radialCoord, x.slowPair)
theorem meanBar_symmetricCovariance p t
    (hp : AngularContinuous p) (ht : AngularContinuous t)
    i j n (x : MeanPoint) :
    meanBar (symmetricCovariance p t i j) n x =
      doubleAverage (fun Y θ ↦
        p n (waveFiber x Y θ) i * t n (waveFiber x Y θ) j +
        t n (waveFiber x Y θ) i * p n (waveFiber x Y θ) j) :=
  congrArg squareAverage $ funext fun _ ↦ .symm $ SmoothLoop.angularMean_add _ _
    ((hp n _ i).fun_mul $ ht n _ j) $ (ht n _ i).fun_mul $ hp n _ j
structure Assembly (f : SignedFamily s P α δ β η) extends CovarianceContext s P where
  primary_support : toCovarianceContext.Supports fun l ↦ (f.primary l).oscillation
  old_support : toCovarianceContext.Supports fun l ↦ (f.old l).oscillation
  tangent_support : toCovarianceContext.Supports fun l ↦ (f.tangent l).oscillation
  curl_support : toCovarianceContext.Supports fun l ↦ (f.curl l).oscillation
variable (f : SignedFamily s P α δ β η) (a : Assembly f)
abbrev blockSum labels (b : ι → HarmonicBlock D) :=
  fieldSum labels fun l ↦ (b l).oscillation
def primaryField := fieldSum a.labels fun l ↦ (f.primary l).oscillation
def tangentField := fieldSum a.labels fun l ↦ (f.tangent l).oscillation
def crossTensor :=
  symmetricCovariance (primaryField f a) $ tangentField f a
def incrementTensor :=
  covarianceIncrement (blockSum a.labels f.old) $ tangentField f a + blockSum a.labels f.curl
def remainderTensor :=
  incrementTensor f a - crossTensor f a
theorem incrementTensor_split :
    incrementTensor f a = crossTensor f a + remainderTensor f a :=
  (add_sub_cancel _ _).symm
theorem signed_tensor_bounds {σ κ} (hsig : 1 / 5 ≤ σ)
    (hksmall : κ ≤ 1 / 100000)
    (f : SignedFamily s P (1 / 2) (17 / 25) (1 / 2 + σ - κ) $ 1 + σ - 2 * κ)
    a :
    TensorClass s (1 + σ - κ) (incrementTensor f a) ∧
      TensorClass s (1 + σ + 17 / 100 + κ) (remainderTensor f a) := by
  refine let ⟨pr, ol, ta, cu, _, hpb, hob, htb, hcb, hpc, htc, hcc, hOb, hDb, hTb, hCb, hk⟩ := f
  have hadd {u v : Oscillation D} : AngularContinuous u → AngularContinuous v → AngularContinuous (u + v) := fun hu hv n x i ↦ (hu ..).add $ hv ..
  have key i j : MeanClass s _ _ := (symmetric_covariance_class (a.covariance hob hcc hOb hCb hk a.old_support
      a.curl_support) i j).add $ (a.increment ?_ htb hcb
      (fun l ↦ by
        cases htc l
        cases hcc l
        constructor
        all_goals simp_all) hTb hCb
      ?_ a.tangent_support a.curl_support i j).mono_exponent ?_
  ⟨fun i j ↦ class_congr (((a.increment ?_ hob htb htc hOb hTb hk a.old_support a.tangent_support i j).mono_exponent ?_).add $ (key i j).mono_exponent ?_) ?_,
   fun i j ↦ class_congr (((a.increment ?_ (fun l ↦ subBlock_band (hob l) $ hpb l) htb ({htc · with}) hDb hTb hk (funext (subBlock_oscillation $ hpc ·) ▸ a.old_support.sub a.primary_support) a.tangent_support i j).mono_exponent ?_).add $ (key i j).mono_exponent ?_) ?_⟩
  all_goals first
    | linarith
    | intro _ _ _
      simp_all [blockSum, remainderTensor, incrementTensor, crossTensor, primaryField, tangentField, covariance_increment_exact, symmetricCovariance, covariance_add_left, covariance_add_right, fieldSum_angularContinuous _ _ fun _ ↦ block_angularContinuous _, ← eq_sub_iff_add_eq.mp (subBlock_oscillation $ hpc _), fieldSum_add, (htc _).3] <;> abel
end SignedMeanGain
-- === NavierStokes.GaugeDebtIncrement ===
namespace GaugeDebtIncrement
open CorrectionState MovingMomentBounds SignedMeanGain LocalRankDefect StateMomentBalances DefectIncrementBounds GaugeShell Bool
variable {cL cR coord a b : ℝ} {m : Triple MeanPoint} {U : SlowRegion coord} (ha : 0 < a)
abbrev Scalar := ScalarField MeanPoint
abbrev Regular {coord} (U : SlowRegion coord) a b (f : Scalar) :=
  GaugeOn false a b (qLength coord) U.carrier f
abbrev RegularTriple {coord} (U : SlowRegion coord) a b :=
  Triple.All (Regular U a b)
namespace RegularTriple
variable {h base : Triple MeanPoint} (hm : RegularTriple U a b m)
include hm
theorem smooth : SmoothTriple (slowDomain U.carrier) m :=
  hm.map (·.smooth)
theorem updated (hh : RegularTriple U a b h) :
    RegularTriple U a b $ MeanIncrementBounds.updated m h :=
  Triple.All.updated hm hh GaugeShell.add
theorem gr (ha : 0 < a) (hb : SmoothTriple (positiveDomain U.carrier) base) {o}
    (ho : LocalOperators U.carrier o) W
    (hW : ∀ i j, Regular U a b $ W i j) : Regular U a b $ MeanIncrementBounds.gr o base m W :=
  GaugeShell.gr (shellChart U ha b) ho
    false_ne_true.elim hm hb hW
end RegularTriple
theorem smoothTriple_mono {V W} (hm : SmoothTriple W m) (hVW : V ⊆ W) : SmoothTriple V m :=
  hm.map (· · |>.mono hVW)
theorem debt_mem_of_differences {U : SlowRegion coord} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) {ε L}
    {scaleBounds : JetScaleBounds ε L}
    {c} {u v}
    (hop : LocalOperators U.carrier c.operators)
    (hb : SmoothTriple (positiveDomain U.carrier) c.base)
    (hu : RegularTriple U a b u.mean) (hv : RegularTriple U a b v.mean)
    (hU : ∀ i j, Regular U a b (u.covariance i j))
    (hV : ∀ i j, Regular U a b (v.covariance i j)) {H β} (hbq : H ≤ β) :
    let s := movingStripData U b ha hcL hcR scaleBounds
    let t := localSlowStripData U.isOpen scaleBounds
    (∀ i, UnweightedClass t β (fun n x ↦ debt c u n x i)) →
      MeanClass s H (v.gr c - u.gr c) →
      MeanClass s H (thetaAxialFlux c v - thetaAxialFlux c u) →
      MeanClass s H (axialAxialFlux c v - axialAxialFlux c u) →
      ∀ i, UnweightedClass t H (fun n x ↦ debt c v n x i) := by
  intro s t hold hG hT hZ i
  have moment {f g} k (hf : Regular U a b f) (hg : Regular U a b g) (hh : MeanClass s H _) :
      UnweightedClass t H (radialMoment k f - radialMoment k g) :=
    have hsub := hf.sub hg
    class_congr (radialMoment_mem hab hsub.smooth hsub.supported hh k)
      fun n x hx ↦ sub_eq_of_eq_add $ by
        simpa using barMoment_add_on hsub hg k n hx
  have hGr k := moment k ?_ ?_ hG
  refine MemClass.congr ((hold i).mono_exponent hbq |>.add ?_) fun n _ _ ↦ add_sub_cancel ..
  fin_cases i
  exact hGr 0
  refine moment 2 ?_ ?_ hT
  rotate_left 2
  apply class_congr ((moment 1 ?_ ?_ hZ).sub $ (hGr 2).const_smul 2⁻¹)
  intro n x _
  simp [debt, axialDefect]
  ring!
  all_goals apply_rules [RegularTriple.gr, diag_component _ _ _ 2, theta_axial, add, shellChart]

variable (g : GaugeData Plane) (h) (index : ℕ → ℕ) (axial : Plane × Plane) (c : Context MeanPoint) (u : State MeanPoint)
theorem temporalStage_mean :
    (temporalStageState g h index axial c u).mean =
      updated u.mean (temporalIncrementState g h index axial c u) := rfl
theorem temporalStage_covariance :
    (temporalStageState g h index axial c u).covariance = u.covariance := by
  unfold temporalStageState State.addIncrement
  simp
  rfl
variable {u : State MeanPoint} (w : Oscillation MeanPoint) (q : OscillatoryScalar MeanPoint) (gaussian : Oscillation MeanPoint) (hb : SmoothTriple (positiveDomain U.carrier) c.base) (hm : RegularTriple U a b u.mean) (hW : ∀ i j, Regular U a b $ u.covariance i j) (hX : ∀ i j, Regular U a b $ covarianceIncrement u.oscillation w i j)
include hm in
theorem waveStage_mean_regular : RegularTriple U a b (waveStage g c u w q gaussian).mean := by
  rwa [waveStage_mean]
include hW hX in
theorem waveStage_covariance_regular i j :
    Regular U a b $ (waveStage g c u w q gaussian).covariance i j := by
  rw [waveStage_covariance]
  apply_rules [add]
include ha hb hm hW hX
theorem waveStage_gr_agree :
    Agree (slowDomain U.carrier)
      ((waveStage g c u w q gaussian).gr c - u.gr c)
      $ radialCovarianceChange c.operators $ covarianceIncrement u.oscillation w := by
  intro n x hx
  let C := shellChart U ha b
  rcases slowDomain_open U.isOpen with hO
  have := c.operators.radialDiv_add hO 1
    ((diag_component C hm hb 0).add $ hW 0 0).smooth (hX 0 0).smooth n hx
  have := c.operators.dz_add hO
    ((cross_component C hm hb 0 2).add $ hW 2 0).smooth (hX 2 0).smooth n hx
  unfold State.gr MeanIncrementBounds.gr radialCovarianceChange radialRadial axialRadial at *
  simp_all [waveStage_mean, waveStage_covariance, add_assoc]
  linarith

end GaugeDebtIncrement
-- === NavierStokes.MeanStateRegularity ===
namespace MeanStateRegularity
open CorrectionState GaugeDebtIncrement LocalRankDefect SignedMeanGain DefectIncrementBounds GaugeShell StateMomentBalances
variable {coord a b : ℝ} {U : SlowRegion coord} {c : Context MeanPoint} {u : State MeanPoint}
def Periodic U (f : Scalar) :=
  ∀ n, PeriodicOn U (f n)

abbrev OperatorData U (o : Operators MeanPoint) :=
  LocalOperators U o ∧ PositivePeriodicOn U (fun _ ↦ o.radialProfile)
protected abbrev OperatorData.regular {U o} (h : OperatorData U o) := h.1
namespace MovingField
variable {f g : Scalar} (hf : MovingField U a b f)
theorem regular (hf : MovingField U a b f) :
    Regular U a b f := ⟨hf.smooth, hf.supported⟩
theorem of_regular (hf : Regular U a b f) (hp : Periodic U.carrier f) :
    MovingField U a b f := ⟨hf.smooth, hf.supported, hp⟩
theorem zero : MovingField U a b (0 : Scalar) := ⟨fun _ ↦ contDiffOn_const, by simp, fun _ _ _ _ _ _ ↦ rfl⟩
theorem add (hf : MovingField U a b f) (hg : MovingField U a b g) :
    MovingField U a b (f + g) := hf.add hg
include hf

theorem directional v : MovingField U a b fun n x ↦ rDeriv (f n) x v :=
  GaugeShell.directional hf U.isOpen (fun _ ↦ (lcd U).continuousOn.mul_const a)
    (fun _ ↦ (lcd U).continuousOn.mul_const b) $ fun _ ↦ v

theorem coefficient_mul (ha : 0 < a)
    (hg : SmoothOn (positiveDomain U.carrier) g) (hp : PositivePeriodicOn U.carrier g) :
    MovingField U a b (g * f) :=
  hf.coefficient_mul (shellChart U ha b) hg fun _ ↦ hp

theorem movingSupport n :
    MovingSupport a b coord U.carrier $ f n :=
  (movingSupport_iff U).mpr $ hf.supported n
end MovingField
abbrev BaseData := BaseOn (P := Plane) true

protected abbrev BaseData.smooth {U b} (h : BaseData U b) := h.1

abbrev MovingTriple {coord} (U : SlowRegion coord) a b :=
  Triple.All (MovingField U a b)

theorem MovingTriple.regular {U : SlowRegion coord} {m : Triple MeanPoint}
    (hm : MovingTriple U a b m) : RegularTriple U a b m :=
  hm.map MovingField.regular

structure PrimitiveData {coord : ℝ} (U : SlowRegion coord) (a b : ℝ)
    (c : Context MeanPoint) (u : State MeanPoint) : Prop where
  operators : OperatorData U.carrier c.operators
  base : BaseData U.carrier c.base
  mean : MovingTriple U a b u.mean
  covariance : ∀ i j, MovingField U a b $ u.covariance i j
  virtualTheta : MovingField U a b c.virtualTheta
  virtualAxial : MovingField U a b c.virtualAxial
namespace PrimitiveData
theorem waveStage (H : PrimitiveData U a b c u) g
    w q gaussian
    (hX : ∀ i j, MovingField U a b
      $ covarianceIncrement u.oscillation w i j) :
    PrimitiveData U a b c (waveStage g c u w q gaussian) :=
  { H with
    mean := by simpa [waveStage_mean] using H.mean
    covariance := fun i j ↦ by simpa [waveStage_covariance] using (H.covariance i j).add $ hX i j }
section
variable (H : PrimitiveData U a b c u) (ha : 0 < a)
include H ha

theorem angular_flux :
    FluxFields (MovingField U a b) u.meanAng
      (thetaRadial c.base u.mean + u.covariance 0 1) (thetaAxialFlux c u) c.virtualTheta :=
  let C := shellChart U ha b
  ⟨H.mean.angular,
    add (cross_component C H.mean H.base 0 1) $ covariance H 0 1,
    add (theta_axial C H.mean H.base) $ covariance H 2 1,
    virtualTheta H⟩

theorem axial_flux :
    FluxFields (MovingField U a b) u.meanAx
      (axialRadial c.base u.mean + u.covariance 0 2) (axialAxialFlux c u) c.virtualAxial :=
  let C := shellChart U ha b
  ⟨H.mean.axial,
    add (cross_component C H.mean H.base 0 2) $ covariance H 0 2,
    add (diag_component C H.mean H.base 2) $ covariance H 2 2,
    virtualAxial H⟩

theorem source : MovingField U a b (u.gr c) :=
  gr (shellChart U ha b) H.operators.1 (fun _ ↦ H.operators.2)
    H.mean H.base H.covariance

private theorem flux {d k : ℝ} {v R Z T}
    (h : FluxFields (MovingField U a b) v R Z T) :
    MovingField U a b (c.operators.flux d k v R Z T) := by
  cases h
  casesm* _ ∧ _
  apply_rules [time, dz, radialDiv, viscosity, sub, add, shellChart, H.operators.1, fun _ ↦ H.operators.2]

theorem theta : MovingField U a b (u.thetaResidual c) :=
  H.flux ha (H.angular_flux ha)

theorem axial (hP : MovingField U a b u.pressure) : MovingField U a b (u.axialResidual c) :=
  H.flux ha $ (H.axial_flux ha).imp_right $ .imp_right $ .imp_left (·.add hP)
end
variable {g} (H : PrimitiveData U g.inner g.outer c u) (ha : 0 < g.inner) (hd : 0 < g.exponent) (hg : ∀ n, g.length n = qLength coord) (hfixed : (reconstructState g c u).pressure = u.pressure)
include H ha hd hg hfixed
theorem pressure :
    MovingField U g.inner g.outer u.pressure := by
  simpa [← hfixed, reconstructState, meanPressure, hg] using
    (compactPrimitive_control U ha g.inner_lt_outer hd
      (pressureSource_shell U ha g.inner_lt_outer $ H.source ha).1 _ _).1
theorem axial_reconstructed :
    MovingField U g.inner g.outer $ u.axialResidual c :=
  H.axial ha $ H.pressure ha hd hg hfixed
end PrimitiveData
end MeanStateRegularity
-- === NavierStokes.GaugeExcludedBounds ===
namespace GaugeExcludedBounds
open GaugeAliasDecay CorrectionState TorusInverse PressureStream
abbrev actualGauge (h a b Mbase : ℝ) (hab : a < b) index :=
  similarityGauge h (radialExponent h) Mbase hab index

variable {a b h Mbase cL cR : ℝ} (U : SlowRegion $ 2 * h) (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) (hh : 0 < h) (hM : Mbase ≠ 0) (index : ℕ → ℕ) (D : ℕ) (hgapLower : ∀ n, nativeIndex h n ≤ index n + D) (hgapUpper : ∀ n, index n ≤ nativeIndex h n + D) (L : Nseq) (hL : ∀ n, 1 ≤ L n) (hS : ∀ n, S n ≤ L n) (c : Context MeanPoint) (u : State MeanPoint)
include hM hgapLower hgapUpper hS in
theorem temporalAliasState_mean_bounds {α}
    (H : MeanStateRegularity.PrimitiveData U a b c u)
    (hfixed : (reconstructState (actualGauge h a b Mbase hab index) c u).pressure = u.pressure)
    (hfast : c.operators.fastCoefficient =
      fun n ↦ Tg ^ index n * Q n ^ (1 + h))
    (hv : c.operators.vT = ((0, 0), vector .temporal)) :
    let scales : JetScaleBounds _ L := ⟨epsilon_pos h, epsilon_le_one hh.le, hL⟩
    let s := movingStripData U b ha hcL hcR scales
    MeanClass s α (u.axialResidual c) → ∀ β, MeanClass s β
      (fun n z ↦ temporalAliasState (actualGauge h a b Mbase hab index) h index c u n (z, 0)) := by
  intro _ _ hraw β
  rcases radialExponent_pos hh.le with hd
  have hreg := H.axial_reconstructed ha hd ?_ hfixed
  rcases temporal_shell h index hreg with hF
  unfold temporalAliasState Operators.fastTime
  refine hfast ▸ hv ▸ add_zero β ▸ ((StripData.Jets.directional ?_ _).band_smul $ band_clock_bound _ hh.le hgapUpper).neg.clm (.single ℝ (fun _ : Fin 3 ↦ ℝ) 2)
  apply class_congr $
    meanClass_divideRadius_moving $
    meanClass_compactAlias_superflat hab hh hM hgapLower hL hS
      (hF.radial_mul contDiff_id) _
      (meanClass_radialMultiply_moving contDiff_id $ meanClass_temporalAtIndex_moving U ha hcL hcR _ L _
        hh.le hS hgapLower hreg.smooth hreg.periodic hraw) β
  rintro n z ⟨hu, hx, -⟩
  dsimp [temporalAxialDifference, temporalIncrementState]
  erw [streamGamma_eq_desired_sub_alias ha hab hd
    _ _ (hF.smooth n) (hF.supported n) hu $ left_ne_zero_of_mul (ha.trans hx.1).ne',
    sub_sub_cancel]
  rfl
  intros
  simp_all [pressureMass, torusAverage_slow_mul, temporalAtIndex_zeroMean_on h _ _ (hreg.smooth _) $ hreg.periodic _]
  intro
  rfl
end GaugeExcludedBounds
end

noncomputable section
open Filter Function Set CommonCoverSolve CorrectionState HarmonicFields LabelSumBounds LinearWaveBounds LinearWaveResidual MeanIncrementBounds ParticularWaveAssembly Real TorusAverages
-- === NavierStokes.PeriodizedWaveBounds ===
open Finset HarmonicCalculus
namespace PeriodizedWaveBounds
open WaveCoefficients GraphDirections
variable {D I P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] (g : Geometry)
  (a : WaveCoefficients D) (s d)
open CurlClassBounds
theorem principal_germ {a b : D → ComplexVector} {p q : D → ℂ} {x} (ha : GermEq x a b) (hp : GermEq x p q)
    ε K R F G Φ Vr Vth Vz Vf :
    principal ε K R F G Vr Vth Vz Vf Φ a p =ᶠ[𝓝 x]
      principal ε K R F G Vr Vth Vz Vf Φ b q := by
  filter_upwards [ha, hp, along_components_germ ha Vf]
  unfold LinearWaveResidual.principal shear
  simp_all
@[simp] theorem normalCoefficient_zero N : normalCoefficient N 0 = 0 := by
  simp [normalCoefficient, normalCross]
@[simp] theorem realizedCoefficient_zero K R Φ (Vr Vth Vz : D → D) :
    realizedCoefficient K R Vr Vth Vz Φ (fun _ ↦ 0) = fun _ ↦ 0 := by
  ext1
  unfold realizedCoefficient curlRemainder cylindricalCurl coefficient along
  simp
@[simp] theorem principal_zero ε K R F G Φ (Vr Vth Vz Vf : D → D) :
    LinearWaveResidual.principal ε K R F G Vr Vth Vz Vf Φ
      (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
  unfold LinearWaveResidual.principal shear along
  simp [funext_iff, Fin.forall_fin_succ]
attribute [simp] along_zero linearResidual_zero

theorem waveCurl_germ {n x v}
    (h : GermEq x (a.amplitude n) (v n)) :
    a.curlCorrection s d n =ᶠ[𝓝 x] curlCorrection {a with amplitude := v} s d n := by
  filter_upwards [realizedCoefficient_germ h .., h]
  intros
  simp_all [realizedCoefficient]
  assumption

theorem waveOffSupport {n x} (ha : GermEq x (a.amplitude n) (fun _ ↦ 0)) :
    (a.curlCorrection s d n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      ((a.addAmplitude $ a.curlCorrection s d).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) :=
  ⟨(waveCurl_germ a s d (v := 0) ha).trans $ .of_eq $ (zero_add _).symm.trans $ realizedCoefficient_zero ..,
    (realizedCoefficient_germ ha ..).trans $ .of_eq $ realizedCoefficient_zero ..⟩

abbrev waveDivergence (a : WaveCoefficients D) s (d : GraphDirections D)
    n u :=
  cylindricalDivergence (a.radius n) (d.radialField n) d.angularField
    (d.axialField s n) (vectorMode (a.frequency n) (a.phase n) u)

theorem waveDivergence_of_zero_germ {a : WaveCoefficients D} s d {n x u}
    (h : GermEq x u 0) : waveDivergence a s d n u x = 0 := by
  simp [(divergence_germ _ _ _ _ $ vectorMode_germ h _ _).eq_of_nhds]
  unfold vectorMode mode cylindricalDivergence
  simp

theorem harmonicResidual_zero_germ (a : WaveCoefficients D) s
    d {n x} (ha : a.amplitude n =ᶠ[𝓝 x] fun _ ↦ 0)
    (hp : a.pressure n =ᶠ[𝓝 x] fun _ ↦ 0) :
    a.harmonicResidual s d n =ᶠ[𝓝 x] fun _ ↦ 0 :=
  (linearResidual_germ ((vectorMode_germ ha ..).trans $ .of_forall fun _ ↦ zero_mul _) (hp.fun_mul .rfl) ..).trans $ by simp

theorem wave_outputs_zero_germs
    {a : WaveCoefficients D} s d {n x}
    (ha : a.amplitude n =ᶠ[𝓝 x] fun _ ↦ 0)
    (hp : a.pressure n =ᶠ[𝓝 x] fun _ ↦ 0) :
    (a.curlCorrection s d n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    ((a.addAmplitude $ a.curlCorrection s d).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (a.retainedGood s d n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  choose hc hu using waveOffSupport a s d ha
  use hc, hu
  filter_upwards [hc, hu, along_components_germ hc $ fastField d n, along_components_germ hu fun _ ↦ slow d,
    along_jet_germ hu hp $ radialField d n, along_jet_germ hu hp $ axialField d s n]
  intros
  ext i
  fin_cases i
  all_goals simp_all [retainedGood, addAmplitude,
    principalVelocity, WaveCoefficients.principal, WaveCoefficients.remainder,
    LinearWaveResidual.principal, LinearWaveResidual.remainder, shear, slowTransport,
    baseDerivativeRemainder, strippedPressureGradient, viscousRemainder]
structure CopyData (D I : Type) where
  background : WaveCoefficients D
  amplitude : ℕ → I → D → ComplexVector
  pressure : ℕ → I → D → ℂ
  cutoff : ℕ → I → D → ℝ
  source : ℕ → D → ComplexVector
namespace CopyData
variable (a : CopyData D I) {x} (K : Cells D I)
  (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i) (d : GraphDirections D) (n i)
protected abbrev freq := a.background.frequency
protected abbrev phase := a.background.phase
protected abbrev radius := a.background.radius
def localTail x :=
  d.Dfast (a.cutoff · i) n x • a.amplitude n i x
def localGaussian x :=
  a.localTail d n i x + (1 - a.cutoff n i x) • a.source n x
def raw : WaveCoefficients D :=
  { a.background with amplitude := fun n ↦ a.amplitude n i
                      pressure := fun n ↦ a.pressure n i }
def localized :=
  (a.raw i).withCutoff (a.cutoff · i)
def corrected s d i := (a.raw i).corrected s d (a.cutoff · i)
def localGood s d n i := (a.raw i).constructedGood s d (a.cutoff · i) n
def common : WaveCoefficients D :=
  { a.background with
    amplitude := fun n ↦ copySum (fun i ↦ (a.localized i).amplitude n)
    pressure := fun n ↦ copySum $ fun i ↦ (a.localized i).pressure n }
def commonCorrected s d := a.common.addAmplitude $ a.common.curlCorrection s d
def globalGood s d n := copySum $ a.localGood s d n
def cutoffSum n := copySum $ a.cutoff n
def globalTail :=
  copySum $ a.localTail d n
def globalGaussian x :=
  a.globalTail d n x + (1 - a.cutoffSum n x) • a.source n x
theorem common_zero_at {n x}
    (h : ∀ i, a.amplitude n i x = 0 ∧ a.pressure n i x = 0) :
    a.common.amplitude n x = 0 ∧ a.common.pressure n x = 0 := by
  unfold common copySum localized raw withCutoff
  simp_all

theorem globalGaussian_zero_at d {n x} (ha : ∀ i, a.amplitude n i x = 0)
    (hf : a.source n x = 0) : a.globalGaussian d n x = 0 := by
  unfold globalGaussian globalTail copySum localTail
  simp_all

theorem _root_.NavierStokes.LabelSupportPreservation.localized_zero_of_alternative
    {n : ℕ} {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (a : CopyData D I) {i x}
    (h : (a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 0) ∨
      (a.amplitude n i =ᶠ[𝓝 x] fun _ ↦ 0) ∧ (a.pressure n i =ᶠ[𝓝 x] fun _ ↦ 0)) :
    (a.localized i).amplitude n =ᶠ[𝓝 x] (fun _ ↦ 0) ∧
      (a.localized i).pressure n =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  rcases h with h | ⟨h, h'⟩ <;> constructor <;> filter_upwards [h, ‹_›] <;> simp_all [localized, raw, withCutoff]
theorem localTail_zero_germ d
    {n i x} (hpsi : a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 0) :
    a.localTail d n i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [along_germ hpsi $ d.fastField n]
  intros
  simp_all [localTail, Dfast, along]
variable {n i}
theorem localGaussian_zero_of_cutoff_one (hpsi : a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 1) :
    a.localGaussian d n i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [hpsi, along_germ hpsi $ d.fastField n]
  intros
  simp_all [localGaussian, localTail, Dfast, along]
theorem localGaussian_zero_of_fields
    (hu : a.amplitude n i =ᶠ[𝓝 x] fun _ ↦ 0) (hf : a.source n =ᶠ[𝓝 x] fun _ ↦ 0) :
    a.localGaussian d n i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [hu, hf]
  intros
  simp_all [localGaussian, localTail]
include hs
/-- The cutoff confines both outputs of a localized copy to the same cell. -/
theorem localized_support n :
    (∀ i, support ((a.localized i).amplitude n) ⊆ K.carrier n i) ∧
    (∀ i, support ((a.localized i).pressure n) ⊆ K.carrier n i) :=
  by constructor <;> exact ((support_smul_subset_left _ _).trans $ hs n ·)
theorem localGood_support
    s d n i :
    support (a.localGood s d n i) ⊆ K.carrier n i :=
  support_subset_iff'.2 fun _ hn ↦
    ((LabelSupportPreservation.localized_zero_of_alternative a $
      .inl $ zero_germ_of_support (K.closed n i) (hs n i) hn).elim $
      wave_outputs_zero_germs s d).2.2.self_of_nhds
/-- Read the amplitude and pressure from the same contributing copy. -/
theorem common_cover {n x} :
    (∃ i, x ∈ K.carrier n i ∧ GermEq x (a.common.amplitude n) ((a.localized i).amplitude n) ∧
      GermEq x (a.common.pressure n) ((a.localized i).pressure n)) ∨
    ((∀ i, x ∉ K.carrier n i) ∧ GermEq x (a.common.amplitude n) 0 ∧
      GermEq x (a.common.pressure n) 0) :=
  let ⟨hA, hP⟩ := a.localized_support K hs n
  (exists_or_forall_not _).imp
    (.imp fun _ hi ↦ ⟨hi, copySum_germ hA hi, copySum_germ hP hi⟩)
    fun h ↦ ⟨h, copySum_zero_germ hA h, copySum_zero_germ hP h⟩

/-- The tail and cutoff sums read from the same cell and both vanish off the cells. -/
theorem globalGaussian_germs d n (x : D) :
    (∀ {i}, x ∈ K.carrier n i → GermEq x (a.globalGaussian d n) (a.localGaussian d n i)) ∧
      ((∀ i, x ∉ K.carrier n i) → GermEq x (a.globalGaussian d n) (a.source n)) := by
  have ht i := support_subset_iff'.2 fun _ hn ↦
      (localTail_zero_germ a d $ zero_germ_of_support (K.closed n i) (hs n i) hn).self_of_nhds
  use fun hx ↦ (copySum_germ ht hx).add $
    (EventuallyEq.rfl.sub $ copySum_germ (hs n) hx).smul .rfl
  intro hx
  filter_upwards [copySum_zero_germ ht hx, copySum_zero_germ (hs n) hx]
  intros
  simp_all [globalGaussian, globalTail, cutoffSum]

theorem common_cancellation
    s d
    (hlocal : ∀ n i x, x ∈ s.domain → x ∈ K.carrier n i →
      (a.corrected s d i).harmonicResidual s d n x +
          (a.source n x · * carrier (a.freq n) (a.phase n) x) =
        (fun j ↦ (a.localGood s d n i x j + a.localGaussian d n i x j) *
          carrier (a.freq n) (a.phase n) x))
    n {x} (hx : x ∈ s.domain) :
    (a.commonCorrected s d).harmonicResidual s d n x +
        (a.source n x · * carrier (a.freq n) (a.phase n) x) =
      (fun j ↦ (a.globalGood s d n x j + a.globalGaussian d n x j) *
        carrier (a.freq n) (a.phase n) x) := by
  unfold globalGood
  rcases a.localGood_support K hs s d n with hgood
  rcases a.globalGaussian_germs K hs d n x with hg
  rcases a.common_cover K hs with ⟨i, hi, ha, hp⟩ | ⟨hn, ha, hp⟩
  convert hlocal n i x hx hi using 2
  exact (linearResidual_germ (vectorMode_germ (ha.add $ waveCurl_germ _ s d ha) ..)
    (hp.mul .rfl) ..).self_of_nhds
  rw [(copySum_germ hgood hi).self_of_nhds, (hg.1 hi).self_of_nhds]
  simp [(harmonicResidual_zero_germ (a.commonCorrected s d) s d (waveOffSupport _ s d ha).2 hp).self_of_nhds,
    (copySum_zero_germ hgood hn).self_of_nhds, (hg.2 hn).self_of_nhds]
theorem common_divergence_zero s d
    (hnative : ∀ n i x, x ∈ s.domain → x ∈ K.carrier n i →
      waveDivergence a.background s d n ((a.corrected s d i).amplitude n) x = 0)
    n {x} (hx : x ∈ s.domain) :
    waveDivergence a.background s d n ((a.commonCorrected s d).amplitude n) x = 0 := by
  rcases a.common_cover K hs with ⟨i, hi, ha, _⟩ | h
  exact hnative n i x hx hi ▸ (divergence_germ _ _ _ _ $ vectorMode_germ (ha.add $ waveCurl_germ _ s d ha) _ _).eq_of_nhds
  exact waveDivergence_of_zero_germ s d (waveOffSupport _ s d h.2.1).2

end CopyData
open TorusInverse ParticularWaveBounds
def nativeCell (K : Set Plane) (k : Frequency) : Set $ P × Plane :=
  {z | g.coordinates k z.2 ∈ K}
theorem locallyFinite_coordinates {K} (hK : IsCompact K) :
    LocallyFinite fun k ↦ g.coordinates k ⁻¹' K := by
  intro z
  choose S hS using g.finite_copy_cutoffs (.intro' hK hK.isClosed fun z hz ↦ indicator_of_notMem hz 1) _
  refine ⟨_, Metric.closedBall_mem_nhds z one_pos, S.finite_toSet.subset ?_⟩
  rintro k ⟨y, hy, hy'⟩
  by_contra hk
  simpa [hy.out] using hS y (norm_le_of_mem_closedBall hy') k hk
def nativeCells {X} [TopologicalSpace X] {Y : X → Plane} (hY : Continuous Y)
    (g : ℕ → Geometry) (K : ℕ → Set Plane)
    (hK : ∀ n, IsCompact $ K n)
    (hinj : ∀ n, InjOn quotientPoint $ ((g n).center + (g n).basis ·) '' K n) :
    Cells X Frequency where
  carrier n k := ((g n).coordinates k ∘ Y) ⁻¹' K n
  closed n k := (hK n).isClosed.preimage (((g n).coordinates_contDiff k).continuous.comp hY)
  locallyFinite n := (locallyFinite_coordinates (g n) (hK n)).preimage_continuous hY
  unique n _ _ _ hi hj := WaveEnvelopeTransport.native_copy_unique (hinj n) hi hj
def complexCopyData {D} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (view : D → P × Plane) (base : WaveCoefficients D)
    (d : ℕ → PrimaryODE.FrameData P) (j : ℤ) (source : ℕ → P × Plane → ComplexVector)
    (g : ℕ → Geometry) (κ : ℕ → Plane → ℝ) : CopyData D Frequency where
  background := base
  amplitude n k := complexCopyVelocity (d n) j (source n) (g n) k ∘ view
  pressure n k := complexCopyPressure (d n) j (source n) (g n) k (base.frequency n) ∘ view
  cutoff n k z := κ n $ (g n).coordinates k (view z).2
  source n := source n ∘ view
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L I : Type*} {s : StripData D} {w} {f : L → ℕ → I → D → E}
abbrev UniformLocalJets s (w : L → ℕ → D → ℝ) α
    (K : L → ℕ → I → Set D) (f : L → ℕ → I → D → E) :=
  IndexedJets s (fun n (i : L × I) ↦ K i.1 n i.2) (fun n i ↦ w i.1 n) α
    (fun n i ↦ f i.1 n i.2)

/-- A readout of a copy sum uses the same cell as the summed field. -/
theorem _root_.NavierStokes.WeightedJets.copy_sum {α C}
    (K : L → Cells D I)
    (hs : ∀ l n i, support (f l n i) ⊆ (K l).carrier n i)
    {T : L → ℕ → (D → E) → D → E}
    (hj : UniformLocalJets s w α C (fun l n i ↦ T l n (f l n i)))
    (hw : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x)
    (hoff : ∀ l n i x, x ∈ s.domain → x ∈ (K l).carrier n i → x ∈ C l n i ∨ GermEq x (f l n i) 0 :=
      by exact fun _ _ _ _ _ hx ↦ .inl hx)
    (hg : ∀ {l n x u v}, GermEq x u v → GermEq x (T l n u) (T l n v) := by exact fun h ↦ h)
    (hz : ∀ {l n x u}, GermEq x u 0 → GermEq x (T l n u) 0 := by exact fun h ↦ h) :
    UniformClass s w α (fun l n ↦ T l n (copySum $ f l n)) :=
  hj.of_copy_germs (fun i x hx ↦ hw _ _ x hx.1) fun i x hx ↦
    (copySum_cover (hs _ _) x).elim
      (fun ⟨k, hk, he⟩ ↦ (hoff _ _ k x hx.1 hk).imp
        (⟨k, .intro hx.1 ·, hg he⟩) $ (hg he).trans ∘ hz)
      (.inr ∘ hz ∘ And.right)
end PeriodizedWaveBounds
-- === NavierStokes.HarmonicSourceSupport ===
open PeriodizedWaveBounds
namespace HarmonicSourceSupport
open HarmonicResidual
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {U K : Set D}
section
open TorusInverse
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
def nativeUnion (g : Geometry) (K : Set Plane) : Set $ P × Plane :=
  ⋃ k : Frequency, nativeCell g K k
end
def NonzeroSupportedOn (U K : Set D) (c : HarmonicFields.Coefficients D) :=
  ∀ j, j ≠ 0 → ∀ x : D, x ∈ U → x ∉ K → c j x = 0
structure InputSupportOn (U : Set D) (K : ℕ → Set D)
    (b : HarmonicBlock D) (G A : BlockCoefficients D) : Prop where
  velocity : ∀ n i, NonzeroSupportedOn U (K n) $ realCoefficients $ b.velocity n i
  pressure : ∀ n, NonzeroSupportedOn U (K n) $ realCoefficients $ b.pressure n
  gaussian : ∀ n i, NonzeroSupportedOn U (K n) $ realCoefficients $ G n i
  aliasError : ∀ n i, NonzeroSupportedOn U (K n) $ realCoefficients $ A n i
theorem InputSupportOn.of_fields
    b G A
    {U} {K : ℕ → Set D} (hkp : ∀ n, b.angularFrequency n ≠ 0)
    (hv : ∀ n x, x ∈ U → x ∉ K n → ∀ θ i, b.oscillation n (x, θ) i = 0)
    (hp : ∀ n x, x ∈ U → x ∉ K n → ∀ θ, b.oscillatoryPressure n (x, θ) = 0)
    (hG : ∀ n x, x ∈ U → x ∉ K n → ∀ θ i,
      {b with velocity := G}.oscillation n (x, θ) i = 0)
    (hA : ∀ n x, x ∈ U → x ∉ K n → ∀ θ i,
      {b with velocity := A}.oscillation n (x, θ) i = 0) :
    InputSupportOn U K b G A := by
  constructor
  all_goals
    intro n _ _
    intros
    apply HarmonicWaveInteraction.coefficient_eq_of_field_eq_at _ 0 (b.frequency n) (b.phase n) $ hkp n
    simp_all [field_realCoefficients, HarmonicBlock.oscillation, HarmonicBlock.oscillatoryPressure]
open LabelData Frame HarmonicMeanInteraction in
theorem residualSource_zero_germ_on c u {b G A K} (hU : IsOpen U) (hK : ∀ n, IsClosed $ K n) (hs : InputSupportOn U K b G A) j {n x} (hx : x ∈ U) (hn : x ∉ K n) :
    residualSource c u b G A j n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  let P := NonzeroSupportedOn U $ K n
  rcases hU.sdiff $ hK n with hV
  have hd {V f} (hf : P f) : P (differentiate V (b.frequency n) (b.phase n) f) := fun j hj y hy hk ↦ by
    simp_all [P, NonzeroSupportedOn, derivativeCoefficient, along_congr hV (and_imp.2 $ hf j hj ·) ⟨hy, hk⟩]
  filter_upwards [hV.mem_nhds ⟨hx, hn⟩]
  intros
  funext i
  unfold residualSource blockSource residualBlock waveResidualCoefficients nonconstant residualCoefficients ofBlock
  by_cases hj : j ≠ 0
  have := (⟨?_, ?_, ?_, ?_, fun hf hq j hj y hy hk ↦ by
        rw [convolution_apply]
        apply sum_eq_zero
        intro m
        by_cases hm : m = 0
        all_goals simp_all [P, NonzeroSupportedOn],
      hd, hd, hd, ?_, ?_, ?_⟩ : CoefficientRules (contextFrame c n) _ _ (b.angularFrequency n) fun _ ↦ P).nonlinear (B := constantVector $ contextBase c n + stateMean u n)
    (N := 0) ?_ (hs.velocity n) (hs.pressure n) i
  cases hs
  all_goals simp_all [P, NonzeroSupportedOn, constantVector, constantCoefficient, realCoefficients_sub]
end HarmonicSourceSupport
-- === NavierStokes.LocalizedWaveBounds ===
namespace LocalizedWaveBounds
open ContinuousLinearMap GraphDirections Complex CurlClassBounds
open WeightedJets (copy_sum)
open StripData.Jets (coefficient_smul band_smul)
variable {D E G I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable (s K)
abbrev LocalWave
    (P : ℕ → I → D → ℝ) α (f : ℕ → I → D → E) :=
  IndexedJets s K (fun n i ↦ s.waveWeight (P n i)) α f
abbrev LocalUnweighted
    α (f : ℕ → I → D → E) := IndexedJets s K (fun _ _ _ ↦ 1) α f
section
variable {s K w α}
theorem angular_classes {f : ℕ → I → D → ComplexVector}
    (hf : ∀ j, IndexedJets s K w α fun n i x ↦ f n i x j) j :
    IndexedJets s K w α fun n i x ↦ angularGenerator (f n i x) j := by
  fin_cases j
  exact (hf 1).neg
  exact hf 0
  exact (hf 0).clm 0
/-- The radial component can have its own gain, which offsets the radial derivative loss. -/
theorem strippedTransport_jets {κ α β αr γ} {wa wb}
    (G : WaveInteractionBounds.Geometry s κ) {a b : ℕ → I → D → ComplexVector}
    (hr : γ ≤ αr + (β - κ)) (ht : γ ≤ α + β)
    (ha0 : IndexedJets s K wa αr (fun n l x ↦ a n l x 0))
    (ha : ∀ i, IndexedJets s K wa α (fun n l x ↦ a n l x i))
    (hb : ∀ i, IndexedJets s K wb β (fun n l x ↦ b n l x i)) i :
    IndexedJets s K (fun n l x ↦ wa n l x * wb n l x) γ
      (fun n l x ↦ WaveInteractionBounds.strippedTransport G (a · l) (b · l) n x i) :=
  (((ha0.mul $ (hb i).variable_deriv $ G.radial_class.restrict_patch _).mono_exponent hr).add
      $ ((G.div_radius (ha 1)).mul $ angular_classes hb i).mono_exponent ht).add $
        ((ha 2).mul $ (hb i).variable_deriv $ G.axial_class.restrict_patch _).mono_exponent $ by linarith

variable (d : GraphDirections D)
def Dr (f : ℕ → I → D → E) :=
  fun n i ↦ along (d.radialField n) $ f n i
theorem Dz_mem {f : ℕ → I → D → E} (hf : IndexedJets s K w α f) :
    IndexedJets s K w (α + 1) fun n i ↦ along (d.axialField s n) $ f n i := by
  unfold axialField along
  simpa using band_smul (hf.directional _) $ band_epsilon s
end
/-- Bounds for the background shared by every amplitude on a copy patch. -/
structure InputGeometry (s : StripData D) (K : ℕ → I → Set D)
    (κ : ℝ) (d : GraphDirections D) (a : I → WaveCoefficients D) : Prop where
  loss_nonneg : 0 ≤ κ
  radial_profile : LocalUnweighted s K 0 fun _ _ ↦ d.radialProfile
  radial_scale : BandBound s (-κ) d.radialScale
  fast_scale : BandBound s 0 d.fastScale
  frequency_scale : LocalUnweighted s K (-(1 / 2 : ℝ)) fun n i _ ↦ (a i).frequency n
  radius : LocalUnweighted s K 0 (fun n i ↦ (a i).radius n)
  inverse_radius : LocalUnweighted s K 0 fun n i x ↦ ((a i).radius n x)⁻¹
  radial_base : LocalUnweighted s K 1 (fun n i ↦ (a i).radialBase n)
  frequency_base : LocalUnweighted s K 0 (fun n i ↦ (a i).frequencyBase n)
  axial_base : LocalUnweighted s K 0 (fun n i ↦ (a i).axialBase n)
  normal : LocalUnweighted s K 0 fun n i ↦ (a i).normal s d n
  defect : LocalUnweighted s K 1 fun n i ↦ (a i).defect s d n

abbrev _root_.NavierStokes.LinearWaveBounds.WaveCoefficients.backgroundOnly
    (a : WaveCoefficients D) : WaveCoefficients D :=
  { a with amplitude := 0, pressure := 0 }

structure InputBounds (s : StripData D) (K : ℕ → I → Set D)
    (P : ℕ → I → D → ℝ) (α κ : ℝ) (d : GraphDirections D) (a : I → WaveCoefficients D) : Prop
    extends InputGeometry s K κ d (fun i ↦ (a i).backgroundOnly) where
  amplitude : LocalWave s K P α (fun n i ↦ (a i).amplitude n)
  pressure : LocalWave s K P (α + 1 / 2) (fun n i ↦ (a i).pressure n)
theorem frequency_mul {J : Type*} {s : StripData D} {band : J → ℕ} {K : J → Set D}
    {w α} {f : J → D → ℂ} {freq : J → ℝ}
    (hf : s.Jets band K w α f)
    (hk : s.Jets band K (fun _ _ ↦ 1) (-(1 / 2 : ℝ)) (fun i _ ↦ freq i)) :
    s.Jets band K w (α - 1 / 2) (fun i x ↦ phaseFactor (freq i) * f i x) := by
  simpa [phaseFactor, mul_assoc, neg_add_eq_sub] using hk.coefficient_smul $ hf.clm $ mul ℝ ℂ .I
namespace InputBounds
variable {s K P α κ d} {a : I → WaveCoefficients D} (h : InputBounds s K P α κ d a)
include h
theorem dr {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w δ} {f : ℕ → I → D → V}
    (hf : IndexedJets s K w δ f) : IndexedJets s K w (δ - κ) (Dr d f) :=
  (hf.graphDerivative d.radial d.auxiliary h.radial_profile h.radial_scale h.loss_nonneg).congr_values
    fun _ _ ↦ by unfold Dr radialField along graphDerivative; simp

theorem with_cutoff {ψ} (hpsi : LocalUnweighted s K 0 ψ) :
    InputBounds s K P α κ d (fun i ↦ (a i).withCutoff (ψ · i)) := ⟨h.1, zero_add α ▸ coefficient_smul hpsi h.amplitude, zero_add (α + _) ▸ coefficient_smul hpsi h.pressure⟩
section
variable {b} (hb : 0 < b) (hlower : ∀ n i x, x ∈ s.domain → x ∈ K n i → b ≤ ‖(a i).normal s d n x‖)
include hb hlower
theorem normalCoefficient_class :
    LocalWave s K P α (fun n i x ↦
      normalCoefficient ((a i).normal s d n x) $ (a i).amplitude n x) :=
  have hn : WeightedJets _ 1 0 _ := neg_zero (G := Nseq) ▸ h.normal
  (hn.inv_norm_sq hb fun _ _ ↦ And.elim $ hlower _ _ _).smul_unit $
    (hn.clm complexify).bilinear_unit h.amplitude complexCrossLinear

variable (hfreq : LocalUnweighted s K (1 / 2) fun n i _ ↦ 1 / (a i).frequency n)
include hfreq
theorem potentialAmplitude_class
    :
    LocalWave s K P (α + 1 / 2) (fun n i ↦ (a i).potentialAmplitude s d n) :=
  add_comm α _ ▸ ((hfreq.coefficient_smul $ h.normalCoefficient_class hb hlower).clm
    (Complex.I • 1)).congr_values fun _ _ ↦ by ext; simp [inverseCarrier]; ring

theorem curlCorrection_class
    :
    LocalWave s K P (α + 1 / 2 - κ) (fun n i ↦ (a i).curlCorrection s d n) := by
  have hc j : LocalWave s K P α fun n i x ↦ normalCoefficient ((a i).normal s d n x) ((a i).amplitude n x) j :=
    (normalCoefficient_class h hb hlower).clm $ proj j
  have := h.loss_nonneg
  have hDth j := (coefficient_smul h.inverse_radius $ (hc j).directional d.angular).mono_exponent (β := α - κ) $ by linarith
  apply (coefficient_smul hfreq $ .pi fun j ↦ .clm (by
    fin_cases j
    exacts [(hDth 2).sub $ (Dz_mem d $ hc 1).mono_exponent $ by linarith,
      ((Dz_mem d $ hc 0).mono_exponent $ by linarith).sub $ dr h $ hc 2,
      ((dr h $ hc 1).add $ (coefficient_smul h.inverse_radius $ hc 1).mono_exponent $ by linarith).sub $ hDth 0]) $ mul ℝ ℂ Complex.I).mono_exponent
  linarith
end
open WaveCoefficients in
theorem retainedGood_class (hk2 : κ ≤ 1 / 2)
    {b} (hb : 0 < b)
    (hlower : ∀ n i x, x ∈ s.domain → x ∈ K n i → b ≤ ‖(a i).normal s d n x‖)
    (hfreq : LocalUnweighted s K (1 / 2) fun n i _ ↦ 1 / (a i).frequency n) :
    LocalWave s K P (α + 1 / 2 - 3 * κ) (fun n i ↦ (a i).retainedGood s d n) := by
  have ⟨⟨z, _, _, F, f, r, invR, B, fb, G, N, df⟩, A, p⟩ := h
  generalize hγ : _ - 3 * κ = γ
  rcases h.curlCorrection_class hb hlower hfreq with hcurl
  have M {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {β β' w} {f : ℕ × I → D → E} {b c}
      (hf : s.Jets b c w β f) (hb : β' ≤ β := by linarith) :=
    hf.mono_exponent hb
  apply WeightedJets.pi
  intro j
  apply WeightedJets.add
  have C k := hcurl.clm $ proj k
  rcases C j with c
  unfold principalVelocity WaveCoefficients.principal LinearWaveResidual.principal shear fastField along
  simpa [pow_two, mul_assoc]
    using ((M $ band_smul (c.directional d.fast) F).add $ by
        fin_cases j
        simpa using
            (M $ coefficient_smul fb $ C 1).const_smul $ -2
        simpa [Dr, along] using M $ coefficient_smul ((M $ fb.const_smul 2).add $ coefficient_smul r $ h.dr fb) $ C 0
        simpa [Dr, along] using M $ coefficient_smul (h.dr G) $ C 0).add $ M $ band_smul (coefficient_smul f $ coefficient_smul f $
          (neg_zero (G := Nseq) ▸ N : WeightedJets _ _ 0 _).norm_sq.smul_unit c) $ band_epsilon s
  unfold addAmplitude
  have amplitude i : LocalWave s K P α fun n l x ↦ ((a l).amplitude n x + (a l).curlCorrection s d n x) i :=
    (A.add $ M hcurl).clm $ proj i
  rcases amplitude j with amp
  rcases h.dr amp with ar
  rcases Dz_mem d amp with az
  apply WeightedJets.sub (.add (.add _ _) _)
  have nk k : LocalUnweighted s K 0 fun n i x ↦ (a i).normal s d n x k :=
    N.clm $ EuclideanSpace.proj k
  simpa [viscousRemainder, Dr, normal, mul_add, add_mul, pow_two,
    div_eq_mul_inv, mul_assoc, add_assoc, mul_left_comm] using
    band_smul (((((M (β' := γ - 1) $ h.dr ar).add $ M $ invR.coefficient_smul ar).add $ M $ Dz_mem d az).add $ M $ invR.coefficient_smul $ invR.coefficient_smul $
      angular_classes (angular_classes amplitude) j).add $ M $ frequency_mul
    (((((coefficient_smul (nk 0) ar).add (M $ coefficient_smul (nk 2) az)).const_smul 2).add (M $ coefficient_smul (((h.dr $ nk 0).add $ M $ coefficient_smul (nk 0) invR).add $
    M $ Dz_mem d $ nk 2) amp)).add
      (M $ (coefficient_smul (coefficient_smul (nk 1) invR) $ angular_classes amplitude j).const_smul 2)) f) $ band_epsilon s
  simpa [slowTransport, Dr, along, mul_assoc, mul_add, defect] using
    (((M $ band_smul (amp.directional d.slow) $ band_epsilon s).neg.add
      $ M $ coefficient_smul B ar).add
      $ M $ coefficient_smul G az).add $ M $ frequency_mul (coefficient_smul df amp) f
  unfold baseDerivativeRemainder base
  all_goals fin_cases j
  simpa [Dr, mul_comm, mul_add] using (M $ coefficient_smul (h.dr B) $ amplitude 0).add $ M $ coefficient_smul (Dz_mem d B) $ amplitude 2
  have hF : LocalUnweighted s K _ fun n i x ↦ (a i).radius n x * (a i).frequencyBase n x :=
    coefficient_smul r fb
  simpa [div_eq_mul_inv, mul_comm, mul_add, add_mul] using
    (M $ coefficient_smul (coefficient_smul B invR) $ amplitude 1).add $
      M $ coefficient_smul (Dz_mem d hF) (amplitude 2)
  simpa [mul_comm, mul_add] using M $ coefficient_smul (Dz_mem d G) $ amplitude 2
  exact M $ h.dr p
  exact .zero amp.weight_nonneg
  exact M $ Dz_mem d p
end InputBounds
variable {D I : Type} {L : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] (a : L → CopyData D I)
def jointNativeFamily (j : L × I) := (a j.1).localized j.2

structure CommonWaveBounds (s : StripData D) (d : GraphDirections D)
    (W : L → ℕ → D → ℝ) (α κ : ℝ) : Prop where
  amplitude : UniformWaveClass s W α (fun l ↦ (a l).common.amplitude)
  corrected : UniformWaveClass s W α (fun l ↦ ((a l).commonCorrected s d).amplitude)
  pressure : UniformWaveClass s W (α + 1 / 2) (fun l ↦ (a l).common.pressure)
  potential : UniformWaveClass s W (α + 1 / 2) (fun l ↦ (a l).common.potentialAmplitude s d)
  curl : UniformWaveClass s W (α + 1 / 2 - κ) (fun l ↦ (a l).common.curlCorrection s d)
  good : UniformWaveClass s W (α + 1 / 2 - 3 * κ) (fun l ↦ (a l).globalGood s d)

open WaveCoefficients in
theorem uniform_common_bounds_from_supported_native (K : L → Cells D I)
    (hs : ∀ l n i, support ((a l).cutoff n i) ⊆ (K l).carrier n i)
    {C : L → ℕ → I → Set D}
    {s d} {W} {α κ}
    (h : InputBounds s (fun (n : ℕ) (j : L × I) ↦ C j.1 n j.2)
      (fun n j x ↦ W j.1 n x) α κ d $ jointNativeFamily a)
    (hW : ∀ l n x, x ∈ s.domain → 0 ≤ W l n x)
    (hk2 : κ ≤ 1 / 2) {b} (hb : 0 < b)
    (hlower : ∀ l n i x, x ∈ s.domain → x ∈ C l n i →
      b ≤ ‖(a l).background.normal s d n x‖)
    (hfreq : LocalUnweighted s (fun (n : ℕ) (j : L × I) ↦ C j.1 n j.2)
      (1 / 2) fun n j _ ↦ 1 / (a j.1).background.frequency n)
    (hcover : ∀ l n i x, x ∈ s.domain → x ∈ (K l).carrier n i → x ∈ C l n i ∨
      (((a l).localized i).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (((a l).localized i).pressure n =ᶠ[𝓝 x] fun _ ↦ 0)) :
    CommonWaveBounds a s d W α κ := by
  have hw l n x hx := mul_nonneg (sqrt_nonneg $ s.zeta x) $ hW l n x hx
  have hlow n i := hlower (Prod.fst i) n i.2
  choose supp psupp using fun l ↦ (a l).localized_support _ (hs l)
  choose hpatch hpress using (or_and_left.1 $ hcover · · · · · ·)
  rcases copy_sum K supp h.amplitude hw hpatch with hA
  rcases copy_sum K supp
    (T := fun l n u ↦ { (a l).background with amplitude := fun _ ↦ u }.curlCorrection s d n)
    (h.curlCorrection_class hb hlow hfreq) hw hpatch
    (waveCurl_germ _ s d ·)
    (waveOffSupport _ s d · |>.1) with hC
  exact ⟨hA, hA.add $ hC.mono_exponent $ by linarith,
    copy_sum K psupp
      h.pressure hw hpress,
    copy_sum K supp
      (T := fun l n u ↦ { (a l).background with amplitude := fun _ ↦ u }.potentialAmplitude s d n)
      (h.potentialAmplitude_class hb hlow hfreq) hw hpatch
      (·.mono fun _ ↦ congrArg (_ • normalCoefficient _ ·))
      (·.mono fun _ ↦ (potentialAmplitude_zero _ s d _ ·)),
    hC, copy_sum K (fun l ↦ (a l).localGood_support _ (hs l) s d)
      (h.retainedGood_class hk2 hb hlow hfreq) hw (hcover · · · · · · |>.imp_right fun h ↦ (h.elim $ wave_outputs_zero_germs s d).2.2)⟩

end LocalizedWaveBounds
-- === NavierStokes.PhysicalClassBounds ===
namespace PhysicalClassBounds
open PhysicalGraphBounds
open PolarCharts (radius)
variable (x : CartesianPoint) {ι : Type*}
theorem cylindricalMap_smooth {x : CartesianPoint} (hx : x.1.1 ≠ 0) :
    SmAt cylindricalMap x := by
  have := radius_smooth.contDiffAt_open axisFree_open hx
  unfold SmAt cylindricalMap
  fun_prop
section
variable {a b : ℝ}
section
variable (ha : 0 < a)
include ha
open ContinuousLinearMap UniformlyBoundedJets in
theorem cylindricalMap_deriv_jets :
    UniformlyBoundedJets (fun _ : Unit ↦ cylindricalDomain a b)
      (fun _ ↦ fderiv ℝ cylindricalMap) :=
  ((cylindricalLift_jets_family ha fun _ ↦ radius_smooth).fderiv.fderiv_prodMk
    (fderiv_linear $ snd ℝ Plane R2 ∘L fst ℝ _ Plane)
    fun _ x hx ↦ (cylindricalMap_smooth $ annulus_axisFree ha hx.1).fst).fderiv_prodMk
      (fderiv_linear $ snd ℝ (Plane × R2) Plane)
      fun _ x hx ↦ cylindricalMap_smooth $ annulus_axisFree ha hx.1
end
end
end PhysicalClassBounds
-- === NavierStokes.PhysicalResidualNaturality ===
namespace PhysicalResidualNaturality
open HarmonicResidual Complex PhysicalParticularWave LiftedMeanResidual Operators
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E] {e : EquivR D E} {U l br}
/-- Covariance of an angular field under a slow chart change. -/
abbrev AngularVectorOn (U : Set D) (e : EquivR D E) a
    (f : D × ℝ → R3) (g : E × ℝ → R3) :=
  ∀ x ∈ U, ∀ θ i, f (x, θ) i = a * g (e x, θ) i

structure BlockFieldsOn (U : Set D) (e : EquivR D E) (c l : ℝ)
    (b : HarmonicBlock D) (br : HarmonicBlock E)
    (G A : BlockCoefficients D) (Gr Ar : BlockCoefficients E)
    (n nr : ℕ) : Prop where
  phase : EqOn (b.frequency n*b.phase n ·)
    (fun x ↦ br.frequency nr*br.phase nr (e x)) U
  angular : b.angularFrequency n = br.angularFrequency nr
  angular_ne : b.angularFrequency n ≠ 0
  velocity : AngularVectorOn U e c (b.oscillation n) (br.oscillation nr)
  pressure : ∀ x ∈ U, ∀ theta, b.oscillatoryPressure n (x,theta) =
    (c*c) * br.oscillatoryPressure nr (e x,theta)
  gaussian : AngularVectorOn U e (c*c*l)
    ({b with velocity := G}.oscillation n) ({br with velocity := Gr}.oscillation nr)
  aliasError : AngularVectorOn U e (c*c*l)
    (fun x i ↦ (field (A n i) (b.frequency n) (b.phase n) (b.angularFrequency n) x).re)
    (fun x i ↦ (field (Ar nr i) (br.frequency nr) (br.phase nr) (br.angularFrequency nr) x).re)
theorem weight_pressure {Q Qr} (hQ : 0 < Q) (hQr : 0 < Qr) (h : ℝ) :
    velocityWeight h Q Qr * velocityWeight h Q Qr = pressureWeight h Q Qr := by
  unfold velocityWeight pressureWeight
  grind [ratioPower_mul]

theorem weight_source {Q Qr} (hQ : 0 < Q) (hQr : 0 < Qr) (h : ℝ) :
    velocityWeight h Q Qr * velocityWeight h Q Qr * ratioPower Q Qr (1/2) =
      sourceWeight h Q Qr := by
  unfold velocityWeight sourceWeight
  grind [ratioPower_mul]
abbrev TripleOn U e a
    f (g : Triple E) n nr :=
  let read (t : ScalarField E) (v : ScalarField D) :=
    ScaledOn U e a (v n) (t nr)
  Triple.Holds (read g.radial) (read g.angular) (read g.axial) f
section
variable {c n nr}
theorem TripleOn.updated {a}
    {f v g w}
    (hf : TripleOn U e a f g n nr) (hv : TripleOn U e a v w n nr) :
    TripleOn U e a (updated f v) (updated g w) n nr :=
  ⟨hf.radial.add hv.radial, hf.angular.add hv.angular, hf.axial.add hv.axial⟩
structure StateOn (U : Set D) (e : EquivR D E) (c l : ℝ)
    (s : State D) (r : State E) (n nr : ℕ) : Prop where
  mean : TripleOn U e c s.mean r.mean n nr
  pressure : ScaledOn U e (c*c) (s.pressure n) $ r.pressure nr
  oscillation : AngularVectorOn U e c (s.oscillation n) (r.oscillation nr)
  oscillatoryPressure : ∀ x ∈ U, ∀ theta, s.oscillatoryPressure n (x,theta) =
    (c*c) * r.oscillatoryPressure nr (e x,theta)
  baseError : AngularVectorOn U e (c*c*l) (s.errBase n) (r.errBase nr)
  gaussian : AngularVectorOn U e (c*c*l) (s.errGauss n) (r.errGauss nr)
  aliasError : AngularVectorOn U e (c*c*l) (s.errAlias n) (r.errAlias nr)
theorem StateOn.covariance {c l}
    {s r}
    (H : StateOn U e c l s r n nr) i j :
    ScaledOn U e (c*c) (s.covariance i j n) (r.covariance i j nr) := by
  intro x hx
  unfold State.covariance bilinearCovariance angularAverage
  simp_all [H.oscillation, mul_mul_mul_comm]
  ring
namespace FrameOn
variable {C Cr} (H : FrameOn U e c l (contextFrame C n) $ contextFrame Cr nr) (hU : IsOpen U) (hl : l ≠ 0)
include H hl
theorem scalarInvRadius :
    ScaledOn U e l (C.operators.invRadius n) $ Cr.operators.invRadius nr := by
  intro x hx
  have := H.radius x hx
  simp_all [invRadius, contextFrame, mul_comm]
include hU
theorem scalarRadialDiv {a f g} (hf : ScaledOn U e a f g) b :
    ScaledOn U e (a*l) (C.operators.radialDiv b (fun _ ↦ f) n) $ Cr.operators.radialDiv b (fun _ ↦ g) nr :=
  .add (by simp [ScaledOn, dr_eq_along]; exact hf.along hU H.radial) $
    (((H.scalarInvRadius hl).mul hf).reweight $ mul_comm l a).smul b

theorem scalarBalance d k R Rr Z Zr {u ur}
    (hu : ScaledOn U e c (u n) (ur nr))
    (hR : ScaledOn U e (c*c) (R n) (Rr nr))
    (hZ : ScaledOn U e (c*c) (Z n) (Zr nr)) :
    ScaledOn U e (c*c*l)
      ((C.operators.transportBalance d u R Z - C.operators.viscosity k u) n)
      ((Cr.operators.transportBalance d ur Rr Zr - Cr.operators.viscosity k ur) nr) := by
  have := H.scalarInvRadius hl
  have := hu.along hU H.time
  have := H.scalarRadialDiv hU hl hR d
  have := hZ.along hU H.axial
  have := H.scalarRadialDiv hU hl (hu.along hU H.radial) 1
  have := (hu.along hU H.axial).along hU H.axial
  unfold ScaledOn transportBalance viscosity radialDiv time slowTime fastTime dz dr graphDerivative along contextFrame at *
  simp_all [mul_assoc]
  grind [H.viscosity]
end FrameOn
namespace TripleOn
variable {b m} {br mr : Triple E} (hb : TripleOn U e c b br n nr) (hm : TripleOn U e c m mr n nr)
include hb hm
theorem thetaAxial :
    ScaledOn U e (c*c) (thetaAxial b m n) $ thetaAxial br mr nr := by
  apply_rules [ScaledOn.add, ScaledOn.mul, hb.axial, hb.angular, hm.axial, hm.angular]
theorem axialRadial :
    ScaledOn U e (c*c) (axialRadial b m n) $ axialRadial br mr nr := by
  apply_rules [ScaledOn.add, ScaledOn.mul, hb.radial, hb.axial, hm.radial, hm.axial]
theorem axialAxial :
    ScaledOn U e (c*c) (axialAxial b m n) $ axialAxial br mr nr := by
  apply_rules [ScaledOn.add, ScaledOn.smul, ScaledOn.mul, hb.axial, hm.axial]
end TripleOn
end
structure ContextOn (U : Set D) (e : EquivR D E) (c l : ℝ)
    (C : Context D) (Cr : Context E) (n nr : ℕ) : Prop where
  frame : FrameOn U e c l (contextFrame C n) $ contextFrame Cr nr
  base : TripleOn U e c C.base Cr.base n nr
  virtualTheta : ScaledOn U e (c*c) (C.virtualTheta n) $ Cr.virtualTheta nr
  virtualAxial : ScaledOn U e (c*c) (C.virtualAxial n) $ Cr.virtualAxial nr
namespace StateOn
variable {c C Cr s r n nr} (H : StateOn U e c l s r n nr) (G : ContextOn U e c l C Cr n nr)
  (hU : IsOpen U) (hl : l ≠ 0)
include H G hU hl
theorem thetaResidual :
    ScaledOn U e (c*c*l) (s.thetaResidual C n) $ r.thetaResidual Cr nr := by
  cases H.mean
  rcases G with ⟨F, ⟨⟩, V⟩
  apply ScaledOn.sub
  all_goals apply_rules [H.covariance, F.scalarBalance hU hl, F.scalarRadialDiv hU hl, ScaledOn.add, ScaledOn.mul]
theorem axialResidual :
    ScaledOn U e (c*c*l) (s.axialResidual C n) $ r.axialResidual Cr nr :=
  (G.frame.scalarBalance hU hl 1 0 _ _ _ _ H.mean.axial
    ((G.base.axialRadial H.mean).add $ H.covariance 0 2)
    (((G.base.axialAxial H.mean).add $ H.covariance 2 2).add H.pressure)).sub $
    G.frame.scalarRadialDiv hU hl G.virtualAxial 1
theorem gr :
    ScaledOn U e (c*c*l) (s.gr C n) $ r.gr Cr nr := by
  intro x hx
  rcases H.mean with m
  have h := G.frame.scalarBalance hU hl 1 1
    (radialRadial C.base s.mean + s.covariance 0 0) (radialRadial Cr.base r.mean + r.covariance 0 0)
    (axialRadial C.base s.mean + s.covariance 2 0) (axialRadial Cr.base r.mean + r.covariance 2 0) m.radial
    ((((G.base.radial.mul m.radial).smul 2).add $ m.radial.mul m.radial).add $ H.covariance 0 0)
    ((G.base.axialRadial m).add $ H.covariance 2 0) x hx
  have ht := ((G.frame.scalarInvRadius hl).mul $
    (((G.base.angular.mul m.angular).smul 2).add $ m.angular.mul m.angular).add $
      H.covariance 1 1) x hx
  simp [State.gr, MeanIncrementBounds.gr, radialAngular] at *
  linear_combination ht - h
theorem source {b ga al gar alr} (hb : BlockFieldsOn U e c l b br ga al gar alr n nr) j {x} (hx : x ∈ U) :
    residualSource C s b ga al j n x =
      (c*c*l) • residualSource Cr r br gar alr j nr (e x) := by
  rcases hb with ⟨hph, han, hne, hv, hp, hg, ha⟩
  have hreal {a f q} (hf : AngularVectorOn U e a (HarmonicBlock.oscillation { b with velocity := fun _ ↦ f } n) (HarmonicBlock.oscillation { br with velocity := fun _ ↦ q } nr)) i :
      CoefficientsOn U e a (realCoefficients $ f i) (realCoefficients $ q i) := by
    unfold HarmonicBlock.oscillation at hf
    intro k y hy
    rw [← extract_field _ (b.frequency n) (b.phase n) hne,
      ← extract_field _ (br.frequency nr) (br.phase nr) $ han ▸ hne]
    simp_rw [extract, field_realCoefficients, hf y hy, field, evaluate_single, hph hy, han]
    simp [angularMean, mul_assoc]
    ring
  ext i
  apply (G.frame.waveResidualCoefficients (v := 0) _ hU hl
    _ hph han _ (hreal (fun y hy θ _ ↦ hp y hy θ) 0) _ _ i) j x hx
  simp
  cases G.base
  cases H.mean
  simp_all +contextual [ScaledOn, contextBase, stateMean]
  all_goals apply hreal; assumption
end StateOn
end PhysicalResidualNaturality
-- === NavierStokes.LocalizedMeanInteraction ===
namespace LocalizedMeanInteraction
open LocalizedWaveBounds WaveInteractionBounds HarmonicMeanInteraction
open HarmonicResidual hiding Coefficients
open Complex (ofRealCLM)
variable {D : Type} {I : Type*} {j : ℤ} {P : ℕ → I → D → ℝ} [NormedAddCommGroup D] [NormedSpace ℝ D]
theorem uniform_realMeanCross_class {α H κ : ℝ} {c} {ho : OperatorBounds s c.operators κ} (hkq : κ ≤ 1 / 2) {h} (hh : IncrementBounds s H h) {b : I → HarmonicBlock D} (hb : ∀ i j, j ≠ 0 → UniformWaveClass s (flip P) α (fun l n x ↦ (b l).velocity n i j x)) (hN : ∀ i, LocalUnweighted s C 0 fun n l x ↦ slowNormal ho (b l).phase n x i) (hk : LocalUnweighted s C (-(1 / 2)) fun n l _ ↦ (b l).frequency n) (hkp : LocalUnweighted s C (-(1 / 2)) fun n l _ ↦ ((b l).angularFrequency n : ℝ)) (hz : ∀ n l x, x ∈ s.domain → x ∉ C n l →
      ∀ i j, j ≠ 0 → (b l).velocity n i j =ᶠ[𝓝 x] fun _ ↦ 0) (hj : j ≠ 0) i :
    UniformWaveClass s (flip P)
      (α + H - 1 / 2) (fun l n x ↦
        realCoefficients (meanCross c h (b l) n i) j x) := by
  let G := slowGeometry ho
  have hl i : LocalUnweighted s C H fun n _ x ↦ tripleField h n x i := by
    fin_cases i <;> apply ((MemClass.mono_weight _ fun _ ↦ ho.weight_le_one).restrict_patch _).clm ofRealCLM
    exacts [hh.radial.mono_exponent $ by linarith, hh.angular, hh.axial]
  have hh i := zero_add H ▸ (hN i).coefficient_smul $ hl i
  have hc k (hk0 : k ≠ 0) :
      UniformWaveClass s (flip P) (α + H - 1 / 2) fun l n ↦ meanCross c h (b l) n i k := by
    have ha i : LocalWave s C P α fun n l x ↦ blockAmplitude (b l) n i k x := by
      simpa [blockAmplitude] using! ((hb i k hk0).conj_average $ hb i _ $ neg_ne_zero.mpr hk0).restrict_patch id
    apply (((((ha i).mul $ (frequency_mul (((hh 0).add $ hh 1).add $ hh 2) $ hk.const_smul k).add $
          frequency_mul (G.div_radius (hl 1)) $ hkp.const_smul k).add $
          (strippedTransport_jets G _ _ (hl 0) hl ha i).mono_weight $ by simp).add $
        strippedTransport_jets G _ _ (ha 0) ha hl i).reweight_flat
      (hb i j hj).weight_nonneg (fun ⟨n, l⟩ x ⟨hx, _⟩ ↦
        or_iff_not_imp_left.2 fun hi ↦ .of_germ $ by
          specialize hz n l x hx (hi ⟨hx, ·⟩)
          filter_upwards [eventually_all.mpr fun r ↦ (show blockAmplitude (b l) n r k =ᶠ[𝓝 x] fun _ ↦ 0 by
            filter_upwards [hz r k hk0, hz r _ $ neg_ne_zero.mpr hk0] with y
            simp_all [blockAmplitude]).eventuallyEq_nhds] with y hy
          fin_cases i <;> simp [strippedTransport, angularGenerator, (hy _).self_of_nhds, along, (hy _).fderiv_eq])
      fun _ p ↦ ⟨1, zero_le_one, p, by intros; ring_nf; rfl⟩).congr_values
    intros
    simp [meanCross, crossCoefficients, transport_constant_right]
    fin_cases i <;> simp [G, HarmonicResidual.transport, constantVector, mul_assoc, angularGenerator, derivativeCoefficient, strippedTransport, slowNormal, phaseNormal, slowGeometry, contextFrame, phaseFactor, along] <;> ring
    all_goals linarith
  simpa using (hc j hj).conj_average $ hc _ $ neg_ne_zero.mpr hj
end LocalizedMeanInteraction
end

noncomputable section
open Filter Function MeasureTheory Set AssembledSlowBase BaseExterior BaseResidual CommonCoverSolve DiagonalJetBounds DiagonalResidual EntranceAlignedBase LeadingStressWeights NominalConeAssembly ProblemStatement Real ResidualRegularity SimilarityCoordinates SlowBorelBase SmoothCutoffs SolenoidalDiagonal SpatialCurl
namespace TimeLocalization

/-- Apply the time switch on the nonnegative half-line, extending by zero into the past. -/
def activation t := timeSwitch $ max 0 t

theorem activation_zero {t} (ht : t ≤ 3 / 8) : activation t = 0 := by
  unfold activation timeSwitch scaledCutoff
  grind [cutoff_one_of_abs_le]

def activatedVelocity (u : VelocityField) := fun z ↦ activation z.1 • u z
def activatedPressure (p : PressureField) := fun z ↦ activation z.1 * p z

theorem activatedVelocity_zero_initial u x :
    activatedVelocity u (0, x) = 0 := by
  norm_num [activatedVelocity, activation_zero]

end TimeLocalization

-- === NavierStokes.SimilarityApproach ===

theorem coordinateQ_lt_of_forward_lt {a b p}
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hp : 0 < p.1)
    (hf : p.1 < forwardScalar a p.2 b) :
    coordinateQ a p < b := by
  have := (coordinateQ_spec ha ha1 hp).2
  have := forwardScalar_lt_of_slope ha.le ha1.le hb
    (scalarSlope_pos_of_nonneg ha.le ha1 hb (hp.trans hf).le) (r := coordinateQ a p)
  grind

-- === NavierStokes.EndpointCoordinates ===
namespace EndpointCoordinates
open AxisymmetricFields PositiveRepresentatives SimilarityProfile
def endpointRoot (a z : ℝ) := (z ^ 2) ^ (1 - a)⁻¹
theorem endpointRoot_pos a {z} (hz : z ≠ 0) : 0 < endpointRoot a z := by
  unfold endpointRoot
  positivity
theorem endpointRoot_spec {a z} (ha1 : a < 1) (hz : z ≠ 0) :
    (endpointRoot a z, z) ∈ stableSource a ∧ forwardMap a (endpointRoot a z, z) = (0, z) := by
  simp_all [endpointRoot_pos, stableSource, scalarSlope, forwardMap, forwardScalar_factor, ← show endpointRoot a z ^ (1 - a) = _ from rpow_inv_rpow (sq_nonneg z) $ by linarith, mul_right_comm _ a, ← rpow_add]

def timeAxial (p : PhysicalPoint) := (1 - p.1, p.2.2)
variable (h : ℝ)
def domain :=
  timeAxial ⁻¹' stableTarget (2 * h)
def cartesianDomain : Set SpaceTime :=
  (fun z ↦ profilePoint z.1 z.2) ⁻¹' domain h
theorem cartesianDomain_open : IsOpen $ cartesianDomain h :=
  (stableTarget_open _).preimage $ by fun_prop [timeAxial, profilePoint]
variable {h} (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} {x : Space}
include hh1
theorem cartesian_endpoint_mem (hx : x 2 ≠ 0) : (1, x) ∈ cartesianDomain h :=
  ⟨_, by
    unfold timeAxial profilePoint
    simpa using endpointRoot_spec (by linarith : 2 * h < 1) hx⟩
include hh
theorem physicalChart_smoothAt_of_stable (hp : p ∈ domain h) : SmAt (physicalChart h) p := by
  have := stableInverse_smoothAt (by linarith) (by linarith) hp
  have := (stableInverse_spec hp).1.1
  change SmAt (fun w ↦ (q h w, SimilarityProfile.inner h w)) p
  simp only [q, SimilarityProfile.inner, X, eta, coordinateQ, coordinateEta, SmAt, timeAxial] at *
  fun_prop (disch := positivity)
theorem cartesianExtension_smoothAt {z} (hz : z ∈ cartesianDomain h) :
    SmAt (cartesianChart h) z :=
  (physicalChart_smoothAt_of_stable hh hh1 hz).comp z contDiff_profilePoint.contDiffAt
end EndpointCoordinates
-- === NavierStokes.AxisPreservation ===
namespace AxisPreservation
open PhysicalWaveSum AxisymmetricFields
theorem physicalQ_origin_tendsto {h} (hh : 0 < h) (hh1 : h < 1 / 2) :
    Tendsto (fun t : ℝ ↦ physicalQ h (t, 0)) (𝓝[<] 1) $ 𝓝 0 :=
  tendsto_nhdsWithin_congr (fun t ht ↦
    have := sub_pos.2 ht
    eq_coordinateQ (by linarith) (by linarith) this this $ by
      unfold forwardScalar profilePoint
      simp) $ sub_self (1:ℝ) ▸ map_subLeft_nhdsLT.trans_le nhdsWithin_le_nhds
end AxisPreservation
-- === NavierStokes.CutStageEstimates ===
namespace CutStageEstimates
open PhysicalWaveSum
def physicalSublevel h qbig :=
  preterminal ∩ {w | physicalQ h w < qbig}
theorem physicalSublevel_open {h} (hh : 0 < h) (hh1 : h < 1 / 2) qbig :
    IsOpen $ physicalSublevel h qbig :=
  (continuousOn_of_forall_continuousAt fun _ hw ↦ (physicalQ_smoothAt hh hh1 hw).continuousAt).isOpen_inter_preimage preterminal_open isOpen_Iio

/-- A physical point supplies its own scale. The singleton records where we
estimate the ambient derivatives. -/
abbrev fieldContext (h qbig : ℝ) : JetContext SpaceTime SpaceTime where
  domain := fun _ ↦ physicalSublevel h qbig
  patch := singleton
  scale w := if 0 < physicalQ h w ∧ physicalQ h w ≤ 1 then physicalQ h w else 1
  scale_pos w := by split <;> simp_all

abbrev FieldControl {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h qbig : ℝ) (f : SpaceTime → V) (r : Nseq) :=
  (fieldContext h qbig).GainJets r (fun _ ↦ f)

namespace FieldControl
variable {h qbig : ℝ} {V} [NormedAddCommGroup V] [NormedSpace ℝ V] {r R : Nseq} {u : SpaceTime → V}

section
variable (hf : FieldControl h qbig u r)
include hf
theorem smooth : SmOn u (physicalSublevel h qbig) :=
  fun w hw ↦ (hf.smoothAt w w ⟨hw, rfl⟩).contDiffWithinAt

theorem bound (hh : 0 < h) (hh1 : h < 1 / 2) m :
    ∃ A ≥ 0, ∀ w ∈ physicalSublevel h qbig, physicalQ h w ≤ 1 →
      ‖jDeriv m u w‖ ≤ A * physicalQ h w ^ r m := by
  choose A hA b hb using hf.bounds m
  use A, hA
  intro w hw hq
  simpa [physicalQ_pos hh hh1 hw.1, hq] using hb w w ⟨hw, rfl⟩ m le_rfl

theorem rate (hh : 0 < h) (hh1 : h < 1 / 2)
    {l} (hU : ∀ᶠ w in l, w ∈ physicalSublevel h qbig)
    (hq : ∀ᶠ w in l, physicalQ h w ≤ 1) m : JetRate l (physicalQ h) u m (r m) :=
  (bound hf hh hh1 m).imp fun _ ↦ .imp_right $ hq.mp ∘ hU.mono
end

theorem weaken (hf : FieldControl h qbig u R) (hr : ∀ m, r m ≤ R m) :
    FieldControl h qbig u r :=
  hf.mono_gain (fun _ ↦ by grind) hr

theorem spatialCurl {u : VelocityField} (hf : FieldControl h qbig u r)
    (hU : IsOpen (physicalSublevel h qbig)) :
    FieldControl h qbig (SpatialCurl.spatialCurl u) (fun m ↦ r (m + 1)) :=
  (hf.fderiv.clm _).congr_on (fun _ ↦ hU)
    fun _ _ hy ↦ .symm $ ResidualStability.spatialCurl_eq_full (hf.smooth.contDiffAt_open hU hy).diffAt
end FieldControl

end CutStageEstimates
/-- The three physical fields to which the same stage cutoff is applied. -/
abbrev StageBundle := Space × Space × ℝ

namespace StageBundle
open ContinuousLinearMap
abbrev Field := SpaceTime → StageBundle

abbrev potential : LinR StageBundle Space := fst ℝ _ _
abbrev direct : LinR StageBundle Space := (fst ℝ Space ℝ).comp $ snd ℝ _ _
abbrev pressure : LinR StageBundle ℝ := (snd ℝ Space ℝ).comp $ snd ℝ _ _
abbrev pack (A D : VelocityField) (P : PressureField) : Field := fun w ↦ (A w, D w, P w)

end StageBundle
-- === NavierStokes.PeriodicPhaseAssembly ===
namespace PeriodicPhaseAssembly
open TorusInverse TorusAverages PeriodizedWaveBounds
variable (g : Geometry)
def periodicClock (χ : Plane → ℝ) Y :=
  copySum (fun k z ↦ χ (g.coordinates k z) * (g.coordinates k z).2) Y
theorem periodicClock_contDiff (w : ClockWindow) :
    Sm $ periodicClock g w.cutoff :=
  contDiffOn_univ.mp $ copySum_smoothOn (locallyFinite_coordinates g $ isCompact_Icc.prod isCompact_Icc)
    (fun _ _ hx ↦ w.cutoff_support $ left_ne_zero_of_mul hx) isOpen_univ fun k ↦
    have := g.coordinates_contDiff k
    by
      unfold SmOn ClockWindow.cutoff intervalCutoff
      fun_prop
theorem periodicClock_germ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] g (w : ClockWindow)
    (hinj : InjOn quotientPoint $ (g.center + g.basis ·) '' w.outer)
    k {z : P × Plane} (hz : g.coordinates k z.2 ∈ w.core) :
    (periodicClock g w.cutoff ·.2) =ᶠ[𝓝 z]
      fun x ↦ (g.coordinates k x.2).2 := by
  apply (copySum_germ (K := nativeCells continuous_snd _ _ (fun _ ↦ isCompact_Icc.prod isCompact_Icc) fun _ ↦ hinj) (n := 0) (fun _ _ hx ↦ w.cutoff_support $ left_ne_zero_of_mul hx) $ w.core_subset_outer hz).trans
  filter_upwards [(w.cutoff_germ hz).comp_tendsto (g.coordinates_contDiff k).continuous.snd'.continuousAt]
  simp_all
end PeriodicPhaseAssembly
-- === NavierStokes.PhysicalSignedWave ===
namespace PhysicalSignedWave
open SmoothCovariance Matrix
variable (H : Mat2) (T : Vec2)
theorem weights_smul_target (a : ℝ) :
    weights H (a • T) = a • weights H T := by
  simp [← inverse_formula, mulVec_smul]
def coefficientScale epsilon referenceEpsilon velocityScale :=
  velocityScale * sqrt referenceEpsilon / sqrt epsilon

end PhysicalSignedWave
-- === NavierStokes.ModulatedExterior ===
namespace ModulatedExterior
open CoordinateAlgebra NominalProfile SimilarityProfile TerminalHistoryBridge ModulatedProfileAssembly ProfileHistories TerminalPressure OutgoingDilation ReservedPatches OutgoingProfile
variable {F : Profile} {W : Witness F} (H : Certificate W) {ld : LoopData W}
  (v : Witness ld)

theorem realized_heat_readouts {a} (ha : StrictMono a) {p}
    (hp : p ∈ exteriorDomain F.h (nominalExteriorRadius W)) :
    streamFactor a F.h W.norm (modulatedCoefficients H v) p = 0 ∧
    AxisymmetricFields.partialS (swirlPotential a F.h W.norm $ modulatedCoefficients H v) p =
      -heatCoefficient (nominalHeatNormalization W) F.h p ∧
    physicalProfile a F.h (-2 * A F.h) (modulatedCoefficients H v).pressure p =
      heatPressure (nominalHeatNormalization W) F.h p := by
  choose ht hR0 using hp
  rcases F.h_pos with hh
  rcases F.h_lt_half with hh1
  have heat p (h1 : p.1 < 1) (hR : nominalExteriorRadius W < X F.h p) :
      heatCoefficient (nominalHeatNormalization W) F.h p =
        pullback F.h (-A F.h - 1 / 2) W.f p := by
    rcases switchRadius_pos F W.radius_pos with hK
    rcases q_pos hh hh1 h1 with hq
    rcases (nominalExteriorRadius_pos W).trans hR with hX
    rcases (div_pos_iff_of_pos_right hq).mp hX with hs
    rcases log_le_log (mul_pos hK $ exp_pos 3) $ le_of_max_le_right $ le_of_max_le_right hR.le with hl
    simp [log_mul, hK.ne'] at hl
    trans physicalAngular F W.radius W.heatCoeff p / sqrt (2 * p.2.1)
    rw [physicalAngular_eq_terminal F W.radius_pos _ h1 hs, outgoingTaper_plateau]
    rfl
    unfold shift
    linarith
    linarith [log_div hX.ne' hK.ne']
    unfold physicalAngular pullback
    erw [← W.E_extended_after_radius ((le_max_of_le_right $ le_max_left _ _).trans_lt hR), W.E_eq_sqrt_f hX,
      mul_div_assoc', sqrt_div' _ hq.le, rpow_sub hq, ← sqrt_eq_rpow]
    field_simp
    ring!
  rcases le_of_max_le_left hR0.le with hx
  rcases (nominalOuterX_pos W).le.trans hx with hx0
  rcases (modification_before_outer v.finiteModification).trans hx with hrepair
  rcases Ioo_subset_Icc_self $ eta_mem_interior hh hh1 ht with he
  rcases v.restored _ (ld.parameters_contains he) _ hrepair with hl
  rcases abs_le.mpr he with he'
  rcases modulated_zero_fields H v hx0 he' with hfields
  constructor
  apply physicalProfile_zero_of_all
  intro n
  apply eq_zero_of_ne_zero_of_mul_left_eq_zero ((nominalOuterX_pos W).trans_le hx).ne'
  erw [← primitive_eq_mul_average]
  cases n
  -- The repaired zeroth axial coefficient has the nominal primitive in the exterior.
  exact (intervalIntegral.integral_congr fun r hr ↦ (modulated_zero_fields H v
    (min_eq_left hx0 ▸ hr.1) he').2.1).trans $
    (congrFun hl 0).trans $
    (intervalIntegral.integral_of_le hx0).trans (W.after_pulse_open
      (lt_trans W.controls.heatJoin_lt_radius $ (nominalOuterX_gt_radius W).trans_le hx)
      (W.domain_contains hx0 he) $ (nominalOuterX_gt_pulse W).trans hx).2
  apply extended_axial_primitive_zero _ _ _
    (nominalOuterRadius_square W ▸ hx) he'
  omega
  constructor
  rw [partialS_swirlPotential ha hh hh1 (modulated_smooth ..) _ ht,
    physicalProfile, slowSum_eq_leading_of_positive_zero,
    heat _ ht hR0, hfields.1,
    (v.fields_outside _ $ notMem_Ioo_of_ge hrepair).1]
  simp [W.axis.normalization_pos.ne', mul_left_comm]
  rfl
  swap
  rcases physicalChart_positive hh hh1 ht with hq
  rw [physicalProfile, slowSum_eq_leading_of_positive_zero, hfields.2.2.trans $ (congrFun hl 4).trans $ W.pressure_canonical hx0 he, heatPressure, TerminalStress.canonicalPressure,
    (setIntegral_congr_fun measurableSet_Ioi fun s (hs : p.2.1 < s) ↦ congrArg (· ^ 2) (heat (_, s, _) ht $ hR0.trans $ div_lt_div_of_pos_right hs hq)).trans (integral_dilate_Ioi (fun x ↦ (q F.h p ^ _ * W.f (x, eta F.h p)) ^ 2) _ _ hq),
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ show W.E _ ^ 2 / u = 2 * W.f _ ^ 2 by
        rcases hx0.trans_lt hu with hu0
        rw [W.E_eq_sqrt_f hu0, mul_pow, sq_sqrt]
        field_simp
        positivity, show -2 * A F.h = (-A F.h - 1 / 2) * 2 + 1 by ring, rpow_add_one hq.ne', rpow_mul hq.le]
  simp [mul_pow, integral_const_mul]
  ring!
  all_goals exact fun n hn ↦ extendedCoefficient_zero_exterior _ _ hn _ $ nominalOuterRadius_square W ▸ hx
end ModulatedExterior
-- === NavierStokes.ProfileSpectralCone ===
namespace ProfileSpectralCone
open BaseChartJets LeadingStress SimilarityHomogeneity ProfileHistories
variable {D}
def stressVector (P : Profiles D) (h : ℝ)
    (p : Point) : E2 := !₂[theta P h p, axial P h p]
theorem normalized_X_eq h p :
    (normalizedCoordinates h p).2.1 =
      p.1 ^ 2 / (2 * (normalizedCoordinates h p).1) := div_div ..
theorem normalized_X_pos {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hT : 0 < p.2.1) (hR : 0 < p.1) :
    0 < (normalizedCoordinates h p).2.1 := by
  rw [normalized_X_eq]
  positivity [normalizedCoordinates_q_pos hh hh1 hT]
end ProfileSpectralCone
-- === NavierStokes.AlignedProfileSpectralCone ===
namespace AlignedProfileSpectralCone
open ProfileSpectralCone OutgoingProfile BaseChartJets PositiveRepresentatives PrimaryRepresentatives
open NominalProfile (Witness)

variable {F : Profile}
def referenceSet (W : Witness F) :=
  referenceCompact F.h (activeLeft W)
    $ activeRight W
theorem reference_of_coordinates {W : Witness F} {p}
    (ht : 0 < p.2.1) (hr : 0 ≤ p.1)
    (hq : coordinateQ (2 * F.h) p.2 ∈ Icc (1 / 2 : ℝ) 2)
    (hX : (normalizedCoordinates F.h p).2.1 ∈ Icc (activeLeft W) (activeRight W)) :
    p ∈ positivePart (referenceSet W) :=
  ⟨⟨hr, ht.le, _, hq, (coordinateQ_spec (mul_pos two_pos F.h_pos)
    (by linarith [F.h_lt_half]) ht).2, by rwa [normalized_X_eq, normalizedCoordinates_eq] at hX⟩, ht⟩
end AlignedProfileSpectralCone
-- === NavierStokes.FinalSlowBase ===
namespace FinalSlowBase
open SimilarityProfile NominalProfile ContinuousLinearMap AxisymmetricFields CoordinateAlgebra ProfileHistories NaturalAxisCoefficients PhysicalCoordinateBounds GlobalSlowProfiles SlowRecursion Complex
open ConstructedSlowBase hiding activeRight
open ModulatedProfileAssembly (LoopData Witness exists_of_certificate)
variable {F : OutgoingProfile.Profile}
section
variable (W : Witness F)
def edgeExponent := W.activationTime ^ 2
theorem edgeExponent_pos : 0 < edgeExponent W := sq_pos_of_pos W.activationTime_pos
def annulus :=
  Ioo (activeLeft W) (activeRight W) ×ˢ uIcc1
def weight :=
  activeZeta (edgeExponent W) (leftEdge W) $ rightEdge W
def edgeDistance := activeDelta (leftEdge W) $ rightEdge W
theorem annulus_eq : annulus W = activeWindow (leftEdge W) (rightEdge W) := by
  simp [annulus, activeWindow, leftEdge, rightEdge, Real.exp_log, activeLeft_pos, activeRight_pos]
variable {W} (H) {ld : LoopData W} (v : Witness ld) (upper : ℝ) (B : ℕ) {z : SpaceTime} (ht : z.1 < 1)
  (hX : activeRight W < (cartesianChart F.h z).2.1)
def coefficients := modulatedCoefficients H v
theorem coefficients_smooth : SmoothCoefficients $ coefficients H v :=
  modulated_smooth H v
theorem stressZeroCore : StressZeroCore (coefficients H v) $ activeLeft W :=
  fun n _ hx _ _ ↦ aligned_stress_zero _ _ _ n $ .inl hx.2.le
def leadingStress := stress v.profiles F.h
def scales :=
  EntranceAlignedBase.scales H v (edgeExponent_pos W) upper B
theorem scales_admissible :
    AdmissibleScales F.h (coefficientBundle W.norm $ coefficients H v)
      (innerBox 0 $ boxRadius W upper) $ scales H v upper B :=
  (exists_weightedScales H v (edgeExponent_pos W) upper B).choose_spec.2.map (fun j ↦ (coefficientBundle_smooth (modulated_smooth H v) _ j).prodMk $ modulated_quotients_smooth H v (edgeExponent_pos W) j) _ $ norm_fst_le ..
theorem scales_strictMono : StrictMono $ scales H v upper B :=
  (scales_admissible ..).strictMono
theorem scales_admissible_on {lo hi}
    (hlo : 0 ≤ lo) (hhi : hi ≤ boxRadius W upper) :
    AdmissibleScales F.h (coefficientBundle W.norm $ coefficients H v)
      (innerBox lo hi) (scales H v upper B) :=
  admissibleScales_mono (scales_admissible ..) $ prod_mono_left $ by gcongr
def velocity :=
  baseVelocity (scales H v upper B) F.h W.norm $ coefficients H v
def pressure :=
  basePressure (scales H v upper B) F.h W.norm $ coefficients H v
def stressForce : SpaceTime → Space :=
  baseStressForce (scales H v upper B) F.h W.norm $ coefficients H v
def error : SpaceTime → Space :=
  baseResidual (scales H v upper B) F.h W.norm $ coefficients H v
def normalizedStress :=
  slowSum (scales H v upper B) F.h $ stressPair $ coefficients H v
theorem velocity_smooth :
    SmOn (velocity H v upper B) past :=
  baseVelocity_smooth (scales_strictMono ..) F.h_pos F.h_lt_half
    (coefficients_smooth H v) _
theorem pressure_smooth :
    SmOn (pressure H v upper B) past := by
  apply_rules [liftProfile_smooth, physicalProfile_smoothOn, scales_strictMono, F.h_pos, F.h_lt_half, bundleComponent_smooth, coefficients_smooth]
theorem error_smooth :
    SmOn (error H v upper B) past := by
  apply_rules [ContDiffOn.sub, contDiffOn_residual, past_isOpen, velocity_smooth, pressure_smooth, baseStressForce_smooth_past, scales_strictMono, activeLeft_pos, F.h_pos, F.h_lt_half, coefficients_smooth, stressZeroCore]
theorem residual_identity z :
    navierStokesResidual (velocity H v upper B) (pressure H v upper B) z.1 z.2 =
      stressForce H v upper B z + error H v upper B z :=
  eq_add_of_sub_eq' rfl
theorem axis_tendsto :
    Tendsto (fun t ↦ ‖velocity H v upper B (t, 0)‖) (𝓝[<] 1) atTop := by
  rcases F.h_pos with hh
  rcases F.h_lt_half with hh1
  have h0 : 0 < (coefficients H v).axial 0 _ := W.axis.small.j_pos.trans_eq $ symm $ by
    simpa [NaturalAxisData.U, coefficients] using (modulated_zero_fields H v le_rfl $ by simp).2.1.trans $
      (v.fields_outside _ $ notMem_Ioo_of_le $
        (nominalInner_pos W).le.trans v.finiteModification.inner).2.trans $
      (W.controls.extended_seed_fields W.heatCoeff W.separated Xi_pos.le).2.trans $
      (W.controls.seed_initial $ by positivity [W.scale_pos]).trans $
      W.axis.natural.profile.family.natural.U_axis 0 $ original_interval_interior $ by simp
  apply (((tendsto_rpow_neg_nhdsGT_zero $ neg_neg_of_pos $ add_pos one_half_pos hh).comp $ sub_self (1:ℝ) ▸ map_subLeft_nhdsLT.le).atTop_mul_const h0).congr'
  apply eventually_nhdsWithin_of_forall
  intro t ht
  beta_reduce
  rcases sub_pos.mpr ht.out with h1
  unfold velocity baseVelocity
  rw [(stream_df _ hh hh1 _ _ ht 0).elim (velocity_on_axis · · rfl rfl), norm_smul, streamFactor, physicalProfile, show physicalChart _ _ = (1 - t, 0, 0) from Prod.ext (eq_coordinateQ _ _
              h1 h1 _).symm $ Prod.ext (zero_div _) $ zero_div _,
            slowSum_eq_leading_of_positive_zero]
  simp [*, A, bundleComponent, coefficientBundle, average_at_axis, coordinateVector, abs_of_pos, rpow_pos_of_pos]
  rcases nominalLocalBase H v.finiteModification ld.after_initial with ⟨L, -⟩
  intro n hn
  exact (average_at_axis _ _).trans $ (extendedCoefficient_eq _ _ n 1 le_rfl $ by norm_num).trans $
    (profiles_x_inner_axial L hn le_rfl L.inner_pos).trans $ by simp [profile, LocalHierarchy.zero_axis _ n hn 1 0 $ by
    simpa using L.parameter_embedding 0 $ v.finiteModification.contains $ by simp]
  linarith
  linarith
  simp [forwardScalar, timeShift]
  apply scales_strictMono
  apply coefficients_smooth
include ht hX
theorem stressForce_exterior_germ :
    stressForce H v upper B =ᶠ[𝓝 z] fun _ ↦ 0 :=
  have hU := isOpen_physicalDomain F.h_pos F.h_lt_half $ isOpen_lt continuous_const continuous_fst
  eventually_of_mem ((hU.preimage contDiff_profilePoint.continuous_zero).mem_nhds
    ⟨ht, hX⟩) fun _ hy ↦ stressForce_zero_of_profile_germs $ eventually_of_mem (hU.mem_nhds hy) fun _ hp ↦
    (forall_and.1 (modulated_stress_zero_right H v · hp.2.le (physicalChart_inner_mem F.h_pos F.h_lt_half hp.1 ⟨le_rfl, le_rfl⟩).2)).imp
    (physicalProfile_zero_of_all _ _ _) $ physicalProfile_zero_of_all _ _ _
end
structure ProfileData where
  outgoing : OutgoingProfile.Profile
  nominal : Witness outgoing
  certificate : Certificate nominal
  loop : LoopData nominal
  modulation : Witness loop
  fullTrueCone : FullTrueCone modulation
def actualProfile : ProfileData := Classical.choice $ by
    obtain ⟨F, W, H⟩ := exists_nominal_cone
    obtain ⟨ld, v, hc⟩ := exists_of_certificate W H
    exact ⟨⟨F, W, H, ld, v, hc⟩⟩
end FinalSlowBase
-- === NavierStokes.GlobalBaseError ===
namespace GlobalBaseError
open FinalSlowBase ModulatedProfileAssembly AxisymmetricFields PhysicalCoordinateBounds intervalIntegral PhysicalWaveSum TerminalStress TerminalPressure AxisymmetricResidual ModulatedExterior SimilarityProfile
variable {h : ℝ} {F : OutgoingProfile.Profile} {l : Filter SpaceTime} (hh : 0 < h) (hh1 : h < 1 / 2)
theorem error_jetRate {W : NominalProfile.Witness F} (H : Certificate W) {ld} (v : Witness ld) {upper} B (hupper : nominalExteriorRadius W ≤ upper) {K} (hK : IsCompact K) (hcarrier : ∀ᶠ z in l, z ∈ K) (ht : ∀ᶠ z in l, z.1 < 1) (hq : Tendsto (fun z ↦ (cartesianChart F.h z).1) l $ 𝓝 0) m {r} (hr : 0 ≤ r) :
    JetRate l (fun z ↦ (cartesianChart F.h z).1)
      (error H v upper B) m r := by
  rcases F.h_pos with hh
  rcases F.h_lt_half with hh1
  obtain ⟨C, hC, hb⟩ := open ConstructedSlowBase GlobalSlowProfiles SlowResidualMatching SlowExpansionResidual in repaired_jetRate _ _ _ _ hh hh1
    (l := l ⊓ 𝓟 {z | _ ∈ Icc 0 (boxRadius W upper)}) ⟨K, hK, mem_inf_of_left hcarrier, mem_inf_of_left ht,
    mem_inf_of_right $ mem_principal_self _, tendsto_inf_left hq⟩
    (scales_admissible ..) rfl (by
    intro n p hX heta0
    rcases v.finiteModification.contains $ abs_le.1 heta0 with heta
    cases n
    · simp [pressureCoefficient, SlowExpansionResidual.convolution, asSlowProfiles, ofBeta, profiles_zero]
      erw [baseFields_phi hX.le, (partialX_congr_germ _).eq_of_nhds]
      · field_simp [W.axis.normalization_pos.ne']
        exact sub_eq_zero_of_eq $ v.profiles.radialPartial_pressure $ v.finiteModification.halfPlane _ hX.le _ heta
      filter_upwards [continuous_fst.continuousAt $ Ioi_mem_nhds hX] with y hy using baseFields_pressure hy.le
    exact profiles_pressureCoefficient _ (by omega) hX heta) m hr
  use C, hC
  filter_upwards [ht, eventually_inf_principal.mp hb] with z htz hbz
  refine (le_or_gt _ _).elim (hbz ⟨div_nonneg (radialEnergy_nonneg _) (physicalChart_positive hh hh1 htz).le, ·⟩) (max_lt_iff.1 · |>.elim fun h1 h2 ↦ ?_)
  rw [((_ : GermEq z _ 0).iteratedFDeriv ℝ m).self_of_nhds]
  · simp
    positivity [physicalQ_pos hh hh1 htz]
  filter_upwards [Eventually.eventually_nhds $ ((isOpen_physicalDomain hh hh1 $ isOpen_lt continuous_const continuous_fst).preimage contDiff_profilePoint.continuous_zero).mem_nhds
    ⟨htz, hupper.trans_lt h1⟩, stressForce_exterior_germ H v upper B htz h2] with y hnear hforce
  · let K := nominalHeatNormalization W
    rcases scales_strictMono H v upper B with ha
    choose ht hs using hnear.self_of_nhds
    replace hs := (div_pos_iff_of_pos_right $ q_pos hh hh1 ht).mp $ (nominalExteriorRadius_pos W).trans hs
    have hc : SmAt (heatCoefficient K F.h) _ :=
      ((physicalHeat_contDiffAt K (by linarith) ht hs).mul contDiffAt_const).div (by fun_prop (disch := positivity)) $ by positivity
    rcases (canonicalPressure_contDiffAt (Y := 0) K hh hh1 ht hs contDiff_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (by simp)).diffAt with hP
    refine (sub_eq_self.2 hforce).trans $ (residual_congr (hnear.mono fun ⟨t, x⟩ hz ↦ ?_) $ hnear.mono fun _ hz ↦ (realized_heat_readouts H v ha hz).2.2).trans $ (pureSwirl_navierStokesResidual (hc.of_le $ nat_le_infty 2) hP).trans ?_
    · have he := eventually_of_mem ((isOpen_physicalDomain hh hh1 $ isOpen_lt continuous_const continuous_fst).mem_nhds hz) fun _ hy ↦ (realized_heat_readouts H v ha hy).1
      simp [K, FinalSlowBase.coefficients, (realized_heat_readouts H v ha hz).2.1, AxisymmetricResidual.velocity, componentX, componentY, lift, baseVelocity, (stream_df ha hh hh1 (modulated_smooth H v) _ (t := t) hz.1 x).elim $ velocity_from_potential_at _]
      simp [he.self_of_nhds, partialS, partialZ, EventuallyEq.fderiv_eq he]
    generalize profilePoint _ _ = p at *
    have dz_zero f (he : ∀ p z, f (p.1, p.2.1, z) = f p := by
        intros
        rfl) :
        partialZ f = 0 := by
      funext p
      by_cases hf : DfAt f p
      · exact (hf.hasFDerivAt.comp_hasDerivAt _ $ (hasDerivAt_const ..).prodMk
          $ (hasDerivAt_const ..).prodMk $ hasDerivAt_id _).deriv.symm.trans $ by simp [comp_def, he]
      simp [partialZ, fderiv_zero_of_not_differentiableAt hf]
    rcases swirlCoefficient_leading_residual K (z := p.2.2) hh hh1 ht (sqrt_pos.2 $ mul_pos two_pos hs) $ contDiffAt_const (c := 1) with hd
    simp [radiusPoint, hs.le, hs.ne', mul_pow, leadingResidual, timeResidual, radialViscous, viscousResidual, radialFlattening, radialSlice.eq_unfold, flattening] at hd
    rcases swirlCoefficient_sq_integrable K hh ht hs continuous_const fun _ ↦ ⟨zero_le_one, le_rfl⟩ with hi
    rw [(uniqueDiffWithinAt_Ici _).eq_deriv _ (radial_slice_hasDerivAt hP).hasDerivWithinAt $ ((integral_hasDerivWithinAt_right .refl ⟨_, self_mem_nhdsWithin, hi.1⟩ ((radial_slice_hasDerivAt hc.diffAt).continuousAt.pow 2).continuousWithinAt).add_const $ heatPressure K F.h p).congr_of_mem (fun x hx ↦ by simp [heatPressure, canonicalPressure, heatCoefficient, ← sub_eq_add_neg, ← integral_Ioi_sub_Ioi hi hx]) self_mem_Ici, dz_zero _, residualCoefficient,
      dz_zero $ heatCoefficient K _]
    simp [pack, dz_zero, heatCoefficient, hd]
def originPast : Filter SpaceTime :=
  𝓝[SpacetimeEndpoint.openPast 1] (1, (0 : Space))
theorem originPast_before : ∀ᶠ z in originPast, z.1 < 1 :=
  eventually_nhdsWithin_of_forall fun _ ↦ And.left
include hh hh1
theorem originPast_q_tendsto_zero :
    Tendsto (fun z ↦ (cartesianChart h z).1) originPast $ 𝓝 0 := by
  refine tendsto_order.2 ⟨fun b hb ↦ originPast_before.mono fun _ ↦ lt_trans hb ∘ physicalQ_pos hh hh1, fun b hb ↦ ?_⟩
  filter_upwards [originPast_before, (by fun_prop : Continuous fun z : SpaceTime ↦ 1 - z.1 + z.2 2 ^ 2 * b ^ (2 * h)).continuousWithinAt.eventually_lt_const $ by simpa using hb]
  intros
  apply coordinateQ_lt_of_forward_lt
  all_goals simp_all [forwardScalar, timeShift, profilePoint]
  all_goals linarith
end GlobalBaseError
namespace TailGaugePotential
open AxisymmetricFields
abbrev Point := ProfilePoint
def radialAnchor (p : Point) : Point := (p.1, (1, p.2.2))
theorem radialAnchor_contDiff {n} : ContDiff ℝ n radialAnchor := by
  unfold radialAnchor
  fun_prop

def potential (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients) : VelocityField :=
  let K := swirlPotential a h C d
  AxisymmetricFields.potential (streamFactor a h C d) (K - K ∘ radialAnchor)

end TailGaugePotential
-- === NavierStokes.SlowBaseEndpoint ===
namespace SlowBaseEndpoint
section
open AxisymmetricFields FinalSlowBase EndpointCoordinates JointResidualLimits
variable {F : OutgoingProfile.Profile} {z : SpaceTime} {x : Space}
section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem profileExtension_smoothOn {a} (ha : StrictMono a) {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) {f : ℕ → Inner → V}
    (hf : ∀ j, Sm $ f j) b : SmOn (physicalProfile a h b f) (domain h) :=
  fun p hp ↦
    have hc := physicalChart_smoothAt_of_stable hh hh1 hp
    have hq := (PositiveRepresentatives.stableInverse_spec hp).1.1
    ((hc.fst.rpow_const_of_ne hq.ne').smul $ (slowSum_smoothAt ha hf h hq).comp p hc).contDiffWithinAt
end
theorem radialEnergy_pos_of_nonzero_of_axial_zero (hx : x ≠ 0) (hz : x 2 = 0) :
    0 < radialEnergy x := by
  contrapose! hx
  unfold radialEnergy at hx
  ext i
  fin_cases i
  all_goals simp
  all_goals nlinarith

def finalPressureNonzeroAxial {W : NominalProfile.Witness F} (H : Certificate W) {ld} (v : ModulatedProfileAssembly.Witness ld) upper B {x}
    (hx : x 2 ≠ 0) :
    OneSidedExtension (pressure H v upper B) x :=
  ⟨_, cartesianDomain F.h, cartesianDomain_open _, cartesian_endpoint_mem F.h_lt_half hx,
    (profileExtension_smoothOn (scales_strictMono H v upper B) F.h_pos F.h_lt_half
      (bundleComponent_smooth (coefficients_smooth H v) W.norm 2) (-2 * CoordinateAlgebra.A F.h)).comp
        contDiff_profilePoint.contDiffOn fun _ ↦ id,
    fun _ _ ↦ rfl⟩
end
end SlowBaseEndpoint
-- === NavierStokes.TailGaugePotential ===
open ModulatedExterior
namespace TailGaugePotential
open HeatProfileExtension ProfileHistories AxisymmetricFields FinalSlowBase
open CoordinateAlgebra (A)
section
variable {F} {W : NominalProfile.Witness F} (H : Certificate W) {ld : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ)
def finalPotential :=
  potential (scales H v upper B) F.h W.norm $ coefficients H v
theorem finalPotential_smooth :
    SmOn (finalPotential H v upper B) past :=
  have hs i := physicalProfile_smoothOn (scales_strictMono ..) F.h_pos F.h_lt_half
    $ bundleComponent_smooth (coefficients_smooth H v) W.norm i
  let h := hs 1 _
  contDiffOn_potential (hs 0 _) $ h.sub $ h.comp radialAnchor_contDiff.contDiffOn fun _ ↦ id
open AxisymmetricResidual in
theorem finalPotential_sameCurl {w} (ht : w.1 < 1) :
    spatialCurl (finalPotential H v upper B) w = velocity H v upper B w := by
  choose hH hK using stream_df (scales_strictMono ..) F.h_pos F.h_lt_half (coefficients_smooth H v) _ ht _
  obtain hN := hK.sub $ (physicalProfile_smoothAt (scales_strictMono ..) F.h_pos F.h_lt_half
      (bundleComponent_smooth (coefficients_smooth H v) _ 1) _ ht).diffAt.comp _ radialAnchor_contDiff.contDiffAt.diffAt
  refine (velocity_from_potential_at _ hH hN).trans $ .trans ?_ (velocity_from_potential_at _ hH hK).symm
  unfold AxisymmetricResidual.velocity componentX componentY lift
  simp_rw [(radial_slice_hasDerivAt hN).unique
    $ (radial_slice_hasDerivAt hK).sub_const $ swirlPotential _ _ _ _ $ radialAnchor _]
open JointResidualLimits SlowBaseEndpoint EndpointCoordinates SpacetimeGluing TerminalPressure RadialHeatProfile intervalIntegral SmoothParameterIntegral PhysicalWaveSum SimilarityProfile in
/-- The potential and pressure use the same heat exterior near a radial endpoint. -/
private theorem endpoint_extensions {x} (hx : x ≠ 0) :
    Nonempty (OneSidedExtension (finalPotential H v upper B) x) ∧
    Nonempty (OneSidedExtension (pressure H v upper B) x) := by
  rcases scales_strictMono H v upper B with ha
  rcases bundleComponent_smooth (coefficients_smooth H v) W.norm with hd
  rcases F.h_pos with hh
  rcases F.h_lt_half with hh1
  by_cases hz : x 2 = 0
  · have hR := nominalExteriorRadius_pos W
    let U := {w : ℝ × _ | 0 < radialEnergy w.2 ∧
      1 - w.1 < forwardScalar (2 * F.h) (w.2 2) (min 1 (radialEnergy w.2) / nominalExteriorRadius W)}
    have hU : IsOpen U := by
      unfold U forwardScalar radialEnergy
      apply_rules [IsOpen.and, isOpen_lt] <;> fun_prop (disch := positivity)
    have hxU : (1, x) ∈ U := by simp [U, forwardScalar, hz, radialEnergy_pos_of_nonzero_of_axial_zero hx hz]; positivity
    let heat t r := -(nominalHeatNormalization W * (r ^ spatialExponent (1 + F.h) *
      scaledProfile (1 + F.h) r (1 - t)) * 1 / sqrt (2 * r))
    have heatSmooth {p} (hs : 0 < Prod.snd p) : SmAt ↿heat p := by
      have := extension_contDiff $ lt_add_of_pos_right 1 hh
      unfold SmAt heat scaledProfile
      fun_prop (disch := positivity)
    have hf := (heatPressureFactor_contDiffOn hh).comp contDiffOn_fst.neg (s := past (X := ℝ) 0)
      $ by simp [MapsTo]
    refine ⟨⟨⟨_, U, hU, hxU,
      (contDiffOn_intervalIntegral_of_smoothAt
            (F := fun (w : SpaceTime) t ↦ let c := radialEnergy w.2 - 1; c * heat w.1 (c * t + 1)) hU zero_le_one
            fun w hw t ht ↦ ContDiffAt.mul (by unfold radialEnergy; fun_prop) $ (heatSmooth $ by nlinarith [mul_nonneg ht.1 hw.1.le, ht.2, hw.1]).comp₂ contDiffAt_fst.fst $ by unfold radialEnergy; fun_prop).smul_const $ coordinateVector 2, ?_⟩⟩,
      ⟨⟨fun w ↦ -nominalHeatNormalization W ^ 2 / 2 * radialEnergy w.2 ^ (-2 * amplitudeExponent F.h) *
          smoothExtension hf ((w.1 - 1) / radialEnergy w.2, 0), U, hU, hxU,
        by
          have := smoothExtension_contDiff hf
          unfold SmOn radialEnergy
          fun_prop (disch := exact fun x hx ↦ hx.1.ne'), ?_⟩⟩⟩
    all_goals
      rintro w ⟨⟨hE, hF⟩, ht, -⟩
      rcases lt_min zero_lt_one hE with h1
      have hseg {r} (hr : _ ≤ r) : exteriorDomain _ _ (w.1, r, w.2 2) := ⟨ht,
        (lt_div_comm₀ (physicalQ_pos hh hh1 ht) hR).1 $
          (coordinateQ_lt_of_forward_lt (by linarith) (by linarith)
            (by positivity) (sub_pos.2 ht) hF).trans_le $
            div_le_div_of_nonneg_right hr hR.le⟩
      rcases realized_heat_readouts H v ha $ hseg inf_le_right with hp
    · simp [finalPotential, potential, AxisymmetricFields.potential, FinalSlowBase.coefficients, hp.1, profilePoint]
      congr 1
      exact integral_eq_sub_of_hasDerivAt
        (f := _ ∘ (w.1, ·, w.2 2))
        (fun r hr ↦ by
          rcases hseg hr.1 with he
          unfold heat
          rw [scaledProfile_eq_profile (h1.trans_le hr.1) $ sub_nonneg.2 $ le_of_lt ht]
          exact (radial_slice_hasDerivAt $ (physicalProfile_smoothAt
            ha hh hh1 (hd 1) _ he.1).diffAt).congr_deriv (realized_heat_readouts H v ha he).2.1)
        $ ContinuousOn.intervalIntegrable fun r hr ↦
          (heatSmooth $ h1.trans_le hr.1).continuousAt.comp₂_continuousWithinAt continuousWithinAt_const continuousWithinAt_id
    refine .trans ?_ (hp.2.2.trans $ canonicalPressure_eq _ (q_pos hh hh1 ht) hE).symm
    simp [smoothExtension_eqOn_past hf (mk_mem_prod
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 $ le_of_lt ht) hE.le) trivial), ← neg_div, heatIntegral, heatPressureFactor, pressureCoordinates]
  have hs c k := profileExtension_smoothOn ha hh hh1 (hd k) $ c / 2 - A F.h
  rcases hs 1 1 with hK
  refine ⟨⟨⟨_, _, cartesianDomain_open _,
    cartesian_endpoint_mem hh1 hz,
    potentialFromScalars_smooth
      ((hs 0 0).comp contDiff_profilePoint.contDiffOn fun _ ↦ id)
      $ (hK.sub $ hK.comp radialAnchor_contDiff.contDiffOn fun _ ↦ id).comp
        contDiff_profilePoint.contDiffOn fun _ ↦ id,
    fun w hw ↦ ?_⟩⟩, ⟨finalPressureNonzeroAxial H v upper B hz⟩⟩
  simp [potentialFromScalars, profilePoint, radialAnchor, finalPotential, potential, potential_eq_scalars, streamFactor, swirlPotential, SlowBorelBase.physicalProfile]

theorem finalPotential_awayExtensions :
    JointResidualLimits.AwayExtensions $ finalPotential H v upper B :=
  fun _ ↦ And.left ∘ endpoint_extensions H v upper B
end
end TailGaugePotential
namespace SlowBaseEndpoint
open TailGaugePotential FinalSlowBase JointResidualLimits in
theorem final_pressure_awayExtensions {F} {W : NominalProfile.Witness F}
    (H : Certificate W) {ld} (v : ModulatedProfileAssembly.Witness ld) upper B :
    AwayExtensions (pressure H v upper B) :=
  fun _ ↦ And.right ∘ endpoint_extensions H v upper B
end SlowBaseEndpoint
-- === NavierStokes.AnnularEndpoint ===
open PhysicalGraphBounds
namespace AnnularEndpoint
open PhysicalWaveSum SpacetimeEndpoint
def radius (w : SpaceTime) :=
  PolarCharts.radius $ radialProjection w
theorem radius_continuous : Continuous radius :=
  PolarCharts.radius_continuous.comp radialProjection.continuous
variable {x : Space}
theorem physicalQ_tendsto_zero {h} (hh : 0 < h) (hh1 : h < 1 / 2) (hz : x 2 = 0) :
    Tendsto (physicalQ h) (𝓝[openPast 1] (1, x)) $ 𝓝 0 :=
  ((GlobalBaseError.originPast_q_tendsto_zero hh hh1).comp $ tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_nhdsWithin_of_tendsto_nhds $ (continuous_id.prodMap $ continuous_sub_right x).tendsto' _ _ $ by simp)
    self_mem_nhdsWithin).congr fun w ↦ by simp [physicalQ, cartesianChart, SimilarityProfile.q, AxisymmetricFields.profilePoint, hz]
end AnnularEndpoint
namespace DirectAngularDiagonal
open AxisymmetricFields AxisymmetricResidual
abbrev _root_.NavierStokes.PhysicalMeanJetBounds.angularVector (y : Plane) :=
  PhysicalPolarChart.rotationMap y (coordinateVector 1)
abbrev Coefficient := SlowPoint → ℝ
section
variable (w)
def radius :=
  PolarCharts.radius $ radialProjection w
def cylPoint : SlowPoint := (radius w, w.1, w.2 2)
end
section
variable (b : Coefficient)
def rate (p : ProfilePoint) :=
  b (sqrt (2 * p.2.1), p.1, p.2.2) / sqrt (2 * p.2.1)
def angularField w :=
  b (cylPoint w) • PhysicalMeanJetBounds.angularVector (radialProjection w)
end
def rotationField (F : Profile) (w : SpaceTime) :=
  pack (-w.2 1 * F (profilePoint w.1 w.2))
    (w.2 0 * F (profilePoint w.1 w.2)) 0
end DirectAngularDiagonal
-- === NavierStokes.MixedDiagonalExtensions ===
open EndpointCoordinates
namespace MixedDiagonalExtensions
open PhysicalWaveSum
open JointResidualLimits (OneSidedExtension)
open AnnularEndpoint (physicalQ_tendsto_zero radius radius_continuous)
open SpacetimeEndpoint (openPast)
variable {x : Space} {V} [NormedAddCommGroup V] [NormedSpace ℝ V] {h C qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : 0 < qbig)
theorem extension_of_eventuallyEq {f g : SpaceTime → V}
    (hfg : f =ᶠ[𝓝[openPast 1] (1, x)] g)
    (e : OneSidedExtension g x) : Nonempty $ OneSidedExtension f x :=
  let ⟨_, hU, hxU, he⟩ := mem_nhdsWithin.mp hfg
  ⟨⟨_, _, e.isOpen.inter hU, ⟨e.mem, hxU⟩, e.smooth.mono inter_subset_left,
    fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ he ⟨h2, h3⟩ ▸ e.agrees ⟨h1, h3⟩⟩⟩
theorem extension_of_eventually_zero {f : SpaceTime → V}
    (hf : f =ᶠ[𝓝[openPast 1] (1, x)] fun _ ↦ 0) :
    Nonempty (OneSidedExtension f x) :=
  extension_of_eventuallyEq hf
    ⟨0, univ, isOpen_univ, trivial, contDiffOn_const, eqOn_refl _ _⟩
include hh hh1 in
theorem physicalQ_tendsto_endpoint
 (hx : x 2 ≠ 0) :
    Tendsto (physicalQ h)
      (𝓝[openPast 1] (1, x))
      $ 𝓝 $ endpointRoot (2 * h) $ x 2 := by
  have hq : (cartesianChart h (1, x)).1 = endpointRoot (2 * h) (x 2) := by
    change (PositiveRepresentatives.stableInverse (2 * h) (1 - 1, x 2)).1 = _
    obtain ⟨hs, he⟩ := endpointRoot_spec (a := 2 * h) (by linarith) hx
    rw [sub_self, ← he, PositiveRepresentatives.stableInverse_forwardMap (by positivity) (by linarith) hs]
  rw [← hq]
  exact (cartesianExtension_smoothAt hh hh1 $ cartesian_endpoint_mem hh1 hx).fst.continuousAt.continuousWithinAt
def SublevelShrinkingSupport (h C qbig : ℝ) (f : SpaceTime → V) :=
  ∀ w, w.1 < 1 → physicalQ h w < qbig → f w ≠ 0 →
    radius w ≤ C * sqrt (physicalQ h w)
omit [NormedSpace ℝ V] in
theorem eventually_zero_of_shrinking_support {h C qbig : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : 0 < qbig)
    (hx : x ≠ 0) (hz : x 2 = 0) :
    ∀ᶠ w in 𝓝[openPast 1] (1, x), ∀ f : SpaceTime → V,
      SublevelShrinkingSupport h C qbig f → f w = 0 := by
  rcases physicalQ_tendsto_zero hh hh1 hz with hq
  filter_upwards [(hq.sqrt.const_mul C).eventually_lt radius_continuous.continuousWithinAt $ by simpa [radius, PolarCharts.radius, AxisymmetricFields.radialEnergy, radialProjection] using SlowBaseEndpoint.radialEnergy_pos_of_nonzero_of_axial_zero hx hz,
    self_mem_nhdsWithin, hq.eventually_lt_const hqbig]
  grind [SublevelShrinkingSupport, openPast]

theorem extension_prod {W} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : SpaceTime → V} {g : SpaceTime → W}
    (hf : Nonempty $ OneSidedExtension f x) (hg : Nonempty $ OneSidedExtension g x) :
    Nonempty (OneSidedExtension (fun z ↦ (f z, g z)) x) :=
  (hf.map2 · hg) fun ef eg ↦ ⟨_, _,
    ef.isOpen.inter eg.isOpen, ⟨ef.mem, eg.mem⟩,
    (ef.smooth.mono inter_subset_left).prodMk $ eg.smooth.mono inter_subset_right,
    fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ ef.agrees ⟨h1, h3⟩ ▸ eg.agrees ⟨h2, h3⟩ ▸ rfl⟩

end MixedDiagonalExtensions
-- === NavierStokes.MixedPeriodicAssembly ===
open PeriodicLocalization PeriodicResidualLimits SpatialLocalization
namespace MixedPeriodicAssembly

variable {z : SpaceTime}
section
variable (A v : VelocityField)
def velocity :=
  fun z ↦ spatialCurl A z + v z
def cutVelocity :=
  fun z ↦ SpatialLocalization.cutVelocity A z + cutPotential v z
def periodicVelocity :=
  fun z ↦ SpatialLocalization.periodicVelocity A z +
    periodize (cutPotential v) z
def cutResidual (p : PressureField) : VelocityField :=
  fun z ↦ navierStokesResidual (cutVelocity A v)
    (cutPressure p) z.1 z.2
theorem periodicVelocity_eventuallyEq_cut
    (hz : z.2 ∈ innerCube (1 / 4)) :
    periodicVelocity A v =ᶠ[𝓝 z] cutVelocity A v := by
  apply_rules [periodize_eventuallyEq, cutField_supported, spatialCurl_eventuallyEq, EventuallyEq.add]
end
end MixedPeriodicAssembly
namespace MixedDiagonalResidual
open Nat CutStageEstimates PhysicalWaveSum DiagonalScale
open SpacetimeEndpoint (openPast)

def velocityLoss (LA LB : Nseq) m := max (LA $ m + 1) $ LB m

open StageBundle
section
variable (f : Field)
abbrev velocity := MixedPeriodicAssembly.velocity (potential ∘ f) $ direct ∘ f
abbrev residual : VelocityField :=
  fun z ↦ navierStokesResidual (velocity f) (pressure ∘ f) z.1 z.2
end

theorem smooth_velocity {U} (hU : IsOpen U) {f} (hf : SmOn f U) :
    SmOn (velocity f) U :=
  .add (fun _ hw ↦ (contDiffAt_spatialCurl ((hf.continuousLinearMap_comp potential).contDiffAt_open hU hw) le_rfl).contDiffWithinAt) $ by fun_prop

/-- Outside the support of the increments, the sum is locally just the first stage. -/
theorem potentialSum_exterior {U} (hU : IsOpen U)
    {a} {q} {S : ℕ → Field} {w}
    (hw : w ∈ U) (hq : ContinuousAt q w) (hcut : |a 0 * q w| < 1 / 2)
    (hzero : ∀ j > 0, EqOn (S j) 0 U) :
    GermEq w (potentialSum a q S) (S 0) := by
  filter_upwards [hU.mem_nhds hw, (scaledCutoff_eventually_one hcut).comp_tendsto hq]
  simp_all [potentialSum, tsum_eq_single 0, cutStage, EqOn, pos_iff_ne_zero]

private abbrev originPast := 𝓝[openPast 1] (1, (0 : Space))

/-- A cutoff schedule with a smooth field sum and a flat residual at the endpoint. -/
def ResidualVanishingSchedule (h qbig : ℝ) (S : ℕ → Field) :=
  ∃ a : ℕ → ℕ, (∀ j, 0 < a j) ∧ StrictMono a ∧ (∀ j, 1 / (a j : ℝ) < qbig) ∧
    SmOn (potentialSum (fun j ↦ (a j : ℝ)) (physicalQ h) S) preterminal ∧
    JointResidualLimits.VanishingJointJets (residual $ potentialSum (fun j ↦ (a j : ℝ)) (physicalQ h) S)

theorem exists_physical_schedule_residual_zero {h qbig} {S : ℕ → Field} {g L Lbg Lres : Nseq}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : 0 < qbig)
    (hS : ∀ j, SmOn (S j) (physicalSublevel h qbig))
    (hraw : ∀ j, 1 ≤ j → FieldControl h qbig (S j) (g j - L ·))
    (hg0 : 0 ≤ g 0) (hg : ∀ j, 1 ≤ j → 0 < g j)
    (hgmono : Monotone g) (hgtop : Tendsto g atTop atTop)
    {E : Set SpaceTime} (hE : IsOpen E)
    (hzero : ∀ j > 0, EqOn (S j) 0 (physicalSublevel h qbig ∩ E))
    (hbg : ∀ J m, JetRate (originPast ⊓ 𝓟 Eᶜ) (physicalQ h)
      (velocity $ uncutPrefix S $ J + 1) m (-Lbg m))
    (hres : ∀ J m, JetRate originPast (physicalQ h)
      (residual $ uncutPrefix S $ J + 1) m (g J - Lres m)) :
    ResidualVanishingSchedule h qbig S := open JetBounds JetContext ResidualStability Prod SimilarityProfile Finset PhysicalCoordinateBounds in by
  let q := PhysicalWaveSum.physicalQ h
  rcases physicalSublevel_open hh hh1 qbig with hU
  have hQ {w} := @physicalQ_smoothAt w _ hh hh1
  let proj : LinR SpaceTime SlowPoint := .prod (.fst ..) $
    .prod 0 $ coordinateProjection 2
  choose B _ hb using (physical_homogeneous_derivative_bound (b := 1) (mul_pos two_pos hh) (by linarith) 0 0 · contDiffOn_fst
      $ by simp)
  choose n hn using exists_nat_one_div_lt hqbig
  choose! K _ _ hb using fun j hj m ↦
    ((((hraw j hj).reindex snd).on_patch fun i ↦ {w | 0 < physicalQ h w ∧ physicalQ h w ≤ 1 ∧ 0 ≤ i.1 ∧ i.1 * q w ≤ 1}).bilinear (WeightedJets.of_order (fun _ ↦ dite_le_one And.right fun _ ↦ le_rfl)
          mono_cast (fun _ _ _ ↦ zero_le_one)
          (fun i x hx ↦ (scaledCutoff_contDiff i.1).comp_contDiffAt x $ hQ hx.1.1) fun m ↦ by
        choose A hA hA' using compact_jet_bound isOpen_univ cutoff_contDiff.contDiffOn isCompact_Icc (subset_univ _) m
        choose D hD hD' using finite_prefix_ub (fun k ↦ B k * ‖proj‖ ^ k) 1 m
        exists m ! * A * D ^ m, by positivity, 0
        rintro ⟨a, y⟩ x ⟨hx, rfl, hqx, hx1, ha, hax⟩
        rcases hQ hx.1 with hqx'
        simp [on_patch, reindex, *]
        exact (comp_jet_bound_at (B := D / physicalQ h x) (hqx'.const_smul a) cutoff_contDiff.contDiffAt
          (hA' _ ⟨by positivity, hax⟩)
          fun k hk hkm ↦ (norm_const_smul_jet hqx' a k).trans_le $ (mul_le_mul (by rwa [norm_of_nonneg ha, le_div_iff₀ hqx]) (((linear_jet_bound_at proj $ q_smoothAt hh hh1 hx.1).trans $ by rw [mul_right_comm]; gcongr; exact hb k _ hx.1 hx1 $ by simp [proj, physicalX, xCoord, timeShift]).trans $ mul_le_mul_of_nonneg_right ((hD' k hkm).trans $ le_self_pow₀ hD (n := k) $ by omega) $ rpow_nonneg hqx.le $ 1 - k) (norm_nonneg _) $ div_nonneg zero_le_one hqx.le).trans_eq $ by simp [rpow_sub hqx, div_pow]; field_simp).trans_eq $ by ring)
      $ .flip $ .lsmul ℝ ℝ).bounds m
  choose a hal hap _ ham hd using exists_diagonal_scales K g hg $ n + 1
  let ar j := (a j : ℝ)
  have off {w j} (hw : w ∈ preterminal) (ha : ¬ar j * q w ≤ 1) : cutStage ar q S j =ᶠ[𝓝 w] 0 :=
    ((scaledCutoff_eventually_zero $ by grind).comp_tendsto
      (hQ hw).continuousAt).mono fun y hy ↦ smul_eq_zero_of_left hy _
  have hrecip j : 1 / (a j : ℝ) < qbig :=
    hn.trans_le' $ by gcongr; exact_mod_cast hal.trans $ ham.monotone $ zero_le j
  have hs : SmOn (potentialSum ar q S) preterminal := fun w hw ↦
    (tsum_jet_identity (eventually_zero_tail (realScales_tendsto ham)
      (hQ hw).continuousAt (physicalQ_pos hh hh1 hw) S) fun j ↦
        if hax : ar j * q w ≤ 1 then ((scaledCutoff_contDiff _).comp_contDiffAt w $ hQ hw).smul $ (hS j).contDiffAt_open hU ⟨hw, (hrecip j).trans_le' $ by rwa [le_div_iff₀' $ by exact_mod_cast hap j]⟩
        else contDiffAt_const.congr_of_eventuallyEq $ off hw hax).1.contDiffWithinAt
  exists a, hap, ham, hrecip, hs
  intro m
  rcases @AnnularEndpoint.physicalQ_tendsto_zero 0 _ hh hh1 rfl with hqzero
  rcases GlobalBaseError.originPast_before.and $ hqzero.eventually_lt_const hqbig with hsub
  rcases (GlobalBaseError.originPast_before.mono fun _ ↦ physicalQ_pos hh hh1).and $ hqzero.eventually_le_const one_pos with hq
  have converges {l} {f : VelocityField} (hl : l ≤ originPast) : JetRate l q f m 1 → Tendsto (jDeriv m f) l (𝓝 0) :=
    fun ⟨C, _, hb⟩ ↦ squeeze_zero_norm' hb $ by simpa using (hqzero.mono_left hl).const_mul C
  choose b hb0 hb' using finite_prefix_ub (fun k ↦ Lbg k ⊔ (L k + k)) 0 $ m + 3
  choose J hJ hgain using ((eventually_ge_atTop m).and $ hgtop.eventually_ge_atTop $ 4 * b + 2 + |Lres m|).exists
  choose C hC hc using (hres J m).weaken hq (s := 1) $ by grind
  set P := uncutPrefix S $ J + 1
  classical
  rw [← E.piecewise_same $ jDeriv m _]
  refine .piecewise (converges inf_le_left ⟨C, hC, eventually_inf_principal.2 $ by
    filter_upwards [hc, hsub, (hqzero.const_mul _).abs.eventually_lt_const (u := 1 / 2) $ by simp] with w hb hw hcw hwe
    rcases hU.inter hE with hUE
    have he : GermEq w (potentialSum ar q S) P := (potentialSum_exterior hUE ⟨hw, hwe⟩
      (hQ hw.1).continuousAt hcw hzero).trans $ eventually_of_mem (hUE.mem_nhds ⟨hw, hwe⟩) fun y hy ↦
      (sum_eq_single_of_mem 0 (by simp) fun j _ hj ↦ hzero j (by omega) hy).symm
    exact ((residual_eventuallyEq ((spatialCurl_eventuallyEq $ he.fun_comp potential).add $ he.fun_comp direct)
      $ he.fun_comp pressure).iteratedFDeriv ℝ m).self_of_nhds ▸ hb⟩) $ converges inf_le_left ?_
  rcases hsub.filter_mono inf_le_left with hlU
  rcases hq.filter_mono inf_le_left with hlq
  rcases hs.mono inter_subset_left with hB
  have hP : SmOn P _ := .sum fun j _ ↦ hS j
  have ht k (hk : k ≤ m + 3 := by omega) :
      JetRate (originPast ⊓ 𝓟 Eᶜ) q
        (potentialSum ar q S - P) k $ 1 + b := .weaken (by
      choose δ hdq hprefix using partialPotential_eventuallyEq_uncut ar q S $ J + 1
      use (1 / 2) ^ J, by positivity
      filter_upwards [hlU, hlq, (hqzero.mono_left inf_le_left).abs.eventually_lt_const $ by simpa] with x hx ⟨hq0, hq1⟩ hs
      rcases hQ hx.1 with hqAt
      exact ((EventuallyEq.rfl.sub $ hprefix x hqAt.continuousAt hs).iteratedFDeriv ℝ k).self_of_nhds ▸
        norm_tsum_sub_prefix_jet_le (eventually_zero_tail (realScales_tendsto ham) hqAt.continuousAt hq0 S)
          (fun j ↦ ((scaledCutoff_contDiff _).comp_contDiffAt x hqAt).smul $ (hS j).contDiffAt_open hU hx)
          _ (hgmono.div_const zero_le_two) (L k + k) _ hq0 hq1 J k fun j hj ↦
            if hax : ar j * q x ≤ 1 then
              (hb j (by omega) k (_, x) x ⟨hx, rfl, hq0, hq1, by positivity, hax⟩ k le_rfl).trans $
                le_of_eq_of_le (by simp [on_patch, reindex, *, mul_assoc, ← rpow_add hq0]; left; ring_nf) $
                mul_le_mul_of_nonneg_right (le_of_abs_le $ hd j (by omega) k (by omega) _ hq0 $
                  by rwa [le_div_iff₀' $ by exact_mod_cast hap j]) $ by positivity
            else ((off hx.1 hax).iteratedFDeriv ℝ k).self_of_nhds ▸ by simp; positivity)
    hlq $ by grind [hgmono $ le_succ J]
  rcases hB.sub hP with hT
  rcases hT.continuousLinearMap_comp pressure with hp
  rcases smooth_velocity hU hP with hv
  rcases (smooth_velocity hU hB).sub hv with hw
  rcases hP.continuousLinearMap_comp pressure with hq'
  rcases contDiffOn_residual hU hv hq' with hs
  convert JetRate.add ⟨C, hC, hc.filter_mono inf_le_left⟩ (residualDifference_jetRate hU hlU hlq hv hw hq' hp m hb0 zero_le_one
    (fun k hk ↦ (hbg J k).weaken hlq $ by grind)
    (fun k hk ↦ ((((ht $ k + 1).clm potential hU hlU hT).spatialCurl hU hlU
        $ hT.continuousLinearMap_comp potential).add ((ht k).clm direct hU hlU hT) hU hlU
        (fun w hw ↦ (contDiffAt_spatialCurl ((hT.continuousLinearMap_comp potential).contDiffAt_open hU hw) le_rfl).contDiffWithinAt) $ hT.continuousLinearMap_comp direct).congr_on hU hlU fun z hz ↦ by
      rcases spatialCurl_sub
        ((hB.contDiffAt_open hU hz).continuousLinearMap_comp potential).diffAt
        ((hP.contDiffAt_open hU hz).continuousLinearMap_comp potential).diffAt with he
      simp [MixedPeriodicAssembly.velocity, comp_def, Pi.sub_def] at he ⊢
      grind)
    fun k hk ↦ (ht k).clm pressure hU hlU hT) hU hlU hs $ (contDiffOn_residual hU (hv.add hw) $ hq'.add hp).sub hs using 2
  simp [residualDifference]
  rfl
end MixedDiagonalResidual
namespace GermCandidateAssembly
open MixedDiagonalExtensions MixedPeriodicAssembly PhysicalWaveSum DirectAngularDiagonal Classical CompactForceDecay
open JointResidualLimits (VanishingJointJets AwayExtensions OneSidedExtension boundaryLimits boundaryLimits_joint)
open SpacetimeEndpoint (openPast contDiffOn_joint_extension extendTrace_of_lt openPast_isOpen unit_periods_joint_extension)
open AxisymmetricResidual (hasFDerivAt_pack pack)
open Finset (range sum_add_distrib sum_congr)
open SpacetimeGluing (smoothExtension smoothExtension_contDiff smoothExtension_eqOn_past smoothExtension_unit_periods smoothExtension_zero_from)

variable {qbig : ℝ}

open StageBundle (potential direct pressure)
open AxisymmetricFields (profilePoint radialEnergy projection)
open SpatialLocalization (cutoffProfile spatialCutoff radialSquare cutPotential cutField_supported periodicPressure periodicPressure_eventuallyEq_cut zero_mem_plateau spatialCutoff_eventually_one plateau_subset_innerCube)

theorem exists_candidate_witness_of_finite_stages {h C : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hqbig : 0 < qbig) {S}
    (schedule : MixedDiagonalResidual.ResidualVanishingSchedule h qbig S)
    (hD : ∀ j, ∃ f, (direct ∘ S j) = rotationField f)
    (hs : ∀ j, j ≠ 0 → SublevelShrinkingSupport h C qbig (S j))
    (he0 : ∀ x, x ≠ 0 → x 2 = 0 → Nonempty (OneSidedExtension (S 0) x))
    (he : ∀ x, x 2 ≠ 0 → endpointRoot (2 * h) (x 2) < qbig →
      ∀ j, Nonempty (OneSidedExtension (S j) x))
    (haxis : ∀ a : Nseq,
      Tendsto (fun t : ℝ ↦ ‖MixedDiagonalResidual.velocity (potentialSum a (physicalQ h) S) (t, 0)‖)
        (𝓝[<] 1) atTop) :
    ∃ ASum BSum : VelocityField, ∃ PSum : PressureField, ∃ forcing : VelocityField,
      CandidateProperties
        (TimeLocalization.activatedVelocity $ periodicVelocity ASum BSum)
        (TimeLocalization.activatedPressure $ periodicPressure PSum) forcing ∧
      AxisBlowup (TimeLocalization.activatedVelocity (periodicVelocity ASum BSum)) := open TimeLocalization Nat Prod PiLp MixedDiagonalResidual SimilarityProfile EvenRadialDescent in by
  choose a hap ham hgap hS hz using schedule
  let ar j : ℝ := a j
  rcases realScales_tendsto ham with hat
  let f := potentialSum ar (physicalQ h) S
  have cs {V} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : LinR StageBundle V) {U g} : SmOn g U → SmOn (cutField $ L ∘ g) U := by
    have : Sm (cutoff ·) := cutoff_contDiff
    unfold cutField spatialCutoff cutoffProfile radialSquare SmOn
    fun_prop
  have inner {x} : representative x ∈ innerCube (1 / 4) := fun i ↦ by
    simp [representative, nearestIndex]
    grind [abs_sub_round]
  have periods {E} [NormedAddCommGroup E] {f : SpaceTime → E} :
      UnitSpatialPeriodsOn univ $ periodize f := fun t _ x i ↦
    ((Equiv.addRight $ Pi.single i 1).tsum_eq _).symm.trans $ by simp [periodize, translate, integerShift, add_smul, sum_add_distrib]
  have hpd {V} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : LinR StageBundle V) :
      SmOn (periodize $ cutField $ L ∘ f) $ openPast 1 := fun z hz ↦
    (((cs L hS).comp (contDiffOn_fst.prodMk $ contDiffOn_snd.sub contDiffOn_const) fun _ ↦ And.left) z hz).congr_of_eventuallyEq_insert $ mem_nhdsWithin_of_mem_nhds $
      ((periodize_eventuallyEq (cutField_supported _) inner).comp_tendsto $ continuousAt_fst.prodMk $ continuousAt_snd.sub continuousAt_const).mono fun w ↦ ((periodic_integerShift periods w.1 _).sub_eq w.2).symm.trans
  let A := potential ∘ f
  let v := direct ∘ f
  let p := pressure ∘ f
  have eCut : AwayExtensions $ cutResidual A v p := fun x hx ↦
    (show Nonempty (OneSidedExtension f x) by
      by_cases hz : x 2 = 0
      · apply extension_of_eventuallyEq _ (he0 x hx hz).some
        filter_upwards [eventually_zero_of_shrinking_support (V := StageBundle) hh hh1 hqbig hx hz,
          (scaledCutoff_eventually_one_at_zero $ ar 0).comp_tendsto $ AnnularEndpoint.physicalQ_tendsto_zero hh hh1 hz] with w hw hc
        exact (tsum_eq_single 0 fun j hj ↦ smul_eq_zero_of_right _ $ hw _ $ hs j hj).trans $ by simp_all
      by_cases hsmall : endpointRoot (2 * h) (x 2) < qbig
      · rcases cartesian_endpoint_mem hh1 hz with hdom
        choose N hN using potentialSum_eventuallyEq_partial (q := physicalQ h) hat
          (cartesianExtension_smoothAt hh hh1 hdom).fst.continuousAt
          (PositiveRepresentatives.stableInverse_spec hdom).1.1 S
        let E j := choice $ he x hz hsmall j
        apply extension_of_eventuallyEq (g := partialPotential ar _ S N) _
          ⟨partialPotential ar _ _ N, _, (cartesianDomain_open h).inter $ isOpen_biInter_finset fun j _ ↦ (E j).isOpen,
          ⟨hdom, mem_biInter fun j _ ↦ (E j).mem⟩, .sum fun j hj ↦
            ((scaledCutoff_contDiff _).comp_contDiffOn
              fun w hw ↦ (cartesianExtension_smoothAt hh hh1 hw.1).fst.contDiffWithinAt).smul $
              (E j).smooth.mono $ inter_subset_right.trans $ iInter₂_subset j hj, fun w hw ↦ sum_congr rfl fun j hj ↦ congrArg _ $ (E j).agrees ⟨iInter₂_subset j hj hw.1.2, hw.2⟩⟩
        exact nhdsWithin_le_nhds hN
      apply extension_of_eventually_zero
      filter_upwards [(physicalQ_tendsto_endpoint hh hh1 hz).eventually $ le_mem_nhds $ (hgap 0).trans_le $ le_of_not_gt hsmall] with w hw
      exact (tsum_congr fun j ↦ smul_eq_zero_of_left (cutoff_zero_of_one_le $ (div_le_iff₀' $ by simp [hap]).1 $
          (one_div_le_one_div_of_le (by simp [hap]) $ cast_le.2 $ ham.monotone j.zero_le).trans hw) _).trans tsum_zero).map fun ⟨_, _, o, m, sm, ag⟩ ↦ ⟨_, _, o, m, contDiffOn_residual o (smooth_velocity o $ cs 1 sm) $ cs pressure sm, fun z hz ↦
      have h : _ =ᶠ[𝓝 z] cutField f := EventuallyEq.rfl.smul $ ag.eventuallyEq_of_mem $ (o.inter $ openPast_isOpen 1).mem_nhds hz
      residual_congr ((spatialCurl_eventuallyEq $ h.fun_comp potential).add $ h.fun_comp direct) $ h.fun_comp pressure⟩
  have cut_eq {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E} : GermEq (1, 0) (cutField f) f :=
    (continuousAt_snd.eventually $ spatialCutoff_eventually_one zero_mem_plateau).mono fun _ h ↦ by simp_all [cutField]
  let R := uncurry $ navierStokesResidual (activatedVelocity $ periodicVelocity A v) $ activatedPressure $ periodicPressure p
  have hper {s} : UnitSpatialPeriodsOn s R := ?_
  have hfp : UnitSpatialPeriodsOn univ fun z ↦ spatialDerivative (periodize $ cutField v) z.1 z.2 := ?_
  have hact {E} [MulAction ℝ E] {f : SpaceTime → E} {x} :
      (fun z ↦ activation z.1 • f z) =ᶠ[𝓝 (1, x)] f :=
    ((continuousAt_const.max continuousAt_fst).eventually $
      timeSwitch_eventually_one $ (le_max_right 0 1).trans_lt' $ by norm_num).mono fun z hz ↦ by simp_all [activation]
  have hR n x : Tendsto (iteratedFDeriv ℝ n R) (𝓝[openPast 1] (1, x)) (𝓝 $ boundaryLimits _ eCut (representative x) n) := by
    rw [← show (fun w ↦ R (w - (0, integerShift _))) = R from funext fun w ↦ by
      simpa [sub_def] using (periodic_integerShift hper w.1 _).sub_eq w.2, iteratedFDeriv_comp_sub']
    exact ((boundaryLimits_joint (fun n ↦ (hz n).congr' $ nhdsWithin_le_nhds $ iteratedFDeriv_eventuallyEq (residual_eventuallyEq ((spatialCurl_eventuallyEq cut_eq).add cut_eq) cut_eq).symm n) eCut n _).congr' (nhdsWithin_le_nhds $ iteratedFDeriv_eventuallyEq (residual_eventuallyEq
      (hact.trans $ periodicVelocity_eventuallyEq_cut A v inner)
      (hact.trans $ periodicPressure_eventuallyEq_cut p inner)).symm n)).comp ((continuousWithinAt_fst.prodMk $ continuousWithinAt_snd.sub continuousWithinAt_const).tendsto_nhdsWithin fun w hw ↦ mk_mem_prod hw.1 $ mem_univ _) |>.congr fun w ↦ by simp [sub_def]; rfl
  have hperiodicA : SmOn (SpatialLocalization.periodicVelocity A) _ :=
    contDiffOn_spatialCurl (hpd potential) le_rfl
  have hsw : Sm activation := contDiff_iff_contDiffAt.2 fun t ↦
    if h : t < 3 / 8 then contDiffAt_const.congr_of_eventuallyEq $ (eventually_le_nhds h).mono @activation_zero
    else (contDiff_const.sub $ scaledCutoff_contDiff _).contDiffAt.congr_of_eventuallyEq $ (eventually_ge_nhds $ by linarith).mono fun _ ↦ congrArg timeSwitch ∘ max_eq_right
  rcases (hsw.comp_contDiffOn contDiffOn_fst).smul $ hperiodicA.add $ hpd direct with hu'
  rcases (hsw.comp_contDiffOn contDiffOn_fst).mul $ hpd pressure with hp'
  rcases contDiffOn_joint_extension (fun _ _ ↦ rfl)
    (fun n z hz ↦ ((contDiffOn_residual (openPast_isOpen 1) hu' hp').contDiffAt (prod_mem_nhds (Iio_mem_nhds hz) univ_mem) |>.iteratedFDeriv_right $ by simp).differentiableAt_one.hasFDerivAt) hR with e1
  refine ⟨A, v, p, _, ⟨hu'.mono $ prod_mono_left Ico_subset_Iio_self, hp'.mono $ prod_mono_left Ico_subset_Iio_self, (smoothExtension_contDiff e1).contDiffOn,
    ?_, ?_, fun t _ ↦ smoothExtension_unit_periods e1 (fun s _ ↦ unit_periods_joint_extension
      (J := ftaylorSeries ℝ R) (fun _ _ ↦ rfl) (hR 0) hper s trivial) t trivial,
    activatedVelocity_zero_initial _, ⟨_, by norm_num, fun _ ↦ smoothExtension_zero_from e1⟩,
    fun t ⟨_, ht⟩ x ↦ by
      have : spatialDivergence (periodicVelocity A) t x = 0 :=
        spatialDivergence_spatialCurl_on (contDiffOn_infty.1 (hpd potential) 2) ht x
      have : spatialDivergence (periodize $ cutField v) t x = 0 := by
          choose g hg using hD
          let ψ p :=
            cutoffProfile (2 * p.2.1, p.2.2) * potentialSum ar (q h) g p
          have he : EqOn (cutField v) (rotationField ψ) preterminal := fun w hw ↦ by
            ext i
            have := (projection i ∘L direct).map_tsum $ summable_cutStage hat (physicalQ_smoothAt hh hh1 hw).continuousAt (physicalQ_pos hh hh1 hw) S
            simp [funext_iff] at hg
            fin_cases i <;> simp +zetaDelta [potentialSum, rotationField, cutStage, hg, physicalQ, spatialCutoff, radialSquare, profilePoint, radialEnergy, two_mul] at this ⊢ <;> simp_all [tsum_mul_left, mul_left_comm, tsum_neg]
          rcases funext fun y ↦ @he (t, y) ht with hfun
          have hC : Sm fun y ↦ rotationField ψ (t, y) := hfun ▸ (cs direct hS).comp_contDiff (contDiff_prodMk_right t) fun _ ↦ ht
          rw [spatialDivergence, ← (periodic_integerShift hfp t _).sub_eq x, spatialDerivative, space_fderiv_congr $ periodize_eventuallyEq (cutField_supported _) inner, hfun]
          apply congrFun (Continuous.ext_on (f := spatialDivergence _ t) ((dense_compl_singleton 0).preimage $ isOpenMap_apply _ _ 0) _ continuous_const _)
          · have := hC.continuous_fderiv nofun
            unfold spatialDivergence spatialDerivative
            fun_prop
          intro y hy
          have hg : DfAt (ψ ∘ profilePoint t) y := (((projection 0).differentiableAt.inv hy).mul $ (projection 1).differentiableAt.comp y hC.contDiffAt.diffAt).congr_of_eventuallyEq $ by
            filter_upwards [(projection 0).continuous.continuousAt.eventually_ne hy] with z hz
            simp_all [rotationField]
          simpa [pack, spatialDivergence, spatialDerivative, (show HasFDerivAt (fun z ↦ rotationField ψ (t, z)) _ y from
            hasFDerivAt_pack ((projection 1).hasFDerivAt.neg.mul hg.hasFDerivAt)
              ((projection 0).hasFDerivAt.mul hg.hasFDerivAt) $ hasFDerivAt_const 0 y).fderiv, Fin.sum_univ_three, coordinateVector] using (hg.lineDeriv_eq_fderiv (v := pack (-y 1) (y 0) 0)).symm.trans $ deriv_zero_of_even_germ $ .of_forall fun s ↦ by
            simp [profilePoint, radialEnergy]
            ring_nf
      simp_all [MixedPeriodicAssembly.periodicVelocity, cutPotential, v, spatialDivergence, spatialDerivative, activatedVelocity, ← Pi.smul_def, fderiv_const_smul_field, ← Finset.mul_sum, -smul_add, fderiv_fun_add
          ((contDiff_spatialSlice hperiodicA ht).diff x)
          $ (contDiff_spatialSlice (hpd direct) ht).diff x,
          sum_add_distrib],
    fun t ht x ↦ ((smoothExtension_eqOn_past e1 $ mk_mem_prod ht.2.le trivial).trans $ extendTrace_of_lt ht.2).symm⟩, (haxis ar).congr' $ ((hact.trans $ (periodicVelocity_eventuallyEq_cut A v $ plateau_subset_innerCube zero_mem_plateau).trans $ (spatialCurl_eventuallyEq cut_eq).add cut_eq).symm.comp_tendsto $ continuousWithinAt_id.prodMk continuousWithinAt_const).fun_comp norm⟩
  all_goals simp [UnitSpatialPeriodsOn, R, navierStokesResidual, temporalDerivative, advection, spatialLaplacian, pressureGradient, spatialDerivative, activatedVelocity, MixedPeriodicAssembly.periodicVelocity, SpatialLocalization.periodicVelocity, spatialCurl, curl, ← fderiv_comp_add_right, activatedPressure, periodicPressure, periods _ trivial]
end GermCandidateAssembly
end
end NavierStokes
