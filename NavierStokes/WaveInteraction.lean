import NavierStokes.SlowBaseResidual
import PDE.FourierElliptic.CylindricalWaves

/-!
# Wave interaction bounds

Wave-ansatz coefficients and curl corrections, primary pulses and their covariance, frame copies
over the torus cover, harmonic mean/wave interactions, lifted mean residuals, chart
compatibility, signed wave updates and requests, and the assembled particular waves.
-/

open scoped ContDiff Topology ComplexConjugate InnerProductSpace
namespace NavierStokes
open WeightedClasses CommonCoverSolve ProblemStatement RadialPullback

noncomputable section
open Function MeasureTheory CorrectionState Filter GaussianEnvelope HarmonicFields PulseGrowth SmoothPathFamily TorusAverages
-- === NavierStokes.CurlClassBounds ===
namespace CurlClassBounds
open Set Complex HarmonicCalculus ContinuousLinearMap Pi Scaling Real Fin PhysicalGraphBounds
variable {D F : Type*} {x} {U : Set D} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup D] [NormedSpace ℝ D]
variable (s : StripData D)
variable (n) in
def carrierFrequency : ℝ :=
  Scaling.carrierFrequency $ s.epsilon n
theorem harmonic_inverse_bandBound (j : ℕ → ℤ) (hj : ∀ n, j n ≠ 0) :
    BandBound s (1 / 2) fun n ↦ 1 / (carrierFrequency s n * (j n : ℝ)) :=
  ⟨1, zero_le_one, 0, fun n ↦ by
    have := reciprocal_frequency_bounds $ s.epsilon_pos n
    simp_all [carrierFrequency, sqrt_eq_rpow]
    apply this.trans' $ mul_le_of_le_one_left _ $ inv_le_one_of_one_le₀ $ mod_cast Int.one_le_abs $ hj n
    positivity⟩
end CurlClassBounds

namespace PressureStream
open CurlClassBounds HarmonicCalculus RadialSplit
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RadialSplit X E]
theorem stream_divergence_zero {Ψ : X → ℝ} {k} v w
    {p} (hPsi : ContDiffAt ℝ 2 Ψ p) (hk : SmAt k (radius p)) (hr : radius p ≠ 0) :
    graphDivergence k v w (streamBeta w Ψ) (streamGamma k v Ψ) p = 0 := by
  unfold streamBeta streamGamma graphDivergence graphDr graphDz divideRadius
  simpa [cylindricalDivergence, cylindricalCurl, along, div_eq_mul_inv, mul_comm] using (show GeometryAt radius (radialVector k v) 0 _ p from .of_radial_profile radiusLinear 0 _ hr
      ((equiv (Y := E)).symm.contDiff.comp_contDiffAt _
        $ contDiffAt_const.prodMk $ hk.smul contDiffAt_const)
      (by simp) (by simp) $ by simp [point]).div_curl (B := (Ψ · • ![0, 1, (0 : ℝ)])) $ by
        intro
        fun_prop
end PressureStream

-- === NavierStokes.CommonCoverClass ===
namespace CommonCoverClass
open ContinuousLinearMap (fst snd)
section
open Set TorusInverse ChartScales CommonCoverSolve.Geometry ContinuousLinearEquiv
variable {V P : Type}

theorem _root_.NavierStokes.ChartScales.timeCoefficient_le_one {h n}
    (hh : 0 ≤ h) (hn : 4 ≤ n) : timeCoefficient h n ≤ 1 :=
  le_trans (timeCoefficient_bounds h hh hn).2 $ by
    unfold S
    bound

abbrev CCS := Geometry
section
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
section
def sourceArgument (g : CCS) k (w : (P × Plane) × ℝ) :=
  (w.1.1, g.path k w.1.2 w.2)
section
variable (g : CCS)
def sourceLinear :=
  (fst ℝ P Plane ∘L fst ..).prod $ pointLinear g ∘L ((fst .. ∘L coordinateLinear g ∘L snd ..) ∘L fst ..).prod (snd ℝ _ ℝ)

section
variable (k)
theorem sourceArgument_affine w :
    sourceLinear (P := P) g w + sourceArgument g k 0 = sourceArgument g k w := by
  simp [sourceArgument, path, sourceLinear, pointLinear, coordinates_eq_affine _ _ w.1.2, ← point_add, add_comm]
theorem sourceArgument_smooth :
    ContDiff ℝ ∞ (sourceArgument (P := P) g k) := by
  unfold sourceArgument path point coordinates
  fun_prop
end
def argumentCost :=
  (1 + ‖g.coordinateLinear‖) * (1 + ‖g.pointLinear‖)
theorem one_le_argumentCost : 1 ≤ argumentCost g := by
  unfold argumentCost
  bound
end
end
section
open ContinuousLinearMap
variable {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {A : LinR Y Z} {B : LinR X Y} {a b : ℝ}

theorem norm_comp_bounds (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A.comp B‖ ≤ a * b := by
  nlinarith [opNorm_comp_le A B, norm_nonneg A, norm_nonneg B]

theorem norm_comp_contract_left (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ b) :
    ‖A.comp B‖ ≤ b := one_mul b ▸ norm_comp_bounds hA hB

theorem norm_comp_contract_right (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ 1) :
    ‖A.comp B‖ ≤ a := by simpa using norm_comp_bounds hA hB

theorem norm_prod_le {L : LinR X Y} {M : LinR X Z}
    (hL : ‖L‖ ≤ a) (hM : ‖M‖ ≤ a) : ‖L.prod M‖ ≤ a := by simp_all
end

theorem norm_coordinateLinear_le g : ‖g.coordinateLinear‖ ≤ argumentCost g :=
  sub_nonneg.1 $ by
  unfold argumentCost
  ring_nf
  positivity

open ContinuousLinearMap in
theorem norm_slotLinear_le {X Y} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : LinR X Y) (k : ℝ) :
    ‖(f.comp (fst ℝ X ℝ)).prod (k • snd ℝ X ℝ)‖ ≤ max ‖f‖ |k| := by
  rw [opNorm_prod, Prod.norm_def, norm_smul]
  gcongr
  exact norm_comp_contract_right le_rfl $ norm_fst_le ..
  bound [norm_snd_le ℝ X ℝ]

section
variable (B : EquivR Plane Plane) {ci : ℝ} (hci : ci ≠ 0)
def scaledBasis
 := (transverseChart hci).trans B
theorem scaledBasis_apply z :
    scaledBasis B hci z = B (z.1, ci * z.2) :=
  congrArg B $ transverseChart_apply ..
theorem norm_transverse_le (L : LinR Plane Plane) k
    (h : ∀ z, L z = (z.1, k * z.2)) : ‖L‖ ≤ max 1 |k| :=
  le_of_eq_of_le (congrArg _ $ ContinuousLinearMap.ext h) $ le_trans (norm_slotLinear_le 1 k) $ by simp
theorem norm_inverse_transverseChart_le :
    ‖((transverseChart hci).symm : LinR Plane Plane)‖ ≤ 1 + |ci⁻¹| :=
  le_trans (norm_transverse_le _ ci⁻¹ fun z ↦ by simp [transverseChart_symm_apply, div_eq_inv_mul]) $ by simp
theorem opNorm_comp3_le {X Y Z : LinR Plane Plane} {a b}
    (hX : ‖X‖ ≤ a) (hZ : ‖Z‖ ≤ b) :
    ‖X.comp (Y.comp Z)‖ ≤ (a * b) * ‖Y‖ :=
  le_of_le_of_eq (norm_comp_bounds hX $ norm_comp_bounds le_rfl hZ) $ by ring

def bandGeometry (h : ℝ) (n gap : ℕ)
    (center : Plane) : CCS where
  gap := gap
  basis := scaledBasis B (timeCoefficient_pos h n).ne'
  center := center
section
variable (D)
def bandArgumentCost :=
  (1 + (1 + Tg) * coveringBound D * ‖(B.symm : LinR Plane Plane)‖) *
    (1 + coveringBound D * ‖(B : LinR Plane Plane)‖)
theorem bandArgumentCost_one_le : 1 ≤ bandArgumentCost B D := by
  have := coveringBound_pos D
  have := Tg_pos
  unfold bandArgumentCost
  bound
end
theorem bandGeometry_argumentCost_le {h} (hh : 0 ≤ h)
    {n gap D} (hn : 4 ≤ n) (hd : gap ≤ D) center :
    argumentCost (bandGeometry B h n gap center) ≤ bandArgumentCost B D * S n := by
  rcases timeCoefficient_pos h n with hr
  rcases PhysicalGraphBounds.S_ge_one (Nat.one_le_of_lt hn) with hS
  have := Tg_pos
  have := coveringBound_pos D
  rw [argumentCost, bandArgumentCost, mul_right_comm]
  gcongr
  apply (add_le_add hS $ opNorm_comp3_le (Y := B.symm) ((norm_inverse_transverseChart_le hr.ne').trans $ by grind [timeCoefficient_inv_upper] : _ ≤ (1 + Tg) * S n) $ coveringNorm_le_bound hd).trans_eq
  ring
  apply (opNorm_comp3_le (Y := B) (inverseCoveringNorm_le_bound hd) $ (norm_transverse_le (transverseChart hr.ne') _ (transverseChart_apply · hr.ne')).trans $ max_le le_rfl $ (abs_of_pos hr).trans_le $ timeCoefficient_le_one hh hn).trans_eq
  simp
end
section
def currentLinear (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : CCS) :=
  (ContinuousLinearMap.id ℝ $ P × Plane).prod
    $ (snd ℝ ℝ ℝ).comp
      $ g.coordinateLinear.comp $ snd ℝ P Plane
section
variable (g : CCS)
theorem currentArgument_affine k p :
    currentLinear P g p + (0, (g.coordinates k 0).2) = (p, (g.coordinates k p.2).2) := by
  simp [g.coordinates_eq_affine k p.2, currentLinear, add_comm]
open ContinuousLinearMap in
theorem norm_currentLinear_le : ‖currentLinear P g‖ ≤ argumentCost g :=
  norm_prod_le (norm_id_le.trans $ one_le_argumentCost g) $
    norm_comp_contract_left (norm_snd_le ..) $
      norm_comp_contract_right (norm_coordinateLinear_le g) $ norm_snd_le ..
end
def sourceStrip (s : StripData P) :=
  s.pullback $ fst ℝ P Plane
end
end
end
end CommonCoverClass
-- === NavierStokes.CommonCoverTransport ===
namespace CommonCoverTransport
open TorusInverse Geometry ContinuousLinearMap
theorem coverPower_add d k Y :
    coverPower (d + k) Y = coverPower d (coverPower k Y) := by
  simp [coverPower_apply, pow_add]

variable (g : Geometry)
section
variable (k)
def refineGeometry :=
  { g with gap := g.gap + k }
theorem coordinates_refine j Y :
    (refineGeometry g k).coordinates j Y = g.coordinates j (coverPower k Y) := by
  unfold coordinates refineGeometry
  rw [coverPower_add]
end
section
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (σ : ℝ)
def timeLinear :=
  (fst ℝ Q ℝ).prod $ σ • snd ℝ Q ℝ
@[simp] theorem timeLinear_apply (z : Q × ℝ) :
    timeLinear σ z = (z.1, σ * z.2) := rfl
theorem timeLinear_norm_le : ‖timeLinear (Q := Q) σ‖ ≤ max 1 |σ| :=
  (CommonCoverClass.norm_slotLinear_le (.id ℝ Q) σ).trans $
    max_le_max_right _ ContinuousLinearMap.norm_id_le
end

abbrev nativeTimeMap (rate : ℝ) := timeLinear (Q := ℝ) rate

def transportGeometry (g : Geometry) gap {rate : ℝ} (hrate : rate ≠ 0) :=
  refineGeometry { g with basis := CommonCoverClass.scaledBasis g.basis hrate } gap

theorem coordinates_transport (gap : ℕ) {rate : ℝ} (hrate : rate ≠ 0) (k : Frequency) Y :
    nativeTimeMap rate ((transportGeometry g gap hrate).coordinates k Y) =
      g.coordinates k (coverPower gap Y) := by
  unfold transportGeometry refineGeometry coordinates CommonCoverClass.scaledBasis nativeTimeMap
  simp_all [transverseChart_symm_apply, mul_div_cancel₀, coverPower_add]
  rfl

end CommonCoverTransport
-- === NavierStokes.LinearWaveBounds ===
namespace LinearWaveBounds
open HarmonicCalculus LinearWaveResidual
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem band_epsilon (s : StripData D) : BandBound s 1 s.epsilon := by
  simpa using bandBound_rpow s 1
structure GraphDirections (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  radial : D
  auxiliary : D
  axial : D
  angular : D
  slow : D
  fast : D
  radialScale : Nseq
  fastScale : Nseq
  radialProfile : D → ℝ
namespace GraphDirections
section
variable (d : GraphDirections D)
def radialField n x :=
  d.radial + d.radialScale n • (d.radialProfile x • d.auxiliary)
def axialField (s : StripData D) n (_ : D) :=
  s.epsilon n • d.axial
def fastField n (_ : D) :=
  d.fastScale n • d.fast
abbrev angularField (_ : D) := d.angular
abbrev timeField (s : StripData D) n :=
  timeDirection (s.epsilon n) (d.fastField n) fun _ ↦ d.slow
def Dfast (f : ℕ → D → E) :=
  fun n ↦ along (d.fastField n) $ f n
end
end GraphDirections
structure WaveCoefficients (D : Type*) where
  radius : ℕ → D → ℝ
  radialBase : ℕ → D → ℝ
  frequencyBase : ℕ → D → ℝ
  axialBase : ℕ → D → ℝ
  phase : ℕ → D → ℝ
  amplitude : ℕ → D → ComplexVector
  pressure : ℕ → D → ℂ
  frequency : Nseq

namespace WaveCoefficients
open CurlClassBounds (curlRemainder inverseCarrier normalCoefficient normalCross vectorPotential)
section
variable (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D) (n)
def normal :=
  phaseNormal (a.radius n) (d.radialField n) d.angularField (d.axialField s n) $ a.phase n
def defect :=
  materialPhaseDefect (a.radialBase n) (a.frequencyBase n)
    (a.axialBase n) (d.radialField n) d.angularField (d.axialField s n)
    (d.timeField s n) $ a.phase n
def remainder :=
  LinearWaveResidual.remainder (s.epsilon n) (a.frequency n) (a.radius n) (a.radialBase n)
    (a.frequencyBase n) (a.axialBase n) (d.radialField n) d.angularField
    (d.axialField s n) (d.fastField n) (fun _ ↦ d.slow) (a.phase n) (a.amplitude n) $ a.pressure n
def principal :=
  LinearWaveResidual.principal (s.epsilon n) (a.frequency n) (a.radius n) (a.frequencyBase n)
    (a.axialBase n) (d.radialField n) d.angularField (d.axialField s n) (d.fastField n)
    (a.phase n) (a.amplitude n) $ a.pressure n
def principalVelocity
    f n :=
  ({a with amplitude := f, pressure := 0}).principal s d n
def addAmplitude (f : ℕ → D → ComplexVector) :
    WaveCoefficients D := {a with amplitude := fun n x ↦ a.amplitude n x + f n x}
def withCutoff (ψ : ℕ → D → ℝ) : WaveCoefficients D :=
  { a with
    amplitude := fun n x ↦ ψ n x • a.amplitude n x
    pressure := fun n x ↦ (ψ n x : ℂ) * a.pressure n x }
def harmonicResidual
    n :=
  linearResidual (s.epsilon n) (a.radius n) (d.radialField n) d.angularField
    (d.axialField s n) (d.timeField s n)
    (complexBase (a.radius n) (a.radialBase n) (a.frequencyBase n) $ a.axialBase n)
    (vectorMode (a.frequency n) (a.phase n) $ a.amplitude n)
    $ mode (a.frequency n) (a.phase n) $ a.pressure n
def curlCorrection : D → ComplexVector :=
  curlRemainder (a.frequency n) (a.radius n) (d.radialField n)
    d.angularField (d.axialField s n) fun x ↦
      normalCoefficient (a.normal s d n x) (a.amplitude n x)
def curlPotential : D → ComplexVector :=
  vectorPotential (a.frequency n) (a.radius n) (d.radialField n)
    d.angularField (d.axialField s n) (a.phase n) $ a.amplitude n

/-- The phase-free coefficient of the curl potential. -/
abbrev potentialAmplitude x :=
  inverseCarrier (a.frequency n) •
    normalCoefficient (a.normal s d n x) (a.amplitude n x)

theorem potentialAmplitude_zero {x} (hx : a.amplitude n x = 0) :
    a.potentialAmplitude s d n x = 0 := by
  unfold potentialAmplitude normalCoefficient normalCross
  simp_all
def retainedGood x :=
  let f := a.curlCorrection s d
  a.principalVelocity s d f n x + (a.addAmplitude f).remainder s d n x
section
variable (ψ : ℕ → D → ℝ)
def corrected :=
  (a.withCutoff ψ).addAmplitude $ (a.withCutoff ψ).curlCorrection s d
def constructedGood := (a.withCutoff ψ).retainedGood s d
end
end
end WaveCoefficients
def excludedSlotError (d : GraphDirections D) (ψ : ℕ → D → ℝ)
    (a source : ℕ → D → ComplexVector) := fun n x ↦
  d.Dfast ψ n x • a n x + (1 - ψ n x) • source n x
end LinearWaveBounds
-- === NavierStokes.PrimaryPulseBounds ===
namespace PrimaryPulseBounds
open CommonCoverTransport Set JointODE Real JetBounds ContinuousLinearMap Matrix GaussianTailFlat PrimaryODE SmoothCovariance ParametricODE PiLp PhaseJetBounds PolynomialJets FrameData Pi Domain CompactSmoothFamily ContinuousMultilinearMap intervalIntegral ContinuousMap WeightedODEJets CommonCoverClass EuclideanSpace PhaseFamily Jets WeightedJets PhaseCalculus
variable {Q : Type}
attribute [local simp] affineTime rescale timeMap in
open ParametricKernelBounds JetContext in
/-- Uniform jet estimates for a family of time intervals. The forcing and the
solution share an envelope; only the polynomial growth exponent changes. -/
theorem _root_.NavierStokes.WeightedJets.reparamSolution {ι} {P H : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C} {A : ι → P × ℝ → LinR H H} {f}
    {U : ι → Set P} {V : ι → Set ℝ} {L μ : ι → ℝ}
    {W : ι → P → ℝ} {E rate : ι → Rfn} {loss : Nseq} {c : ι → H}
    (hA : WeightedJets C (fun _ _ ↦ 1) 0 A)
    (hf : WeightedJets C (fun i z ↦ W i z.1 * E i z.2) loss f)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (hI : ∀ i, Icc 0 (L i) ⊆ V i)
    (hAs : ∀ i, (C.carrier i).Nonempty → SmOn (A i) (U i ×ˢ V i))
    (hfs : ∀ i, (C.carrier i).Nonempty → SmOn (f i) (U i ×ˢ V i))
    (hmem : ∀ i z, z ∈ C.carrier i → z ∈ U i ×ˢ Icc 0 (L i))
    (hpath : ∀ i z, z ∈ C.carrier i → ∀ v ∈ Icc 0 (L i),
      (z.1, v) ∈ C.carrier i ∧ C.growth i (z.1, v) = C.growth i z)
    {R} (hR : 1 ≤ R) (hL : ∀ i z, z ∈ C.carrier i → L i ≤ R * C.growth i z)
    (hμ : ∀ i, 0 ≤ μ i) (hexp : ∀ i, exp (μ i * L i) ≤ R)
    (hE : ∀ i v, 0 < E i v) (hdE : ∀ i v, HasDerivAt (E i) (rate i v * E i v) v)
    (hseed : ∀ m i z, z ∈ C.carrier i → ‖c i‖ ≤ C.scale i ^ (-loss m) * W i z.1 * E i 0)
    (henergy : ∀ i z, z ∈ C.carrier i → ∀ v ∈ Icc 0 (L i), ∀ x,
      ⟪x, A i (z.1, v) x⟫_ℝ ≤ (rate i v + μ i) * ‖x‖ ^ 2) :
    WeightedJets C (fun i z ↦ W i z.1 * E i z.2) loss
      (fun i ↦ JointODE.reparamSolution 0 (A i) (fun _ ↦ c i) (f i)) := by
  use weight_nonneg hf, fun i z hz ↦ reparamSolution_contDiffAt _ _
    (hU i) (hV i) (hI i) _ _ _ (hAs i ⟨_, hz⟩) contDiffOn_const (hfs i ⟨_, hz⟩) $ hmem i z hz
  intro m
  choose a ha p h using bounds_one hA m
  choose b hb q g using bounds hf m
  let K := max a b
  let d := max p q
  have hK' : 1 ≤ R * (2 ^ m * K) := by bound
  use (2 ^ m.succ * (R * K * 2 ^ m) ^ 3) ^ m.succ, by positivity, m.succ * (d + 2)
  intro i z hz j hj
  rcases growth_ge_one C i z hz with hS
  have := scale_pos C i
  have := nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) $ hseed m i z hz) $ hE i 0
  choose hp ht using hmem i z hz
  have ⟨ht0, ht1⟩ := ht
  choose O T hO hT hzO hIT hOT using
    generalized_tube_lemma isCompact_singleton isCompact_Icc
      (((hU i).prod $ hV i).preimage (contDiff_timeMap 0).continuous) $ by
        rintro ⟨_, s⟩ ⟨rfl, hs⟩
        use hp, hI i $ affineTime_mem ht hs
  have hresc {F} [NormedAddCommGroup F] [NormedSpace ℝ F] {ν l c r g} {e : ℝ}
      : WeightedJets (E := F) C ν l g →
      (∀ i, ∀ x ∈ carrier C i, ∀ k ≤ m, ‖jDeriv k (g i) x‖ ≤ c * scale C i ^ e * growth C i x ^ r * ν i x) →
      (_ : c ≤ K ∧ r ≤ d := by bound) →
      ∀ k ≤ m, ∀ σ : unitInterval,
      ‖jDeriv k (rescale 0 (g i) ⟨·, σ⟩) z‖ ≤ 2 ^ m * (R * growth C i z) * (K * scale C i ^ e * growth C i z ^ d * ν i (z.1, σ * z.2)) := by
    intro hJ hgj ⟨_, _⟩ k hk σ
    simp
    choose hv' he using hpath i z hz _ $ by simpa using affineTime_mem ht σ.2
    have := smoothAt hJ i _ hv'
    apply smul_jet_bound_at contDiffAt_snd (this.comp z _) hk
    rintro (_ | j) -
    simp [abs_of_nonneg ht0]
    linarith [hL i z hz]
    apply le_trans (norm_iteratedFDeriv_linear_le (.snd ℝ P ℝ) _ j.succ_pos _)
    simp
    bound
    intro j hj
    apply (precomp_contraction_at _ (le_trans (timeLinear_norm_le (Q := P) σ) _) this).trans $
      le_trans (he ▸ hgj _ _ hv' j hj) _
    simp [abs_of_nonneg σ.2.1, σ.2.2]
    gcongr
    exact weight_nonneg hJ i _ hv'
    fun_prop
  refine' le_trans (norm_iteratedFDeriv_odeFamily_le_polynomial
        zero_le_one O T hO hT hIT _ _ _
        (rescale_contDiffOn _ (hAs i ⟨_, hz⟩) hOT) contDiffOn_const
        (rescale_contDiffOn _ (hfs i ⟨_, hz⟩) hOT) (hzO rfl)
        _ _ (mul_nonneg ht0 $ hμ i)
        _ (fun σ ↦ ((hdE i _).comp σ $ hasDerivAt_mul_const z.2).congr_deriv $ mul_right_comm ..)
        _ (le_trans (exp_monotone _) $ le_trans (hexp i) _) hS hK' this _
        d.succ m _ (fun k _ ↦ le_trans (const_jet_le _) $ le_trans (hseed m i z hz) _) _
        j hj _) _
  simp [hE]
  intro σ x
  simp [real_inner_smul_right]
  nlinarith [henergy i z hz _ (by simpa using affineTime_mem ht σ.2) x]
  nlinarith [hμ i]
  bound
  nlinarith
  convert hresc hA h using 4
  simp
  ring
  rw [mul_assoc _ (R * _)]
  simp [hE]
  bound
  convert hresc hf g using 4
  simp
  ring
  simp [mul_comm, ← mul_assoc]
  bound [weight_nonneg hf i z hz]
open MovingFrameODE PartitionedCovariance ViscousPropagator
variable {ι : Type*}
abbrev State := E2

theorem _root_.NavierStokes.PhaseJetBounds.PhaseFamily.frameData_kinematics
    (f : PhaseFamily ι) {lam c0 u L ν i q} {I : Set ℝ}
    (hc : c0 i ≠ 0) (ht : ∀ v ∈ I, tail (f.normal i (q, v)) ≠ 0) :
    (f.frameData lam c0 u L ν i).Kinematics q I :=
  ofNormalLocal_kinematics _ _ (fun _ _ ↦ hasDerivAt_phaseNormal_slot ..)
    ht (fun _ _ ↦ mul_ne_zero hc $ by positivity) fun _ _ ↦ hasDerivAt_referenceProfile ..

section
variable (lam u L t) [NormedAddCommGroup Q] [NormedSpace ℝ Q] (r) (H : Mat2)
def referenceP :=
  envelope (referenceRate lam u L) (L / 2) t
theorem referenceP_pos : 0 < referenceP lam u L t :=
  exp_pos _
theorem referenceP_hasDerivAt :
    HasDerivAt (referenceP lam u L)
      (referenceRate lam u L t * referenceP lam u L t) t :=
  hasDerivAt_envelope (continuous_iff_continuousAt.mpr fun _ ↦
    (hasDerivAt_referenceRate ..).continuousAt) _ _
theorem referenceP_le_one {lam u L t} (hlam : 0 < lam) (hu : 0 < u)
    (hL : 0 < L) (ht : t ∈ Icc 0 L) : referenceP lam u L t ≤ 1 :=
  le_trans (reference_gaussian_bounds hlam hu hL ht).2 $ by
    simp [neg_div, referenceMinSlope]
    positivity
def fundamental (d : FrameData Q) lam u L :=
  d.solve 0 1 (primarySeed 0 (referenceP lam u L ·.2)) 0
theorem ambient_polynomial {D} {d : ι → FrameData Q} (hd : FrameJets D d) :
    PolynomialJets D (fun i ↦ (d i).ambient) :=
  clm (prodMk (clm (prodMk (const_fixed 1) $ smul_unit hd.rho.neg hd.K) packCLM) $
    clm (prodMk (const_fixed 0) $ smul_unit hd.eigenvector hd.N) packCLM) ambientColumns
def normalizedMatrix :
    Mat2 := fun i j ↦ r * H i j
theorem normalizedMatrix_det :
    (normalizedMatrix r H).det = r ^ 2 * H.det :=
  Matrix.det_smul ..

/-- The determinant is controlled after normalization, even when the original
matrix entries shrink with the band. -/
theorem _root_.NavierStokes.WeightedJets.cramer {ι D}
    [NormedAddCommGroup D] [NormedSpace ℝ D] {C}
    {H : ι → D → Mat2} {T : ι → D → Vec2} {r : ι → ℝ} {w} {loss : Nseq}
    (hr : WeightedJets C (fun _ _ ↦ 1) 0 (fun i _ ↦ r i))
    (hH : ∀ a b, WeightedJets C (fun _ _ ↦ 1) 0 (fun i x ↦ H i x a b))
    (hT : ∀ j, WeightedJets C w loss (fun i x ↦ T i x j))
    {b} (hb : 0 < b)
    (hdet : ∀ i x, x ∈ C.carrier i → b ≤ |(normalizedMatrix (r i) (H i x)).det|) j :
    WeightedJets C w loss (fun i x ↦ weights (H i x) (T i x) j) := by
  rcases pow hr 2 with h2
  apply congr_germ $ mul_unit (mul_unit h2 $ inv ?_ hb hdet) $ sub (mul_unit (hH j.rev j.rev) $ hT j) $ mul_unit (hH j j.rev) $ hT j.rev
  swap
  simp_rw [normalizedMatrix_det, det_fin_two]
  exact mul_unit h2 $ sub (mul_unit (hH 0 0) $ hH 1 1) $ mul_unit (hH 0 1) $ hH 1 0
  intro i x hx
  filter_upwards with y
  fin_cases j
  all_goals
    simp [weights, cramerNumerator]
    grind [normalizedMatrix_det]
def normalizedPulse (d : FrameData Q) lam u L
    (z : Q × ℝ) :=
  d.ambient (z.1, L * z.2) $ fundamental d lam u L (z.1, L * z.2)
variable (pref : Fin 2 → ι → ℝ) (d : Fin 2 → ι → FrameData Q) (lam u L : Fin 2 → ι → ℝ)
def primaryCovariance (n : ι) (p : Q) : Mat2 :=
  fun r c ↦ pref c n * ∫ t in (1 / 10)..(9 / 10),
    profile t ^ 2 * (normalizedPulse (d c n) (lam c n) (u c n) (L c n) (p, t) 0 *
      normalizedPulse (d c n) (lam c n) (u c n) (L c n) (p, t) r.succ)
open SmoothParameterIntegral in
theorem primaryCovariance_entry_polynomial
    {D}
    {pref} {d : Fin 2 → ι → FrameData Q}
    {lam u L}
    (hpref : ∀ c, PolynomialJets D $ fun n _ ↦ pref c n)
    (hpulse : ∀ c, (D.slot (V := fun _ ↦ Ioo 0 1) fun _ ↦ isOpen_Ioo).envelope.Jets
      (fun i z ↦ referenceP (lam c i) (u c i) (L c i) $ L c i * z.2)
      $ fun i ↦ normalizedPulse (d c i) (lam c i) (u c i) $ L c i)
    (hlam : ∀ c i, 0 < lam c i) (hu : ∀ c i, 0 < u c i) (hL : ∀ c i, 0 < L c i)
    r c :
    PolynomialJets D (fun n p ↦ primaryCovariance pref d lam u L n p r c) := by
  rcases (hpulse c).mono_weight fun i z ⟨⟨_, h0, h1⟩, _⟩ ↦
    referenceP_le_one (hlam c i) (hu c i) (hL c i) $ by
      constructor
      all_goals nlinarith [hL c i] with hv
  let pulse i := normalizedPulse (d c i) (lam c i) (u c i) $ L c i
  let F i x t := profile t ^ 2 * (pulse i (x, t) 0 * pulse i (x, t) r.succ)
  have hl : PolynomialJets (D.slot fun _ ↦ isOpen_Ioo (a := (0 : ℝ)) (b := 1)) (fun _ z ↦ z.2) :=
    slot_snd (m := 0) le_rfl fun _ t ht ↦ by simpa [abs_of_pos ht.1] using ht.2.le
  have hF : PolynomialJets _ (uncurry ∘ F) := ((hl.compact_comp isOpen_univ profile_contDiff.contDiffOn isCompact_Icc (subset_univ _) fun _ _ hz ↦ ⟨hz.1.2.1.le, hz.1.2.2.le⟩).pow 2).mul_unit $ (hv.clm $ proj 2 _ 0).mul_unit $ hv.clm $ proj 2 _ r.succ
  have hI : uIcc (1 / 10 : ℝ) (9 / 10) ⊆ Ioo 0 1 := by norm_num [uIcc_of_le, Icc_subset_Ioo_iff]
  have T i := intervalTaylor (D.isOpen i) (by norm_num) fun x hx t ht ↦ hF.smoothAt i _ ⟨⟨hx, hI $ Icc_subset_uIcc ht⟩, trivial⟩
  refine (hpref c).mul_unit $ of_order (by simp) (T · |>.contDiffOn) fun k ↦ (hF.bounds k).imp fun C ⟨hC, m, hm⟩ ↦ ⟨hC, m, fun i p hp ↦ ?_⟩
  rcases D.isOpen i with O
  rw [jDeriv, ← iteratedFDerivWithin_of_isOpen k O hp, ← (T i).eq_iteratedFDerivWithin_of_uniqueDiffOn (nat_le_infty k) O.uniqueDiffOn hp]
  have := D.one_le_scale i
  refine (norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans $ mul_le_of_le_one_right (by positivity) (by norm_num)
  have := (affine_contraction_at (x := p) (.inl ℝ Q ℝ) (0, t) (norm_inl_le_one ..) (hF.smoothAt i _ ?_)).trans (hm i _ ?_ k le_rfl)
  all_goals simp_all [jet, slot, Domain.envelope, JetContext.carrier, hI $ uIoc_subset_uIcc ht]

def cutoffPulse (d : FrameData Q) lam u L
    z :=
  profile z.2 • normalizedPulse d lam u L z
end

structure PhaseConstruction (D : Domain ι SlowPoint) where
  phase : PhaseFamily ι
  V : ι → Set ℝ
  openV : ∀ i, IsOpen $ V i
  lam : ι → ℝ
  c0 : ι → ℝ
  u : ι → ℝ
  L : ι → ℝ
  viscosity : ι → ℝ
  B : ι → ℝ
  K : ι → E2
  slope : ι → SlowPoint × ℝ → ℝ
  error : ι → SlowPoint × ℝ → ℝ
  r : ℝ
  b : ℝ
  M : ℝ
  C : ℝ
  E : ℝ
  r_pos : 0 < r
  b_pos : 0 < b
  one_le_M : 1 ≤ M
  interval_error_nonneg : 0 ≤ E + 4 * C
  baseF : PolynomialJets D phase.F
  baseG : PolynomialJets D phase.G
  constants : ∀ i, |phase.epsilon i| ≤ M ∧ |phase.p i| ≤ M ∧
    |phase.pz i| ≤ M ∧ |phase.x0 i| ≤ M
  radius : ∀ i, ∀ q ∈ D.carrier i, r ≤ |q.1| ∧ |q.1| ≤ M
  slot : ∀ i, ∀ v ∈ V i, |v| ≤ M * D.scale i
  lam_bound : ∀ i, |lam i| ≤ M
  c0_bound : ∀ i, b ≤ |c0 i| ∧ |c0 i| ≤ M
  u_bound : ∀ i, |u i| ≤ M
  rate_bound : ∀ i, |u i / L i| * D.scale i ≤ M
  viscosity_bound : ∀ i, |viscosity i| ≤ M
  B_bound : ∀ i, 2 * b ≤ B i ∧ B i ≤ M
  K_unit : ∀ i, ‖K i‖ = 1
  slope_bound : ∀ i, ∀ z ∈ (D.slot openV).carrier i, |slope i z| ≤ M
  error_small : ∀ i, ∀ z ∈ (D.slot openV).carrier i, error i z ≤ B i / 2
  normal_close : ∀ i, ∀ z ∈ (D.slot openV).carrier i,
    ‖phase.normal i z - pack (B i * slope i z) (B i • K i)‖ ≤ error i z
  lam_pos : ∀ i, 0 < lam i
  u_pos : ∀ i, 0 < u i
  L_pos : ∀ i, 0 < L i
  interval : ∀ i, Icc 0 (L i) ⊆ V i
  viscosity_nonneg : ∀ i, 0 ≤ viscosity i
  coefficient_errors : ∀ i p, p ∈ D.carrier i → ∀ v ∈ Icc 0 (L i),
    let d := phase.frameData lam c0 u L viscosity i
    (|d.error11 (p, v)| ≤ C / D.scale i ∧ |d.error12 (p, v)| ≤ C / D.scale i ∧
     |d.error21 (p, v)| ≤ C / D.scale i ∧ |d.error22 (p, v)| ≤ C / D.scale i) ∧
    |d.viscosity (p, v) - referenceViscosity (lam i) (u i) (L i) v| ≤ E / D.scale i

section
variable {D : Domain ι SlowPoint} (p : PhaseConstruction D)
include p
open PhaseEstimates
def PhaseConstruction.frame
 := p.phase.frameData p.lam p.c0 p.u p.L p.viscosity
theorem PhaseConstruction.phase_jets :
    let U := D.slot p.openV
    PolynomialJets U p.phase.normal ∧ PolynomialJets U p.phase.velocity ∧ PolynomialJets U p.phase.shear := by
  cases p
  apply PhaseFamily.polynomial_jets
  solve_by_elim*

section
variable (i) {z : SlowPoint × ℝ} (hz : z ∈ (D.slot p.openV).carrier i)
include hz
theorem PhaseConstruction.tail_range :
    p.b ≤ ‖tail (p.phase.normal i z)‖ := by
  have := p.B_bound i
  grind [normalScale, normal_lower_bounds (by grind [p.b_pos]) (p.K_unit i) (p.error_small i z hz) $ p.normal_close i z hz]
theorem PhaseConstruction.frame_tail_ne :
    tail (p.phase.normal i z) ≠ 0 :=
  norm_pos_iff.mp $ p.b_pos.trans_le $
    p.tail_range i hz
theorem PhaseConstruction.frame_normal :
    (p.frame i).normal z = p.phase.normal i z :=
  ofNormalLocal_normal $ p.frame_tail_ne i hz
end

theorem PhaseConstruction.frame_jets :
    FrameJets (D.slot p.openV) p.frame := by
  choose hn hd hg using phase_jets p
  have hk {f B} (h : ∀ i, |f i| ≤ B) : PolynomialJets (D.slot p.openV) _ :=
    const_uniform f h
  rcases hk fun i ↦ le_trans (le_mul_of_one_le_right (abs_nonneg _) $ D.one_le_scale i) $ rate_bound p i with pq
  have ps := ((hk p.u_bound).div_const 2).add $ pq.mul_unit
      (slot_snd (m := 1) p.one_le_M (by simpa using slot p))
  rcases sqrt ((const_fixed 1).add $ ps.pow 2) (by simp) one_pos (by simp [sq_nonneg]) with pr
  rcases hn.clm tailCLM with pt
  simp [tailCLM] at pt
  rcases sqrt pt.norm_sq (by simp) (pow_pos p.b_pos 2) fun i z hz ↦ by simp; nlinarith [p.tail_range i hz, b_pos p] with pb
  simp at pr pb
  rcases hk (c0_bound p · |>.2) with hc
  rcases pr.inv one_pos (by simp [le_abs, sq_nonneg]) with pri
  rcases inv pb p.b_pos (by simpa using p.tail_range) with pinv
  rcases (hn.clm $ proj 0).mul_unit pinv with prho
  rcases hd.clm tailCLM with ptd
  rcases pinv.smul_unit pt with pk
  rcases pk.clm quarterTurn with pn
  have := (inner pt ptd).mul_unit pinv
  unfold frame frameData ofNormalLocal
  refine ⟨pb, this, prho, ((hd.clm $ proj 0).sub $ prho.mul_unit this).mul_unit pinv,
    inner pn (pinv.smul_unit $ ptd.sub $ this.smul_unit pk), p.baseF.lift_slot p.openV, hg,
    congr pk ?_, congr pn ?_,
    ((const_fixed 1).add $ prho.pow 2).inv one_pos (by simp [le_abs, sq_nonneg]), congr ((hk p.lam_bound).mul_unit pri) ?_,
    congr (hc.mul_unit pr) ?_, congr (pri.mul_unit $ hc.inv p.b_pos fun i _ _ ↦ (c0_bound p i).1) ?_, congr ((ps.mul_unit pq).mul_unit $ pri.pow 2) ?_,
    (hk p.viscosity_bound).mul_unit hn.norm_sq⟩
  all_goals
    intro i z hz
    simp [localFrame_eq $ p.frame_tail_ne i hz, normalDirection, normalScale, referenceProfile, referenceEigenvalue, referenceProfileRate, slotMagnitude, div_mul_eq_mul_div, ← div_eq_mul_inv, add_nonneg, sq_nonneg]

theorem PhaseConstruction.interval_controls i :
    p.L i ≤ p.M * D.scale i ∧ 0 ≤ (p.E + 4 * p.C) / D.scale i ∧
      exp (((p.E + 4 * p.C) / D.scale i) * p.L i) ≤ exp ((p.E + 4 * p.C) * p.M) :=
  have := D.one_le_scale i
  have := p.interval_error_nonneg
  have := le_of_abs_le $ p.slot i _ $ p.interval i ⟨(p.L_pos i).le, le_rfl⟩
  ⟨this, by positivity, exp_le_exp_of_le $ by
    field_simp
    nlinarith⟩

theorem PhaseConstruction.coefficient_energy i {j} (hj : j ≠ 0)
    {q} (hq : q ∈ D.carrier i) {t} (ht : t ∈ Icc 0 (p.L i)) (x : State) :
    ⟪x, (p.frame i).coefficient j (q, t) x⟫_ℝ ≤
      (referenceRate (p.lam i) (p.u i) (p.L i) t + (p.E + 4 * p.C) / D.scale i) * ‖x‖ ^ 2 :=
  have h := p.coefficient_errors i q hq t ht
  energy_bound _ _ hj (referenceEigenvalue_nonneg (p.lam_pos i).le ..)
    (mul_nonneg (p.viscosity_nonneg i) $ sq_nonneg _) (sub_le_of_abs_sub_le_left h.2) h.1 x

theorem PhaseConstruction.pulse_jets :
    (D.slot (V := fun _ ↦ Ioo 0 1) fun _ ↦ isOpen_Ioo).envelope.Jets
      (fun i z ↦ referenceP (p.lam i) (p.u i) (p.L i) $ p.L i * z.2)
      $ fun i ↦ normalizedPulse (p.frame i) (p.lam i) (p.u i) $ p.L i := by
  have hA := p.frame_jets.coefficient 1
  unfold normalizedPulse fundamental solve
  simp only [zero_def, forcing_zero_function]
  exact (ambient_polynomial p.frame_jets |>.on_patch _).bilinear_unit
    ((hA.on_patch fun i ↦ Prod.snd ⁻¹' Icc 0 (p.L i)).reparamSolution (W := fun _ _ ↦ 1)
    (loss := 0) (c := fun i ↦ !₂[referenceP (p.lam i) (p.u i) (p.L i) 0, 0])
    (.zero fun i z _ ↦ mul_nonneg zero_le_one (referenceP_pos ..).le) D.isOpen p.openV p.interval
    (fun i _ ↦ hA.smooth i) (fun _ _ ↦ contDiffOn_const)
    (fun i z hz ↦ ⟨hz.1.1, hz.2.2⟩)
    (fun i z hz v hv ↦ ⟨⟨⟨hz.1.1, p.interval i hv⟩, trivial, hv⟩, rfl⟩)
    (le_max_of_le_left p.one_le_M)
    (fun i z _ ↦ (p.interval_controls i).1.trans $ mul_le_mul_of_nonneg_right (le_max_left ..) $
      zero_le_one.trans $ D.one_le_scale i)
    (p.interval_controls · |>.2.1)
    (p.interval_controls · |>.2.2.trans $ le_max_right ..)
    (fun _ _ ↦ referenceP_pos ..) (fun i v ↦ referenceP_hasDerivAt ..)
    (fun _ i _ _ ↦ by simp [norm_eq, (referenceP_pos ..).le])
    (fun i _ hz _ hv ↦ p.coefficient_energy i one_ne_zero hz.1.1 hv)) (.id ℝ _)
    |>.precomp_affine (p := 1) (q := 1) id (timeLinear $ p.L ·) (φ := (timeLinear $ p.L ·)) (fun _ _ ↦ by simp)
    (fun i z hz ↦
      have ht := And.intro (mul_nonneg (p.L_pos i).le hz.1.2.1.le)
        (mul_le_of_le_one_right (p.L_pos i).le hz.1.2.2.le)
      ⟨⟨hz.1.1, p.interval i ht⟩, trivial, ht⟩)
    p.one_le_M le_rfl
    (fun i _ _ ↦ by
      rw [pow_one]
      exact (timeLinear_norm_le _).trans $ max_le
        (one_le_mul_of_one_le_of_one_le p.one_le_M $ D.one_le_scale i) $
        (abs_of_pos $ p.L_pos i).trans_le (p.interval_controls i).1)
    (fun _ _ _ ↦ by
      simp
      rfl)
    (fun _ _ _ _ ↦ by simp [timeLinear])

theorem PhaseConstruction.normal_range :
    (∀ i, ∀ z ∈ (D.slot p.openV).carrier i, p.b ≤ ‖p.phase.normal i z‖) ∧
    (∀ i, ∀ z ∈ (D.slot p.openV).carrier i, ‖p.phase.normal i z‖ ≤ p.M ^ 2 + 3 * p.M) :=
  ⟨fun i z hz ↦ (p.tail_range i hz).trans $ tail_norm_le _, fun i z hz ↦ by
    have := p.B_bound i
    have := p.b_pos
    have := norm_apply_le (p.K i)
    have := (norm_le_norm_sub_add _ _).trans $ add_le_add (p.normal_close i z hz) $ vec3_norm_le_sum _
    simp [abs_of_pos (by grind : 0 < p.B i), p.K_unit i] at *
    nlinarith [p.slope_bound i z hz, p.error_small i z hz]⟩
end
section
variable [NormedAddCommGroup Q] (d : FrameData Q)
def localPrimaryProfile lam u L radius
    p (z : Plane) :=
  cutoff radius z.1 • cutoffPulse d lam u L (p, z.2 / L)
variable (lam u) {L} (hL : 0 < L) {U} (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc 0 L)) {p} (hp : p ∈ U) (hk)
def canonicalPrimaryPath : C(Icc 0 L, Space) where
  toFun t := d.ambientSolve 0 1 (primarySeed 0 (referenceP lam u L ·.2)) 0 (p,t)
  continuous_toFun := ContinuousOn.domRestrict fun _ ht ↦ (d.ambientSolve_hasDerivWithinAt hL 1 _ 0 hA (by simp [zero_def, continuousOn_const]) hp hk ht).continuousWithinAt
def canonicalPrimaryPulse
 : Pulse where
  ψ := slotCutoff L
  x t := extend hL.le (canonicalPrimaryPath d lam u hL hA hp hk) t 0
  t t i := extend hL.le (canonicalPrimaryPath d lam u hL hA hp hk) t i.succ
  ψ_continuous := (slotCutoff_contDiff L).continuous
  x_continuous := by unfold ParametricODE.extend; fun_prop
  t_continuous := by unfold ParametricODE.extend; fun_prop
  ψ_compact := .of_support_subset_isCompact isCompact_Icc $ slotCutoff_supported hL le_rfl le_rfl
theorem canonical_cutoffPulse t :
    slotCutoff L t • extend hL.le (canonicalPrimaryPath d lam u hL hA hp hk) t =
      cutoffPulse d lam u L (p, t / L) := by
  unfold cutoffPulse normalizedPulse
  by_cases h : slotCutoff L t = 0
  · simp_all [slotCutoff]
  rw [ParametricODE.extend, projIcc_of_mem _ (slotCutoff_supported hL _ _ h), mul_div_cancel₀ t hL.ne']
  rfl
  all_goals linarith
theorem primaryCovariance_eq_canonicalPairMatrix
    {ι} pref {d : Fin 2 → ι → FrameData Q}
    lam u L {n}
    {U} {p} (hp : p ∈ U)
    (hL : ∀ c, 0 < L c n)
    (hA : ∀ c, ContinuousOn ((d c n).coefficient 1) $ U ×ˢ Icc 0 (L c n))
    (hk : ∀ c, (d c n).Kinematics p $ Icc 0 $ L c n)
    vr vt radius ci
    (hpref : ∀ c, pref c n = nativePrefactor vr vt radius * ci c * L c n) :
    primaryCovariance pref d lam u L n p = pairMatrix vr vt radius ci
      (fun c ↦ canonicalPrimaryPulse (d c n) (lam c n) (u c n) (hL c) (hA c) hp $ hk c) := by
  ext r c

  let l := lam c n
  let m := u c n
  let P := canonicalPrimaryPulse _ l m (hL c) (hA c) hp $ hk c
  let v s := normalizedPulse (d c n) l m (L c n) (p, s)
  let F s := profile s ^ 2 * (v s 0 * v s r.succ)
  have hm t : P.ψ t ^ 2 * P.x t * P.t t r = F (t / L c n) := by
    convert congrArg (fun e ↦ e 0 * e r.succ) $ canonical_cutoffPulse _ l m (hL c) (hA c) hp (hk c) t using 1
    all_goals
      simp [P, canonicalPrimaryPulse, cutoffPulse]
      ring
  unfold primaryCovariance pairMatrix Pulse.column PulseCovariance.actualColumn
  rw [hpref, funext hm, Measure.integral_comp_div, abs_of_pos $ hL c,
    integral_eq_integral_of_support_subset]
  ring
  intro t ht
  contrapose! ht
  simp (disch := grind) [profile_zero]
end
end PrimaryPulseBounds
-- === NavierStokes.WaveEnvelopeTransport ===
namespace WaveEnvelopeTransport
open Set TorusInverse Geometry
variable {r L}
def rectangle (r L : ℝ) := Icc (-r) r ×ˢ Icc 0 L
section
variable (g : Geometry) (r L : ℝ)
def Separated :=
  InjOn quotientPoint $ (g.center + g.basis ·) '' rectangle r L
def copyEnvelope (W : Rfn) Y := by
  classical
  exact ∑' k : Frequency, if g.coordinates k Y ∈ rectangle r L then W (g.coordinates k Y).2 else 0
theorem copyEnvelope_nonneg {W}
    (hW : ∀ s, 0 ≤ W s) Y : 0 ≤ copyEnvelope g r L W Y := by
  apply tsum_nonneg
  aesop
end
theorem native_copy_unique {g : Geometry} {Ω}
    (hinj : InjOn quotientPoint $ (g.center + g.basis ·) '' Ω)
    {k l} {Y}
    (hk : g.coordinates k Y ∈ Ω) (hl : g.coordinates l Y ∈ Ω) : k = l := by
  refine neg_injective $ latticeTranslate_unique (z := coverPower g.gap Y) hinj ⟨_, hk, ?_⟩ ⟨_, hl, ?_⟩
  all_goals
    simp [coordinates]
    abel

variable {g} (hsep : Separated g r L) (W)
include hsep
theorem copyEnvelope_eq_copy {k Y} (hk : g.coordinates k Y ∈ rectangle r L) :
    copyEnvelope g r L W Y = W (g.coordinates k Y).2 := by
  rw [copyEnvelope, tsum_eq_single k] <;> grind [native_copy_unique hsep]
end WaveEnvelopeTransport
-- === NavierStokes.PrimaryCovarianceBounds ===

namespace PrimaryCovarianceBounds
open PrimaryPulseBounds Real SmoothCovariance
structure ZeroOrderBounds (R detGap inverseLower zeta : ℝ) (H : Mat2) (T : Vec2) : Prop where
  determinant : detGap ≤ |(normalizedMatrix R H).det|
  weights : ∀ j, inverseLower * R * zeta ≤ weights H T j
theorem ZeroOrderBounds.strictCone {R detGap inverseLower zeta} {H : Mat2} {T} (h : ZeroOrderBounds R detGap inverseLower zeta H T) (hR : 0 < R) (ha : 0 < inverseLower) (hzeta : 0 < zeta) :
    StrictCone H T :=
  (weights_pos_iff H T).mp (lt_of_lt_of_le (by positivity) $ h.2 ·)
def primaryLower C D L := exp (-(D + 2 * C) * L) / 2
end PrimaryCovarianceBounds
-- === NavierStokes.PrimaryFieldAssembly ===
namespace PrimaryFieldAssembly
open Set PartitionedCovariance HarmonicCalculus Complex SlotColoring PrimaryPulseBounds
variable {U D h vr vt} {sys : SlotSystem D h vr vt} (P : PairData sys U) (hdet)
  (outer ε T q x j) (Y : Plane) (θ)
def nativeVector (z : Plane) : R3 := (P.raw hdet j · z)
def coveredVector :=
  periodize (nativeVector P hdet j) $ covering^[nativeIndex h U.1] Y
private theorem nativeVector_summable :
    Summable (fun k ↦ nativeVector P hdet j (latticePoint k + Y)) :=
  Pi.summable.2 fun i ↦ summable_of_ne_finset_zero $ (finite_translates_on_ball (P.raw_compact hdet j i) _).choose_spec Y le_rfl
@[simp] theorem coveredVector_components i :
    coveredVector P hdet j Y i = covered (nativeIndex h U.1) (P.raw hdet j i) Y :=
  tsum_apply $ nativeVector_summable ..
def slotAmplitude outer ε T
    q x j Y :=
  fun i ↦ ((outer * amplitude ε (mask D U q x) P.matrix T j *
    coveredVector P hdet j Y i : ℝ) : ℂ)
private abbrev readVelocity j (A : Plane → ComplexVector) Y θ :=
  fun i ↦ (vectorMode 1 (fun z ↦ (P.modes j : ℝ) * z.2 + P.phases j z.1)
    (A ·.1) (Y, θ) i).re
def slotVelocity
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) outer ε T
    q x j Y θ :=
  readVelocity P j (slotAmplitude P hdet outer ε T q x j) Y θ
@[simp] theorem slotVelocity_apply i :
    slotVelocity P hdet outer ε T q x j Y θ i =
      wave (outer * amplitude ε (mask D U q x) P.matrix T j)
        (nativeIndex h U.1) (P.raw hdet j i) (P.modes j) (P.phases j) Y θ := by
  unfold slotVelocity readVelocity slotAmplitude vectorMode mode carrier PhysicalGraphBounds.character phaseFactor
  simp [exp_re]
  rfl
variable {Q : Type} [NormedAddCommGroup Q]
structure SourcePair (Q : Type) [NormedAddCommGroup Q]
    {D h : ℝ} {vr vt : Plane} (sys : SlotSystem D h vr vt) (U : UnsignedLabel) where
  domain : Set Q
  point : Q
  point_mem : point ∈ domain
  frame : Fin 2 → PrimaryODE.FrameData Q
  lam : Fin 2 → ℝ
  rate : Fin 2 → ℝ
  length : Fin 2 → ℝ
  length_pos : ∀ j, 0 < length j
  coefficient_continuous : ∀ j,
    ContinuousOn ((frame j).coefficient 1) $ domain ×ˢ Icc 0 (length j)
  kinematics : ∀ j, (frame j).Kinematics point $ Icc 0 $ length j
  stretch : Vec2
  stretch_pos : ∀ j, 0 < stretch j
  fits : ∀ j, length j ≤ 2 * sys.radius / stretch j
  mode : Fin 2 → ℤ
  mode_ne : ∀ j, mode j ≠ 0
  phase : Fin 2 → Plane → ℝ
variable (A : SourcePair Q sys U)
namespace SourcePair
def pairData : PairData sys U where
  pulses := fun j ↦ canonicalPrimaryPulse _ (A.lam j) (A.rate j)
    (A.length_pos j) (A.coefficient_continuous j) A.point_mem $ A.kinematics j
  ci := A.stretch
  ci_pos := A.stretch_pos
  fits j := by apply GaussianTailFlat.slotCutoff_supported <;> linarith [A.length_pos j, A.fits j]
  modes := A.mode
  modes_ne := A.mode_ne
  phases := A.phase
def sourceMatrix :=
  primaryCovariance
    (fun j (_ : Unit) ↦ nativePrefactor vr vt sys.radius * A.stretch j * A.length j)
    (fun j _ ↦ A.frame j) (fun j _ ↦ A.lam j) (fun j _ ↦ A.rate j)
    (fun j _ ↦ A.length j) () A.point
theorem sourceMatrix_eq : A.sourceMatrix = A.pairData.matrix := by apply primaryCovariance_eq_canonicalPairMatrix; tauto
variable (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (outer ε : ℝ) (T : Vec2) (q : ℝ) (x : SlowPoint) (j : Fin 2) (Y : Plane) (θ : ℝ)
def nativeSource j :=
  nativeField (slotChart hdet)
    (slotCenter h $ signedLabel U j)
    $ transverseStretch (A.stretch j) sys.radius
      $ fun z i ↦ localPrimaryProfile (A.frame j) (A.lam j) (A.rate j)
        (A.length j) sys.radius A.point z i
def nativeCoefficient
 :=
  fun i ↦ ((outer * amplitude ε (mask D U q x) A.sourceMatrix T j *
    A.nativeSource hdet j Y i : ℝ) : ℂ)
def actualAmplitude
 :=
  periodize (A.nativeCoefficient hdet outer ε T q x j)
    $ (SlotGeometry.cover ^ nativeIndex h U.1) Y
theorem actualAmplitude_eq
    :
    A.actualAmplitude hdet outer ε T q x j Y =
      slotAmplitude A.pairData hdet outer ε T q x j Y := by
  unfold actualAmplitude nativeCoefficient
  rw [A.sourceMatrix_eq, show A.nativeSource hdet j = nativeVector A.pairData hdet j by
    unfold nativeSource nativeVector PairData.raw nativePulse
    funext z i
    cases i using Fin.cases <;> simp [nativeField, transverseStretch, pairData, Pulse.profile, Pulse.component, canonicalPrimaryPulse, localPrimaryProfile, ← canonical_cutoffPulse _ _ _ (A.length_pos j) (A.coefficient_continuous j) A.point_mem $ A.kinematics j, mul_assoc], FunLike.coe_pow_eq_iterate]
  exact (ContinuousLinearMap.map_tsum (.pi fun i ↦ ofRealCLM.comp $ (_ : ℝ) • .proj i)
    (nativeVector_summable _ hdet j _)).symm
def actualVelocity
 :=
  readVelocity A.pairData j (A.actualAmplitude hdet outer ε T q x j) Y θ
theorem actualVelocity_eq
     :
    A.actualVelocity hdet outer ε T q x j Y θ =
      slotVelocity A.pairData hdet outer ε T q x j Y θ := by
  unfold actualVelocity
  congr
  ext1
  apply actualAmplitude_eq
end SourcePair
theorem slotVelocity_outer_scale (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) outer ε T q x j Y θ :
    slotVelocity P hdet outer ε T q x j Y θ = outer • slotVelocity P hdet 1 ε T q x j Y θ := by
  ext
  simp [wave]
  ring
end PrimaryFieldAssembly
-- === NavierStokes.BasePhaseGeometry ===
namespace BasePhaseGeometry
open Set ChartScales MovingFrameODE PhaseCalculus PhaseEstimates PhaseJetBounds PrimaryODE Real ViscousPropagator
def dampingDenominator u :=
  (1 + u ^ 2) * sqrt (1 + u ^ 2)
theorem signedSlot_sq {sigma} (hsigma : |sigma| = 1) u L v :
    signedSlot sigma u L v ^ 2 = slotMagnitude u L v ^ 2 := by
  unfold signedSlot slotMagnitude
  simp_all [← sq_abs]
def frequencyBound (M : ℝ) := M + M * (M + M ^ 4) + M + M ^ 4 + M ^ 2 + 4
theorem frequencyBound_bounds {M} (hM : 1 ≤ M) :
    M ≤ frequencyBound M ∧ M * (M + M ^ 4) + 1 ≤ frequencyBound M ∧
    M + M ^ 4 ≤ frequencyBound M ∧ M ^ 2 ≤ frequencyBound M ∧ 4 ≤ frequencyBound M := by
  unfold frequencyBound
  and_intros <;> nlinarith [pow_le_pow_left₀ zero_le_one hM 4]
def normalLower M u :=
  sqrt $ 1 / M / (4 * dampingDenominator u)
theorem normalLower_pos {M u} (hM : 1 ≤ M) : 0 < normalLower M u := by
  unfold normalLower dampingDenominator
  positivity
def phaseConstant M := 8 * PhaseEstimates.phaseConstant (2 * frequencyBound M)
variable {v : ℝ} (M : ℝ) {q : SlowPoint}
def coordinateConstant u :=
  16 * (M + 2 + 2 * (3 * M)) ^ 2 * (1 + M + 2 + 2 * (3 * M)) *
    (16 * M ^ 2 + 8 * (1 + 3 * M) * phaseConstant M / normalLower M u)
def eigenBound := M * (2 + 3 * M)
def modalConstant u :=
  (1 + 2 * eigenBound M) * coordinateConstant M u + 3 * M ^ 3
def dampingConstant :=
  4 * M * (6 * M + 5) * phaseConstant M
theorem phase_error_constants {M u} (hM : 1 ≤ M) :
    0 < phaseConstant M ∧ 0 ≤ modalConstant M u ∧ 0 ≤ dampingConstant M := by
  unfold modalConstant eigenBound coordinateConstant dampingConstant phaseConstant PhaseEstimates.phaseConstant frequencyBound normalLower
  and_intros <;> positivity
structure LargeBand (h M u : ℝ) (n : ℕ) : Prop where
  four_le : 4 ≤ n
  carrier : S n ^ 2 / (carrier h n : ℝ) ≤ 1
  epsilon : epsilon h n * S n ^ 2 ≤ 1
  small : phaseConstant M / S n ≤ normalLower M u / 2
theorem LargeBand.epsilon_square {h M u n} (hn : LargeBand h M u n) (hh : 0 ≤ h) :
    S n ^ 2 * ChartScales.epsilon h n ^ 2 ≤ 1 := by
  cases hn
  nlinarith [epsilon_pos h n, epsilon_le_one hh n]
structure FamilyData {ι : Type*} (D : Domain ι SlowPoint)
    (h r0 u M : ℝ) where
  band : ι → ℕ
  scale_eq : ∀ i, D.scale i = S (band i)
  F : ι → SlowPoint → ℝ
  G : ι → SlowPoint → ℝ
  F0 : SlowPoint → ℝ
  G0 : SlowPoint → ℝ
  U : ι → Set SlowPoint
  q0 : ι → SlowPoint
  K : ι → E2
  lam : ι → ℝ
  c0 : ι → ℝ
  sigma : ι → ℝ
  base : ∀ i, LocalBaseBounds (fun x ↦ (F i x, G i x)) (fun x ↦ (F0 x, G0 x)) (U i) M
    $ epsilon h $ band i
  baseJets : PolynomialJets D fun i x ↦ (F i x, G i x)
  inside : ∀ i, D.carrier i ⊆ U i
  representative_mem : ∀ i, q0 i ∈ D.carrier i
  distance : ∀ i q, q ∈ D.carrier i → ‖q - q0 i‖ ≤ 3 / D.scale i ^ 3
  radius : ∀ i q, q ∈ D.carrier i → 1 / M ≤ |q.1| ∧ |q.1| ≤ M
  unit : ∀ i, ‖K i‖ = 1
  orthogonal : ∀ i, ⟪K i, shearVector F0 G0 (q0 i)⟫_ℝ = 0
  frequency_bound : ∀ i, |F0 (q0 i)| ≤ M
  shear_bound : ∀ i, ‖shearVector F0 G0 (q0 i)‖ ≤ M
  shear_inv : ∀ i, 1 / M ≤ ‖shearVector F0 G0 (q0 i)‖
  lambda_bound : ∀ i, 1 / M ≤ lam i ∧ lam i ≤ M
  ratio_bound : ∀ i, 1 / M ≤ |c0 i| ∧ |c0 i| ≤ M
  eigen12 : ∀ i, lam i / c0 i = 2 * F0 (q0 i) * (quarterTurn $ K i) 0
  eigen21 : ∀ i, lam i * c0 i =
    -(2 * F0 (q0 i) * (quarterTurn $ K i) 0 +
      ⟪quarterTurn $ K i, shearVector F0 G0 (q0 i)⟫_ℝ)
  sign : ∀ i, |sigma i| = 1
namespace FamilyData
variable {ι : Type*} {D : Domain ι SlowPoint} {h r0 u M : ℝ} (a : FamilyData D h r0 u M)
section
variable (i : ι)
def length := slotLength r0 h $ a.band i
def viscosity :=
  epsilon h (a.band i) * (carrier h $ a.band i : ℝ) ^ 2
def B := sqrt $ a.lam i / (a.viscosity i * dampingDenominator u)
def frequency :=
  representativeFrequency (a.B i) (a.sigma i) u (a.length i) (a.K i)
    $ shearVector a.F0 a.G0 $ a.q0 i
def target := (a.q0 i).1 * a.frequency i 0
def phase : PhaseFamily ι where
  epsilon i := epsilon h (a.band i)
  p i := roundedFrequency (carrier h $ a.band i) (a.target i)
  pz i := a.frequency i 1
  x0 i := a.sigma i * a.B i * u / 2
  F := a.F
  G := a.G
include i
def frame :=
  a.phase.frameData a.lam a.c0 (fun _ ↦ u) a.length a.viscosity i
def slot := Ioo (-(a.length i)) $ 2 * a.length i
def slope (z : SlowPoint × ℝ) :=
  signedSlot (a.sigma i) u (a.length i) z.2
def angularMode :=
  nonzeroRound $ (carrier h $ a.band i : ℝ) * a.target i
end
section
variable (hh : 0 ≤ h) (hr : 0 < r0) (hM : 1 ≤ M)
section
variable (i : ι)
include hM
theorem lambda_pos : 0 < a.lam i :=
  lt_of_lt_of_le (by positivity) (a.lambda_bound i).1
include hh
theorem B_bounds :
    normalLower M u ≤ a.B i ∧ a.B i ≤ M := by
  rcases carrier_viscosity_bounds h hh $ a.band i with ⟨hv, hv'⟩
  rcases a.lambda_bound i with ⟨h1, h2⟩
  rcases a.lambda_pos hM i with hl
  constructor
  unfold B normalLower viscosity dampingDenominator
  gcongr
  apply (sqrt_le_sqrt $ (div_le_self hl.le $ one_le_mul_of_one_le_of_one_le hv $ one_le_mul_of_one_le_of_one_le ?_ (radius_bounds u).1).trans h2).trans
  simp [hM]
  nlinarith
theorem B_pos : 0 < a.B i :=
  (normalLower_pos hM).trans_le (a.B_bounds hh hM i).1
end
theorem length_pos (hr : 0 < r0) i : 0 < a.length i :=
  div_pos (by positivity) $ timeCoefficient_pos ..
theorem slot_bound (hh : 0 ≤ h) (hr : 0 < r0) (hslot : 4 * r0 * Tg ≤ M)
    {i} (hn : 4 ≤ a.band i) (hv : v ∈ a.slot i) :
    |v| ≤ M * D.scale i := by
  cases hv
  rw [abs_le]
  constructor
  all_goals nlinarith [D.one_le_scale i, show length _ i ≤ _ from a.scale_eq i ▸ (slotLength_bounds hr hh hn).2]
section
variable (hu : 0 ≤ u) (huM : u ≤ M) {i : ι} (hv : v ∈ a.slot i)
include hr hu huM hv
theorem magnitude_bound :
    |slotMagnitude u (a.length i) v| ≤ 3 * M := by
  have := a.length_pos hr i
  cases hv
  rw [slotMagnitude, abs_le]
  constructor <;> field_simp <;> nlinarith
theorem slope_bound : |a.slope i (q, v)| ≤ 3 * M := by
  simp [slope, signedSlot, a.sign]
  apply_rules [magnitude_bound]
end
theorem interval_subset_slot (hr : 0 < r0) i : Icc 0 (a.length i) ⊆ a.slot i := by
  grind [length_pos, slot]
include hh
theorem phase_error_small (hM : 1 ≤ M) i
    (hn : LargeBand h M u $ a.band i) : phaseConstant M / D.scale i ≤ a.B i / 2 :=
  a.scale_eq i ▸ by
    cases hn
    linarith [a.B_bounds hh hM i]
section
variable (hu : |u| ≤ M) (hL : 1 / (2 * r0) ≤ M)
include hr hM hu hL
theorem frequencies_bounded i (hn : 4 ≤ a.band i) :
    |a.target i| ≤ M * (M + M ^ 4) ∧ |a.frequency i 1| ≤ M + M ^ 4 := by
  have := scale_eq a i ▸ D.one_le_scale i
  rcases radius a i _ $ representative_mem a i with h
  rcases abs_pos.mp $ h.1.trans_lt' $ by bound with h0
  apply representative_uniform_frequency_bounds h0 _
    this ((abs_of_nonneg $ sqrt_nonneg _).trans_le (B_bounds _ hh hM i).2)
    (sign _ i) hu (le_of_one_div_le_one_div _ $ by simpa using shear_inv a i)
    ((one_div_le_one_div_of_le _ $ (slotLength_bounds hr hh hn).1.trans $ le_abs_self _).trans $ by
      rw [← div_div]
      bound) (unit _ i) h.2
    $ by
      ext j
      fin_cases j
      exact mul_div_cancel_left₀ _ h0
      rfl
  linarith
  linarith
  positivity
theorem phase_estimates (hslot : 4 * r0 * Tg ≤ M) i (hn : LargeBand h M u $ a.band i) (hq : q ∈ D.carrier i) (hv : v ∈ a.slot i) :
    ‖a.phase.normal i (q, v) - pack (a.B i * a.slope i (q, v)) (a.B i • a.K i)‖ ≤
      phaseConstant M / D.scale i ∧
    ‖a.phase.velocity i (q, v)‖ ≤ phaseConstant M / D.scale i := by
  rcases a.scale_eq i with e
  rw [e]
  rcases frequencyBound_bounds hM with hb
  choose hf1 hf2 using a.frequencies_bounded hh hr hM hu hL i hn.four_le
  have hMW : M ≤ 2 * frequencyBound M := by linarith
  have hS : 2 ≤ S (a.band i) := by
    unfold S
    norm_cast
    nlinarith [hn.four_le]
  rcases one_div_pos.mpr $ zero_lt_one.trans_le hM with hrad
  have rb {x} (hx : 1 / M ≤ x) := (one_div_le_one_div_of_le hrad hx).trans $ (one_div_one_div M).trans_le hMW
  rcases (a.radius i q hq).1 with hq1
  rcases (a.radius i _ $ a.representative_mem i).1 with hr1
  rcases abs_pos.mp $ hrad.trans_le hr1 with h0
  apply (actual_phase_estimates (S := S (a.band i) / 2)
    ((a.base i).mono hMW)
    (a.inside i hq) (a.inside i $ a.representative_mem i) ((e ▸ a.distance i q hq).trans $ by ring_nf; bound)
    (abs_pos.mp ?_) h0
    (norm_pos_iff.mp $ hrad.trans_le $ a.shear_inv i) (a.orthogonal i) (by ext j; fin_cases j; all_goals simp [target, frequency, h0])
    ?_ ?_ (chart_carrier_ge_one ..) (epsilon_pos ..)
    (hf1.trans ?_) (hf2.trans ?_)
    ((abs_of_pos $ a.B_pos hh hM i).trans_le $ (a.B_bounds hh hM i).2.trans hMW)
    (a.sign i) (hu.trans hMW)
    (rb $ a.shear_inv i)
    ((one_div_le_one_div_of_le (by positivity) $ (slotLength_bounds hr hh hn.four_le).1.trans $ le_abs_self (a.length i)).trans $ by rw [div_div_eq_mul_div, ← div_div]; bound) ((e ▸ a.slot_bound hh hr hslot hn.four_le hv).trans $ by nlinarith)
    (by simpa using rb hq1) (by simpa using rb hr1)).imp
  all_goals try refine (·.trans $ (mul_le_mul_of_nonneg_left (phaseError_le_four_div ?_ ?_ (le_trans (by gcongr; linarith) hn.carrier) ?_) (by unfold frequencyBound PhaseEstimates.phaseConstant; positivity)).trans_eq $ by unfold phaseConstant; ring)
  all_goals linarith [hn.epsilon_square hh, hn.epsilon]
end
include hr hM
theorem kinematics (hu : |u| ≤ M) (hL : 1 / (2 * r0) ≤ M) (hslot : 4 * r0 * Tg ≤ M) i (hn : LargeBand h M u $ a.band i) (hq : q ∈ D.carrier i) :
    (a.frame i).Kinematics q $ Icc 0 $ a.length i :=
  PhaseFamily.frameData_kinematics _ (abs_pos.mp $ (ratio_bound _ i).1.trans_lt' $ by positivity)
    fun _ hv ↦ (normal_lower_bounds (B_pos _ hh hM i) (unit _ i)
      (phase_error_small _ hh hM i hn)
      (phase_estimates _ hh hr hM hu hL hslot i hn hq $ interval_subset_slot _ hr i hv).1).2
def construction (hu : 0 < u) (huM : u ≤ M) (hL : 1 / (2 * r0) ≤ M) (hslot : 4 * r0 * Tg ≤ M) (hlarge : ∀ i, LargeBand h M u (a.band i)) : PrimaryPulseBounds.PhaseConstruction D := by
  clear q
  have hb := frequencyBound_bounds hM
  have hS := D.one_le_scale
  have he := phase_error_constants (u := u) hM
  have huabs := (abs_of_pos hu).trans_le huM
  have hl := normalLower_pos (u := u) hM
  have hn i : 1 ≤ viscosity a i ∧ viscosity a i ≤ 4 := carrier_viscosity_bounds h hh _
  have hrate i : |u / a.length i| ≤ M ^ 2 / D.scale i := by
    have := hS i
    rw [abs_div, sq, ← div_div_eq_mul_div]
    gcongr
    field_simp at hL ⊢
    nlinarith [le_abs_self (a.length i), show _ ≤ length _ i from a.scale_eq i ▸ (slotLength_bounds hr hh (hlarge i).four_le).1]
  refine ⟨a.phase, a.slot, fun _ ↦ isOpen_Ioo, a.lam, a.c0, fun _ ↦ u, a.length, a.viscosity, a.B, a.K, a.slope,
    fun i _ ↦ phaseConstant M / D.scale i, 1 / M, min (normalLower M u / 2) (1 / M), frequencyBound M,
    modalConstant M u, dampingConstant M,
    by positivity, by positivity, by linarith, by linarith, a.baseJets.clm (.fst ..), a.baseJets.clm (.snd ..),
    fun i ↦ (frequencies_bounded a hh hr hM huabs hL i (hlarge i).four_le).elim fun h1 h2 ↦
      ⟨by grind [phase, epsilon_pos, epsilon_le_one],
        (norm_le_insert' _ (target a i)).trans $ (add_le_add h1 $ (roundedFrequency_error (one_pos.trans_le $ chart_carrier_ge_one h _) _).trans $ div_le_one_of_le₀ (chart_carrier_ge_one h _) $ by positivity).trans $ by linarith,
        h2.trans $ by linarith,
        by
          simp [phase, abs_div, sign a i, abs_of_pos, hu, B_pos a hh hM i]
          nlinarith [B_bounds a hh hM i]⟩,
    (radius a · · · |>.imp_right hb.1.trans'),
    fun i v hv ↦ by nlinarith [slot_bound a hh hr hslot (hlarge i).four_le hv, hS i],
    fun i ↦ by grind [lambda_bound a i, lambda_pos],
    (ratio_bound a · |>.imp min_le_of_right_le hb.1.trans'),
    fun _ ↦ by linarith,
    fun i ↦ by linarith [(le_div_iff₀ $ zero_lt_one.trans_le $ hS i).1 $ hrate i],
    fun i ↦ by grind [hn i],
    fun i ↦ by grind [B_bounds a hh hM i],
    unit a,
    fun _ _ hz ↦ (slope_bound a hr hu.le huM hz.2).trans $ by
      unfold frequencyBound
      nlinarith [sq_nonneg (M ^ 2)],
    fun i _ _ ↦ phase_error_small a hh hM i $ hlarge i,
    fun i _ hz ↦ (phase_estimates a hh hr hM huabs hL hslot i (hlarge i) hz.1 hz.2).1,
    lambda_pos a hM,
    fun _ ↦ hu,
    length_pos a hr,
    interval_subset_slot a hr,
    fun i ↦ by linarith [hn i],
    ?_⟩
  intro i q hq v hv
  specialize hlarge i
  replace hv := interval_subset_slot a hr i hv
  specialize hS i
  obtain ⟨he1, he2⟩ := phase_estimates a hh hr hM huabs hL hslot i hlarge hq hv
  set N := a.phase.normal i (q, v)
  let s := slope a i (q, v)
  let δ := phaseConstant M / D.scale i
  let E := 8 * (1 + 3 * M) * δ / normalLower M u + 16 * M ^ 2 / D.scale i
  let M' := 7 * M + 2
  cases B_bounds a hh hM i
  have hB := B_pos a hh hM i
  have hsmall := phase_error_small a hh hM i hlarge
  have hs := slope_bound a hr hu.le huM (q := q) hv
  constructor
  let q1 := length a i
  cases he
  have widen {c} (h : c ≤ 8 * (1 + 3 * M) := by linarith) :
      c * δ / B a i ≤ E := le_add_of_le_of_nonneg (by gcongr) (by positivity)
  obtain ⟨hlow, hne⟩ := normal_lower_bounds hB (unit a i) hsmall he1
  have hrho : |radialSlope N| ≤ M' := by
    have := radialSlope_close hB (unit a i) le_rfl (he1.trans hsmall)
    field_simp at this
    grind
  have hdir := (normalDirection_close hB (unit a i) hsmall he1).trans widen
  have hq0 := inside a i $ representative_mem a i
  have hc := frame_coefficients_close (B := localFrame N) (B0 := frameOfUnit _ (unit a i)) ?_ (by positivity)
    hrho ?_ ?_ ?_
    ?_
    ((localBase_value_error (base a i) ?_
      (inside a i hq) hq0 $ distance a i q hq).trans ?_)
    ((localBase_shear_error (base a i) hM (inside a i hq)
        hq0 (distance a i q hq) (radius a i _ $ representative_mem a i).2).trans ?_) ?_ ?_
    ((radialSlope_close hB (unit a i) hsmall he1).trans widen)
    ((slopeDerivative_bound hB hlow he2).trans widen) ((angularVelocity_bound hB hlow he2).trans widen)
  all_goals try first | linarith [frequency_bound a i, shear_bound a i] | simpa [localFrame_eq hne, ← map_sub, quarterTurn_norm, orthogonal] | exact le_add_of_nonneg_of_le (by positivity) (by field_simp; nlinarith [scale_eq a i ▸ hlarge.epsilon_square hh])
  cases ratio_bound a i
  have href x y : referenceEigenvalue x u q1 v / referenceProfile y u q1 v = x / y / (1 + s ^ 2) ∧
      referenceEigenvalue x u q1 v * referenceProfile y u q1 v = x * y := by
    simp [referenceEigenvalue, referenceProfile, q1, s, slope, signedSlot_sq (sign a i)]
    field_simp
    rw [sq_sqrt (by positivity)]
    simp
  rw [show 16 * M' ^ 2 * (1 + M') * E = coordinateConstant M u / D.scale i by
      unfold coordinateConstant
      ring, frameOfUnit_one, ← eigen21 a i, ← eigen12 a i, ← (href _ _).1, ← (href _ _).2] at hc
  have := magnitude_bound a hr hu.le huM hv
  rw [modalConstant, add_div, mul_div_assoc, eigenBound]
  apply modal_errors_le (by positivity) hc.1 hc.2.1 hc.2.2
  erw [abs_mul, abs_of_nonneg $ sqrt_nonneg _]
  gcongr
  linarith [radius_bounds (slotMagnitude u q1 v)]
  erw [abs_one_div, abs_mul, abs_of_nonneg $ sqrt_nonneg _]
  exact (one_div_le_one_div_of_le (by positivity) $ (ratio_bound a i).1.trans $ le_mul_of_one_le_right (abs_nonneg _) (radius_bounds _).1).trans $ by
    simp
    nlinarith
  erw [abs_div, abs_mul]
  exact (div_le_self (by positivity) (by simp [le_abs, sq_nonneg])).trans $ (mul_le_mul this (hrate i) (abs_nonneg _) (by linarith)).trans_eq (by ring)
  cases hn i
  let b := B a i
  let r := pack (b * s) $ b • K a i
  have hsq : ‖r‖ ^ 2 = b ^ 2 * (1 + s ^ 2) := by
    have hunit := unit a i ▸ plane_norm_sq _
    simp [vec3_norm_sq, r]
    linear_combination -b ^ 2 * hunit
  convert_to! |viscosity a i * ‖N‖ ^ 2 - viscosity a i * ‖r‖ ^ 2| ≤ _ using 3
  erw [hsq, sq_sqrt (sqrt_pos.1 hB).le, signedSlot_sq (sign a i) u _ v]
  unfold referenceViscosity dampingDenominator
  field_simp
  have : ‖r‖ ≤ M * (3 * M + 2) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    rw [hsq, mul_pow]
    gcongr
    linarith [pow_le_pow_left₀ (abs_nonneg s) hs 2, sq_abs s]
  have hdiff := (abs_norm_sub_norm_le N r).trans he1
  rw [dampingConstant, mul_div_assoc, mul_assoc 4 M, mul_assoc 4, ← mul_sub, abs_mul, abs_of_nonneg,
    sq_sub_sq, abs_mul, abs_of_nonneg]
  gcongr
  grind
  all_goals positivity
end
end FamilyData
end BasePhaseGeometry
-- === NavierStokes.HarmonicMeanInteraction ===
open WaveInteractionBounds
namespace HarmonicMeanInteraction
open HarmonicCalculus MeanIncrementBounds
open HarmonicResidual hiding Coefficients
open Complex
variable {D} [NormedAddCommGroup D] [NormedSpace ℝ D] {x : D} {j : ℤ} {h : Triple D} (a b : Coefficients D)
def blockAmplitude (b : HarmonicBlock D) n :=
  fun i ↦ realCoefficients $ b.velocity n i
def meanCross c (h : Triple D) b
    n :=
  crossCoefficients (contextFrame c n) (b.frequency n) (b.phase n) (b.angularFrequency n)
    (tripleField h n) (blockAmplitude b n)
section
variable {s : StripData D}
section
variable {κ} {c : Context D} (ho : OperatorBounds s c.operators κ)
include κ
def slowGeometry : Geometry s κ where
  radius := fun _ ↦ c.radius
  radial := fun n ↦ (contextFrame c n).radial
  angular := fun _ _ ↦ 0
  axial := fun n ↦ (contextFrame c n).axial
  radial_class := by
    convert ((unweighted_const s c.operators.eR).mono_exponent $ by simp [ho.kappa_nonneg]).add $ (ho.radialProfile.coefficient_smul $ unweighted_const s c.operators.vR).band_smul ho.radialFrequency using 1 <;> simp [contextFrame, smul_smul]
  axial_class := by
    simpa [contextFrame, ho.epsilon_eq] using (unweighted_const s c.operators.eZ).band_smul $ bandBound_rpow s 1
  inverse_radius_class := ho.invRadius
def slowNormal (Φ : ℕ → D → ℝ) n x :=
  phaseNormal ((slowGeometry ho).radius n) ((slowGeometry ho).radial n)
    ((slowGeometry ho).angular n) ((slowGeometry ho).axial n) (Φ n) x
end
end
theorem tripleField_smooth {U} (hh : SmoothTriple U h) n i :
    SmOn (tripleField h n · i) U := by
  cases hh
  fin_cases i <;> apply_rules [ofRealCLM.contDiff.comp_contDiffOn]
end HarmonicMeanInteraction
-- === NavierStokes.HarmonicWaveInteraction ===
namespace HarmonicWaveInteraction
open HarmonicResidual hiding Coefficients
open Set HarmonicCalculus HarmonicMeanInteraction ContinuousLinearMap Complex AddMonoidAlgebra Finset
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {F : Type*} {s : StripData D} {U : Set D} {kp : ℤ} [NormedAddCommGroup F] [NormedSpace ℝ F] (b : HarmonicBlock D) (j : ℤ) (n : ℕ)
abbrev _root_.NavierStokes.meanProjection := fst ℝ D ℝ
abbrev zeroSection : LinR D (D × ℝ) := inl ℝ D ℝ
theorem smooth_zeroSection {f : D × ℝ → F}
    (hf : SmOn f (liftDomain U)) : SmOn (fun x ↦ f (x, 0)) U :=
  hf.comp (by fun_prop) fun _ ↦ id
def productStrip (s : StripData D) := s.pullback meanProjection
def fullPhase n (p : D × ℝ) :=
  b.phase n p.1 + ((b.angularFrequency n : ℝ) / b.frequency n) * p.2
def phaseAngle n (p : D × ℝ) :=
  b.frequency n * b.phase n p.1 + (b.angularFrequency n : ℝ) * p.2

theorem carrier_fullPhase (j : ℤ) (n : ℕ) (hk : b.frequency n ≠ 0) (x : D × ℝ) :
    carrier (b.frequency n * (j : ℝ)) (fullPhase b n) x =
      character j (phaseAngle b n x) := by
  unfold fullPhase phaseAngle
  simp [← character_eq_carrier]
  field_simp
def amplitude x := fun i ↦ blockAmplitude b n i j x
def singleMode p :=
  vectorField (fun i ↦ single j fun x ↦ amplitude b j n x i)
    (b.frequency n) (b.phase n) (b.angularFrequency n) p
def ModeSolenoidal (s : StripData D) c
    b :=
  ∀ j, j ≠ 0 → ∀ n p, p.1 ∈ s.domain →
    cylindricalDivergence (c.radius ·.1)
      (liftDirection (contextFrame c n).radial)
      angularDirection
      (liftDirection (contextFrame c n).axial)
      (singleMode b j n) p = 0
export HarmonicResidual (along_fst)
def orderedKernel (g : Frame D) k Φ kp l
    (a b : D → ComplexVector) x i :=
  a x 0 * derivativeCoefficient g.radial k Φ l (b · i) x +
    (a x 1 / (g.radius x : ℂ)) *
      ((((l * kp : ℤ) : ℂ) * I) * b x i + angularGenerator (b x) i) +
    a x 2 * derivativeCoefficient g.axial k Φ l (b · i) x
def ZeroMode (b : HarmonicBlock D) :=
  ∀ n i, b.velocity n i 0 = 0
theorem amplitude_zero {b : HarmonicBlock D} (hb : ZeroMode b) n :
    amplitude b 0 n = 0 := by
  ext
  unfold amplitude blockAmplitude ZeroMode at *
  simp_all
theorem band_support_range {a : Coefficients D} {N} (ha : BandLimited a N) :
    a.support ⊆ Icc (-(N : ℤ)) N :=
  fun j ↦ by grind [BandLimited]
theorem transport_convolution g k Φ
    kp {a} b {K}
    (ha : ∀ i, (a i).support ⊆ K) m (x : D) i :
    transport g k Φ kp a b i m x =
      ∑ j ∈ K, orderedKernel g k Φ kp (m - j)
        (fun y r ↦ a r j y) (fun y r ↦ b r (m - j) y) x i := by
  simp [transport, mul_assoc, convolution_apply_on _ _ $ ha _, ← sum_add_distrib]
  congr! 1
  fin_cases i
  all_goals
    simp [orderedKernel, angularGenerator]
    ring
def withCarrier (carrierData b : HarmonicBlock D) :
    HarmonicBlock D := { carrierData with velocity := b.velocity, pressure := b.pressure }
variable (c) (u : State D) (a b : HarmonicBlock D)
def addBlock : HarmonicBlock D := { a with
  velocity := fun n i ↦ a.velocity n i + b.velocity n i
  pressure := fun n ↦ a.pressure n + b.pressure n }
theorem blockAmplitude_addBlock n :
    blockAmplitude (addBlock a b) n = blockAmplitude a n + blockAmplitude b n := by
  funext
  apply realCoefficients_add
def nonlinearCoefficients (a b : HarmonicBlock D) :=
  fun n ↦
    let tr := transport (contextFrame c n) (a.frequency n) (a.phase n) (a.angularFrequency n)
    let A := blockAmplitude a n
    let B := blockAmplitude b n
    tr A B + tr B A + tr B B
theorem coefficient_eq_of_field_eq_at a b k (Φ : D → ℝ) (hkp : kp ≠ 0) j x (he : ∀ θ, field a k Φ kp (x, θ) = field b k Φ kp (x, θ)) : a j x = b j x := by
  simp_all [← extract_field _ k Φ hkp, extract]
def linearCoefficients
    (carrierData b : HarmonicBlock D) :=
  fun n ↦ linearResidual (contextFrame c n)
    (carrierData.frequency n) (carrierData.phase n) (carrierData.angularFrequency n)
    (constantVector $ contextBase c n)
    (blockAmplitude b n) $ realCoefficients $ b.pressure n
def interactionBlock : HarmonicBlock D := { a with
  velocity := fun n i ↦ nonconstant
    $ realCoefficients (meanCross c u.mean (withCarrier a b) n i + nonlinearCoefficients c a b n i)
  pressure := 0 }
def linearGoodBlock
    (g : BlockCoefficients D) :
    HarmonicBlock D := { a with
  velocity := fun n i ↦ nonconstant
    $ realCoefficients $ linearCoefficients c a b n i - g n i
  pressure := 0 }
theorem residualBlock_wave_update_split (hU : IsOpen U)
    c u0 u1 (he : u1.mean = u0.mean)
    (a b) G g A0q
    n (hr : SmOn (contextFrame c n).radial U)
    (hPhiq : SmOn (a.phase n) U)
    (hB : ∀ i, SmOn (contextBase c n · i) U)
    (hM : ∀ i, SmOn (stateMean u0 n · i) U)
    (ha : ∀ i, SmoothCoefficients U $ a.velocity n i)
    (hb : ∀ i, SmoothCoefficients U $ b.velocity n i)
    (hp : SmoothCoefficients U $ a.pressure n)
    (hq : SmoothCoefficients U $ b.pressure n)
    (hx : x ∈ U) j (i) :
    (residualBlock c u1 (addBlock a b) (G + g) A0q).velocity n i j x -
      (residualBlock c u0 a G A0q).velocity n i j x =
      (linearGoodBlock c a b g).velocity n i j x + (interactionBlock c u0 a b).velocity n i j x := by
  set f := contextFrame c n
  let k := a.frequency n
  set Φ := a.phase n
  let kp := a.angularFrequency n
  let P := realCoefficients $ a.pressure n

  let e0 := constantVector $ contextBase c n + stateMean u0 n
  unfold residualBlock linearGoodBlock interactionBlock LabelData.waveResidualCoefficients
  by_cases hj : j = 0
  simp [hj, nonconstant]
  let N0q := nonlinearResidual f k Φ kp e0 (blockAmplitude a n) P
  let N1 := nonlinearResidual f k Φ kp e0 (blockAmplitude a n + blockAmplitude b n) (P + realCoefficients (b.pressure n))
  let ev := AddMonoidAlgebra.mapRingHom ℤ (Pi.evalRingHom (fun _ ↦ ℂ) x)
  have ec X Y (h : ∀ j, EqOn (X j) (Y j) U) : ev X = ev Y ∧ ∀ V, ev (differentiate V k Φ X) = ev (differentiate V k Φ Y) :=
    by constructor <;> intros <;> ext <;> simp [ev, derivativeCoefficient, along_congr hU (h _) hx, h _ hx]
  have d0 V {c e} (hc : SmoothCoefficients U c) (he : SmoothCoefficients U e) := ec (differentiate V k Φ (c + e)) (differentiate V k Φ c + differentiate V k Φ e) fun j y hy ↦ by
    simp [derivativeCoefficient, along, fderiv_add ((hc j).contDiffAt_open hU hy).diffAt ((he j).contDiffAt_open hU hy).diffAt]
    ring
  have ang (c e : Coefficients D) :
      angularDifferentiate kp (c + e) = angularDifferentiate kp c + angularDifferentiate kp e := by
    ext
    simp [mul_add]
  have e0s r : e0 r = constantVector _ r + constantVector _ r := AddMonoidAlgebra.single_add ..
  have hd m := congrArg (·.coeff m) (show ev (N1 i) =
        ev (N0q i + linearCoefficients c a b n i + crossCoefficients f k Φ kp (stateMean u0 n) (blockAmplitude (withCarrier a b) n) i + nonlinearCoefficients c a b n i) by
      fin_cases i <;> simp (maxDischargeDepth := 3) [N1, N0q, P, e0s, withCarrier, linearCoefficients, constantVector, crossCoefficients, blockAmplitude, nonlinearResidual, nonlinearCoefficients, linearResidual, scalarLaplacian,
        vectorLaplacian, transport, gradient, angularGenerator, ang, d0, SmoothCoefficients.realCoefficients, ha, hb, hp, hq, smoothCoefficients_constant, hB, hM, SmoothCoefficients.differentiate hU hr hPhiq, SmoothCoefficients.differentiate hU (V := f.axial) contDiffOn_const hPhiq] <;> ring)
  simp only [ofBlock, addBlock, realCoefficients_add, stateMean, he, nonconstant_apply_of_ne _ hj]
  change realCoefficients (N1 i - _ - _) j x - realCoefficients (N0q i - _ - _) j x = _
  simp_all [ev, meanCross, withCarrier, stateMean]
  ring
open LaurentPolynomial
theorem modeSolenoidal_of_full c
    b
    (hPhiq : ∀ n, SmOn (b.phase n) s.domain)
    (hkp : ∀ n, b.angularFrequency n ≠ 0)
    (hb : ∀ n i, SmoothCoefficients s.domain $ b.velocity n i)
    (hdiv : ∀ n p, p.1 ∈ s.domain →
      cylindricalDivergence (c.radius ·.1)
        (liftDirection (contextFrame c n).radial)
        angularDirection
        (liftDirection (contextFrame c n).axial)
        (fun q i ↦ (b.oscillation n q i : ℂ)) p = 0) : ModeSolenoidal s c b := by
  simp only [HarmonicBlock.oscillation, ← field_realCoefficients] at hdiv
  intro j _ n p hp
  have hb' i := (hb n i).realCoefficients
  let g := contextFrame c n
  let k := b.frequency n
  let Φ := b.phase n
  let kp := b.angularFrequency n
  let divCoeffs (v : VectorCoefficients D) :=
    let invR := constantCoefficient fun x ↦ (c.radius x)⁻¹
    differentiate g.radial k Φ (v 0) + invR * v 0 +
      invR * angularDifferentiate kp (v 1) + differentiate g.axial k Φ (v 2)
  let a := blockAmplitude b n
  let w i := single j $ a i j
  have field_div v (hv : ∀ i, SmoothCoefficients s.domain $ v i) : EqOn (field (divCoeffs v) k Φ kp)
        (cylindricalDivergence (c.radius ·.1) (liftDirection g.radial)
          angularDirection (liftDirection g.axial) (vectorField v k Φ kp)) (liftDomain s.domain) := by
    intro q hx
    unfold divCoeffs cylindricalDivergence vectorField
    simp_all [field_mul, field_differentiate s.isOpen_domain, field_angularDifferentiate s.isOpen_domain, Φ]
  erw [← field_div w ?_ hp, show divCoeffs w = single j (divCoeffs a j) by
      ext m x
      by_cases m = j
      all_goals
        unfold w divCoeffs constantCoefficient
        simp_all [derivativeCoefficient, along, -single_eq_C_mul_T], field, evaluate_single]
  apply mul_eq_zero_of_left
  apply coefficient_eq_of_field_eq_at _ 0 k Φ $ hkp n
  intro
  rw [field_div a hb' ?_]
  apply hdiv
  assumption
  assumption
  intro i l
  erw [Finsupp.single_apply]
  split_ifs
  apply hb'
  exact contDiffOn_const
variable (g) (k : ℝ) (Φ : D → ℝ) (kp l : ℤ)
theorem orderedKernel_zero_left b x i :
    orderedKernel g k Φ kp l 0 b x i = 0 := by
  simp [orderedKernel]
theorem orderedKernel_zero_right a x i :
    orderedKernel g k Φ kp l a 0 x i = 0 := by
  unfold orderedKernel derivativeCoefficient along
  simp
end HarmonicWaveInteraction
end

noncomputable section
open Filter Function Set CylindricalResidual LinearWaveResidual MeanIncrementBounds TransportPrimitive
def TranslationOn {D E : Type*} [Add D] (Ω : Set D) (z : D) (f : D → E) : Prop :=
  ∀ x ∈ Ω, f (x + z) = f x
open HarmonicCalculus
namespace TranslationOn

open CurlClassBounds
variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {z : D} {E : Type} {Ω : Set D} {f : D → E}
theorem const (c : E) : TranslationOn Ω z fun _ ↦ c := fun _ _ ↦ rfl
theorem component {ι : Type} {F : ι → Type} {f : D → ∀ i, F i}
    (hf : TranslationOn Ω z f) i : TranslationOn Ω z (f · i) :=
  by grind [TranslationOn]
theorem tsum_reindex [AddCommMonoid E] [TopologicalSpace E] {a : I → D → E}
    (e : I ≃ I) (h : ∀ i x, x ∈ Ω → a (e i) (x + z) = a i x) :
    TranslationOn Ω z (fun x ↦ ∑' i, a i x) :=
  fun x hx ↦ (e.tsum_eq _).symm.trans $ tsum_congr (h · x hx)
variable [NormedAddCommGroup E] [NormedSpace ℝ E] (hOm : IsOpen Ω)
theorem along {V} (hf : TranslationOn Ω z f)
    (hV : TranslationOn Ω z V) (hOm : IsOpen Ω) :
    TranslationOn Ω z (along V f) := fun x hx ↦
  DFunLike.congr (fderiv_eq hOm hf hx) (hV x hx)
include hOm

section
variable {R Vr Vth Vz} (hR : TranslationOn Ω z R) (hr : TranslationOn Ω z Vr)
    (hth : TranslationOn Ω z Vth) (hz : TranslationOn Ω z Vz)
include hR hr hth hz

theorem phaseNormal_translation {Φ}
    (hPhiq : TranslationOn Ω z Φ) :
    TranslationOn Ω z (phaseNormal R Vr Vth Vz Φ) := by
  intro x hx
  simp_all [phaseNormal, hPhiq.along _ hOm x, hR x]
theorem cylindricalCurl_translation {a : D → ComplexVector}
    (ha : TranslationOn Ω z a) :
    TranslationOn Ω z (cylindricalCurl R Vr Vth Vz a) := by
  intro x hx
  simp_all [cylindricalCurl, hR x, ha x, (ha.component _).along _ hOm x]
end

theorem realizedCoefficient_translation K {R Φ Vr Vth Vz} {a : D → ComplexVector}
    (hR : TranslationOn Ω z R) (hr : TranslationOn Ω z Vr)
    (hth : TranslationOn Ω z Vth) (hz : TranslationOn Ω z Vz)
    (hPhiq : TranslationOn Ω z Φ) (ha : TranslationOn Ω z a) :
    TranslationOn Ω z (realizedCoefficient K R Vr Vth Vz Φ a) := fun x hx ↦
  congrArg₂ HAdd.hAdd (ha x hx) $ congrArg (_ • _ • ·) $ cylindricalCurl_translation hOm hR hr hth hz
    (fun x hx ↦ congrArg₂ normalCoefficient (phaseNormal_translation hOm hR hr hth hz hPhiq x hx) $ ha x hx) x hx
end TranslationOn

-- === NavierStokes.LiftedMeanResidual ===
open ContinuousLinearMap
namespace LiftedMeanResidual
open Matrix CorrectionState.State Pi CorrectionState
open HarmonicResidual hiding gradient linearResidual nonlinearResidual transport
section
open MeanIncrementBounds.Operators State
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {U : Set D} {g : D × ℝ → ℝ} {V : D → D} [NormedAddCommGroup E] [NormedSpace ℝ E]
def period : ℝ := 2 * Real.pi
export HarmonicResidual (liftDirection angularDirection)
def liftScalar (f : D → ℝ) (p : D × ℝ) : ℝ := f p.1
theorem liftScalar_smooth {f} (hf : SmOn f U) :
    SmOn (liftScalar f) $ liftDomain U :=
  hf.comp contDiffOn_fst Subset.rfl
def PeriodicOn (U : Set D) (f : D × ℝ → E) : Prop :=
  ∀ x ∈ U, ∀ θ, f (x, θ + period) = f (x, θ)
theorem PeriodicOn.theta {U} (hU : IsOpen U) {f : D × ℝ → E}
    (hf : PeriodicOn U f) : PeriodicOn U (along angularDirection f) := by
  intro x hx θ
  simpa using TranslationOn.along (z := (0, period)) (by
      intro ⟨y, t⟩ hp
      simpa using hf y hp t)
    (fun _ _ ↦ rfl) (liftDomain_open hU) (x, θ) hx
variable (o : Operators D)
section
variable (n)
def radialVector (x : D) : D :=
  o.eR + (o.radialFrequency n * o.radialProfile x) • o.vR
def axialVector (_x : D) : D :=
  o.epsilon n • o.eZ
def temporalVector (_x : D) : D :=
  o.fastCoefficient n • o.vT - o.epsilon n • o.eT
end
section
variable (c : Context D) (n)
def radialDirection : D × ℝ → D × ℝ :=
  liftDirection $ radialVector c.operators n
def axialDirection : D × ℝ → D × ℝ :=
  liftDirection $ axialVector c.operators n
def timeDirection : D × ℝ → D × ℝ :=
  liftDirection $ temporalVector c.operators n
def complexBase (x : D × ℝ) : ComplexVector :=
  contextBase c n x.1
end
def fullResidual (c : Context D) (u : State D) : Oscillation D := stateFullResidual c u
def angularMeanVector (f : Oscillation D) : MeanVector D :=
  fun n x i ↦ angularAverage (fun k p ↦ f k p i) n x
def Averaged (U : Set D) (f : D × ℝ → ℝ) (m : D → ℝ) : Prop :=
  SmOn f (liftDomain U) ∧ EqOn (fun x ↦ SmoothLoop.angularMean (fun θ ↦ f (x, θ))) m U

namespace Averaged
open HarmonicResidual
variable {f g : D × ℝ → ℝ} {a b : D → ℝ}

section
variable (hf : Averaged U f a)
include hf
theorem add (hg : Averaged U g b) :
    Averaged U (fun p ↦ f p + g p) (fun x ↦ a x + b x) :=
  ⟨hf.1.add hg.1, fun _ hx ↦ by simp_all [Averaged, EqOn, SmoothLoop.angularMean_add,
    continuous_parameter_slice hf.1.continuousOn hx, continuous_parameter_slice hg.1.continuousOn hx]⟩

theorem sub (hg : Averaged U g b) :
    Averaged U (fun p ↦ f p - g p) (fun x ↦ a x - b x) := by
  simpa [sub_eq_add_neg] using hf.add ⟨hg.1.neg, fun x hx ↦ by simp [SmoothLoop.angularMean, neg_div, ← hg.2 hx]⟩

theorem left_mul {r} (hr : SmOn r U) :
    Averaged U (fun p ↦ r p.1 * f p) (fun x ↦ r x * a x) :=
  ⟨(liftScalar_smooth hr).mul hf.1, fun x hx ↦ by simp [SmoothLoop.angularMean_const_mul, hf.2 hx]⟩

theorem scale c :
    Averaged U (fun p ↦ c * f p) (fun x ↦ c * a x) := hf.left_mul contDiffOn_const

theorem directional (hU : IsOpen U) {V} (hV : SmOn V U) :
    Averaged U (along (liftDirection V) f) (along V a) := by
  have := liftDomain_open hU
  constructor
  exact contDiffOn_along this (liftDirection_smooth hV) hf.1
  intro _ hx
  rw [← along_congr hU hf.2 hx]
  simp [along, SmoothLoop.angularMean, ← period.eq_1, div_eq_inv_mul, ((parameterIntegral_hasFDerivAtOn hU hf.1 0 period hx).const_mul period⁻¹).fderiv,
    intervalIntegral_apply $ (continuous_parameter_slice (f := parameterDerivative f) ((hf.1.continuousOn_fderiv_of_isOpen this $ by simp).clm_comp continuousOn_const) hx).intervalIntegrable _ _]
  left
  rfl

end

theorem angular (hU : IsOpen U) (hf : SmOn f (liftDomain U)) (hp : PeriodicOn U f) :
    Averaged U (along angularDirection f) 0 := by
  rcases liftDomain_open hU with hL
  constructor
  exact contDiffOn_along hL contDiffOn_const hf
  intro x hx
  simp [SmoothLoop.angularMean, ← period.eq_1, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun θ ↦ along angularDirection f (x, θ)) (fun θ _ ↦
    ((hf.contDiffAt_open hL (x := (x, θ)) hx).diffAt.hasFDerivAt.comp θ $ hasFDerivAt_prodMk_right x θ).hasDerivAt)
    $ (continuous_parameter_slice (contDiffOn_along hL contDiffOn_const hf).continuousOn hx).intervalIntegrable 0 period, ← hp x hx 0]
end Averaged

open LinearWaveResidual (nonlinearResidual)

section
variable (f n x)
theorem dr_eq_along : o.dr f n x = along (radialVector o n) (f n) x := by
  unfold dr graphDerivative radialVector along
  simp
  ring
theorem dz_eq_along : o.dz f n x = along (axialVector o n) (f n) x := .symm $ map_smul ..
theorem time_eq_along : o.time f n x = along (temporalVector o n) (f n) x := by
  unfold time fastTime slowTime temporalVector along
  simp
  ring
end
theorem complexBase_eq (c : Context D) n :
    complexBase c n = realLift (baseLift c n) := by
  funext p i
  fin_cases i <;> rfl
theorem totalVelocity_eq c (u : State D) n :
    u.totalVelocity c n = fun p ↦ baseLift c n p + perturbation u n p := by
  funext p i
  unfold totalVelocity
  simp [add_assoc]
  fin_cases i <;> rfl
theorem tripleVector_smooth {m} (hm : SmoothTriple U m) n i :
    SmOn (tripleVector m n · i) U := by
  cases hm
  fin_cases i <;> apply_assumption
structure MeanHypotheses (U : Set D) (c : Context D) (u : State D) : Prop where
  isOpen : IsOpen U
  radius_smooth : SmOn c.radius U
  radius_ne : ∀ x ∈ U, c.radius x ≠ 0
  profile_smooth : SmOn c.operators.radialProfile U
  base_smooth : SmoothTriple U c.base
  mean_smooth : SmoothTriple U u.mean
  pressure_smooth : SmoothOn U u.pressure
  oscillation_smooth : ∀ n i, SmOn (u.oscillation n · i) $ liftDomain U
  oscillatoryPressure_smooth : ∀ n, SmOn (u.oscillatoryPressure n) $ liftDomain U
  oscillation_periodic : ∀ n i, PeriodicOn U (u.oscillation n · i)
  oscillatoryPressure_periodic : ∀ n, PeriodicOn U $ u.oscillatoryPressure n
  oscillation_mean_zero : ∀ n x, x ∈ U → ∀ i,
    angularAverage (fun k p ↦ u.oscillation k p i) n x = 0
  oscillatoryPressure_mean_zero : ∀ n x, x ∈ U → angularAverage u.oscillatoryPressure n x = 0
  base_divergence : ∀ n p, p ∈ liftDomain U → cylindricalDivergence
    (liftScalar c.radius) (radialDirection c n) angularDirection (axialDirection c n)
      (baseLift c n) p = 0
  total_divergence : ∀ n p, p ∈ liftDomain U → cylindricalDivergence
    (liftScalar c.radius) (radialDirection c n) angularDirection (axialDirection c n)
      (u.totalVelocity c n) p = 0
  base_error_continuous : ∀ n x, x ∈ U → ∀ i, Continuous fun θ ↦ u.errBase n (x, θ) i
  excluded_continuous : ∀ n x, x ∈ U → ∀ i, Continuous fun θ ↦ u.errors.total n (x, θ) i
variable {c : Context D} {u : State D}
set_option maxHeartbeats 800000 in
open SmoothLoop Averaged MeanHypotheses ContDiffOn in
theorem angularMean_fullGoodResidual {c u}
    (H : MeanHypotheses U c u) n {x} (hx : x ∈ U) i :
    angularMeanVector (stateGoodResidual c u) n x i = u.meanGoodResidual c n x i := by
  have : Continuous fun θ ↦ virtualDivergence c n (x, θ) i := by
    continuity
  show angularMean _ = _
  have base i : SmOn (baseLift c n · i) _ :=
    liftScalar_smooth $ tripleVector_smooth H.base_smooth n i
  have hreal := show Averaged U (stateNonlinearResidual c u n · i) _ by
    have G : (contextFrame c n).Regular U :=
      ⟨radius_smooth H, radius_ne H, by have := profile_smooth H; unfold SmOn at *; fun_prop, contDiffOn_const, contDiffOn_const⟩
    rcases isOpen H with hOpen
    have ha j : Averaged U (perturbation u n · j) _ :=
      add ⟨liftScalar_smooth $ tripleVector_smooth H.mean_smooth n j, fun y _ ↦ angularMean_const $ tripleVector u.mean n y j⟩ ⟨oscillation_smooth H n j, (oscillation_mean_zero H n · · j)⟩
    rcases add ⟨liftScalar_smooth $ pressure_smooth H n, fun y _ ↦ angularMean_const $ pressure u n y⟩ ⟨oscillatoryPressure_smooth H n, oscillatoryPressure_mean_zero H n⟩ with hp
    have haper j : PeriodicOn U (perturbation u n · j) := fun x hx θ ↦ congrArg (_ + ·) $ oscillation_periodic H n j x hx θ
    have hs j := (ha j).1
    have hJ j k : Averaged U (fun p ↦ (baseLift c n p j + perturbation u n p j) * perturbation u n p k + perturbation u n p j * baseLift c n p k)
        (![![radialRadial, thetaRadial, axialRadial], ![thetaRadial, radialAngular, thetaAxial],
          ![axialRadial, thetaAxial, axialAxial]] j k c.base u.mean n + covariance u j k n) := ⟨by unfold SmOn at *; fun_prop, fun y hy ↦ by
      have ho l := continuous_parameter_slice (oscillation_smooth H n l).continuousOn hy
      rcases oscillation_mean_zero H n y hy with hz
      simp (disch := continuity) [baseLift, perturbation, mul_add, add_mul, angularMean_add]
      fin_cases j, k
      all_goals simp_all [tripleVector, radialRadial, thetaRadial, axialRadial,
        radialAngular, thetaAxial, axialAxial, angularMean, covariance, bilinearCovariance, angularAverage]
      all_goals field_simp; ring⟩
    rcases inv G.radius G.radius_ne with hR
    rcases ha i with ha
    have ht j := angular hOpen (hs j) $ haper j
    let r := directional ha hOpen G.radial
    rcases sub (add (add (add (directional ha hOpen G.time) $ add (directional (hJ 0 i) hOpen G.radial) $
        left_mul (add (sub (scale (hJ 0 i) $ if i = 1 then 2 else 1) $ scale (hJ 1 1) $ if i = 0 then 1 else 0) $
          angular hOpen (add (hJ 1 i) $ scale hp $ if i = 1 then 1 else 0).1 fun x hx θ ↦ by simp [baseLift, liftScalar, haper _ x hx θ, oscillatoryPressure_periodic H n x hx θ]) hR) $ directional (add (hJ 2 i) $ scale hp $ if i = 2 then 1 else 0) hOpen G.axial)
      $ scale (directional hp hOpen G.radial) $ if i = 0 then 1 else 0)
      (scale (add (add (add (directional r hOpen G.radial) $ left_mul r hR) $ left_mul (add (angular hOpen (ht i).1 $ (haper i).theta hOpen) $
        add (add (scale (ht 1) $ if i = 0 then -2 else 0) $ scale (ht 0) $ if i = 1 then 2 else 0) $
        scale ha $ if i = 2 then 0 else -1) $ pow hR 2)
        $ directional (directional ha hOpen G.axial) hOpen G.axial) $ c.epsilon n) with h
    suffices he : EqOn (stateNonlinearResidual c u n · i) _ _ from
      ⟨congr h.1 he, EqOn.trans (fun y hy ↦ congrArg angularMean $ funext fun θ ↦ he hy) h.2⟩
    intro y hy
    rcases (liftDomain_open hOpen).mem_nhds hy with hN
    linear_combination (norm := skip) baseLift c n y i * base_divergence H n y hy - totalVelocity u c n y i * total_divergence H n y hy
    fin_cases i
    all_goals simp (maxDischargeDepth := 4) [totalVelocity_eq, stateNonlinearResidual, nonlinearResidual, linearResidual, gradient, transport, angularGenerator, cylindricalDivergence, cylindricalVectorLaplacian, cylindricalLaplacian,
        along, fderiv_fun_add, fderiv_fun_mul, fun j ↦ (contDiffAt (base j) hN).diffAt,
        fun j ↦ (contDiffAt (hs j) hN).diffAt, (contDiffAt hp.1 hN).diffAt]
    all_goals ring1!
  have :=
    continuous_parameter_slice hreal.1.continuousOn hx
  have := base_error_continuous H n x hx
  have := excluded_continuous H n x hx
  simp (disch := fun_prop) [stateGoodResidual, stateFullResidual, sub_eq_add_neg, angularMean_add, hreal.2 hx]
  fin_cases i
  all_goals simp [reducedMeanResidual, radialResidual, State.gr, MeanIncrementBounds.gr, State.thetaResidual,
      MeanIncrementBounds.thetaResidual, State.axialResidual, MeanIncrementBounds.axialResidual,
      time_eq_along, radialDiv, viscosity,
      funext (dr_eq_along _ _ n), funext (dz_eq_along _ _ n),
      virtualDivergence, angularMean, meanGoodResidual, angularAverage, vecHead, vecTail]
  all_goals field_simp; ring1!
end
end LiftedMeanResidual

open PhysicalMeanDomain (slowDomain) in
variable {S} [NormedAddCommGroup S] [NormedSpace ℝ S] {U} in
theorem StateMomentBalances.AuxiliaryAverage.torus_slice_continuous {f : PressureStream.Lift S → ℝ}
    (hf : SmOn f $ slowDomain U) {x : ℝ × S} (hx : x.2 ∈ U) :
    Continuous (fun Y ↦ f ((x.1, x.2), Y)) := hf.continuousOn.comp_continuous
    (by fun_prop) fun _ ↦ hx

-- === NavierStokes.MeanChartCompatibility ===
namespace MeanChartCompatibility
open Complex MeanRankUpdate Real TemporalMeanUpdate FourierAlias PhysicalMeanDomain StateMomentBalances.AuxiliaryAverage TorusAverages
open ChartScales hiding rho
open PressureStream
variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T] (l : ℝ) (P : LinR S T) (h : ℝ)
theorem interiorCutoff_scale {l} (hl : l ≠ 0) a b x :
    interiorCutoff (l * a) (l * b) (l * x) =
      interiorCutoff a b x := by
  unfold interiorCutoff cutoff
  field_simp
theorem rho_scale {l a b : ℝ} (hl : 0 < l) (hab : a < b) (x : ℝ) :
    rho (mul_lt_mul_of_pos_left hab hl) (l * x) =
      l⁻¹ * rho hab x := by
  have hB t : meanBump (mul_lt_mul_of_pos_left hab hl) (l * t) =
      1 * meanBump hab t := by
    simp [ContDiffBump.apply, meanBump]
    grind
  simp [rho, ContDiffBump.normed_def, hB, integral_rescale hl hB]
  ring
theorem powerChart_scale {l a} (hl : 0 < l) (ha : 0 < a) d r :
    powerChart d (l * a) (l * r) = l ^ d * powerChart d a r := by
  unfold powerChart
  rw [← mul_rpow hl.le $ le_of_lt $ positiveRadius_pos (by positivity) r]
  unfold positiveRadius
  field_simp
theorem mul_rpow_pos_left {l} (hl : 0 < l) (r d : ℝ) :
    (l * r) ^ d = l ^ d * r ^ d := by
  rcases le_or_gt 0 r with hr | hr
  exact mul_rpow hl.le hr
  simp [rpow_def_of_neg, mul_neg_of_pos_of_neg hl hr, rpow_def_of_pos hl, hr, log_mul hl.ne' hr.ne, add_mul, Real.exp_add]
  ring
theorem radialJacobian_scale {l} (hl : 0 < l) d R :
    l * radialJacobian d (l * R) = l ^ d * radialJacobian d R := by
  grind [radialJacobian, mul_rpow_pos_left, rpow_sub_one]
def coverPull (k : ℕ) (u : ℝ) (f : Lift T → ℝ) : Lift S → ℝ :=
  fun x ↦ u * f ((l * x.radialCoord, P x.slowPair), coverMap k x.2)

theorem torusAverage_coverPull_fiber k u {U f} p
    (hf : SmOn f (slowDomain U)) (hp : PeriodicOn U f) (hq : P p.2 ∈ U)
    {g} (he : ∀ Y, g (p, Y) = coverPull l P k u f (p, Y)) :
    torusAverage g p = u * torusAverage f (l * p.1, P p.2) :=
  torusAverage_congr_slice he ▸ (torusMean_smul u _).trans (congrArg _ $ by
    simp [coverPower_iterate]
    exact squareAverage_covering_iterate
      (torus_slice_continuous hf (x := (l * p.1, _)) hq) (hp _ _ hq) k)
def sourceMoment m (f : Lift S → ℝ) s :=
  pressureMass (fun z ↦ z.1.1 ^ m * f z) s
def _root_.NavierStokes.TemporalStateCoherence.clock n i :=
  Tg ^ i * Q n ^ (1 + h)
theorem _root_.NavierStokes.TemporalStateCoherence.clock_pos n i :
    0 < TemporalStateCoherence.clock h n i :=
  mul_pos (pow_pos Tg_pos _) $ rpow_pos_of_pos (Q_pos n) _

def temporalAtIndex n i
    f (z : Lift S) :=
  -(TemporalStateCoherence.clock h n i)⁻¹ * temporalInverse (centered f) z
theorem increment_scale {l u ell U} (hl : l ≠ 0) (hu : u ≠ 0) (hell : ell ≠ 0) (hU : U ≠ 0) lam C a b d r channel :
    increment channel lam C a b (l * ell) (u * U)
      (scaleDebt l u d) (l * r) =
        u * increment channel lam C a b ell U d r := by
  simp [increment]
  rw [show normalizeDebt (l * ell) (u * U) _ =
        normalizeDebt ell U d by
    ext i
    fin_cases i
    all_goals
      unfold normalizeDebt scaleDebt
      simp
      field_simp]
  simp_all [scaleField, mul_div_mul_left, mul_assoc]
def radialFrequency (n i : ℕ) (d M : ℝ) : ℝ :=
  M * Lambda ^ i * Q n ^ (d / 2)
/-- Rescale a slow point in radius, time, axial order. -/
abbrev absoluteSlow (h q : ℝ) (x : SlowPoint) : SlowPoint :=
  SlotColoring.scaleSlow (CoordinateAlgebra.D h) q x

open PhysicalResidualNaturality (scalarEquiv) in
section
variable {q : ℝ} (hq : 0 < q)
/-- The same slow coordinate scales serve absolute, band, and native readouts. -/
def slowChart {q : ℝ} (hq : 0 < q) : EquivR SlowPoint SlowPoint :=
  (scalarEquiv (√q) (by positivity)).prodCongr
    ((scalarEquiv q hq.ne').prodCongr (scalarEquiv (q ^ CoordinateAlgebra.D h) (by positivity)))

def meanChart (i : ℕ) : EquivR MeanPoint MeanPoint :=
  (slowChart h hq).prodCongr (coverPower i).symm

end
theorem meanChart_apply {q} (hq : 0 < q) i (x : MeanPoint) :
    meanChart h hq i x = (absoluteSlow h q x.1, (coverPower i).symm x.2) := rfl

theorem meanChart_symm_apply {q} (hq : 0 < q) i (x : MeanPoint) :
    (meanChart h hq i).symm x =
      ((x.1.1 / Real.sqrt q, (x.1.2.1 / q, x.1.2.2 / q ^ CoordinateAlgebra.D h)),
        coverPower i x.2) := rfl
theorem sourceMoment_coverPull {l} (hl : 0 < l) (P : LinR S T)
    k m u {f}
    (hf : Sm f) (hp : TorusPeriodicLift f) s :
    sourceMoment m (coverPull l P k u f) s =
      (u / l ^ (m + 1)) * sourceMoment m f (P s) := by
  simp [sourceMoment, pressureMass, torusAverage_slow_mul (·.1 ^ m), torusAverage_coverPull_fiber l P k u (U := univ) _
    hf.contDiffOn fun r s _ ↦ hp r s, div_eq_mul_inv, ← inv_pow]
  apply moment_rescale _ m
  intro
  field_simp
  positivity
open TorusInverse SmoothFamilyTorusInverse UniformFourierAlias TemporalStateCoherence RadialAlias
theorem temporalAtIndex_periodic (n i) (f : Lift S → ℝ) :
    TorusPeriodicLift $ temporalAtIndex h n i f := fun _ _ _ _ ↦
  congrArg (_ * ·.re) $ directionalInverse_periodic ..
def fastAtIndex (h : ℝ) n i f
    (z : Lift S) :=
  (Tg ^ i * Q n ^ (1 + h)) *
    graphDz ((0 : S), vector .temporal) f z
variable [FiniteDimensional ℝ S] {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hab : a < b)
theorem temporalAtIndex_fast_cancellation h n i {f : Lift S → ℝ} (hf : Sm f) (hp : TorusPeriodicLift f) z :
    fastAtIndex h n i (temporalAtIndex h n i f) z = -centered f z := by
  choose hF hP h0 using centered_fourier hf hp
  erw [fastAtIndex, ← clock, graphDz, (((_ : ℝ) • reCLM).hasFDerivAt.comp z ((inverse_smooth .temporal hF hP).diff z).hasFDerivAt).fderiv]
  have := congrFun (inverse_solves .temporal hF hP h0) z
  simp_all [directionalDeriv, complexify, clock_pos, ne_of_gt]
include hl ha hab
theorem physicalCutoff_scale d r :
    physicalCutoff d (l * a) (l * b) (l * r) = physicalCutoff d a b r ∧
    deriv (physicalCutoff d (l * a) (l * b)) (l * r) =
      l⁻¹ * deriv (physicalCutoff d a b) r := by
  simp [show physicalCutoff d a b = (physicalCutoff d (l * a) (l * b) $ l * ·) by
    ext
    unfold physicalCutoff
    rw [powerChart_scale, mul_rpow, mul_rpow, interiorCutoff_scale]
    positivity
    all_goals linarith, deriv_comp_mul_left, hl.ne']
end MeanChartCompatibility

-- === NavierStokes.PhysicalResidualBridge ===
namespace PhysicalResidualBridge
open AxisymmetricFields ChartScales CoordinateAlgebra CorrectionState GraphCalculus LiftedMeanResidual MeanChartCompatibility PhysicalGraphBounds Real
open AxisymmetricResidual hiding scalarLaplacian
variable {t q} {u : VelocityField} {P : PressureField} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
structure ScaledGraph where
  radialScale : ℝ
  velocityScale : ℝ
  epsilon : ℝ
  exponent : ℝ
  frequency : ℝ
  fastCoefficient : ℝ
  radialVector : Plane
  temporalVector : Plane
open HarmonicResidual
namespace ScaledGraph
variable (G : ScaledGraph) (x : WavePoint) (a : WavePoint → R3)
def map (p : SpaceTime) : WavePoint :=
  (((G.radialScale * p.2 0, (G.velocityScale * G.radialScale * G.epsilon * (1 - p.1),
       G.radialScale * G.epsilon * p.2 2)), (G.frequency * (G.radialScale * p.2 0) ^ G.exponent) • G.radialVector +
       (G.velocityScale * G.radialScale * G.fastCoefficient * p.1) • G.temporalVector),
    p.2 1)
def radius : ℝ := x.1.1.1
def radial : WavePoint :=
  liftDirection (fun q : MeanPoint ↦ ((1, 0), 0) +
    (G.frequency * radialSpeed G.exponent q.1.1) • ((0, 0), G.radialVector)) x
include G
def axial (x : WavePoint) : WavePoint :=
  liftDirection (fun _ : MeanPoint ↦ G.epsilon • ((0, (0, 1)), 0)) x
def temporal (x : WavePoint) : WavePoint :=
  liftDirection (fun _ : MeanPoint ↦ G.fastCoefficient • ((0, 0), G.temporalVector) -
    G.epsilon • ((0, (1, 0)), 0)) x
section
variable {p : SpaceTime} (hr : G.radialScale * p.2 0 ≠ 0)
include hr
theorem map_smoothAt : ContDiffAt ℝ ∞ G.map p := by
  unfold map
  fun_prop
theorem fderiv_map_frame :
    rDeriv G.map p (spaceDirection 0 p) = G.radialScale • G.radial (G.map p) ∧
    rDeriv G.map p (spaceDirection 1 p) = angularDirection (G.map p) ∧
    rDeriv G.map p (spaceDirection 2 p) = G.radialScale • G.axial (G.map p) ∧
    rDeriv G.map p (physicalTimeDirection p) =
      (G.velocityScale * G.radialScale) • G.temporal (G.map p) := by
  unfold radial angularDirection axial temporal liftDirection radialSpeed spaceDirection coordinateVector physicalTimeDirection
  simp [(show HasFDerivAt G.map _ p from
    ((((coordinateProjection 0).hasFDerivAt.const_mul _).prodMk $ ((hasFDerivAt_fst.const_sub 1).const_mul _).prodMk $ (coordinateProjection 2).hasFDerivAt.const_mul _).prodMk
    $ (((((coordinateProjection 0).hasFDerivAt.const_mul _).rpow_const $ .inl hr).const_mul _).smul_const _).add $ (hasFDerivAt_fst.const_mul _).smul_const _).prodMk (coordinateProjection 1).hasFDerivAt).fderiv, map, smul_smul]
  ring_nf

end
theorem radial_smooth {U}
    (hR : ∀ x ∈ U, x.1.1.1 ≠ 0) : SmOn G.radial U := by
  unfold radial liftDirection radialSpeed SmOn
  fun_prop (disch := assumption)
def source (U : Set WavePoint) : Set SpaceTime :=
  {p | 0 < p.2 0} ∩ G.map ⁻¹' U
theorem source_open (hl : 0 < G.radialScale) {U} (hU : IsOpen U) : IsOpen (G.source U) :=
  ContinuousOn.isOpen_inter_preimage (continuousOn_of_forall_continuousAt fun _ hp ↦ (G.map_smoothAt $ ne_of_gt $ mul_pos hl hp).continuousAt)
    (isOpen_lt continuous_const $ by fun_prop) hU
def velocity : VelocityField :=
  fun p ↦ AxisymmetricResidual.pack (G.velocityScale * a (G.map p) 0)
    (G.velocityScale * a (G.map p) 1) $ G.velocityScale * a (G.map p) 2
@[simp] theorem velocity_apply
    p i : G.velocity a p i = G.velocityScale * a (G.map p) i := by
  unfold velocity
  fin_cases i <;> simp
def pressure (p : WavePoint → ℝ) : PressureField :=
  fun z ↦ G.velocityScale ^ 2 * p (G.map z)
end ScaledGraph
abbrev baseComponents (c : Context MeanPoint) := baseLift c
abbrev incrementComponents (s : State MeanPoint) := perturbation s
theorem context_fullResidual_eq_graph {c : Context MeanPoint} {G : ScaledGraph} {n} s {U}
    (hU : IsOpen U) (hR : ∀ x ∈ U, x.1.1.1 ≠ 0) {p0}
    (hB : ∀ i, SmOn (baseComponents c n · i) U)
    (ha : ∀ i, SmOn (incrementComponents s n · i) U)
    (hp0 : SmOn p0 U) (hp : SmOn (s.totalPressureIncrement n) U)
    {x} (hx : x ∈ U)
    (hbase : ∀ i, graphResidual G.epsilon ScaledGraph.radius G.radial angularDirection
      G.axial G.temporal (baseComponents c n) p0 x i =
        virtualDivergence c n x i + s.errBase n x i) i
    (he : c.epsilon n = G.epsilon := by rfl)
    (hR' : c.radius = (·.1.1) := by rfl)
    (hr : liftDirection (radialVector c.operators n) = G.radial := by rfl)
    (hz : liftDirection (axialVector c.operators n) = G.axial := by rfl)
    (ht : liftDirection (temporalVector c.operators n) = G.temporal := by rfl) :
    fullResidual c s n x i =
      graphResidual G.epsilon ScaledGraph.radius G.radial angularDirection G.axial G.temporal
        (fun y j ↦ baseComponents c n y j + incrementComponents s n y j)
        (fun y ↦ p0 y + s.totalPressureIncrement n y) x i := by
  apply Eq.trans _ $ congrFun (Actual.nonlinearResidual_mean_add hU _ _ _ (G.radial_smooth hR) _ _ 0 _ _ _ _ _ hB ha hp0 hp hx).symm i
  unfold fullResidual stateFullResidual stateNonlinearResidual contextFrame
  simp [hbase]
  simp [← he, ← hr, ← hz, ← ht, hR']
  ac_rfl
  all_goals intros; exact contDiffOn_const
def commonGraph (Q h : ℝ) (i : ℕ) : ScaledGraph where
  radialScale := Q ^ (-(1 / 2 : ℝ))
  velocityScale := Q ^ (-A h)
  epsilon := Q ^ h
  exponent := radialExponent h
  frequency := Lambda ^ i * Q ^ (radialExponent h / 2)
  fastCoefficient := Tg ^ i * Q ^ (1 + h)
  radialVector := radialDirection
  temporalVector := timeDirection
variable {Q : ℝ} (hQ : 0 < Q) (h i)
include hQ
theorem commonGraph_map
    {p} :
    (commonGraph Q h i).map p =
      ((meanChart h hQ i).symm (absoluteGraph h (p.2 0) p.1 (p.2 2)), p.2 1) := by
  simp only [ScaledGraph.map, meanChart_symm_apply, coverPower_apply, map_add, map_smul, cover_pow_radialDirection, cover_pow_timeDirection, smul_smul, commonGraph, mul_rpow_pos_left (rpow_pos_of_pos hQ _), ← rpow_mul hQ.le, sqrt_eq_rpow, A, D]
  ring_nf
  simp [mul_assoc, mul_left_comm, ← rpow_add hQ, ← rpow_neg hQ.le, ← rpow_neg_one]
  ring_nf
  simp
open ScaledGraph
theorem commonGraph_physical_residual {k U} (hU : IsOpen U) (hR : ∀ x ∈ U, x.1.1.1 ≠ 0) {a p} (ha : ∀ i, SmOn (a · i) U) (hp : SmOn p U) (hz : (t, q) ∈ (commonGraph Q h k).source U) (hu : ContDiffAt ℝ 2 u (t, chart q)) (hP : DfAt P (t, chart q)) (hrep : (u ∘ cartesianCylinder) =ᶠ[𝓝 (t, q)]
      (fun z ↦ frame (z.2 1) $ (commonGraph Q h k).velocity a z)) (hpRep : pressurePullback P =ᶠ[𝓝 (t, q)]
      (commonGraph Q h k).pressure p) i :
    graphResidual (Q ^ h) radius (commonGraph Q h k).radial
      angularDirection (commonGraph Q h k).axial (commonGraph Q h k).temporal
      a p ((commonGraph Q h k).map (t, q)) i =
      Q ^ (2 * A h + 1 / 2) *
        frame (-(q 1))
          (navierStokesResidual u P t $ chart q) i := by
  set G := commonGraph Q h k
  have hl : 0 < G.radialScale := rpow_pos_of_pos hQ _
  rw [← physical_graphResidual hu hP hz.1, (ParticularWaveAssembly.graphResidual_germ (hrep.mono fun _ hq ↦ by simp_all [velocityComponents, components, frame_inverse] : GermEq _ (velocityComponents u · ·) (G.velocity a · ·)) hpRep ..).self_of_nhds]
  simp
  erw [graphResidual_scaled_viscosity ⟨G.source_open hl hU, hU, _, fun _ ↦ And.right,
      G.radial_smooth hR, contDiffOn_const, contDiffOn_const, _, _, _, _, _⟩ hl.ne' _ ha hp hz hz.1.ne' i, ← mul_assoc, eq_comm, mul_left_eq_self₀]
  any_goals
    intro _ hp
    have := (mul_pos hl hp.1).ne'
    first | rfl | simp [G.fderiv_map_frame this, angularDirection, axial, liftDirection, (G.map_smoothAt this).contDiffWithinAt]
  all_goals simp [G, commonGraph, A, sq, ← rpow_add hQ, ← rpow_sub hQ]
  ring_nf
  simp
end PhysicalResidualBridge

namespace PhaseCalculus

abbrev clockProjection : LinR MeanPoint ℝ :=
  (snd ℝ ℝ ℝ).comp (snd ℝ SlowPoint R2)

/-- The modal frame reads the slow point and the clock of a mean copy. -/
abbrev clockReadout : LinR MeanPoint (SlowPoint × ℝ) :=
  (fst ℝ SlowPoint R2).prod clockProjection

theorem norm_clockReadout_le : ‖clockReadout‖ ≤ 1 := by simp [le_trans (opNorm_comp_le ..)]

end PhaseCalculus

-- === NavierStokes.PhysicalCurlCovariance ===
namespace PhysicalCurlCovariance
open CurlClassBounds PhysicalGraphBounds
open PolarCharts hiding chart radius
open CopyAngularInvariance Real SpatialCurl AxisymmetricResidual PhysicalResidualBridge HarmonicResidual ScaledGraph

abbrev ScaledGraph := PhysicalResidualBridge.ScaledGraph
variable {t} {A : VelocityField} {q K z L} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E → ℝ} {Ψ : F → ℝ} {G : ScaledGraph}
namespace ScaledGraph
/-- The same scaled chart transports a real potential or a linear readout of a mode. -/
theorem curl_of_scaled_representation {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hl : 0 < G.radialScale) (hr : 0 < q 0) {B : WavePoint → Fin 3 → V}
    (hB : ∀ i, DfAt (B · i) (G.map (t, q))) (L : LinR V ℝ) {w : VelocityField}
    (hw : ∀ z i, w z i = L (B (G.map z) i)) (hA : DfAt A (t, chart q))
    (hrep : GermEq (t, q) (A ∘ cartesianCylinder) (fun z ↦ frame (z.2 1) (w z))) i :
    frame (-(q 1)) (spatialCurl A (t, chart q)) i =
      G.radialScale * L (cylindricalCurl radius G.radial angularDirection G.axial B (G.map (t, q)) i) := by
  rcases (mul_pos hl hr).ne' with hr'
  rcases (G.map_smoothAt (p := (t,q)) hr').diffAt with hG
  have he : GermEq q (components (A ⟨t, ·⟩)) (w ⟨t, ·⟩) := by
    filter_upwards [hrep.comp_tendsto $ continuousAt_const.prodMk continuousAt_id] with y hy
    simp_all [components, frame_inverse]
  have hs k j := (along_space_slice_component (a := w) ((differentiableAt_piLp 2).2 fun j ↦ by simp [hw]; exact L.differentiableAt.comp _ $ (hB j).comp _ hG) k j).symm
  unfold dCoord coordinateVector at hs
  have rotate L θ :
      frame (-θ) (curlLinear L) = curlLinear (frame (-θ) ∘L L ∘L frame θ) := by
    ext i
    fin_cases i
    all_goals simp [frame_apply, pack, coordinateVector]
    all_goals grind [cos_sq_add_sin_sq]
  fin_cases i
  all_goals simp [spatialCurl, curl, rotate, cylindricalCurl, hs, coordinateVector, cartesianDerivative_components (hA.fun_comp' _ $ (differentiableAt_const t).prodMk differentiableAt_fun_id) hr.ne', connection, dCoord, he.fderiv_eq, he.eq_of_nhds, hw, along, fderiv_fun_comp _ L.differentiableAt ((hB _).fun_comp' _ hG), fderiv_fun_comp _ (hB _) hG, G.fderiv_map_frame (p := (t, q)) hr']
  all_goals grind [radius, ScaledGraph.map]
abbrev radialCurve (G : ScaledGraph) (r : ℝ) := G.radial (((r, 0), 0), 0)
end ScaledGraph
theorem commonGraph_curlScale {Q : ℝ} (hQ : 0 < Q) h k :
    Q ^ (-h) * (commonGraph Q h k).radialScale = Q ^ (-CoordinateAlgebra.A h) := by
  unfold commonGraph CoordinateAlgebra.A
  simp [← rpow_add hQ]
theorem polarCoordinates_back {a : ℝ} (ha : 0 < a) {j w}
    (hw : w ∈ cartesianDomain a j) :
    cartesianCylinder (polarCoordinates a j w) = w := by
  have := polar_chart ha j hw
  unfold polarCoordinates polarInput polar cartesianCylinder chart at *
  ext i
  rfl
  fin_cases i
  all_goals simp_all [radialProjection, Prod.ext_iff]

theorem polarCoordinates_valid {a : ℝ} (ha : 0 < a) {j w} (hw : w ∈ cartesianDomain a j) :
    polarCoordinates a j w ∈ validCylindrical a j := by
  unfold validCylindrical polarCoordinates polarInput
  rw [mem_ofPred_eq, pack_zero, pack_one,
    polar_chart ha j hw, chart_eq_localChart ha j hw, localChart,
    add_sub_cancel_right]
  use radius_pos_of_fst_pos $ lt_trans (by positivity) hw, arctan_mem_Ioo _, hw

variable {a : ℝ} (ha : 0 < a) (j)
include ha
variable (hz : z ∈ validCylindrical a j)
include hz
theorem polarInput_forward :
    polarInput a j (cartesianCylinder z) = (z.2 0, z.2 1) := by
  simpa [polarInput, chart, polar, radialProjection] using chart_polar ha j hz.1 hz.2.1 hz.2.2
theorem polarCoordinates_forward :
    polarCoordinates a j (cartesianCylinder z) = z := by
  ext i
  rfl
  fin_cases i
  all_goals simp [polarCoordinates, polarInput_forward ha j hz, chart]
end PhysicalCurlCovariance

-- === NavierStokes.BaseChartJets ===
open PhaseJetBounds
namespace BaseChartJets
open PhysicalCoordinateBounds SimilarityHomogeneity Real SlowBorelBase CoordinateAlgebra SimilarityCoordinates AxisymmetricFields SlotColoring
abbrev Chart := SlowBorelBase.Chart
abbrev Inner := SlowBorelBase.Inner
def sumRegion : Set Chart := Ioi 0 ×ˢ (Ioi 0 ×ˢ univ)
theorem sumRegion_open : IsOpen sumRegion := isOpen_Ioi.prod $ isOpen_Ioi.prod isOpen_univ
def physicalInput (p : SlowPoint) := (1 - p.2.1, (p.1 ^ 2 / 2, p.2.2))
variable (h p)
def normalizedCoordinates :=
  physicalChart h $ physicalInput p
theorem normalizedCoordinates_eq :
    normalizedCoordinates h p =
      (chartQ h p,
        (chartX h p, chartEta h p)) := by
  unfold normalizedCoordinates physicalInput physicalChart physicalQ physicalX physicalEta timeShift
  simp
  trivial
variable {h : ℝ} {p : SlowPoint}
section
variable (hh : 0 < h) (hh1 : h < 1 / 2) (hT : 0 < p.2.1)
include hh hh1 hT
theorem normalizedCoordinates_smoothAt : SmAt (normalizedCoordinates h) p :=
  (physicalChart_smoothAt hh hh1 $ sub_lt_self 1 hT).comp p $ by
    unfold physicalInput
    fun_prop
theorem normalizedCoordinates_q_pos : 0 < (normalizedCoordinates h p).1 :=
  physicalChart_positive hh hh1 $ sub_lt_self 1 hT
theorem normalizedCoordinates_eta : |(normalizedCoordinates h p).2.2| < 1 :=
  physicalEta_abs_lt_one (by linarith) (by linarith) $ sub_lt_self 1 hT
end
structure GeometryBounds {ι : Type*} (U : ι → Set SlowPoint)
    (h r M qlo qhi lo hi : ℝ) : Prop where
  time : ∀ i p, p ∈ U i → 0 < p.2.1
  radius : ∀ i p, p ∈ U i → r ≤ p.1
  bounded : ∀ i p, p ∈ U i → ‖p‖ ≤ M
  q_range : ∀ i p, p ∈ U i →
    qlo < (normalizedCoordinates h p).1 ∧ (normalizedCoordinates h p).1 < qhi
  x_range : ∀ i p, p ∈ U i →
    lo < (normalizedCoordinates h p).2.1 ∧ (normalizedCoordinates h p).2.1 < hi
theorem normalizedCoordinates_jets {ι} {U : ι → Set SlowPoint}
    {r M qlo qhi lo hi} (hh : 0 < h) (hh1 : h < 1 / 2) (hqlo : 0 < qlo)
    (H : GeometryBounds U h r M qlo qhi lo hi) :
    UniformlyBoundedJets U (fun _ ↦ normalizedCoordinates h) := by
  let φ (p : SlowPoint) := (p.1 ^ 2 / 2, p.2)
  have hphiJ : UniformlyBoundedJets U fun _ ↦ φ :=
    .of_bounded (by unfold Sm φ; fun_prop) H.bounded
  exact (hphiJ.comp_pullback
    (MeanRankUpdate.inverse_comp_jets (by linarith) (by linarith) hqlo
      $ contDiffOn_fst.prodMk $ xLift_contDiffOn.prodMk $ etaLift_contDiffOn (2 * h))
    default (fun i p hp ↦ ⟨⟨H.time i p hp.1,
    Ioo_subset_Icc_self $ normalizedCoordinates_eq h p ▸ H.q_range i p hp.1,
    by positivity,
    show p.1 ^ 2 / 2 ≤ M ^ 2 / 2 by
      nlinarith [abs_le.1 $ (norm_fst_le p).trans $ H.bounded i p hp.1]⟩, trivial⟩)
    (fun _ _ _ ↦ le_rfl)).congr_values fun _ p ↦ (normalizedCoordinates_eq h p).symm
variable (h) (p : SlowPoint)
def axialFactor :=
  (normalizedCoordinates h p).1 ^ (-A h)
def frequencyFactor := axialFactor h p / p.1
variable (a : ℕ → ℕ)
def frequency (h C : ℝ) d
    Q p :=
  frequencyFactor h p * normalizedSwirl a h C d
    (scaleMap Q $ normalizedCoordinates h p)
def axial (h : ℝ) (d : Coefficients)
    Q p :=
  axialFactor h p * slowSum a h d.axial
    (scaleMap Q $ normalizedCoordinates h p)
def leadingFrequency (h C : ℝ) d p :=
  frequencyFactor h p * leadingSwirl C d (normalizedCoordinates h p).2
def leadingAxial (h : ℝ) (d : Coefficients) p :=
  axialFactor h p * d.axial 0 (normalizedCoordinates h p).2
/-- One bound for both components of the leading field and of its error. -/
abbrev Estimates {ι} U (Q : ι → ℝ)
    a (h C : ℝ) d :=
  WeightedJets { domain := U } (fun i _ ↦ min 1 (Q i ^ (2 * h))) 0
    (fun i p ↦ (frequency a h C d (Q i) p - leadingFrequency h C d p,
      axial a h d (Q i) p - leadingAxial h d p)) ∧
    UniformlyBoundedJets U (fun _ p ↦ (leadingFrequency h C d p, leadingAxial h d p))

namespace Estimates
variable {ι} {U : ι → Set SlowPoint} {Q : ι → ℝ} {a : ℕ → ℕ} {h C : ℝ} {d : Coefficients} (H : Estimates U Q a h C d)
include H

theorem jets :
    UniformlyBoundedJets U (fun i p ↦ (frequency a h C d (Q i) p, axial a h d (Q i) p)) :=
  ((H.1.mono_weight fun _ _ _ ↦ min_le_left _ _).add H.2).congr_values $ by simp

end Estimates
variable {d : Coefficients} (h Q : ℝ)
/-- The physical profile records squared radius and drops angle and torus coordinates. -/
abbrev bandProfile (p : SlowPoint) : Chart :=
  (1 - Q * p.2.1, (Q * p.1 ^ 2 / 2, Q ^ CoordinateAlgebra.D h * p.2.2))

theorem bandProfile_hasFDerivAt (h Q : ℝ) p :
    HasFDerivAt (bandProfile h Q)
      (let t := ContinuousLinearMap.snd ℝ ℝ R2
       ((-Q) • (fst ℝ ℝ ℝ).comp t).prod
         (((Q * p.1) • fst ℝ ℝ R2).prod
           ((Q ^ CoordinateAlgebra.D h) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp t))) p :=
  ((hasFDerivAt_snd.fst.const_mul Q |>.const_sub 1).prodMk ((hasFDerivAt_fst.pow 2 |>.const_mul Q |>.mul_const _).prodMk $ hasFDerivAt_snd.snd.const_mul _)).congr_fderiv $ by
    ext
    all_goals simp
    ring

theorem physicalChart_band {h Q} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) {p} (hT : 0 < p.2.1) :
    physicalChart h (bandProfile h Q p) =
      scaleMap Q (normalizedCoordinates h p) := by
  simp_all [show bandProfile h Q p = physicalScale h Q (physicalInput p) by
    simp [physicalScale, physicalInput]
    ring, q_physicalScale, inner_physicalScale, normalizedCoordinates, physicalInput]
/-- Read the physical cylindrical point from the same slow chart at any angle. -/
abbrev bandCylinder (h Q : ℝ) (x : WavePoint) : SpaceTime :=
  let s := MeanChartCompatibility.absoluteSlow h Q x.1.1
  (1 - s.2.1, AxisymmetricResidual.pack s.1 x.2 s.2.2)

theorem bandCylinder_smooth h Q : Sm (bandCylinder h Q) := by
  unfold Sm bandCylinder AxisymmetricResidual.pack
  dsimp [scaleSlow]
  fun_prop

@[simp] theorem bandCylinder_fderiv h Q (x v : WavePoint) :
    fderiv ℝ (bandCylinder h Q) x v =
      (-Q * v.1.slowPair.1,
        AxisymmetricResidual.pack (sqrt Q * v.1.1.1) v.2 (Q ^ CoordinateAlgebra.D h * v.1.slowPair.2)) := by
  rw [(((hasFDerivAt_fst.fst.snd.fst.const_mul _).const_sub _).prodMk $
      AxisymmetricResidual.hasFDerivAt_pack (hasFDerivAt_fst.fst.fst.const_mul _)
        hasFDerivAt_snd (hasFDerivAt_fst.fst.snd.snd.const_mul _)).fderiv]
  simp

def bandPoint (h Q : ℝ) (p : SlowPoint) := bandCylinder h Q ((p, 0), 0)
variable {h Q}
theorem bandPoint_time (hQ : 0 < Q) {p} (hT : 0 < p.2.1) :
    (bandPoint h Q p).1 < 1 :=
  sub_lt_self _ $ by positivity
theorem bandPoint_profile (hQ : 0 ≤ Q) p :
    profilePoint (bandPoint h Q p).1 (bandPoint h Q p).2 =
      bandProfile h Q p := by
  unfold bandPoint profilePoint radialEnergy
  simp_all [mul_pow]
variable {a : ℕ → ℕ} (ha : StrictMono a) {h C Q : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hQ : 0 < Q) (hd : SmoothCoefficients d) {p : SlowPoint} (hT : 0 < p.2.1)
include ha hh hh1 hQ hd hT
theorem axial_eq_normalized_velocity :
    axial a h d Q p = Q ^ A h *
      baseVelocity a h C d (bandPoint h Q p) 2 := by
  unfold axial axialFactor
  rw [baseVelocity_axial ha hh hh1 hd C $ bandPoint_time hQ hT, physicalProfile, bandPoint_profile hQ.le, physicalChart_band hh hh1 hQ hT]
  simp_all [mul_rpow, rpow_neg, le_of_lt, normalizedCoordinates_q_pos hh hh1 hT]
  field_simp
theorem frequency_eq_normalized_velocity (hR : 0 < p.1) :
    frequency a h C d Q p = Q ^ A h *
      baseVelocity a h C d (bandPoint h Q p) 1 / p.1 := by
  rcases angularMoment_eq_normalizedSwirl ha hh hh1 hd C (bandPoint_time hQ hT) _ with hm
  rw [cartesianChart, bandPoint_profile, physicalChart_band] at hm
  unfold frequency frequencyFactor axialFactor
  simp_all [radialEnergy, bandPoint, mul_div_assoc', le_of_lt, mul_assoc, ne_of_gt, mul_rpow, rpow_neg, normalizedCoordinates_q_pos hh hh1 hT]
  field_simp
  all_goals linarith
end BaseChartJets

namespace AllBandBaseJets
open BaseChartJets Real SolenoidalDiagonal SmoothCutoffs JetBounds SpatialBorelExtension
open SlowBorelBase hiding Chart Inner
variable {lo hi qlo qhi r M C : ℝ} {a : ℕ → ℕ} {d : Coefficients} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem slowSum_eq_leading_of_one_le (ha : ∀ j, 0 < a j) h (f : ℕ → Inner → V) {y : Chart} (hy : 1 ≤ y.1) :
    slowSum a h f y = f 0 y.2 := by
  unfold slowSum positiveSum potentialSum cutStage scaledCutoff
  simp_all [cutoff_zero_of_one_le, one_le_mul_of_one_le_of_one_le, Nat.lt_iff_add_one_le]
/-- Transfer a blown jet bound to the band chart, including the tail where the correction vanishes. -/
theorem scaled_jet_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Chart → V} (hf : SmOn f sumRegion) (hzero : ∀ y, 1 < y.1 → f y = 0)
    {Q qlo qhi γ B w : ℝ} {y : Chart} (hq : 0 < Q) (hlo : 0 < qlo)
    (hy : y.1 ∈ Icc qlo qhi) (hx : 0 < y.2.1) (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hw : 0 ≤ w) (j : ℕ)
    (hb : Q * y.1 ≤ 1 → ‖blownJet j f (Q * y.1, y.2)‖ ≤ B * (Q * y.1) ^ γ * w) :
    ‖jDeriv j (f ∘ scaleMap Q) y‖ ≤ (B * qhi ^ γ * (max 1 (1 / qlo)) ^ j) * Q ^ γ * w := by
  rcases hlo.trans_le hy.1 with h0
  have := h0.trans_le hy.2
  by_cases h : Q * y.1 ≤ 1
  have A := linear_jet_bound_at (n := j) (x := y) (scaleMap y.1⁻¹)
    ((hf.contDiffAt_open sumRegion_open (by simp_all [sumRegion])).comp _ (scaleMap (Q * y.1)).contDiff.contDiffAt)
  simp [h0.ne', mul_assoc, comp_def, blownJet, scaleMap, timeScale, norm_smul, abs_of_pos h0, max_comm] at *
  grw [A, hb h, inv_anti₀ hlo hy.1, mul_rpow hq.le h0.le, hy.2]
  linarith
  simp [((FlatAt.of_germ $ eventuallyEq_of_mem (continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds (lt_of_not_ge h))) hzero).comp (scaleMap Q).contDiff.contDiffAt).2 j]
  positivity

variable {ι : Type*}
/-- Pull the leading profile and the decaying correction through the same band chart. -/
theorem normalized_readout_jets {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U} {h}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqlo : 0 < qlo) (hqhi : 0 < qhi) (hlo : 0 < lo)
    (H : GeometryBounds U h r M qlo qhi lo hi) {Q : ι → ℝ} (hQ : ∀ i, 0 < Q i)
    {f : Chart → V} (hf : SmOn f sumRegion) (hzero : ∀ y, 1 < y.1 → f y = 0)
    (hb : ∀ j, ∃ B, 0 < B ∧ ∀ q, 0 < q → q ≤ 1 →
      ∀ w ∈ innerBox lo hi, ‖blownJet j f (q, w)‖ ≤ B * q ^ (2 * h))
    {g : Inner → V} (hg : SmOn g {w | 0 < w.1}) :
    WeightedJets { domain := U } (fun i _ ↦ Q i ^ (2 * h)) 0
      (fun i p ↦ f (scaleMap (Q i) (normalizedCoordinates h p))) ∧
    UniformlyBoundedJets U (fun _ p ↦ g (normalizedCoordinates h p).2) := by
  have hc := normalizedCoordinates_jets hh hh1 hqlo H
  let u i := f ∘ scaleMap (Q i)
  have hw i := rpow_nonneg (hQ i).le (2 * h)
  refine ⟨hc.comp (u := u) ?_ (fun i _ _ ↦ hw i) ?_,
    (hc.clm $ .snd ℝ ℝ Inner).compact_comp (isOpen_lt continuous_const continuous_fst)
      hg (innerBox_isCompact lo hi) (fun _ hx ↦ hlo.trans_le hx.1.1) ?_⟩
  · intro i p hp
    exact (hf.contDiffAt_open sumRegion_open (x := scaleMap (Q i) (normalizedCoordinates h p))
      ⟨mul_pos (hQ i) $ hqlo.trans (H.q_range i p hp.1).1,
        hlo.trans (H.x_range i p hp.1).1, trivial⟩).comp _ (scaleMap (Q i)).contDiff.contDiffAt
  · refine JetContext.prefix _ _ _ (fun _ _ _ _ ↦ le_rfl) (fun i _ _ ↦ hw i) fun j ↦ ?_
    obtain ⟨B, hB, hb⟩ := hb j
    refine ⟨B * qhi ^ (2 * h) * (max 1 (1 / qlo)) ^ j, by positivity, 0, fun i p hp ↦ ?_⟩
    have hq := H.q_range i p hp.1
    have hx := H.x_range i p hp.1
    have hη := normalizedCoordinates_eta hh hh1 $ H.time i p hp.1
    simpa [u] using scaled_jet_bound (γ := 2 * h) (w := 1) hf hzero (hQ i) hqlo
      (Ioo_subset_Icc_self hq) (hlo.trans hx.1) (by positivity) hB.le zero_le_one j
      (fun hle ↦ (hb _ (mul_pos (hQ i) $ hqlo.trans hq.1) hle _
        ⟨Ioo_subset_Icc_self hx, abs_le.1 hη.le⟩).trans_eq (mul_one _).symm)
  · exact fun i p hp ↦ ⟨Ioo_subset_Icc_self (H.x_range i p hp.1),
      abs_le.1 (normalizedCoordinates_eta hh hh1 $ H.time i p hp.1).le⟩

theorem axialFactor_jets {U : ι → Set SlowPoint} {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hqlo : 0 < qlo) (H : GeometryBounds U h r M qlo qhi lo hi) :
    UniformlyBoundedJets U (fun _ ↦ axialFactor h) := by
  unfold axialFactor
  exact ((normalizedCoordinates_jets hh hh1 hqlo H).clm $ fst ℝ ℝ Inner).compact_comp isOpen_Ioi
    (contDiffOn_id.rpow_const_of_ne (p := -CoordinateAlgebra.A h) fun _ hx ↦ ne_of_gt hx)
    isCompact_Icc (by grind) fun i p hp ↦ Ioo_subset_Icc_self (H.q_range i p hp.1)

theorem actual_estimates {U : ι → Set SlowPoint} {h} (hh : 0 < h) (hh1 : h < 1 / 2) (hr : 0 < r) (hqlo : 0 < qlo) (hqhi : 0 < qhi) (hlo : 0 < lo) (H : GeometryBounds U h r M qlo qhi lo hi) (hd : SmoothCoefficients d) (ha : AdmissibleScales h (coefficientBundle C d)
      (innerBox lo hi) a) {Q} (hQ : ∀ i, 0 < Q i) (hQ1 : ∀ i, Q i ≤ 1) : Estimates U Q a h C d :=
  let f y :=
    (normalizedSwirl a h C d y - leadingSwirl C d y.2, slowSum a h d.axial y - d.axial 0 y.2)
  have hsm : SmOn f sumRegion := fun y hy ↦ ContDiffAt.contDiffWithinAt $ by
    have := slowSum_smoothAt ha.strictMono hd.phi h hy.1
    have := slowSum_smoothAt ha.strictMono hd.axial h hy.1
    cases hd
    unfold f normalizedSwirl leadingSwirl
    fun_prop (disch := grind [sumRegion])
  have hA := axialFactor_jets hh hh1 hqlo H
  have hR : UniformlyBoundedJets U (fun _ p ↦ p.1) :=
    .of_bounded contDiff_fst H.bounded
  have hf := (hA.mul_unit (hR.inv hr fun i p hp ↦ (H.radius i p hp.1).trans (le_abs_self _))).prodMk hA
  let ⟨he, hlead⟩ := normalized_readout_jets hh hh1 hqlo hqhi hlo H hQ hsm
    (fun y hy ↦ by
      unfold f normalizedSwirl leadingSwirl
      simp [slowSum_eq_leading_of_one_le ha.positive h _ hy.le])
    (fun m ↦ (normalized_tangential_bounds hh hlo hd ha m).imp fun _ ↦
      .imp_right fun hb q hq hq1 w hw ↦
      have hs := (hsm.contDiffAt_open sumRegion_open
        ⟨by simpa, hlo.trans_le hw.1.1, trivial⟩).comp _ (scaleMap q).contDiff.contDiffAt
      (hb q hq hq1 w hw).elim $ prod_jet_le hs.fst hs.snd)
    (g := fun w ↦ (leadingSwirl C d w, d.axial 0 w))
    $ by cases hd; unfold SmOn leadingSwirl; fun_prop (disch := grind)
  ⟨by
    simpa [fun i ↦ rpow_le_one (hQ i).le (hQ1 i) $ mul_nonneg zero_le_two hh.le] using
      (hf.bilinear_unit he $ .mul ℝ _).congr_values fun _ _ ↦ by
        unfold f frequency leadingFrequency axial leadingAxial frequencyFactor axialFactor
        simp [mul_sub, div_eq_mul_inv],
    hf.bilinear_unit hlead $ .mul ℝ _⟩

end AllBandBaseJets

namespace BaseChartJets
open ChartScales PositiveRepresentatives
def CellIndex h lo hi N :=
  {L : ActiveLabel (PrimaryRepresentatives.referenceCompact h lo hi) //
    N ≤ L.val.1}
def cellBand {h lo hi N} (L : CellIndex h lo hi N) := L.val.val.1
def cellDomain h lo hi N (V : ℕ → SlotColoring.Grid → Set SlowPoint)
    (hV : ∀ n k, IsOpen (V n k)) : Domain (CellIndex h lo hi N) SlowPoint where
  scale L := S $ cellBand L
  carrier L := V L.val.val.1 L.val.val.2
  isOpen _ := hV _ _
  one_le_scale L := PhysicalGraphBounds.S_ge_one L.val.property.1
end BaseChartJets

end

noncomputable section
open Filter Function Set CommonCoverTransport
-- === NavierStokes.FrameCopy ===
namespace FrameCopy
open MovingFrameODE PrimaryODE
variable {Q : Type} {P : Type}
abbrev State := PrimaryODE.State
section
variable (d : FrameData P)
@[simp] def precomp (view : Q × ℝ → P × ℝ) : FrameData Q where
  beta z := d.beta (view z)
  betaDot z := d.betaDot (view z)
  rho z := d.rho (view z)
  rhoDot z := d.rhoDot (view z)
  rotation z := d.rotation (view z)
  F z := d.F (view z)
  shear z := d.shear (view z)
  frame z := d.frame (view z)
  eigenvalue z := d.eigenvalue (view z)
  eigenvector z := d.eigenvector (view z)
  eigenRate z := d.eigenRate (view z)
  viscosity z := d.viscosity (view z)
def reindex (φ : Q → P) : FrameData Q :=
  precomp d fun z ↦ (φ z.1, z.2)

def copyFrame : FrameData (P × Plane) :=
  reindex d Prod.fst
end
section
variable (F : ℝ) (g : State)
open PiLp in
def baseOperator : LinR Space Space :=
  packCLM.comp
    $ ((-2 * F) • proj 2 (fun _ ↦ ℝ) 1).prod
      $ (proj 2 (fun _ ↦ ℝ) 0).smulRight
        $ (2 * F) • unitTheta + g
@[simp] theorem baseOperator_apply x :
    baseOperator F g x = baseAction F g x := rfl
end
def baseOperatorFamily : LinR (ℝ × State) (LinR Space Space) :=
  LinearMap.toContinuousLinearMap <| by
    refine { toFun := fun z ↦ baseOperator z.1 z.2, map_add' := ?_, map_smul' := ?_ } <;>
      (intros; ext x i; fin_cases i <;> simp [baseOperator_apply, baseAction, pack, tail] <;> ring)

end FrameCopy

namespace ModalCopy
open PrimaryODE (FrameData)
open FrameCopy (copyFrame)
open CommonCoverClass TorusInverse
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def framePoint (g : Geometry) k (x : P × Plane) :=
  (x.1, (g.coordinates k x.2).2)

def modalCopy (d : FrameData P) (j : ℤ) (f : P × Plane → Space) (g : Geometry) (k : Frequency)
    (x : P × Plane) : Space :=
  d.ambientSolve 0 j 0 (fun q ↦ f (x.1, g.path k x.2 q.2)) (framePoint g k x)

structure ModalInputs (d : FrameData P) (j : ℤ)
    (f : P × Plane → Space) (g : Geometry) (k : Frequency) (Ω : Set (P × Plane)) (L : ℝ) : Prop where
  coefficient : ContinuousOn ((copyFrame d).coefficient j) (Ω ×ˢ Icc 0 L)
  forcing : ContinuousOn ((copyFrame d).forcing (f ∘ sourceArgument g k)) (Ω ×ˢ Icc 0 L)
  kinematics : ∀ x ∈ Ω, (copyFrame d).Kinematics x (Icc 0 L)

end ModalCopy

-- === NavierStokes.ParticularWaveBounds ===
section
variable {P Q : Type}
namespace ParticularWaveBounds
open Complex TorusAverages HarmonicCalculus LinearWaveResidual TangentProjection ModalCopy CommonCoverClass TorusInverse
open PrimaryODE (FrameData)
open FrameCopy (baseOperator baseOperator_apply)
open CurlClassBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] (d : FrameData P) (j : ℤ) (f : P × Plane → Space)
    (g : Geometry) (k : Frequency)
def slotDirection (g : Geometry) :=
  (coverPower g.gap).symm $ g.basis (0, 1)

def projectedPressure (frequency : ℝ)
    (N Ndot u action source : E → Space) x :=
  I * (pressureCoefficient
    (N x) (Ndot x) (u x) (action x) (source x) : ℂ) / (frequency : ℂ)

theorem pressure_value_rescale {K L r c s : ℝ} (hL : L ≠ 0) (hs : s ≠ 0)
    (N Ndot u A f : Space) :
    I * (pressureCoefficient (s • N) ((s * r) • Ndot) (c • u)
      ((r * c) • A) ((r * c) • f) : ℂ) / (K : ℂ) =
      (r * c / s * (L / K)) • (I * (pressureCoefficient N Ndot u A f : ℂ) / (L : ℂ)) := by
  simp_all [pressureCoefficient_rescale]
  field_simp [hL]

theorem principal_eq_neg_source_of_projected
    ε frequency (hfrequency : frequency ≠ 0)
    R F G Φ Vr Vth Vz Vf
    (u Ndot action source : E → Space) {x}
    (hu : DfAt u x)
    (hdu : along Vf u x = projectedRhs
      (phaseNormal R Vr Vth Vz Φ x) (Ndot x) (u x) (action x) (source x)
      (ε * frequency ^ 2 * ‖phaseNormal R Vr Vth Vz Φ x‖ ^ 2))
    (haction : complexify (action x) =
      shear R F G Vr (complexify $ u ·) x) :
    LinearWaveResidual.principal ε frequency R F G Vr Vth Vz Vf Φ
      (complexify $ u ·)
      (projectedPressure frequency (phaseNormal R Vr Vth Vz Φ) Ndot u action source) x =
      -complexify (source x) := by
  ext i
  have := along_map (ofRealCLM.comp $ EuclideanSpace.proj i) Vf hu
  unfold LinearWaveResidual.principal projectedPressure phaseFactor
  simp_all [projectedRhs, ← haction]
  grind [Complex.I_sq, ofReal_ne_zero]
theorem normalDot_complexify N a :
    normalDot N (complexify a) = (⟪N, a⟫_ℝ : ℂ) := by
  simp [normalDot, inner, Fin.sum_univ_three]
  ring
open ContinuousLinearMap in
def partCLM (f : LinR ℂ ℝ) : LinR ComplexVector Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (pi fun i ↦ f.comp $ proj i)
def realPart := partCLM reCLM
def imagPart := partCLM imCLM
@[simp] theorem realPart_apply a i : realPart a i = (a i).re := by fin_cases i <;> rfl
@[simp] theorem imagPart_apply a i : imagPart a i = (a i).im := by fin_cases i <;> rfl
open ContinuousLinearMap in
def complexScale (c : ℂ) : LinR ComplexVector ComplexVector :=
  pi fun i ↦ ((mul ℝ ℂ) c).comp $ proj i

def copyPressure (frequency : ℝ) : P × Plane → ℂ :=
  projectedPressure frequency (d.normal ∘ framePoint g k) (d.normalMotion ∘ framePoint g k)
    (modalCopy d j f g k)
    (fun p ↦ baseOperator (d.F (framePoint g k p)) (d.shear (framePoint g k p))
      (modalCopy d j f g k p)) f
variable (f : P × Plane → ComplexVector)
    (g : Geometry) (k : Frequency) (frequency : ℝ) (x : P × Plane)
def complexCopyVelocity : ComplexVector :=
  complexify (modalCopy d j (realPart ∘ f) g k x) +
    I • complexify (modalCopy d j (imagPart ∘ f) g k x)

def complexCopyPressure : ℂ :=
  copyPressure d j (realPart ∘ f) g k frequency x +
    I * copyPressure d j (imagPart ∘ f) g k frequency x

theorem complexCopy_tangent x :
    normalDot (d.normal (framePoint g k x)) (complexCopyVelocity d j f g k x) = 0 := by
  have ht part := normalDot_complexify (d.normal $ framePoint g k x) (modalCopy d j (part ∘ f) g k x)
  unfold normalDot complexCopyVelocity modalCopy FrameData.ambientSolve at *
  simp_all [d.ambient_tangent]
  linear_combination ht realPart + I * ht imagPart

theorem complexCopy_deck m p (hp : PeriodicAt f p) Y :
    let k' := k + coverIndex g.gap m
    let z := (p, Y + latticePoint m)
    complexCopyVelocity d j f g k' z = complexCopyVelocity d j f g k (p, Y) ∧
    ∀ K, complexCopyPressure d j f g k' K z = complexCopyPressure d j f g k K (p, Y) := by
  unfold complexCopyVelocity complexCopyPressure copyPressure projectedPressure modalCopy framePoint Geometry.path
  simp [g.coordinates_deck, g.point_deck, hp _]

theorem complexCopy_zero_of_path x
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, f (x.1, g.path k x.2 (s*(g.coordinates k x.2).2)) = 0) :
    complexCopyVelocity d j f g k x = 0 ∧ ∀ K, complexCopyPressure d j f g k K x = 0 := by
  have (part : LinR ComplexVector Space) : modalCopy d j (part ∘ f) g k x = 0 := by
    unfold modalCopy FrameData.ambientSolve FrameData.solve framePoint FrameData.forcing
    rw [JointODE.reparam_zero_clock_smul (B := d.coefficient j) (g := 0) 1 0 (one_mul _)]
    all_goals simp_all
  specialize hf 1
  unfold complexCopyVelocity complexCopyPressure copyPressure projectedPressure pressureCoefficient
  simp_all [g.path_current, -baseOperator_apply]

theorem complexCopy_principal_of_path {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {view : LinR D (P × Plane)}
    {d j f g k}
    {Ω L} (hr : ModalInputs d j (realPart ∘ f) g k Ω L)
    (hi : ModalInputs d j (imagPart ∘ f) g k Ω L) {x} (hx : view x ∈ Ω)
    (hv : (g.coordinates k (view x).2).2 ∈ Ioo 0 L)
    (hur : DfAt (modalCopy d j (realPart ∘ f) g k) (view x))
    (hui : DfAt (modalCopy d j (imagPart ∘ f) g k) (view x))
    {ε K} (hK : K ≠ 0) {R F G Φ Vr Vth Vz Vf}
    (hfast : view (Vf x) = (0, slotDirection g))
    (hN : phaseNormal R Vr Vth Vz Φ x = d.normal (framePoint g k (view x)))
    (hd : d.damping j (framePoint g k (view x)) = ε * K ^ 2 * ‖phaseNormal R Vr Vth Vz Φ x‖ ^ 2)
    (hA : ∀ u, complexify (baseOperator (d.F (framePoint g k (view x))) (d.shear (framePoint g k (view x))) u) =
      shear R F G Vr (fun _ ↦ complexify u) x) :
    LinearWaveResidual.principal ε K R F G Vr Vth Vz Vf Φ
      (complexCopyVelocity d j f g k ∘ view) (complexCopyPressure d j f g k K ∘ view) x = -f (view x) := by
  have part f (H : ModalInputs d j f g k Ω L) (hu : DfAt (modalCopy d j f g k) $ view x) := congrFun $ by
    rcases hu.comp x view.differentiableAt with h
    refine principal_eq_neg_source_of_projected ε K hK R F G Φ Vr Vth Vz Vf
      _ (d.normalMotion ∘ framePoint g k ∘ view) (fun _ ↦ _) (f ∘ view)
      h ?_ $ (hA _).trans $ by
        unfold shear
        rfl
    rw [← hd, hN]
    simpa [sourceArgument, g.path_current] using! MeanIncrementBounds.lineDeriv_eq (v := Vf x) h
      (((FrameData.ambientSolve_hasDerivWithinAt _ (by grind) j 0 _
        H.coefficient H.forcing hx (H.kinematics _ hx) $ Ioo_subset_Icc_self hv).hasDerivAt (by simpa)).scomp_of_eq 0 ((hasDerivAt_id _).const_add _) (add_zero _).symm)
      fun t ↦ by
        simp [modalCopy, framePoint, Geometry.path, hfast, slotDirection, Geometry.coordinates, add_sub_right_comm, -map_sub]
        rfl
  ext i
  rcases part _ hr hur i with h1
  rcases part _ hi hui i with h2
  fin_cases i
  all_goals
    simp (disch :=
      unfold DfAt at *
      fun_prop) [LinearWaveResidual.principal, shear, complexCopyVelocity, complexCopyPressure, copyPressure, projectedPressure, hN, along_add, along_const_mul] at *
    linear_combination h1 + I * h2 - re_add_im (f _ _)

end ParticularWaveBounds

-- === NavierStokes.CoverClockTransport ===
namespace CoverClockTransport
open TorusInverse ParticularWaveBounds CommonCoverClass
variable (g : Geometry) (gap : ℕ) (rate : ℝ) (hrate : rate ≠ 0)
theorem slotDirection_transport :
    coverPower gap (slotDirection $ transportGeometry g gap hrate) =
      rate • slotDirection g := by
  unfold slotDirection transportGeometry refineGeometry coverPower
  simp [pow_add, LinearEquiv.mul_eq_trans, scaledBasis_apply, ← map_smul]
def transportSource (f : P × Plane → ComplexVector) (parameter : Q → P)
    (gap : ℕ) (rate amplitude : ℝ) : Q × Plane → ComplexVector :=
  fun z ↦ (rate * amplitude) • f (parameter z.1, coverPower gap z.2)
end CoverClockTransport
end

-- === NavierStokes.ErrorHarmonics ===
namespace ErrorHarmonics
open HarmonicFields CorrectionState Complex Finset HarmonicCalculus LinearWaveBounds LinearWaveBounds.GraphDirections AddMonoidAlgebra
variable {D : Type}
section
variable (j : ℤ) (a : D → ℂ)
def conjugatePair : Coefficients D := by
  let c := single j (a · / 2)
  exact c + conjugateReverse c
open Finsupp
theorem field_conjugatePair k Φ
    kp p :
    field (conjugatePair j a) k Φ kp p =
      ((a p.1 * character j (k * Φ p.1 + (kp : ℝ) * p.2)).re : ℂ) :=
  re_eq_add_conj _ ▸ by
    unfold field conjugatePair evaluate conjugateReverse Coefficients.sum
    simp [sum_add_index', add_mul, PhysicalGraphBounds.character, phaseFactor, ← exp_conj, map_ofNat, -LaurentPolynomial.single_eq_C_mul_T]
    ring
theorem band_conjugatePair (a : D → ℂ) :
    BandLimited (conjugatePair j a) j.natAbs := by
  refine .add ?h (.conjugateReverse ?h)
  intro m hm
  grind [support_single_subset hm]
end
variable (k) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) in
def zeroBlock
    (a : MeanVector D) : HarmonicBlock D where
  velocity n i := constantCoefficient fun x ↦ (a n x i : ℂ)
  pressure _ := 0
  frequency := k
  phase := Φ
  angularFrequency := kp
section
variable {E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
def AngleIndependent (f : ℕ → D × ℝ → E) :=
  ∀ n x θ, f n (x, θ) = f n (x, 0)
variable (d : GraphDirections (D × ℝ))
section
variable (ψ : ℕ → D × ℝ → ℝ) (a source : ℕ → D × ℝ → ComplexVector) (j : ℤ) (k : Nseq) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
include ψ
def gaussianField
    (Ψ : ℕ → D × ℝ → ℝ) : Oscillation D :=
  fun n p i ↦ (vectorMode (k n * (j : ℝ)) (Ψ n)
    (excludedSlotError d ψ a source n) p i).re
def gaussianBlock : HarmonicBlock D where
  velocity n i := conjugatePair j fun x ↦ excludedSlotError d ψ a source n (x, 0) i
  pressure _ := 0
  frequency := k
  phase := Φ
  angularFrequency := kp
end
open CopyAngularInvariance
theorem gaussianBlock_represents
    {ψ} {a source}
    j k Φ Ψ kp
    (hpsia : AngleIndependent ψ)
    (ha : AngleIndependent a) (hs : AngleIndependent source)
    (hphase : ∀ n x θ, k n * Ψ n (x, θ) = k n * Φ n x + (kp n : ℝ) * θ) :
    (gaussianBlock d ψ a source j k Φ kp).oscillation = gaussianField d ψ a source j k Ψ := by
  unfold HarmonicBlock.oscillation gaussianBlock gaussianField vectorMode mode excludedSlotError Dfast AngleIndependent at *
  simp_all [field_conjugatePair, ← character_eq_carrier,
    fun n ↦ invariant_eq_zeroSlice $ .along (f := ψ n) (V := d.fastField n) (by simp_all [Invariant]) $ .const _]
end
end ErrorHarmonics

-- === NavierStokes.SignedWaveUpdate ===
namespace SignedWaveUpdate
open Matrix HarmonicCalculus Complex ErrorHarmonics HarmonicFields LinearWaveBounds LinearWaveResidual PhaseCalculus
def increment (H : Mat2) (T R : Vec2) j :=
  (H⁻¹.mulVec R) j / (2 * SmoothCovariance.amplitudes H T j)
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
section
variable (s : StripData D) (H : ℕ → D → Mat2) (T R : ℕ → D → Vec2) (mask : ℕ → D → ℝ)
def signedScalar j :=
  fun n x ↦ Real.sqrt (s.epsilon n) * increment (H n x) (T n x) (R n x) j * mask n x
def signedVector (v : ℕ → D → Space) j := fun n x ↦ signedScalar s H T R mask j n x • v n x
end
section
variable (a : WaveCoefficients D) (s d)
def homogeneousCoefficients
    (v Ndot : ℕ → D → Space) (A : ℕ → D → LinR Space Space) :
    WaveCoefficients D :=
  { a with
    amplitude := fun n x ↦ CurlClassBounds.complexify $ v n x
    pressure := fun n ↦ ParticularWaveBounds.projectedPressure (a.frequency n)
      (a.normal s d n) (Ndot n) (v n) (fun x ↦ A n x $ v n x) 0 }
def coefficients
    (H : ℕ → D → Mat2) T R mask
    v Ndot A j :=
  homogeneousCoefficients a s d (signedVector s H T R mask v j) Ndot A
end
def FrozenAlong v (f : ℕ → D → E) :=
  ∀ n x (t : ℝ), f n (x + t • v) = f n x
theorem shear_smul R F G Vr v
    (c : D → ℝ) x :
    shear R F G Vr (fun y ↦ c y • v y) x =
      c x • shear R F G Vr v x := by
  simp [shear, mul_left_comm]
theorem conjugatePair_apply a j (x : D) :
    conjugatePair 1 a j x =
      (if j = 1 then a x / 2 else 0) + conj (if -j = 1 then a x / 2 else 0) := by
  unfold conjugatePair conjugateReverse
  simp [neg_eq_iff_eq_neg, -LaurentPolynomial.single_eq_C_mul_T]
  aesop
def coefficientBlock (frequency : Nseq) (phase : ℕ → D → ℝ)
    (angularFrequency : ℕ → ℤ) (v : ℕ → D → ComplexVector) (p : ℕ → D → ℂ) :
    CorrectionState.HarmonicBlock D where
  velocity n i := conjugatePair 1 (v n · i)
  pressure n := conjugatePair 1 $ p n
  frequency := frequency
  phase := phase
  angularFrequency := angularFrequency
theorem coefficientBlock_band k Φ kp
    v (p : ℕ → D → ℂ) :
    (coefficientBlock k Φ kp v p).BandLimited 1 := by constructor <;> solve_by_elim [band_conjugatePair]
theorem coefficientBlock_symmetric {k} {Φ : ℕ → D → ℝ} {kp v p} n i :
    ConjugateSymmetric $ (coefficientBlock k Φ kp v p).velocity n i := by
  unfold ConjugateSymmetric coefficientBlock
  simp [conjugatePair_apply, add_comm]
section
variable (k) (Φ : ℕ → D → ℝ) (kp) (v : ℕ → D → ComplexVector) (p : ℕ → D → ℂ)
open CorrectionState
theorem coefficientBlock_zero_coefficient :
    (∀ n i, (coefficientBlock k Φ kp v p).velocity n i 0 = 0) ∧
    ∀ n, (coefficientBlock k Φ kp v p).pressure n 0 = 0 := by
  simp [coefficientBlock, conjugatePair_apply, funext_iff]
theorem coefficientBlock_velocity n x i :
    (coefficientBlock k Φ kp v p).oscillation n x i =
      (v n x.1 i * character 1 (k n * Φ n x.1 + (kp n : ℝ) * x.2)).re := by
  unfold HarmonicBlock.oscillation coefficientBlock
  simp [field_conjugatePair]
theorem coefficientBlock_pressure n x :
    (coefficientBlock k Φ kp v p).oscillatoryPressure n x =
      (p n x.1 * character 1 (k n * Φ n x.1 + (kp n : ℝ) * x.2)).re := by
  unfold HarmonicBlock.oscillatoryPressure coefficientBlock
  simp [field_conjugatePair]
end
def blockOfCoefficients (a : WaveCoefficients (D × ℝ))
    kp :=
  coefficientBlock a.frequency (fun n x ↦ a.phase n (x,0)) kp
    (fun n x ↦ a.amplitude n (x,0)) $ fun n x ↦ a.pressure n (x,0)
theorem blockOfCoefficients_represents
    (a : WaveCoefficients $ D × ℝ) kp
    (ha : AngleIndependent a.amplitude)
    (hp : AngleIndependent a.pressure)
    (hphase : ∀ n x θ, a.frequency n * a.phase n (x,θ) =
      a.frequency n * a.phase n (x,0) + (kp n : ℝ) * θ) :
    (blockOfCoefficients a kp).oscillation =
      (fun n x i ↦ (vectorMode (a.frequency n) (a.phase n) (a.amplitude n) x i).re) ∧
    (blockOfCoefficients a kp).oscillatoryPressure =
      (fun n x ↦ (mode (a.frequency n) (a.phase n) (a.pressure n) x).re) := by
  unfold blockOfCoefficients vectorMode mode
  simp_all [funext_iff, coefficientBlock_velocity, coefficientBlock_pressure, ← hphase, character_eq_carrier, AngleIndependent]
export HarmonicWaveInteraction (zeroSection)
end SignedWaveUpdate

-- === NavierStokes.PhysicalResidualNaturality ===
namespace PhysicalResidualNaturality
open HarmonicResidual hiding Coefficients
open HarmonicFields HarmonicCalculus Finset Complex LabelData HarmonicMeanInteraction
variable {kr : ℝ} {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {e : EquivR D E} {φ : D → E} {v : E} {U : Set D} {d : Coefficients E} {V : D → D} {W : E → E} {a b : ℝ} {c1 c2 d1 d2}
open CoefficientsOn
theorem AffineFrameOn.waveResidualCoefficients {c l} {g} {r}
    (H : AffineFrameOn U e φ c l g r) (hφ : ∀ x, φ x = e x + v)
    (hU : IsOpen U) (hl : l ≠ 0)
    {d : LabelData D} {t : LabelData E} {B M} {Br Mr}
    (hB : ∀ x ∈ U, B x + M x = c • (Br (φ x) + Mr (φ x)))
    (hphase : EqOn (d.frequency * d.phase ·) (fun x ↦ t.frequency * t.phase (φ x)) U)
    (hangular : d.angularFrequency = t.angularFrequency)
    (hv : ∀ i, CoefficientsOn U φ c (d.velocity i) (t.velocity i))
    (hp : CoefficientsOn U φ (c*c) d.pressure t.pressure)
    (hg : ∀ i, CoefficientsOn U φ (c*c*l) (realCoefficients (d.gaussian i)) (realCoefficients (t.gaussian i)))
    (ha : ∀ i, CoefficientsOn U φ (c*c*l) (realCoefficients (d.aliasError i)) (realCoefficients (t.aliasError i))) i :
    CoefficientsOn U φ (c*c*l) (d.waveResidualCoefficients g B M i)
      (t.waveResidualCoefficients r Br Mr i) := by
  have inv m x (hx : x ∈ U) : ofReal (g.radius x ^ m)⁻¹ = l ^ m • ofReal (r.radius (φ x) ^ m)⁻¹ := by
    simp [H.radius x hx, mul_pow, hl, mul_comm]
  have := inv 1
  have hvis : ofReal g.viscosity = (c / l) • ofReal r.viscosity := by simp [eq_div_of_mul_eq hl H.viscosity]; ring
  unfold LabelData.waveResidualCoefficients residualCoefficients nonlinearResidual linearResidual transport vectorLaplacian scalarLaplacian gradient angularGenerator constantVector
  simp only [nonconstant_eq_sub]
  refine .sub ?h $ .constant $ ?h 0
  fin_cases i
  all_goals
    simp only [realCoefficients_sub, Fin.reduceFinMk, Matrix.cons_val, Pi.add_apply, mul_zero, add_zero, ← ofReal_inv, ← hangular, pow_one, funext_iff, Pi.smul_apply] at *
    apply_rules (transparency := .reducible) (maxDepth := 500) only [*, -c, -l, add, (mul _ _).reweight _, angular, sub, negate, (differentiate hU hφ H.time hphase _).reweight _, differentiate hU hφ H.radial hphase, differentiate hU hφ H.axial hphase, constant, fun _ _ ↦ hvis, fun _ _ ↦ (one_smul ℝ 2).symm, (hB · · _), CoefficientsOn.realCoefficients]
  any_goals rfl
  any_goals field_simp

end PhysicalResidualNaturality

-- === NavierStokes.ParticularWaveAssembly ===
namespace ParticularWaveAssembly
open HarmonicFields ErrorHarmonics CorrectionState HarmonicCalculus Finset Complex CopyAngularInvariance LinearWaveResidual LinearWaveBounds ContDiffOn WaveCoefficients HarmonicResidual
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ)
def modes := (Finset.Icc (-(N : ℤ)) N).erase 0
@[simp] theorem mem_modes j :
    j ∈ modes N ↔ j ≠ 0 ∧ j.natAbs ≤ N := by grind [modes]
theorem pair_apply j m a (x : D) :
    conjugatePair j a m x =
      (if m = j then a x / 2 else 0) + conj (if -m = j then a x / 2 else 0) := by
  unfold conjugatePair conjugateReverse
  simp [Finsupp.single_apply, -LaurentPolynomial.single_eq_C_mul_T]
  aesop
abbrev blockSource (r : HarmonicBlock D) j n x :=
  fun i ↦ r.velocity n i j x
def residualSource [NormedAddCommGroup D] [NormedSpace ℝ D] c u b G A j n (x : D) :=
  blockSource (residualBlock c u b G A) j n x
section
variable (k : Nseq) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) (v : ℤ → ℕ → D → ComplexVector) (p : ℤ → ℕ → D → ℂ)
def assembledBlock : HarmonicBlock D where
  velocity n i := ∑ j ∈ modes N, conjugatePair j (v j n · i)
  pressure n := ∑ j ∈ modes N, conjugatePair j (p j n)
  frequency := k
  phase := Φ
  angularFrequency := kp
theorem assembledBlock_real :
    let b := assembledBlock N k Φ kp v p
    (∀ n i, ConjugateSymmetric $ b.velocity n i) ∧ ∀ n, ConjugateSymmetric $ b.pressure n := by
  unfold ConjugateSymmetric assembledBlock
  simp [pair_apply, add_comm]
variable (n) (x : D × ℝ)
theorem assembledBlock_value i :
    (assembledBlock N k Φ kp v p).oscillation n x i =
      ∑ j ∈ modes N, (v j n x.1 i * character j (k n * Φ n x.1 + (kp n : ℝ) * x.2)).re := by
  change (evaluateHom _ _ _).re = _
  simp only [assembledBlock, map_sum, re_sum]
  congr! 1
  exact (congrArg re $ field_conjugatePair ..).trans $ ofReal_re _
theorem assembledBlock_pressure_value :
    (assembledBlock N k Φ kp v p).oscillatoryPressure n x =
      ∑ j ∈ modes N, (p j n x.1 * character j (k n * Φ n x.1 + (kp n : ℝ) * x.2)).re :=
  assembledBlock_value N k Φ kp (const _ ∘ p · ·) p n x 0
end
section
structure _root_.NavierStokes.AngularDataAt (a : WaveCoefficients E)
    (d : GraphDirections E) (ψ : ℕ → E → ℝ) (n : ℕ) : Prop where
  radius : Invariant d.angular $ a.radius n
  radial_base : Invariant d.angular $ a.radialBase n
  frequency_base : Invariant d.angular $ a.frequencyBase n
  axial_base : Invariant d.angular $ a.axialBase n
  radial_field : Invariant d.angular $ d.radialField n
  phase : ∃ p, AffinePhase d.angular p $ a.phase n
  amplitude : Invariant d.angular $ a.amplitude n
  pressure : Invariant d.angular $ a.pressure n
  cutoff : Invariant d.angular $ ψ n

theorem finite_cancellation b N (hN : b.BandLimited N)
    (hz : ∀ n i, b.velocity n i 0 = 0)
    (res : ℤ → ℕ → D × ℝ → ComplexVector)
    good gaussian
    n x
    (hcancel : ∀ j ∈ modes N, ∀ i,
      res j n x i + blockSource b j n x.1 i *
        character j (b.frequency n * b.phase n x.1 + (b.angularFrequency n : ℝ) * x.2) =
      (good j n x.1 i + gaussian j n x.1 i) *
        character j (b.frequency n * b.phase n x.1 + (b.angularFrequency n : ℝ) * x.2)) :
    (fun i ↦ ∑ j ∈ modes N, (res j n x i).re) +
        b.oscillation n x =
      (assembledBlock N b.frequency b.phase b.angularFrequency good fun _ _ _ ↦ 0).oscillation n x +
        (assembledBlock N b.frequency b.phase b.angularFrequency gaussian fun _ _ _ ↦ 0).oscillation n x := by
  funext i
  simp_all only [Pi.add_apply, ↓assembledBlock_value, HarmonicBlock.oscillation, field, re_sum, ← sum_add_distrib, evaluate_over _ _
    fun j hj ↦ (mem_modes N j).mpr ⟨by grind, hN.1 n i j hj⟩, ← add_re, add_mul]
theorem real_linearResidual_sum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    J {U} (hU : IsOpen U) ε R
    {Vr Vth Vz} Vt
    (hr : SmOn Vr U) (hth : SmOn Vth U) (hz : SmOn Vz U)
    B (v : ι → E → ComplexVector) (p : ι → E → ℂ)
    (hv : ∀ l ∈ J, ∀ i, SmOn (v l · i) U)
    (hp : ∀ l ∈ J, SmOn (p l) U) {x} (hx : x ∈ U) :
    linearResidual ε R Vr Vth Vz Vt B
      (fun y i ↦ ∑ l ∈ J, (v l y i).re) (fun y ↦ ∑ l ∈ J, (p l y).re) x =
        fun i ↦ ∑ l ∈ J, (linearResidual ε R Vr Vth Vz Vt
          (realLift B) (v l) (p l) x i).re := by
  have := realMap_linearResidual reCLM ε R Vt (B := B) hU hr hth hz (a := ∑ l ∈ J, v l) (hp := .sum fun l hl ↦ ((hp l hl).contDiffAt_open hU hx).diffAt)
  simp_all [Actual.linearResidual_sum hU, sum]
open CurlClassBounds
theorem vectorMode_germ {a b x} (h : a =ᶠ[𝓝 x] b)
    K (Φ : E → ℝ) : vectorMode K Φ a =ᶠ[𝓝 x] vectorMode K Φ b := by
  filter_upwards [h]
  unfold vectorMode mode
  grind
variable {a b : E → ComplexVector} {x} (h : GermEq x a b) {Φ Ψ}
include h

theorem realizedCoefficient_congr_germ (hPhiq : Φ =ᶠ[𝓝 x] Ψ)
    K R Vr Vth Vz :
    realizedCoefficient K R Vr Vth Vz Φ a =ᶠ[𝓝 x]
      realizedCoefficient K R Vr Vth Vz Ψ b := by
  have hc : coefficient R Vr Vth Vz Φ a =ᶠ[𝓝 x] coefficient R Vr Vth Vz Ψ b := by
    filter_upwards [h, hPhiq.fderiv (𝕜 := ℝ)]
    unfold coefficient phaseNormal along
    simp_all
  filter_upwards [h, hc, along_components_germ hc Vr, along_components_germ hc Vth, along_components_germ hc Vz]
  unfold realizedCoefficient curlRemainder cylindricalCurl
  simp_all
theorem realizedCoefficient_germ
    K R Vr Vth Vz Φ :
    realizedCoefficient K R Vr Vth Vz Φ a =ᶠ[𝓝 x]
      realizedCoefficient K R Vr Vth Vz Φ b :=
  realizedCoefficient_congr_germ h .rfl ..
end

variable {D F G ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : Finset ι} {x : D}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : LinR F G)
theorem divergence_map R Vr Vth Vz {v}
    (hv : ∀ i, DfAt (v · i) x) :
    cylindricalDivergence R Vr Vth Vz (fun y i ↦ L (v y i)) x =
      L (cylindricalDivergence R Vr Vth Vz v x) := by
  simp_all [cylindricalDivergence, along_map]

theorem divergence_sum_map_zero R Vr Vth Vz
    {v : ι → D → Fin 3 → F} (hv : ∀ j ∈ J, ∀ i, DfAt (v j · i) x)
    (hdiv : ∀ j ∈ J, cylindricalDivergence R Vr Vth Vz (v j) x = 0) :
    cylindricalDivergence R Vr Vth Vz (fun y i ↦ ∑ j ∈ J, L (v j y i)) x = 0 := by
  simp_rw [← map_sum, divergence_map L R Vr Vth Vz fun i ↦ .fun_sum (hv · · i)]
  simp_all [cylindricalDivergence, along, fderiv_fun_sum (hv · · _), smul_sum, ← sum_add_distrib]
variable {a : WaveCoefficients E} {d : GraphDirections E}
  {ψ : ℕ → E → ℝ} {n : ℕ} (h : AngularDataAt a d ψ n)
include h

theorem _root_.NavierStokes.AngularDataAt.corrected_amplitude s :
    Invariant d.angular ((a.corrected s d ψ).amplitude n) := by
  apply_rules [realizedCoefficient_invariant, Invariant.const, h.radius, h.radial_field, h.phase.choose_spec, h.cutoff.map₂ h.amplitude HSMul.hSMul]

theorem _root_.NavierStokes.AngularDataAt.corrected_pressure s :
    Invariant d.angular ((a.corrected s d ψ).pressure n) :=
  h.cutoff.map₂ h.pressure (· * ·)

theorem _root_.NavierStokes.AngularDataAt.constructedGood s :
    Invariant d.angular (a.constructedGood s d ψ n) := by
  rcases h.phase.choose_spec with hm
  let c := (a.withCutoff ψ).curlCorrection s d n
  have hz : Invariant d.angular (d.axialField s n) := .const _
  have hf : Invariant d.angular (d.fastField n) := .const _
  rcases phaseNormal_invariant h.radius h.radial_field (.const d.angular) hz hm with hn
  rcases h.corrected_amplitude s with hu
  have hC : Invariant _ c := fun x t ↦ by
    simpa [c, corrected, addAmplitude, withCutoff, h.cutoff x t, h.amplitude x t] using hu x t
  rcases h.corrected_pressure s with hp
  have ht : Invariant d.angular (d.timeField s n) :=
    fun _ _ ↦ rfl
  change Invariant _
    $ principal _ _ _ _ _ _ _ _ _ _ c 0 + remainder _ _ _ _ _ _ _ _ _ _ _ _
      ((a.corrected ..).amplitude n) ((a.corrected ..).pressure n)
  intro x t
  funext i
  have key {F} {f : E → F} : Invariant d.angular f → f _ = f x := (· x t)
  cases h
  simp_all (maxDischargeDepth := 4) [addAmplitude, withCutoff,
    LinearWaveResidual.principal, LinearWaveResidual.remainder, shear, slowTransport, materialPhaseDefect,
    baseDerivativeRemainder, strippedPressureGradient, viscousRemainder, Invariant.along,
    Invariant.const, Invariant.component, congrFun $ hC x t, congrFun $ hu x t,
    base_invariant, hn.map (· 0), hn.map (· 2)]
  simp_all [along, ← fderiv_comp_add_right $ t • d.angular, hm _ t]
end ParticularWaveAssembly

namespace VariableGaugeMean
open PressureStream PhysicalMeanDomain SimilarityCoordinates Real
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {coord : ℝ} (hc : 0 < coord) (hc1 : coord < 1)
theorem freezeSlow_contDiff {U s} (hs : s ∈ U)
    {f : Lift S → ℝ} (hf : SmOn f $ slowDomain U) :
    Sm (freezeSlow s f) :=
  hf.comp_contDiff (by fun_prop) fun _ ↦ hs
def radialRatio (ell : S → ℝ) (z : Lift S) := z.1.1 / ell z.slowPair
theorem radialRatio_contDiffOn {U : Set S} {ell}
    (hl : SmOn ell U) (hp : ∀ s ∈ U, 0 < ell s) :
    SmOn (radialRatio ell) $ slowDomain U :=
  contDiffOn_fst.fst.div (hl.comp contDiffOn_fst.snd fun _ ↦ id) fun _ ↦ ne_of_gt ∘ hp _
def qLength coord (s : Plane) :=
  sqrt $ coordinateQ coord s
include hc hc1
theorem qLength_pos
    {s} (hs : 0 < s.1) : 0 < qLength coord s :=  sqrt_pos_of_pos (coordinateQ_spec hc hc1 hs).1
theorem qLength_contDiffOn :
    SmOn (qLength coord) {s : Plane | 0 < s.1} := fun _ hs ↦ ((coordinateQ_smooth hc hc1 hs).sqrt
    (coordinateQ_spec hc hc1 hs).1.ne').contDiffWithinAt
end VariableGaugeMean

/-- The normalized open strip and the moving open shell describe the same radial fiber. -/
theorem div_mem_radial_iff {r l a b : ℝ} (hl : 0 < l) :
    r / l ∈ Ioo a b ↔ r ∈ Ioo (l * a) (l * b) := by
  simp
  field_simp

-- === NavierStokes.LocalSignedRequest ===
namespace LocalSignedRequest
open WeightedRadialPrimitive MeanMomentBounds MeanRankUpdate PhysicalCoordinateBounds PhysicalMeanDomain Real SignedStressPrimitive SignedWaveUpdate SimilarityCoordinates VariableGaugeMean PressureStream JetBounds StripData
structure SlowRegion (coord : ℝ) where
  carrier : Set Plane
  isOpen : IsOpen carrier
  coord_pos : 0 < coord
  coord_lt_one : coord < 1
  qlo : ℝ
  qhi : ℝ
  qlo_pos : 0 < qlo
  time_pos : ∀ s ∈ carrier, 0 < s.1
  q_mem : ∀ s ∈ carrier, coordinateQ coord s ∈ Icc qlo qhi
def SlowRegion.of_window {coord qlo qhi : ℝ} (hc : 0 < coord) (h1 : coord < 1)
    (hl : 0 < qlo) : SlowRegion coord where
  carrier := {z | 0 < z.1 ∧ coordinateQ coord z ∈ Ioo qlo qhi}
  isOpen := ContinuousOn.isOpen_inter_preimage
    (fun _ hz ↦ (coordinateQ_smooth hc h1 hz).continuousAt.continuousWithinAt)
    (isOpen_lt continuous_const continuous_fst) isOpen_Ioo
  coord_pos := hc
  coord_lt_one := h1
  qlo := qlo
  qhi := qhi
  qlo_pos := hl
  time_pos _ := And.left
  q_mem _ hz := Ioo_subset_Icc_self hz.2
variable {coord} (U : SlowRegion coord)
  {a : ℝ} (b) {cL cR : ℝ} (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR) {ε L : ℕ → ℝ} (scaleBounds : JetScaleBounds ε L)
theorem _root_.NavierStokes.VariableGaugeMean.lpos : ∀ s ∈ U.carrier, 0 < qLength coord s := by cases U; intros; apply_rules [qLength_pos]
theorem _root_.NavierStokes.VariableGaugeMean.lcd : SmOn (qLength coord) U.carrier := by cases U; apply_rules [qLength_contDiffOn, ContDiffOn.mono]
def profileMap coord (x : MeanPoint) :=
  ((x.1.1 / sqrt (chartQ coord x), x.1.2), x.2)

theorem profileMap_smooth :
    SmOn (profileMap coord) (slowDomain U.carrier) :=
  ((radialRatio_contDiffOn (lcd U) $ lpos U).prodMk contDiffOn_fst.snd).prodMk contDiffOn_snd
theorem SlowRegion.chartQ_pos {x}
    (hx : x.slowPair ∈ U.carrier) : 0 < chartQ coord x :=
  U.qlo_pos.trans_le (U.q_mem _ hx).1
def movingStripData
 :=
  let s := localStripData b ha hcL hcR scaleBounds U.isOpen
  let h := profileMap_smooth U
  s.on (profileMap coord) (slowDomain U.carrier ∩ profileMap coord ⁻¹' s.domain)
    (h.continuousOn.isOpen_inter_preimage (slowDomain_open U.isOpen) s.isOpen_domain)
    (h.mono inter_subset_left) (fun _ hx ↦ hx.2)
theorem movingStrip_domain
    x :
    x ∈ (movingStripData U b ha hcL hcR scaleBounds).domain ↔
      x.slowPair ∈ U.carrier ∧ (profileMap coord x).1.1 ∈ Ioo a b :=
  and_congr_right and_iff_left

theorem SlowRegion.kernel_jets {coord rlo rhi κ} (U : SlowRegion coord)
    (C : JetContext κ MeanPoint) (hS : ∀ i, C.carrier i ⊆ slowDomain U.carrier)
    (hR : ∀ i x, x ∈ C.carrier i → x.radialCoord ∈ Icc rlo rhi)
    {g} (hg : SmOn g positiveTime) :
    WeightedJets C (fun _ _ ↦ 1) 0 (fun _ ↦ chartKernel coord g) :=
  chartKernel_jets U.coord_pos U.coord_lt_one C U.qlo_pos
    (fun i _ hx ↦ U.time_pos _ $ hS i hx) (fun i _ hx ↦ U.q_mem _ $ hS i hx) hR hg

theorem moving_radial_bounds {coord a b} {U : SlowRegion coord} (ha : 0 < a) {x} (hx : x.slowPair ∈ U.carrier) (hr : (profileMap coord x).1.1 ∈ Ioo a b) :
    x.1.1 ∈ Icc (sqrt U.qlo * a) (sqrt U.qhi * b) := by
  cases (U.q_mem _ hx).imp sqrt_le_sqrt sqrt_le_sqrt
  cases (div_mem_radial_iff $ lpos U _ hx).mp hr
  cases hr
  unfold qLength at *
  constructor
  all_goals nlinarith
def MovingSupport a b coord (U : Set Plane) (f : MeanPoint → ℝ) :=
  ∀ x, x.1.2 ∈ U → f x ≠ 0 → (profileMap coord x).1.1 ∈ Icc a b
-- From here on the strip data is implicit (and the scale sequences are typed as `Nseq`).
variable {U b ha hcL hcR} {ε L : Nseq} {scaleBounds : JetScaleBounds ε L} {f : ℕ → MeanPoint → ℝ}
theorem chartKernel_unweighted
    {g}
    (hg : SmOn g positiveTime) :
    UnweightedClass (movingStripData U b ha hcL hcR scaleBounds) 0
      (fun _ ↦ chartKernel coord g) := by
  unfold UnweightedClass MemClass StripData.Jets
  rw [neg_zero]
  apply U.kernel_jets
  intro
  exact inter_subset_left.trans inter_subset_left
  intro _ _ hx
  exact moving_radial_bounds ha hx.1.1 hx.1.2.1
  assumption

theorem meanClass_of_movingSupport {lo hi α : ℝ} {f}
    (hlo : a < lo) (hhi : hi < b) (hs : ∀ n, MovingSupport lo hi coord U.carrier (f n))
    (hb : UnweightedClass (movingStripData U b ha hcL hcR scaleBounds) α f) :
    MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f :=
  let ⟨δ, hdelta, hmargin⟩ := isCompact_Icc.exists_forall_le'
    ((logStripData (X := ℝ × ℝ) b ha hcL hcR scaleBounds).zeta_smooth.continuousOn.comp (continuousOn_id.prodMk continuousOn_id) (Icc_subset_Ioo hlo hhi))
    (fun r hr ↦ zeta_pos cL cR $ logPosition_mem ha $ Icc_subset_Ioo hlo hhi hr)
  hb.reweight_factor (fun _ _ hx ↦ StripData.zeta_nonneg _ _ hx.1) (inv_nonneg.mpr hdelta.le)
    (P := fun _ x ↦ δ ≤ (movingStripData U b ha hcL hcR scaleBounds).zeta x)
    (fun _ i x _ hi ↦ by
      simp only [neg_neg, mul_one]
      rw [mul_left_comm]
      exact le_mul_of_one_le_right (rpow_nonneg (scaleBounds.eps_pos i).le α) ((one_le_inv_mul₀ hdelta).2 hi))
    fun n x hx hsmall ↦
    have hnear := (slowDomain_open U.isOpen).mem_nhds hx.1.1
    (JetBounds.FlatAt.of_germ (by filter_upwards [hnear, ((profileMap_smooth U).continuousOn.continuousAt hnear).fst.fst.eventually $ isClosed_Icc.compl_mem_nhds fun h ↦ hsmall (hmargin _ h)] with y hy hr using of_not_not (hr ∘ hs n y hy))).2

theorem moving_radialCoefficient {lo hi} k {f}
    (hf : Sm f) (hlo : a < lo) (hhi : hi < b) (hs : support f ⊆ Icc lo hi) :
    MeanClass (movingStripData U b ha hcL hcR scaleBounds) 0
      (fun _ x ↦ (sqrt (chartQ coord x) ^ k)⁻¹ * f (profileMap coord x).1.1) :=
  meanClass_of_movingSupport hlo hhi (fun _ _ _ hn ↦ hs $ right_ne_zero_of_mul hn) $
    chartKernel_unweighted (g := fun y ↦ (sqrt y.1 ^ k)⁻¹ * f (y.2.1 / sqrt y.1)) $ by
      unfold SmOn
      fun_prop (disch := simp_all [positiveTime, ne_of_gt])
theorem meanClass_liftedTorusAverage
    {a b cL cR} {ha : 0 < a} {hcL : 0 < cL} {hcR : 0 < cR}
    {ε L} {scaleBounds : JetScaleBounds ε L}
    {α}
    (hf : ∀ n, SmOn (f n) $ slowDomain U.carrier)
    (hclass : MeanClass (movingStripData U b ha hcL hcR scaleBounds) α f) :
    MeanClass (movingStripData U b ha hcL hcR scaleBounds) α
      (liftedTorusAverage $ f ·) := by
  apply liftedTorusAverage_fiberLocal.jets (P := ⊤) (d := 0)
    (range ∘ PressureStream.torusFiber) hclass U.isOpen hf
    (fun _ ↦ inter_subset_left.trans inter_subset_left) (hK := fun m ↦ ⟨1, zero_le_one, ?_⟩)
  all_goals aesop (add safe liftedTorusAverage_contDiff, safe liftedTorusAverage_jet_bound)

def requestedStress (P : Patch) (coord : ℝ)
    (c : CorrectionState.Context MeanPoint) (u : CorrectionState.State MeanPoint) :
    ℕ → MeanPoint → Vec2 :=
  fun n x ↦ ![physicalBarSigma P 2 (coordinateQ coord)
      (u.thetaResidual c n) (x.1.1, x.1.2),
    physicalBarSigma P 1 (coordinateQ coord)
      (u.axialResidual c n) (x.1.1, x.1.2)]
variable (s : StripData MeanPoint) (P) (coord : ℝ) (c u) (v : Plane)
def fullRequest :
    ℕ → WavePoint → Vec2 :=
  fun n x ↦ (s.epsilon n)⁻¹ • requestedStress P coord c u n x.1
theorem fullRequest_angle_frozen :
    FrozenAlong (0, 1) (fullRequest s P coord c u) := by
  intro
  aesop
theorem fullRequest_torus_frozen :
    FrozenAlong (((0, 0), v), 0) $ fullRequest s P coord c u := by
  intro
  aesop
end LocalSignedRequest

-- === NavierStokes.PhysicalParticularWave ===
namespace PhysicalParticularWave
open TorusInverse HarmonicResidual MeanChartCompatibility VariableGaugeMean ChartScales GraphCalculus PhysicalResidualBridge.ScaledGraph Real SpatialCurl CoordinateAlgebra PhysicalGraphBounds PhysicalResidualBridge
variable {z} (h) {K Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr) (a b)
abbrev slowProjection : LinR WavePoint SlowPoint :=
  PressureStream.parameterProjection.comp meanProjection
abbrev torusReadout : LinR WavePoint Plane :=
  PressureStream.torusProjection.comp meanProjection
theorem ratioPower_comp {Q Qm Qr} (hQm : 0 < Qm) a :
    ratioPower Q Qm a * ratioPower Qm Qr a = ratioPower Q Qr a :=
  div_mul_div_cancel₀ $ by positivity
theorem ratioPower_balance {Q Qr} (hQ : 0 < Q) (hQr : 0 < Qr) a b :
    ratioPower Q Qr a * Q ^ b = ratioPower Q Qr (a + b) * Qr ^ b := by
  grind [ratioPower, rpow_add, rpow_pos_of_pos]
section
-- The ratio-power identities need both positivity hypotheses.
include hQ hQr
theorem ratioPower_pos :
    0 < ratioPower Q Qr a := div_pos (by positivity) $ rpow_pos_of_pos hQr _
omit hQ in
theorem ratioPower_rescale : ratioPower Q Qr a * Qr ^ a = Q ^ a :=
  div_mul_cancel₀ _ $ by positivity
theorem ratioPower_cancel :
    ratioPower Q Qr a * Q ^ (-a) = Qr ^ (-a) := by
  simp [ratioPower, rpow_neg, *, le_of_lt]
  field_simp
theorem ratioPower_mul :
    ratioPower Q Qr a * ratioPower Q Qr b = ratioPower Q Qr (a + b) := by
  grind [ratioPower, rpow_add]
theorem halfPower_rpow :
    ratioPower Q Qr (1 / 2) ^ b = ratioPower Q Qr (b / 2) := by
  simp [ratioPower, div_rpow, ← rpow_mul, hQ.le, hQr.le, rpow_nonneg]
  ring_nf

theorem ratioPower_div :
    ratioPower Q Qr a / ratioPower Q Qr b = ratioPower Q Qr (a - b) := by
  grind [ratioPower, rpow_sub]

theorem qLength_slowPairChange {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {s : Plane} (hs : 0 < s.1) :
    qLength (2 * h) (slowPairChange h Q Qr s) = ratioPower Q Qr (1 / 2) * qLength (2 * h) s := by
  rcases div_pos hQ hQr with hq
  unfold qLength slowPairChange ratioPower
  simp [Prod.map, ← div_rpow hQ.le hQr.le,
    SimilarityHomogeneity.coordinateQ_scale_h hh hh1 hq hs, sqrt_mul hq.le, sqrt_eq_rpow]
end
theorem parameterChange_comp h Q Qm Qr (hQm : 0 < Qm) p :
    parameterChange h Qm Qr (parameterChange h Q Qm p) = parameterChange h Q Qr p :=
  by simp [mul_comm, mul_assoc, ratioPower_comp hQm]

theorem _root_.NavierStokes.MeanChartCompatibility.absoluteSlow_change {Q Qr : ℝ}
    (hQr : 0 < Qr) h p :
    absoluteSlow h Qr (parameterChange h Q Qr p) =
      absoluteSlow h Q p := by
  simp [ratioPower, sqrt_eq_rpow]
  field_simp
  trivial

theorem _root_.NavierStokes.BaseChartJets.bandCylinder_change {Q Qr : ℝ} (hQr : 0 < Qr)
    h (x : WavePoint) :
    BaseChartJets.bandCylinder h Qr ((parameterChange h Q Qr x.1.1, x.1.2), x.2) =
      BaseChartJets.bandCylinder h Q x := by
  rw [BaseChartJets.bandCylinder, MeanChartCompatibility.absoluteSlow_change hQr]

theorem _root_.NavierStokes.BaseChartJets.bandPoint_change {Q Qr : ℝ} (hQr : 0 < Qr) h p :
    BaseChartJets.bandPoint h Qr (parameterChange h Q Qr p) = BaseChartJets.bandPoint h Q p :=
  BaseChartJets.bandCylinder_change hQr h ((p, 0), 0)

open PhysicalResidualNaturality (scalarEquiv) in
section
abbrev _root_.NavierStokes.GaugeStateCoherence.chartEquiv
    {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {l : ℝ} (hl : l ≠ 0) (P : EquivR S T) k :=
  ((scalarEquiv l hl).prodCongr P).prodCongr (coverPower k)

def _root_.NavierStokes.PhysicalResidualNaturality.slowPairEquiv (h : ℝ) {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr) :=
  (scalarEquiv (ratioPower Q Qr 1) (ratioPower_pos hQ hQr _).ne').prodCongr
    (scalarEquiv (ratioPower Q Qr $ CoordinateAlgebra.D h) (ratioPower_pos hQ hQr _).ne')

def _root_.NavierStokes.PhysicalResidualNaturality.chartEquiv (h : ℝ) {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr) gap :=
  GaugeStateCoherence.chartEquiv
    (ratioPower_pos hQ hQr (1 / 2)).ne' (PhysicalResidualNaturality.slowPairEquiv h hQ hQr) gap
end
@[simp] theorem _root_.NavierStokes.PhysicalResidualNaturality.chartEquiv_apply
    gap (x : MeanPoint) :
    PhysicalResidualNaturality.chartEquiv h hQ hQr gap x =
      (parameterChange h Q Qr x.1, coverPower gap x.2) := rfl

/-- The mean overlap map extended by the unchanged angle. -/
def cylinderChange (gap : ℕ) :
    EquivR WavePoint WavePoint :=
  (PhysicalResidualNaturality.chartEquiv h hQ hQr gap).prodCongr (.refl ℝ ℝ)

@[simp] theorem cylinderChange_apply h {Q Qr} (hQ : 0 < Q) (hQr : 0 < Qr) gap x :
    cylinderChange h hQ hQr gap x =
      (PhysicalResidualNaturality.chartEquiv h hQ hQr gap x.1, x.2) := rfl
section
variable (Q Qr)
def velocityWeight := ratioPower Q Qr $ A h
def clockWeight := ratioPower Q Qr (1 + h)
def sourceWeight := ratioPower Q Qr $ 2 * A h + 1 / 2
def pressureWeight := ratioPower Q Qr $ 2 * A h
end
theorem clock_eq_velocity_radial {Q Qr} (hQ : 0 < Q) (hQr : 0 < Qr) (h : ℝ) :
    clockWeight h Q Qr = velocityWeight h Q Qr * ratioPower Q Qr (1 / 2) := by
  grind [clockWeight, velocityWeight, ratioPower_mul, A]

def normalWeight Q Qr K Kr := Kr / K * ratioPower Q Qr (1 / 2)
theorem normalWeight_comp {Q Qm Qr K Km Kr} (hQm : 0 < Qm) (hKm : Km ≠ 0) :
    normalWeight Q Qm K Km * normalWeight Qm Qr Km Kr = normalWeight Q Qr K Kr := by
  grind [normalWeight, ratioPower_comp]
theorem clock_mul_velocity {Q Qr} (hQ : 0 < Q) (hQr : 0 < Qr) h :
    clockWeight h Q Qr * velocityWeight h Q Qr = sourceWeight h Q Qr := by
  unfold clockWeight velocityWeight sourceWeight A
  grind [ratioPower_mul]
theorem pressure_scaling {Q Qr Kr} (hQ : 0 < Q) (hQr : 0 < Qr) (hK : K ≠ 0) (hKr : Kr ≠ 0) h :
    (clockWeight h Q Qr * velocityWeight h Q Qr / normalWeight Q Qr K Kr) * (Kr / K) =
      pressureWeight h Q Qr := by
  unfold normalWeight pressureWeight
  field_simp
  grind [clock_mul_velocity, sourceWeight, ratioPower_div]
open ResidualStability in
theorem spatialCurl_finset_sum {ι : Type} S (A : ι → VelocityField) (hA : ∀ i ∈ S, DfAt (A i) z) :
    spatialCurl (fun w ↦ ∑ i ∈ S, A i w) z =
      ∑ i ∈ S, spatialCurl (A i) z := by
  simp [spatialCurl_eq_full $ .fun_sum hA, fderiv_fun_sum hA,
    Finset.sum_congr rfl (spatialCurl_eq_full $ hA · ·)]

-- The cylinder-change identities reuse the positivity hypotheses of the ratio-power lemmas.
variable (h : ℝ) (i gap)
include hQ hQr
theorem cylinderChange_radial x :
    cylinderChange h hQ hQr gap ((commonGraph Q h i).radial x) =
      ratioPower Q Qr (1 / 2) • (commonGraph Qr h $ i + gap).radial (cylinderChange h hQ hQr gap x) := by
  simp [radial, HarmonicResidual.liftDirection, commonGraph, coverPower_apply, cover_pow_radialDirection, -pow_apply_eq_iterate, smul_smul, radialSpeed]
  congr 1
  grind [ratioPower_rescale, halfPower_rpow, MeanChartCompatibility.mul_rpow_pos_left, ratioPower_pos, ratioPower_mul]

theorem cylinderChange_axial x :
    cylinderChange h hQ hQr gap ((commonGraph Q h i).axial x) =
      ratioPower Q Qr (1 / 2) • (commonGraph Qr h $ i + gap).axial (cylinderChange h hQ hQr gap x) := by
  unfold axial HarmonicResidual.liftDirection commonGraph
  simp_all [ratioPower_balance, D]

theorem cylinderChange_temporal x :
    cylinderChange h hQ hQr gap ((commonGraph Q h i).temporal x) =
      clockWeight h Q Qr • (commonGraph Qr h $ i + gap).temporal (cylinderChange h hQ hQr gap x) := by
  simp_all [temporal, HarmonicResidual.liftDirection, commonGraph, coverPower_apply, cover_pow_timeDirection, -pow_apply_eq_iterate, smul_smul, clockWeight, ratioPower_balance]
  congr 1
  grind [ratioPower_rescale]
end PhysicalParticularWave

end
end NavierStokes
