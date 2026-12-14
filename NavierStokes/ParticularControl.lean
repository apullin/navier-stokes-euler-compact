import NavierStokes.GaugeDefectTransport
import PDE.JetAlgebra.WaveEdgeExtension

/-!
# Scaled control of particular waves

Material defects and residual classes of the primary pulses, gauge and temporal state coherence,
band jets of the radial base, the base correction context, signed copy bounds, scaled particular
controls with envelopes, frames, patches and slot costs, Gaussian coverage, and preservation of
label supports.
-/

open NavierStokes.PhysicalGraphBounds (bandGrowth)
open scoped ContDiff Topology InnerProductSpace
namespace NavierStokes
open ChartScales VariableGaugeMean ProblemStatement OutgoingProfile CommonCoverSolve WeightedClasses SmoothCovariance GaussianTailFlat PhysicalClassBounds

noncomputable section
open Filter Function Set Real BasePhaseGeometry BaseResidual CoordinateAlgebra LeadingStressWeights LinearWaveBounds LocalSignedRequest MeanChartCompatibility NominalConeAssembly PhaseJetBounds PhysicalMeanDomain PhysicalResidualNaturality PositiveRepresentatives TemporalMeanUpdate
-- === NavierStokes.PrimaryMaterialDefect ===
namespace PrimaryMaterialDefect
def expression (ε p pz x0 v b G FR GR FT GT FZ GZ : ℝ) :=
  b * x0 - v * (b * (p * FR + pz * GR) - ε * (p * FT + pz * GT) +
    ε * G * (p * FZ + pz * GZ))
end PrimaryMaterialDefect

-- === NavierStokes.PrimaryResidualClass ===
namespace PrimaryResidualClass
open CorrectionState HarmonicResidual HarmonicWaveInteraction LinearWaveBounds.GraphDirections LinearWaveResidual
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
section
variable (c : Context D)
def directions :
    GraphDirections $ D × ℝ where
  radial := (c.operators.eR, 0)
  auxiliary := (c.operators.vR, 0)
  axial := (c.operators.eZ, 0)
  angular := (0, 1)
  slow := (c.operators.eT, 0)
  fast := (c.operators.vT, 0)
  radialScale := c.operators.radialFrequency
  fastScale := c.operators.fastCoefficient
  radialProfile := fun p ↦ c.operators.radialProfile p.1
theorem directions_radial n :
    (directions c).radialField n =
      liftDirection (contextFrame c n).radial := by
  funext
  simp [directions, radialField,
    liftDirection, contextFrame, smul_smul]
end
section
variable {s : StripData D} {c : Context D} {n} (he : s.epsilon n = c.epsilon n)
include he
theorem directions_axial
    :
    (directions c).axialField (productStrip s) n =
      liftDirection (contextFrame c n).axial := by
  funext
  simp [directions, axialField, contextFrame, ← he]
  rfl
theorem directions_time :
    (directions c).timeField (productStrip s) n =
      liftDirection (contextFrame c n).time := by
  funext
  simp [directions, fastField, timeDirection, liftDirection, contextFrame, productStrip, StripData.pullback, he]
end
open Complex in
@[simp] def realProjection := ofRealCLM.comp reCLM
export ParticularWaveAssembly (divergence_map)
end PrimaryResidualClass
-- === NavierStokes.GaugeStateCoherence ===
namespace GaugeStateCoherence
section
open CorrectionState hiding Lift
open PressureStream hiding pressureSource
open PhysicalParticularWave
variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
structure GaugeOn (V : Set S) (l : ℝ) (P : LinR S T) (k : ℕ)
    (g : GaugeData S) (r : GaugeData T)
    (n nr : ℕ) : Prop where
  exponent : r.exponent = g.exponent
  inner : r.inner = g.inner
  outer : r.outer = g.outer
  positive : ∀ s ∈ V, 0 < g.length n s
  length : ∀ s ∈ V, r.length nr (P s) = l * g.length n s
  frequency : g.frequency n • coverMap k g.radialDirection =
    (r.frequency nr * l ^ g.exponent) • r.radialDirection
abbrev bandScale n m := ratioPower (Q n) (Q m) (1 / 2)
theorem bandScale_pos n m : 0 < bandScale n m :=
  ratioPower_pos (Q_pos n) (Q_pos m) _
theorem bandScale_div n m :
    bandScale n m = (Q n / Q m) ^ (1 / 2 : ℝ) := by
  simp [ratioPower, div_rpow, Q_pos, le_of_lt]

section
variable (h : ℝ)
section
variable (n m)
abbrev bandVelocityScale := velocityWeight h (Q n) (Q m)
theorem bandVelocityScale_div :
    bandVelocityScale h n m = (Q n / Q m) ^ A h := by
  simp [div_rpow, Q_pos, le_of_lt]
  rfl
abbrev bandSlowEquiv := slowPairEquiv h (Q_pos n) (Q_pos m)
@[simp] theorem bandSlowEquiv_apply s :
    bandSlowEquiv h n m s =
      (Q n / Q m * s.1, (Q n / Q m) ^ D h * s.2) := by
  simp [slowPairEquiv, ratioPower, div_rpow, Q_pos, le_of_lt]
end
abbrev bandChartEquiv n m k :=
  PhysicalResidualNaturality.chartEquiv h (Q_pos n) (Q_pos m) k

theorem bandPressure_rescale n m :
    (bandVelocityScale h n m * bandVelocityScale h n m) * Q m ^ (2 * A h) =
      Q n ^ (2 * A h) :=
  by simp [weight_pressure, Q_pos, pressureWeight, ratioPower_rescale]

end
theorem qLength_bandSlowEquiv {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    n m {s} (hs : 0 < s.1) :
    qLength (2*h) (bandSlowEquiv h n m s) =
      bandScale n m * qLength (2*h) s :=
  qLength_slowPairChange (Q_pos n) (Q_pos m) hh hh1 hs
end
end GaugeStateCoherence
-- === NavierStokes.BaseRadialJets ===
open BaseChartJets
namespace BaseRadialJets
open AxisymmetricFields PhaseCalculus
open SlowBorelBase hiding Chart Inner
variable {d : Coefficients} {C : ℝ} {a : ℕ → ℕ}
section
variable (a : ℕ → ℕ)
variable (h : ℝ) (d : Coefficients) in
def reducedRadial Q p :=
  -(p.1 / 2) * slowZ (fun q ↦ axialFactor h q * slowSum a h (bundleComponent 0 d 0)
    (scaleMap Q $ normalizedCoordinates h q)) p
def radial (h C : ℝ) d
    Q p :=
  Q ^ A h * baseVelocity a h C d (bandPoint h Q p) 0
end
theorem radial_eq (ha : StrictMono a) {h Q} (hh : 0 < h) (hh1 : h < 1 / 2) (hQ : 0 < Q) (hd : SmoothCoefficients d) {p} (hT : 0 < p.2.1) :
    radial a h C d Q p = Q ^ h * reducedRadial a h d Q p := by
  choose hd0 hd1 using stream_df ha hh hh1 hd C (bandPoint_time (h := h) hQ hT) (bandPoint h Q p).2
  rcases velocity_zero hd0 hd1 with hv
  rw [bandPoint_profile hQ.le] at *
  unfold radial reducedRadial slowZ rDeriv
  erw [hv, (((hd0.hasFDerivAt.comp p $ bandProfile_hasFDerivAt ..).const_mul $ Q ^ A h).congr_of_eventuallyEq ?_).fderiv]
  simp [partialZ, bandPoint]
  rw [show ((0, 0, Q ^ D h) : Chart) = Q ^ D h • (0, 0, 1) by simp, map_smul, smul_eq_mul, D, rpow_sub hQ, sqrt_eq_rpow]
  field_simp
  filter_upwards [continuousAt_snd.fst $ Ioi_mem_nhds hT] with q hq
  unfold streamFactor physicalProfile
  rw [comp_apply, physicalChart_band hh hh1 hQ hq]
  simp [axialFactor, mul_rpow hQ.le (normalizedCoordinates_q_pos hh hh1 hq).le, ← mul_assoc, ← rpow_add hQ]
  left
  rfl
end BaseRadialJets
-- === NavierStokes.PrimaryGeometryAssembly ===
namespace PrimaryGeometryAssembly
open FinalSlowBase PartitionedCovariance SquaredPartition PrimaryRepresentatives
variable {N : ℕ}
section
variable {F} (W : NominalProfile.Witness F)
abbrev referenceSet := AlignedProfileSpectralCone.referenceSet W
abbrev Index N :=
  CellIndex F.h (activeLeft W)
    (activeRight W) N
variable {W} in
def label (L : Index W N) := L.val.val
theorem label_injective : Injective $ label (W := W) (N := N) :=
  Subtype.val_injective.comp Subtype.val_injective
def domain N : Domain (Index W N) SlowPoint :=
  cellDomain F.h (activeLeft W) (activeRight W) N
    (fun n k ↦ {p | ∀ j, |SlotColoring.slowCoord p j - nativeSpacing n * (k j : ℝ)| < 2 * nativeSpacing n} ∩ positiveTime)
    fun _ _ ↦ .inter (ofPred_forall _ ▸ isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) continuous_const) positiveTime_open
-- Keep projections visible to callers that unfold either reindexed domain.
abbrev reindexDomain
    {ι κ X} [NormedAddCommGroup X] (V : Domain ι X) (f : κ → ι) : Domain κ X where
  scale i := V.scale (f i)
  carrier i := V.carrier (f i)
  isOpen _ := V.isOpen _
  one_le_scale _ := V.one_le_scale _
  growth i := V.growth (f i)
  scale_le_growth _ := V.scale_le_growth _
section
variable {W}
def selectedDomain {ι} {N} (index : ι → Index W N) : Domain ι SlowPoint :=
  reindexDomain (domain W N) index
section
variable (L : Index W N)
def representative :=
  PositiveRepresentatives.representative (referenceSet W) L.val
theorem native_support_in_carrier :
    tsupport (nativeMask L.val.val.1 L.val.val.2) ∩
      positiveTime ⊆ (domain W N).carrier L :=
  have := L.val.property.1
  inter_subset_inter_left _ fun _ h j ↦ by linarith [nativeMask_tsupport_subset this _ h j, nativeSpacing_pos this]
theorem carrier_in_baseDomain :
    (domain W N).carrier L ⊆ uncurry positiveCell (label L) :=
  fun _ hp ↦ enlarged_positive_subset_cell L.val.property.1 _ $ hp.imp_left (le_of_lt $ · ·)
end
end
theorem physicalMask_has_index {L}
    (hL : 1 ≤ L.1) (hN : N ≤ L.1) {q} {x : SlowPoint}
    (hq : 0 < q) (hR : 0 ≤ x.1) (hT : 0 < x.2.1)
    (he : SimilarityCoordinates.forwardScalar (2 * F.h) x.2.2 q = x.2.1)
    (hX : x.1 ^ 2 / (2 * q) ∈ Icc (activeLeft W)
      (activeRight W))
    (hm : mask (D F.h) L q x ≠ 0) :
    ∃ i : Index W N, label i = L :=
  let ⟨A, hA⟩ := physicalMask_has_positive_representative L hL hq hR hT he hX hm
  ⟨⟨A, by simp_all⟩, hA⟩
variable {W} (H : Certificate W) {ld : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness ld)
def _root_.NavierStokes.BaseContextAssembly.frequencySlow upper B n :=
  frequency (scales H v upper B) F.h W.norm
    (coefficients H v) $ Q n
def _root_.NavierStokes.BaseContextAssembly.axialSlow upper B n :=
  axial (scales H v upper B) F.h
    (coefficients H v) $ Q n
open BaseContextAssembly (frequencySlow axialSlow)
def leadingFrequency :=
  BaseChartJets.leadingFrequency F.h W.norm $ coefficients H v
def leadingAxial :=
  BaseChartJets.leadingAxial F.h $ coefficients H v
def shear :=
  PhaseEstimates.shearVector (leadingFrequency H v) $ leadingAxial H v
structure Prepared (upper : ℝ) (B : ℕ) (r0 : ℝ) (N0 : ℕ) where
  N : ℕ
  threshold : N0 ≤ N
  M : ℝ
  u : ℝ
  one_le_M : 1 ≤ M
  u_pos : 0 < u
  u_le : u ≤ M
  length_bound : 1 / (2 * r0) ≤ M
  slot_bound : 4 * r0 * Tg ≤ M
  base : ∀ L : Index W N,
    PhaseEstimates.LocalBaseBounds
      (fun x ↦ (frequencySlow H v upper B (cellBand L) x, axialSlow H v upper B (cellBand L) x))
      (fun x ↦ (leadingFrequency H v x, leadingAxial H v x)) (uncurry positiveCell (label L)) M
      $ epsilon F.h $ cellBand L
  base_jets : PolynomialJets (domain W N) fun L x ↦
    (frequencySlow H v upper B (cellBand L) x, axialSlow H v upper B (cellBand L) x)
  radius_pos : ∀ (L : Index W N) (p : SlowPoint), p ∈ (domain W N).carrier L → 0 < p.1
  radius : ∀ (L : Index W N) (p : SlowPoint), p ∈ (domain W N).carrier L →
    1 / M ≤ |p.1| ∧ |p.1| ≤ M
  parameters : ∀ L : Index W N,
    ParameterBounds M
      (leadingFrequency H v $ representative L) $ shear H v $ representative L
  cone : ∀ L : Index W N,
    ReferenceCone (leadingFrequency H v $ representative L)
      $ shear H v $ representative L
  large : ∀ n, N ≤ n → LargeBand F.h M u n
def phaseSign (c : Fin 2) : ℝ := if c = 0 then 1 else -1

section
variable {H v} {upper B r0 N0} (a : Prepared H v upper B r0 N0)
def selectedFamily {ι} (index : ι → Index W a.N) (sign : ι → Fin 2) :
    FamilyData (selectedDomain index) F.h r0 a.u a.M :=
  let band i := cellBand (index i)
  let q := representative ∘ index
  let f := leadingFrequency H v
  let g i := shear H v (q i)
  have hp := a.parameters
  have hc := a.cone
  have hlow L := inv_eq_one_div a.M ▸ (hp L).positive_lower $ hc _
  {
    band := band
    scale_eq _ := rfl
    F := frequencySlow H v upper B ∘ band
    G := axialSlow H v upper B ∘ band
    F0 := f
    G0 := leadingAxial H v
    U := uncurry positiveCell ∘ label ∘ index
    q0 := q
    K i := transverseDirection (g i)
    lam i := lambda0 (f (q i)) (g i)
    c0 i := c0 (f (q i)) (g i)
    sigma := phaseSign ∘ sign
    base i := a.base _
    baseJets := a.base_jets.reindex index
    inside i := carrier_in_baseDomain _
    representative_mem i := native_support_in_carrier _ ⟨representative_mem_tsupport _ _, representative_time_pos _ _⟩
    distance i _ hp := representative_enlarged_distance _ _ (le_of_lt $ hp.1 ·)
    radius i := a.radius _
    unit _ := transverseDirection_unit (hc _).shear_ne_zero
    orthogonal i := transverseDirection_inner_shear _
    frequency_bound _ := (hp _).frequency
    shear_bound _ := (hp _).shear
    shear_inv _ := (hlow _).1
    lambda_bound _ := ⟨(hlow _).2.1, (hp _).lambda⟩
    ratio_bound _ := ⟨(hlow _).2.2, (hp _).ratio⟩
    eigen12 _ := quarterTurn_transverseDirection _ ▸ (hc _).lambda0_div_c0
    eigen21 i := by simpa [f, g, quarterTurn_transverseDirection, shear, normalDirection, real_inner_smul_self_left, ← mul_assoc] using! (hc _).lambda0_mul_c0
    sign i := by grind [phaseSign] }
def family (c : Fin 2) : FamilyData (domain W a.N) F.h r0 a.u a.M :=
  selectedFamily a (·) fun _ ↦ c
/-- Build the phase family directly at the selected cells and signs. -/
def constructSelected {ι} (hr0 : 0 < r0) index (sign : ι → Fin 2) :=
  (selectedFamily a index sign).construction F.h_nonneg hr0 a.one_le_M a.u_pos a.u_le
    a.length_bound a.slot_bound fun i ↦ a.large _ (index i).property
def construction (hr0 : 0 < r0) c :=
  constructSelected a hr0 id fun _ ↦ c
theorem active_order : activeLeft W < activeRight W :=
  (log_lt_log_iff (activeLeft_pos W) (activeRight_pos W)).1 $ edges_ordered W
section
variable (hr0 : 0 < r0)
section
variable (c : Fin 2) (L : Index W a.N)
def angularMode : ℤ :=
  (family a c).angularMode L
open PhaseEstimates
theorem angularMode_ne_zero :
    angularMode a c L ≠ 0 := nonzeroRound_ne_zero _
theorem carrier_mul_phase_p :
    (carrier F.h $ cellBand L : ℝ) *
        (construction a hr0 c).phase.p L = (angularMode a c L : ℝ) :=
  mul_div_cancel₀ _ $ by grind [chart_carrier_ge_one]
end

end
end
end
end PrimaryGeometryAssembly
-- === NavierStokes.AllBandBaseJets ===
namespace AllBandBaseJets
open BaseRadialJets SlowBorelBase
variable {lo hi qlo qhi r M C : ℝ} {a : ℕ → ℕ} {d : Coefficients}
section
variable {ι} {U : ι → Set SlowPoint} {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hr : 0 < r) (hqlo : 0 < qlo) (hqhi : 0 < qhi) (hlo : 0 < lo) (H : GeometryBounds U h r M qlo qhi lo hi) (hd : SmoothCoefficients d) (ha : AdmissibleScales h (coefficientBundle C d) (innerBox lo hi) a) (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i) (hQ1 : ∀ i, Q i ≤ 1)
include ι hh hh1 hr hqlo hqhi hlo H hd ha hQ hQ1
theorem reducedRadial_jets :
    UniformlyBoundedJets U (reducedRadial a h d $ Q ·) := by
  have hf := bundleComponent_smooth hd 0 0
  have hs := admissible_component hd ha 0
  obtain ⟨he, hlead⟩ := normalized_readout_jets hh hh1 hqlo hqhi hlo H hQ
   
    (fun y hy ↦ ((slowSum_smoothAt hs.strictMono hf h hy.1).sub
      $ (hf 0).comp_contDiffAt y contDiffAt_snd).contDiffWithinAt)
    (fun y hy ↦ sub_eq_zero_of_eq $ slowSum_eq_leading_of_one_le hs.positive h _ hy.le)
    (normalized_correction_bound hh hf (innerBox_isCompact lo hi) hs) (hf 0).contDiffOn
  have hsum := (he.mono_weight (v := fun _ _ ↦ 1) fun i _ _ ↦
    rpow_le_one (hQ i).le (hQ1 i) $ by linarith).add hlead
  simp at hsum
  have hR : UniformlyBoundedJets U (fun _ p ↦ p.1) :=
    .of_bounded contDiff_fst H.bounded
  exact (hR.div_const 2).neg.mul_unit
    $ ((axialFactor_jets hh hh1 hqlo H).mul_unit hsum).directional _

end
end AllBandBaseJets

namespace ActualGaussianCoverage
open GaussianEnvelope
def gaussianRate lam u := u * referenceMinSlope lam u / 2

theorem gaussianRate_pos {lam u} (hlam : 0 < lam) (hu : 0 < u) :
    0 < gaussianRate lam u := by
  unfold gaussianRate referenceMinSlope
  positivity

theorem gaussianRate_mono {u a b} (hu : 0 < u) (hab : a ≤ b) :
    gaussianRate a u ≤ gaussianRate b u := by
  unfold gaussianRate referenceMinSlope
  gcongr

end ActualGaussianCoverage

-- === NavierStokes.PrimaryTargetBounds ===
namespace PrimaryTargetBounds
open Matrix FinalSlowBase FlatCutoff ModulatedProfileAssembly MovingFrameODE PartitionedCovariance ProfileSpectralCone ViscousPropagator GrowingMode PrimaryODE PrimaryPulseBounds NominalProfile PrimaryGeometryAssembly SimilarityHomogeneity PrimaryCovarianceBounds
open WeightedRadialPrimitive hiding weight
open PhaseEstimates hiding phaseConstant
variable {F : Profile} {u h r0 M} {w : R2} {W : Witness F}
theorem coefficient_continuous {ι} {D : Domain ι SlowPoint} (a : FamilyData D h r0 u M) (hh : 0 ≤ h) (hr : 0 < r0) (hM : 1 ≤ M) (hu : 0 < u) (huM : u ≤ M) (hL : 1 / (2 * r0) ≤ M) (hslot : 4 * r0 * Tg ≤ M) (hlarge : ∀ i, LargeBand h M u $ a.band i) i :
    ContinuousOn ((a.frame i).coefficient 1) $ D.carrier i ×ˢ Icc 0 (a.length i) :=
  (((a.construction hh hr hM hu huM hL hslot hlarge).frame_jets.coefficient 1).smooth i).continuousOn.mono $
    prod_mono_right $ a.interval_subset_slot hr i
private abbrev preparedPrefactor {N} (r0 : ℝ) (vr vt : Plane) (_ : Fin 2)
    (L : Index W N) :=
  nativePrefactor vr vt r0 * timeCoefficient F.h (cellBand L) * slotLength r0 F.h (cellBand L)
variable {H : Certificate W} {ld : LoopData W} {v : Witness ld} {upper B} {r0 : ℝ} {N0} (a : Prepared H v upper B r0 N0) (vr vt : Plane) in
def preparedCovariance :=
  let f := family a
  primaryCovariance (preparedPrefactor r0 vr vt)
    (fun j ↦ (f j).frame) (fun j ↦ (f j).lam) (fun _ _ ↦ a.u)
    (fun j ↦ (f j).length)
section
variable (W)
def leftRadius := sqrt $ 2 * activeLeft W
def rightRadius := sqrt $ 2 * activeRight W
theorem leftRadius_pos : 0 < leftRadius W :=
  sqrt_pos.mpr $ mul_pos two_pos $ activeLeft_pos W
theorem rightRadius_pos : 0 < rightRadius W :=
  sqrt_pos.mpr $ mul_pos two_pos $ activeRight_pos W
theorem radii_ordered : leftRadius W < rightRadius W :=
  sqrt_lt_sqrt (by linarith [activeLeft_pos W]) $ mul_lt_mul_of_pos_left active_order two_pos

theorem _root_.NavierStokes.ActualSignedGeometry.radialDelta_le_edge {W : Witness F} {r}
    (hr : r ∈ Ioo (leftRadius W) (rightRadius W)) eta :
    delta (logLength (leftRadius W) (rightRadius W)) (logPosition (leftRadius W) r) ≤
      edgeDistance W (r ^ 2 / 2, eta) := by
  have := logPosition_mem (leftRadius_pos W) hr
  have := lt_trans (leftRadius_pos W) hr.1
  refine min_le_min le_rfl $ min_le_min ?_ ?_
  all_goals
    simp (disch := positivity [activeLeft_pos W, activeRight_pos W]) only [leftEdge, rightEdge, logPosition, logLength, leftRadius, rightRadius, log_div, log_sqrt, log_mul, log_pow, mem_Ioo] at *
    linarith

def profileRadius (h : ℝ) p :=
  p.1 / sqrt (normalizedCoordinates h p).1
theorem profileRadius_ratio h (p : SlowPoint) :
    profileRadius h p = p.1 / qLength (2 * h) p.2 := by
  rw [profileRadius, normalizedCoordinates_eq]
  rfl
def movingWeight p :=
  zeta (edgeExponent W / 4) 1 (logLength (leftRadius W) $ rightRadius W) $
    logPosition (leftRadius W) (profileRadius F.h p)
variable {p : SlowPoint} (hT : 0 < p.2.1)
include hT
theorem profileRadius_pos (hR : 0 < p.1) :
    0 < profileRadius F.h p :=
  div_pos hR $ sqrt_pos_of_pos $ normalizedCoordinates_q_pos
    F.h_pos F.h_lt_half hT
theorem profileRadius_sq :
    (profileRadius F.h p)^2/2 = (normalizedCoordinates F.h p).2.1 := by
  grind [profileRadius, normalized_X_eq, sq_sqrt, normalizedCoordinates_q_pos F.h_pos F.h_lt_half hT]
variable (hR : 0 < p.1)
include hR
theorem profileRadius_eq_sqrt :
    profileRadius F.h p = sqrt (2 * (normalizedCoordinates F.h p).2.1) := by
  simp [← profileRadius_sq hT, profileRadius_pos hT hR, le_of_lt]
  field_simp
theorem movingWeight_eq :
    movingWeight W p = weight W (normalizedCoordinates F.h p).2 := by
  have edge_scale c x : edge c x = edge (4 * c) (2 * x) := by grind [edge]
  rw [movingWeight, zeta, edge_scale, edge_scale 1]
  simp [weight, activeZeta, ActiveAnnulusWeight.radialWeight,
    ActiveAnnulusWeight.weight, ← profileRadius_sq hT, logPosition, logLength, leftRadius, rightRadius, leftEdge, rightEdge, log_div, log_sqrt, log_mul, activeLeft_pos, activeRight_pos, profileRadius_pos hT hR, ne_of_gt, le_of_lt]
  ring_nf
end
variable {ld : LoopData W} (v : Witness ld) (p)
def actualTarget : E2 :=
  (normalizedCoordinates F.h p).1 ^ (-A F.h - 1/2) •
    stressVector v.profiles F.h
      (normalizedCoordinates F.h p).2
theorem stress_zero_of_not_active (hw : 0 < w.1) (heta : w.2 ∈ uIcc1) (hx : ¬w.1 ∈ Ioo (activeLeft W) (activeRight W)) :
    stressVector v.profiles F.h w = 0 := by
  by_cases hl : w.1 ≤ activeLeft W
  simpa [stressVector, logStress, logPoint, exp_log hw, stress] using logStress_zero_before v (log_le_log hw hl) heta
  simpa [stressVector, stress] using stress_zero_after v (by simp_all) heta
variable (H) {ld : LoopData W} {v : Witness ld} (hcone : FullTrueCone v)
include hcone
set_option maxHeartbeats 800000 in
theorem exists_constructed_bounds
    upper B r0 (hr0 : 0 < r0)
    (hbox : 2 * activeRight W ≤ boxRadius W upper)
    N0 vr vt (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) :
    ∃ a : Prepared H v upper B r0 N0, ∃ detGap inverseLower : ℝ,
      0 < detGap ∧ 0 < inverseLower ∧
      ∀ (L : Index W a.N) (p : SlowPoint),
        p ∈ positivePart (referenceSet W) →
        p ∈ (domain W a.N).carrier L →
        ZeroOrderBounds (sqrt $ S $ cellBand L)
          detGap inverseLower (movingWeight W p)
          (preparedCovariance a vr vt L p) (actualTarget v p) := by
  open Metric MeasureTheory EntranceAlignedBase ActivationContinuation PhaseCalculus SimilarityProfile GaussianEnvelope ActualGaussianCoverage PrimaryRepresentatives PulseCovariance GaussianTailFlat ActiveAnnulusWeight FrameData TerminalEdgeFactor TerminalCone PulseBounds PiLp ActivationCone TrueConeLoop ConeAlgebra SimilarityCoordinates SlowBorelBase ProfileHistories LeadingStress AxisStage TargetCone in
  let refSet := referenceSet W
  let refLog p := logChart $ chartInner F.h p
  let ea := -A F.h - 1 / 2
  let refFrequency p := chartQ F.h p ^ ea * v.profiles.f (chartInner F.h p)
  let refShear p := refFrequency p • !₂[-shearA v.profiles (chartInner F.h p),
    -shearB v.profiles (chartInner F.h p)]
  rcases F.h_pos with hh
  rcases F.h_lt_half with hh1
  rcases hh.le with hh0
  rcases activeLeft_pos W with hal
  let R := uIcc1 ×ˢ Icc (leftEdge W) (rightEdge W)
  have ref {p} (hp : p ∈ refSet) :
      p ∈ stableDomain F.h ∧ 0 < (chartInner F.h p).1 ∧ refLog p ∈ R :=
    let ⟨hX1, hX2⟩ := (reference_source hh0 hh1 hp).2.2
    have hs := referenceCompact_subset_stableDomain hh0 hh1 hal active_order.le hp
    let ⟨hq0, hq⟩ := stableQ_spec hs
    have hx := hal.trans_le hX1
    ⟨hs, hx, abs_le.mp $ (sq_le_one_iff_abs_le_one $ chartEta F.h p).mp $ by
      have hτ := SimilarityCoordinates.tau_coordinate_identity_of_spec hq0 hq
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
        (hτ ▸ (referenceCompact_subset_box hh0 hh1 hal active_order.le hp).2.1.1) hq0),
      log_le_log hal hX1, log_le_log hx hX2⟩
  have stable_inner {p} (_ : 0 < p.2.1) : chartInner F.h p = (normalizedCoordinates F.h p).2 :=
    congrArg Prod.snd (normalizedCoordinates_eq F.h p).symm
  rcases referenceCompact_isCompact hh0 hh1 hal active_order.le with hcompact
  have frequency_eq {q} hT hR :
      leadingFrequency H v q = (normalizedCoordinates F.h q).1 ^ ea * v.profiles.f (normalizedCoordinates F.h q).2 :=
    have := normalized_X_pos (p := q) hh hh1 hT hR
    by
      unfold PrimaryGeometryAssembly.leadingFrequency BaseChartJets.leadingFrequency frequencyFactor axialFactor leadingSwirl
      erw [← profileRadius_eq_sqrt hT hR, (modulated_zero_fields H v this.le
        (normalizedCoordinates_eta hh hh1 hT).le).1, profileRadius, sqrt_eq_rpow, rpow_sub $ normalizedCoordinates_q_pos hh hh1 hT]
      field_simp [W.axis.normalization_pos.ne']
  let radius n := sqrt $ slotLength r0 F.h n
  have slot_pos n : 0 < radius n := by simp [radius, slotLength, hr0, timeCoefficient_pos]
  have radius_sq n : radius n ^ 2 = slotLength r0 F.h n := sq_sqrt (sqrt_pos.1 $ slot_pos n).le
  obtain ⟨FL, -, hFL⟩ := inner_direction_positive v hcone
  obtain ⟨FR, -, hFR⟩ := outer_direction_positive v
  rcases edges_ordered W with hab
  let Ψ := fun p ↦ if p.2 ≤ leftEdge W then FL.coefficient (p.1, p.2 - leftEdge W) else if rightEdge W ≤ p.2 then FR.coefficient (p.1, rightEdge W - p.2) else logStress v.profiles F.h p
  let logShear p := !₂[-logShearA v.profiles p, -logShearB v.profiles p]
  have key : ∀ p ∈ R, ∀ o > 0, let g := o • logShear p; ReferenceCone o g ∧ TargetCone o g (pairCLM $ Ψ p) := by
    rintro ⟨eta, y⟩ ⟨heta, hy1, hy2⟩ o ho
    have critical {a c p1 p2} (h : InTrueCone p1 p2 a c) {k : ℝ} (hk' : 0 < k) : let g := o • !₂[-a, -c]; ReferenceCone o g ∧ TargetCone o g (pairCLM (k • (p1 - a, p2 - c))) := by
      choose ha hv h3 using h
      rw [true_cone_iff hv] at h3
      field_simp at *
      rw [map_smul]
      refine (fun hr ↦ ⟨hr, .pos_smul ⟨?_, ?_⟩ hk'⟩) (by constructor <;> norm_num [plane_norm_sq] <;> nlinarith [sq_pos_of_pos ho])
      all_goals have := hr.shear_ne_zero
      all_goals simp [targetRatio, transverseDirection, PrimaryRepresentatives.normalDirection,
        quarterTurn, PiLp.inner_apply, pairCLM]
      field_simp
      nlinarith
      rw [abs_div, div_lt_one $ abs_pos_of_neg $ by field_simp; nlinarith, ← sq_lt_sq, mul_pow, c0, div_pow, hr.lambda0_sq, coupling_eq]
      field_simp
      simp [plane_norm_sq]
      field_simp
      linarith
    have aligned {a c} ha hv := @critical a c (a + a) (c + c) ⟨ha, hv, (true_cone_iff hv).2 $ by field_simp; simp; positivity⟩
    rcases hy1.eq_or_lt with rfl | hl
    · choose k hk he using hFL eta heta
      choose t a M ht _ hapos _ hb using natural_reference_bounds W.scale_pos W.axis.natural W.referenceWidth_pos W.referenceWidth_small
      choose hb1 hb2 _ using hb 0 ⟨le_rfl, ht.le⟩ eta heta
      simpa [Ψ, he, logShear, left_shears v heta, referenceInput] using aligned (by linarith) ((shearSize_eq _ _ ▸ hb2).trans' $ by norm_num) hk
    rcases hy2.eq_or_lt with rfl | hr
    · choose k hk he using hFR eta heta
      rcases profileSpeed_zero_gt_two (normalization_pos F W.radius_pos) F.data (shift F W.radius) heta with hp
      simpa [Ψ, he, hab.not_ge, logShear, right_shears v heta] using @aligned _ 0 (by linarith) (by simpa) _ hk
    rcases exp_pos y with hx
    rcases v.positive_f (p := (exp y, eta)) hx heta with hf
    simpa [Ψ, not_le_of_gt, hl, hr, logStress, logPoint, stress_eq, hf.ne', modulated_shears_eq (ld.domain_nonnegative hx.le $ ld.parameters_contains heta) hx hf.ne', p2_eq_stock, p1_eq_stock, logShear, logShearA, logShearB] using critical (hcone (exp y, eta) (lt_exp_of_log_lt hl) ((lt_log_iff_exp_lt $ activeRight_pos W).mp hr) heta) hf
  have hne p hp : pairCLM (Ψ p) ≠ 0 := fun h ↦ by simpa [h] using (key p hp 1 one_pos).2.inward
  choose hcF hcS hcL using show ContinuousOn refFrequency refSet ∧
      ContinuousOn refShear refSet ∧ ContinuousOn refLog refSet by
    simp only [ContinuousOn, ← forall_and]
    intro p hp
    choose hs0 hq hm _ using ref hp
    rcases ld.domain_nonnegative hq.le $ ld.parameters_contains hm with hd
    cases (shears_smoothAt _ hd hq (v.positive_f hq hm).ne').imp ContDiffAt.continuousAt ContDiffAt.continuousAt
    rcases (stableInner_smoothAt hh0 hh1.le hs0).continuousAt with hc
    have : ContinuousAt refFrequency p := ((stableQ_smoothAt hh0 hh1.le hs0).rpow_const_of_ne (stableQ_spec hs0).1.ne').continuousAt.mul $ (v.profiles.f_smooth.contDiffAt_open ld.domain.isOpen hd).continuousAt.comp hc
    use by fun_prop, by
      unfold refShear
      fun_prop, (hc.snd.prodMk $ hc.fst.log hq.ne').continuousWithinAt
  have log_point {q} h : logPoint (logChart q) = q :=
    Prod.ext (exp_log h) rfl
  rcases (show ContinuousOn (normalDirection $ pairCLM $ Ψ ·) R by
    intro p hp
    have hN {f} : ContinuousAt f p → pairCLM (f p) ≠ 0 → ContinuousWithinAt (normalDirection $ pairCLM $ f ·) R p :=
      by
        intros
        unfold PrimaryRepresentatives.normalDirection
        fun_prop (disch := simpa)
    have nearEdge {c T} (E : EdgeFactor uIcc1 c T)
        d (he : Ψ =ᶠ[𝓝 p] fun q ↦ if d q ≤ 0 then E.coefficient (q.1, d q) else T (q.1, d q))
        (hd : ContinuousAt d p := by fun_prop) (h0 : d p = 0 := by simp) : ContinuousWithinAt (normalDirection $ pairCLM $ Ψ ·) R p :=
      (hN ((E.smooth.continuousOn.continuousAt_open E.domain_open $ E.boundary_mem $ mk_mem_prod hp.1 h0).comp₂ continuousAt_fst hd) $ by simpa [h0, he.eq_of_nhds] using hne p hp).congr_of_eventuallyEq_of_mem (by
        filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin, nhdsWithin_le_nhds $ hd.eventually_lt continuousAt_const $
          h0 ▸ E.width_pos] with q hq hR hw
        rw [hq]
        split_ifs with h
        rfl
        simp at h
        rw [E.identity _ hR.1 _ h hw, map_smul]
        apply NormedSpace.normalize_smul_of_pos $ div_pos (edge_pos c h) $ by positivity) hp
    rcases p with ⟨eta, y⟩
    rcases hp.2.1.eq_or_lt with rfl | hl
    · apply nearEdge FL (·.2 - leftEdge W) _
      filter_upwards [continuousAt_snd.eventually_lt continuousAt_const hab]
        with q hy
      simp [Ψ, hy.not_ge, leftChart]
    rcases hp.2.2.eq_or_lt with rfl | hr
    · apply nearEdge FR (rightEdge W - ·.2) _
      filter_upwards [continuousAt_const.eventually_lt continuousAt_snd hab]
        with q hy
      simp [Ψ, hy.not_ge, rightChart]
    apply hN (((logStress_smooth _ _).continuousOn.continuousAt_open (logStressDomain_open _ _) $ logStress_mem v hp.1).congr _) $ hne _ hp
    filter_upwards [continuousAt_snd.preimage_mem_nhds $ Ioo_mem_nhds hl hr] with q hz
    simp [Ψ, not_le_of_gt, hz.1, hz.2]
    ).comp hcL fun _ hp ↦ (ref hp).2.2 with hT
  choose hc ht using fun p hp ↦
    let ⟨h1, h2, h3⟩ := ref hp
    ((show refFrequency p • logShear (refLog p) = refShear p by
      unfold logShear logShearA logShearB
      rw [log_point h2]) ▸ key _ h3 _ $ mul_pos (rpow_pos_of_pos (stableQ_spec h1).1 _) $ v.positive_f h2 h3.1).imp_right (pos_smul · $ inv_pos_of_pos $ norm_pos_iff.2 $ hne _ h3)
  have hF : EqOn (leadingFrequency H v) refFrequency $ positivePart refSet := by
    rintro p ⟨hp, hT⟩
    simp [refFrequency, frequency_eq hT (ref hp).1.1, normalizedCoordinates_eq, chartInner]
  have hg : EqOn (shear H v) refShear $ positivePart refSet := by
    rintro p ⟨hp, hT⟩
    rcases (ref hp).1.1 with hR
    rcases normalized_X_pos hh hh1 hT hR with hX
    rcases abs_le.mp (normalizedCoordinates_eta hh hh1 hT).le with heta
    rcases normalizedCoordinates_smoothAt hh hh1 hT with hs
    rcases normalized_X_eq F.h p with hw
    have := (v.positive_f hX heta).ne'
    rcases normalizedCoordinates_q_pos hh hh1 hT with hrho
    set rho := (normalizedCoordinates F.h p).1
    have key {Φ g} {e : ℝ} hg
        (he : ∀ q ∈ positiveTime, 0 < q.1 → Φ q = (normalizedCoordinates F.h q).1 ^ e * g (normalizedCoordinates F.h q).2) :
        slowR Φ p = rho ^ e * (p.1 / rho * partialX g (normalizedCoordinates F.h p).2) :=
      have hd := ContDiffOn.contDiffAt_open hg ld.domain.isOpen $ ld.domain_nonnegative hX.le $ ld.parameters_contains heta
      ((EventuallyEq.fderiv_eq (𝕜 := ℝ) (by filter_upwards [positiveTime_open.mem_nhds hT, continuousAt_const.eventually_lt continuousAt_fst hR] using he) ▸ ((hs.fst.rpow_const_of_ne hrho.ne').mul $ hd.comp p hs.snd).diffAt.hasFDerivAt).comp_hasDerivAt _ $ (hasDerivAt_id _).prodMk $ hasDerivAt_const _ _).unique $ (((partialX_hasDerivAt hd.diffAt).comp p.1 $ ((hasDerivAt_pow 2 p.1).div_const 2).div_const rho).const_mul $ rho ^ e).congr_deriv $ by ring_nf
    ext i
    fin_cases i <;> simp [PrimaryGeometryAssembly.shear, refShear, ← hF ⟨hp, hT⟩, frequency_eq hT hR, stable_inner hT, shearVector, shearA, shearB, Profiles.E, -sqrt_mul]
    · rw [key v.profiles.f_smooth fun _ ↦ frequency_eq, hw]
      field_simp
      rfl
    rw [key (Φ := leadingAxial H v) v.profiles.U_smooth fun q h1 h2 ↦ congrArg (_ * ·) (modulated_zero_fields H v (normalized_X_pos hh hh1 h1 h2).le (normalizedCoordinates_eta hh hh1 h1).le).2.1, ← profileRadius_eq_sqrt hT hR, profileRadius, rpow_sub hrho, sqrt_eq_rpow, hw]
    field_simp
    rfl
  choose M0 hparam using compact_parameter_bounds hcompact hcF hcS hc
  have hn0 q hq := (hc q hq).shear_ne_zero
  rcases normalDirection_continuousOn hcS hn0 with hNd
  rcases transverseDirection_continuousOn hcS hn0 with hTd
  rcases ((hT.comp continuousOn_snd mapsTo_snd_prod).inner (𝕜 := ℝ) $ hNd.comp continuousOn_fst mapsTo_fst_prod).neg with hn
  choose _ hl0 using lambda0_continuousOn hcF hcS hc
  choose e he heb using hcompact.exists_forall_le' ((hl0.mul $ hT.inner hTd).div (hT.inner hNd) (ht · · |>.inward.ne)).abs.neg fun q hq ↦ neg_lt_neg (ht q hq).ratio_lt_one
  choose u0 hu0 hur using exists_slopeRatio_gt le_sup_right $ max_lt (neg_lt_of_neg_lt he) one_pos
  choose da ca hda hca hpa using compact_diagonal_positive hcompact (hn.inf $ (hn.const_mul $ slopeRatio u0).sub ((hl0.comp continuousOn_fst mapsTo_fst_prod).mul $ (hT.comp continuousOn_snd mapsTo_snd_prod).inner $ hTd.comp continuousOn_fst mapsTo_fst_prod).abs) fun q hq ↦ by
    rcases (ht q hq).inward with hi
    dsimp [PrimaryRepresentatives.normalDirection] at *
    apply lt_min
    linarith
    rw [sub_pos, ← div_lt_iff₀ $ neg_pos_of_neg hi, ← abs_of_neg hi, ← abs_div]
    linarith [heb q hq, le_max_left (-e) 0]
  choose u hu hgu using exists_slopeRatio_gt (le_sup_right.trans hur.le) $ (div_lt_one $ by positivity).2 $ lt_sqrt_of_sq_lt $ by linarith
  choose Nt hNt using (grid_mesh_tendsto_zero.eventually_lt_const hda).exists_forall_of_atTop
  choose eta heta h using exists_between (lt_min hca $ sub_pos_of_lt hgu)
  choose he1 he2 using le_min_iff.1 h.le
  choose Nr hNr using exists_positive_reference_charts hh hh1 hal active_order.le
  let Nb := max N0 Nr
  let Db := cellDomain F.h (activeLeft W) (activeRight W) Nb positiveCell fun _ _ ↦
    (isOpen_Ioo.prod $ isOpen_Ioo.prod isOpen_Ioo).inter positiveTime_open
  have hc0 i p (hp : p ∈ Db.carrier i) :=
    hNr _ (le_sup_right.trans i.2) p hp
  rcases half_pos hal with hal2
  have hest := AllBandBaseJets.actual_estimates hh hh1
    (by positivity)
    (by norm_num) four_pos (half_pos hal) (show GeometryBounds Db.carrier F.h (sqrt (activeLeft W) / 2)
        (cellBound $ activeRight W) (1 / 4) 4
        (activeLeft W / 2) (2 * activeRight W) by
      refine ⟨(hc0 · · · |>.2.2.2.1), (hc0 · · · |>.2.1), (hc0 · · · |>.2.2.1), ?_, ?_⟩
      all_goals
        simp [normalizedCoordinates_eq]
        grind) (coefficients_smooth H v)
    (scales_admissible_on H v upper B (half_pos hal).le hbox)
    (Q := (Q $ cellBand ·)) (fun _ ↦ Q_pos _) fun _ ↦ Q_le_one _
  choose A0 _ _ hjA using hest.1.bounds_one 1
  simp only [JetContext.carrier, inter_univ, Pi.zero_apply, neg_zero, rpow_zero, one_pow, mul_one] at hjA
  choose B0 _ hjB using UniformlyBoundedJets.bound hest.2 2
  choose C _ hjC using UniformlyBoundedJets.bound hest.jets 1
  choose M hM using Finset.exists_le {1, M0, A0, B0, C, u, |u|, 1 / (2 * r0), 4 * r0 * Tg, cellBound $ activeRight W, 1 / (sqrt (activeLeft W) / 2)}
  simp [-one_div] at hM
  choose hM hM0M hAM hBM hCM huM hu' hLM hslotM hcellM hradM using hM
  choose gap b Bg hgap hb hB href using show ∃ gap b B, 0 < gap ∧ 0 < b ∧ 0 < B ∧
        ∀ lam ∈ Icc (1 / M) M, ∀ L > 0, ∀ v ∈ Icc 0 L,
          gap ≤ referenceEigenvalue lam u L v ∧
            exp (-B * (v - L / 2) ^ 2 / L) ≤ referenceP lam u L v ∧
            referenceP lam u L v ≤ exp (-b * (v - L / 2) ^ 2 / L) by
    use 1 / M / √(1 + (2 * u) ^ 2), gaussianRate (1 / M) u, u * referenceMaxSlope M u / 2, by positivity, by
      unfold gaussianRate referenceMinSlope
      positivity, by
      unfold referenceMaxSlope
      positivity
    rintro lam ⟨hl, hl'⟩ L hL v hv
    rcases lt_of_lt_of_le (by positivity) hl with h0
    choose hb1 hb2 using reference_gaussian_bounds h0 hu hL hv
    cases slotMagnitude_mem_interval hu hL hv
    refine ⟨by
      unfold referenceEigenvalue
      gcongr
      all_goals linarith, hb1.trans' $ exp_monotone ?_, hb2.trans $ exp_monotone ?_⟩
    all_goals
      simp only [referenceMaxSlope, gaussianRate, referenceMinSlope]
      field_simp at hl ⊢
      nlinarith only [hl, hl', sq_nonneg (2 * v - L)]
  let coneC := coneConstant gap (modalConstant M u)
  let rC := (2 + 18 * M + 4 * eigenBound M) * phaseConstant M / normalLower M u + 4 * eigenBound M * coneC
  let Kslot := 2*r0*Tg
  choose hpc hE1 hE2 using phase_error_constants (u := u) hM
  have := normalLower_pos (u := u) hM
  have : 0 ≤ coneC := by
    unfold coneC coneConstant
    positivity

  let normal (p : ℝ × E2 × E2) := -inner ℝ p.2.2 (quarterTurn p.2.1)
  have hnormal : Continuous normal := by fun_prop
  let model c K : Mat2 :=
    fun i j ↦ c * sqrt (1 + (phaseSign j * u) ^ 2) * quarterTurn K i - phaseSign j * u * K i
  let models := {p | p.1 ∈ Icc (-M) (-(1 / M)) ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1 ∧
      eta ≤ normal p ∧
      |p.1 * inner ℝ p.2.2 p.2.1| ≤
        (slopeRatio u - eta) * normal p}
  let datum (p : ℝ × E2 × E2) := (model p.1 p.2.1, (p.2.2 ·))
  open Matrix.Norms.Elementwise in
  have hdat := (show IsCompact models by
      convert (isCompact_Icc.prod $ (isCompact_sphere 0 1).prod $ isCompact_sphere 0 1).inter_right $ (isClosed_le continuous_const hnormal).inter $ isClosed_le (continuous_fst.mul $ continuous_snd.snd.inner continuous_snd.fst).abs $ continuous_const.mul hnormal using 1
      ext
      simp [models]
      tauto).image $ show Continuous datum by fun_prop
  have hnumC i : Continuous (uncurry cramerNumerator · i) := by
    unfold cramerNumerator
    fun_prop
  have hU i := isOpen_lt continuous_zero $ (hnumC i).mul continuous_fst.matrix_det
  choose rho hrho hcell using hdat.exists_cthickening_subset_open ((hU 0).inter $ hU 1)
    $ image_subset_iff.2 fun p ⟨⟨_, hc⟩, hK, _, hm, hr⟩ ↦ show StrictCone _ _ by
      set w := √(1 + u ^ 2)
      have hR : 0 < w := by positivity
      rw [abs_le, slopeRatio] at hr
      field_simp at hr
      have := mul_pos (mul_pos hR heta) $ heta.trans_le hm
      rw [StrictCone, show (model p.1 p.2.1).det = -2 * p.1 * w * u by
        rw [det_fin_two]
        simp [model, phaseSign, quarterTurn, EuclideanSpace.norm_eq] at hK ⊢
        linear_combination -2 * p.1 * w * u * hK]
      simp [normal, quarterTurn, PiLp.inner_apply, cramerNumerator, phaseSign, model, datum] at hr this ⊢
      constructor
      all_goals nlinarith only [mul_pos (mul_pos (neg_pos.mpr $ hc.trans_lt $ by
        simp
        linarith) hR) hu, this, hr.1, hr.2]
  have hweightC i := (hnumC i).continuousOn.div continuous_fst.matrix_det.continuousOn
    fun _ hp ↦ StrictCone.det_ne_zero $ hcell hp
  choose delta hdelta hmin using hdat.cthickening.exists_forall_le'
    (continuous_fst.matrix_det.abs.continuousOn.inf $ (hweightC 0).inf $ hweightC 1)
    fun p hp ↦ have h : StrictCone _ _ := hcell hp
      lt_min (abs_pos.mpr h.det_ne_zero) $ lt_min (h.weights_pos 0) $ h.weights_pos 1
  let kappa := nativePrefactor vr vt r0
  have hkappa : 0 < kappa := mul_pos (by positivity) $ (cutoff_continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero ((cutoff_compact hr0).mono $ by simp) (fun _ ↦ sq_nonneg _) (x := 0) $ by simp [← mem_support, cutoff_support, hr0]
  let pl := primaryLower (modalConstant M u) (dampingConstant M) Kslot
  have hpl : 0 < pl := half_pos $ exp_pos _
  let pu := 3 * exp ((dampingConstant M + 2 * modalConstant M u) * Kslot) / 2
  let lo := kappa * lowerMassConstant pl Bg * sqrt (2 * r0 / Tg)
  let hi := kappa * (pu ^ 2 * sqrt (π / (2 * b))) * sqrt (2 * r0)
  have := Tg_pos
  have hlo : 0 < lo := by
    unfold lo lowerMassConstant
    positivity
  have hratio0 : 0 ≤ rC := by
    unfold rC eigenBound
    positivity
  let Qr := Kslot * rC + (M+1)*u * concentrationConstant pl pu b Bg

  choose m hm hmb using (weighted_bounds v hcone).1
  choose N hlb hl2 hS3 hN' using ((show ∀ᶠ n in atTop, LargeBand F.h M u n by
      filter_upwards [(tendsto_const_nhds.div_atTop chart_S_tendsto_atTop).eventually_le_const $ half_pos $ normalLower_pos hM, (slow_power_epsilon_tendsto_zero _ hh 2 _ one_half_pos).eventually_lt_const one_pos, (slow_power_epsilon_tendsto_zero _ hh 2 1 one_pos).eventually_lt_const one_pos, eventually_ge_atTop 4] with n hscale hnk hn1 hn4
      have := carrier_inv_bounds F.h n
      simp [sqrt_eq_rpow] at this hnk hn1
      exact ⟨hn4, by
        rw [div_eq_mul_inv]
        nlinarith only [this, hnk, sq_nonneg $ S n], by linarith, hscale⟩).and $ (chart_S_tendsto_atTop.eventually_ge_atTop $ 2*coneC).and $ ((chart_S_tendsto_atTop.const_mul_atTop $ mul_pos two_pos hr0).eventually_ge_atTop $ max 1 (Qr / rho) ^ 2).and $ eventually_ge_atTop $ max Nb Nt).exists_forall_of_atTop
  rcases hN' N le_rfl with hN'
  rcases le_sup_left.trans hN' with hNbN
  let earlier (L : Index W N) : Index W Nb := ⟨_, hNbN.trans L.2⟩
  choose hc1 hc2 hc3 hc4 using fun L p hp ↦ hc0 (earlier L) p $ carrier_in_baseDomain L hp
  have hrep (L : Index W N) : representative L ∈ positivePart refSet := ⟨representative_mem _ _, representative_time_pos _ _⟩
  let a : Prepared H v upper B r0 N0 := ⟨N, le_sup_left.trans hNbN, M, u, hM, hu, huM, hLM, hslotM,
    fun L ↦
      let e := earlier L
      ⟨by
        apply_rules only [convex_Ioo, Convex.prod, Convex.inter, convex_halfSpace_gt]
        constructor <;> simp, (hest.jets.smoothAt e · ⟨·, trivial⟩), (hest.2.smoothAt e · ⟨·, trivial⟩), (hjC e · · · · |>.trans hCM), (hjB e · · · · |>.trans hBM), fun x hx j hj ↦ by
        rw [show epsilon F.h _ ^ 2 = Q _ ^ (2 * F.h) by
          rw [epsilon, ← rpow_mul_natCast (Q_pos _).le]
          ring_nf]
        exact (hjA e x hx j hj).trans $ mul_le_mul hAM inf_le_right (le_min zero_le_one $ rpow_nonneg (Q_pos _).le _) $ by linarith⟩,
    (hest.jets.reindex earlier).restrict_growth
      (fun i _ hx ↦ ⟨carrier_in_baseDomain i hx.1, trivial⟩) (fun i _ _ ↦ (domain W N).one_le_scale i),
    hc1,
    fun L p hp ↦ ⟨((one_div_le (by positivity) $ by positivity).2 hradM).trans $ (hc2 L p hp).trans $ le_abs_self _, (norm_fst_le p).trans $ (hc3 L p hp).trans hcellM⟩,
    fun L ↦
      let h := hrep L
      hF h ▸ hg h ▸ (hparam _ h.1).mono hM0M,
    fun L ↦
      let h := hrep L
      hF h ▸ hg h ▸ hc _ h.1,
    hlb⟩
  use a, lo ^ 2 * delta, delta / hi * 2 ^ ea * m, by positivity, by positivity
  rintro i p ⟨hp1, hp2⟩ hp'
  choose h1 h21 h22 using ref hp1
  let fa := family a
  let f0 := fa 0
  let target p := normalDirection $ pairCLM $ Ψ $ refLog p
  let n := cellBand i
  rcases hlb _ i.property with hli
  have hn4 : 4 ≤ n := hli.1
  have hN : max 1 (Qr / rho) ≤ radius n := le_sqrt_of_sq_le $ (hS3 _ i.property).trans (slotLength_bounds hr0 hh0 hn4).1
  have hA j := coefficient_continuous (fa j) hh0 hr0 hM hu huM hLM hslotM (hlb _ ·.property) i
  have hk j := (fa j).kinematics hh0 hr0 hM
    hu' hLM hslotM i hli hp'
  let D := (fa 0).length i
  have hlen : 0 < D := f0.length_pos hr0 i
  choose hr1 hr2 hr3 using href _ (f0.lambda_bound i) _ hlen
  let P j :=
    canonicalPrimaryPulse _ (f0.lam i) u
      hlen (hA j) hp' $ hk j
  let S' := (domain W N).scale i
  rcases S_pos (by omega : 1 ≤ n) with hS
  have hslotL : D ≤ Kslot * S n := (slotLength_bounds hr0 hh0 hn4).2
  have hbound j :=
    let ⟨e1, e2⟩ := forall₂_and.1 $ (construction a hr0 j).coefficient_errors i p hp'
    primary_bounds hlen.le (referenceP (f0.lam i) u D ·.2) (hA j) hp' hgap hE1 hE2 hS (hl2 _ i.property) (by simpa using hslotL) hr1 e1 e2 (by simp [referenceP_pos]) fun _ _ ↦ referenceP_hasDerivAt ..
  have hrsq : radius n ^ 2 = D := radius_sq _
  have hPulse (j : Fin 2) := by
    refine PulseBounds.mk (A := pu) (le_sup_left.trans hN) hpl hb hB (P j).ψ_continuous
      (P j).x_continuous (fun t ↦ (abs_of_nonneg profile.nonneg).trans_le profile.le_one) ?_ ?_ ?_ ?_
    all_goals
      rw [hrsq]
      intro v hv
      have := div_mul_cancel₀ v hlen.ne'
    · apply profile_zero
      contrapose! hv
      constructor
      all_goals nlinarith only [abs_lt.1 hv, this, hlen]
    · apply (profile_eventually_one $ abs_lt.2 _).eq_of_nhds
      constructor
      all_goals nlinarith only [mem_Icc.1 hv, this, hlen]
    all_goals
      choose _ hb1 hb2 _ using hbound j v hv
      simp only [gaussian_eq_length, hrsq, P, canonicalPrimaryPulse, ParametricODE.extend, projIcc_of_mem _ hv, canonicalPrimaryPath, ambientSolve, ambient_apply]
    exact (mul_le_mul_of_nonneg_left (hr2 v hv) hpl.le).trans hb1
    exact hb2.trans $ mul_le_mul_of_nonneg_left (hr3 v hv) $ by positivity
  let H0 : Mat2 := fun k l ↦ normalizedColumn (P l).ψ (P l).x (P l).t k
  obtain ⟨hd, hw⟩ : _ ∧ ∀ j, delta ≤ weights H0 _ j := by
    simpa [weights] using hmin _ $ mem_cthickening_of_dist_le (H0, _) _ rho _
      (mem_image_of_mem datum $ show (f0.c0 i, f0.K i, target p) ∈ models by
        rcases hrep i with h
        choose h1 h2 using le_min_iff.1 $ hpa _ h.1 p hp1 $
          (representative_enlarged_distance _ _ (hp'.1 · |>.le)).trans_lt $
            hNt _ $ (le_sup_right.trans hN').trans i.property
        dsimp at *
        simp only [← hF h, ← hg h, ← quarterTurn_transverseDirection $ shear H v _] at *
        use neg_mem_Icc_iff.1 $ abs_of_neg (a.cone i).c0_neg ▸ f0.ratio_bound i, f0.unit i,
          norm_smul_inv_norm $ hne _ h22, he1.trans h1, (sub_nonneg.mp $ hca.le.trans h2).trans $
          mul_le_mul_of_nonneg_right (le_sub_comm.1 he2) $ hca.le.trans h1) $
        dist_prod_same_right.trans_le $ (dist_pi_le_iff hrho.le).mpr fun k ↦ (dist_pi_le_iff hrho.le).mpr fun j ↦
          ((hPulse j).averagedDirection_error ((hPulse j).ratio_continuousOn (continuousOn_pi.1 (P j).t_continuous.continuousOn) k) (by positivity) (by positivity) $ hrsq ▸ fun v hv ↦ by
            let f := fa j
            choose hb0 _ _ hb3 using hbound j v hv
            let K := f.K i
            let mV s := (f.c0 i * sqrt (1 + s ^ 2)) • quarterTurn K - s • K

            rcases f.interval_subset_slot hr0 i hv with hv'
            choose hnormal _ using (fa j).phase_estimates hh0 hr0 hM hu' hLM hslotM i hli hp' hv'
            rcases f.phase_error_small hh0 hM i hli with hsmall
            rcases f.B_pos hh0 hM i with hB
            have := f.slope_bound hr0 hu.le huM (q := p) hv'
            let e := (f.frame i).eigenvector (p, v)
            choose _ hc using f.ratio_bound i
            have hH : |e| ≤ eigenBound M := by
              erw [abs_mul, abs_of_nonneg $ sqrt_nonneg _, eigenBound]
              gcongr
              apply (radius_bounds _).2.trans
              linarith [f.magnitude_bound hr0 hu.le huM hv']
            let s := signedSlot (phaseSign j) u D v
            let t := phaseSign j * u

            let Nv := (fa j).phase.normal i (p,v)
            let delta := phaseConstant M / S'
            have hK : ‖K‖ = 1 := f.unit i
            choose _ hne' using normal_lower_bounds hB hK hsmall hnormal
            have := normalDirection_close hB hK hsmall hnormal
            have := radialSlope_close hB hK hsmall hnormal
            choose hBl _ using f.B_bounds hh0 hM i
            have := (abs_nonneg _).trans hH
            have tangent_error {r} (hr : |r - e| ≤ 4 * |e| * (coneC / S')) :
                ‖-radialSlope Nv • normalDirection Nv + r • quarterTurn (normalDirection Nv) - (e • quarterTurn K - s • K)‖ ≤ Kslot * rC / D := by
              apply ((congrArg norm $ show _ = -(radialSlope Nv - s) • normalDirection Nv + (r - e) • quarterTurn (normalDirection Nv) + -s • (normalDirection Nv - K) + e • quarterTurn (normalDirection Nv - K) by
                rw [map_sub]
                module).trans_le $ norm_add₄_le).trans
              simp only [norm_smul, quarterTurn_norm, normalDirection_unit (n := Nv) hne', mul_one, norm_neg]
              calc _ ≤ 2 * (1 + 3 * M) * delta / normalLower M u + 4 * eigenBound M * _ + 3 * M * (4 * delta / normalLower M u) + eigenBound M * (4 * delta / normalLower M u) := by
                    gcongr
                    all_goals exact le_trans ‹_› (by gcongr)
                _ = rC / S' := by ring
                _ ≤ _ := (div_le_div_iff₀ hS hlen).2 $ by nlinarith only [hslotL, hratio0]

            apply (norm_apply_le (WithLp.toLp 2 ((P j).t v · / (P j).x v) - mV t) k).trans $ (norm_sub_le_norm_sub_add_norm_sub _ (mV s) _).trans $ add_le_add _ _
            · convert tangent_error hb3 using 4
              any_goals rfl
              · ext l
                fin_cases l
                all_goals simp [Nv, P, canonicalPrimaryPulse, ParametricODE.extend, projIcc_of_mem _ hv, canonicalPrimaryPath, ambientSolve, primary, ambient_apply, tangent, radialPrimary, transversePrimary, FamilyData.frame, PhaseFamily.frameData, ofNormalLocal, localFrame_eq hne'] at hb0 ⊢
                all_goals field_simp
              erw [signedSlot_sq (f.sign i)]
              rfl
            rcases abs_norm_sub_norm_le !₂[1, s] !₂[1, t] with hr
            simp [EuclideanSpace.norm_eq, sqrt_sq_eq_abs] at hr
            erw [sub_sub_sub_comm]
            rw [← sub_smul, ← sub_smul, mul_assoc, mul_div_assoc, show u * |v - D / 2| / D = |s - t| by
              simp [show s - t = phaseSign j * u * (v - D / 2) / D by
                simp only [s, t, signedSlot]
                field_simp
                ring, abs_div, show |phaseSign j| = 1 from f.sign i, abs_of_pos hu, abs_of_pos hlen]]
            apply (norm_sub_le _ _).trans
            simp [norm_smul, quarterTurn_norm, hK, ← mul_sub, add_one_mul]
            gcongr).trans $ (div_le_comm₀ (slot_pos _) hrho).mpr $ le_sup_right.trans hN
  set R := sqrt $ S n
  let tc := timeCoefficient F.h n
  let d j := kappa * tc * mass (P j).ψ (P j).x
  have hR : 0 < R := by positivity
  have := timeCoefficient_pos F.h n
  have hs j : lo ≤ R * d j ∧ R * d j ≤ hi := by
    rcases hPulse j with hp
    choose hb hb' using timeCoefficient_bounds _ hh0 hn4
    field_simp at hb hb'
    have hk : (R * tc * radius n) ^ 2 = 2 * r0 * S n * tc := by
      simp [R, tc, mul_pow, sq_sqrt hS.le, radius_sq, slotLength]
      field_simp
    have hm : mass _ _ ≤ _ := integral_mono hp.weight_integrable
      ((integrable_gaussian (by positivity) hp.radius_pos).const_mul _)
      hp.weight_gaussian_upper
    rw [integral_const_mul, integral_gaussian_scaled _ _ _ hp.radius_pos] at hm
    constructor
    all_goals nlinarith only [(show √(2 * r0 / Tg) ≤ R * tc * radius n by
          rw [sqrt_le_left _, hk]
          field_simp
          nlinarith only [hb, hr0]
          positivity), (mul_pos hkappa hp.lowerMassConstant_pos).le,
        hp.mass_lower, hm, (mul_pos (mul_pos hkappa hR) this).le, (show R * tc * radius n ≤ √(2 * r0) from le_sqrt_of_sq_le $ hk ▸ by nlinarith only [hb', hr0]), (by positivity : 0 ≤ kappa * pu ^ 2 * √(π / (2 * b)))]
  have hRd j := hlo.trans_le (hs j).1
  have hdpos j := pos_of_mul_pos_right (hRd j) hR.le
  rw [show preparedCovariance a vr vt i p = H0 * diagonal d by
      unfold preparedCovariance
      rw [primaryCovariance_eq_canonicalPairMatrix _ _ _ _ hp'
          (fun _ ↦ by exact hlen) hA hk _ _ _ _ fun _ ↦ rfl]
      change pairMatrix _ _ _ _ P = _
      ext k l
      unfold pairMatrix Pulse.column
      rw [(hPulse l).actualColumn_factorization, mul_diagonal]
      ring]
  constructor
  · simp [normalizedMatrix_det, abs_of_pos, hdpos]
    nlinarith only [mul_le_mul (hs 0).1 (hs 1).1 hlo.le (hRd 0).le, hd, hdelta, sq_nonneg lo]
  simp only [movingWeight_eq W hp2 h1.1, FinalSlowBase.weight, activeZeta]
  rcases abs_le.mp (normalizedCoordinates_eta hh hh1 hp2).le with hEt
  rcases normalized_X_pos hh hh1 hp2 h1.1 with hx'
  by_cases hx : (normalizedCoordinates F.h p).2.1 ∈ Ioo (activeLeft W) (activeRight W)
  · intro j
    rcases normalizedCoordinates_q_pos hh hh1 hp2 with hq
    open NormedSpace in rw [← norm_smul_normalize (actualTarget v p), show normalize (actualTarget v p) = target p from (normalize_smul_of_pos (rpow_pos_of_pos hq _) _).trans _]
    calc _ = 2 ^ ea * m * radialWeight _ _ _ _ * delta * (R / hi) := by ring
      _ ≤ ‖actualTarget v p‖ * weights H0 (target p) j * (R / (R * d j)) := by
        gcongr
        · exact mul_nonneg (norm_nonneg _) $ hdelta.le.trans $ hw j
        · rw [actualTarget, norm_smul, mul_assoc]
          exact mul_le_mul_of_nonneg (le_trans (rpow_le_rpow_of_nonpos hq (normalizedCoordinates_eq .. ▸ (reference_source hh0 hh1 hp1).2.1.2) (by unfold ea A; linarith)) $ le_norm_self _) (le_trans (b := ‖leadingStress v _‖) (by simpa [edgeExponent, leadingStress, radialWeight, hx', logStress, logPoint, exp_log hx'] using hmb _ hEt _ ⟨log_lt_log hal hx.1, log_lt_log hx' hx.2⟩) $ max_le_iff.2 $ Fin.forall_fin_two.1 $ norm_apply_le $ stressVector ..) (by positivity) $ norm_nonneg _
        exacts [hw j, hRd j, (hs j).2]
      _ = _ := by
        fin_cases j
        all_goals simp [weights, cramerNumerator]
        all_goals field_simp [(hdpos _).ne']
    dsimp [target, Ψ]
    rw [ite_eq_right, ite_eq_right]
    exact stable_inner hp2 ▸ log_point h21 ▸ rfl
    exact (stable_inner hp2 ▸ log_lt_log hx' hx.2).not_ge
    exact (stable_inner hp2 ▸ log_lt_log hal hx.1).not_ge
  rcases not_and_or.1 hx with h | h
  all_goals simp [radialWeight_zero_left, radialWeight_zero_right, leftEdge, rightEdge, exp_log, hal, activeRight_pos, le_of_not_gt h, actualTarget, stress_zero_of_not_active v hx' hEt hx, weights, cramerNumerator]
end PrimaryTargetBounds
namespace CommonBaseContext
open CorrectionState MeanIncrementBounds TorusInverse
variable (h : ℝ) (index : ℕ → ℕ) (n)
def radialFrequency :=
  Lambda ^ index n * Q n ^ (radialExponent h / 2)
def fastCoefficient :=
  Tg ^ index n * Q n ^ (1 + h)
variable {a b : ℝ} (hab : a < b)
def reconstruction :
    ReconstructionData where
  exponent := radialExponent h
  inner := a
  outer := b
  inner_lt_outer := hab
  frequency := radialFrequency h index
  radialDirection := vector .radial
def operators :
    Operators MeanPoint :=
  graphOperators (reconstruction h index hab) (epsilon h)
    (fastCoefficient h index) ((0,1),0) ((1,0),0) $ vector .temporal
end CommonBaseContext

-- === NavierStokes.BaseContextAssembly ===
section
variable {F : Profile}
open FinalSlowBase SlowBorelBase
namespace BaseContextAssembly
open CorrectionState MeanIncrementBounds PrimaryTargetBounds SimilarityCoordinates EntranceAlignedBase

open ContinuousLinearMap (fst snd)
theorem bandGrowth_ge_one n : 1 ≤ bandGrowth n := le_max_left ..

theorem bandJetScales {h} (hh : 0 ≤ h) : JetScaleBounds (epsilon h) bandGrowth :=
  ⟨epsilon_pos h, epsilon_le_one hh, bandGrowth_ge_one⟩

variable (h : ℝ) (n) in
def physicalPoint (x : MeanPoint) :=
  bandPoint h (Q n) x.1
theorem movingStrip_radial_bounds {h} (hh : 0 ≤ h) {a b cL cR} {U : SlowRegion (2 * h)} {ha : 0 < a} {hcL : 0 < cL} {hcR : 0 < cR} {x} (hx : x ∈ (movingStripData U b ha hcL hcR (bandJetScales hh)).domain) :
    x.radialCoord ∈ Icc (sqrt U.qlo * a) (sqrt U.qhi * b) :=
  moving_radial_bounds ha hx.1 hx.2.1
section
variable (W : NominalProfile.Witness F) (U : SlowRegion (2 * F.h))
section
include U
def nativeStrip :=
  movingStripData U (rightRadius W) (cL := edgeExponent W / 4) (cR := 1)
    (leftRadius_pos W) (by linarith [edgeExponent_pos W]) zero_lt_one
    (bandJetScales F.h_nonneg)
theorem nativeStrip_zeta x :
    (nativeStrip W U).zeta x = movingWeight W x.1 := by
  rw [movingWeight, profileRadius_ratio]
  rfl
theorem nativeStrip_mem x :
    x ∈ (nativeStrip W U).domain ↔ x.slowPair ∈ U.carrier ∧
      profileRadius F.h x.1 ∈
        Ioo (leftRadius W) (rightRadius W) := by
  erw [movingStrip_domain, profileRadius_ratio]
  rfl
section
variable {W U} {x : MeanPoint} (hx : x ∈ (nativeStrip W U).domain)
include hx
theorem nativeStrip_radius : 0 < x.radialCoord :=
  (movingStrip_radial_bounds F.h_nonneg hx).1.trans_lt' $
    mul_pos (sqrt_pos_of_pos U.qlo_pos) $ leftRadius_pos W
theorem nativeStrip_time : 0 < x.slowPair.1 :=
  U.time_pos _ ((nativeStrip_mem ..).mp hx).1
theorem nativeStrip_active :
    (normalizedCoordinates F.h x.1).2 ∈ annulus W := by
  rcases (nativeStrip_mem ..).1 hx with ⟨_, h1, h2⟩
  grind [annulus, profileRadius_sq $ nativeStrip_time hx, lt_sq_of_sqrt_lt h1, (lt_sqrt $ (sqrt_nonneg _).trans h1.le).1 h2, normalizedCoordinates_eta F.h_pos F.h_lt_half $ nativeStrip_time hx]
end
end
def slowCarrier :=
  (fun p : SlowPoint ↦ (p, 0)) ⁻¹' (nativeStrip W U).domain
theorem slowCarrier_open :
    IsOpen $ slowCarrier W U :=
  (nativeStrip W U).isOpen_domain.preimage (continuous_id.prodMk continuous_const)
def geometryRadius :=
  sqrt U.qlo * leftRadius W
def geometryUpper :=
  max 1 U.qhi + 1
def geometryBound :=
  max 1 $ max (sqrt (max 1 U.qhi) * rightRadius W)
    $ max (max 1 U.qhi) ((max 1 U.qhi) ^ D F.h)
theorem geometryRadius_pos :
    0 < geometryRadius W U := mul_pos (sqrt_pos.mpr U.qlo_pos) $ leftRadius_pos W
theorem geometryUpper_pos :
    0 < geometryUpper U := by grind [geometryUpper]
open SimilarityHomogeneity in
theorem native_geometry_on {ι} {V : ι → Set SlowPoint}
    (hs : ∀ i, V i ⊆ slowCarrier W U) :
    GeometryBounds V F.h (geometryRadius W U)
      (geometryBound W U) (U.qlo / 2) (geometryUpper U)
      (activeLeft W) $ activeRight W := by
  have hqm {p} (hp : p ∈ slowCarrier W U) :
      chartQ F.h p ∈ Icc U.qlo U.qhi := U.q_mem _ ((nativeStrip_mem ..).mp hp).1
  refine ⟨fun i _ hp ↦ nativeStrip_time $ hs i hp,
    fun i _ hp ↦ (movingStrip_radial_bounds F.h_nonneg $ hs i hp).1, ?_, ?_,
    fun i _ hp ↦ (nativeStrip_active $ hs i hp).1⟩
  intro i p h
  have hp := hs i h
  have ht : 0 < p.2.1 := nativeStrip_time hp
  have hq := hqm hp
  have hqp := U.qlo_pos.trans_le hq.1
  have hqM := hq.2.trans $ le_max_right 1 U.qhi
  have heta := normalizedCoordinates_eta F.h_pos F.h_lt_half ht
  rw [normalizedCoordinates_eq, chartEta, coordinateEta, ← chartQ, SimilarityProfile.D_eq, abs_div, abs_of_pos $ rpow_pos_of_pos hqp _, div_lt_one $ rpow_pos_of_pos hqp _] at heta
  exact le_max_of_le_right $ max_le_max ((abs_of_pos $ nativeStrip_radius hp).trans_le $ (movingStrip_radial_bounds F.h_nonneg hp).2.trans $ mul_le_mul_of_nonneg_right (sqrt_le_sqrt $ le_max_right ..) (rightRadius_pos W).le) $ max_le_max ((abs_of_pos ht).trans_le $ ((coordinateQ_spec U.coord_pos U.coord_lt_one ht).2.symm.trans_le $ sub_le_self _ $ by positivity).trans hqM) $ heta.le.trans $ rpow_le_rpow hqp.le hqM $ sub_nonneg.2 F.h_lt_half.le
  intro i p hp
  rw [normalizedCoordinates_eq]
  grind [geometryUpper, U.qlo_pos]

theorem native_geometry ι :
    GeometryBounds (fun _ : ι ↦ slowCarrier W U)
      F.h (geometryRadius W U) (geometryBound W U) (U.qlo / 2) (geometryUpper U)
      (activeLeft W) (activeRight W) :=
  native_geometry_on W U fun _ ↦ Subset.rfl

private theorem liftNativeJets {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℕ → SlowPoint → V}
    (hf : UniformlyBoundedJets (fun _ ↦ slowCarrier W U) f) :
    UnweightedClass (nativeStrip W U) 0 fun n x ↦ f n x.1 := by
  unfold UnweightedClass MemClass StripData.Jets
  rw [neg_zero]
  exact (hf.precomp_linear PressureStream.parameterProjection).restrict_growth
      (fun _ ↦ subset_rfl) $ JetContext.growth_ge_one _
end
section
variable {W : NominalProfile.Witness F} (H : Certificate W) {ld : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ)
section
variable (n) (x : MeanPoint)
def radialBase :=
  Q n ^ A F.h *
    velocity H v upper B (physicalPoint F.h n x) 0
def frequencyBase :=
  frequencySlow H v upper B n x.1
def axialBase :=
  axialSlow H v upper B n x.1
end
def base : Triple MeanPoint where
  radial := radialBase H v upper B
  angular n x := x.radialCoord * frequencyBase H v upper B n x
  axial := axialBase H v upper B
section
variable (n) (x : MeanPoint)
def rawStress :=
  let p := bandProfile F.h (Q n) x.1
  Q n ^ (2 * A F.h) •
    (baseStressTheta (scales H v upper B) F.h W.norm
      (coefficients H v) p,
     baseStressAxial (scales H v upper B) F.h W.norm
      (coefficients H v) p)
def virtualStress :=
  if 0 < x.radialCoord then rawStress H v upper B n x else 0
variable {x} in
@[simp] theorem virtualStress_eq_raw (hR : 0 < x.radialCoord) :
    virtualStress H v upper B n x = rawStress H v upper B n x := ite_eq_left hR
end
def context {a b : ℝ} (hab : a < b) : Context MeanPoint where
  operators := CommonBaseContext.operators F.h (nativeIndex F.h) hab
  base := base H v upper B
  virtualTheta n x := (virtualStress H v upper B n x).1
  virtualAxial n x := (virtualStress H v upper B n x).2
section
variable (n)
section
variable {x : MeanPoint} (hT : 0 < x.slowPair.1)
include hT
theorem axialBase_physical :
    axialBase H v upper B n x = Q n ^ A F.h *
      velocity H v upper B (physicalPoint F.h n x) 2 :=
  axial_eq_normalized_velocity (scales_strictMono ..)
    F.h_pos F.h_lt_half (Q_pos n) (coefficients_smooth H v) hT
theorem angularBase_physical (hR : 0 < x.radialCoord) :
    (base H v upper B).angular n x = Q n ^ A F.h *
      velocity H v upper B (physicalPoint F.h n x) 1 :=
  (congrArg _ $ frequency_eq_normalized_velocity (scales_strictMono ..) F.h_pos F.h_lt_half (Q_pos n) (coefficients_smooth H v) hT hR).trans $ mul_div_cancel₀ _ hR.ne'
end
theorem physicalComponent_smoothAt i {x} (hT : 0 < x.slowPair.1) :
    SmAt (fun y ↦ Q n ^ A F.h *
      velocity H v upper B (physicalPoint F.h n y) i) x := contDiffAt_const.mul $ (contDiffAt_piLp_apply _).comp x
    $ ((velocity_smooth H v upper B).contDiffAt_open past_isOpen ⟨bandPoint_time (Q_pos n) hT, trivial⟩).comp x $ (bandCylinder_smooth _ _).contDiffAt.comp x $ by fun_prop
end
section
variable (U : SlowRegion (2 * F.h))
section
theorem nativeBase_unweighted :
    UnweightedClass (nativeStrip W U) 0 (frequencyBase H v upper B) ∧
      UnweightedClass (nativeStrip W U) 0 (axialBase H v upper B) :=
  have h := liftNativeJets W U (AllBandBaseJets.actual_estimates F.h_pos F.h_lt_half (geometryRadius_pos W U)
    (half_pos U.qlo_pos) (geometryUpper_pos U)
    (activeLeft_pos W) (native_geometry W U ℕ) (coefficients_smooth H v)
    (scales_admissible_on H v upper B (activeLeft_pos W).le $ le_max_right _ _) Q_pos Q_le_one).jets
  ⟨h.clm (fst ..), h.clm (snd ..)⟩
open BaseRadialJets AllBandBaseJets in
theorem radialBase_unweighted :
    UnweightedClass (nativeStrip W U) 1 (radialBase H v upper B) := by
  have ha := scales_admissible_on H v upper B (activeLeft_pos W).le $ le_max_right _ _
  have hd := coefficients_smooth H v
  have he := (liftNativeJets W U (reducedRadial_jets F.h_pos F.h_lt_half
    (geometryRadius_pos W U) (half_pos U.qlo_pos)
    (geometryUpper_pos U) (activeLeft_pos W) (native_geometry W U ℕ) hd ha Q Q_pos Q_le_one)).band_smul
    (bandBound_rpow (nativeStrip W U) 1)
  rw [zero_add] at he
  refine MemClass.congr he fun n x hx ↦ ?_
  simp only [id_eq, rpow_one, smul_eq_mul]
  exact (radial_eq (C := W.norm) ha.strictMono F.h_pos F.h_lt_half (Q_pos n) hd (nativeStrip_time hx)).symm
end
theorem virtualStress_normalized n {x} (hT : 0 < x.slowPair.1) (hR : 0 < x.radialCoord) :
    virtualStress H v upper B n x =
      (epsilon F.h n *
        (normalizedCoordinates F.h x.1).1 ^
          (-A F.h - 1 / 2)) •
      normalizedStress H v upper B
        (scaleMap (Q n)
          $ normalizedCoordinates F.h x.1) := by
  rcases Q_pos n with hQ
  rcases mul_pos hQ $ normalizedCoordinates_q_pos F.h_pos F.h_lt_half hT with hy
  symm
  simp only [virtualStress_eq_raw, hR, rawStress, baseStressTheta, baseStressAxial, physicalProfile, physicalChart_band F.h_pos F.h_lt_half hQ hT, ← Prod.smul_mk, smul_smul, scaleMap_apply, mul_rpow_pos_left hQ, ← mul_assoc, ← rpow_add hQ]
  congr 1
  unfold epsilon A
  ring_nf
  exact Prod.ext (slowSum_map (fst ℝ ℝ ℝ) (scales_strictMono ..) _ _ hy).symm (slowSum_map (snd ℝ ℝ ℝ) (scales_strictMono ..) _ _ hy).symm
section
variable (n) {x : MeanPoint}
def leadingVirtualStress (x : MeanPoint) : R2 :=
  if 0 < x.radialCoord then
    (epsilon F.h n *
      (normalizedCoordinates F.h x.1).1 ^
        (-A F.h - 1/2)) •
      stressPair (coefficients H v) 0
        (normalizedCoordinates F.h x.1).2
  else 0
theorem leadingVirtualStress_eq (hT : 0 < x.slowPair.1) (hR : 0 < x.radialCoord) :
    leadingVirtualStress H v n x =
      (epsilon F.h n *
        (normalizedCoordinates F.h x.1).1 ^
          (-A F.h - 1/2)) •
      leadingStress v (normalizedCoordinates F.h x.1).2 :=
  (ite_eq_left hR).trans $ congrArg _ $ modulated_leading_pair_eq H v (profileRadius_sq hT ▸ by positivity) (normalizedCoordinates_eta F.h_pos F.h_lt_half hT).le
def radialSlow p :=
  BaseRadialJets.radial (scales H v upper B) F.h W.norm
    (coefficients H v) (Q n) p
theorem radialSlow_smoothAt {p} (hp : 0 < p.2.1) :
    SmAt (radialSlow H v upper B n) p := (physicalComponent_smoothAt H v upper B n 0 hp).comp (f := (·, 0)) p $ by fun_prop
end
end
end
end BaseContextAssembly
-- === NavierStokes.BaseStressClasses ===
namespace BaseStressClasses
open BaseContextAssembly PrimaryTargetBounds EntranceAlignedBase AllBandBaseJets StripData
abbrev Chart := SlowBorelBase.Chart
variable {x : MeanPoint}
section
variable (W : NominalProfile.Witness F)
def coordinates (F : Profile) (x : MeanPoint) : Chart :=
  normalizedCoordinates F.h x.1
section
variable (U : SlowRegion (2*F.h)) (hx : x ∈ (nativeStrip W U).domain)
theorem coordinates_unweighted :
    UnweightedClass (nativeStrip W U) 0 fun _ ↦ coordinates F :=
  liftNativeJets W U (normalizedCoordinates_jets F.h_pos F.h_lt_half (half_pos U.qlo_pos) $ native_geometry W U ℕ)
/-- The normalized coordinates as unweighted jets with zero loss, in the form the jet calculus consumes. -/
private theorem coordinates_jets :
    WeightedJets ((nativeStrip W U).jetContext id fun _ ↦ univ) 1 0 fun _ ↦ coordinates F := by
  convert coordinates_unweighted W U
  simp
  simp
include hx in
theorem edgeInverse_bounds (n : ℕ) :
    0 ≤ (edgeDistance W (coordinates F x).2)⁻¹ ∧
      (edgeDistance W (coordinates F x).2)⁻¹ ≤ (nativeStrip W U).growth n x := by
  rcases ActualSignedGeometry.radialDelta_le_edge ((nativeStrip_mem ..).1 hx).2 (coordinates F x).2.2 with he
  rw [profileRadius_sq $ nativeStrip_time hx, profileRadius_ratio] at he
  rcases (nativeStrip W U).delta_pos x hx with hp
  have := lt_of_lt_of_le hp he
  exact ⟨by positivity, le_trans (inv_anti₀ hp he) $
    le_trans (le_max_right 1 _) $ le_mul_of_one_le_left (by positivity) $ one_le_slow _ n⟩
end
end
section
variable {W : NominalProfile.Witness F} (H : Certificate W) {ld : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness ld)
/-- Scaling a mean-class family by `epsilon n * r ^ (-A - 1/2)` raises its exponent by one. -/
private theorem scaleStress U {f : ℕ → MeanPoint → SlowBorelBase.Inner} {γ δ}
    (hj : MeanClass (nativeStrip W U) γ f) (hγ : γ + 1 = δ) :
    MeanClass (nativeStrip W U) δ (fun n x ↦
      (epsilon F.h n * (coordinates F x).1 ^ (-A F.h - 1/2)) • f n x) := by
  subst hγ
  simpa [smul_smul] using! Jets.band_smul (WeightedJets.smul_unit (by simpa using! ((coordinates_jets W U).clm $ .fst ..).rpow (show -A F.h - 1/2 ≤ 1 by grind [A, F.h_nonneg]) (half_pos U.qlo_pos) (by simp) fun n x hx ↦ by simpa using! ((native_geometry ..).q_range n _ hx.1).1.le) hj) $ band_epsilon _

theorem leadingVirtualStress_meanClass (hcone : FullTrueCone v) U :
    MeanClass (nativeStrip W U) 1 (leadingVirtualStress H v) :=
  (scaleStress U (by
    simpa [MeanClass, MemClass, Jets, Pi.zero_def, coordinates, leadingStress] using
      (((coordinates_jets W U).clm $ .snd ℝ ℝ _).comp_pullback (weighted_bounds v hcone).2 default
        (fun _ _ hx ↦ ⟨(annulus_eq W).le $ nativeStrip_active hx.1, trivial⟩)
        fun n _ hx ↦ (edgeInverse_bounds W U hx.1 n).2).mono_weight
      fun _ _ hx ↦ (movingWeight_eq W (nativeStrip_time hx.1) $ nativeStrip_radius hx.1).ge.trans_eq
        (nativeStrip_zeta W U _).symm) (zero_add 1)).congr fun n x hx ↦
    (leadingVirtualStress_eq H v n (nativeStrip_time hx) $ nativeStrip_radius hx).symm

theorem virtualStress_sub_leading_meanClass upper B U :
    MeanClass (nativeStrip W U) 2 (fun n x ↦ virtualStress H v upper B n x - leadingVirtualStress H v n x) := by
  rcases stressPair_smooth $ coefficients_smooth H v with hd
  let correction y := normalizedStress H v upper B y -
    stressPair (coefficients H v) 0 y.2
  have hs : SmOn correction sumRegion := fun y hy ↦
    ((slowSum_smoothAt (scales_strictMono ..) hd _ hy.1).sub $
      (hd 0).comp_contDiffAt y contDiffAt_snd).contDiffWithinAt
  let s := nativeStrip W U
  have hp n x (hx : x ∈ s.domain) := mul_pos (Q_pos n) $ normalizedCoordinates_q_pos F.h_pos F.h_lt_half $ nativeStrip_time hx
  apply (scaleStress U _ one_add_one_eq_two).congr fun n x hx ↦ by
    rcases nativeStrip_radius hx with hR
    rw [virtualStress_normalized H v upper B n (nativeStrip_time hx) hR, leadingVirtualStress, ite_eq_left hR, ← smul_sub]
    rfl
  apply (coordinates_jets W U).comp (u := fun n ↦ correction ∘ scaleMap _)
    (fun n x hx ↦ (hs.contDiffAt_open sumRegion_open $ by
      exact ⟨hp n x hx.1, (activeLeft_pos W).trans (nativeStrip_active hx.1).1.1, trivial⟩).comp_continuousLinearMap _)
    ?hw
  apply JetContext.prefix _ _ _ (fun _ ↦ monotone_const) ?hw
  intro j
  choose D hD p hD' using scales_weighted H v _ upper B j
  rw [← log_exp $ ConstructedSlowBase.activeRight W, exp_right_eq_cone] at hD'
  have := geometryUpper_pos U
  refine ⟨_, ?_, p, fun n x ⟨hx, _⟩ ↦ by
    choose hg hG using edgeInverse_bounds W U hx n
    have := s.zeta_nonneg x hx
    refine (scaled_jet_bound hs (fun z hz ↦ sub_eq_zero_of_eq $
      slowSum_eq_leading_of_one_le (scales_admissible ..).positive _ _ hz.le)
      (Q_pos n) (half_pos U.qlo_pos) (Ioo_subset_Icc_self $ (native_geometry W U ℕ).q_range 0 _ hx) ((activeLeft_pos W).trans (nativeStrip_active hx).1.1)
      F.h_nonneg hD.le (by positivity) j
      fun hq' ↦ by rw [nativeStrip_zeta, movingWeight_eq W
                      (nativeStrip_time hx) $ nativeStrip_radius hx, ← mul_assoc]
                   exact hD' _ (hp n x hx) hq' _ $ annulus_eq W ▸ nativeStrip_active hx).trans $ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hG p) this) $
      by positivity [Q_pos n]).trans_eq ?_
    rw [neg_neg, rpow_one, mul_comm $ s.zeta x, ← mul_assoc]
    rfl⟩
  positivity
  exact fun _ ↦ (s.zeta_nonneg · ·.1)
end
end BaseStressClasses
end
-- === NavierStokes.CommonBaseContext ===
namespace CommonBaseContext
open ContinuousLinearMap BaseContextAssembly CorrectionState FinalSlowBase MeanIncrementBounds PrimaryTargetBounds TorusInverse
structure IndexBounds (h : ℝ) (index : ℕ → ℕ) (K : ℕ) : Prop where
  gap_le : ∀ n, nativeIndex h n - index n ≤ K
theorem coverPower_radial k :
    coverPower k (vector .radial) =
      Lambda ^ k • vector .radial :=
  coverPower_apply k _ ▸ PhysicalGraphBounds.cover_pow_radialDirection k
theorem coverPower_temporal k :
    coverPower k (vector .temporal) =
      Tg ^ k • vector .temporal :=
  (coverPower_apply k _).trans (PhysicalGraphBounds.cover_pow_timeDirection k)
section
variable {F} {W : NominalProfile.Witness F} (H : Certificate W) {ld : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ)
def context (index : ℕ → ℕ) : Context MeanPoint :=
  { BaseContextAssembly.context H v upper B (radii_ordered W) with
    operators := operators F.h index $ radii_ordered W }
section
variable (U : SlowRegion (2 * F.h))
open FlatCutoff GaugeAliasDecay TerminalEdgeFactor WeightedRadialPrimitive PhysicalGraphBounds in
theorem context_operator_bounds
    {index} (hi : ∀ n, index n ≤ nativeIndex F.h n) :
    OperatorBounds (nativeStrip W U)
      (context H v upper B index).operators kappa :=
  have hmin := geometryRadius_pos W U
  have hh := F.h_nonneg
  have radial {g} (hg : SmOn g $ Ioi 0) :=
    (radial_unweighted (s := nativeStrip W U) (fun _ ↦ movingStrip_radial_bounds hh) $ hg.comp_contDiff (positiveExtension_contDiff _) $ positiveExtension_pos hmin).congr fun n x hx ↦ congrArg g $ positiveExtension_eq hmin (movingStrip_radial_bounds hh hx).1
  ⟨rfl,
    radial $ contDiffOn_const.mul $ contDiffOn_id.rpow_const_of_ne fun _ h ↦ h.ne',
    radial $ contDiffOn_id.inv fun x hx ↦ hx.ne',
    bandBound_of_tail _ zero_le_one (p := 0) fun n hn ↦ by
      norm_num
      exact bandRadial_norm_le hh hn $ hi n,
    band_clock_bound _ hh (k := 0) hi,
    by norm_num [kappa],
    fun x hx ↦ mul_le_one₀ (edge_le_one (by positivity [edgeExponent_pos W]) _) (edge_nonneg _ _) $ edge_le_one zero_le_one _⟩
theorem context_base_bounds index :
    BaseBounds (nativeStrip W U) (context H v upper B index).base :=
  let ⟨hf, hz⟩ := nativeBase_unweighted ..
  ⟨radialBase_unweighted .., by
    have := (WeightedRadialPrimitive.radial_unweighted (fun _ ↦ movingStrip_radial_bounds F.h_nonneg) contDiff_id).mul hf
    aesop, hz⟩
end
end
end CommonBaseContext
-- === NavierStokes.TemporalStateCoherence ===
namespace TemporalStateCoherence
section
open GaugeStateCoherence CommonBaseContext PressureStream TorusInverse
open CorrectionState (Context State)
variable {u b d : ℝ}
variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
export MeanChartCompatibility (mul_rpow_pos_left)
theorem streamPotential_congr_profile {a d' a' b'} (hd : d = d') (ha : a = a') (hb : b = b') M (ell : S → ℝ) v f :
    streamPotential d a b M ell v f =
      streamPotential d' a' b' M ell v f := by
  simp_all
variable {V : Set S} {U : Set T}
section
variable {l : ℝ} (hl : 0 < l) (P : EquivR S T) (k : ℕ) {f : Lift S → ℝ} {fr : Lift T → ℝ}
theorem streamPotential_on {a M N} (ha : 0 < a) (hab : a < b) (hd : 0 < d) v w (hshift : M • coverMap k v = (N * l ^ d) • w) ell ell' (hpos : ∀ s ∈ V, 0 < ell s) (hlen : ∀ s ∈ V, ell' (P s) = l * ell s) (he : ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) u f fr) :
    ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) (u / l)
      (streamPotential d a b M ell v f)
      $ streamPotential d a b N ell' w fr := by
  intro z hz
  unfold streamPotential divideRadius
  rw [(compactReadouts_pull hl ha hab hd P k M N v w hshift
    ell ell' ?_ ?_ (u := u / l) (weightedSource fr) ?_).1]
  all_goals simp_all [ScaledOn, slowDomain, weightedSource, coverPull]
  all_goals field_simp
  simp

theorem streamGamma_on {M N} v w
    (hshift : M • coverMap k v = (N * l ^ d) • w)
    (hV : IsOpen V)
    (he : ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) u f fr) :
    ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) (u*l)
      (streamGamma (physicalSpeed d M) ((0 : S), v) f)
      (streamGamma (physicalSpeed d N) ((0 : T), w) fr) := by
  refine .add ?_ fun z hz ↦ by simp_all [divideRadius, ScaledOn]; field_simp
  apply he.along $ slowDomain_open hV
  intros
  simp_all [radialVector, physicalSpeed, mul_smul]
  match_scalars
  linear_combination -N * radialJacobian_scale hl d _
theorem streamBeta_on v w (hvec : (P.toContinuousLinearMap.prodMap $ coverMap k) v = b • w) (hV : IsOpen V) (he : ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) u f fr) :
    ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) (u*b)
      (streamBeta v f) $ streamBeta w fr :=
  .neg $ he.along (slowDomain_open hV) $ by aesop
end
section
open Complex SmoothFamilyTorusInverse SmoothFourierData TorusAverages CommonCoverSolve UniformFourierAlias FourierAlias SlotGeometry Pi in
theorem temporalAtIndex_on {l c} (hl : 0 < l) {P : EquivR S T} {k h n i nr ir} (hclock : clock h n i * Tg ^ k = c*l * clock h nr ir) (hmap : MapsTo P V U) {f} {fr} (he : ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) (c*c*l) f fr) (hf : SmOn fr $ slowDomain U) (hp : PeriodicOn U fr) :
    ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) c
      (temporalAtIndex h n i f)
      $ temporalAtIndex h nr ir fr := by
  intro z hz
  let q := (l * z.radialCoord, P z.slowPair)
  choose hJ hpJ hmJ hDJ using temporal_inverse_slice hf hp (p := q) $ hmap hz
  let G Y := (c*c*l / Tg ^ k) • directionalInverse .temporal (coefficient $ slice (complexify $ centered fr) q) (coverPower k Y)
  have hG : Sm G := by
    unfold G Sm at *
    fun_prop
  have hpG : UnitPeriodic G := by
    intro _ _
    simp only [G, map_add, coverPower_apply, cover_pow_lattice, hpJ _ _]
  have hY Y := he (z.parameter, Y) hz
  unfold temporalAtIndex temporalInverse inverse directionalInverse
  rw [show inverseCoeff _ _ = coefficient G from _, series_coefficient hG hpG, smul_re, smul_eq_mul, smul_eq_mul]
  field_simp [(clock_pos ..).ne', Tg_pos.ne']
  rw [mul_right_comm _ c, hclock]
  ring!
  funext m
  rw [inverseCoeff, multiplier, SmoothFamilyTorusInverse.coefficient, ← show dirDiff (vector .temporal) G = slice _ _ from _, coefficient_directional hG hpG]
  rcases eq_or_ne m 0 with rfl | hm
  simp [coefficient_zero_eq_integral, G, coverPower_iterate, torusMean_smul, squareAverage_covering_iterate hJ.continuous hpJ, hmJ, -real_smul]
  field_simp [omega_ne_zero, symbol_ne_zero _ hm]
  simp [phase_formula, symbol_formula]
  funext Y
  simp [q, dirDiff, G, ← smul_def, ← comp_def, fderiv_const_smul_field, ContinuousLinearEquiv.comp_right_fderiv, coverPower_temporal, congrFun hDJ, slice, complexify, centered, hY, torusAverage_coverPull_fiber l P k _ z.parameter hf hp (hmap hz) hY]
  field_simp [Tg_pos.ne']
section
variable {l c} (hl : 0 < l) {P : EquivR S T} {k}
  (hV : IsOpen V) (hmap : MapsTo P V U)
  {g : GaugeData S} {gr : GaugeData T} {C : Context $ Lift S} {Cr : Context $ Lift T}
  {s : State $ Lift S} {r : State $ Lift T} {n nr}
  (ha : 0 < g.inner) (hd : 0 < g.exponent)
  (hg : GaugeOn V l P.toContinuousLinearMap k g gr n nr)
  (H : StateOn (slowDomain V) (chartEquiv hl.ne' P k) c l s r n nr)
  (G : ContextOn (slowDomain V) (chartEquiv hl.ne' P k) c l C Cr n nr)
include hV hmap ha hd hg H G

section
variable (hf : SmOn (r.gr Cr nr) $ slowDomain U) (hp : PeriodicOn U $ r.gr Cr nr)
include hf hp
private theorem pressureReadouts_on :
    ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) (c*c)
      ((reconstructState g C s).pressure n) ((reconstructState gr Cr r).pressure nr) ∧
    AngularVectorOn (slowDomain V) (chartEquiv hl.ne' P k) (c*c*l)
      (pressureAliasState g C s n) (pressureAliasState gr Cr r nr) := forall₂_and.1 fun z hz ↦ by
  rcases g with ⟨⟨d', a', b', hab⟩, ell⟩
  rcases hg with ⟨rfl, rfl, rfl, hpos, hlen, hfreq⟩
  let F := r.gr Cr nr
  have hleft R Y := H.gr G (slowDomain_open hV) hl.ne' ((R, z.slowPair), Y) hz
  rcases compactReadouts_pull hl ha hab hd _ k _ _ _ _
    hfreq _ _ (hpos _ hz) (hlen _ hz) (u := c*c*l) (F := pressureSource hab (ell n) (s.gr C n)) (pressureSource hab (gr.length nr) F) fun R Y ↦ by
      simp [VariableGaugeMean.pressureSource, density, radialRatio, hleft, pressureMass, (transport_dilate (g := fun R ↦ torusAverage F (R, P z.slowPair)) hl fun R ↦ torusAverage_coverPull_fiber l P.toContinuousLinearMap k _ (R, z.slowPair) hf hp (hmap hz) $ hleft R).2, coverPull, show gr.length nr (P _) = _ from hlen _ hz]
      field_simp
      ring with ⟨hP, hA⟩
  simp [hl.ne'] at hP
  use hP
  simp [pressureAliasState, hA, Pi.single_apply]
  intros
  rfl
theorem _root_.NavierStokes.GaugeStateCoherence.reconstructState_on :
    StateOn (slowDomain V) (chartEquiv hl.ne' P k) c l
      (reconstructState g C s) (reconstructState gr Cr r) n nr :=
  { H with
    pressure := by
      apply (pressureReadouts_on ..).1
      all_goals assumption }
theorem _root_.NavierStokes.GaugeStateCoherence.pressureAliasState_on :
    AngularVectorOn (slowDomain V) (chartEquiv hl.ne' P k) (c*c*l)
      (pressureAliasState g C s n) (pressureAliasState gr Cr r nr) := by
  apply (pressureReadouts_on ..).2
  all_goals assumption
end

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ T]
  {h : ℝ} {index indexr : ℕ → ℕ}
  (hclock : clock h n (index n) * Tg ^ k = c*l * clock h nr (indexr nr))
  (hfz : SmOn (r.axialResidual Cr nr) $ slowDomain U) (hpz : PeriodicOn U $ r.axialResidual Cr nr)
include hclock hfz hpz
theorem temporalPotential_on :
    ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) (c/l)
      (temporalPotential g h index C s n)
      $ temporalPotential gr h indexr Cr r nr := by
  unfold temporalPotential
  rw [hg.exponent, hg.inner, hg.outer]
  exact streamPotential_on hl P k ha g.inner_lt_outer hd
    _ _ hg.frequency _ _
    hg.positive hg.length $ temporalAtIndex_on hl hclock hmap (H.axialResidual G (slowDomain_open hV) hl.ne') hfz hpz
end
end
section
variable (h : ℝ)
open PhysicalParticularWave
theorem clock_band_transport n m {i ir k} (hi : i+k = ir) :
    clock h n i * Tg ^ k =
      (bandVelocityScale h n m * bandScale n m) * clock h m ir := by
  grind [clock, velocityWeight, ratioPower_mul, A, ratioPower_rescale, Q_pos]

theorem band_axial_transport n m k :
    let axial : Plane × Plane := ((0, 1), 0)
    ((bandSlowEquiv h n m).toContinuousLinearMap.prodMap $ coverMap k)
      (epsilon h n • axial) =
        bandScale n m • (epsilon h m • axial) := by
  simpa [epsilon, ratioPower, D, div_rpow, Q_pos, le_of_lt] using ratioPower_balance (Q_pos n) (Q_pos m) (D h) h
end
end
end TemporalStateCoherence
end

noncomputable section
open Filter Function Set CommonCoverClass CommonCoverTransport LabelSumBounds NominalConeAssembly ParticularWaveBounds PeriodizedWaveBounds PhysicalParticularWave Real CoverClockTransport TorusAverages
namespace WeightedJets
open ContinuousLinearMap Complex TangentProjection in
theorem projectedPressure {ι D} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {C} {w v} {loss δ z}
    {N Ndot u f} {A : ι → D → LinR Space Space} {K : ι → ℝ}
    (hN : WeightedJets C (fun _ _ ↦ 1) z N)
    (hNd : WeightedJets C (fun _ _ ↦ 1) z Ndot)
    (hA : WeightedJets C (fun _ _ ↦ 1) z A)
    (hu : WeightedJets C w loss u) (hf : WeightedJets C w loss f)
    (hK : WeightedJets C v δ (fun i _ ↦ 1 / K i))
    {b} (hb : 0 < b) (hl : ∀ i x, x ∈ C.carrier i → b ≤ ‖N i x‖)
    (hz : z = 0 := by funext; simp) :
    WeightedJets C (fun i x ↦ v i x * w i x) (fun m ↦ δ m + loss m)
      (fun i ↦ ParticularWaveBounds.projectedPressure (K i) (N i) (Ndot i) (u i)
        (fun x ↦ A i x (u i x)) (f i)) := by
  subst z
  apply ((hK.bilinear ((hN.inv_norm_sq hb hl).mul_unit $ (hN.bilinear_unit (hf.add $ hA.bilinear_unit hu $ .id ℝ _) $ innerSL ℝ).sub $
    hNd.bilinear_unit hu $ innerSL ℝ) $ lsmul ℝ ℝ).clm $ I • ofRealCLM).congr_values
  simp [ParticularWaveBounds.projectedPressure, pressureCoefficient]
  intros
  ring!

end WeightedJets

-- === NavierStokes.SignedCopyBounds ===
namespace SignedCopyBounds
open PrimaryPulseBounds SignedWaveUpdate LocalizedWaveBounds StripData WeightedJets Pi
variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {s : StripData D}
structure NativeCovariance (s : StripData D) (K : ℕ → I → Set D)
    (H : I → ℕ → D → Mat2) (T : I → ℕ → D → Vec2) where
  matrix_jets : ∀ a b, LocalUnweighted s K 0 fun n i x ↦ H i n x a b
  target_jets : ∀ a, IndexedJets s K (fun _ _ ↦ s.zeta) 0 fun n i x ↦ T i n x a
  zeta_pos : ∀ x ∈ s.domain, 0 < s.zeta x
  determinantGap : ℝ
  primaryLower : ℝ
  gap_pos : 0 < determinantGap
  lower_pos : 0 < primaryLower
  determinant : ∀ n i x, x ∈ s.domain → x ∈ K n i →
    determinantGap ≤ |(normalizedMatrix (sqrt $ s.slow n) $ H i n x).det|
  lower : ∀ n i x, x ∈ s.domain → x ∈ K n i → ∀ j,
    primaryLower * s.zeta x ≤ weights (H i n x) (T i n x) j
variable {K} {H : I → ℕ → D → Mat2} {T R : I → ℕ → D → Vec2} {mask : I → ℕ → D → ℝ} {v : I → ℕ → D → Space} {β} (h : NativeCovariance s K H T) (hR : ∀ a, IndexedJets s K (fun _ _ ↦ s.zeta) β (fun n i x ↦ R i n x a)) (hm : LocalUnweighted s K 0 (fun n i ↦ mask i n))
include h hR hm
theorem signedScalar_jets j :
    IndexedJets s K (fun _ _ x ↦ sqrt (s.zeta x)) (β + 1 / 2)
      $ fun n i ↦ signedScalar s (H i) (T i) (R i) (mask i) j n := by
  refine congr_values ((zero_add β ▸ hm.coefficient_smul ((div_sqrt (cramer ?r ?H hR h.gap_pos (fun i x ↦ And.elim $ h.determinant _ _ x) j) (neg_zero (G := ℝ) ▸ cramer ?r ?H h.target_jets h.gap_pos (fun i x ↦ And.elim $ h.determinant _ _ x) j)
      h.lower_pos
      (fun i x hx ↦ h.zeta_pos x hx.1) fun i x hx ↦ h.lower _ _ x hx.1 hx.2 j).div_const 2)).band_smul $ bandBound_rpow ..) ?_
  unfold signedScalar increment amplitudes
  simp only [inverse_formula, sqrt_eq_rpow]
  intros
  ring
  apply index_const (p := 1) _ zero_le_one
  intros
  simp
  exact le_trans (by simp [abs_of_nonneg, s.one_le_slow]) $ s.slow_le_growth _ _
  simp
  simpa [LocalUnweighted, IndexedJets, Jets, zero_def] using h.matrix_jets
theorem signedVector_jets {W}
    (hv : IndexedJets s K W 0 fun n i ↦ v i n) j :
    IndexedJets s K (fun n i ↦ s.waveWeight (W n i)) (β + 1 / 2)
      (fun n i ↦ signedVector s (H i) (T i) (R i) (mask i) (v i) j n) :=
  add_zero (β + _) ▸ (signedScalar_jets h hR hm j).smul hv
end SignedCopyBounds
-- === NavierStokes.ActualParticularControl ===
open PhaseJetBounds WaveEnvelopeTransport
namespace ActualParticularControl
open PrimaryODE FrameData FrameCopy
open MovingFrameODE hiding normal
def groupedEnvelope {Label : Type*} {P : Type} (g : Label → ℕ → Geometry)
    (r L : Label → Nseq) (W : Label → ℕ → Rfn) :
    Label → ℕ → P × Plane → ℝ :=
  fun l n x ↦ copyEnvelope (g l n) (r l n) (L l n) (W l n) x.2
variable {P Q : Type}
/-- Transport a frame along a band clock anchored at zero. -/
def transportedFrame (d : FrameData P) (φ : Q → P)
    (rate normalScale : ℝ) : FrameData Q :=
  let f := precomp d fun z : Q × ℝ ↦ (φ z.1, rate * z.2)
  { f with
    beta z := normalScale * f.beta z
    betaDot z := normalScale*rate * f.betaDot z
    rhoDot z := rate * f.rhoDot z
    rotation z := rate * f.rotation z
    F z := rate * f.F z
    shear z := rate • f.shear z
    eigenvalue z := rate * f.eigenvalue z
    eigenRate z := rate * f.eigenRate z
    viscosity z := rate * f.viscosity z }
variable (d : FrameData P) (φ : Q → P) (rate normalScale) (z : Q × ℝ)
theorem transported_coefficient (φ : Q → P)
    rate normalScale j z :
    (transportedFrame d φ rate normalScale).coefficient j z =
      rate • d.coefficient j (φ z.1,rate*z.2) := by
  ext x i
  unfold coefficient damping error11 error12 error21 error22 errorA errorB errorC modal11 modal12 modal21 modal22 coeff11 coeff12 coeff21 transportedFrame
  fin_cases i
  all_goals
    simp [inner_smul_right]
    ring
theorem transported_damping j :
    (transportedFrame d φ rate normalScale).damping j z = rate * d.damping j (φ z.1, rate * z.2) :=
  mul_left_comm ..

theorem transported_action :
    let D := transportedFrame d φ rate normalScale
    let y := (φ z.1, rate * z.2)
    baseOperator (D.F z) (D.shear z) = rate • baseOperator (d.F y) (d.shear y) :=
  map_smul baseOperatorFamily rate (_, _)

theorem transported_normal :
    (transportedFrame d φ rate normalScale).normal z =
      normalScale • d.normal (φ z.1,rate*z.2) := by
  ext i
  unfold transportedFrame normal MovingFrameODE.normal
  fin_cases i
  all_goals
    simp
    ring
theorem separated_transport {g r L rate}
    (hsep : Separated g r L) (hrate : 0 < rate) gap :
    Separated
      (transportGeometry g gap hrate.ne') r (L/rate) := by
  apply hsep.mono
  rintro Y ⟨z, ⟨hz, hpos, hle⟩, rfl⟩
  exact ⟨(z.1,rate*z.2), ⟨hz, mul_nonneg hrate.le hpos, (le_div_iff₀' hrate).mp hle⟩, by simp [transportGeometry, refineGeometry, scaledBasis_apply]⟩
end ActualParticularControl

open ModalCopy
namespace ModalFrameTransport
open PrimaryODE JointODE ActualParticularControl Geometry FrameData

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem complexCopy_transport
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (d : FrameData Q) j f
    φ g gap r c s (hr : r ≠ 0) (hs : s ≠ 0)
    (p : P) k Y {Kn Km} (hKm : Km ≠ 0)
    {F} (hF : ∀ Z, F (p,Z) = transportSource f φ gap r c (p,Z)) :
    let D := transportedFrame d φ r s
    let G := transportGeometry g gap hr
    complexCopyVelocity D j F G k (p,Y) =
      c • complexCopyVelocity d j f g k (φ p, coverPower gap Y) ∧
    complexCopyPressure D j F G k Kn (p,Y) =
      (r*c/s*(Km/Kn)) • complexCopyPressure d j f g k Km (φ p, coverPower gap Y) := by
  intro D G
  have := coordinates_transport g gap hr
  have hv (part : LinR _ _) :
      modalCopy D j (part ∘ F) G k (p,Y) = c • modalCopy d j (part ∘ f) g k (φ p, coverPower gap Y) := by
    unfold modalCopy framePoint path point G transportGeometry refineGeometry
    rw [← this]
    exact (congrArg _ $ reparam_zero_clock_smul r c rfl
      (fun _ ↦ transported_coefficient d φ r s j _) fun t ↦ by
        simp [forcing, hF, transportSource, coverPower, pow_add, LinearEquiv.mul_eq_trans, scaledBasis_apply]
        rfl).trans $ map_smul ..
  have hn z : D.normalMotion z = (s*r) • d.normalMotion (φ z.1, r * z.2) := by
    unfold normalMotion MovingFrameODE.normalMotion D transportedFrame
    ext i
    fin_cases i
    all_goals
      simp
      ring
  unfold complexCopyVelocity complexCopyPressure copyPressure projectedPressure framePoint
  simp [D, G, transported_normal, ← this, nativeTimeMap, hn, hv, transported_action, hF, transportSource, smul_smul, pressure_value_rescale hKm hs, smul_comm c, mul_left_comm]

end ModalFrameTransport
-- === NavierStokes.PrimaryCopyBounds ===
open PrimaryGeometryAssembly
namespace PrimaryCopyBounds
open ContinuousLinearMap PrimaryPulseBounds NominalProfile SlotColoring SquaredPartition PolynomialJets WeightedJets FrameCopy JetBounds PrimaryTargetBounds
open PartitionedCovariance (amplitude)
open Domain.Jets (of_envelope)
variable {b c} {ι : Type*} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {V : Domain ι D} {U : Domain ι SlowPoint} (F : Fin 2 → PhaseConstruction U)
def pulseMatrix pref :=
  primaryCovariance pref (fun j ↦ (F j).frame) (fun j ↦ (F j).lam)
    (fun j ↦ (F j).u) (fun j ↦ (F j).L)
def pulseEnvelope (χ : ι → D → SlowPoint × ℝ) j := fun i x ↦
  referenceP ((F j).lam i) ((F j).u i) ((F j).L i) $ (F j).L i * (χ i x).2
def primaryVelocity pref (χ : ι → D → SlowPoint × ℝ) (ε : ι → ℝ) (T : ι → D → Vec2) (mask : ι → D → ℝ) j
 := fun i x ↦
  amplitude (ε i) (mask i x) (pulseMatrix F pref i (χ i x).1) (T i x) j •
    normalizedPulse ((F j).frame i) ((F j).lam i) ((F j).u i) ((F j).L i) (χ i x)
theorem primaryVelocity_jets {pref χ ε T mask ζ} (hscale : ∀ i, U.scale i = V.scale i) (hchiq : PolynomialJets V χ) (hmap : ∀ i x, x ∈ V.carrier i → χ i x ∈ U.carrier i ×ˢ Ioo 0 1) (hpref : ∀ j, PolynomialJets U fun i _ ↦ pref j i) (hT : ∀ k, V.Jets ζ fun i x ↦ T i x k) (hm : PolynomialJets V mask) (hz : ∀ i x, x ∈ V.carrier i → 0 < ζ i x) (hb : 0 < b) (hc : 0 < c) (hzero : ∀ i x, x ∈ V.carrier i →
      PrimaryCovarianceBounds.ZeroOrderBounds (sqrt $ V.scale i) b c (ζ i x)
        (pulseMatrix F pref i (χ i x).1) (T i x)) j :
    V.Jets (fun i x ↦ sqrt (ε i) * (sqrt (ζ i x) * pulseEnvelope F χ j i x))
      (primaryVelocity F pref χ ε T mask j) := by
  have hp := hchiq.of_envelope.comp_pullback (F j).pulse_jets id
    (fun i _ hx ↦ ⟨hmap i _ hx.1, trivial⟩)
    (fun i _ hx ↦ (hscale i).le.trans $ V.scale_le_growth i _ hx.1)
  have hw := Domain.Jets.sqrt (cramer
    (of_envelope $ const (m := 1) _ le_rfl $ by simp [abs_of_nonneg, V.one_le_scale])
    (fun a b ↦ of_envelope $ (primaryCovariance_entry_polynomial hpref (F · |>.pulse_jets)
      (F · |>.lam_pos) (F · |>.u_pos) (F · |>.L_pos) a b).comp_family
      (hchiq.clm $ fst ..) hscale (hmap · · · |>.1))
    hT hb (hzero · · ·.1 |>.determinant) j) hz hc fun i x hx ↦
      ((hzero i x hx).weights j).trans' $ by nlinarith [mul_pos hc $ hz i x hx, one_le_sqrt.mpr $ V.one_le_scale i]
  refine Domain.Jets.congr (by
    simpa only [Domain.Jets, pulseEnvelope, id_eq, Pi.zero_apply, add_zero, lsmul_apply,
      Real.norm_of_nonneg (sqrt_nonneg _)] using
      (hm.of_envelope.smul_unit (WeightedJets.bilinear hw hp (lsmul ℝ ℝ))).index_smul (sqrt $ ε ·)) fun i x hx ↦ ?_
  simp [primaryVelocity, pulseMatrix, amplitude, smul_smul, amplitudes]
  ring_nf
section
variable (p : PhaseConstruction U) (χ : ι → D → SlowPoint × ℝ)
include χ
def phasePressure
    (frequency : ι → ℝ)
    (u : ι → D → Space) := fun i ↦
  projectedPressure (frequency i)
    (p.phase.normal i ∘ χ i) (p.phase.velocity i ∘ χ i) (u i)
    (fun x ↦ baseOperator (p.phase.F i (χ i x).1)
      (p.phase.shear i $ χ i x) $ u i x)
    0
end
theorem phasePressure_carrier_jets {u w} (p : PhaseConstruction U) {χ}
    (hscale : ∀ i, U.scale i = V.scale i) (hchi : PolynomialJets V χ)
    (hmap : ∀ i x, x ∈ V.carrier i → χ i x ∈ (U.slot p.openV).carrier i)
    (hu : V.Jets w u) h (band : ι → ℕ) :
    V.Jets (fun i x ↦ sqrt (epsilon h $ band i) * w i x)
      (phasePressure p χ (fun i ↦ (carrier h $ band i : ℝ)) u) := by
  choose b1 b2 b3 using p.phase_jets
  simpa using!
    projectedPressure
      (of_envelope $ b1.comp_family hchi hscale hmap)
      (of_envelope $ b2.comp_family hchi hscale hmap)
      (of_envelope $ ((p.baseF.comp_family (hchi.clm $ fst ..) hscale (hmap · · · |>.1)).prodMk $ b3.comp_family hchi hscale hmap).clm baseOperatorFamily) hu (zero $ weight_nonneg hu) (index_const (p := 0) (fun _ _ _ ↦ sqrt_nonneg _) zero_le_one fun _ i _ _ ↦ by simpa using carrier_inv_bounds h _) p.b_pos
      fun i x hx ↦ p.normal_range.1 i _ $ hmap i x hx.1
def outerCutoff : ContDiffBump (1 / 2 : ℝ) where
  rIn := 3 / 8
  rOut := 5 / 12
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
theorem outerCutoff_support : tsupport outerCutoff ⊆ Icc (1 / 12 : ℝ) (11 / 12) := by
  norm_num [ContDiffBump.tsupport_eq, closedBall_eq_Icc, outerCutoff]
theorem outerCutoff_one {t} (ht : |t - 1 / 2| ≤ 1 / 3) : outerCutoff t = 1 := by
  apply outerCutoff.one_of_mem_closedBall
  norm_num [dist_eq, outerCutoff]
  linarith
theorem profile_mul_outerCutoff t :
    profile t * outerCutoff t = profile t :=
  mul_right_eq_self₀.2 $ (le_total _ _).imp outerCutoff_one profile_zero
theorem preparedPrefactor_jets {F0q} {W0 : Witness F0q} r0 (vr vt : Plane) N j :
    PolynomialJets (domain W0 N)
      $ fun L _ ↦ preparedPrefactor r0 vr vt j L := by
  simp [slotLength, mul_assoc, mul_div_cancel₀, timeCoefficient_pos, ne_of_gt]
  exact const_fixed _
theorem nativeMask_jets U (band : ι → ℕ) (grid : ι → Grid)
    (hscale : ∀ i, U.scale i = S (band i)) :
    PolynomialJets U (fun i ↦ nativeMask (band i) $ grid i) :=
  congr_values (affine_profile (productMask_smooth 1 0)
      (JetBounds.compactSupport_bound (productMask_smooth 1 0) $
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_closure $
          productMask_tsupport_subset 1 zero_lt_one 0)
      (U.scale · ^ 3 • gridReadout) (fun i j ↦ -grid i j) (le_max_left 1 ‖gridReadout‖) fun i x _ ↦ by
    have hi := pow_nonneg (zero_le_one.trans $ U.one_le_scale i) 3
    rw [norm_smul, mul_comm, norm_of_nonneg hi]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hi)
    fun i y ↦ by simp [productMask_eq_rescale (nativeSpacing _), nativeSpacing, hscale]; rfl
def signDomain (V : Domain ι D) : Domain (ι × Fin 2) D :=
  reindexDomain V Prod.fst
end PrimaryCopyBounds
-- === NavierStokes.ActualSignedControl ===
open PrimaryCopyBounds
namespace ActualSignedControl
open PrimaryPulseBounds PrimaryCovarianceBounds PhysicalSignedWave
variable {Λ : Type}
/-- The scale is positive everywhere, with uniform bounds on the active bands. -/
structure PositiveScale {Λ : Type} (Active : Λ → ℕ → Prop) where
  value : Λ → Nseq
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  upper_one : 1 ≤ upper
  value_pos : ∀ l n, 0 < value l n
  bounds : ∀ l n, Active l n → lower ≤ value l n ∧ value l n ≤ upper
namespace PositiveScale
variable {Active : Λ → ℕ → Prop} (a b : PositiveScale Active)
def mul : PositiveScale Active where
  value l n := a.value l n * b.value l n
  lower := a.lower * b.lower
  upper := a.upper * b.upper
  lower_pos := mul_pos a.lower_pos b.lower_pos
  upper_one := one_le_mul_of_one_le_of_one_le a.upper_one b.upper_one
  value_pos l n := mul_pos (a.value_pos l n) $ b.value_pos l n
  bounds l n ha := by constructor <;> nlinarith [a.bounds l n ha, b.bounds l n ha, a.lower_pos, b.lower_pos]
end PositiveScale
theorem rescale_margins {r R dg il ζ c clo rlo H T}
    (h : ZeroOrderBounds r dg il ζ H T)
    (hr : 1 ≤ r) (hdg : 0 ≤ dg) (hil : 0 ≤ il) (hz2 : 0 ≤ ζ) (hclo : 0 < clo) (hc : clo ≤ c)
    (hrlo : 0 < rlo) (hlo : rlo ≤ R / r) :
    rlo ^ 2 * dg ≤ |(normalizedMatrix R H).det| ∧
    (∀ j, clo ^ 2 * il * ζ ≤ weights H (c ^ 2 • T) j) := by
  constructor
  · cases h
    simp_all [normalizedMatrix_det]
    field_simp at hlo
    grw [← hlo, mul_pow, mul_assoc]
    gcongr
  intro j
  simp [weights_smul_target, mul_assoc]
  grw [← h.weights j]
  bound
end ActualSignedControl
open PeriodicPhaseAssembly
namespace ActualGaussianCoverage

def padding (r L : ℝ) := min r L / 16
theorem padding_pos {r L} (hr : 0 < r) (hL : 0 < L) : 0 < padding r L := by
  unfold padding
  positivity
def referenceWindow {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    ClockWindow where
  lower := (-r, 0)
  upper := (r, L)
  padding := padding r L
  padding_pos := padding_pos hr hL
end ActualGaussianCoverage

-- === NavierStokes.ActualSignedGeometry ===
namespace ActualSignedGeometry
open ContinuousLinearMap BaseChartJets BaseContextAssembly CoordinateAlgebra LocalSignedRequest NominalProfile PartitionedCovariance PhysicalResidualBridge PrimaryTargetBounds Scaling CommonBaseContext ModulatedProfileAssembly TorusInverse ActualSignedControl PhaseCalculus PrimaryPulseBounds PolynomialJets WeightedJets SquaredPartition LeadingStressWeights FinalSlowBase MovingFrameODE Domain BaseStressClasses PiLp
open ScaledGraph hiding epsilon
open SimilarityHomogeneity hiding D
open SlotColoring hiding nativeIndex

def clockDiv (L : ℝ) : LinR MeanPoint (SlowPoint × ℝ) :=
  (fst ℝ SlowPoint Plane).prod
    (((mul ℝ ℝ).flip L⁻¹).comp clockProjection)

variable (L) {F : Profile} {upper r0} {W : Witness F}
  {H} {ld : LoopData W} {v : Witness ld} {B N0} (a : Prepared H v upper B r0 N0)
  (exponent : ℝ) {n m Λ} {Active : Λ → ℕ → Prop} {chart : ℕ → ℕ} {reference : Λ → ℕ → ℕ}
  (hnear : ∀ l n, Active l n → chart n ≤ reference l n + 4 ∧ reference l n ≤ chart n + 4)
  {vr vt : Plane} {p : SlowPoint} (h)
theorem clockDiv_apply (x : MeanPoint) :
    clockDiv L x = (x.1, x.2.2 / L) := rfl

theorem clockDiv_norm_le : ‖clockDiv L‖ ≤ max 1 |L⁻¹| :=
  (ext fun _ ↦ Prod.ext rfl $ mul_comm .. :
    clockDiv L = (timeLinear L⁻¹).comp clockReadout) ▸
      norm_comp_contract_right (timeLinear_norm_le _) norm_clockReadout_le

def standardSlowRegion {h} (hh : 0 < h) (hh1 : h < 1 / 2) :
    SlowRegion (2 * h) :=
  SlowRegion.of_window (qlo := 1 / 2) (qhi := 2) (by linarith) (by linarith) one_half_pos
abbrev Label := Index W a.N
def nativeSlow : Domain (Label a) SlowPoint :=
  { domain W a.N with
    carrier L := (domain W a.N).carrier L ∩
      slowCarrier W (standardSlowRegion F.h_pos F.h_lt_half)
    isOpen L := ((domain W a.N).isOpen L).inter (slowCarrier_open W _)
    growth L p := (nativeStrip W $ standardSlowRegion F.h_pos F.h_lt_half).growth (cellBand L)
      (p, 0)
    scale_le_growth L p _ := (le_max_right 1 $ S $ cellBand L).trans
      $ (nativeStrip W _).slow_le_growth _ _ }
def nativeDomain : Domain (Label a) MeanPoint :=
  let N := nativeSlow a
  { N with
    carrier L := N.carrier L ×ˢ (Ioo (-r0) r0 ×ˢ Ioo 0 (slotLength r0 F.h $ cellBand L))
    isOpen _ := (N.isOpen _).prod $ isOpen_Ioo.prod isOpen_Ioo
    growth L x := N.growth L x.1
    scale_le_growth _ _ hx := N.scale_le_growth _ _ hx.1 }
def pulseCoordinates (L : Label a) (x : MeanPoint) :=
  clockDiv (slotLength r0 F.h (cellBand L)) x
abbrev nativeSlow_geometry :=
  native_geometry_on W (standardSlowRegion F.h_pos F.h_lt_half)
    (V := (nativeSlow a).carrier) (fun _ ↦ inter_subset_right)
theorem nativeSlow_jets :
    PolynomialJets (nativeDomain a) fun _ x ↦ x.1 :=
  linear (fst ℝ SlowPoint Plane) (le_max_left _ _) (m := 0)
    fun L _ hx ↦ by simpa using le_max_of_le_right $ (nativeSlow_geometry a).bounded L _ hx.1
theorem pulseCoordinates_mem L x (hx : x ∈ (nativeDomain a).carrier L) :
    pulseCoordinates a L x ∈ (domain W a.N).carrier L ×ˢ Ioo 0 1 := by
  simp_all [pulseCoordinates, clockDiv_apply, div_lt_one, nativeDomain, nativeSlow, hx.2.2.1.trans]

theorem slotLengthInv_le (hr0 : 0 < r0) (L : Label a) :
    ‖(slotLength r0 F.h (cellBand L))⁻¹‖ ≤ a.M := by
  simp [slotLength, abs_of_pos, timeCoefficient_pos]
  grw [← a.length_bound]
  bound [timeCoefficient_le_one F.h_nonneg (a.large _ L.property).four_le]

theorem clockReadout_jets (hr0 : 0 < r0) :
    PolynomialJets (nativeDomain a) fun _ ↦ clockReadout :=
  (nativeSlow_jets a).prodMk $ linear clockProjection (m := 1) (le_max_left 1 _) fun L x hx ↦ by
    simpa [abs_of_pos hx.2.2.1] using! hx.2.2.2.le.trans $
      (slotLength_bounds hr0 F.h_nonneg (a.large _ L.property).four_le).2.trans $ mul_le_mul_of_nonneg_right (le_max_right _ _)
        (zero_le_one.trans $ (nativeDomain a).one_le_scale L)
theorem pulseCoordinates_jets (hr0 : 0 < r0) :
    PolynomialJets (nativeDomain a) $ pulseCoordinates a :=
  let h := clockReadout_jets a hr0
  (h.clm $ fst ℝ SlowPoint ℝ).prodMk $
    (h.clm $ snd ℝ SlowPoint ℝ).mul_unit $ const_uniform _ $ slotLengthInv_le a hr0
/-- The target stress is a function of the slow coordinates; its weighted jets
are independent of the copy chart and of the torus coordinate. -/
theorem actualTarget_jets {ι} {U : SlowRegion (2 * F.h)} {D : Domain ι SlowPoint}
    (hcone : FullTrueCone v)
    (hs : ∀ i, D.carrier i ⊆ slowCarrier W U)
    (hedge : ∀ i p, p ∈ D.carrier i →
      (edgeDistance W (normalizedCoordinates F.h p).2)⁻¹ ≤ D.growth i p) :
    D.Jets (fun _ ↦ movingWeight W) (fun _ ↦ actualTarget v) :=
  have hq := half_pos U.qlo_pos
  have hg := native_geometry_on W U hs
  have c := (normalizedCoordinates_jets F.h_pos F.h_lt_half hq hg).polynomial (V := D)
  (Jets.polynomial_smul (((c.of_envelope.clm $ snd ℝ ℝ _).comp_pullback
    (weighted_bounds v hcone).2 default
      (fun i _ hp ↦ ⟨(annulus_eq W).subset $ nativeStrip_active (hs i hp.1), trivial⟩)
      (hedge · · ·.1)).clm pairCLM) (by simpa [Pi.zero_def] using (c.clm $ fst ℝ ℝ _).rpow (p := -A F.h - 1/2) (by unfold A; linarith [F.h_nonneg]) hq (by simp) fun i p hp ↦ by simpa using (hg.q_range i p hp.1).1.le)).mono_weight
    fun i _ hp ↦ (movingWeight_eq W (nativeStrip_time $ hs i hp.1) (nativeStrip_radius $ hs i hp.1)).ge

theorem nativeTarget_jets (hcone : FullTrueCone v) k :
    (nativeDomain a).Jets (fun _ x ↦ movingWeight W x.1)
      $ fun _ x ↦ actualTarget v x.1 k :=
  (((actualTarget_jets hcone (D := nativeSlow a)
    (fun _ ↦ inter_subset_right) fun _ _ hp ↦ (edgeInverse_bounds W _ hp.2 _).2).precomp_linear (fst ℝ SlowPoint Plane)).clm (proj 2 _ k)).restrict
    (fun _ _ hp ↦ ⟨hp.1.1, trivial⟩) rfl rfl
theorem nativeMask_jets :
    PolynomialJets (nativeDomain a)
      $ fun L x ↦ nativeMask (label L).1 (label L).2 x.1 :=
  (PrimaryCopyBounds.nativeMask_jets _ _ _ fun _ ↦ rfl).comp_family
    (nativeSlow_jets ..) (fun _ ↦ rfl) fun _ ↦ mapsTo_fst_prod
variable {a}
def nativeCutoff (L : Label a) x :=
  dyadicProfile (chartQ F.h x.1) *
    nativeMask (cellBand L) (label L).2 x.1 *
      cutoff r0 x.2.1 *
        profile (pulseCoordinates a L x).2
theorem nativeCutoff_nonzero_mem (hr0 : 0 < r0) L {x}
    (ht : 0 < x.slowPair.1)
    (hactive : profileRadius F.h x.1 ∈
      Ioo (leftRadius W) (rightRadius W))
    (hx : nativeCutoff L x ≠ 0) : x ∈ (nativeDomain a).carrier L := by
  simp [nativeCutoff, pulseCoordinates, clockDiv_apply, and_assoc] at hx
  choose h3 h4 h5 h6 using hx
  have := timeCoefficient_pos F.h (cellBand L)
  cases abs_lt.1 $ lt_of_not_ge $ mt profile_zero h6
  exact ⟨⟨native_support_in_carrier L ⟨subset_closure h4, ht⟩, (nativeStrip_mem ..).2 ⟨⟨ht, dyadicProfile_support ▸ h3⟩, hactive⟩⟩, cutoff_support hr0 ▸ h5, by
    unfold slotLength at *
    constructor
    all_goals field_simp at *
    all_goals nlinarith⟩
def powerBound : ℝ := 2 ^ (4 * |exponent|)
theorem powerBound_one : 1 ≤ powerBound exponent :=
  one_le_rpow (by norm_num) $ mul_nonneg (by norm_num) $ abs_nonneg _
theorem dyadic_ratioPower_le (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) (exponent : ℝ) :
    ratioPower (Q n) (Q m) exponent ≤
      powerBound exponent := by
  rify at hnm hmn
  simp only [ratioPower, dyadicQ, ← rpow_mul zero_le_two, ← rpow_sub two_pos]
  apply rpow_le_rpow_of_exponent_le one_le_two
  cases abs_cases exponent <;> nlinarith
section
variable (hn : 1 ≤ n)
include hn

theorem S_window_le (hmn : m ≤ n + 4) :
    S m ≤ 25 * S n := by
  unfold S
  norm_cast
  nlinarith
theorem sqrt_S_window (hm : 1 ≤ m)
    (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) :
    1 / 5 ≤ sqrt (S n) / sqrt (S m) ∧
      sqrt (S n) / sqrt (S m) ≤ 5 := by
  simp [le_sqrt', sqrt_le_left, le_div_iff₀, div_le_iff₀, S_pos hm]
  grind [S_window_le hn hmn, S_window_le hm hnm]
end
section
variable (chart reference)
def bandPowerScale (exponent : ℝ) : PositiveScale Active where
  value l n := ratioPower (Q $ chart n)
    (Q $ reference l n) exponent
  lower := 1 / powerBound exponent
  upper := powerBound exponent
  lower_pos := by unfold powerBound; positivity
  upper_one := powerBound_one _
  value_pos _ _ := by unfold ratioPower Q dyadicQ; positivity
  bounds l n ha :=
    (hnear l n ha).elim fun hn hm ↦
    ⟨by
      simpa [ratioPower] using one_div_le_one_div_of_le
        (by unfold ratioPower Q dyadicQ; positivity) $ dyadic_ratioPower_le hm hn exponent,
      dyadic_ratioPower_le hn hm exponent⟩
def clockScale (h : ℝ) :=
  bandPowerScale chart reference hnear (1 + h)
end
theorem slowChange_time {h Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr)
    (ht : 0 < p.2.1) : 0 < (parameterChange h Q Qr p).2.1 :=
  by simp [*, ratioPower_pos]
section
variable {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr) (ht : 0 < p.2.1)
include hQ hQr ht
theorem normalized_inner_slowChange :
    (normalizedCoordinates F.h $ parameterChange F.h Q Qr p).2 =
      (normalizedCoordinates F.h p).2 := by
  simp only [normalizedCoordinates_eq]
  exact chartInner_transition F.h_pos F.h_lt_half hQ hQr ht
theorem profileRadius_slowChange :
    profileRadius F.h (parameterChange F.h Q Qr p) =
      profileRadius F.h p := by
  erw [profileRadius_ratio, profileRadius_ratio, qLength_slowPairChange hQ hQr F.h_pos F.h_lt_half ht]
  grind [ratioPower_pos, parameterChange_apply]
end
def slowChangeCost : ℝ :=
  1 + powerBound (1 / 2) + powerBound (D h) + powerBound 1
theorem slowChangeCost_one : 1 ≤ slowChangeCost h := by
  grind [powerBound_one, slowChangeCost]
theorem norm_slowChange_le {n m} (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) :
    ‖parameterChange h (Q n) (Q m)‖ ≤ slowChangeCost h := by
  refine opNorm_le_bound _ ?_ fun p ↦
    max_le (norm_mul_le_of_le ?_ le_sup_left) $
      max_le (norm_mul_le_of_le ?_ $ le_max_of_le_right le_sup_left) $
        norm_mul_le_of_le ?_ $ le_max_of_le_right le_sup_right
  all_goals grind [norm_of_nonneg, ratioPower_pos, dyadic_ratioPower_le, powerBound_one, slowChangeCost, Q_pos]
variable {D h : ℝ} (sys : SlotSystem D h vr vt) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (hh : 0 ≤ h)
def coefficientScale (h : ℝ) :=
  (bandPowerScale chart reference hnear $ A h).mul $ bandPowerScale chart reference hnear (-(h / 2))
def normalScale :=
  let rounded (n : ℕ) := (carrier h n : ℝ) * sqrt (epsilon h n)
  have hb n := And.intro (carrier_frequency_sqrt_bounds $ epsilon_pos h n) $ sqrt_le_one.2 $ epsilon_le_one hh n
  have hp n := lt_of_lt_of_le zero_lt_one (hb n).1.1
  let ratio : PositiveScale Active := {
    value l n := rounded (reference l n) / rounded (chart n)
    lower := 1 / 2
    upper := 2
    lower_pos := one_half_pos
    upper_one := one_le_two
    value_pos _ _ := div_pos (hp _) $ hp _
    bounds l n _ := by
      simp [le_div_iff₀, div_le_iff₀, hp, rounded, ChartScales.carrier]
      constructor <;> linarith [hb (reference l n), hb (chart n)] }
  ratio.mul $ bandPowerScale chart reference hnear $ h / 2 + 1 / 2
theorem normalScale_value l n :
    (normalScale hnear hh).value l n =
      normalWeight (Q $ chart n) (Q $ reference l n)
        (carrier h $ chart n) (carrier h $ reference l n) := by
  unfold normalScale PositiveScale.mul bandPowerScale normalWeight ratioPower epsilon
  grind [sqrt_eq_rpow, rpow_mul, rpow_add, rpow_pos_of_pos, Q_pos]
section
variable (l) (gap)
def slotGeometry :=
  bandGeometry (slotChart hdet) h l.1 gap
    $ slotCenter h l - sys.radius • vt
def clockWindow (m : ℕ) : ClockWindow :=
  ActualGaussianCoverage.referenceWindow sys.radius_pos $
    div_pos (mul_pos two_pos sys.radius_pos) (timeCoefficient_pos h m)
theorem slotGeometry_basis z :
    (slotGeometry sys hdet l gap).basis z =
      z.1 • vr + (timeCoefficient h l.1 * z.2) • vt := by
  erw [scaledBasis_apply, slotChart_apply]
end
section
variable {l : SlotColoring.Label} (hl : 4 ≤ l.1) (gap)
include hh hl
open ActualGaussianCoverage in
theorem clock_outer_in_slot :
    ((slotGeometry sys hdet l gap).center + (slotGeometry sys hdet l gap).basis ·) ''
      (clockWindow sys l.1).outer ⊆ slotSet h sys.radius vr vt l := by
  rintro _ ⟨z, ⟨⟨⟩, ⟨⟩⟩, rfl⟩
  simp [slotGeometry_basis]
  unfold clockWindow referenceWindow padding slotGeometry bandGeometry at *
  have := timeCoefficient_pos h l.1
  field_simp at *
  refine ⟨z.1, timeCoefficient h l.1 * z.2 - sys.radius, ?_, ?_, by module⟩ <;> apply max_le <;> nlinarith [timeCoefficient_le_one hh hl, min_le_left sys.radius $ 2 * sys.radius / timeCoefficient h l.1]
end
open PressureStream PhysicalGraphBounds in
theorem norm_copyLinear_le (hh : 0 ≤ h) {index budget}
    (hi : IndexBounds h index budget) {n l}
    (hn : 1 ≤ n) (hl : 4 ≤ l.1) (hnl : n ≤ l.1 + 4) (hln : l.1 ≤ n + 4) :
    ‖(parameterChange h (Q n) (Q l.1)).prodMap
        (slotGeometry sys hdet l $ nativeIndex h l.1 - index n).coordinateLinear‖ ≤
      (slowChangeCost h + 25 * bandArgumentCost (slotChart hdet)
        (budget + nativeGap h)) * bandGrowth n :=
  have := bandArgumentCost_one_le (slotChart ..) $ budget + nativeGap h
  have := bandGrowth_ge_one n
  have := slowChangeCost_one h
  norm_prod_le ((norm_comp_contract_right (norm_slowChange_le h hnl hln)
      (norm_fst_le ℝ SlowPoint Plane)).trans $ by nlinarith)
    ((norm_comp_contract_right ((norm_coordinateLinear_le _).trans $ bandGeometry_argumentCost_le (D := budget + nativeGap h) _
      hh hl (by grind [nativeIndex_gap h hh hn (by omega) hnl hln, hi.gap_le n]) _) (norm_snd_le ℝ SlowPoint Plane)).trans $
    by nlinarith [bandGrowth_eq hn, S_window_le hn hln])
def radialVector := vector .radial
def temporalVector := vector .temporal
theorem vectors_det : radialVector.1 * temporalVector.2 - radialVector.2 * temporalVector.1 ≠ 0 := by
  grind [radialVector, temporalVector, vector]
variable (sys : SlotSystem D h radialVector temporalVector) (l)
theorem slot_coordinate_radial gap :
    (slotGeometry sys vectors_det l gap).coordinateLinear radialVector =
      (Lambda ^ gap, 0) :=
  (ContinuousLinearEquiv.symm_apply_eq _).mpr $ by
    erw [slotGeometry_basis, coverPower_radial]
    simp
    rfl
theorem slot_coordinate_temporal gap :
    (slotGeometry sys vectors_det l gap).coordinateLinear temporalVector =
      (0, Tg ^ gap / timeCoefficient h l.1) :=
  (ContinuousLinearEquiv.symm_apply_eq _).mpr $ by
    erw [slotGeometry_basis]
    simp [temporalVector, coverPower_temporal, mul_div_cancel₀, timeCoefficient_pos, ne_of_gt]
    rfl

end ActualSignedGeometry
-- === NavierStokes.ScaledActualParticularControl ===
namespace ScaledActualParticularControl
open FrameCopy PrimaryPulseBounds TorusInverse ActualParticularControl ActualSignedGeometry ActualSignedControl ContinuousLinearMap
variable {n : ℕ}
variable {Label P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Domain (Label × ℕ) SlowPoint} {l : Label} {Active : Label → ℕ → Prop}
section
variable (F : PhaseConstruction D)
section
variable (clock : PositiveScale Active)
variable (l : Label) (n : ℕ) in
def length := F.L (l,n)/clock.value l n
private theorem clock_mem_slot {v} (hv : v ∈ Icc 0 (length F clock l n)) :
    clock.value l n * v ∈ F.V (l,n) :=
  F.interval _ $ by simp_all [length, le_div_iff₀', clock.value_pos]
end
private def transportedSlot (s : StripData P) (F : PhaseConstruction D)
    (χ : LinR P SlowPoint) (φ : (Label × ℕ) → LinR SlowPoint SlowPoint) (clock : PositiveScale Active) :
    Domain (Label × ℕ) ((P × Plane) × ℝ) :=
  let T : Domain (Label × ℕ) (P × Plane) := {
    scale i := s.slow i.2
    carrier i := {x | Active i.1 i.2 ∧ φ i (χ x.1) ∈ D.carrier i}
    isOpen i := isOpen_const.inter $ (D.isOpen i).preimage $ by fun_prop
    one_le_scale i := s.one_le_slow _ }
  T.slot fun i ↦ (F.openV i).preimage $ continuous_const_mul $ clock.value i.1 i.2

def geometry (reference : Label → ℕ → Geometry) (gap : Label → ℕ → ℕ)
    (clock : PositiveScale Active) l n :=
  transportGeometry (reference l n) (gap l n)
    (clock.value_pos l n).ne'
def envelope (clock : PositiveScale Active)
    l n v :=
  referenceP (F.lam (l,n)) (F.u (l,n)) (F.L (l,n)) $ clock.value l n*v
def frame
    (φ : (Label × ℕ) → LinR SlowPoint SlowPoint)
    (clock normal : PositiveScale Active) i
 :=
  transportedFrame (F.frame i) (φ i) (clock.value i.1 i.2) (normal.value i.1 i.2)
end
section
variable (s : StripData P)
section
variable (F : PhaseConstruction D)
section
variable (χ : LinR P SlowPoint) (φ : (Label × ℕ) → LinR SlowPoint SlowPoint) (clock : PositiveScale Active) (g : Label → ℕ → Geometry)
def neighborhood
    (l : Label) (n : ℕ) (k : Frequency) : Set $ P × Plane :=
  {x | x.1 ∈ s.domain ∧ φ (l,n) (χ x.1) ∈ D.carrier (l,n) ∧
    ((g l n).coordinates k x.2).2 ∈ Ioo 0 (length F clock l n)}
def patch
    (r : Label → Nseq) l n k :=
  {x | Active l n ∧ x ∈ neighborhood s F χ φ clock g l n k ∧
    ((g l n).coordinates k x.2).1 ∈ Icc (-(r l n)) (r l n)}
end
private theorem frame_jets (χ : LinR P SlowPoint) φ
    (clock normal : PositiveScale Active)
    {A B} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hphi : ∀ i, Active i.1 i.2 → ‖φ i‖ ≤ A) (hscale : ∀ i, Active i.1 i.2 → D.scale i ≤ B*s.slow i.2) :
    FrameJets (transportedSlot s F χ φ clock)
      (fun i ↦ copyFrame (reindex (frame F φ clock normal i) χ)) := by
  let T := transportedSlot s F χ φ clock
  let L i := ((φ i ∘L χ ∘L fst ℝ P Plane) ∘L fst ..).prod $ clock.value i.1 i.2 • snd ℝ _ ℝ
  have pull {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {u : _ → _ → E} (hu : PolynomialJets (D.slot F.openV) u) :
      PolynomialJets T fun i z ↦ u i $ L i z :=
      hu.precomp_affine (p := 0) (q := 1) id
        L (by simp)
        (fun _ _ hz ↦ ⟨⟨hz.1.1.2, hz.1.2⟩, trivial⟩)
        (le_max_of_le_right clock.upper_one) hB
        (fun i _ hz ↦ by simpa using le_trans (norm_slotLinear_le _ _) $ max_le_max (norm_comp_bounds (hphi i hz.1.1.1) le_rfl) $ le_of_eq_of_le (abs_of_pos $ clock.value_pos ..) (clock.bounds _ _ hz.1.1.1).2)
        (fun i _ hz ↦ by simpa using! hscale i hz.1.1.1) $ by simp
  have const (c : PositiveScale Active) :
      PolynomialJets T fun i _ ↦ c.value i.1 i.2 :=
    .index_const (p := 0) (by simp) (le_trans zero_le_one c.upper_one)
      fun _ i _ hx ↦ by simp [abs_of_pos, c.value_pos, c.bounds _ _ hx.1.1.1]
  rcases F.frame_jets with hd
  cases F.frame_jets
  constructor
  all_goals
    simp [copyFrame, reindex, frame, transportedFrame, mul_assoc]
    repeat apply (const _).smul_unit
    first | exact pull ‹_› | exact pull hd.K | exact pull hd.N | exact pull hd.invDenom | exact pull hd.invEigenvector
open Geometry StripData PhaseFamily Prod in
theorem scaledControl
 (χ : LinR P SlowPoint)
    φ
    (clock normal : PositiveScale Active)
    reference gap r
    {A B C} {a} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hphi : ∀ i, Active i.1 i.2 → ‖φ i‖ ≤ A) (hscale : ∀ i, Active i.1 i.2 → D.scale i ≤ B*s.slow i.2)
    (hsep : ∀ l n, Active l n → Separated (reference l n) (r l n) (F.L (l,n)))
    (hgeometry : ∀ l n, Active l n → argumentCost (geometry reference gap clock l n) ≤ C*s.slow n^a)
    j (hj : j ≠ 0) {α} (f : Label → ℕ → P × Plane → Space)
    (hf : UniformWaveClass (sourceStrip s)
      (groupedEnvelope (geometry reference gap clock) r (length F clock) $ envelope F clock) α f) :
    let g := geometry reference gap clock
    let d l n := reindex (frame F φ clock normal (l,n)) χ
    (∀ l n, Active l n → ∀ k, ModalInputs (d l n) j (f l n) (g l n) k
      (neighborhood s F χ φ clock g l n k) (length F clock l n)) ∧
    UniformLocalJets (sourceStrip s)
      (fun l n x ↦ sqrt ((sourceStrip s).zeta x) *
        groupedEnvelope g r (length F clock) (envelope F clock) l n x) α
      (patch s F χ φ clock g r)
      (fun l n k ↦ modalCopy (d l n) j (f l n) (g l n) k) := by
  intro g
  have := F.one_le_M
  have := clock.lower_pos
  rcases clock.value_pos with hcl
  have := frame_jets s F χ φ clock normal hA hB hphi hscale
  have fr {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : _ → _ → E} (hf : PolynomialJets (transportedSlot s F χ φ clock) f) :=
    And.intro (fun l n ha k ↦ (hf.smooth _).mono (t := neighborhood s F χ φ clock g l n k ×ˢ _)
      fun _ hx ↦ ⟨⟨ha, hx.1.2.1⟩, hx.2⟩) $ (hf.reindex (swap ∘ map id fst)).restrict_growth (C' := (((sourceStrip s).jetContext fst $ uncurry $ uncurry ∘ swap (patch s F χ φ clock g r)).pullback id fst).on_patch
      fun i ↦ snd ⁻¹' Icc 0 (length F clock ..))
      (fun i z ⟨_, ⟨ha, ⟨_, hD, _⟩, _⟩, hv⟩ ↦ ⟨⟨⟨ha, hD⟩, clock_mem_slot F clock hv⟩, trivial⟩)
      $ by
        intros
        apply slow_le_growth
  choose hA hA' using fr $ this.coefficient j
  choose hF hF' using fr this.forcing
  have hforce l n ha k := (hF l n ha k).clm_apply $
    (hf.smooth l n).comp (sourceArgument_smooth (g l n) k).contDiffOn fun _ hz ↦ hz.1.1
  refine' ⟨fun l n ha k ↦ ⟨(hA l n ha k).continuousOn.mono _,
      (hforce l n ha k).continuousOn.mono _, fun x hx ↦ _⟩, _⟩
  any_goals exact prod_mono_right fun _ ↦ clock_mem_slot F clock
  have hd : (F.frame _).Kinematics _ _ :=
    frameData_kinematics _ (abs_pos.mp $ lt_of_lt_of_le F.b_pos (F.c0_bound _).1)
      fun _ ↦ F.frame_tail_ne _ ∘ .intro hx.2.1
  constructor <;> intro v hv <;> have := clock_mem_slot F clock hv <;>
    [exact mul_ne_zero (normal.value_pos _ _).ne' $ hd.beta_ne_zero _ this;
      exact hd.eigenvector_ne_zero _ this; have := hd.rho_deriv _ this;
      have := hd.eigenvector_deriv _ this; have := hd.frameK_deriv _ this;
      have := hd.frameN_deriv _ this] <;>
    simpa [copyFrame, reindex, frame, transportedFrame, comp_def, smul_smul, mul_left_comm,
      mul_comm] using this.scomp v $ hasDerivAt_const_mul _
  refine ((fr (ambient_polynomial this)).2.bilinear_unit (hA'.reparamSolution
    (W := fun _ ↦ sqrt ∘ s.zeta ∘ fst)
    (hF'.bilinear_unit (hf.precomp_affine (map id fst)
      _ (fun i z ↦ (sourceArgument_affine (g i.2.1 i.1) i.2.2 z).symm)
      (fun i z hz ↦ ⟨hz.1, trivial⟩)
      (q := 1) hC le_rfl
      (fun i z hz ↦ le_trans (norm_prod_le (norm_comp_contract_right (le_trans (norm_fst_le ℝ P Plane) $ one_le_argumentCost _) $ by simp) $ le_of_le_of_eq (norm_comp_bounds (le_add_of_nonneg_left zero_le_one) $ norm_prod_le (norm_comp_contract_right (norm_comp_contract_left (by simp) $ norm_comp_contract_right (le_add_of_nonneg_left zero_le_one) $ by simp) $ by simp) $ by simp) $ mul_comm ..) $
        le_trans (hgeometry _ _ hz.2.1.1) $ by
          have := s.one_le_slow i.1
          gcongr
          apply slow_le_growth)
      ?_ fun m i z ⟨_, ⟨ha, _, hc⟩, hv⟩ ↦
      le_of_eq $ congrArg (fun t ↦ _ * (_ * t)) $ (copyEnvelope_eq_copy
        (separated_transport (hsep _ _ ha) (hcl ..) _) _
        $ coordinates_path .. ▸ ⟨hc, hv⟩).trans $
          congrArg (_ ∘ snd) $ coordinates_path ..)
    $ .id ℝ _)
    (fun i ↦ (sourceStrip s).isOpen_domain.inter
      $ ((D.isOpen _).preimage $ by fun_prop).inter
        $ isOpen_Ioo.preimage $ by fun_prop [coordinates])
    (fun i ↦ (F.openV _).preimage $ continuous_const_mul _) (fun i _ ↦ clock_mem_slot F clock)
    (fun i h ↦ hA _ _ h.some_mem.2.1.1 _)
    (fun i h ↦ hforce _ _ h.some_mem.2.1.1 _)
    (fun i _ hz ↦ ⟨hz.2.1.2.1, hz.2.2⟩)
    (fun _ _ hz _ hv ↦ ⟨⟨hz.1, hz.2.1, hv⟩, rfl⟩)
    ?_ ?_
    (fun i ↦ mul_nonneg (hcl ..).le (F.interval_controls _).2.1)
    (fun i ↦ le_of_eq_of_le (congrArg exp $ by
        unfold length
        field_simp [(hcl _ _).ne']) $
      le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity : 0 ≤ F.M*B/clock.lower) (F.interval_controls _).2.2) zero_le_one)
    ?_
    (by
      intros
      simpa [← mul_assoc] using!
        (referenceP_hasDerivAt ..).scomp _ $ hasDerivAt_const_mul _)
    (fun m i z _ ↦ le_of_eq_of_le norm_zero $ mul_nonneg (mul_nonneg (rpow_nonneg (s.epsilon_pos _).le _)
      $ sqrt_nonneg _) (referenceP_pos ..).le)
    fun i z hz v hv x ↦ by
      -- the normal scale does not enter the coefficient, so any value unifies
      erw [Function.comp_apply, transported_coefficient _ _ _ 0]
      simpa [inner_smul_right, ← mul_assoc, mul_add, Prod.map] using
        mul_le_mul_of_nonneg_left (F.coefficient_energy _ hj hz.2.1.2.1.2.1
          (by simpa [length, le_div_iff₀', hcl] using hv) x) (hcl _ _).le)
    $ .id ℝ _).precomp_affine (q := 1) id _
    (φ := fun i p ↦ (p, (coordinates _ i.2.2 p.2).2)) (by simp [g, currentArgument_affine])
    (fun _ _ ⟨h1, h2⟩ ↦ ⟨h1, h2, Ioo_subset_Icc_self h2.2.1.2.2⟩) hC le_rfl
    (fun i p hp ↦ le_trans (norm_currentLinear_le _) $ le_trans (hgeometry _ _ hp.2.1) $ by
      have := s.one_le_slow i.1
      gcongr
      apply slow_le_growth)
    ?_ fun m i p ⟨_, ha, ⟨_, _, h⟩, hc⟩ ↦ ge_of_eq $ congrArg (fun t ↦ _ * (_ * t)) $ copyEnvelope_eq_copy
      (separated_transport (hsep _ _ ha) (hcl ..) _) _
      ⟨hc, Ioo_subset_Icc_self h⟩
  simp
  intros
  rfl
  bound
  rintro i z ⟨_, ⟨ha, _⟩, _⟩
  have := s.one_le_slow i.1
  grw [length, ← (clock.bounds _ _ ha).1, (F.interval_controls _).1, hscale _ ha, ← mul_assoc, mul_div_right_comm]
  gcongr
  simp [add_assoc]
  positivity
  apply slow_le_growth
  exact le_of_lt (F.L_pos _)
  intros
  apply referenceP_pos
  simp
  intros
  rfl

end
end
section
variable {h dimension : ℝ} {vr vt : Plane} (sys : PartitionedCovariance.SlotSystem dimension h vr vt) (hdet : vr.1*vt.2-vr.2*vt.1 ≠ 0) (slot : Label → ℕ → SlotColoring.Label)
section
variable (clock : PositiveScale Active) (budget)
def slotCost :=
  4 * (1 + coveringBound budget * (2 + clock.upper + clock.lower⁻¹)) ^ 2 *
    (25*bandArgumentCost (slotChart hdet) 0)^2
theorem slotCost_one :
    1 ≤ slotCost hdet clock budget := by
  unfold slotCost
  bound [clock.upper_one, coveringBound_pos budget, clock.lower_pos, bandArgumentCost_one_le]
end
theorem slot_geometry_cost (s : StripData P) (hh : 0 ≤ h)
    (clock : PositiveScale Active) gap budget
    (hgap : ∀ l n, Active l n → gap l n ≤ budget) (hslot : ∀ l n, 4 ≤ (slot l n).1)
    (hscale : ∀ l n, Active l n → S (slot l n).1 ≤ 25*s.slow n) :
    let reference l n := slotGeometry sys hdet (slot l n) 0
    ∀ l n, Active l n → argumentCost
      (geometry (reference) gap clock l n) ≤ slotCost hdet clock budget*s.slow n^2 := by
  intro reference l n ha
  let g := reference l n
  let T := 2 + clock.upper + clock.lower⁻¹
  let U := 1 + coveringBound budget * T
  have := bandArgumentCost_one_le (slotChart hdet) 0
  have hc : argumentCost g ≤ (50 * bandArgumentCost (slotChart hdet) 0 * s.slow n) ^ 2 :=
    le_trans (bandGeometry_argumentCost_le _ hh (hslot l n) le_rfl _) $ by
      nlinarith [hscale l n ha, one_le_mul_of_one_le_of_one_le this $ s.one_le_slow n]
  rcases le_of_eq_of_le (zero_add _) $ hgap l n ha with hgap
  rcases clock.value_pos l n with e0
  rcases clock.bounds l n ha with hb
  have := clock.upper_one
  have := inv_pos_of_pos clock.lower_pos
  have hU : 1 ≤ U := by nlinarith [coveringBound_pos budget]
  calc _ ≤ (U + U * ‖g.coordinateLinear‖) * (U + U * ‖g.pointLinear‖) := by
        unfold argumentCost
        gcongr
        · apply (opNorm_comp3_le (Y := g.coordinateLinear) (le_trans (norm_inverse_transverseChart_le e0.ne') (by grind [inv_anti₀ clock.lower_pos hb.1] : _ ≤ T)) $ coveringNorm_le_bound hgap).trans
          gcongr
          simp [U, mul_comm]
        apply (opNorm_comp3_le (Y := g.basis) (inverseCoveringNorm_le_bound hgap) $ le_trans (norm_transverse_le (transverseChart e0.ne') _ (transverseChart_apply · e0.ne')) (by grind : _ ≤ T)).trans
        gcongr
        exact le_add_of_nonneg_left zero_le_one
        apply le_of_eq
        apply congrArg
        ext
        all_goals rfl
    _ ≤ _ := by
      unfold argumentCost slotCost at *
      linear_combination mul_le_mul_of_nonneg_left hc $ sq_nonneg U
end
section
open MovingFrameODE
variable {a : ℕ}
section
variable (s : StripData P) (F : PhaseConstruction D) (χ : LinR P SlowPoint) (φ : (Label × ℕ) → LinR SlowPoint SlowPoint) (clock normal : PositiveScale Active) (g : Label → ℕ → Geometry) (r : Label → Nseq)
open StripData in
theorem native_geometry_jets {A B C} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hph : ∀ i, Active i.1 i.2 → ‖φ i‖ ≤ A) (hscale : ∀ i, Active i.1 i.2 → D.scale i ≤ B*s.slow i.2) (hgeometry : ∀ l n, Active l n → argumentCost (g l n) ≤ C*s.slow n^a) :
    let K := patch s F χ φ clock g r
    let d l n := reindex (frame F φ clock normal (l,n)) χ
    let point l n := framePoint (g l n)
    UniformLocalJets (sourceStrip s) (fun _ _ _ ↦ 1) 0 K
      (fun l n k x ↦ (d l n).normal (point l n k x)) ∧
    UniformLocalJets (sourceStrip s) (fun _ _ _ ↦ 1) 0 K
      (fun l n k x ↦ (d l n).normalMotion (point l n k x)) ∧
    UniformLocalJets (sourceStrip s) (fun _ _ _ ↦ 1) 0 K
      (fun l n k x ↦ baseOperator ((d l n).F (point l n k x)) ((d l n).shear (point l n k x))) := by
  intro K
  have jets {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : _ → _ → E} (hf : PolynomialJets (transportedSlot s F χ φ clock) f) :
      UniformLocalJets (sourceStrip s) 1 0 K
        fun l n k x ↦ f (l,n) (x, ((g l n).coordinates k x.2).2) :=
    hf.precomp_affine (q := 1) _ _ (by simp [currentArgument_affine])
      (fun i _ ⟨_, h, ⟨_, h2, h3⟩, _⟩ ↦ ⟨⟨⟨h, h2⟩, clock_mem_slot F clock $ Ioo_subset_Icc_self h3⟩, trivial⟩)
      hC le_rfl (fun i x hx ↦ (norm_currentLinear_le _).trans $ (hgeometry _ _ hx.2.1).trans $ by
        have := s.one_le_slow i.1
        gcongr
        apply slow_le_growth) (by simp; intros; apply slow_le_growth)
      $ by simp
  obtain ⟨beta, betaDot, rho, rhoDot, rotation, hF, shear, K, N⟩ :=
    frame_jets s F χ φ clock normal hA hB hph hscale
  exact ⟨jets $ (beta.smul_unit $ rho.prodMk K).clm packCLM,
    jets $ ((betaDot.smul_unit $ rho.prodMk K).add $ (beta.mul_unit rhoDot).prodMk $ (beta.mul_unit rotation).smul_unit N).clm packCLM,
    jets $ (hF.prodMk shear).clm baseOperatorFamily⟩
theorem frame_normal_lower {l n k x} (hx : x ∈ patch s F χ φ clock g r l n k) :
    normal.lower * F.b ≤
      ‖(reindex (frame F φ clock normal (l,n)) χ).normal (framePoint (g l n) k x)‖ := by
  rcases hx with ⟨ha, ⟨-, hb, hc⟩, -⟩
  have hz : (_, _) ∈ (D.slot F.openV).carrier _ :=
    ⟨hb, clock_mem_slot F clock $ Ioo_subset_Icc_self hc⟩
  erw [transported_normal, F.frame_normal _ hz, norm_smul]
  bound [(normal.bounds l n ha).1.trans $ le_norm_self _, F.normal_range.1 _ _ hz, F.b_pos]
end
end
end ScaledActualParticularControl
end

noncomputable section
open Function Filter LinearWaveBounds ParticularWaveBounds PeriodizedWaveBounds
-- === NavierStokes.LocalizedGaussianBounds ===
namespace LocalizedGaussianBounds
open HarmonicCalculus LocalizedWaveBounds GraphDirections CopyData StripData.Jets
variable {D : Type}
theorem localGaussian_zero_of_inactive {I} [NormedAddCommGroup D] [NormedSpace ℝ D] (a : CopyData D I) d {n} {i x}
    (h : GermEq x (a.cutoff n i) 0 ∨ GermEq x (a.amplitude n i) 0)
    (hf : GermEq x (a.source n) 0) : GermEq x (a.localGaussian d n i) 0 := by
  rcases h with hpsi | hu
  filter_upwards [a.localTail_zero_germ d hpsi, hf]
  simp_all [localGaussian]
  exact a.localGaussian_zero_of_fields d hu hf
variable {I L : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {s : StripData D}
theorem indexedCutoffError_wave_class (d : GraphDirections D)
    {K} {w} {α}
    {ψ : ℕ → I → D → ℝ} {u f : ℕ → I → D → ComplexVector}
    (hpsi : LocalUnweighted s K 0 ψ) (hfast : BandBound s 0 d.fastScale)
    (hu : IndexedJets s K w α u) (hf : IndexedJets s K w α f) :
    IndexedJets s K w α (fun n i x ↦ d.Dfast (ψ · i) n x • u n i x + (1 - ψ n i x) • f n i x) :=
  .add (by
    unfold Dfast fastField along
    simpa using ((hpsi.directional d.fast).band_smul hfast).coefficient_smul hu)
    $ by simpa [sub_smul] using hf.sub $ zero_add α ▸ hpsi.coefficient_smul hf
theorem uniform_globalGaussian_class
    (a : L → CopyData D I) (K : L → Cells D I)
    (hs : ∀ l n i, support ((a l).cutoff n i) ⊆ (K l).carrier n i)
    d {w} {α}
    {C} (hg : UniformLocalJets s w α C fun l ↦ (a l).localGaussian d)
    (hw : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x)
    (hcover : ∀ l n i x, x ∈ s.domain → x ∈ (K l).carrier n i →
      x ∈ C l n i ∨ GermEq x ((a l).localGaussian d n i) 0)
    (hf : ∀ l n x, x ∈ s.domain → (∀ i, x ∉ (K l).carrier n i) →
      (a l).source n =ᶠ[𝓝 x] fun _ ↦ 0) :
    LabelSumBounds.UniformClass s w α (fun l ↦ (a l).globalGaussian d) :=
  hg.of_copy_germs (fun i x hx ↦ hw _ _ x hx.1)
    fun ⟨n,l⟩ x ⟨hx, _⟩ ↦
    let ⟨H, G⟩ := (a l).globalGaussian_germs _ (hs l) d n x
    (exists_or_forall_not _).elim
      (fun ⟨k, hk⟩ ↦ (hcover l n k x hx hk).imp (⟨k, ⟨hx, ·⟩, H hk⟩) (H hk).trans)
      fun ho ↦ .inr $ (G ho).trans $ hf l n x hx ho
end LocalizedGaussianBounds
-- === NavierStokes.ActualPeriodizedSignedRealization ===
namespace ActualPeriodizedSignedRealization
def homogeneousPressure (K : ℝ) N Ndot (A : LinR Space Space)
    u :=
  Complex.I * (TangentProjection.pressureCoefficient N Ndot u (A u) 0 : ℂ) / (K : ℂ)
end ActualPeriodizedSignedRealization
namespace PhysicalPolarChart
open PhysicalGraphBounds ContinuousLinearMap PolarCharts Real

theorem rotationReadout_jets {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b} (ha : 0 < a) (L : LinR V Space) :
    UniformlyBoundedJets (fun _ : ι ↦ cylindricalDomain a b)
      (fun _ y ↦ (rotationMap y.1.1).comp L) :=
  (cylindricalLift_jets_family ha (f := fun () y ↦ (rotationMap y).comp L) $ by
    unfold rotationMap SmOn radius
    fun_prop (disch := simp_all [sum_sq_pos, ne_of_gt])).reindex default
end PhysicalPolarChart
-- === NavierStokes.ValidDyadicBandCover ===
namespace ValidDyadicBandCover
open Set CutStageEstimates PhysicalWaveSum SlotColoring PhysicalGraphBounds JetContext
variable {w : SpaceTime} {h : ℝ} {N n : ℕ} {E} [Zero E] {qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {f : ℕ → SpaceTime → E}
def band (h : ℝ) n :=
  {w | w ∈ preterminal ∧ Q n / 2 < physicalQ h w ∧
    physicalQ h w < 2 * Q n}
theorem mem_band_iff :
    w ∈ band h n ↔ w ∈ preterminal ∧
      physicalQ h w / Q n ∈ Ioo (1 / 2 : ℝ) 2 := by
  simp [band]
  field_simp [Q_pos]
  tauto
abbrev Index N := {n : ℕ // N ≤ n}
section
variable (h : ℝ) (N : ℕ) (f : ℕ → SpaceTime → E)
def Compatible :=
  ∀ i j : Index N, EqOn (f i) (f j) (band h i ∩ band h j)
def field (w : SpaceTime) : E := by
  classical
  exact if hw : ∃ i : Index N, w ∈ band h i then f (Classical.choose hw).val w else 0
end
theorem field_eq (hf : Compatible h N f) (hn : N ≤ n) (hw : w ∈ band h n) :
    field h N f w = f n w :=
  have : ∃ i : Index N, w ∈ band h i := ⟨⟨n, hn⟩, hw⟩
  (dite_eq_left this).trans $ hf _ ⟨n, hn⟩ ⟨this.choose_spec, hw⟩
/-- A weighted jet certificate on the part of the dyadic cover that is in use. -/
abbrev jetContext (h : ℝ) (N : ℕ) : JetContext ℕ SpaceTime :=
  JetContext.band N (band h) Q (fun _ ↦ 1) Q_pos (fun _ _ ↦ le_rfl)
include hh hh1
theorem band_open n :
    IsOpen $ band h n :=
  (continuousOn_of_forall_continuousAt fun _ hw ↦ (physicalQ_smoothAt hh hh1 hw).continuousAt).isOpen_inter_preimage preterminal_open isOpen_Ioo
theorem exists_band {N} (ht : w ∈ preterminal) (hq : physicalQ h w ≤ Q N) :
    ∃ n, N ≤ n ∧ w ∈ band h n := by
  have he i : Q i = 2⁻¹ ^ i := by simp [dyadicQ]
  choose m hlo hhi using exists_nat_pow_near_of_lt_one (physicalQ_pos hh hh1 ht)
    (le_trans hq $ Q_le_one N) one_half_pos one_half_lt_one
  use m, Nat.le_of_lt_succ $ (pow_lt_pow_iff_right_of_lt_one₀ one_half_pos one_half_lt_one).1 $
    lt_of_lt_of_le hlo $ by grind, ht
  grind
theorem field_germ (hf : Compatible h N f) (hn : N ≤ n) (hw : w ∈ band h n) :
    field h N f =ᶠ[𝓝 w] f n :=
  eventually_of_mem ((band_open hh hh1 n).mem_nhds hw) fun _ ↦ field_eq hf hn
theorem field_control {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M} {f : ℕ → SpaceTime → V} {g : SpaceTime → V} {r} (hMN : M ≤ N)
    (hc : ∀ {n}, N ≤ n → ∀ {w}, w ∈ band h n → GermEq w g (f n)) (hq : qbig ≤ Q N)
    (hj : (jetContext h M).GainJets r f) :
    FieldControl h qbig g r :=
  hj.transfer (by simp) (fun i w hw ↦
    let ⟨n, hn, hb⟩ := exists_band hh hh1 hw.1.1 $ le_trans hw.1.2.le hq
    .inl ⟨n, ⟨hb, le_trans hMN hn⟩, trivial, hc hn hb⟩)
    fun m _ ↦ ⟨2 ^ |r m|, by positivity, 0, fun i w ⟨hw, rfl⟩ n ⟨⟨h0, hb⟩, _⟩ _ ↦ by
      have := physicalQ_pos hh hh1 h0
      simp [factor, this, le_trans hw.2.le $ le_trans hq $ Q_le_one N]
      apply comparable_rpow <;> linarith⟩
end ValidDyadicBandCover

-- === NavierStokes.PhysicalMeanJetBounds ===
namespace PhysicalMeanJetBounds
open Set PhysicalWaveSum Real SimilarityCoordinates PhysicalGraphBounds PolarCharts CorrectionInitialization.CommonWindow MeanChartCompatibility SimilarityHomogeneity
variable {w : SpaceTime} {a b}
section
variable (h : ℝ)
abbrev physicalPoint (w : SpaceTime) : MeanPoint :=
  absoluteGraph h (radius (radialProjection w)) w.1 (w.2 2)
abbrev graph n w :=
  cylindricalMap (commonLift h n w)

theorem graph_eq_meanChart n w :
    graph h n w = (meanChart h (Q_pos n) (index h n)).symm (physicalPoint h w) := by
  simp [meanChart_symm_apply, cylindricalMap, commonLift, bandTorus_eq, coverPower_apply, radialProjection_eq_sqrt_smul n, radius_smul, Q_pos, ne_of_gt]

end
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def bandField (h : ℝ) n (degree : ℝ) (f : MeanPoint → E) :=
  fun w ↦ (Q n ^ (-degree)) • f (graph h n w)
def loss degree m :=
  graphLoss m + 1 + degree

/-- Pull a field through a physical chart, with a pointwise linear readout. -/
abbrev chartReadout {D E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℝ) n (degree : ℝ)
    (χ : CartesianPoint → D) (T : CartesianPoint → LinR E F) (f : D → E) w :=
  Q n ^ (-degree) • T (commonLift h n w) (f (χ (commonLift h n w)))

open Prod JetContext in
/-- Compose the two charts once on the family of valid chart choices, then
transfer their jets using the local equality of the chosen readout. -/
theorem chart_jets
    {I J D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h a b degree : ℝ} {N}
    {band} {U} {f : I → D → E} {g : I → SpaceTime → F}
    {gain} {K : I → Set SpaceTime}
    (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a) (hN : 4 ≤ N)
    (hf : ChartJets N U band gain f)
    (χ : J → CartesianPoint → D) T
    (hchi0 : ∀ j {y}, y.1.1 ≠ 0 → SmAt (χ j) y)
    (hT : UniformlyBoundedJets (fun _ ↦ cylindricalDomain a b) T)
    (hchi : UniformlyBoundedJets (fun _ ↦ cylindricalDomain a b)
      (fun j ↦ fderiv ℝ (χ j)))
    (locate : ∀ i w, w ∈ ValidDyadicBandCover.band h (band i) → N ≤ band i → w ∈ K i →
      scaledRadial (band i) w ∈ annulus a b ∧ ∃ j,
        SmAt (f i) (χ j (commonLift h (band i) w)) ∧
        χ j (commonLift h (band i) w) ∈ closure U ∧
        GermEq w (g i) (chartReadout h (band i) degree (χ j) (T j) (f i)))
    (off : ∀ i w, w ∈ ValidDyadicBandCover.band h (band i) → N ≤ band i → w ∉ K i → GermEq w (g i) 0) :
    ((ValidDyadicBandCover.jetContext h N).reindex band).GainJets (fun m ↦ gain m - loss degree m) g := by
  rcases (hT.pull (C := ((bandContext N _).reindex (band ∘ fst)).on_patch fun i ↦
    χ i.2 ⁻¹' {z ∈ closure U | SmAt (f i.1) z}) snd 1 fun _ _ ↦ And.left).bilinear_unit
    ((hchi.pull snd 1 fun _ _ ↦ And.left).comp_fderiv
      (fun i y hy ↦ hchi0 _ $ annulus_axisFree ha hy.1) (fun i y hy ↦ hy.2.2.2)
      (by simp) (hf.bounds · |>.imp fun _ ↦ .imp_right $ .imp fun _ hb i y ⟨_, hN, hcl, hs⟩ k hk ↦
          (hs.continuousAt_iteratedFDeriv $ nat_le_infty k).norm.continuousWithinAt.closure_le hcl
          continuousWithinAt_const (hb _ · ⟨·, hN⟩ k hk)))
    (.id ℝ _) with hfield
  apply (((((commonLift_deriv_jets hh hh1 ha).reindex _).on_patch fun i ↦
    commonLift h _ ⁻¹' _).comp_fderiv
      (fun i w hw ↦ commonLift_smoothAt _ _ $ annulus_axisFree ha hw.2.1.2)
      (fun i w hw ↦ hfield.smoothAt i _ hw.2.2) (by simp)
      (hfield.bounds · |>.imp fun _ ↦ .imp_right $ .imp fun _ hb i w hw ↦ hb i _ hw.2.2)
      (fun m _ _ _ ↦ one_le_rpow_of_pos_of_le_one_of_nonpos (Q_pos _) (Q_le_one _) $ by simp; linarith)).index_smul
      fun i ↦ Q (band i.1) ^ _).transfer
    (R := fun i _ j ↦ j.1 = i) _ (fun i w ⟨hw, hn⟩ ↦ (em _).imp (fun hk ↦
      let ⟨ha', j, hs, hcl, he⟩ := locate i w hw hn hk
      ⟨(i,j), ⟨trivial, ⟨hN.trans hn, ha'⟩, ha', hn, hcl, hs⟩, rfl, he⟩)
      (.of_germ $ off i w hw hn ·))
  intro m p
  choose B hB hb using slow_power_absorption p
  use B, hB.le, 0
  rintro _ w hw j _ rfl
  rcases Q_pos $ band j.1 with hq
  simp [factor, on_patch, reindex, bandGrowth_eq $ hw.2.trans' $ by linarith,
    abs_of_pos, rpow_pos_of_pos, hq]
  rw [mul_right_comm, ← rpow_add hq,
    show _ + -degree = 1 + (gain m - loss degree m) by
      unfold loss graphLoss
      ring, rpow_add hq, rpow_one, mul_right_comm]
  gcongr
  exact_mod_cast hb _
  simp

theorem graph_time_pos (h : ℝ) (n : ℕ) (hw : w ∈ preterminal) :
    0 < (graph h n w).slowPair.1 := by
  simpa [cylindricalMap, commonLift, Q_pos]
section
variable {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (n : ℕ) (hw : w ∈ preterminal)
include hh hh1 hw
theorem graph_q_eq :
    coordinateQ (2 * h) (graph h n w).slowPair = physicalQ h w / Q n := by
  simp [cylindricalMap, commonLift, div_eq_inv_mul, ← inv_rpow, Q_pos, le_of_lt, coordinateQ_scale_h hh hh1, hw.out, ne_of_gt]
  rfl
theorem graph_length_pos :
    0 < qLength (2 * h) (graph h n w).slowPair := by
  apply_rules [qLength_pos, graph_time_pos] <;> linarith
theorem graph_length_bounds (hlo : physicalQ h w / 2 ≤ Q n) (hhi : Q n ≤ 2 * physicalQ h w) :
    1 / 2 ≤ qLength (2 * h) (graph h n w).slowPair ∧
      qLength (2 * h) (graph h n w).slowPair ≤ 2 := by
  simp [qLength, graph_q_eq hh hh1 n hw, le_sqrt', sqrt_le_left, le_div_iff₀, div_le_iff₀, Q_pos]
  grind
end
theorem annulus_of_radius_div {y ell}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hell : ell ∈ Icc (1 / 2) 2)
    (hr : radius y / ell ∈ Icc a b) :
    y ∈ annulus (a / 4) (2 * b) := by
  cases hell
  simp_all [annulus]
  field_simp at hr
  constructor <;> nlinarith [norm_le_radius y, radius_le_two_norm y]
theorem band_ratio_of_nonzero {N n h degree U}
    {f : ℕ → MeanPoint → E} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hs : ∀ n ≥ N, PhysicalMeanDomain.SupportedBetween (fun s ↦ qLength (2 * h) s * a)
      (fun s ↦ qLength (2 * h) s * b) U (f n)) (hn : N ≤ n)
    (ht : w ∈ preterminal) (hu : (graph h n w).slowPair ∈ U)
    (hf : bandField h n degree (f n) w ≠ 0) :
    (graph h n w).radialCoord / qLength (2 * h) (graph h n w).slowPair ∈ Icc a b := by
  simpa [le_div_iff₀', div_le_iff₀', graph_length_pos hh hh1 n ht] using hs n hn _ hu $ right_ne_zero_of_smul hf

def bandAngularField (h : ℝ) n degree (f : MeanPoint → ℝ) :=
  fun w ↦ bandField h n degree f w • angularVector (radialProjection w)

def angularReadout (y : Plane) : LinR ℝ Space :=
  ContinuousLinearMap.toSpanSingleton ℝ (angularVector y)

theorem angularReadout_eq y :
    angularReadout y = (PhysicalPolarChart.rotationMap y).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (coordinateVector 1)) := by
  ext
  simp [angularReadout]

end PhysicalMeanJetBounds
-- === NavierStokes.WaveEdgeExtension ===
namespace WaveEdgeExtension
open Set FlatCutoff Real WeightedRadialPrimitive NominalProfile PrimaryTargetBounds Polynomial Asymptotics
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {a b cL cR : ℝ} [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : D → ℝ)
def nativeSlowDomain : Set MeanPoint := {x | 0 < x.slowPair.1}
def nativeRadius (h : ℝ) (x : MeanPoint) :=
  profileRadius h x.1
theorem nativeSlowDomain_open : IsOpen nativeSlowDomain :=
  isOpen_lt continuous_const continuous_fst.snd.fst
theorem nativeRadius_smooth {h} (hh : 0 < h) (hh1 : h < 1 / 2) :
    SmOn (nativeRadius h) nativeSlowDomain :=
  (radialRatio_contDiffOn (qLength_contDiffOn (by linarith) $ by linarith)
    fun _ ↦ qLength_pos (by linarith) $ by linarith).congr fun _ _ ↦ profileRadius_ratio ..
variable {F : Profile} {W : Witness F} (f : MeanPoint → E) {x : MeanPoint}
def nativeExtension (W : Witness F)
    (f : MeanPoint → E) :=
  extension (nativeRadius F.h) (leftRadius W) (rightRadius W) f
theorem nativeExtension_inside (hx : nativeRadius F.h x ∈ Ioo (leftRadius W) (rightRadius W)) :
    nativeExtension W f x = f x := ite_eq_left hx
theorem nativeExtension_outside (hx : nativeRadius F.h x ∉ Ioo (leftRadius W) (rightRadius W)) :
    nativeExtension W f x = 0 := ite_eq_right hx
end WaveEdgeExtension
-- === NavierStokes.ActualIterationLedger ===
namespace ActualIterationLedger
def sigma (J : ℕ) : ℝ := 1 / 5 + (J : ℝ) / 10
def gain (h : ℝ) (j : ℕ) := h * (j : ℝ) / 10
@[simp] theorem sigma_zero : sigma 0 = 1 / 5 := by norm_num [sigma]
theorem sigma_succ J : sigma (J + 1) = sigma J + 1 / 10 := by grind [sigma]
theorem sigma_admissible J : 1 / 5 ≤ sigma J := by grind [sigma]
end ActualIterationLedger
-- === NavierStokes.LocalMeanPhysicalBounds ===
namespace LocalMeanPhysicalBounds
open PhysicalWaveSum PhysicalMeanJetBounds CutStageEstimates PhysicalMeanDomain PhysicalGraphBounds ValidDyadicBandCover PolarCharts
variable {h degree a b : ℝ} {N : ℕ} {U : Set Plane} {f : ℕ → MeanPoint → ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
include hh hh1

theorem band_control {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {qbig gain} (ha : 0 < a) (hab : a < b) (hN : 4 ≤ N) (hq : qbig ≤ Q N)
    (hmem : ∀ n w, w ∈ band h n → (graph h n w).slowPair ∈ U)
    (hf : Compatible h N fun n ↦ bandField h n degree $ f n)
    (hS : ∀ n ≥ N, SupportedBetween (fun s ↦ qLength (2 * h) s * a)
      (fun s ↦ qLength (2 * h) s * b) U (f n))
    (hj : ChartJets N (slowDomain U) id (fun _ ↦ gain) f)
    (T : SpaceTime → LinR ℝ V) R
    (hR : UniformlyBoundedJets (fun _ : Unit ↦ cylindricalDomain (a / 4) (2 * b)) (fun _ ↦ R))
    (hread : ∀ n w, R (commonLift h n w) = T w) :
    let F := field h N (fun n ↦ bandField h n degree (f n))
    let G := fun w ↦ T w (F w)
    FieldControl h qbig G (gain - loss degree ·) := by
  refine field_control
    hh hh1 le_rfl (fun hn _ hw ↦ (field_germ hh hh1 hf hn hw).mono
      fun _ ↦ congrArg _) hq $ chart_jets ?_ ?_ ?_ hN
    hj _ _
    (fun _ ↦ cylindricalMap_smooth) hR
    (cylindricalMap_deriv_jets ?_)
    (fun n w hw hn ht ↦
      ⟨closed_property_on_tsupport (band_open hh hh1 n) hw ?_ (isCompact_annulus ..).isClosed
          (fun y hy@⟨h1, h2⟩ ↦
            annulus_of_radius_div ?_ ?_
              (graph_length_bounds hh hh1 n h1 ?_ ?_) ∘ band_ratio_of_nonzero hh hh1 hS hn h1 (hmem n y hy)) ht, (), hj.smoothAt n _ ⟨hmem n w hw, hn⟩, subset_closure $ hmem n w hw,
      .of_forall fun y ↦ by
        rw [chartReadout, hread]
        apply map_smul⟩) fun _ _ _ _ hw ↦ (notMem_tsupport_iff_eventuallyEq.mp hw).mono fun y hy ↦ (congrArg _ hy).trans $ map_zero _
  all_goals first | linarith | fun_prop
end LocalMeanPhysicalBounds
-- === NavierStokes.NativeBandExtension ===
namespace NativeBandExtension
open Set PrimaryCopyBounds PhaseJetBounds PrimaryPulseBounds ActualSignedGeometry ModulatedProfileAssembly NominalConeAssembly NominalProfile PrimaryTargetBounds Real SimilarityCoordinates WaveEdgeExtension BaseChartJets BaseContextAssembly PrimaryGeometryAssembly PartitionedCovariance TangentProjection FinalSlowBase PolynomialJets
open SquaredPartition hiding logCoordinate
open PhaseCalculus (clockReadout)
open Finset hiding Ioo
variable {E : Type*} {F : Profile} {W : Witness F} {H : Certificate W} {ld : LoopData W} {v : Witness ld}
def nativeQ (h : ℝ) (x : MeanPoint) :=
  coordinateQ (2 * h) x.slowPair

section
variable (W)
def radialInterior :=
  windowDomain nativeSlowDomain (nativeRadius F.h)
    (leftRadius W) $ rightRadius W
variable {x : MeanPoint} (hx : x ∈ radialInterior W)
include hx
open WeightedRadialPrimitive in
theorem radialInterior_spec :
    0 < x.slowPair.1 ∧ 0 < x.radialCoord ∧
      (normalizedCoordinates F.h x.1).2.1 ∈
        Ioo (activeLeft W) (activeRight W) ∧
      0 < movingWeight W x.1 :=
  have ⟨h0, h1, h2⟩ := hx
  have ha := leftRadius_pos W
  ⟨h0, pos_of_mul_pos_left (ha.trans h1) $ by positivity, by grind [nativeRadius, profileRadius_sq h0, lt_sq_of_sqrt_lt h1, lt_sqrt, rightRadius],
    zeta_pos _ _ $ logPosition_mem ha hx.2⟩
end
section
variable {upper r0 B N0} (a : Prepared H v upper B r0 N0)
def radialDomain : Domain (Index W a.N) MeanPoint :=
  { nativeDomain a with
    carrier := fun _ ↦ radialInterior W
    isOpen _ := (nativeRadius_smooth F.h_pos F.h_lt_half).continuousOn.isOpen_inter_preimage
      nativeSlowDomain_open isOpen_Ioo
    scale_le_growth _ _ _ := (le_max_right _ _).trans $ (nativeStrip W _).slow_le_growth _ _ }
theorem radialDomain_growth L x :
    (radialDomain a).growth L x = bandGrowth (cellBand L) *
      edgeGrowth (nativeRadius F.h)
        (leftRadius W) (rightRadius W) x := by
  unfold edgeGrowth logCoordinate nativeRadius
  rw [profileRadius_ratio]
  rfl
end
variable {upper B r0 N0} (a : Prepared H v upper B r0 N0)
  (hr0 : 0 < r0) (vr vt : Plane) (j : Fin 2) (L : Index W a.N) (x : MeanPoint)
/-- The boundary smoothness argument only needs strict positivity at the point. -/
def ClosedCone (vr vt : Plane) : Prop :=
  ∀ L (p : SlowPoint),
    p ∈ PositiveRepresentatives.positivePart (referenceSet W) →
    p ∈ (domain W a.N).carrier L → 0 < movingWeight W p →
    StrictCone (preparedCovariance a vr vt L p) (actualTarget v p)

def baseVelocity
 :=
  primaryVelocity (construction a hr0)
    (preparedPrefactor r0 vr vt) (pulseCoordinates a)
    (epsilon F.h $ cellBand ·)
    (fun _ x k ↦ actualTarget v x.1 k)
    (fun L x ↦ SquaredPartition.nativeMask (label L).1
      (label L).2 x.1) j
def basePressure
 :=
  phasePressure (construction a hr0 j)
    (fun _ ↦ clockReadout)
    (fun L ↦ (carrier F.h $ cellBand L : ℝ))
    $ baseVelocity a hr0 vr vt j
@[simp] private def bandMask (h r0 : ℝ) (x : MeanPoint) :=
  dyadicProfile (nativeQ h x) * cutoff r0 x.2.1
def outerFactor (L : Index W a.N) (x : MeanPoint) :=
  outerCutoff (pulseCoordinates a L x).2 * bandMask F.h r0 x
def bandVelocity :=
  outerFactor a L x • baseVelocity a hr0 vr vt j L x
def bandPressure :=
  outerFactor a L x • basePressure a hr0 vr vt j L x
theorem band_pair_zero_germ_cell j {L x} (hT : 0 < x.slowPair.1) (hp : x.1 ∉ (domain W a.N).carrier L) :
    (bandVelocity a hr0 vr vt j L =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (bandPressure a hr0 vr vt j L =ᶠ[𝓝 x] fun _ ↦ 0) := by
  unfold bandVelocity bandPressure basePressure phasePressure projectedPressure pressureCoefficient baseVelocity primaryVelocity amplitude label
  apply eventually_and.mp
  filter_upwards [continuousAt_fst.eventually $ notMem_tsupport_iff_eventuallyEq.mp (hp $ native_support_in_carrier L ⟨·, hT⟩)]
  simp_all [map_zero]
theorem factor_zero_germ_band L {x}
    (hT : 0 < x.slowPair.1) (hq : nativeQ F.h x ∉ Icc (1 / 2 : ℝ) 2) :
    outerFactor a L =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [continuousAt_fst.snd.eventually $ (coordinateQ_smooth (mul_pos two_pos F.h_pos) (by linarith [F.h_lt_half]) hT).continuousAt.eventually $
    notMem_tsupport_iff_eventuallyEq.mp $ dyadicProfile_tsupport ▸ hq]
  simp_all [outerFactor, nativeQ]
theorem band_pair_zero_germ_factor j {L x} (hz : outerFactor a L =ᶠ[𝓝 x] fun _ ↦ 0) :
    (bandVelocity a hr0 vr vt j L =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (bandPressure a hr0 vr vt j L =ᶠ[𝓝 x] fun _ ↦ 0) :=
  eventually_and.mp $ hz.mono fun _ ↦ by simp_all [bandVelocity, bandPressure]
open JetBounds FlatAt LeadingStressWeights MovingFrameODE AlignedProfileSpectralCone FrameCopy Complex NaturalAxisData ContDiffAt in
theorem band_pair_regular (M : ClosedCone a vr vt) j L {x}
    (hx : x ∈ radialInterior W) (hn : x ∉ (nativeDomain a).carrier L) :
    JetBounds.FlatAt (bandVelocity a hr0 vr vt j L) x ∧
    JetBounds.FlatAt (bandPressure a hr0 vr vt j L) x := by
  choose h1 h2 h3 h4 using radialInterior_spec W hx
  rcases F.h_pos with hh
  rcases F.h_lt_half with hh1
  have hchi : SmAt (pulseCoordinates a L) x := (clockDiv _).contDiff.contDiffAt
  by_cases ht : (pulseCoordinates a L x).2 ∈ Ioo 0 1
  by_cases hq : nativeQ F.h x ∈ Icc (1 / 2 : ℝ) 2
  by_cases hp : x.1 ∈ (domain W _).carrier L
  let C := construction a hr0
  have ht' := ht
  simp [pulseCoordinates, clockDiv_apply, slotLength, div_lt_one, timeCoefficient_pos, hr0] at ht
  let D := C j
  rcases And.intro (And.intro hp $ D.interval L $ Ioo_subset_Icc_self ht) trivial with hm
  choose b1 b2 b3 using D.phase_jets
  rcases (b1.smoothAt L _ hm).comp_continuousLinearMap clockReadout with hN
  refine ⟨.smul ?h ?v, .smul ?h $ (contDiffAt_const.mul $ ((((hN.inner ℝ $ ((((D.baseF.smoothAt L _ ⟨hp, trivial⟩).comp x contDiffAt_fst).prodMk $
      (b3.smoothAt L _ hm).comp_continuousLinearMap clockReadout).continuousLinearMap_comp baseOperatorFamily).clm_apply ?v).sub $ ((b2.smoothAt L _ hm).comp_continuousLinearMap clockReadout).inner ℝ ?v).add $ hN.inner ℝ contDiffAt_const).div
      (hN.inner ℝ hN) $ inner_self_ne_zero.mpr $ norm_pos_iff.mp $ D.b_pos.trans_le $ D.normal_range.1 L _ hm.1).continuousLinearMap_comp ofRealCLM).div_const _⟩
  delta outerFactor
  simpa [mul_comm, nativeQ, cutoff] using
      ((of_support_subset (contDiff_mul.comp $ dyadicProfile_smooth.prodMap $ gridMask_smooth r0 0) (isClosed_Icc.prod isClosed_Icc) (fun p hp ↦
      ⟨Ioo_subset_Icc_self $ dyadicProfile_support.subset $ left_ne_zero_of_mul hp,
        Ioo_subset_Icc_self $ (cutoff_support hr0).subset $ right_ne_zero_of_mul hp⟩) $ by
        simp only [interior_prod_eq, interior_Icc]
        rintro ⟨h5, h6⟩
        exact hn ⟨⟨hp, (nativeStrip_mem ..).mpr ⟨⟨h1, h5⟩, hx.2⟩⟩, h6, ht⟩).comp
        ((coordinateQ_smooth (mul_pos two_pos hh) (by linarith) h1).snd'.fst'.prodMk contDiffAt_snd.fst)).smul $ outerCutoff.contDiffAt.comp x hchi.snd
  · have := contDiffAt_euclidean.1 $ show SmAt (actualTarget v ·.1) x by
      rcases normalizedCoordinates_smoothAt hh hh1 h1 with hc
      rcases ProfileSpectralCone.normalized_X_pos hh hh1 h1 h2 with hX
      rcases abs_le.mp $ le_of_lt $ normalizedCoordinates_eta hh hh1 h1 with he
      exact ((hc.fst.rpow_const_of_ne $ ne_of_gt $ normalizedCoordinates_q_pos hh hh1 h1).smul $
        ((stress_contDiffAt _ _
        (ld.domain_nonnegative hX.le $ ld.parameters_contains he) hX
        (v.positive_f hX he).ne' $ ne_of_gt $ L_pos W.axis.small he).comp x.1 hc.snd).continuousLinearMap_comp pairCLM).comp x contDiffAt_fst
    have hc := M L _ (reference_of_coordinates
      h1 h2.le hq $ Ioo_subset_Icc_self h3) hp h4
    have hA r c :=
      ((primaryCovariance_entry_polynomial (preparedPrefactor_jets r0 vr vt _)
        (C · |>.pulse_jets) (C · |>.lam_pos) (C · |>.u_pos) (C · |>.L_pos) r c).smoothAt L _ ⟨hp, trivial⟩).comp x contDiffAt_fst
    refine ((contDiffAt_const.mul $ (div (x := x) ?_ ?_ hc.det_ne_zero).sqrt $ ne_of_gt $ hc.weights_pos j).mul
      ((productMask_smooth ..).comp_contDiffAt x $ contDiffAt_fst.continuousLinearMap_comp SlotColoring.gridReadout)).smul $
        ((C j).pulse_jets.smoothAt L (pulseCoordinates a L x) ⟨⟨hp, ht'⟩, trivial⟩).comp x hchi
    fin_cases j
    all_goals simp [Matrix.det_fin_two]
    all_goals apply_rules [sub, mul]
  all_goals refine .imp of_germ of_germ ?_
  any_goals solve_by_elim [band_pair_zero_germ_cell, band_pair_zero_germ_factor, factor_zero_germ_band]
  apply band_pair_zero_germ_factor ..
  filter_upwards [hchi.continuousAt.snd.eventually $ notMem_tsupport_iff_eventuallyEq.mp (by grind [outerCutoff_support] : _ ∉ tsupport outerCutoff)]
  simp_all [outerFactor]
def envelope : Index W a.N → MeanPoint → ℝ :=
  pulseEnvelope (construction a hr0)
    (pulseCoordinates a) j
/-- Velocity and pressure use the same native envelope at different band exponents. -/
abbrev bandWeight (α : ℝ) (L : Index W a.N) (x : MeanPoint) :=
  epsilon F.h (cellBand L) ^ α * sqrt (movingWeight W x.1) * envelope a hr0 j L x

theorem nativeExtension_regular j [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {f g : Index W a.N → MeanPoint → E}
    (hf : (nativeDomain a).Jets (bandWeight a hr0 j α) g)
    (he : ∀ L x, f L x = outerCutoff (pulseCoordinates a L x).2 • g L x)
    (hf' : ∀ L x, x ∈ radialInterior W → x ∉ (nativeDomain a).carrier L →
      JetBounds.FlatAt (f L) x) :
    (radialDomain a).Jets (bandWeight a hr0 j α) (nativeExtension W $ f ·) ∧
    ∀ L, SmOn (nativeExtension W $ f L) nativeSlowDomain :=
  have hf : (radialDomain a).Jets _ f :=
    ((hf.polynomial_smul $ WeightedJets.compact_comp
    ((pulseCoordinates_jets a hr0).clm $ .snd ..)
    isOpen_univ outerCutoff.contDiff.contDiffOn isCompact_Icc (subset_univ _)
    fun L x hx ↦ Ioo_subset_Icc_self (pulseCoordinates_mem a L x hx.1).2).congr fun L x _ ↦ (he L x).symm).reweight_flat
      (fun _ _ _ ↦ mul_nonneg (mul_nonneg (rpow_nonneg (epsilon_pos ..).le _) $ sqrt_nonneg _) (referenceP_pos ..).le)
      (fun L x hx ↦ (or_iff_not_imp_left.mpr $ hf' L x hx.1).imp_left (⟨·, trivial⟩))
      fun _ p ↦ ⟨1, zero_le_one, p, by intros; simp; rfl⟩
  ⟨hf.congr fun _ _ hx ↦ (nativeExtension_inside _ hx.2).symm, fun L ↦ extension_of_jets hf L nativeSlowDomain_open (nativeRadius_smooth F.h_pos F.h_lt_half)
    (continuousOn_const.mul $
      (continuous_iff_continuousAt.2 fun _ ↦ (referenceP_hasDerivAt ..).continuousAt).comp_continuousOn $ by
      unfold pulseCoordinates
      fun_prop) (leftRadius_pos W) (radii_ordered W)
    (div_pos (edgeExponent_pos W) four_pos) one_pos
    (fun _ hx ↦ ⟨hx, trivial⟩) (le_max_of_le_left zero_le_one)
    (radialDomain_growth a L) fun _ ↦ (mul_assoc ..).trans (mul_left_comm ..)⟩
include L
def preOuterVelocity :=
  bandMask F.h r0 x • baseVelocity a hr0 vr vt j L x
def preOuterPressure :=
  phasePressure (construction a hr0 j) (fun _ ↦ clockReadout)
    (fun L ↦ (carrier F.h $ cellBand L : ℝ))
    (preOuterVelocity a hr0 vr vt j) L x
theorem bandVelocity_eq_outer :
    bandVelocity a hr0 vr vt j L x =
      outerCutoff (pulseCoordinates a L x).2 •
        preOuterVelocity a hr0 vr vt j L x :=
  (smul_smul ..).symm
theorem bandPressure_eq_outer :
    bandPressure a hr0 vr vt j L x =
      outerCutoff (pulseCoordinates a L x).2 •
        preOuterPressure a hr0 vr vt j L x := by
  unfold bandPressure outerFactor
  simp [preOuterPressure, preOuterVelocity, basePressure, phasePressure, projectedPressure,
    pressureCoefficient, real_inner_smul_right]
  ring
end NativeBandExtension
namespace PhysicalPolarChart
open Real PolarCharts CylindricalResidual PhysicalGraphBounds
variable {a : ℝ} (ha : 0 < a) {j : Index} {Y : Plane} (hY : Y ∈ chartDomain a j)
include ha hY
theorem rotationMap_chart :
    rotationMap Y = frame (chart a j Y).2 := by
  grind [polar_chart ha j hY, polar, chart_eq_localChart ha j hY, localChart_apply, rotationMap, frame, chart_radius_pos ha hY]
end PhysicalPolarChart
-- === NavierStokes.ActualGaussianCoverage ===
namespace ActualGaussianCoverage
open Set TorusInverse PrimaryPulseBounds CommonCoverTransport CommonCoverClass Real
open ScaledActualParticularControl (length envelope)

open PrimaryGeometryAssembly

variable {P Label : Type} {u0} {z : Plane} {u}
theorem referenceP_scaled_bound {lam L c} (hlam : 0 < lam) (hu : 0 < u) (hL : 0 < L) (hc : 0 < c) {v} (hv : v ∈ Icc 0 (L / c)) :
    referenceP lam u L (c * v) ≤
      exp (-(gaussianRate lam u * c) * (v / (L / c) - 1 / 2) ^ 2 * (L / c)) :=
  (GaussianEnvelope.reference_gaussian_bounds hlam hu hL $ by simp_all [le_div_iff₀']).2.trans_eq $ by
    unfold gaussianRate
    field_simp
variable [NormedAddCommGroup P] {D : PhaseJetBounds.Domain (Label × ℕ) SlowPoint} [NormedSpace ℝ P] {Active : Label → ℕ → Prop}
  (F : PhaseConstruction D) (clock : ActualSignedControl.PositiveScale Active)
section
variable (l : Label) (n : ℕ) (v : ℝ)
def theta :=
  clock.value l n * v / F.L (l, n)
theorem theta_eq :
    theta F clock l n v = v / length F clock l n := by
  unfold theta length
  field_simp
end
theorem envelope_uniform_bound {lam0} (hu0 : 0 < u0) (hlam : ∀ l n, lam0 ≤ F.lam (l, n)) (hu : ∀ l n, F.u (l, n) = u0) l n (ha : Active l n) {v} (hv : v ∈ Icc 0 (length F clock l n)) :
    envelope F clock l n v ≤
      exp (-(gaussianRate lam0 u0 * clock.lower) * (theta F clock l n v - 1 / 2) ^ 2 *
        length F clock l n) := by
  have := F.lam_pos (l, n)
  grw [envelope, hu, theta_eq, referenceP_scaled_bound this hu0 (F.L_pos _) (clock.value_pos l n) hv]
  unfold gaussianRate GaussianEnvelope.referenceMinSlope
  bound [hlam l n, clock.bounds l n ha, clock.lower_pos, le_trans hv.1 hv.2]
def nativeCutoff (r L : ℝ) (hr : 0 < r) (hL : 0 < L) c :=
  fun z ↦ (referenceWindow hr hL).cutoff (nativeTimeMap c z) *
    slotCutoff L (c * z.2)
section
variable (r L c : ℝ)
def outerCell :=
  Icc (-r - 2 * padding r L) (r + 2 * padding r L) ×ˢ
    Icc ((-2 * padding r L) / c) ((L + 2 * padding r L) / c)
def sourceCell :=
  Icc (-r) r ×ˢ Icc ((L / c) / 6) (5 * (L / c) / 6)
variable {r L c}
theorem sourceCell_time (hL : 0 < L) (hc : 0 < c) (hz : z ∈ sourceCell r L c) : z.2 ∈ Ioo 0 (L / c) := by
  grind [div_pos hL hc, sourceCell]
variable (hr : 0 < r) (hL : 0 < L) (hc : 0 < c)
include hr hL hc
theorem sourceCell_subset_outer :
    sourceCell r L c ⊆ outerCell r L c := by
  apply_rules [Set.prod_mono, Icc_subset_Icc] <;> field_simp <;> linarith [padding_pos hr hL]
variable (hz : z ∈ WaveEnvelopeTransport.rectangle r (L / c))
include hz
theorem nativeCutoff_profile_germ :
    nativeCutoff r L hr hL c =ᶠ[𝓝 z] fun y ↦ profile $ c * y.2 / L := by
  filter_upwards [(continuous_id.prodMap $ continuous_const_mul c).continuousAt.eventually $
    (referenceWindow hr hL).cutoff_germ ⟨hz.1, by simpa [referenceWindow, le_div_iff₀', hc] using hz.2⟩]
  simp_all [nativeCutoff, slotCutoff, nativeTimeMap]
end
def sourceRegion (S : Set P) g r L rate :=
  Prod.fst ⁻¹' S ∩ HarmonicSourceSupport.nativeUnion g (sourceCell r L rate)
theorem sourceRegion_closed {S : Set P} (hS : IsClosed S) g r L rate :
    IsClosed $ sourceRegion S g r L rate :=
  (hS.preimage continuous_fst).inter $ ((locallyFinite_coordinates g $ isCompact_Icc.prod isCompact_Icc).preimage_continuous continuous_snd).isClosed_iUnion
    fun k ↦ (isClosed_Icc.prod isClosed_Icc).preimage (g.coordinates_contDiff k).continuous.snd'
open ContinuousLinearMap StripData WeightedJets JetBounds Geometry in
theorem gaussian_clock_uniform_jets {s} (C : Label → ℕ → Frequency → Set (P × Plane)) {g : Label → ℕ → Geometry}
    (hactive : ∀ l n k x, x ∈ C l n k → Active l n) (hu0 : 0 < u0) (hu : ∀ l n, F.u (l,n) = u0) (hcost : ∃ K, 1 ≤ K ∧ ∃ p,
      ∀ l n, Active l n → argumentCost (g l n) ≤ K * s.slow n ^ p) :
    UniformLocalJets s (fun _ _ _ ↦ 1) 0 C
      (fun l n k x ↦ profile
        $ theta F clock l n ((g l n).coordinates k x.2).2) := by
  choose K hK p hcost using hcost
  simp [UniformLocalJets, IndexedJets, Jets]
  refine congr_values (affine_profile (p := p) profile_contDiff
    (compactSupport_bound profile_contDiff profile.hasCompactSupport)
    (fun ⟨n, l, k⟩ ↦ (clock.value l n * (F.L (l, n))⁻¹) • snd ℝ _ ℝ ∘L currentLinear P (g l n))
    (fun ⟨n, l, k⟩ ↦ theta F clock l n ((g l n).coordinates k 0).2)
    (one_le_mul_of_one_le_of_one_le (le_max_left 1 (clock.upper * (F.M / u0))) hK) fun ⟨n, l, k⟩ x hx ↦ ?_) fun i y ↦ by
      simp [theta, coordinates_eq_affine _ i.2.2 y.2, currentLinear]
      ring_nf
  rcases hactive l n k x hx.2 with ha
  have := F.L_pos (l, n)
  have := clock.value_pos l n
  dsimp
  rw [norm_smul, norm_of_nonneg $ by positivity, mul_assoc _ K]
  have := s.one_le_slow n
  have := clock.upper_one
  gcongr ?_ * ?_
  · exact le_max_of_le_right $ by
      gcongr
      exacts [(clock.bounds l n ha).2, (le_div_iff₀' hu0).2 $ le_of_abs_le $
      le_trans (le_mul_of_one_le_right (abs_nonneg _) $ D.one_le_scale _) $ hu l n ▸ F.rate_bound _]
  grw [norm_comp_contract_left (norm_snd_le ℝ (P × Plane) ℝ) le_rfl, norm_currentLinear_le, hcost l n ha, s.slow_le_growth]
theorem mem_sourceCell_clock {r L c} (hc : 0 < c) z :
    z ∈ sourceCell r L c ↔
      nativeTimeMap c z ∈ sourceCell r L 1 := by
  unfold sourceCell nativeTimeMap
  simp [Prod.le_def]
  field_simp
section
variable {profile} {W : NominalProfile.Witness profile} {H : NominalConeAssembly.Certificate W} {ld} {v : ModulatedProfileAssembly.Witness ld} {upper B r0 N0} (a : Prepared H v upper B r0 N0) (hr0 : 0 < r0)
theorem prepared_lambda_lower sign L :
    a.M⁻¹ ≤ (construction a hr0 sign).lam L :=
  inv_le_of_inv_le₀ (a.cone L).lambda0_pos (a.parameters L).lambda_inv
theorem prepared_gaussian_rate_pos : 0 < gaussianRate a.M⁻¹ a.u :=
  gaussianRate_pos (by positivity [a.one_le_M]) a.u_pos
def actualSlowCore {N} (L : Index W N) :=
  tsupport $ SquaredPartition.nativeMask (BaseChartJets.cellBand L)
    (label L).2
def actualSourceCore (r0 : ℝ) {N} (L : Index W N) :=
  actualSlowCore L ×ˢ sourceCell r0
    (slotLength r0 profile.h $ BaseChartJets.cellBand L) 1
end
open LocalizedWaveBounds
variable {X E I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
open WeightedJets JetBounds in
theorem indexed_gaussian_weighted_all_gains {s K}
    {W} {α c h} {f : ℕ → I → X → E}
    (hf : LocalWave s K W α f) (hε : s.epsilon = epsilon h)
    (θ : ℕ → I → X → ℝ) (L : ℕ → I → ℝ)
    ell (hell : 0 < ell) (hLell : ∀ n i x, x ∈ K n i → ell * S n ≤ L n i) (hc : 0 < c)
    (hW : ∀ n i x, x ∈ s.domain → x ∈ K n i →
      W n i x ≤ exp (-c * (θ n i x - 1 / 2) ^ 2 * L n i))
    (hzero : ∀ n i x, x ∈ s.domain → x ∈ K n i →
      |θ n i x - 1 / 2| < 1 / 5 → f n i =ᶠ[𝓝 x] fun _ ↦ 0)
    β : IndexedJets s K (fun _ _ x ↦ sqrt $ s.zeta x) β f := by
  let d := c * ell / 25
  let a := h * (β - α) * log 2 / 2
  refine hf.reweight_factor (by simp) (exp_nonneg $ d⁻¹ * a ^ 2)
    (fun i x ↦ 1 / 25 ≤ (θ i.1 i.2 x - 1 / 2) ^ 2) (fun _ i x hx hθ ↦ ?_)
    fun i x hx hθ ↦ (FlatAt.of_germ $ hzero _ _ x hx.1 hx.2 $
      by apply abs_lt_of_sq_lt_sq <;> linarith).2
  have := @two_mul_le_add_mul_sq ℝ _ _ _ i.1 a d $ by positivity
  simp [hε, epsilon, SlotColoring.dyadicQ, rpow_def_of_pos, ← exp_mul, mul_comm √_, ← mul_assoc, ← exp_add]
  gcongr
  grw [hW _ _ x hx.1 hx.2, ← exp_add, exp_le_exp]
  unfold d a S at *
  nlinarith [mul_le_mul hθ (hLell _ _ x hx.2) (by positivity) $ sq_nonneg _]
end ActualGaussianCoverage
-- === NavierStokes.LabelSupportPreservation ===
namespace LabelSupportPreservation
open Set TorusInverse ActualGaussianCoverage Finset HarmonicWaveInteraction ParticularWaveAssembly
variable {n}
variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem common_zero_germs_of_native {a : CopyData D I} {K : Cells D I} (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i) s d {x} (hf : a.source n =ᶠ[𝓝 x] fun _ ↦ 0) (hnative : ∀ i, x ∈ K.carrier n i →
      (a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 0) ∨
        ((a.amplitude n i =ᶠ[𝓝 x] fun _ ↦ 0) ∧
         (a.pressure n i =ᶠ[𝓝 x] fun _ ↦ 0))) :
    (a.common.amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    ((a.commonCorrected s d).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (a.common.pressure n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (a.globalGaussian d n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  rcases a.common_cover K hs, a.globalGaussian_germs K hs d n x with ⟨⟨i, hi, ha, hp⟩ | ⟨hn, ha, hp⟩, hg, hg'⟩
  · have h := hnative i hi
    have hl := localized_zero_of_alternative a h
    have hzero := ha.trans hl.1
    use hzero, (waveOffSupport _ s d hzero).2, hp.trans hl.2,
      (hg hi).trans $ LocalizedGaussianBounds.localGaussian_zero_of_inactive a d (h.imp_right And.left) hf
  use ha, (waveOffSupport _ s d ha).2, hp,
    (hg' hn).trans hf
variable {P : Type} [NormedAddCommGroup P]
section
variable [NormedSpace ℝ P] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (view : LinR X (P × Plane)) (g : ℕ → Geometry) (r L rate : Nseq)
variable
    (hinj : ∀ n, InjOn TorusAverages.quotientPoint
      $ ((g n).center + (g n).basis ·) ''
        outerCell (r n) (L n) (rate n))

def scalarCells : Cells X Frequency :=
  nativeCells view.continuous.snd g (fun n ↦ outerCell (r n) (L n) (rate n))
    (fun _ ↦ isCompact_Icc.prod isCompact_Icc) hinj

end
section
open HarmonicSourceSupport HarmonicResidual HarmonicMeanInteraction ErrorHarmonics
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
theorem smooth_conjugatePair {U} {f : D → ℂ}
    (hf : SmOn f U) j : SmoothCoefficients U $ conjugatePair j f :=
  have hs : SmoothCoefficients U _ := fun l ↦ by
    erw [Finsupp.single_apply]
    split_ifs
    exact hf.div_const 2
    exact contDiffOn_const
  hs.add hs.conjugateReverse
theorem smooth_sum_conjugatePair J {U} {f : ℤ → D → ℂ}
    (hf : ∀ j ∈ J, SmOn (f j) U) :
    SmoothCoefficients U (∑ j ∈ J, conjugatePair j (f j)) :=
 by
  intro m
  convert ContDiffOn.sum fun j hj ↦ smooth_conjugatePair (hf j hj) j m
  simp
theorem inputSupport_addBlock
    (ha : InputSupportOn U K a G A) (hb : InputSupportOn U K b H 0) :
    InputSupportOn U K (addBlock a b) (G + H) A := by
  cases ha
  cases hb
  constructor <;> simp_all [addBlock, realCoefficients_add, NonzeroSupportedOn]
theorem assembledBlock_inputSupport {U : Set D} {K}
    N frequency phase angularFrequency
    {v g} {p}
    (hv : ∀ j ∈ modes N, ∀ n x, x ∈ U → x ∉ K n → v j n x = 0)
    (hp : ∀ j ∈ modes N, ∀ n x, x ∈ U → x ∉ K n → p j n x = 0)
    (hg : ∀ j ∈ modes N, ∀ n x, x ∈ U → x ∉ K n → g j n x = 0) :
    InputSupportOn U K (assembledBlock N frequency phase angularFrequency v p)
      (assembledBlock N frequency phase angularFrequency g fun _ _ _ ↦ 0).velocity
      0 := by
  constructor <;> simp +contextual [NonzeroSupportedOn, assembledBlock, pair_apply, *]
end
end LabelSupportPreservation
end
end NavierStokes
